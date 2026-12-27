import StanleyConj.HookRibbonOffBlockLocalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Vertical vectors in an affine presentation

For the tangent calculation of *Exact prefix and circular counts*, §5 at
`prefix_count.md` at `6ea539c`, we test vectors on affine coordinates. An
element with a nonzero linear term modulo the parameter gives a tangent
functional, hence a vector annihilating the linearizations of the defining
equations.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open MvPolynomial

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]

/-- Separate an element of the point ideal from its square plus the
parameter by a vertical tangent functional with values in the ground field. -/
theorem exists_vertical_functional (e : R →ₐ[K] K) {t z : R}
    (ht : e t = 0) (hz : e z = 0)
    (hn : z ∉ (RingHom.ker e) ^ 2 ⊔ Ideal.span {t}) :
    ∃ l : R →ₗ[K] K, l t = 0 ∧ l z ≠ 0 ∧
      ∀ x y, l (x * y) = e x * l y + e y * l x := by
  let J := (RingHom.ker e) ^ 2 ⊔ Ideal.span {t}
  obtain ⟨f, hf, hk⟩ := Submodule.exists_le_ker_of_notMem
    (show z ∉ J.restrictScalars K from hn)
  let l := f - f 1 • e.toLinearMap
  have hl (x : R) : l x = f x - f 1 * e x := rfl
  have hft : f t = 0 := hk (show t ∈ J from
    le_sup_right (b := Ideal.span {t}) (Ideal.subset_span (Set.mem_singleton t)))
  refine ⟨l, by simp [hl, ht, hft], by simpa [hl, hz] using hf, fun x y => ?_⟩
  have hx (x : R) : x - e x • (1 : R) ∈ RingHom.ker e := by
    rw [RingHom.mem_ker, map_sub, map_smul]
    simp
  have hp : f ((x - e x • (1 : R)) * (y - e y • (1 : R))) = 0 :=
    hk (show _ ∈ J from le_sup_left (a := (RingHom.ker e) ^ 2) (by
      rw [pow_two]
      exact Ideal.mul_mem_mul (hx x) (hx y)))
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_sub, map_smul, smul_eq_mul] at hp
  simp only [hl, map_mul]
  linear_combination hp

variable {ι κ : Type*}

/-- A tangent functional on a polynomial algebra is the directional
derivative in the vector given by its values on the variables. -/
theorem tangent_chain (w : ι → K) (l : MvPolynomial ι K →ₗ[K] K)
    (hl : ∀ f g, l (f * g) = aeval w f * l g + aeval w g * l f)
    (v : ι → MvPolynomial ι K) (hv : ∀ i, l (X i) = aeval w (v i))
    (f : MvPolynomial ι K) : l f = aeval w (mkDerivation K v f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h1 : l 1 = 0 := by
      have he := hl 1 1
      simp only [one_mul, map_one] at he
      exact (add_left_cancel (show l 1 + 0 = l 1 + l 1 by rwa [add_zero])).symm
    rw [show C c = c • (1 : MvPolynomial ι K) by rw [Algebra.smul_def, mul_one]; rfl,
      map_smul, h1, smul_zero, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    rw [hl, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mkDerivation_X,
      map_add, map_mul, map_mul, hf, hv]

/-- The vertical vectors annihilating the linearizations of the ideal
at `w` are spanned by the values of the given polynomial vector fields.
Here `u` indexes the parameter. -/
def VectorSpan [Fintype κ] (I : Ideal (MvPolynomial ι K)) (w : ι → K) (u : ι)
    (V : κ → ι → MvPolynomial ι K) : Prop :=
  ∀ v : ι → K, v u = 0 →
    (∀ f ∈ I, aeval w (mkDerivation K (fun i => C (v i)) f) = 0) →
      ∃ c : κ → K, ∀ j, v j = ∑ i, c i * aeval w (V i j)

/-- Vertical tangent vectors need only agree with a linear combination of
the lifted directions on the selected coordinates. No condition is imposed
on that combination at the other entries, including the matching entries. -/
def VectorSpanOn [Fintype κ] (I : Ideal (MvPolynomial ι K)) (w : ι → K) (u : ι) (b : ι → Bool)
    (V : κ → ι → MvPolynomial ι K) : Prop :=
  ∀ v : ι → K, v u = 0 →
    (∀ f ∈ I, aeval w (mkDerivation K (fun i => C (v i)) f) = 0) →
      ∃ c : κ → K, ∀ j, b j → v j = ∑ i, c i * aeval w (V i j)

/-- Agreement on the selected coordinates suffices for detection on
their ideal. The Leibniz rule and vanishing of that ideal at the point
extend agreement from generators to the entire ideal. -/
theorem detectsAffine_of_vectorSpanOn [Fintype κ]
    (I : Ideal (MvPolynomial ι K)) (w : ι → K) (u : ι) (hu : w u = 0)
    (b : ι → Bool) (V : κ → ι → MvPolynomial ι K) (hspan : VectorSpanOn I w u b V)
    (q : MvPolynomial ι K →ₐ[K] R)
    (hI : ∀ f ∈ I, q f = 0) (e : R →ₐ[K] K) (he : ∀ f, e (q f) = aeval w f)
    (d : κ → Derivation K R R) (hd : ∀ i j, d i (q (X j)) = q (V i j))
    {L : Ideal R} (hgen : Ideal.span (Set.range fun i : {i // b i} => q (X i.val)) = L)
    (hL : L ≤ RingHom.ker e) :
    DetectsAffine (RingHom.ker e) L (q (X u)) d := by
  intro z hz hdz
  by_contra hn
  obtain ⟨l, ht, hne, hl⟩ := exists_vertical_functional e
    (by rw [he, aeval_X, hu]) (hL hz) hn
  let v := fun j => l (q (X j))
  have hc (f : MvPolynomial ι K) :
      l (q f) = aeval w (mkDerivation K (fun j => C (v j)) f) := by
    refine tangent_chain w (l.comp q.toLinearMap) ?_ _ ?_ _
    · intro f g
      change l (q (f * g)) = aeval w f * l (q g) + aeval w g * l (q f)
      rw [map_mul, hl, he, he]
    · intro j
      rw [aeval_C]
      rfl
  obtain ⟨c, hv⟩ := hspan v ht fun f hf => by rw [← hc, hI f hf, map_zero]
  have hsum (r : R) (hr : r ∈ L) : l r = ∑ i, c i * e (d i r) := by
    rw [← hgen] at hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨j, rfl⟩ := hr
      simp only [hd, he]
      exact hv _ j.property
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add, hx, hy, mul_add, Finset.sum_add_distrib]
    | smul a x hx ih =>
      have hx0 : e x = 0 := hL (hgen ▸
        (show x ∈ Ideal.span (Set.range fun i : {i // b i} => q (X i.val)) from hx))
      rw [smul_eq_mul, hl, hx0, zero_mul, add_zero, ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hx0,
        zero_mul, add_zero, mul_left_comm]
  apply hne
  rw [hsum z hz]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hdz i)

/-- The coordinate test implies affine detection after passing to the
quotient by the defining ideal. It suffices to know the lifted derivations
on the coordinate functions. -/
theorem detectsAffine_of_vectorSpan [Fintype κ]
    (I : Ideal (MvPolynomial ι K)) (w : ι → K) (u : ι) (hu : w u = 0)
    (V : κ → ι → MvPolynomial ι K) (hspan : VectorSpan I w u V)
    (q : MvPolynomial ι K →ₐ[K] R) (hq : Function.Surjective q)
    (hI : ∀ f ∈ I, q f = 0) (e : R →ₐ[K] K) (he : ∀ f, e (q f) = aeval w f)
    (d : κ → Derivation K R R) (hd : ∀ i j, d i (q (X j)) = q (V i j))
    {L : Ideal R} (hL : L ≤ RingHom.ker e) :
    DetectsAffine (RingHom.ker e) L (q (X u)) d := by
  intro z hz hdz
  by_contra hn
  obtain ⟨l, ht, hne, hl⟩ := exists_vertical_functional e
    (by rw [he, aeval_X, hu]) (hL hz) hn
  let v := fun j => l (q (X j))
  have hc (f : MvPolynomial ι K) :
      l (q f) = aeval w (mkDerivation K (fun j => C (v j)) f) := by
    refine tangent_chain w (l.comp q.toLinearMap) ?_ _ ?_ _
    · intro f g
      change l (q (f * g)) = aeval w f * l (q g) + aeval w g * l (q f)
      rw [map_mul, hl, he, he]
    · intro j
      rw [aeval_C]
      rfl
  obtain ⟨c, hv⟩ := hspan v ht fun f hf => by rw [← hc, hI f hf, map_zero]
  obtain ⟨f, rfl⟩ := hq z
  have hsum (g : MvPolynomial ι K) : l (q g) = ∑ i, c i * e (d i (q g)) := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      have hs : C a = a • (1 : MvPolynomial ι K) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [hc, hs]
      simp [Derivation.map_one_eq_zero]
    | add f g hf hg =>
      simp only [map_add, hf, hg, mul_add, Finset.sum_add_distrib]
    | mul_X g j hg =>
      rw [map_mul, hl, hg, show l (q (X j)) = _ from hv j, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, hd, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, he (V i j)]
      ring
  apply hne
  rw [hsum]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hdz i)

end SymFun.HookRibbon.OffBlock
