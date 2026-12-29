import StanleyConj.LagrangianValuation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.Integer

/-!
# A bilinear form on the tangent vectors of a variety

Let `B` be a matrix indexed by the coordinates of `ℂ^σ`. For a prime ideal `P` of `ℂ[σ]` with zero
set `Z`, the condition `IsNullOn B P` says that `Σ B_{ab} x_a dx_b` vanishes on `Z`. In terms of
polynomials: if a polynomial vector field `v` is tangent to `Z`, that is, the derivation `X_b ↦ v_b`
maps `P` to itself, then `Σ B_{ab} X_a v_b` lies in `P`.

For a skew matrix `B` and a cone `Z`, this is the condition that `Z` is isotropic for `B`, since the
Euler vector field is tangent to a cone.

* `IsNullOn.transpose` and `IsNullOn.sub_transpose`: if `Σ B_{ab} X_a X_b` also lies in `P`,
  then `IsNullOn` holds for the transpose of `B`, and so for `B - Bᵀ`.
* `IsNullOn.exists_mul_sum_eq_zero`: the condition in terms of derivations with values in an
  algebra. There is one element `c ∉ P` such that `c Σ B_{ab} X_a D(X_b) = 0` for every derivation
  `D` that kills `P`.
* `exists_derivation_of_tangent`: a vector field tangent to `Z` extends to a derivation of every
  field that contains the coordinate ring of `Z`.
-/

open MvPolynomial

namespace UnionCorr.Lagrangian

noncomputable section

variable {σ : Type} [Fintype σ]

/-- The form `Σ B_{ab} x_a dx_b` vanishes on the zero set of the prime ideal `P`: for every
polynomial vector field `v` whose derivation maps `P` to `P`, the polynomial `Σ B_{ab} X_a v_b` lies
in `P`. -/
def IsNullOn (B : σ → σ → ℂ) (P : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ v : σ → MvPolynomial σ ℂ, (∀ f ∈ P, mkDerivation ℂ v f ∈ P) →
    ∑ a, ∑ b, C (B a b) * X a * v b ∈ P

/-- **The chain rule.** For a derivation `D` along `φ` on a polynomial ring,
`D f = Σ_b φ(∂_b f) D(X_b)`. -/
theorem IsDerAlong.apply_eq {S : Type*} [CommRing S] [Algebra ℂ S] {φ : MvPolynomial σ ℂ →ₐ[ℂ] S}
    {D : MvPolynomial σ ℂ →ₗ[ℂ] S} (hD : IsDerAlong φ D) (f : MvPolynomial σ ℂ) :
    D f = ∑ b, φ (pderiv b f) * D (X b) := by
  classical
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [mul_one, map_one φ, one_mul] at h
    exact left_eq_add.1 h
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [← mul_one (C r), ← smul_eq_C_mul, map_smul, h1, smul_zero, smul_eq_C_mul, mul_one]
    simp
  | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    rw [hD, hp, Finset.mul_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        rw [pderiv_X_of_ne (Ne.symm hb)]
        simp
      · simp
    · exact Finset.sum_congr rfl fun b _ => by ring

/-- `(X_b ↦ v_b)` applied to `f` is `Σ_b ∂_b f · v_b`. -/
theorem mkDerivation_eq_sum (v : σ → MvPolynomial σ ℂ) (f : MvPolynomial σ ℂ) :
    mkDerivation ℂ v f = ∑ b, pderiv b f * v b := by
  have h : IsDerAlong (AlgHom.id ℂ (MvPolynomial σ ℂ))
      (mkDerivation ℂ v : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) := fun a b => by
    change mkDerivation ℂ v (a * b) = a * mkDerivation ℂ v b + b * mkDerivation ℂ v a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 := h.apply_eq f
  simpa only [Derivation.coeFn_coe, mkDerivation_X, AlgHom.id_apply] using h1

section Transpose

variable {B : σ → σ → ℂ} {P : Ideal (MvPolynomial σ ℂ)}

/-- If `Σ B_{ab} x_a dx_b` and the function `Σ B_{ab} x_a x_b` vanish on the zero set of `P`, then
so does `Σ B_{ab} x_b dx_a`. -/
theorem IsNullOn.transpose (h : IsNullOn B P) (hq : ∑ a, ∑ b, C (B a b) * X a * X b ∈ P) :
    IsNullOn (fun a b => B b a) P := by
  intro v hv
  have h1 := P.sub_mem (hv _ hq) (h v hv)
  have h2 : mkDerivation ℂ v (∑ a, ∑ b, C (B a b) * X a * X b) - ∑ a, ∑ b, C (B a b) * X a * v b =
      ∑ a, ∑ b, C (B a b) * v a * X b := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz, mkDerivation_X, mkDerivation_X, derivation_C]
    simp only [smul_eq_mul]
    ring
  rw [h2, Finset.sum_comm] at h1
  refine (congrArg (· ∈ P) ?_).mp h1
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- If `Σ B_{ab} x_a dx_b` and the function `Σ B_{ab} x_a x_b` vanish on the zero set of `P`, then
the form of the skew matrix `B - Bᵀ` vanishes there. -/
theorem IsNullOn.sub_transpose (h : IsNullOn B P) (hq : ∑ a, ∑ b, C (B a b) * X a * X b ∈ P) :
    IsNullOn (fun a b => B a b - B b a) P := by
  intro v hv
  have h1 := P.sub_mem (h v hv) (h.transpose hq v hv)
  refine (congrArg (· ∈ P) ?_).mp h1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [C_sub]
  ring

end Transpose

/-- **The form in terms of derivations.** If `Σ B_{ab} x_a dx_b` vanishes on the zero set of the
prime ideal `P`, then there is a polynomial `c ∉ P` such that `φ(c) Σ B_{ab} φ(X_a) D(X_b) = 0` for
every homomorphism `φ` to a `ℂ`-algebra and every derivation `D` along `φ`, if `φ` and `D` are zero
on `P`. In fact `c Σ_a B_{ab} X_a`, as a vector indexed by `b`, is congruent modulo `P` to a
combination of gradients of elements of `P`. -/
theorem IsNullOn.exists_mul_sum_eq_zero {B : σ → σ → ℂ} {P : Ideal (MvPolynomial σ ℂ)}
    [hP : P.IsPrime] (h : IsNullOn B P) :
    ∃ c ∉ P, ∀ (S : Type) [CommRing S] [Algebra ℂ S] (φ : MvPolynomial σ ℂ →ₐ[ℂ] S)
      (D : MvPolynomial σ ℂ →ₗ[ℂ] S), IsDerAlong φ D → (∀ f ∈ P, φ f = 0) → (∀ f ∈ P, D f = 0) →
        φ c * ∑ a, ∑ b, algebraMap ℂ S (B a b) * φ (X a) * D (X b) = 0 := by
  classical
  let E := MvPolynomial σ ℂ ⧸ P
  let L := FractionRing E
  let q : MvPolynomial σ ℂ →+* L := (algebraMap E L).comp (Ideal.Quotient.mk P)
  have hq : ∀ f, q f = 0 ↔ f ∈ P := fun f => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff (algebraMap E L) (IsFractionRing.injective E L)
  -- Common denominators.
  have hden : ∀ {n : Type} [Finite n] (u : n → L),
      ∃ d ∉ P, ∃ w : n → MvPolynomial σ ℂ, ∀ i, q d * u i = q (w i) := by
    intro n _ u
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors E) u
    obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (d : E)
    choose e he using hd
    choose w hw using fun i => Ideal.Quotient.mk_surjective (e i)
    refine ⟨d', fun hmem => ?_, w, fun i => ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, hd'] at hmem
      exact nonZeroDivisors.coe_ne_zero d hmem
    · change algebraMap E L (Ideal.Quotient.mk P d') * u i =
        algebraMap E L (Ideal.Quotient.mk P (w i))
      rw [hd', hw, he]
      exact (Algebra.smul_def _ _).symm
  let θ : σ → L := fun b => ∑ a, q (C (B a b) * X a)
  let grad : MvPolynomial σ ℂ → σ → L := fun f b => q (pderiv b f)
  have hθ : θ ∈ Submodule.span L (grad '' (P : Set (MvPolynomial σ ℂ))) := by
    by_contra hθ
    obtain ⟨F, hF, hle⟩ := Submodule.exists_le_ker_of_notMem hθ
    have hFsum : ∀ w : σ → L, F w = ∑ b, w b * F (Pi.single b 1) := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, smul_eq_mul]
    obtain ⟨d, hd, v, hv⟩ := hden fun b => F (Pi.single b 1)
    have hv' : ∀ w : σ → MvPolynomial σ ℂ,
        q (∑ b, w b * v b) = q d * F fun b => q (w b) := by
      intro w
      rw [hFsum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, ← hv]
      ring
    have h1 := h v fun f hf => by
      rw [← hq, mkDerivation_eq_sum, hv']
      have : F (grad f) = 0 := hle (Submodule.subset_span ⟨f, hf, rfl⟩)
      rw [show (fun b => q (pderiv b f)) = grad f from rfl, this, mul_zero]
    have h2 : ∑ a, ∑ b, C (B a b) * X a * v b = ∑ b, (∑ a, C (B a b) * X a) * v b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    rw [h2, ← hq, hv'] at h1
    have h3 : (fun b => q (∑ a, C (B a b) * X a)) = θ := funext fun b => map_sum q _ _
    rw [h3] at h1
    exact (mul_eq_zero.1 h1).elim (fun h0 => hd ((hq d).1 h0)) hF
  obtain ⟨n, l, g, hg⟩ := Submodule.mem_span_set'.1 hθ
  choose f hfP hf using fun i => (g i).2
  obtain ⟨c, hc, w, hw⟩ := hden l
  refine ⟨c, hc, fun S _ _ φ D hD hφP hDP => ?_⟩
  have hkey : ∀ b, c * (∑ a, C (B a b) * X a) - ∑ i, w i * pderiv b (f i) ∈ P := by
    intro b
    rw [← hq, map_sub, sub_eq_zero, map_mul, map_sum, map_sum]
    have h1 : θ b = ∑ i, l i * q (pderiv b (f i)) := by
      rw [← hg, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hf i]
    change q c * θ b = _
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ← hw]
    ring
  have hkey' : ∀ b, φ c * ∑ a, algebraMap ℂ S (B a b) * φ (X a) =
      ∑ i, φ (w i) * φ (pderiv b (f i)) := by
    intro b
    have h1 := hφP _ (hkey b)
    rw [map_sub, sub_eq_zero, map_mul, map_sum, map_sum] at h1
    simpa only [map_mul, algHom_C] using h1
  calc φ c * ∑ a, ∑ b, algebraMap ℂ S (B a b) * φ (X a) * D (X b)
      = ∑ b, (φ c * ∑ a, algebraMap ℂ S (B a b) * φ (X a)) * D (X b) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, mul_assoc]
    _ = ∑ i, φ (w i) * D (f i) := by
        simp only [hkey', Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hD.apply_eq (f i), Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hDP _ (hfP i), mul_zero]

omit [Fintype σ] in
/-- **Extension of a tangent vector field.** Let `χ` be a homomorphism from `ℂ[σ]` to a field `κ`
with kernel `Q`, and let `v` be a polynomial vector field whose derivation maps `Q` to itself. Then
there is a derivation `δ` of `κ` over `ℂ` with `δ(χ(f)) = χ(v f)` for every polynomial `f`.

The homomorphism `f ↦ χ(f) + ε χ(v f)` to the dual numbers factors through `ℂ[σ] / Q`. Since `κ` is
formally smooth over `ℂ[σ] / Q`, the identity of `κ` lifts to a homomorphism from `κ` to the dual
numbers, and its second component is `δ`. -/
theorem exists_derivation_of_tangent {κ : Type} [Field κ] [Algebra ℂ κ]
    (χ : MvPolynomial σ ℂ →ₐ[ℂ] κ) (v : σ → MvPolynomial σ ℂ)
    (hv : ∀ f, χ f = 0 → χ (mkDerivation ℂ v f) = 0) :
    ∃ δ : Derivation ℂ κ κ, ∀ f, δ (χ f) = χ (mkDerivation ℂ v f) := by
  let Q : Ideal (MvPolynomial σ ℂ) := RingHom.ker χ
  have hQ : Q.IsPrime := RingHom.ker_isPrime χ
  let E := MvPolynomial σ ℂ ⧸ Q
  let D : MvPolynomial σ ℂ →+* DualNumber κ :=
    { toFun := fun f => TrivSqZeroExt.inl (χ f) + TrivSqZeroExt.inr (χ (mkDerivation ℂ v f))
      map_one' := by
        rw [map_one, Derivation.map_one_eq_zero, map_zero, TrivSqZeroExt.inr_zero, add_zero,
          TrivSqZeroExt.inl_one]
      map_mul' := fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, TrivSqZeroExt.snd_add,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, op_smul_eq_smul,
            zero_add, add_zero]
      map_zero' := by
        rw [map_zero, map_zero, map_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
      map_add' := fun a b => by
        rw [map_add, map_add, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
        abel }
  have hDf : ∀ f, (D f).fst = χ f := fun f => by
    change (TrivSqZeroExt.inl (χ f) + TrivSqZeroExt.inr (χ (mkDerivation ℂ v f))).fst = _
    simp
  have hDs : ∀ f, (D f).snd = χ (mkDerivation ℂ v f) := fun f => by
    change (TrivSqZeroExt.inl (χ f) + TrivSqZeroExt.inr (χ (mkDerivation ℂ v f))).snd = _
    simp
  let ι : E →+* κ := Ideal.Quotient.lift Q (χ : MvPolynomial σ ℂ →+* κ) fun f hf => hf
  let ρ : E →+* DualNumber κ := Ideal.Quotient.lift Q D fun f hf =>
    TrivSqZeroExt.ext ((hDf f).trans hf) ((hDs f).trans (hv f hf))
  let : Algebra E κ := ι.toAlgebra
  let : Algebra E (DualNumber κ) := ρ.toAlgebra
  have hι : Function.Injective (algebraMap E κ) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have : FaithfulSMul E κ := (faithfulSMul_iff_algebraMap_injective E κ).2 hι
  let L := FractionRing E
  let : Algebra L κ := FractionRing.liftAlgebra E κ
  have : IsScalarTower E L κ := FractionRing.isScalarTower_liftAlgebra E κ
  have : CharZero E := charZero_of_injective_algebraMap (R := ℂ)
    (algebraMap ℂ E).injective
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective E L)
  have : Algebra.FormallySmooth L κ := formallySmooth_of_charZero L κ
  have : Algebra.FormallySmooth E L := .of_isLocalization (nonZeroDivisors E)
  have : Algebra.FormallySmooth E κ := .comp E L κ
  let g : DualNumber κ →ₐ[E] κ :=
    { (TrivSqZeroExt.fstHom κ κ κ : DualNumber κ →+* κ) with
      commutes' := fun x => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact hDf f }
  have hg : ∀ x, g x = x.fst := fun x => rfl
  have hgs : Function.Surjective g := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hnil : IsNilpotent (RingHom.ker (g : DualNumber κ →+* κ)) := by
    refine ⟨2, le_bot_iff.1 ((pow_two (RingHom.ker (g : DualNumber κ →+* κ))).le.trans
      (Ideal.mul_le.2 fun x hx y hy => ?_))⟩
    rw [Ideal.mem_bot]
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, hx', zero_mul, TrivSqZeroExt.fst_zero]
    · rw [TrivSqZeroExt.snd_mul, hx', hy', TrivSqZeroExt.snd_zero]
      simp
  let s : κ →ₐ[E] DualNumber κ :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id E κ) g hgs hnil
  have hs : ∀ r, (s r).fst = r := fun r =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id E κ) g hgs hnil r
  have hsχ : ∀ f, (s (χ f)).snd = χ (mkDerivation ℂ v f) := by
    intro f
    have h1 := s.commutes (Ideal.Quotient.mk Q f)
    exact (congrArg TrivSqZeroExt.snd h1).trans (hDs f)
  have hsC : ∀ r : ℂ, (s (algebraMap ℂ κ r)).snd = 0 := by
    intro r
    have h1 := hsχ (C r)
    rwa [algHom_C, derivation_C, map_zero] at h1
  refine ⟨Derivation.mk'
    { toFun := fun r => (s r).snd
      map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r a => by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hsC, hs, hs, smul_zero, add_zero,
          smul_eq_mul, RingHom.id_apply, Algebra.smul_def] } ?_, hsχ⟩
  intro a b
  change (s (a * b)).snd = a • (s b).snd + b • (s a).snd
  rw [map_mul, TrivSqZeroExt.snd_mul, hs, hs, op_smul_eq_smul]

end

end UnionCorr.Lagrangian
