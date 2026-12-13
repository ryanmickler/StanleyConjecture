import StanleyConj.SmoothHornTranslation
import Mathlib.RingTheory.Nullstellensatz

/-!
# Polynomial vector fields on closed sets

We use an algebraic form of the separation argument of §3, Lemma 4 in
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). A derivation preserving
an ideal also preserves its radical over ℂ. At a point where the derivative
of a polynomial is nonzero the polynomial therefore cannot vanish on the
entire closed set. This argument will be applied to a point and two tangent
vectors, so that the chosen pair still detects failure of isotropy.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn.Flow
open MvPolynomial WGA
variable {σ : Type} [Fintype σ]

/-- Coordinate ring of an affine space indexed by `σ`. -/
abbrev Poly (σ : Type) := MvPolynomial σ ℂ

/-- Differentiation along a polynomial vector field. -/
def along (H : σ → Poly σ) (f : Poly σ) : Poly σ :=
  ∑ i, pderiv i f * H i

/-- Evaluating the derivative agrees with the chart differential on
the value of the field. -/
theorem eval_along (H : σ → Poly σ) (p : σ → ℂ) (f : Poly σ) :
    eval p (along H f) = derivAt p f (eval p ∘ H) := by
  simp [along, derivAt_apply]

/-- The field differentiates sums term by term. -/
theorem along_add (H : σ → Poly σ) (f g : Poly σ) :
    along H (f+g) = along H f + along H g := by
  simp [along, add_mul, Finset.sum_add_distrib]

/-- The product rule for the polynomial vector field. -/
theorem along_mul (H : σ → Poly σ) (f g : Poly σ) :
    along H (f*g) = along H f * g + f * along H g := by
  simp only [along, pderiv_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A coordinate differentiates to the corresponding component. -/
theorem along_X (H : σ → Poly σ) (i : σ) : along H (X i) = H i := by
  classical
  simp [along, pderiv_X, Pi.single_apply]

/-- Constants differentiate to zero. -/
theorem along_C (H : σ → Poly σ) (a : ℂ) : along H (C a) = 0 := by
  simp [along]

/-- A field preserves the ideal when it differentiates every equation
into the same ideal. -/
def Stable (H : σ → Poly σ) (J : Ideal (Poly σ)) : Prop :=
  ∀ f ∈ J, along H f ∈ J

/-- It suffices to check stability on the given generators of an ideal. -/
theorem stable_span {H : σ → Poly σ} {S : Set (Poly σ)}
    (h : ∀ f ∈ S, along H f ∈ Ideal.span S) : Stable H (Ideal.span S) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp [along]
  | add x y _ _ hx hy => rw [along_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, along_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ ih)

/-- Differentiating a positive power in a stable ideal removes one
factor and inserts the derivative. Characteristic zero allows division
by the exponent. -/
theorem Stable.pow_mul {H : σ → Poly σ} {J : Ideal (Poly σ)} (h : Stable H J)
    {f : Poly σ} {n : ℕ} (hf : f ^ (n+1) ∈ J) :
    f ^ n * along H f ∈ J := by
  have he : along H (f ^ (n+1)) = C (↑(n+1 : ℕ) : ℂ) * (f ^ n * along H f) := by
    simp only [along, pderiv_pow, Nat.add_sub_cancel, map_natCast, Finset.mul_sum, mul_assoc]
  have hh := h _ hf
  rw [he] at hh
  have hne : (↑(n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hm := J.mul_mem_left (C (↑(n+1 : ℕ) : ℂ)⁻¹) hh
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hm

/-- At every zero of a stable ideal the field kills every polynomial
in the radical. If `f^(n+2)` is in the ideal, the product of `f` with
its derivative has power `n+1` in the ideal. Its derivative at the point
is the square of the original derivative. -/
theorem Stable.eval_radical {H : σ → Poly σ} {J : Ideal (Poly σ)} (h : Stable H J)
    {p : σ → ℂ} (hp : p ∈ zeroLocus ℂ J) {f : Poly σ} (hf : f ∈ J.radical) :
    eval p (along H f) = 0 := by
  have hz : ∀ g ∈ J, eval p g = 0 := mem_zeroLocus_iff.mp hp
  obtain ⟨n,hn⟩ := hf
  induction n generalizing f with
  | zero =>
    rw [pow_zero] at hn
    exact hz _ (J.eq_top_iff_one.mpr hn ▸ Submodule.mem_top)
  | succ n ih =>
    have ha := h.pow_mul hn
    cases n with
    | zero => rw [pow_zero, one_mul] at ha; exact hz _ ha
    | succ k =>
      have hb : (f * along H f) ^ (k+1) ∈ J := by
        rw [mul_pow, pow_succ (along H f), ← mul_assoc, mul_comm _ (along H f)]
        convert J.mul_mem_right (along H f ^ k) ha using 1
        ring
      have hh := ih hb
      have h0 : eval p f = 0 := by
        have ht := hz _ hn
        rw [map_pow] at ht
        exact eq_zero_of_pow_eq_zero ht
      rw [along_mul, map_add, map_mul, map_mul, h0, zero_mul, add_zero] at hh
      exact mul_self_eq_zero.mp hh

/-- If a function has nonzero derivative at a zero of a stable ideal,
it is nonzero at some complex point of that closed set. This is the
only existence assertion required in place of a local flow. -/
theorem Stable.exists_ne {H : σ → Poly σ} {J : Ideal (Poly σ)} (h : Stable H J)
    {p : σ → ℂ} (hp : p ∈ zeroLocus ℂ J) {f : Poly σ} (hf : eval p (along H f) ≠ 0) :
    ∃ q ∈ zeroLocus ℂ J, eval q f ≠ 0 := by
  by_contra! hq
  apply hf
  apply h.eval_radical hp
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact mem_vanishingIdeal_iff.mpr hq

/-- Polynomial substitutions intertwining two fields on coordinates
intertwine differentiation of every polynomial. -/
theorem along_subst {τ : Type} [Fintype τ] (H : σ → Poly σ) (G : τ → Poly τ)
    (a : σ → Poly τ) (ha : ∀ i, along G (a i) = aeval a (H i)) (f : Poly σ) :
    along G (aeval a f) = aeval a (along H f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [along_C]
  | add p q ih jh => rw [map_add, along_add, ih, jh, along_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, aeval_X, along_mul, ih, ha, along_mul, along_X, map_add, map_mul,
      map_mul, aeval_X]

/-- A coordinate subspace is specified by the indices required to vanish. -/
def fixed (F : σ → Prop) : Set (σ → ℂ) := {p | ∀ i, F i → p i = 0}

/-- A field taking values in the coordinate subspace at all of its points
preserves its vanishing ideal. We project away the constrained coordinates. -/
theorem stable_fixed {H : σ → Poly σ} {F : σ → Prop}
    (h : ∀ p ∈ fixed F, (eval p ∘ H) ∈ fixed F) :
    Stable H (vanishingIdeal ℂ (fixed F)) := by
  classical
  let a : σ → Poly σ := fun i => if F i then 0 else X i
  let G : σ → Poly σ := fun i => aeval a (H i)
  have he (p : σ → ℂ) (f : Poly σ) : eval p (aeval a f) = eval (eval p ∘ a) f := by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q ih jh => simp only [map_add, ih, jh]
    | mul_X p i ih => simp only [map_mul, ih, aeval_X, eval_X, Function.comp_apply]
  have hs (p : σ → ℂ) : (eval p ∘ a) ∈ fixed F := by
    intro i hi
    simp [a, hi]
  have ha (i : σ) : along G (a i) = aeval a (H i) := by
    by_cases hi : F i
    · apply MvPolynomial.funext
      intro p
      rw [he]
      have hz : eval (eval p ∘ a) (H i) = 0 := h _ (hs p) _ hi
      simp [a, hi, along, hz]
    · rw [show a i = X i by simp [a,hi], along_X]
  intro f hf
  have hz : aeval a f = 0 := MvPolynomial.funext fun p => by
    rw [he, map_zero]
    exact mem_vanishingIdeal_iff.mp hf _ (hs p)
  rw [mem_vanishingIdeal_iff]
  intro p hp
  have hep : eval p ∘ a = p := by
    funext i
    by_cases hi : F i
    · simp [a, hi, hp i hi]
    · simp [a, hi]
  change eval p (along H f) = 0
  rw [← show eval p (aeval a (along H f)) = _ from (he p _).trans
      (congrArg (fun x => eval x (along H f)) hep),
    ← along_subst H G a ha, hz]
  simp [along]

end UnionCorr.StanleySmooth.Horn.Flow
