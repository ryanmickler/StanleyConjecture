import StanleyConj.HookRibbonCharacterMinimum
import StanleyConj.HookRibbonFaceCharacter
import StanleyConj.HookRibbonBooleanIntervals

/-!
# Positivity of the equivariant circular K-polynomial from Boolean intervals

The Euler product for a linear equation of inverse character `v⁻¹` equals
`-v⁻¹ (1 - v)`. In a shelling the same operation on sites outside a facet gives
a common sign when the number of inverse characters outside the facet is fixed.

The argument applies to any number of torus directions in the chamber. It uses
the squarefree initial ideal and a Boolean interval partition of the complex. It requires
neither the physical Hilbert character identity nor the formula expressing the
Macdonald coefficient in terms of the active factor.

The ground set, matrix weights and rank bounds are those of `HookRibbonCircular`
and `HookRibbonFaceCharacter`. The shelling source is `mixed_hook_tours.md`,
Theorem 8, at `6a9e64d`. The initial ideal and the partition are explicit
hypotheses here. They are proved in all ranks as
`pivotSquarefreeInitial_holds` and `circularIntervals_holds`.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Finset Circular Shelling

variable {σ : Type} [Fintype σ] {p a b N : ℕ}

/-- Multiplication by a common sign and Laurent character changes only the
normalizing factor. -/
theorem PositiveNormalization.mul_signed {G : Rat σ} (h : PositiveNormalization N G)
    (s : ℕ) (z : σ → ℤ) : PositiveNormalization N ((-1) ^ s * laurent z * G) := by
  rcases h with hz | ⟨s', z', P, rfl, hh, hm⟩
  · left
    rw [hz, mul_zero]
  · refine Or.inr ⟨s + s', z + z', P, ?_, hh, hm⟩
    rw [pow_add, laurent_add]
    ring

/-- The linear equations have weights `w i` on the oriented side. If `rev i`,
the actual linear equation has the inverse character. -/
def linearProduct {E : Type*} (S : Finset E) (w : E → σ →₀ ℕ) (rev : E → Bool) : Rat σ :=
  ∏ i ∈ S, (1 - if rev i then (character (w i))⁻¹ else character (w i))

omit [Fintype σ] in
/-- The inverse of a nonzero monomial gives a single signed monomial correction. -/
theorem inverse_factor (u : Rat σ) (hu : u ≠ 0) : 1 - u⁻¹ = -u⁻¹ * (1 - u) := by
  field_simp
  ring

/-- Reorienting the linear Euler product costs a single signed Laurent monomial. -/
theorem linearProduct_eq {E : Type*} (S : Finset E) (w : E → σ →₀ ℕ) (rev : E → Bool) :
    ∃ (s : ℕ) (z : σ → ℤ), linearProduct S w rev =
      (-1) ^ s * laurent z * ∏ i ∈ S, (1 - character (w i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp [linearProduct, laurent]⟩
  | insert i S hi ih =>
    obtain ⟨s, z, hz⟩ := ih
    unfold linearProduct at hz ⊢
    rw [prod_insert hi, hz, prod_insert hi]
    cases rev i with
    | false =>
      exact ⟨s, z, by simp only [Bool.false_eq_true, ↓reduceIte]; ring⟩
    | true =>
      let r : σ → ℤ := fun j => w i j
      have hiw : laurent (-r) = (character (w i))⁻¹ := by
        rw [← laurent_nat]
        simp only [r, laurent, Pi.neg_apply, zpow_neg, prod_inv_distrib]
      refine ⟨s + 1, -r + z, ?_⟩
      simp only [↓reduceIte]
      rw [inverse_factor _ (character_ne_zero _), laurent_add, hiw, pow_succ]
      ring

/-- The exponent vector of an oriented site after applying the chamber map. -/
def Chamber.siteWeight (c : Chamber σ p) (e : Site p) : σ →₀ ℕ :=
  ∑ v, siteExp e v • c.exponent v

omit [Fintype σ] in
/-- The lifted variables recover the stated oriented character at every matrix site. -/
theorem Chamber.siteWeight_eq (c : Chamber σ p) (e : Site p) :
    character (c.siteWeight e) = mono c.values (siteExp e) :=
  (mono_character c.exponent (siteExp e)).symm

omit [Fintype σ] in
/-- Physical plane degrees force every oriented matrix character to be nonconstant. -/
theorem Chamber.siteWeight_ne_zero (c : Chamber σ p) (e : Site p) : c.siteWeight e ≠ 0 := by
  intro h
  apply c.admissible.mono_ne_one (siteExp e) (siteExp_ne e)
  rw [← c.siteWeight_eq, h, character_zero]

/-- After restriction to the chamber, the integral shift of an interval is the sum
of its signed exponents times the respective variable weights. -/
def Chamber.integralWeight (c : Chamber σ p) (u : HookVar p → ℤ) (j : σ) : ℤ :=
  ∑ v, (c.exponent v j : ℤ) * u v

/-- Evaluation of a Laurent monomial commutes with restriction to the chamber. -/
theorem Chamber.zmono_eq (c : Chamber σ p) (u : HookVar p → ℤ) :
    zmono c.values u = laurent (c.integralWeight u) := by
  simp only [zmono, Chamber.values, ← laurent_nat, laurent, ← prod_zpow, Chamber.integralWeight]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  simp only [← zpow_mul]
  induction (univ : Finset (HookVar p)) using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [prod_insert hv, sum_insert hv, zpow_add₀ (indet_ne_zero _), ih]

/-- For the ranks `a+b+1=p`, evaluate the matrix K-polynomial at the character
ratios of the chamber. -/
def matrixK (a b : ℕ) (c : Chamber σ (a+b+1)) : Rat σ :=
  matrixNumerator a b (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values)

/-- The sign in the shelling formula counts negative matrix sites outside each facet. -/
def negativeCount (a b : ℕ) := (a+b+1) * (a+b+1) - ((a+b+1).choose 2 + b)

/-- Character formula for an unordered partition into Boolean intervals.
Only the number of negative sites outside a facet has to be constant.
The bound on their total number enters the positivity statement. -/
theorem interval_character (c : Chamber σ p) {n s : ℕ}
    {F R : Fin n → Finset (Site p)} (hs : BooleanIntervals R F)
    (hneg : ∀ k, negOutside sitePos (F k) = s) :
    ∑ S ∈ faces F, faceTerm (signedChar sitePos siteExp c.values) S =
      (-1) ^ s * ∑ k : Fin n,
        laurent (c.integralWeight (shift sitePos siteExp (R k) (F k))) *
          ∏ e ∈ univ \ F k, (1 - character (c.siteWeight e)) := by
  rw [hs.sum_faces, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalTerm_signed sitePos siteExp c.admissible.ne_zero, c.zmono_eq, hneg k, mul_assoc]
  simp only [c.siteWeight_eq]

/-- Given Boolean intervals, the counts of omitted sites and inverse
weights determine the sign and the order of the differences. This form
applies to ordinary and residual rank sums. -/
theorem interval_character_positive (c : Chamber σ p)
    {Δ : Finset (Finset (Site p))} (hp : FacetIntervals Δ)
    {d s : ℕ} (hcnt : ∀ F ∈ Δ, (univ \ F).card = d ∧ negOutside sitePos F = s)
    {E : Type*} [Fintype E] (w : E → σ →₀ ℕ) (rev : E → Bool) (hw : ∀ i, w i ≠ 0)
    (hc : Fintype.card E + d = 2*N) :
    PositiveNormalization N (linearProduct univ w rev *
      ∑ S ∈ Δ.biUnion powerset, faceTerm (signedChar sitePos siteExp c.values) S) := by
  classical
  obtain ⟨_, z, hz⟩ := linearProduct_eq univ w rev
  rw [hz, mul_assoc]
  apply PositiveNormalization.mul_signed
  obtain ⟨n, F, R, hF, hs⟩ := hp
  have hcount (k : Fin n) := hcnt (F k) (hF ▸ mem_image_of_mem F (mem_univ k))
  let W : E ⊕ Site p → σ →₀ ℕ := Sum.elim w c.siteWeight
  let B (k : Fin n) := (univ : Finset E).disjSum (univ \ F k)
  let U (k : Fin n) := c.integralWeight (shift sitePos siteExp (R k) (F k))
  refine positiveNormalization_of_sum s U W B ?_ ?_ ?_
  · rintro (i | e)
    · exact hw i
    · exact c.siteWeight_ne_zero e
  · intro k
    dsimp only [B]
    rw [card_disjSum, card_univ, (hcount k).1, hc]
  · have he : Δ.biUnion powerset = faces F := by rw [← hF, Finset.image_biUnion]; rfl
    rw [he, interval_character c hs (fun k => (hcount k).2), mul_left_comm]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    dsimp only [B]
    rw [prod_disjSum, mul_left_comm]
    rfl

/-- A shelling of the stated squarefree initial complex expands the matrix K-polynomial
with a common sign and a Laurent character per facet. -/
theorem matrixK_eq_sum (c : Chamber σ (a+b+1)) (hi : CircularSquarefreeInitial a b)
    {n : ℕ} {F : Fin n → Finset (Site (a+b+1))} (hF : univ.image F = circularFacets a b)
    (hs : IsShelling F) :
    matrixK a b c = (-1) ^ negativeCount a b * ∑ k : Fin n,
      laurent (c.integralWeight (shift sitePos siteExp (restriction F k) (F k))) *
        ∏ e ∈ univ \ F k, (1 - character (c.siteWeight e)) := by
  rw [matrixK, hi.matrixNumerator_eq c.admissible, ← faces_eq_circularFaces hF]
  exact interval_character c hs.intervals (fun k => (card_outside
    (show F k ∈ circularFacets a b from hF ▸ mem_image_of_mem F (mem_univ k))).2)

/-- Positivity for the ordinary circular character follows from a partition
with facet upper ends, even without an order on those intervals. -/
theorem matrixK_linear_positive_of_intervals (c : Chamber σ (a+b+1))
    (hi : CircularSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b))
    {E : Type*} [Fintype E] (w : E → σ →₀ ℕ) (rev : E → Bool) (hw : ∀ i, w i ≠ 0)
    (hc : Fintype.card E + ((a+b+1)^2+1) = 2*N) :
    PositiveNormalization N (linearProduct univ w rev * matrixK a b c) := by
  rw [matrixK, hi.matrixNumerator_eq c.admissible]
  exact interval_character_positive c hp (fun _ hf => card_outside hf) w rev hw hc

/-- **Positivity with all linear directions included.** Suppose the initial ideal is
the indicated squarefree ideal and the facets admit a shelling. For an arbitrary
finite number of torus directions obeying the oriented inequalities, multiply the
matrix K-polynomial by the actual Euler factors of the linear equations, including
the inverse characters. After the common sign and the lowest Laurent powers are
removed, the product has a mixed difference expansion of order `2N`.

The proof uses exactly `p²+1` matrix factors in every term. The remaining `2N-p²-1`
linear factors are arbitrary nonconstant oriented monomials or their inverses. -/
theorem matrixK_linear_positive (c : Chamber σ (a+b+1)) (hi : CircularSquarefreeInitial a b)
    (hS : CircularShelling a b) {E : Type*} [Fintype E] (w : E → σ →₀ ℕ)
    (rev : E → Bool) (hw : ∀ i, w i ≠ 0)
    (hc : Fintype.card E + ((a+b+1)^2+1) = 2*N) :
    PositiveNormalization N (linearProduct univ w rev * matrixK a b c) :=
  matrixK_linear_positive_of_intervals c hi hS.intervals w rev hw hc

/-- In the smooth case all `2N` factors are linear, with independent choices of
orientation. No assumption about an initial ideal or a shelling occurs. -/
theorem linearProduct_positive {E : Type*} [Fintype E] (w : E → σ →₀ ℕ)
    (rev : E → Bool) (hw : ∀ i, w i ≠ 0) (hc : Fintype.card E = 2*N) :
    PositiveNormalization N (linearProduct univ w rev) := by
  obtain ⟨_, z, hz⟩ := linearProduct_eq univ w rev
  rw [hz]
  apply PositiveNormalization.mul_signed
  refine positiveNormalization_of_sum 0 (fun _ : Unit => 0) w (fun _ => univ) hw
    (fun _ => hc) ?_
  simp [laurent]

end SymFun.HookRibbon.Characters
