import StanleyConj.MacdonaldRouteFibre
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The simple pole of an individual route fibre

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §3, Theorem 3.
Use the signed block and edge weights of `MacdonaldFlowWeights`. A
translation by one unit along a route preserves the active positions
after the first positive translate. Every later coefficient has the
same ratio, including when the block weight vanishes. We clear this
fibre as a formal power series. Different routes can have coincident
walls after specialization, so this is a statement about one fibre.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

namespace Route

open Classical

variable {n R d : ℕ}

/-- The multiplier per added unit after an edge is already positive.
Type A uses z, type B uses u and the boundary uses one. -/
def edgeRatio : Forward n R 0 → QQt
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr (.inl (_, false))) => z
  | .inr (.inr (.inl (_, true))) => u
  | .inr (.inr (.inr (_, _, a))) => Fin.elim0 a

/-- Increasing an already active edge changes only its monomial. The
same equality holds on a forbidden B edge because both sides vanish. -/
theorem edgeWeight_add (κ : YoungDiagram) (e : Forward n R 0)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a = 0 → b = 0) :
    edgeWeight κ e (a+b) = edgeWeight κ e a * edgeRatio e ^ b.toNat := by
  by_cases hz : b = 0
  · simp [hz]
  have h : a ≠ 0 := mt hs hz
  have h' : a+b ≠ 0 := by omega
  have he : (a+b).toNat - 1 = (a.toNat-1) + b.toNat := by omega
  have he' : (a+b).toNat = a.toNat + b.toNat := by omega
  rcases e with ⟨j,k⟩ | ⟨k,i⟩ | ⟨p,b'⟩ | ⟨_,_,a'⟩
  · simp [edgeWeight, edgeRatio, h', h]
  · simp [edgeWeight, edgeRatio, h', h]
  · cases b'
    · simp [edgeWeight, edgeRatio, h', h, he, pow_add, mul_assoc]
    · simp only [edgeWeight, edgeRatio, ite_eq_right h', ite_eq_right h]
      split <;> simp [he', pow_add, mul_assoc]
  · exact Fin.elim0 a'

/-- When the added vector uses only positive edges of f, the vanishing
of each throughput is unchanged. -/
theorem throughput_zero_iff {f g : Flow n R 0} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) (hs : ∀ e, f e = 0 → g e = 0) (a : Fin R) :
    throughput (f+g) a = 0 ↔ throughput f a = 0 := by
  unfold throughput
  simp only [Pi.add_apply, sum_eq_zero_iff_of_nonneg (fun e _ => add_nonneg (hf e) (hg e)),
    sum_eq_zero_iff_of_nonneg (fun e _ => hf e)]
  exact forall_congr' fun e => forall_congr' fun _ =>
    ⟨fun h => by have := hf e; have := hg e; omega, fun h => by rw [h, hs e h, zero_add]⟩

/-- Every block retains its active count when the edge support is fixed. -/
theorem active_add (κ : YoungDiagram) (i : ℕ) {f g : Flow n R 0}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) (hs : ∀ e, f e = 0 → g e = 0) :
    activeCount κ i (f+g) = activeCount κ i f := by
  have he (a : Fin R) : 0 < throughput (f+g) a ↔ 0 < throughput f a := by
    have h := throughput_zero_iff hf hg hs a
    have h1 : 0 ≤ throughput f a := sum_nonneg fun e _ => hf e
    have h2 : 0 ≤ throughput (f+g) a := sum_nonneg fun e _ => add_nonneg (hf e) (hg e)
    omega
  simp [activeCount, he]

/-- The internal and boundary monomial by which a word term changes
when g is added without changing the support. -/
def character (X Z : Fin n → QQt) (g : Flow n R 0) :=
  (∏ e, edgeRatio e ^ (g e).toNat) * kernel X Z (margins g)

/-- Additive margins give multiplicative boundary monomials, even
when some endpoint variable is zero. -/
theorem kernel_add (X Z : Fin n → QQt) {f g : Flow n R 0}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) :
    kernel X Z (margins (f+g)) = kernel X Z (margins f) * kernel X Z (margins g) := by
  have hp (T : Finset (Forward n R 0)) (x : QQt) :
      x ^ (∑ e ∈ T, (f+g) e).toNat =
        x ^ (∑ e ∈ T, f e).toNat * x ^ (∑ e ∈ T, g e).toNat := by
    have ha : 0 ≤ ∑ e ∈ T, f e := sum_nonneg fun e _ => hf e
    have hb : 0 ≤ ∑ e ∈ T, g e := sum_nonneg fun e _ => hg e
    simp only [Pi.add_apply, sum_add_distrib, ← pow_add]
    congr 1
    omega
  simp only [kernel, margins, hp, prod_mul_distrib]
  ac_rfl

/-- The actual signed word term factors on a fixed support. -/
theorem term_add (κ : YoungDiagram) (X Z : Fin n → QQt) {f g : Flow n R 0}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) (hs : ∀ e, f e = 0 → g e = 0) :
    wordWeight κ (f+g) * kernel X Z (margins (f+g)) =
      wordWeight κ f * kernel X Z (margins f) * character X Z g := by
  rw [kernel_add X Z hf hg]
  simp only [wordWeight, throughput_zero_iff hf hg hs, active_add κ _ hf hg hs]
  split
  · have he (e : Forward n R 0) : edgeWeight κ e ((f+g) e) =
        edgeWeight κ e (f e) * edgeRatio e ^ (g e).toNat :=
      edgeWeight_add κ e (hf e) (hg e) (hs e)
    simp only [he, prod_mul_distrib, character]
    ac_rfl
  · simp

variable (P : Route n R d)

/-- Unit flow along the route. -/
def unitFlow : Flow n R 0 := P.restore 0 (fun _ => 1)

/-- The t-th point in the integral fibre, beginning at its minimum. -/
def translate (f : Flow n R 0) (t : ℕ) : Flow n R 0 :=
  P.restore f (fun h => P.base f h + t)

/-- Successive translates differ by the unit flow. -/
theorem translate_succ (f : Flow n R 0) (t : ℕ) :
    P.translate f (t+1) = P.translate f t + P.unitFlow := by
  ext e
  by_cases h : e ∈ Set.range P.edge
  · obtain ⟨i,rfl⟩ := h
    simp [translate, unitFlow, restore_on, add_assoc]
  · simp [translate, unitFlow, P.restore_off _ _ _ h]

/-- Every translate is nonnegative at all edges. -/
theorem translate_nonneg {f : Flow n R 0} (hf : P.Projected f) (t : ℕ)
    (e : Forward n R 0) : 0 ≤ P.translate f t e := by
  by_cases h : e ∈ Set.range P.edge
  · obtain ⟨i,rfl⟩ := h
    rw [translate, restore_on]
    exact add_nonneg (hf.1 _) (add_nonneg (P.base_nonneg f _) (by positivity))
  · rw [translate, P.restore_off _ _ _ h]
    exact hf.1 e

/-- The labelled boundary monomial times the existing edge and block
weights on the t-th translate. -/
def term (κ : YoungDiagram) (X Z : Fin n → QQt) (f : Flow n R 0) (t : ℕ) :=
  wordWeight κ (P.translate f t) * kernel X Z (margins (P.translate f t))

/-- Starting with the first positive translate, multiplication by the
unit character gives the next coefficient, even for a forbidden word. -/
theorem term_succ {f : Flow n R 0} (hf : P.Projected f) (κ : YoungDiagram)
    (X Z : Fin n → QQt) (t : ℕ) :
    P.term κ X Z f (t+2) = P.term κ X Z f (t+1) * character X Z P.unitFlow := by
  have hu (e : Forward n R 0) : 0 ≤ P.unitFlow e := by
    by_cases h : e ∈ Set.range P.edge
    · obtain ⟨i,rfl⟩ := h
      simp [unitFlow, restore_on]
    · simp [unitFlow, P.restore_off _ _ _ h]
  have hs (e : Forward n R 0) (hz : P.translate f (t+1) e = 0) : P.unitFlow e = 0 := by
    by_cases h : e ∈ Set.range P.edge
    · obtain ⟨i,rfl⟩ := h
      rw [translate, restore_on, hf.2.1] at hz
      have := P.base_nonneg f i
      omega
    · simp [unitFlow, P.restore_off _ _ _ h]
  unfold term
  rw [P.translate_succ f (t+1)]
  exact term_add κ X Z (P.translate_nonneg hf _) hu hs

open PowerSeries in
/-- Clearing the geometric denominator of the fibre leaves just a
constant and a linear coefficient. Formal power series avoid convergence
or nonzero pole assumptions. -/
theorem clear_series {f : Flow n R 0} (hf : P.Projected f) (κ : YoungDiagram)
    (x z : Fin n → QQt) :
    let a := P.term κ x z f
    let q := character x z P.unitFlow
    (1 - C q * X) * PowerSeries.mk a = C (a 0) + C (a 1 - a 0 * q) * X := by
  dsimp only
  rw [sub_mul, one_mul, mul_comm (C _ * X), ← mul_assoc]
  ext k
  cases k with
  | zero => simp only [map_sub, coeff_mk, coeff_zero_mul_X, sub_zero, map_add,
      coeff_zero_C, add_zero]
  | succ k =>
    rw [map_sub, coeff_mk, coeff_succ_mul_X, coeff_mul_C, coeff_mk,
      map_add, coeff_succ_C, zero_add, coeff_succ_mul_X]
    cases k with
    | zero => rw [coeff_zero_C]
    | succ k => rw [coeff_succ_C, P.term_succ hf κ x z k, sub_self]

open PowerSeries in
/-- At unit character one, the cleared value at X=1 is exactly the
first positive coefficient. Only the two terms of the cleared polynomial
are evaluated. The two summands are the coefficients of degree zero
and degree one. -/
theorem fibre_wall {f : Flow n R 0} (hf : P.Projected f) (κ : YoungDiagram)
    (x z : Fin n → QQt) (hw : character x z P.unitFlow = 1) :
    let F := (1 - X) * PowerSeries.mk (P.term κ x z f)
    coeff 0 F + coeff 1 F = P.term κ x z f 1 := by
  have he := P.clear_series hf κ x z
  dsimp only at he ⊢
  rw [hw, map_one, one_mul, mul_one] at he
  rw [he, map_add, map_add, coeff_zero_C, coeff_zero_mul_X, add_zero,
    coeff_succ_C, zero_add, coeff_succ_mul_X, coeff_zero_C]
  abel

end Route

end MacdonaldFlow.Wall
