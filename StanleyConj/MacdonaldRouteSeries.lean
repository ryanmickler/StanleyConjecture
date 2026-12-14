import StanleyConj.MacdonaldRouteFibre
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The signed weights along one route fibre

This module computes the signed edge and block weights along one fibre of the projection
that forgets a route. After the first positive translate, each step along the fibre multiplies
the term by the same character. The generating series of the fibre therefore has one simple
pole, `MacdonaldFlow.Wall.Route.clear_series` and `MacdonaldFlow.Wall.Route.fibre_wall`.

**Weights.** Work in QQt = ℚ(q, t) with u := t⁻¹, z := t/q and η := 1 − z. For a word κ and an
integer flow f on the forward graph `MacdonaldFlow.Forward n R 0`, the word weight ω_κ(f)
(`MacdonaldFlow.wordWeight κ f`) is the product of the edge weights (`MacdonaldFlow.edgeWeight`)
and the block weights, and it is zero unless every position of index at least |κ| has zero
throughput. An edge with value 0 has weight 1. With a positive value b a boundary edge has
weight η, an internal edge of type A has weight −η z^{b−1}, and an internal edge of type B has
weight η u^b if its positions lie in different blocks of κ and 0 otherwise. The block weights
depend on the number of positions of each block with positive throughput
(`MacdonaldFlow.activeCount`). The boundary monomial of f is Z^{r(f)} X^{c(f)}
(`MacdonaldFlow.marginMonomial X Z (margins f)`), where r(f) and c(f) are the sink and source
margins of f.

**Characters.** The ratio ζ(e) of an edge e (`MacdonaldFlow.Wall.Route.edgeRatio`) is the factor
by which one more unit changes the weight of e when e is already positive: 1 for boundary
edges, z for type A and u for type B. For a nonnegative flow g, the character χ(g)
(`MacdonaldFlow.Wall.Route.character X Z g`) is ∏_e ζ(e)^{g(e)} times the boundary monomial
of g.

**Fibres.** For a route P (`MacdonaldRouteFibre`) and a flow f in its projected cone, the ℓ-th
translate f_ℓ (`MacdonaldFlow.Wall.Route.translate P f ℓ`) is f restored by the amounts b_f + ℓ
on the route edges, where b_f is the least lift, and 1_P (`MacdonaldFlow.Wall.Route.unitFlow P`)
is the flow with one unit on each route edge. The term of the ℓ-th translate is
a_ℓ := ω_κ(f_ℓ) Z^{r(f_ℓ)} X^{c(f_ℓ)} (`MacdonaldFlow.Wall.Route.term P κ X Z f ℓ`).

**Main results.**

* `MacdonaldFlow.Wall.Route.term_add`: if f, g ≥ 0 and g vanishes wherever f vanishes, the
  word weight times the boundary monomial of f + g is that of f times χ(g). This includes words
  whose weight is zero.
* `MacdonaldFlow.Wall.Route.term_succ`: a_{ℓ+2} = a_{ℓ+1} χ(1_P) for every ℓ ≥ 0.
* `MacdonaldFlow.Wall.Route.clear_series`: with c := χ(1_P) and a formal variable y,
  (1 − c y) ∑_{ℓ ≥ 0} a_ℓ y^ℓ = a₀ + (a₁ − a₀ c) y as formal power series.
* `MacdonaldFlow.Wall.Route.fibre_wall`: if χ(1_P) = 1, the sum of the coefficients of degrees
  0 and 1 of (1 − y) ∑_ℓ a_ℓ y^ℓ is a₁, the term of the first positive translate.

**Scope.** The results concern one fibre of one route. After specialization of the nodes
several routes can have the same wall, and the grouping of coincident poles (Theorem 4 of the
source) has a written proof only.

**Sources.** Theorem 3 in §3 of the note *Wall factorization on a single route triangulation*,
`bdd_route_walls.md`, on the unpushed branch `codex/bdd-circular-lattice` (commit `b0e09dd`). The
weights are (1) in §1 of the note `bdd_kernel_flows.md` on the same unpushed branch (commit
`fd31fdf`), as defined in `MacdonaldFlowWeights`. On this branch the subsection "The signed star
on the forward graph" of §3, "Wall restrictions", in
`notes/inprogress/macdonald_flow_polytope/construction_record.md` records the Lean results.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow.Wall

namespace Route

open Classical

variable {n R d : ℕ}

/-- The ratio ζ(e), the factor by which one more unit changes the weight of an edge e that is
already positive: 1 on boundary edges, z on internal edges of type A and u on internal edges of
type B. The graph with
capacity zero has no direct edges. -/
def edgeRatio : Forward n R 0 → QQt
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr (.inl (_, false))) => z
  | .inr (.inr (.inl (_, true))) => u
  | .inr (.inr (.inr (_, _, a))) => Fin.elim0 a

/-- Let a, b ≥ 0 with b = 0 whenever a = 0. Then the weight of the edge e with value a + b is its
weight with value a times ζ(e)^b, where ζ(e) is the ratio of e. On a type B edge inside a block
of κ both sides are zero. -/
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

/-- Let f, g ≥ 0 with g zero wherever f is zero. Then the throughput of f + g at a position is zero
exactly when that of f is. -/
theorem throughput_zero_iff {f g : Flow n R 0} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) (hs : ∀ e, f e = 0 → g e = 0) (a : Fin R) :
    throughput (f+g) a = 0 ↔ throughput f a = 0 := by
  unfold throughput
  simp only [Pi.add_apply, sum_eq_zero_iff_of_nonneg (fun e _ => add_nonneg (hf e) (hg e)),
    sum_eq_zero_iff_of_nonneg (fun e _ => hf e)]
  exact forall_congr' fun e => forall_congr' fun _ =>
    ⟨fun h => by have := hf e; have := hg e; omega, fun h => by rw [h, hs e h, zero_add]⟩

/-- Let f, g ≥ 0 with g zero wherever f is zero. Then every block of κ has the same number of
positions with positive throughput for f + g as for f. -/
theorem active_add (κ : YoungDiagram) (i : ℕ) {f g : Flow n R 0}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) (hs : ∀ e, f e = 0 → g e = 0) :
    activeCount κ i (f+g) = activeCount κ i f := by
  have he (a : Fin R) : 0 < throughput (f+g) a ↔ 0 < throughput f a := by
    have h := throughput_zero_iff hf hg hs a
    have h1 : 0 ≤ throughput f a := sum_nonneg fun e _ => hf e
    have h2 : 0 ≤ throughput (f+g) a := sum_nonneg fun e _ => add_nonneg (hf e) (hg e)
    omega
  simp [activeCount, he]

/-- The character χ(g) of a flow g: ∏_e ζ(e)^{g(e)} times the boundary monomial of g, where ζ(e)
is the ratio of the edge e. It is the factor by which the term changes when g is added to a
flow whose support contains that of g. -/
def character (X Z : Fin n → QQt) (g : Flow n R 0) :=
  (∏ e, edgeRatio e ^ (g e).toNat) * marginMonomial X Z (margins g)

/-- For f, g ≥ 0 the boundary monomial of f + g is the product of those of f and g. No node needs
to be nonzero. -/
theorem marginMonomial_add (X Z : Fin n → QQt) {f g : Flow n R 0}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) :
    marginMonomial X Z (margins (f+g)) = marginMonomial X Z (margins f) * marginMonomial X Z (margins g) := by
  have hp (T : Finset (Forward n R 0)) (x : QQt) :
      x ^ (∑ e ∈ T, (f+g) e).toNat =
        x ^ (∑ e ∈ T, f e).toNat * x ^ (∑ e ∈ T, g e).toNat := by
    have ha : 0 ≤ ∑ e ∈ T, f e := sum_nonneg fun e _ => hf e
    have hb : 0 ≤ ∑ e ∈ T, g e := sum_nonneg fun e _ => hg e
    simp only [Pi.add_apply, sum_add_distrib, ← pow_add]
    congr 1
    omega
  simp only [marginMonomial, margins, hp, prod_mul_distrib]
  ac_rfl

/-- Let f, g ≥ 0 with g zero wherever f is zero. Then for every word κ, the word weight of f + g
times its boundary monomial equals the word weight of f times its boundary monomial times the
character of g. -/
theorem term_add (κ : YoungDiagram) (X Z : Fin n → QQt) {f g : Flow n R 0}
    (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) (hs : ∀ e, f e = 0 → g e = 0) :
    wordWeight κ (f+g) * marginMonomial X Z (margins (f+g)) =
      wordWeight κ f * marginMonomial X Z (margins f) * character X Z g := by
  rw [marginMonomial_add X Z hf hg]
  simp only [wordWeight, throughput_zero_iff hf hg hs, active_add κ _ hf hg hs]
  split
  · have he (e : Forward n R 0) : edgeWeight κ e ((f+g) e) =
        edgeWeight κ e (f e) * edgeRatio e ^ (g e).toNat :=
      edgeWeight_add κ e (hf e) (hg e) (hs e)
    simp only [he, prod_mul_distrib, character]
    ac_rfl
  · simp

variable (P : Route n R d)

/-- The unit flow 1_P of the route, with one unit on each route edge and zero elsewhere. -/
def unitFlow : Flow n R 0 := P.restore 0 (fun _ => 1)

/-- The ℓ-th translate f_ℓ in the fibre over f: f restored by the amounts b_f + ℓ on the route
edges, where b_f is the least lift. The translate f_0 is f restored by the least lift. -/
def translate (f : Flow n R 0) (t : ℕ) : Flow n R 0 :=
  P.restore f (fun h => P.base f h + t)

/-- f_{ℓ+1} = f_ℓ + 1_P: each translate is the previous one plus the unit flow of the route. -/
theorem translate_succ (f : Flow n R 0) (t : ℕ) :
    P.translate f (t+1) = P.translate f t + P.unitFlow := by
  ext e
  by_cases h : e ∈ Set.range P.edge
  · obtain ⟨i,rfl⟩ := h
    simp [translate, unitFlow, restore_on, add_assoc]
  · simp [translate, unitFlow, P.restore_off _ _ _ h]

/-- If f lies in the projected cone of the route, every translate is nonnegative on every
edge. -/
theorem translate_nonneg {f : Flow n R 0} (hf : P.Projected f) (t : ℕ)
    (e : Forward n R 0) : 0 ≤ P.translate f t e := by
  by_cases h : e ∈ Set.range P.edge
  · obtain ⟨i,rfl⟩ := h
    rw [translate, restore_on]
    exact add_nonneg (hf.1 _) (add_nonneg (P.base_nonneg f _) (by positivity))
  · rw [translate, P.restore_off _ _ _ h]
    exact hf.1 e

/-- The term a_ℓ of the ℓ-th translate f_ℓ for the word κ: its word weight times its boundary
monomial. -/
def term (κ : YoungDiagram) (X Z : Fin n → QQt) (f : Flow n R 0) (t : ℕ) :=
  wordWeight κ (P.translate f t) * marginMonomial X Z (margins (P.translate f t))

/-- If f lies in the projected cone, then for every word κ and every ℓ ≥ 0,
a_{ℓ+2} = a_{ℓ+1} χ(1_P), where a_ℓ is the term of the ℓ-th translate and 1_P the unit flow.
From the first positive translate on, every route edge is positive, so `term_add` applies. The
identity holds also when the word weight is zero. -/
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
/-- If f lies in the projected cone, then with a_ℓ the term of the ℓ-th translate, c := χ(1_P)
and the formal variable y (`PowerSeries.X`),
(1 − c y) ∑_{ℓ ≥ 0} a_ℓ y^ℓ = a₀ + (a₁ − a₀ c) y in the ring of formal power series. The
generating series of the fibre is a polynomial of degree at most one divided by 1 − c y. The
identity uses neither convergence nor c ≠ 1. -/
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
/-- If f lies in the projected cone and χ(1_P) = 1, then the coefficients of degrees 0 and 1 of
(1 − y) ∑_ℓ a_ℓ y^ℓ add up to a₁, the term of the first positive translate. Here a_ℓ is the term
of the ℓ-th translate and y the formal variable. This is the value of the cleared polynomial at
y = 1 on the wall of the route. -/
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
