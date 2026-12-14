import StanleyConj.MacdonaldFlowPolytope
import StanleyConj.MacdonaldReturnTable

/-!
# The flow polytope described by cut inequalities

This module describes the flow polytope 𝒫_{n,R,s} of `MacdonaldFlowPolytope` by
conditions on the forward edges alone, without the return edges. This gives a
test for membership of a real or integer forward vector that does not require
choosing a return table.

## Notation

For a real forward vector x, write r_i(x) for the total value of x on the
forward edges that end at sink i (`MacdonaldFlow.sinkMargin`) and c_j(x) for the
total value on the forward edges that start at source j
(`MacdonaldFlow.sourceMargin`). The forward conditions
(`MacdonaldFlow.ForwardConditions`) are: x is nonnegative, x has value at most 1
on each direct edge, and x is balanced at each intermediate vertex
(`MacdonaldFlow.Conserved`). The cut inequalities (`Table.Cuts`) for capacity s
are

  ∑_{i ∈ A} r_i − ∑_{j ∈ B} c_j ≤ s · |A| · (n − |B|)

for every set A of sinks and every set B of sources.

## Main results

* `MacdonaldFlow.feasible_iff_margins`: a forward vector x and a return table t
  form a feasible circulation if and only if x satisfies the forward conditions,
  the entries of t lie in [0, s], and t has row sums r(x) and column sums c(x).
* `MacdonaldFlow.mem_polytope_iff_cuts`: a real forward vector lies in
  𝒫_{n,R,s} if and only if it satisfies the forward conditions and the cut
  inequalities.
* `MacdonaldFlow.mem_flows_iff_cuts` and
  `MacdonaldFlow.exists_integral_return_iff_cuts`: an integer forward vector is
  an integer point of 𝒫_{n,R,s}, or equivalently has an integer return table, if
  and only if it satisfies the same conditions.

The proofs use the cut criterion for tables with entries in [0, s] and
prescribed margins (`Table.exists_iff`) and the integral lifting
`MacdonaldFlow.mem_latticePoints_iff`.

## Sources

The note `bdd_flow_examples.md`, §1, Proposition 1, equation (1), on the
unpushed branch `codex/bdd-circular-lattice` (commit `99aefe1`), states this
description and proves it by the max-flow min-cut theorem. Lean proves it
directly.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

/-- The total value of a forward vector on the forward edges, including direct
edges, that start at a vertex. -/
def outflow (x : Forward n R s → ℝ) (v : Vertex n R) : ℝ :=
  ∑ e with (graph n R s).src (.inl e) = v, x e

/-- The total value of a forward vector on the forward edges, including direct
edges, that end at a vertex. -/
def inflow (x : Forward n R s → ℝ) (v : Vertex n R) : ℝ :=
  ∑ e with (graph n R s).dst (.inl e) = v, x e

/-- The sink margin r_i(x): the total value of x on the forward edges ending at
sink i. A return table completing x must have row sums r(x). -/
def sinkMargin (x : Forward n R s → ℝ) (i : Fin n) := inflow x (.inr (.inr i))

/-- The source margin c_j(x): the total value of x on the forward edges starting
at source j. A return table completing x must have column sums c(x). -/
def sourceMargin (x : Forward n R s → ℝ) (j : Fin n) := outflow x (.inl j)

/-- A forward vector is conserved if at every intermediate vertex its total
outgoing value equals its total incoming value. -/
def Conserved (x : Forward n R s → ℝ) : Prop :=
  ∀ k : Fin R, outflow x (.inr (.inl k)) = inflow x (.inr (.inl k))

/-- The forward conditions: every forward value is nonnegative, every direct edge
has value at most 1, and the vector is conserved at the intermediate
vertices. -/
def ForwardConditions (x : Forward n R s → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ j i a, x (direct j i a) ≤ 1) ∧ Conserved x

variable (x : Forward n R s → ℝ)

/-- The total forward value entering a source is zero, since no forward edge ends
at a source. -/
@[simp] theorem inflow_source (j : Fin n) : inflow x (.inl j) = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h := (mem_filter.mp he).2
  rcases e with a | b | c | d <;> cases h

/-- The total forward value leaving a sink is zero, since no forward edge starts
at a sink. -/
@[simp] theorem outflow_sink (i : Fin n) : outflow x (.inr (.inr i)) = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h := (mem_filter.mp he).2
  rcases e with a | b | c | d <;> cases h

/-- If x is conserved at the intermediate vertices, then the sum of the sink
margins equals the sum of the source margins. -/
theorem sum_margins (hx : Conserved x) :
    ∑ i, sinkMargin x i = ∑ j, sourceMargin x j := by
  have hsum (g : Forward n R s → Vertex n R) :
      ∑ v, ∑ e with g e = v, x e = ∑ e, x e := by
    simp only [sum_filter]
    rw [sum_comm]
    simp
  have ht : ∑ v, inflow x v = ∑ v, outflow x v :=
    (hsum (fun e => (graph n R s).dst (.inl e))).trans
      (hsum (fun e => (graph n R s).src (.inl e))).symm
  unfold Conserved at hx
  simp only [Fintype.sum_sum_type, inflow_source, outflow_sink, hx, sum_const_zero,
    zero_add, add_zero] at ht
  unfold sinkMargin sourceMargin
  linarith

/-- A forward vector x and a return table t form a balanced function on all edges
if and only if x is conserved at the intermediate vertices, t has row sums
r(x) and t has column sums c(x). -/
theorem balanced_iff_margins (t : Return n → ℝ) :
    (graph n R s).Balanced (Sum.elim x t) ↔
      Conserved x ∧ Table.row t = sinkMargin x ∧ Table.col t = sourceMargin x := by
  rw [Network.balanced_iff]
  have h (v : Vertex n R) :
      (∑ e with (graph n R s).src e = v, Sum.elim x t e =
        ∑ e with (graph n R s).dst e = v, Sum.elim x t e) ↔
      outflow x v + (∑ i, ∑ j, if Sum.inr (Sum.inr i) = v then t (i, j) else 0) =
        inflow x v + (∑ i, ∑ j, if Sum.inl j = v then t (i, j) else 0) := by
    simp only [outflow, inflow, sum_filter, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
    rfl
  simp_rw [h]
  constructor
  · intro hb
    refine ⟨fun k => ?_, funext fun i => ?_, funext fun j => ?_⟩
    · simpa using hb (.inr (.inl k))
    · simpa [sinkMargin, Table.row] using hb (.inr (.inr i))
    · simpa [sourceMargin, Table.col] using (hb (.inl j)).symm
  · rintro ⟨hc, hr, hcol⟩ (j | k | i)
    · simpa [sourceMargin, Table.col] using (congrFun hcol j).symm
    · simpa using hc k
    · simpa [sinkMargin, Table.row] using congrFun hr i

/-- A forward vector x and a return table t form a feasible circulation if and
only if x satisfies the forward conditions, every entry of t lies in [0, s], t
has row sums r(x) and t has column sums c(x). -/
theorem feasible_iff_margins (t : Return n → ℝ) :
    Feasible (Sum.elim x t) ↔ ForwardConditions x ∧ t ∈ Table.tables (Fin n) (Fin n) s ∧
      Table.row t = sinkMargin x ∧ Table.col t = sourceMargin x := by
  unfold Feasible
  rw [balanced_iff_margins]
  constructor
  · rintro ⟨⟨hc, hr, hcol⟩, hl, hd, hu⟩
    exact ⟨⟨fun e => hl (.inl e), hd, hc⟩, ⟨fun a => hl (.inr a), hu⟩, hr, hcol⟩
  · rintro ⟨⟨hl, hd, hc⟩, ht, hr, hcol⟩
    refine ⟨⟨hc, hr, hcol⟩, ?_, hd, ht.2⟩
    rintro (e | a)
    · exact hl e
    · exact ht.1 a

/-- A real forward vector x lies in 𝒫_{n,R,s} if and only if x satisfies the
forward conditions and the cut inequalities
∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x) ≤ s · |A| · (n − |B|) for every set A of
sinks and every set B of sources. The forward conditions imply that the two
margins have equal totals, and `Table.exists_iff` then shows that a return
table with entries in [0, s] and these margins exists exactly when the cut
inequalities hold. -/
theorem mem_polytope_iff_cuts :
    x ∈ polytope n R s ↔
      ForwardConditions x ∧ Table.Cuts s (sinkMargin x) (sourceMargin x) := by
  rw [mem_polytope_iff]
  simp_rw [feasible_iff_margins]
  rw [exists_and_left, Table.exists_iff (Nat.cast_nonneg s)]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sum_margins x h.1.2.2, h.2⟩⟩

/-- An integer forward vector is an integer point of 𝒫_{n,R,s}
(`MacdonaldFlow.flows n R s`) if and only if it satisfies the forward conditions
and the cut inequalities. -/
theorem mem_flows_iff_cuts (z : Forward n R s → ℤ) :
    z ∈ flows n R s ↔ ForwardConditions (intVec z) ∧
      Table.Cuts s (sinkMargin (intVec z)) (sourceMargin (intVec z)) :=
  (mem_flows z).trans (mem_polytope_iff_cuts (intVec z))

/-- An integer forward vector z has an integer return table that completes it to a
feasible circulation if and only if z satisfies the forward conditions and the
cut inequalities. The proof combines `MacdonaldFlow.mem_latticePoints_iff` with
`MacdonaldFlow.mem_polytope_iff_cuts`. -/
theorem exists_integral_return_iff_cuts (z : Forward n R s → ℤ) :
    (∃ t : Return n → ℤ, Feasible (intVec (Sum.elim z t))) ↔
      ForwardConditions (intVec z) ∧
        Table.Cuts s (sinkMargin (intVec z)) (sourceMargin (intVec z)) :=
  (mem_latticePoints_iff z).symm.trans (mem_polytope_iff_cuts (intVec z))

end MacdonaldFlow
