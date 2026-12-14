import StanleyConj.MacdonaldFlowPolytope
import StanleyConj.MacdonaldReturnTable

/-!
# The cut description of the Macdonald flow polytope

**Source.** *Checking the projected polytope and computing Macdonald pairings*,
`notes/bdd_flow_examples.md` at `99aefe1`, §1, Proposition 1, equation (1).
We identify the two margins of a return table with the sink inflows and
source outflows. The real cut criterion in `Table.exists_iff` and the integral
lifting theorem in `mem_latticePoints_iff` then eliminate the return variables
from the description of both real and lattice points.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow

variable {n R s : ℕ}

/-- Total forward flow leaving a vertex, including direct edges. -/
def outflow (x : Forward n R s → ℝ) (v : Vertex n R) : ℝ :=
  ∑ e with (graph n R s).src (.inl e) = v, x e

/-- Total forward flow entering a vertex, including direct edges. -/
def inflow (x : Forward n R s → ℝ) (v : Vertex n R) : ℝ :=
  ∑ e with (graph n R s).dst (.inl e) = v, x e

/-- The margin r of the return table records the incoming flow at each sink. -/
def sinkMargin (x : Forward n R s → ℝ) (i : Fin n) := inflow x (.inr (.inr i))

/-- The margin c of the return table records the outgoing flow at each source. -/
def sourceMargin (x : Forward n R s → ℝ) (j : Fin n) := outflow x (.inl j)

/-- The conservation equations internal to the forward graph. -/
def Conserved (x : Forward n R s → ℝ) : Prop :=
  ∀ k : Fin R, outflow x (.inr (.inl k)) = inflow x (.inr (.inl k))

/-- The constraints on forward coordinates before the endpoint cut inequalities. -/
def ForwardConditions (x : Forward n R s → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ (∀ j i a, x (direct j i a) ≤ 1) ∧ Conserved x

variable (x : Forward n R s → ℝ)

/-- No forward edge ends at a source. -/
@[simp] theorem inflow_source (j : Fin n) : inflow x (.inl j) = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h := (mem_filter.mp he).2
  rcases e with a | b | c | d <;> cases h

/-- No forward edge starts at a sink. -/
@[simp] theorem outflow_sink (i : Fin n) : outflow x (.inr (.inr i)) = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h := (mem_filter.mp he).2
  rcases e with a | b | c | d <;> cases h

/-- Internal conservation makes the total sink and source margins equal.
Summing over all vertices counts each forward edge once at either end. -/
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

/-- Splitting the vertex equations into forward and return terms gives
internal conservation and the two prescribed margins of the return table. -/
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

/-- Feasibility is equivalent to the forward conditions and a bounded return
table with precisely the prescribed endpoint margins. -/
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

/-- For a real forward vector x, write r for the sink inflows and c for
the source outflows. Membership in the projected polytope is equivalent
to the forward constraints and
`r(A) − c(B) ≤ s |A| (n − |B|)` for every sink set A and source set B.
The forward constraints impose nonnegativity, the direct upper bounds
and balance at intermediate vertices. They imply equality of the two
boundary totals, so `Table.exists_iff` supplies precisely the cuts. -/
theorem mem_polytope_iff_cuts :
    x ∈ polytope n R s ↔
      ForwardConditions x ∧ Table.Cuts s (sinkMargin x) (sourceMargin x) := by
  rw [mem_polytope_iff]
  simp_rw [feasible_iff_margins]
  rw [exists_and_left, Table.exists_iff (Nat.cast_nonneg s)]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sum_margins x h.1.2.2, h.2⟩⟩

/-- The finite index set for the lattice sum can be tested with the same
inequalities, without enumerating any return tables. -/
theorem mem_flows_iff_cuts (z : Forward n R s → ℤ) :
    z ∈ flows n R s ↔ ForwardConditions (intVec z) ∧
      Table.Cuts s (sinkMargin (intVec z)) (sourceMargin (intVec z)) :=
  (mem_flows z).trans (mem_polytope_iff_cuts (intVec z))

/-- An integer forward vector has an integer return table if and only if
its real image satisfies the forward constraints and all the source
and sink cuts. First apply the real feasibility test `mem_polytope_iff_cuts`,
then fix the forward coordinates and use the integral lift of
`mem_latticePoints_iff`. No return table needs to be chosen to test a point. -/
theorem exists_integral_return_iff_cuts (z : Forward n R s → ℤ) :
    (∃ t : Return n → ℤ, Feasible (intVec (Sum.elim z t))) ↔
      ForwardConditions (intVec z) ∧
        Table.Cuts s (sinkMargin (intVec z)) (sourceMargin (intVec z)) :=
  (mem_latticePoints_iff z).symm.trans (mem_polytope_iff_cuts (intVec z))

end MacdonaldFlow
