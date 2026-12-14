import StanleyConj.MacdonaldFlowKernelGraph
import StanleyConj.MacdonaldFlowCuts

/-!
# Natural assignments and integral forward flows

The coefficient calculation uses natural degrees at the edges.
We compare the corresponding conservation law and exponents with
the coordinates of the projected lattice points in §1 of
`99aefe1:notes/bdd_flow_examples.md`.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical EnumerativeCombinatorics

variable {n R s : ℕ}

/-- Regard a nonnegative edge assignment as an integer vector. -/
def asFlow (a : Forward n R s → ℕ) : Flow n R s := fun e => a e

/-- Source degrees of the assignment. -/
def supply (a : Forward n R s → ℕ) (j : Fin n) : ℕ :=
  ∑ e with (graph n R s).src (.inl e) = .inl j, a e

/-- Sink degrees of the assignment. -/
def receipt (a : Forward n R s → ℕ) (i : Fin n) : ℕ :=
  incoming target a (.inr i)

/-- Intermediate vertices have no net demand in the full graph. -/
def demand (r : Fin n → ℕ) : Target n R → ℕ := Sum.elim 0 r

/-- Each direct edge is binary, independently of the other labels. -/
def Binary (a : Forward n R s → ℕ) : Prop :=
  ∀ j i p, a (direct j i p) ≤ 1

variable (a : Forward n R s → ℕ)

/-- Outflow at an intermediate position is the exponent used to
test whether that position is active. -/
theorem throughput_asFlow (j : Fin R) :
    throughput (asFlow a) j = (outgoing origin a (.inl j) : ℤ) := by
  simp only [throughput, asFlow, outgoing, incoming, Nat.cast_sum]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro e _
  rcases e with e|e|e|e <;> simp [graph,origin]

/-- The target function gives exactly the inflow coordinates
of the original graph, at both intermediate vertices and sinks. -/
theorem inflow_asFlow (v : Target n R) :
    inflow (intVec (asFlow a)) (.inr v) = (incoming target a v : ℝ) := by
  simp only [inflow,intVec,asFlow,incoming,Int.cast_natCast,Nat.cast_sum]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro e _
  rcases e with e|e|e|e <;> simp [graph,target]

/-- The real sink margins are the natural sink degrees. -/
theorem sink_asFlow :
    sinkMargin (intVec (asFlow a)) = fun i => (receipt a i : ℝ) :=
  funext fun i => inflow_asFlow a (.inr i)

/-- The real source margins are the natural source degrees. -/
theorem source_asFlow :
    sourceMargin (intVec (asFlow a)) = fun j => (supply a j : ℝ) := by
  funext j
  simp [sourceMargin,outflow,intVec,asFlow,supply]

/-- The kernel uses the two degree vectors in sink, source order. -/
theorem kernel_asFlow (x Z : Fin n → QQt) :
    kernel x Z (margins (asFlow a)) =
      (∏ i, Z i ^ receipt a i) * ∏ j, x j ^ supply a j := by
  have hr (i : Fin n) : (margins (asFlow a)).1 i = (receipt a i : ℤ) := by
    exact_mod_cast (show ((margins (asFlow a)).1 i : ℝ) = (receipt a i : ℝ) by
      simpa only [margins,sinkMargin,inflow,intVec,Int.cast_sum] using
        congrFun (sink_asFlow a) i)
  have hc (j : Fin n) : (margins (asFlow a)).2 j = (supply a j : ℤ) := by
    simp [margins,supply,asFlow]
  simp [kernel,hr,hc]

/-- The forward balance equation enforces conservation and fixes all
sink totals. -/
theorem balance_demand_iff (r : Fin n → ℕ) :
    incoming target a = outgoing origin a + demand r ↔
      Conserved (intVec (asFlow a)) ∧ receipt a = r := by
  have hi (j : Fin R) : outflow (intVec (asFlow a)) (.inr (.inl j)) =
      (outgoing origin a (.inl j) : ℝ) := by
    simpa only [outflow,intVec,throughput,Int.cast_sum,Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℝ) (throughput_asFlow a j)
  have ho (i : Fin n) : outgoing origin a (.inr i) = 0 := by
    apply sum_eq_zero
    intro e he
    have h := (mem_filter.mp he).2
    rcases e with e|e|e|e <;> simp [origin] at h
  simp only [funext_iff,Sum.forall,Pi.add_apply,demand,Sum.elim_inl,Sum.elim_inr,
    Pi.zero_apply,add_zero,ho,zero_add,Conserved,hi,inflow_asFlow,Nat.cast_inj,receipt]
  simp only [eq_comm]

/-- Unused positions have zero throughput exactly when all edges
outside the processed prefix have exponent zero. -/
theorem spare_iff (k : ℕ) :
    (∀ j : Fin R, k ≤ j.val → throughput (asFlow a) j = 0) ↔
      ∀ e ∉ initial k, a e = 0 := by
  simp only [throughput_asFlow,Int.natCast_eq_zero]
  constructor
  · intro h e he
    simp only [initial,mem_filter,mem_univ,true_and,not_forall,not_lt] at he
    obtain ⟨j,hj,hk⟩ := he
    have hl := le_incoming origin a e
    rw [hj] at hl
    exact Nat.eq_zero_of_le_zero (hl.trans (h j hk).le)
  · intro h j hj
    apply sum_eq_zero
    exact fun e he => h e fun hi => hj.not_gt ((mem_filter.mp hi).2 j (mem_filter.mp he).2)
end MacdonaldFlow.Kernel
