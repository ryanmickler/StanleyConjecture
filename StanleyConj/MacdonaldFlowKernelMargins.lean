import StanleyConj.MacdonaldFlowKernelElimination
import StanleyConj.MacdonaldFlowCuts

/-!
# Natural edge assignments as integral forward flows

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 4 identifies the coefficient sums of
step 2 with the lattice-point sum of the flow polytope. The coefficient
calculation works with natural numbers on the forward edges. This
module translates such an assignment into an integer forward vector
and compares its conservation law, its margins and its monomial with
the definitions of `MacdonaldFlowPolytope`, `MacdonaldFlowCuts` and
`MacdonaldFlowWeights`.

## Notation

An assignment is a function a from the forward edges of the graph with
n sources, R intermediate positions and n sinks to ℕ. Its integer
forward vector ā (`asFlow`) has the same values, regarded as integers.
Its source degree at source j is the total cⱼ(a) on the forward edges
leaving j (`sourceDegree`), and its sink degree at sink i is the total
rᵢ(a) on the forward edges entering i (`sinkDegree`). For sink demands r
the demand vector on the targets is 0 at every intermediate position
and rᵢ at sink i (`demand`). The assignment is binary (`Binary`) if
every direct edge has value at most 1. The monomial of margins (r, c)
at source letters x and sink letters Z is ∏ᵢ Zᵢ^(rᵢ) ∏ⱼ xⱼ^(cⱼ)
(`MacdonaldFlow.marginMonomial`).

## Main results

* `MacdonaldFlow.Kernel.balance_demand_iff`: the balance condition of
  the coefficient calculation with the demand vector of r holds if and
  only if ā is conserved at the intermediate positions and the
  sink degrees of a equal r.
* `MacdonaldFlow.Kernel.marginMonomial_asFlow`: the monomial of the
  margins of ā is ∏ᵢ Zᵢ^(rᵢ(a)) ∏ⱼ xⱼ^(cⱼ(a)).
* `MacdonaldFlow.Kernel.spare_iff`: the positions k, k+1, … have zero
  throughput if and only if a vanishes outside the edges leaving a
  source or one of the first k positions.

## Sources

The flow conditions and the margins are those of
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2,
conditions 1 to 3. The Lean outline is step 4 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical EnumerativeCombinatorics

variable {n R s : ℕ}

/-- The integer forward vector ā with the same values as the natural
assignment a. -/
def asFlow (a : Forward n R s → ℕ) : Flow n R s := fun e => a e

/-- The source degree cⱼ(a): the total value of a on the forward edges
leaving source j. These are the boundary edges from j and the direct
edges from j. -/
def sourceDegree (a : Forward n R s → ℕ) (j : Fin n) : ℕ :=
  ∑ e with (graph n R s).src (.inl e) = .inl j, a e

/-- The sink degree rᵢ(a): the total value of a on the forward edges
entering sink i. These are the edges from the intermediate positions to
i and the direct edges to i. -/
def sinkDegree (a : Forward n R s → ℕ) (i : Fin n) : ℕ :=
  incoming target a (.inr i)

/-- The demand vector on the targets for sink demands r: 0 at every
intermediate position and rᵢ at sink i. -/
def demand (r : Fin n → ℕ) : Target n R → ℕ := Sum.elim 0 r

/-- The assignment a is binary if every direct edge, from any source to any
sink at any level, has value at most 1. -/
def Binary (a : Forward n R s → ℕ) : Prop :=
  ∀ j i p, a (direct j i p) ≤ 1

variable (a : Forward n R s → ℕ)

/-- The throughput of ā at the intermediate position j equals the
outgoing total of a at j. -/
theorem throughput_asFlow (j : Fin R) :
    throughput (asFlow a) j = (outgoing origin a (.inl j) : ℤ) := by
  simp only [throughput, asFlow, outgoing, incoming, Nat.cast_sum]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro e _
  rcases e with e|e|e|e <;> simp [graph,origin]

/-- The inflow of ā at a target v equals the incoming total of a at v. -/
theorem inflow_asFlow (v : Target n R) :
    inflow (intVec (asFlow a)) (.inr v) = (incoming target a v : ℝ) := by
  simp only [inflow,intVec,asFlow,incoming,Int.cast_natCast,Nat.cast_sum]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro e _
  rcases e with e|e|e|e <;> simp [graph,target]

/-- The sink margins of ā are the sink degrees rᵢ(a). -/
theorem sink_asFlow :
    sinkMargin (intVec (asFlow a)) = fun i => (sinkDegree a i : ℝ) :=
  funext fun i => inflow_asFlow a (.inr i)

/-- The source margins of ā are the source degrees cⱼ(a). -/
theorem source_asFlow :
    sourceMargin (intVec (asFlow a)) = fun j => (sourceDegree a j : ℝ) := by
  funext j
  simp [sourceMargin,outflow,intVec,asFlow,sourceDegree]

/-- The monomial of the margins of ā, at source letters x and sink letters
Z, is ∏ᵢ Zᵢ^(rᵢ(a)) ∏ⱼ xⱼ^(cⱼ(a)). -/
theorem marginMonomial_asFlow (x Z : Fin n → QQt) :
    marginMonomial x Z (margins (asFlow a)) =
      (∏ i, Z i ^ sinkDegree a i) * ∏ j, x j ^ sourceDegree a j := by
  have hr (i : Fin n) : (margins (asFlow a)).1 i = (sinkDegree a i : ℤ) := by
    exact_mod_cast (show ((margins (asFlow a)).1 i : ℝ) = (sinkDegree a i : ℝ) by
      simpa only [margins,sinkMargin,inflow,intVec,Int.cast_sum] using
        congrFun (sink_asFlow a) i)
  have hc (j : Fin n) : (margins (asFlow a)).2 j = (sourceDegree a j : ℤ) := by
    simp [margins,sourceDegree,asFlow]
  simp [marginMonomial,hr,hc]

/-- The balance condition of the coefficient calculation, that the incoming
total equals the outgoing total plus the demand vector of r at every
target, holds if and only if ā is conserved at every
intermediate position and the sink degrees of a are r. -/
theorem balance_demand_iff (r : Fin n → ℕ) :
    incoming target a = outgoing origin a + demand r ↔
      Conserved (intVec (asFlow a)) ∧ sinkDegree a = r := by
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
    Pi.zero_apply,add_zero,ho,zero_add,Conserved,hi,inflow_asFlow,Nat.cast_inj,sinkDegree]
  simp only [eq_comm]

/-- The intermediate positions j ≥ k have zero throughput under ā
if and only if a vanishes on every edge outside the set of edges leaving
a source or one of the first k positions. A word κ uses only the first
|κ| positions, and this condition is imposed with k = |κ|. -/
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
