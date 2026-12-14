import StanleyConj.MacdonaldFlowCone

/-!
# A fibre that is unique at its through margins

This module proves that for every triple T = (μ, ν; λ) there is a fibre of the
integer points of the flow polytope with empty direct mask that is the only
fibre with its through margins (`MacdonaldFlow.Cone.exists_saturated`). In the
reduction of the flow resolution conjecture
(`MacdonaldFlow.Cone.FlowResolutionConjecture`, an open statement), all
generators that do not belong to a prescribed list receive this fibre as their
label.

## Notation

* n is the number of columns of λ that meet λ/ν, R := |μ| − ℓ(μ) is the number
  of intermediate vertices, where ℓ(μ) is the number of rows of μ, and s := μ′₂
  is the number of levels.
* The fibre of an integer forward vector f (`MacdonaldFlow.fibre`) consists
  of its values on the direct edges, called its direct mask, and its margins
  (r, c). The fibres of the triple (`MacdonaldFlow.Cone.fibres`) are the fibres of
  the integer points of the flow polytope.
* The through margins of a fibre (`MacdonaldFlow.Cone.through`) are its margins
  minus the contributions of its direct edges: the totals that pass through the
  intermediate vertices.
* For an intermediate vertex k, the full flow (`MacdonaldFlow.Cone.fullFlow`) has
  value ns on every edge from a source to k and on every edge from k to a sink,
  and value 0 on all other edges.

## Main results

* `MacdonaldFlow.Cone.fullFlow_mem`: the full flow is an integer point of the
  flow polytope. The return table with every entry s completes it.
* `MacdonaldFlow.Cone.sink_le`: at every integer point of the flow polytope each
  sink margin is at most ns.
* `MacdonaldFlow.Cone.eq_full_of_through`: an integer point with the through
  margins of the full flow has the fibre of the full flow, since a nonzero
  direct edge would make a sink margin exceed ns.
* `MacdonaldFlow.Cone.exists_saturated`: for every triple there is a fibre with
  empty direct mask that is the only fibre with its through margins. If R = 0,
  then s = 0 and the fibre of the zero flow has this property.

## Sources

`notes/inprogress/macdonald_flow_polytope/stabilization.md`, §3, paragraph "The
saturated fibre".
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Cone

variable {n R s : ℕ}

/-- Two fibres with the same through margins and the same direct mask are
equal. -/
theorem fibre_eq_of_through {a b : Fibre n s} (h : through a = through b) (hm : a.1 = b.1) :
    a = b := by
  refine Prod.ext hm (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · have hi := congrFun (congrArg Prod.fst h) i
    simp [through, hm] at hi
    exact hi
  · have hj := congrFun (congrArg Prod.snd h) j
    simp [through, hm] at hj
    exact hj

/-- A fibre with empty direct mask has no occupied direct slots, so its mask shift
(`MacdonaldFlow.Cone.maskShift`), the number of occupied slots together with the sum of their
weights, is zero. -/
theorem maskShift_zero {ν lam : YoungDiagram} {b : Fibre (growingColumns ν lam) s}
    (h : b.1 = 0) : maskShift ν lam b = 0 := by
  simp [maskShift, h, Prod.mk_zero_zero]

/-- The full flow through intermediate vertex k: value ns on every edge from a
source to k and on every edge from k to a sink, and value 0 on all other forward
edges. -/
def fullFlow (n s : ℕ) (k : Fin R) : Flow n R s
  | .inl (_, a) => if a = k then (n : ℤ) * s else 0
  | .inr (.inl (a, _)) => if a = k then (n : ℤ) * s else 0
  | .inr (.inr _) => 0

/-- The full flow through k is an integer point of the flow polytope. The return
table with every entry s completes it to a feasible circulation. -/
theorem fullFlow_mem (n s : ℕ) (k : Fin R) : fullFlow n s k ∈ flows n R s := by
  rw [mem_flows, mem_latticePoints_iff]
  refine ⟨fun _ => s, ?_⟩
  have eq : intVec (Sum.elim (fullFlow n s k) (fun _ : Return n => (s : ℤ))) =
      Sum.elim (intVec (fullFlow n s k)) (fun _ => (s : ℝ)) := by
    funext e
    cases e <;> simp [intVec]
  rw [eq, feasible_iff_margins]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun _ => Nat.cast_nonneg _, fun _ => le_rfl⟩, ?_, ?_⟩
  · rintro (⟨j,a⟩ | ⟨a,i⟩ | e | e) <;> simp [intVec, fullFlow] <;> split <;> positivity
  · intro j i a
    simp [intVec, direct, fullFlow]
  · intro a
    simp only [outflow, inflow, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [graph, intVec, fullFlow]
  · funext i
    simp only [sinkMargin, inflow, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Table.row, graph, intVec, fullFlow]
  · funext j
    simp only [sourceMargin, outflow, sum_filter, Forward, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Table.col, graph, intVec, fullFlow]

/-- Every sink entry of the through margins of the full flow is ns. -/
theorem through_fullFlow (n s : ℕ) (k : Fin R) (i : Fin n) :
    (through (fibre (fullFlow n s k))).1 i = (n : ℤ) * s := by
  simp only [through, fibre, margins, sum_filter, Forward, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [graph, direct, fullFlow]

/-- At every integer point of the flow polytope each sink margin is at most ns,
since it is a row sum of a return table with n entries at most s. -/
theorem sink_le {f : Flow n R s} (hf : f ∈ flows n R s) (i : Fin n) :
    (margins f).1 i ≤ (n : ℤ) * s := by
  obtain ⟨t, ht⟩ := (mem_polytope_iff _).mp ((mem_flows _).mp hf)
  obtain ⟨_, ht, hr, _⟩ := (feasible_iff_margins _ _).mp ht
  have h : sinkMargin (intVec f) i ≤ (n : ℝ) * s := by
    rw [← hr, Table.row]
    calc
      _ ≤ ∑ _ : Fin n, (s : ℝ) := sum_le_sum fun j _ => ht.2 (i,j)
      _ = _ := by simp
  simp only [sinkMargin, inflow, intVec] at h
  unfold margins
  dsimp only
  exact_mod_cast h

/-- If an integer point f of the flow polytope has the same through margins as the
full flow through k, then f has the fibre of the full flow. A nonzero direct
edge into sink i would make the margin of i exceed ns. -/
theorem eq_full_of_through (k : Fin R) {f : Flow n R s} (hf : f ∈ flows n R s)
    (h : through (fibre f) = through (fibre (fullFlow n s k))) :
    fibre f = fibre (fullFlow n s k) := by
  apply fibre_eq_of_through h
  have hn (e) : 0 ≤ f e := by
    have he := ((mem_flows_iff_cuts _).mp hf).1.1 e
    simpa [intVec] using he
  funext e
  obtain ⟨j, i, a⟩ := e
  have hi := congrFun (congrArg Prod.fst h) i
  rw [through_fullFlow] at hi
  change (margins f).1 i - ∑ l, ∑ p, f (direct l i p) = _ at hi
  change f (direct j i a) = 0
  have hj : f (direct j i a) ≤ ∑ l, ∑ p, f (direct l i p) :=
    le_trans (single_le_sum (f := fun p => f (direct j i p)) (fun _ _ => hn _) (mem_univ a))
      (single_le_sum (f := fun l => ∑ p, f (direct l i p))
        (fun _ _ => sum_nonneg fun _ _ => hn _) (mem_univ j))
  exact le_antisymm (by have := sink_le hf i; omega) (hn _)

/-- For every triple there is a fibre of the integer points of the flow polytope
with empty direct mask such that every fibre with the same through margins is
equal to it. The proof takes the fibre of a full flow if R > 0. If R = 0, that
is, if μ has at most one column, then s = 0 and the proof takes the fibre of the
zero flow. -/
theorem exists_saturated (μ ν lam : YoungDiagram) :
    ∃ c : ↥(fibres μ ν lam), c.val.1 = 0 ∧
      ∀ b ∈ fibres μ ν lam, through b = through c.val → b = c.val := by
  by_cases h : 0 < μ.size - μ.length
  · let k : Fin (μ.size - μ.length) := ⟨0,h⟩
    refine ⟨⟨_, mem_image_of_mem fibre (fullFlow_mem (growingColumns ν lam) (μ.colLen 1) k)⟩,
      rfl, ?_⟩
    intro b hb he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
    exact eq_full_of_through k hf he
  · have hl := (remainder μ).length_le_size
    rw [YoungDiagram.length, colLen_remainder] at hl
    change μ.colLen 1 ≤ (remainder μ).size at hl
    have hs : μ.colLen 1 = 0 := by have := size_remainder μ; omega
    have h0 : (0 : TripleForward μ ν lam → ℤ) ∈
        flows (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1) := by
      rw [mem_flows]
      change intVec (0 : TripleForward μ ν lam → ℤ) ∈
        polytope (growingColumns ν lam) (μ.size - μ.length) (μ.colLen 1)
      rw [show intVec (0 : TripleForward μ ν lam → ℤ) = 0 by ext; simp [intVec]]
      exact zero_mem _ _ _
    refine ⟨⟨_, mem_image_of_mem fibre h0⟩, rfl, fun b _ he => fibre_eq_of_through he ?_⟩
    funext e
    exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq e.2.2.isLt hs))

end MacdonaldFlow.Cone
