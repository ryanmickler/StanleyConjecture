import StanleyConj.MacdonaldFlowCone

/-!
# A unique direct mask at saturated margins

For the resolution conjecture, send the entire capacity through one intermediate
vertex, using no direct edges. Equality of through margins then forces every
other feasible mask to be empty. The construction works for any triple,
including zero capacity.
-/

noncomputable section

open Finset EnumerativeCombinatorics

namespace MacdonaldFlow.Cone

variable {n R s : ℕ}

/-- When the through margins are fixed, the direct mask determines the entire fibre. -/
theorem fibre_eq_of_through {a b : Fibre n s} (h : through a = through b) (hm : a.1 = b.1) :
    a = b := by
  refine Prod.ext hm (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · have hi := congrFun (congrArg Prod.fst h) i
    simp [through, hm] at hi
    exact hi
  · have hj := congrFun (congrArg Prod.snd h) j
    simp [through, hm] at hj
    exact hj

/-- All slots of the empty direct mask contribute degree and character zero. -/
theorem maskShift_zero {ν lam : YoungDiagram} {b : Fibre (growingColumns ν lam) s}
    (h : b.1 = 0) : maskShift ν lam b = 0 := by
  simp [maskShift, h, Prod.mk_zero_zero]

/-- Route n times s units along every boundary edge incident to vertex k. -/
def fullFlow (n s : ℕ) (k : Fin R) : Flow n R s
  | .inl (_, a) => if a = k then (n : ℤ) * s else 0
  | .inr (.inl (a, _)) => if a = k then (n : ℤ) * s else 0
  | .inr (.inr _) => 0

/-- The constant return table s completes the flow through k. -/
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

/-- Each sink already receives n times s units via the intermediate vertex. -/
theorem through_fullFlow (n s : ℕ) (k : Fin R) (i : Fin n) :
    (through (fibre (fullFlow n s k))).1 i = (n : ℤ) * s := by
  simp only [through, fibre, margins, sum_filter, Forward, Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  simp [graph, direct, fullFlow]

/-- Each sink has capacity n times s by the row bound on any return table. -/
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

/-- At the through margins of the full flow, adding any nonzero direct
entry would exceed a sink capacity. -/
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

/-- Every triple has a feasible fibre with empty mask which is the unique
fibre at its through margins. This includes a one-column first input. -/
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
