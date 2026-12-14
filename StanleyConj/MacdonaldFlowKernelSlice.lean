import StanleyConj.MacdonaldFlowKernelMargins
import StanleyConj.MacdonaldFlowKernelCuts

/-!
# The signed word sum at fixed sink margins

The factors from all edges give the first product in the word
weight and the source monomial. The active positions give the second
product. The cut cancellation then applies without changing any
of these weights. See `fd31fdf:notes/bdd_kernel_flows.md`, §§1–2.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical

variable {n R s m : ℕ} {κ : YoungDiagram} {x : Fin n → QQt}

/-- The source monomial collected from the individual edges. -/
theorem letters_prod (x : Fin n → QQt) (a : Forward n R s → ℕ) :
    (∏ e, letter x e ^ a e) = ∏ j, x j ^ supply a j := by
  have he (e : Forward n R s) : letter x e ^ a e =
      ∏ j, if (graph n R s).src (.inl e) = .inl j then x j ^ a e else 1 := by
    rcases e with e|e|e|e <;> simp [graph,letter]
  simp_rw [he]
  rw [prod_comm]
  exact prod_congr rfl fun j _ => by rw [← prod_filter, prod_pow_eq_pow_sum]; rfl

/-- On a prefix with zero exponents elsewhere the full edge product
is unchanged. For binary direct edges this recovers the signed word
weight, with its source monomial. A larger direct degree gives zero. -/
theorem weight_completed (κ : YoungDiagram) (x : Fin n → QQt) {a : Forward n R s → ℕ}
    (ha : ∀ e ∉ initial κ.size, a e = 0) :
    weight (edgeSeries κ x) (initial κ.size) a * completed κ κ.length a =
      if Binary a then wordWeight κ (asFlow a) * ∏ j, x j ^ supply a j else 0 := by
  unfold weight
  rw [prod_subset (subset_univ _) (fun e _ hn => by rw [ha e hn, edgeSeries_zero])]
  split
  next hb =>
    have he (e : Forward n R s) : ∀ j i p, e = direct j i p → a e ≤ 1 := by
      rintro j i p rfl
      exact hb j i p
    have hc (i : ℕ) : activeCount κ i (asFlow a) = (used κ i a).card := by
      simp [activeCount,used,throughput_asFlow]
    have hw (e : Forward n R s) : PowerSeries.coeff (a e) (edgeSeries κ x e) =
        edgeWeight κ e (asFlow a e) * (letter x e)^a e := by
      rw [edgeSeries_coeff,ite_eq_left (he e)]
      rfl
    rw [wordWeight,ite_eq_left ((spare_iff a κ.size).mpr ha)]
    simp only [hw,prod_mul_distrib,letters_prod,hc,completed]
    rw [mul_right_comm]
  next hb =>
    unfold Binary at hb
    push Not at hb
    obtain ⟨j,i,p,h⟩ := hb
    have hh : ¬ ∀ j' i' p', direct (R := R) j i p = direct j' i' p' → a (direct j i p) ≤ 1 :=
      fun hl => h.not_ge (hl j i p rfl)
    rw [prod_eq_zero (mem_univ (direct (R := R) j i p)) (by rw [edgeSeries_coeff,ite_eq_right hh]),zero_mul]

/-- Natural forward edge degrees in the finite box of bound m for a
fixed word κ and sink demands r. Require conservation at intermediate
positions and binary direct choices. The restrictions on the two
boundary margins are imposed separately in `restricted`. -/
def slice (κ : YoungDiagram) (R s m : ℕ) (r : Fin n → ℕ) :=
  (box (initial κ.size : Finset (Forward n R s)) m).filter fun a =>
    incoming target a = outgoing origin a + demand r ∧ Binary a

/-- The part of `slice` satisfying the return-table cuts for the sink
demands r and the source degrees `supply a`. The margins have equal
total by conservation. A completion is a feasibility witness and
does not add another summation index. -/
def restricted (κ : YoungDiagram) (R s m : ℕ) (r : Fin n → ℕ) :=
  (slice κ R s m r).filter fun a =>
    Table.Cuts s (fun i => (r i : ℝ)) (fun j => (supply a j : ℝ))

/-- Extracting the demand supported on sinks gives their coefficient
product, since every intermediate constant coefficient equals one. -/
theorem extract_demand (x : Fin n → QQt) (s R : ℕ) (r a : Fin n → ℕ) :
    extract (ready x s a) (demand (R := R) r) = sinkProduct s r x a := by
  simp [extract,Fintype.prod_sum_type,demand,ready,source_zero,sinkProduct]

/-- The unrestricted fixed-margin sum computes the word applied to
the product of the specified sink coefficients. -/
theorem slice_sum (hx : Regular x) (hr : κ.size ≤ R) (s : ℕ)
    {r : Fin n → ℕ} (hm : (∑ i, r i) ≤ m) :
    ∑ a ∈ slice κ R s m r, wordWeight κ (asFlow a) * ∏ j, x j ^ supply a j =
      pathSum x (sinkProduct s r x) κ.rowLens 0 := by
  have hd : (∑ v, demand (R := R) r v) ≤ m := by
    simpa [Fintype.sum_sum_type,demand] using hm
  have hp := prefixSum_word (s := s) hx hr hd (fun _ _ => rfl)
  simp only [extract_demand] at hp
  rw [← hp,slice,sum_filter,prefixSum]
  refine sum_congr rfl fun a ha => ?_
  rw [weight_completed κ x (mem_box.mp ha).2]
  split_ifs <;> simp_all only [and_true, and_false, not_true_eq_false, false_and]

/-- For a word fitting the graph and regular sources, the signed sum with
sink demands r and all cuts imposed equals the difference word applied
to `sinkProduct`. The box bound m need only dominate the total demand.
`slice_sum` evaluates the sum before the cuts. `restrict_cuts` shows
that the aggregate contribution excluded by imposing them is zero. -/
theorem restricted_sum (hx : Regular x) (hr : κ.size ≤ R) (hs : κ.length ≤ s)
    {r : Fin n → ℕ} (hm : (∑ i, r i) ≤ m) :
    ∑ a ∈ restricted κ R s m r, wordWeight κ (asFlow a) * ∏ j, x j ^ supply a j =
      pathSum x (sinkProduct s r x) κ.rowLens 0 := by
  exact restrict_cuts r (slice κ R s m r) supply (fun a => wordWeight κ (asFlow a))
    κ.rowLens (by simpa [YoungDiagram.length] using hs) (fun _ h => slice_sum h hr s hm) hx
end MacdonaldFlow.Kernel
