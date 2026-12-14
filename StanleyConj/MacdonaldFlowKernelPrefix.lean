import StanleyConj.MacdonaldFlowKernelReceive

/-!
# Splitting the graph at an intermediate vertex

Take the edges out of the sources and an initial segment of the
intermediate vertices. The input d to this calculation records the
amounts still crossing the cut, indexed by their targets. Replacing
one target by all of its outgoing edges preserves the total demand.
This is the finite sum version of constant term extraction in
`fd31fdf:notes/bdd_kernel_flows.md`, §2.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Sources have no flow equation. All other vertices are indexed by V.
A sink has no outgoing edges. -/
def outgoing (p : E → Option V) (a : E → ℕ) (v : V) := incoming p a (some v)

/-- Sum over the edges in A. At every vertex the incoming total
equals the outgoing total plus the amount still required there.
The weight w can include factors from previously completed blocks. -/
def prefixSum (p : E → Option V) (t : E → V) (Q : E → PowerSeries QQt)
    (A : Finset E) (m : ℕ) (w : (E → ℕ) → QQt) (d : V → ℕ) : QQt :=
  ∑ a ∈ box A m, if incoming t a = outgoing p a + d then weight Q A a * w a else 0

omit [DecidableEq E] [Fintype V] in
/-- The outflow is additive in the edge vector. -/
theorem outgoing_add (p : E → Option V) (a b : E → ℕ) :
    outgoing p (a+b) = outgoing p a + outgoing p b := by
  funext i
  rw [outgoing, incoming_add]
  rfl

variable {A B : Finset E} {m : ℕ} {p : E → Option V} {t : E → V}
    {a b : E → ℕ} {v : V}

omit [Fintype V] in
/-- If no edge in the chosen set starts at v, its outflow is zero. -/
theorem outgoing_zero (ha : a ∈ box A m) (hn : ∀ e ∈ A, p e ≠ some v) :
    outgoing p a v = 0 := by
  exact sum_eq_zero fun e he => (mem_box.mp ha).2 e (fun h => hn e h (mem_filter.mp he).2)

omit [Fintype V] in
/-- An assignment supported on the new row has all of its outflow
at the single vertex v. -/
theorem outgoing_row (hb : b ∈ box B m) (hp : ∀ e ∈ B, p e = some v) :
    outgoing p b = Pi.single v (∑ e, b e) := by
  funext j
  by_cases hj : j = v
  · subst j
    rw [Pi.single_eq_same, outgoing, incoming]
    exact sum_subset (filter_subset _ _) fun e he hh =>
      (mem_box.mp hb).2 e (fun h => hh (mem_filter.mpr ⟨he, hp e h⟩))
  · rw [Pi.single_eq_of_ne hj]
    exact outgoing_zero hb fun e he => by rw [hp e he]; exact mt Option.some.inj (Ne.symm hj)

omit [Fintype V] in
/-- A support restriction on target edges gives zero inflow. -/
theorem incoming_zero (hb : b ∈ box B m) (ht : ∀ e ∈ B, t e ≠ v) :
    incoming t b v = 0 := by
  exact sum_eq_zero fun e he => (mem_box.mp hb).2 e (fun h => ht e h (mem_filter.mp he).2)

omit [Fintype V] in
/-- On the new row all edge targets are strictly later than any
processed source. Thus a valid combined assignment cannot exceed
any demand in the new row. -/
theorem incoming_le (ha : a ∈ box A m) (hb : b ∈ box B m)
    (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e)) {d : V → ℕ}
    (he : incoming t (a+b) = outgoing p (a+b) + d) : incoming t b ≤ d := by
  intro i
  by_cases h : ∃ e ∈ B, t e = i
  · obtain ⟨e, he', rfl⟩ := h
    have hz : outgoing p (a+b) (t e) = 0 := by
      rw [outgoing_add, Pi.add_apply, outgoing_zero ha
        (fun j h => ht e he' j (mem_union_left _ h)), outgoing_zero hb
        (fun j h => ht e he' j (mem_union_right _ h)), add_zero]
    have hh := congrFun he (t e)
    rw [incoming_add, Pi.add_apply, Pi.add_apply, hz, zero_add] at hh
    exact (Nat.le_add_left _ _).trans hh.le
  · rw [incoming_zero hb (fun e he hi => h ⟨e,he,hi⟩)]
    exact Nat.zero_le _

/-- The vector of demands before processing the row out of v. -/
def earlier (t : E → V) (v : V) (d : V → ℕ) (b : E → ℕ) : V → ℕ :=
  (d - incoming t b) + Pi.single v (∑ e, b e)

omit [DecidableEq E] in
/-- Replacing the parts of the target demands supplied in the new
row by a single demand at v preserves the total. -/
theorem sum_earlier {d : V → ℕ} (v : V) (h : incoming t b ≤ d) :
    ∑ j, earlier t v d b j = ∑ j, d j := by
  have hh : ∑ j, (d j - incoming t b j) + ∑ j, incoming t b j = ∑ j, d j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (h j)
  simp only [earlier, Pi.add_apply, Pi.sub_apply, sum_add_distrib, Pi.single_apply]
  rw [sum_ite_eq', ite_eq_left (mem_univ _), ← sum_incoming t b]
  exact hh

omit [Fintype V] in
/-- The conservation equations before and after the new row are
equivalent once the incoming part is bounded by the demand. -/
theorem balance_iff {d : V → ℕ} (hb : b ∈ box B m) (hp : ∀ e ∈ B, p e = some v)
    (h : incoming t b ≤ d) :
    incoming t (a+b) = outgoing p (a+b) + d ↔
      incoming t a = outgoing p a + earlier t v d b := by
  rw [incoming_add, outgoing_add, outgoing_row hb hp]
  have he : outgoing p a + Pi.single v (∑ e, b e) + d =
      outgoing p a + earlier t v d b + incoming t b := by
    rw [earlier, add_comm (d - incoming t b), ← add_assoc, add_assoc _ (d - incoming t b),
      tsub_add_cancel_of_le h]
  rw [he, add_left_inj]

/-- Split the weighted sum at one vertex. The weight on the earlier
assignments can depend on the total throughput of the new vertex.
Consequently one can count active positions inside a block. -/
theorem prefixSum_split (Q : E → PowerSeries QQt) (hd : Disjoint A B)
    (hp : ∀ e ∈ B, p e = some v) (ht : ∀ e ∈ B, ∀ j ∈ A ∪ B, p j ≠ some (t e))
    (w : (E → ℕ) → QQt) (W : ℕ → (E → ℕ) → QQt)
    (hw : ∀ a ∈ box A m, ∀ b ∈ box B m, w (a+b) = W (∑ e, b e) a) (d : V → ℕ) :
    prefixSum p t Q (A ∪ B) m w d = ∑ b ∈ box B m, weight Q B b *
      if incoming t b ≤ d then prefixSum p t Q A m (W (∑ e, b e)) (earlier t v d b) else 0 := by
  rw [prefixSum, sum_box_union hd, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  by_cases h : incoming t b ≤ d
  · rw [ite_eq_left h, prefixSum, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    simp only [balance_iff hb hp h, weight_add Q hd ha hb, hw a ha b hb]
    split
    · ring
    · rw [mul_zero]
  · rw [ite_eq_right h, mul_zero]
    exact sum_eq_zero fun a ha => ite_eq_right (mt (incoming_le ha hb ht) h)

omit [DecidableEq V] in
/-- The product of unit series tests the zero demand vector. -/
theorem extract_one (d : V → ℕ) :
    extract (fun _ => 1) d = if d = 0 then 1 else 0 := by
  by_cases h : d = 0
  · subst d; simp [extract]
  · rw [ite_eq_right h]
    obtain ⟨v,hv⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ v) (by simp [show d v ≠ 0 from hv])

/-- Before any intermediate position is processed, only source edges
are present. The initial sum is the coefficient of their product. -/
theorem prefixSum_sources (Q : E → PowerSeries QQt) (t : E → V)
    (hp : ∀ e ∈ A, p e = none) {d : V → ℕ} (hm : ∀ i, d i ≤ m) :
    prefixSum p t Q A m (fun _ => 1) d =
      extract (receive t Q A (fun _ => 1)) d := by
  rw [prefixSum, extract_receive _ _ _ _ hm]
  refine sum_congr rfl fun a ha => ?_
  have he : outgoing p a = 0 := funext fun i =>
    outgoing_zero ha (fun e he => by rw [hp _ he]; simp)
  rw [he, zero_add, mul_one, debit]
  by_cases h : incoming t a = d
  · simp [h, extract_one]
  rw [ite_eq_right h]
  split
  · next hl =>
    have hn : d - incoming t a ≠ 0 := fun hz => h (le_antisymm hl (tsub_eq_zero_iff_le.mp hz))
    rw [extract_one, ite_eq_right hn, mul_zero]
  · rw [mul_zero]
end MacdonaldFlow.Kernel
