import StanleyConj.MacdonaldFlowKernelBlock

/-!
# Finite assignments on disjoint edge sets

For the constant term argument in `fd31fdf:notes/bdd_kernel_flows.md`,
§2, work at fixed sink demand. We sum over bounded nonnegative
assignments extended by zero outside the specified edges. The same
functions index all partial graphs. Splitting at a vertex then means
writing the assignment uniquely as a sum of disjoint parts.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E} {m : ℕ}

/-- The assignments supported on A with each coordinate at most m. -/
def box (A : Finset E) (m : ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun e => if e ∈ A then range (m+1) else {0}

/-- The bound and support conditions for an assignment. -/
theorem mem_box {a : E → ℕ} :
    a ∈ box A m ↔ (∀ e, a e ≤ m) ∧ ∀ e ∉ A, a e = 0 := by
  rw [box, Fintype.mem_piFinset]
  constructor
  · intro h
    constructor
    · intro e
      have := h e
      split at this <;> simp_all only [mem_range, mem_singleton] <;> omega
    · intro e he
      simpa only [ite_eq_right he, mem_singleton] using h e
  · rintro ⟨hb,hz⟩ e
    split
    · exact mem_range.mpr (Nat.lt_succ_of_le (hb e))
    · exact mem_singleton.mpr (hz e ‹_›)

/-- The empty set of edges admits exactly the zero assignment. -/
theorem box_empty (m : ℕ) : box (∅ : Finset E) m = {0} := by
  ext a
  rw [mem_box, mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (notMem_empty _), by rintro rfl; simp⟩

/-- Restrict a full assignment to a specified set of edges. -/
def part (A : Finset E) (a : E → ℕ) (e : E) := if e ∈ A then a e else 0

/-- Adding assignments on disjoint sets preserves the individual bound. -/
theorem add_mem_box (hd : Disjoint A B) {a b : E → ℕ} (ha : a ∈ box A m) (hb : b ∈ box B m) :
    a+b ∈ box (A ∪ B) m := by
  rw [mem_box] at ha hb ⊢
  constructor
  · intro e
    by_cases h : e ∈ A
    · simpa only [Pi.add_apply, hb.2 e (disjoint_left.mp hd h), add_zero] using ha.1 e
    · simpa only [Pi.add_apply, ha.2 e h, zero_add] using hb.1 e
  · intro e he
    simp only [mem_union, not_or] at he
    simp only [Pi.add_apply, ha.2 _ he.1, hb.2 _ he.2, add_zero]

/-- An assignment on a disjoint union is uniquely determined by
two independent assignments. Both sums count each vector once. -/
theorem sum_box_union (hd : Disjoint A B) (m : ℕ) (f : (E → ℕ) → QQt) :
    ∑ a ∈ box (A ∪ B) m, f a = ∑ a ∈ box A m, ∑ b ∈ box B m, f (a+b) := by
  have he {a b : E → ℕ} (ha : a ∈ box A m) (hb : b ∈ box B m) :
      (part A (a+b), part B (a+b)) = (a,b) := by
    rw [mem_box] at ha hb
    apply Prod.ext <;> funext e <;> simp only [part, Pi.add_apply]
    · split
      · rw [hb.2 e (disjoint_left.mp hd ‹_›), add_zero]
      · exact (ha.2 e ‹_›).symm
    · split
      · rw [ha.2 e (disjoint_left.mp hd.symm ‹_›), zero_add]
      · exact (hb.2 e ‹_›).symm
  have hp (A : Finset E) (a : E → ℕ) (h : ∀ e, a e ≤ m) : part A a ∈ box A m := by
    rw [mem_box]
    exact ⟨fun e => by unfold part; split; exact h e; exact Nat.zero_le _,
      fun e he => ite_eq_right he⟩
  rw [← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 + p.2) (fun a _ => (part A a, part B a)) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · exact fun p h => add_mem_box hd (mem_product.mp h).1 (mem_product.mp h).2
  · intro a ha
    exact mem_product.mpr ⟨hp A a (mem_box.mp ha).1, hp B a (mem_box.mp ha).1⟩
  · exact fun p h => he (mem_product.mp h).1 (mem_product.mp h).2
  · intro a ha
    funext e
    by_cases h : e ∈ A
    · simp [part,h,disjoint_left.mp hd h]
    by_cases k : e ∈ B
    · simp [part,h,k]
    simp [part,h,k,(mem_box.mp ha).2 e (by simp [h,k])]

/-- Sum over one more edge using its natural number coordinate. -/
theorem sum_box_insert {e : E} (he : e ∉ A) (m : ℕ) (f : (E → ℕ) → QQt) :
    ∑ b ∈ box (insert e A) m, f b =
      ∑ k ∈ range (m+1), ∑ b ∈ box A m, f (Pi.single e k + b) := by
  rw [← singleton_union, sum_box_union (disjoint_singleton_left.mpr he)]
  symm
  refine sum_bij' (fun k _ => Pi.single e k) (fun b _ => b e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    rw [mem_box]
    refine ⟨fun i => ?_, fun i hi => Pi.single_eq_of_ne (mt mem_singleton.mpr hi) _⟩
    rw [Pi.single_apply]
    split
    · exact Nat.le_of_lt_succ (mem_range.mp hk)
    · exact Nat.zero_le _
  · exact fun b hb => mem_range.mpr (Nat.lt_succ_of_le ((mem_box.mp hb).1 e))
  · intro k _; simp
  · intro b hb
    funext i
    rw [Pi.single_apply]
    split
    · subst i; rfl
    · exact ((mem_box.mp hb).2 i (by simpa using ‹i ≠ e›)).symm

variable {V : Type*} [DecidableEq V]

/-- Total incoming assignment at each target, including parallel edges. -/
def incoming (t : E → V) (a : E → ℕ) (v : V) : ℕ :=
  ∑ e with t e = v, a e

omit [DecidableEq E] in
/-- Adding assignments adds their incoming vectors. -/
theorem incoming_add (t : E → V) (a b : E → ℕ) :
    incoming t (a+b) = incoming t a + incoming t b := by
  ext v
  simp [incoming, sum_add_distrib]

/-- A single edge contributes its coordinate only at its own target. -/
theorem incoming_single (t : E → V) (e : E) (k : ℕ) :
    incoming t (Pi.single e k) = Pi.single (t e) k := by
  ext v
  by_cases hv : v = t e
  · subst v
    rw [incoming, sum_eq_single e]
    · simp
    · exact fun i _ he => by simp [he]
    · simp
  rw [incoming, Pi.single_eq_of_ne hv, sum_eq_zero]
  intro i hi
  have h : i ≠ e := fun h => hv (by rw [← h]; exact (mem_filter.mp hi).2.symm)
  simp [h]

omit [DecidableEq E] in
/-- A nonzero coordinate is bounded by the demand at its target. -/
theorem le_incoming (t : E → V) (a : E → ℕ) (e : E) : a e ≤ incoming t a (t e) :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

omit [DecidableEq E] in
/-- The sum of all demands counts each edge once. -/
theorem sum_incoming [Fintype V] (t : E → V) (a : E → ℕ) :
    ∑ v, incoming t a v = ∑ e, a e := by
  simp only [incoming, sum_filter]
  rw [sum_comm]
  simp
end MacdonaldFlow.Kernel
