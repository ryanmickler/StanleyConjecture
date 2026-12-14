import StanleyConj.MacdonaldFlowKernelBlock

/-!
# Bounded edge assignments on finite edge sets

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate vertices one
at a time at fixed demands. It replaces each constant term of the
source note by a finite sum over bounded natural-number assignments to
the edges. This module defines these index sets, decomposes them over
disjoint edge sets and records the incoming total at each target.

## Notation

Let E be a finite set of edges, A ⊆ E and m a natural number. The
assignments on A bounded by m form the finite set

    {0, …, m}^A := {a : E → ℕ | a(e) ≤ m for all e, a(e) = 0 for e ∉ A}   (`box`).

All partial graphs use the same function type E → ℕ, extended by zero.
The restriction a|_A of a to A (`part`) equals a on A and 0 outside A.
For a map E → V (the argument `t`) sending each edge e to its target e⁺,
the incoming total of a at v is

    in(a)(v) := ∑_{e : e⁺ = v} a(e)   (`incoming`).

Parallel edges are separate elements of E.

## Main results

* `MacdonaldFlow.Kernel.sum_box_union`: for disjoint A and B, a sum over
  {0, …, m}^(A ∪ B) is the double sum over a ∈ {0, …, m}^A and
  b ∈ {0, …, m}^B of the summand at a + b.
* `MacdonaldFlow.Kernel.sum_box_insert`: adding one edge e gives a sum
  over its value k ∈ {0, …, m}.
* `MacdonaldFlow.Kernel.incoming_add` and
  `MacdonaldFlow.Kernel.incoming_single`: incoming totals are additive,
  and a single edge contributes only at its target.

## Sources

This is the finite form of the constant-term calculation in the note
`bdd_kernel_flows.md`, §2, on the unpushed branch
`codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean outline is
step 2 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

variable {E : Type*} [Fintype E] [DecidableEq E] {A B : Finset E} {m : ℕ}

/-- The finite set {0, …, m}^A of assignments a : E → ℕ with a(e) ≤ m for
every edge e and a(e) = 0 for every edge e outside A. -/
def box (A : Finset E) (m : ℕ) : Finset (E → ℕ) :=
  Fintype.piFinset fun e => if e ∈ A then range (m+1) else {0}

/-- a ∈ {0, …, m}^A if and only if a(e) ≤ m for all e and a(e) = 0 for all
e ∉ A. -/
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

/-- For the empty edge set, {0, …, m}^∅ consists of the zero assignment only. -/
theorem box_empty (m : ℕ) : box (∅ : Finset E) m = {0} := by
  ext a
  rw [mem_box, mem_singleton]
  exact ⟨fun h => funext fun i => h.2 i (notMem_empty _), by rintro rfl; simp⟩

/-- The restriction a|_A of the assignment a to the edge set A. It equals
a(e) for e ∈ A and 0 for e ∉ A. -/
def part (A : Finset E) (a : E → ℕ) (e : E) := if e ∈ A then a e else 0

/-- If A and B are disjoint, a ∈ {0, …, m}^A and b ∈ {0, …, m}^B, then
a + b ∈ {0, …, m}^(A ∪ B). -/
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

/-- For disjoint A and B,

    ∑_{c ∈ {0, …, m}^(A ∪ B)} f(c) = ∑_{a ∈ {0, …, m}^A} ∑_{b ∈ {0, …, m}^B} f(a + b).

Each c is written once as a + b, with a := c|_A and b := c|_B. -/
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

/-- For an edge e ∉ A, a sum over {0, …, m}^(A ∪ {e}) equals the sum
over k ∈ {0, …, m} and b ∈ {0, …, m}^A of the summand at the assignment equal
to k at e plus b. -/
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

/-- The incoming total in(a)(v) := ∑_{e : e⁺ = v} a(e) of the
assignment a at the target v, where t sends each edge to its target.
Parallel edges are counted separately. -/
def incoming (t : E → V) (a : E → ℕ) (v : V) : ℕ :=
  ∑ e with t e = v, a e

omit [DecidableEq E] in
/-- Incoming totals are additive: in(a + b) = in(a) + in(b). -/
theorem incoming_add (t : E → V) (a b : E → ℕ) :
    incoming t (a+b) = incoming t a + incoming t b := by
  ext v
  simp [incoming, sum_add_distrib]

/-- The assignment with value k on the edge e and 0 elsewhere has incoming
total k at e⁺ and 0 at every other target. -/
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
/-- The value a(e) on an edge is at most the incoming total in(a)(e⁺)
at its target. -/
theorem le_incoming (t : E → V) (a : E → ℕ) (e : E) : a e ≤ incoming t a (t e) :=
  single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _,rfl⟩)

omit [DecidableEq E] in
/-- The incoming totals over all targets sum to the total ∑_e a(e) of the
assignment. -/
theorem sum_incoming [Fintype V] (t : E → V) (a : E → ℕ) :
    ∑ v, incoming t a v = ∑ e, a e := by
  simp only [incoming, sum_filter]
  rw [sum_comm]
  simp
end MacdonaldFlow.Kernel
