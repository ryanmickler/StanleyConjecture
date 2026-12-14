import StanleyConj.MacdonaldFlowKernelBox

/-!
# Coefficient extraction on the incoming edges

A fixed vector of demands bounds each incoming edge. We can therefore
multiply the ordinary generating functions independently at each target
and recover the coefficient as an actual finite sum of edge weights.
Parallel edges have separate coordinates throughout.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- Evaluate the independent target series at the prescribed degrees. -/
def extract (P : V → PowerSeries QQt) (d : V → ℕ) : QQt :=
  ∏ v, coeff (d v) (P v)

/-- The part of a coefficient left to supply after assigning k units
at the targets. A demand violation gives zero. -/
def debit (k : V → ℕ) (g : (V → ℕ) → QQt) (d : V → ℕ) : QQt :=
  if k ≤ d then g (d-k) else 0

omit [Fintype V] [DecidableEq V] in
/-- Successive debits can be combined before evaluating. -/
theorem debit_add (k l : V → ℕ) (g : (V → ℕ) → QQt) (d : V → ℕ) :
    debit k (debit l g) d = debit (k+l) g d := by
  by_cases h : k ≤ d
  · have he : l ≤ d-k ↔ k+l ≤ d := by
      simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply]
      exact forall_congr' fun i => by have hk : k i ≤ d i := h i; omega
    simp only [debit, h, ite_true, he, tsub_tsub]
  · have hn : ¬ k+l ≤ d := fun ht => h (le_trans (self_le_add_right k l) ht)
    simp only [debit, h, hn, ite_false]

/-- Multiplying the series at one target by Q convolves its coefficient
with the debits for the new edge. -/
theorem extract_mul (P : V → PowerSeries QQt) (v : V) (Q : PowerSeries QQt)
    {m : ℕ} {d : V → ℕ} (hm : d v ≤ m) :
    extract (fun j => (if v = j then Q else 1) * P j) d =
      ∑ k ∈ range (m+1), coeff k Q * debit (Pi.single v k) (extract P) d := by
  have hle (k : ℕ) : Pi.single v k ≤ d ↔ k ≤ d v := by
    constructor
    · intro h; simpa using h v
    · intro h i
      by_cases he : i = v
      · subst i; simpa using h
      · simp [he]
  have hg (j : V) (hj : j ∈ univ.erase v) :
      coeff (d j) ((if v = j then Q else 1) * P j) = coeff (d j) (P j) := by
    rw [ite_eq_right (mem_erase.mp hj).1.symm, one_mul]
  rw [extract, ← mul_prod_erase _ _ (mem_univ v), prod_congr rfl hg,
    ite_eq_left rfl, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i Q * coeff j (P v)), sum_mul]
  symm
  rw [← sum_subset (s₁ := range (d v+1)) (s₂ := range (m+1))
    (range_mono (Nat.succ_le_succ hm)) ?_]
  · refine sum_congr rfl fun k hk => ?_
    rw [debit, ite_eq_left ((hle k).mpr (Nat.le_of_lt_succ (mem_range.mp hk))), extract,
      ← mul_prod_erase _ _ (mem_univ v), Pi.sub_apply, Pi.single_eq_same, mul_assoc]
    congr 2
    exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
  · intro k _ hk
    have ht : ¬ k ≤ d v := by simpa using hk
    rw [debit, ite_eq_right (mt (hle k).mp ht), mul_zero]

variable [DecidableEq E] [Fintype E]

/-- The independent target series with all new edge factors included. -/
def receive (t : E → V) (Q : E → PowerSeries QQt) (A : Finset E)
    (P : V → PowerSeries QQt) (j : V) :=
  (∏ e ∈ A with t e = j, Q e) * P j

/-- The product of the individual coefficients in an assignment. -/
def weight (Q : E → PowerSeries QQt) (A : Finset E) (a : E → ℕ) :=
  ∏ e ∈ A, coeff (a e) (Q e)

omit [Fintype V] [DecidableEq V] in
/-- The weight on disjoint supports multiplies. -/
theorem weight_add (Q : E → PowerSeries QQt) {A B : Finset E} (hd : Disjoint A B)
    {m : ℕ} {a b : E → ℕ} (ha : a ∈ box A m) (hb : b ∈ box B m) :
    weight Q (A ∪ B) (a+b) = weight Q A a * weight Q B b := by
  rw [weight, weight, weight, prod_union hd]
  congr 1
  · exact prod_congr rfl fun e he => by simp [(mem_box.mp hb).2 e (disjoint_left.mp hd he)]
  · exact prod_congr rfl fun e he => by simp [(mem_box.mp ha).2 e (disjoint_left.mp hd.symm he)]

/-- An ordinary product of incoming series computes the sum over all
bounded assignments of the new edges. A bound on individual target
demands suffices. -/
theorem extract_receive (t : E → V) (Q : E → PowerSeries QQt) (A : Finset E)
    (P : V → PowerSeries QQt) {m : ℕ} {d : V → ℕ} (hm : ∀ v, d v ≤ m) :
    extract (receive t Q A P) d =
      ∑ a ∈ box A m, weight Q A a * debit (incoming t a) (extract P) d := by
  induction A using Finset.induction_on generalizing d with
  | empty =>
    simp [extract, receive, box_empty, weight, debit, show incoming t 0 = 0 by ext; simp [incoming]]
  | @insert e A he ih =>
    have hr : receive t Q (insert e A) P =
        fun v => (if t e = v then Q e else 1) * receive t Q A P v := by
      funext v
      simp only [receive, prod_filter, prod_insert he, mul_assoc]
    rw [hr, extract_mul _ _ _ (hm _), sum_box_insert he]
    refine sum_congr rfl fun k hk => ?_
    have hw (b : E → ℕ) (hb : b ∈ box A m) :
        weight Q (insert e A) (Pi.single e k + b) = coeff k (Q e) * weight Q A b := by
      have h0 : Pi.single e k ∈ box ({e} : Finset E) m := by
        rw [mem_box]
        refine ⟨fun j => ?_, fun j hj => by simp [show j ≠ e by simpa using hj]⟩
        by_cases h : j = e
        · subst j; simpa using Nat.le_of_lt_succ (mem_range.mp hk)
        · simp [h]
      rw [← singleton_union, weight_add Q (disjoint_singleton_left.mpr he) h0 hb]
      simp [weight]
    have hs : ∀ j, (d - Pi.single (t e) k : V → ℕ) j ≤ m :=
      fun j => (Nat.sub_le _ _).trans (hm j)
    have hsum : debit (Pi.single (t e) k) (extract (receive t Q A P)) d =
        ∑ b ∈ box A m, weight Q A b *
          debit (Pi.single (t e) k) (debit (incoming t b) (extract P)) d := by
      by_cases hh : Pi.single (t e) k ≤ d
      · simp only [debit, hh, ite_true]
        exact ih hs
      · simp only [debit, hh, ite_false, mul_zero, sum_const_zero]
    rw [hsum, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [hw b hb, debit_add, incoming_add, incoming_single, mul_assoc]
end MacdonaldFlow.Kernel
