import StanleyConj.MacdonaldFlowKernelBox

/-!
# Coefficient extraction as a finite sum over edge assignments

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Step 2 eliminates the intermediate vertices one
at a time at fixed demands. This module shows that a coefficient of a
product of power series, one series per target, is a finite sum over
bounded assignments to the incoming edges of the products of the edge
coefficients.

## Notation

Work in ℚ(q,t) (`QQt`) and its power series ring in one variable T.
Let V be a finite set of targets, P a family of power series P_v, one
for each v ∈ V, and d : V → ℕ a demand vector. The coefficient of P at
d is

    [T^d] P := ∏_{v ∈ V} [T^(d_v)] P_v   (`extract`),

and [T^•] P denotes the function d ↦ [T^d] P. For a function g on
demand vectors and k : V → ℕ, the debit 𝔡_k g of g by k is the function

    (𝔡_k g)(d) := g(d − k) if k ≤ d coordinatewise, else 0   (`debit`).

Thus (𝔡_k [T^•] P)(d) = [T^(d − k)] P if k ≤ d. For edges E with targets
e⁺ (the argument `t`), a series Q_e for each edge and a set A of edges, the
family 𝔯_A P obtained from P by adding the edges of A is

    (𝔯_A P)_j := (∏_{e ∈ A, e⁺ = j} Q_e) P_j   (`receive`).

For the family Q_A := (Q_e)_{e ∈ A} and an assignment a : E → ℕ, the
coefficient [T^a] Q_A := ∏_{e ∈ A} [T^(a(e))] Q_e (`weight`) is the
weight of a. The sets {0, …, m}^A of bounded assignments (`box`) and
the incoming totals in(a) (`incoming`) are those of
`MacdonaldFlowKernelBox`. Parallel edges have separate coordinates.

## Main results

* `MacdonaldFlow.Kernel.extract_receive`: if d_v ≤ m for all v, then
  [T^d] (𝔯_A P) equals
  ∑_{a ∈ {0, …, m}^A} [T^a] Q_A · (𝔡_{in(a)} [T^•] P)(d).

## Sources

This is the finite form of coefficient extraction in the constant-term
calculation of the note `bdd_kernel_flows.md`, §2, on the unpushed
branch `codex/bdd-circular-lattice` (commit `fd31fdf`). The Lean outline
is step 2 of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`,
section “From edges to shifts”.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open PowerSeries Classical

variable {V E : Type*} [Fintype V] [DecidableEq V]

/-- The coefficient [T^d] P := ∏_{v ∈ V} [T^(d_v)] P_v of the family P at
the demand vector d, the product of the coefficients of the target
series P_v in the prescribed degrees d_v. -/
def extract (P : V → PowerSeries QQt) (d : V → ℕ) : QQt :=
  ∏ v, coeff (d v) (P v)

/-- The debit (𝔡_k g)(d): the value g(d − k) if k ≤ d in every coordinate,
and 0 otherwise. It is
the coefficient still to be supplied after k units have been assigned
at the targets. An assignment exceeding a demand gives 0. -/
def debit (k : V → ℕ) (g : (V → ℕ) → QQt) (d : V → ℕ) : QQt :=
  if k ≤ d then g (d-k) else 0

omit [Fintype V] [DecidableEq V] in
/-- Debits compose: 𝔡_k 𝔡_l g = 𝔡_{k+l} g. -/
theorem debit_add (k l : V → ℕ) (g : (V → ℕ) → QQt) (d : V → ℕ) :
    debit k (debit l g) d = debit (k+l) g d := by
  by_cases h : k ≤ d
  · have he : l ≤ d-k ↔ k+l ≤ d := by
      simp only [Pi.le_def, Pi.sub_apply, Pi.add_apply]
      exact forall_congr' fun i => by have hk : k i ≤ d i := h i; omega
    simp only [debit, h, ite_true, he, tsub_tsub]
  · have hn : ¬ k+l ≤ d := fun ht => h (le_trans (self_le_add_right k l) ht)
    simp only [debit, h, hn, ite_false]

/-- Multiplying the series at one target v by a series Q convolves the
coefficient with the debits of one new edge. Let P′ be the family P
with P_v replaced by Q P_v. If d_v ≤ m, then

    [T^d] P′ = ∑_{k=0}^{m} [T^k] Q · (𝔡_{k 1_v} [T^•] P)(d),

where k 1_v is the vector equal to k at v and 0 elsewhere. -/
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

/-- The series (𝔯_A P)_j := (∏_{e ∈ A, e⁺ = j} Q_e) P_j at the target j.
It multiplies P_j by the series of every edge of A with target j. -/
def receive (t : E → V) (Q : E → PowerSeries QQt) (A : Finset E)
    (P : V → PowerSeries QQt) (j : V) :=
  (∏ e ∈ A with t e = j, Q e) * P j

/-- The product [T^a] Q_A := ∏_{e ∈ A} [T^(a(e))] Q_e of the
coefficients of the edge series at the values of the assignment a. -/
def weight (Q : E → PowerSeries QQt) (A : Finset E) (a : E → ℕ) :=
  ∏ e ∈ A, coeff (a e) (Q e)

omit [Fintype V] [DecidableEq V] in
/-- For disjoint A and B, a ∈ {0, …, m}^A and b ∈ {0, …, m}^B, the weight
on A ∪ B at a + b is the product of the weights on A and B:
[T^(a+b)] Q_{A ∪ B} = [T^a] Q_A · [T^b] Q_B. -/
theorem weight_add (Q : E → PowerSeries QQt) {A B : Finset E} (hd : Disjoint A B)
    {m : ℕ} {a b : E → ℕ} (ha : a ∈ box A m) (hb : b ∈ box B m) :
    weight Q (A ∪ B) (a+b) = weight Q A a * weight Q B b := by
  rw [weight, weight, weight, prod_union hd]
  congr 1
  · exact prod_congr rfl fun e he => by simp [(mem_box.mp hb).2 e (disjoint_left.mp hd he)]
  · exact prod_congr rfl fun e he => by simp [(mem_box.mp ha).2 e (disjoint_left.mp hd.symm he)]

/-- Coefficient extraction as a finite sum over edge assignments. If every
demand satisfies d_v ≤ m, then

    [T^d] (𝔯_A P) = ∑_{a ∈ {0, …, m}^A} [T^a] Q_A · (𝔡_{in(a)} [T^•] P)(d).

The bound on the demands bounds the value on each incoming edge, so the
product of series gives a finite sum of edge weights. -/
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
