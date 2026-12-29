import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Quotient
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Counting chains of set partitions

This file proves the count in §6 of `notes/macdonald_cumulants/schur_positivity.md`. The alternating
sum of the numbers of strict chains from the one-block partition to a partition with k blocks is
(−1)^(k−1) (k−1)!. In Mathlib's order on setoids finer partitions are smaller, so the chains descend
from ⊤.

The proof counts colourings of the blocks. A colouring is a coarser partition together with an
injective choice of colours, so powers of the variable are sums of falling factorials. Comparing
linear coefficients gives the recurrence for the signed factorials.

These are the coefficients in Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking
functions*, arXiv:1707.02656v2, (2), p. 3, https://arxiv.org/pdf/1707.02656v2#page=3.
-/

namespace Dolega
noncomputable section
open Classical Polynomial Finset
variable {ι : Type} [Fintype ι]

/-- A set partition is determined by its relation on pairs of indices. -/
scoped instance partitionFintype : Fintype (Setoid ι) :=
  Fintype.ofInjective (fun p : Setoid ι => p.r) fun _ _ h => Setoid.eq_iff_rel_eq.mpr h

/-- The number of blocks, including blocks whose input diagrams are empty. -/
def blocks (π : Setoid ι) : ℕ := Fintype.card (Quotient π)

/-- Strict refinement increases the number of blocks. -/
theorem blocks_lt {π τ : Setoid ι} (h : π < τ) : blocks τ < blocks π := by
  apply Fintype.card_lt_of_surjective_not_injective (Setoid.map_of_le h.le)
  · intro q
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk π i, rfl⟩
  · intro hinj
    apply h.not_ge
    intro i j hij
    exact Quotient.exact (hinj (show Setoid.map_of_le h.le (Quotient.mk π i) =
        Setoid.map_of_le h.le (Quotient.mk π j) from Quotient.sound hij))

/-- A colouring of the blocks of π determines its partition into colour
classes τ, and an injective choice of colours on the blocks of τ. -/
def colouringEquiv (π : Setoid ι) (n : ℕ) :
    (Σ τ : {τ : Setoid ι // π ≤ τ}, Quotient τ.val ↪ Fin n) ≃ (Quotient π → Fin n) := by
  let F (a : Σ τ : {τ : Setoid ι // π ≤ τ}, Quotient τ.val ↪ Fin n) :=
    a.2 ∘ Setoid.map_of_le a.1.property
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨⟨τ, ht⟩, f⟩ ⟨⟨σ, hs⟩, g⟩ he
    have h (i : ι) : f (Quotient.mk τ i) = g (Quotient.mk σ i) :=
      congrFun he (Quotient.mk π i)
    have : τ = σ := by
      apply Setoid.ext
      intro i j
      rw [← Quotient.eq, ← Quotient.eq, ← f.injective.eq_iff, ← g.injective.eq_iff, h, h]
    subst σ
    have : f = g := by
      apply Function.Embedding.ext
      intro q
      obtain ⟨i, rfl⟩ := Quotient.exists_rep q
      exact h i
    subst g
    rfl
  · intro f
    let g := f ∘ Quotient.mk π
    have h : π ≤ Setoid.ker g := fun _ _ he => congrArg f (Quotient.sound he)
    refine ⟨⟨⟨Setoid.ker g, h⟩, ⟨Setoid.kerLift g, Setoid.kerLift_injective g⟩⟩, ?_⟩
    funext q
    obtain ⟨i, rfl⟩ := Quotient.exists_rep q
    rfl

/-- The falling factorial counts injections from blocks into colours.
Summing over coarsenings gives the polynomial counting all colourings. -/
theorem sum_descPochhammer (π : Setoid ι) :
    ∑ τ : {τ : Setoid ι // π ≤ τ}, descPochhammer ℤ (blocks τ.val) = X ^ blocks π := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨n, rfl⟩
  have h := Fintype.card_congr (colouringEquiv π n)
  simp only [Fintype.card_sigma, Fintype.card_embedding_eq, Fintype.card_fun,
    Fintype.card_fin] at h
  simp only [Set.mem_ofPred_eq, eval_finsetSum, descPochhammer_eval_eq_descFactorial,
    eval_pow, eval_X, blocks, ← Nat.cast_sum, h, Nat.cast_pow]

/-- Dołęga's coefficient of a partition with k blocks in (2). -/
def weight (k : ℕ) : ℤ := (-1) ^ (k - 1) * (k - 1).factorial

/-- The linear coefficient of the falling factorial gives the weight for
any positive number of blocks. -/
theorem coeff_descPochhammer {k : ℕ} (hk : 0 < k) :
    (descPochhammer ℤ k).coeff 1 = weight k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [descPochhammer_succ_left, coeff_X_mul, coeff_zero_eq_eval_zero,
    eval_comp, eval_sub, eval_X, eval_one, zero_sub, weight, Nat.succ_sub_one]
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    ring

variable [Nonempty ι]

/-- Every partition of a nonempty input has at least one block. -/
theorem blocks_pos (π : Setoid ι) : 0 < blocks π :=
  Fintype.card_pos_iff.mpr ⟨Quotient.mk π (Classical.arbitrary ι)⟩

/-- The one-block partition is the initial vertex in the note. -/
theorem blocks_eq_one_iff (π : Setoid ι) : blocks π = 1 ↔ π = ⊤ := by
  rw [← Quotient.subsingleton_iff, ← Fintype.card_le_one_iff_subsingleton]
  exact ⟨le_of_eq, fun h => le_antisymm h (blocks_pos π)⟩

/-- The sum of the proposed weights over all coarsenings vanishes unless
π is the one-block partition. This is the Möbius recurrence of §6. -/
theorem sum_weight (π : Setoid ι) :
    ∑ τ : {τ : Setoid ι // π ≤ τ}, weight (blocks τ.val) = if π = ⊤ then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] => p.coeff 1) (sum_descPochhammer π)
  simpa only [finsetSum_coeff, coeff_descPochhammer (blocks_pos _), coeff_X_pow,
    eq_comm (a := 1) (b := blocks π), blocks_eq_one_iff] using h

/-- A chain of k strict refinement steps from the one-block partition to π.
The last step can split any number of blocks. -/
inductive Chain : Setoid ι → ℕ → Type
  | start : Chain ⊤ 0
  | snoc {τ π : Setoid ι} {k : ℕ} (c : Chain τ k) (h : π < τ) : Chain π (k + 1)

/-- A zero-step chain exists only at the one-block partition. -/
def Chain.zeroEquiv (π : Setoid ι) : Chain π 0 ≃ PLift (π = ⊤) where
  toFun c := by cases c; exact ⟨rfl⟩
  invFun h := by rw [h.down]; exact .start
  left_inv c := by cases c; rfl
  right_inv _ := Subsingleton.elim _ _

/-- Removing the last step identifies chains with a choice of strict
coarsening and a chain ending at that coarsening. -/
def Chain.succEquiv (π : Setoid ι) (k : ℕ) :
    Chain π (k + 1) ≃ Σ τ : {τ : Setoid ι // π < τ}, Chain τ.val k where
  toFun
    | .snoc c h => ⟨⟨_, h⟩, c⟩
  invFun a := .snoc a.2 a.1.property
  left_inv c := by cases c; rfl
  right_inv a := by rcases a with ⟨⟨_, _⟩, _⟩; rfl

/-- There are finitely many chains in each degree with prescribed endpoint. -/
instance Chain.fintype (π : Setoid ι) (k : ℕ) : Fintype (Chain π k) := by
  induction k generalizing π with
  | zero => exact Fintype.ofEquiv _ (zeroEquiv π).symm
  | succ k ih =>
    letI : ∀ τ : {τ : Setoid ι // π < τ}, Fintype (Chain τ.val k) := fun τ => ih τ.val
    exact Fintype.ofEquiv _ (succEquiv π k).symm

/-- The dimension bound of (5) follows because each step adds at least one block. -/
theorem Chain.length_lt_blocks {π : Setoid ι} {k : ℕ} (c : Chain π k) : k < blocks π := by
  induction c with
  | start => exact blocks_pos _
  | snoc _ h ih => exact lt_of_le_of_lt ih (blocks_lt h)

/-- In order r the complex has no terms in degrees at least r. -/
theorem Chain.length_lt_card {π : Setoid ι} {k : ℕ} (c : Chain π k) :
    k < Fintype.card ι :=
  c.length_lt_blocks.trans_le (Fintype.card_quotient_le π)

/-- The signed count at a fixed endpoint, truncated before degree n. -/
def chainSum (π : Setoid ι) (n : ℕ) : ℤ :=
  ∑ k ∈ range n, (-1 : ℤ) ^ k * Fintype.card (Chain π k)

omit [Nonempty ι] in
/-- Appending π to a chain ending at a strict coarsening reverses its sign.
The only extra contribution is the initial vertex. -/
theorem chainSum_succ (π : Setoid ι) (n : ℕ) :
    chainSum π (n + 1) =
      -(∑ τ : {τ : Setoid ι // π < τ}, chainSum τ.val n) + if π = ⊤ then 1 else 0 := by
  have h0 : Fintype.card (Chain π 0) = if π = ⊤ then 1 else 0 := by
    rw [Fintype.card_congr (Chain.zeroEquiv π)]
    split
    · next h => exact Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun _ => Subsingleton.elim _ _⟩
    · next h => exact Fintype.card_eq_zero_iff.mpr ⟨fun h' => h h'.down⟩
  unfold chainSum
  rw [sum_range_succ', h0, pow_zero, one_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    sum_comm (s := univ), ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [Fintype.card_congr (Chain.succEquiv π k), Fintype.card_sigma, Nat.cast_sum,
    pow_succ, mul_neg_one, neg_mul, mul_sum]

/-- The truncated alternating sum equals the signed factorial once the truncation includes all
chains that end at π. -/
theorem chainSum_eq_weight (π : Setoid ι) (n : ℕ) (hn : blocks π ≤ n) :
    chainSum π n = weight (blocks π) := by
  induction n generalizing π with
  | zero => exact (not_lt_of_ge hn (blocks_pos π)).elim
  | succ n ih =>
    let S := univ.filter (fun τ => π ≤ τ)
    have hπ : π ∈ S := by simp [S]
    have hS (τ) : τ ∈ S.erase π ↔ π < τ := by
      simp only [mem_erase, S, mem_filter, mem_univ, true_and, lt_iff_le_and_ne]
      rw [ne_comm, and_comm]
    have h := sum_weight π
    rw [← sum_subtype S (by simp [S]) (fun τ => weight (blocks τ)),
      ← sum_erase_add S _ hπ, sum_subtype _ hS] at h
    have eq (τ : {τ : Setoid ι // π < τ}) : chainSum τ.val n = weight (blocks τ.val) :=
      ih τ.val (Nat.le_of_lt_succ ((blocks_lt τ.property).trans_le hn))
    rw [chainSum_succ, ← h]
    simp_rw [eq]
    exact neg_add_cancel_left _ _

/-- The alternating sum of the numbers of chains from the one-block partition to a partition with k
blocks is (−1)^(k−1) (k−1)!, as in §6 of the note. -/
theorem alternating_chain_count (π : Setoid ι) :
    ∑ k ∈ range (Fintype.card ι), (-1 : ℤ) ^ k * Fintype.card (Chain π k) =
      (-1 : ℤ) ^ (blocks π - 1) * (blocks π - 1).factorial :=
  chainSum_eq_weight π _ (Fintype.card_quotient_le π)

end
end Dolega
