import StanleyConj.MacdonaldFlowKernelSupport

/-!
# Source cuts at fixed sink demands

For a set B of sources, the minimum required flow is the sum of
the positive deficits rᵢ − s|Bᶜ|. This one lower bound is equivalent
to the inequalities for all sink sets A in the bounded return-table
problem. We impose the cuts one at a time while preserving the value
of the sum at every regular alphabet.
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical

variable {n : ℕ}

/-- Rewrite all sink-source cuts in terms of source subsets alone.
For fixed B the strongest inequality is obtained by taking the sinks
i with rᵢ > s |Bᶜ|. The total degree in B must be at least
`forced s r B`. This equivalence of inequalities needs no equality
of totals. To infer a return table one must also check the totals. -/
theorem cuts_iff_forced (s : ℕ) (r c : Fin n → ℕ) :
    Table.Cuts s (fun i => (r i : ℝ)) (fun j => (c j : ℝ)) ↔
      ∀ B : Finset (Fin n), forced s r B ≤ ∑ j ∈ B, c j := by
  have cut (A B : Finset (Fin n)) :
      (∑ i ∈ A, (r i : ℝ)) - ∑ j ∈ B, (c j : ℝ) ≤
          s * (A.card : ℝ) * (Fintype.card (Fin n) - (B.card : ℝ)) ↔
        (∑ i ∈ A, r i) ≤ (∑ j ∈ B, c j) + ∑ _i ∈ A, s * (Bᶜ).card := by
    have he : (Fintype.card (Fin n):ℝ) - B.card = ((Bᶜ).card : ℝ) := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
    rw [he, sub_le_iff_le_add', sum_const, smul_eq_mul, mul_comm (s:ℝ), mul_assoc]
    norm_cast
  constructor
  · intro h B
    let A := univ.filter (fun i => s * (Bᶜ).card ≤ r i)
    have hh := (cut A B).mp (h A B)
    have he : forced s r B = ∑ i ∈ A, (r i - s * (Bᶜ).card) := by
      symm
      exact sum_subset (subset_univ _) fun i hi hn =>
        Nat.sub_eq_zero_of_le (le_of_not_ge fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    rw [he]
    apply Nat.le_of_add_le_add_right (b := ∑ _i ∈ A, s * (Bᶜ).card)
    rw [← sum_add_distrib]
    exact le_trans (le_of_eq (sum_congr rfl fun i hi =>
      Nat.sub_add_cancel (mem_filter.mp hi).2)) hh
  · intro h A B
    apply (cut A B).mpr
    have he : ∑ i ∈ A, (r i - s * (Bᶜ).card) ≤ ∑ j ∈ B, c j :=
      (sum_le_sum_of_subset (subset_univ _)).trans (h B)
    apply le_trans _ (Nat.add_le_add_right he _)
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => by omega

/-- A single source scaling multiplies a monomial by exactly its
total degree on B. -/
theorem scale_monomial (x : Fin n → QQt) (c : Fin n → ℕ) (B : Finset (Fin n)) (m : ℕ) :
    (∏ j, scale B x m j ^ c j) = (u^m)^(∑ j ∈ B, c j) * ∏ j, x j ^ c j := by
  have he : (∑ j ∈ B, c j) = ∑ j, if j ∈ B then c j else 0 := by
    rw [← sum_filter]
    simp
  rw [he,← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ B <;> simp [scale, hj, mul_pow]

/-- Suppose a finite signed monomial sum at fixed sink demands r agrees
with the difference word for every regular source alphabet, and the
word has at most s steps. Restricting to terms satisfying all return
cuts preserves its value.

For each source subset B, scale its letters together. `path_order`
bounds the order at zero and `AtLeast.restrict` discards the forbidden
degrees by cancellation. After this cut the identity still holds
at every regular alphabet, permitting induction over the other cuts.
The argument does not require any individual excluded term to vanish. -/
theorem restrict_cuts {s : ℕ} {α : Type*} (r : Fin n → ℕ)
    (S : Finset α) (c : α → Fin n → ℕ) (b : α → QQt) (w : List ℕ) (hw : w.length ≤ s)
    (he : ∀ x : Fin n → QQt, Regular x →
      ∑ i ∈ S, b i * ∏ j, x j ^ c i j = pathSum x (sinkProduct s r x) w 0)
    {x : Fin n → QQt} (hx : Regular x) :
    ∑ i ∈ S with Table.Cuts s (fun l => (r l : ℝ)) (fun j => (c i j : ℝ)), b i * ∏ j, x j ^ c i j =
      pathSum x (sinkProduct s r x) w 0 := by
  have hh (D : Finset (Finset (Fin n))) (x : Fin n → QQt) (hx : Regular x) :
      ∑ i ∈ S with ∀ B ∈ D, forced s r B ≤ ∑ j ∈ B, c i j,
        b i * ∏ j, x j ^ c i j = pathSum x (sinkProduct s r x) w 0 := by
    induction D using Finset.induction_on generalizing x with
    | empty => simpa using he x hx
    | @insert B D _ ih =>
      let T := S.filter fun i => ∀ A ∈ D, forced s r A ≤ ∑ j ∈ A, c i j
      have ht : S.filter (fun i => ∀ A ∈ insert B D, forced s r A ≤ ∑ j ∈ A, c i j) =
          T.filter (fun i => forced s r B ≤ ∑ j ∈ B, c i j) := by
        ext i
        simp [T, and_left_comm, and_comm]
      rw [ht]
      refine Eq.trans (AtLeast.restrict T (fun i => ∑ j ∈ B, c i j)
        (fun i => b i * ∏ j, x j ^ c i j) ?_) (ih x hx)
      have hs := path_order (s := s) hx B r w 0 (by simp [hw])
      convert hs using 1
      funext m
      rw [← ih _ (hx.scale B m)]
      exact sum_congr rfl fun i _ => by rw [scale_monomial, mul_left_comm]
  simpa only [cuts_iff_forced, mem_univ, forall_const] using hh univ x hx
end MacdonaldFlow.Kernel
