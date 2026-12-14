import StanleyConj.MacdonaldFlowKernelSourceScaling

/-!
# Imposing the return-table cuts at fixed sink demands

The modules `MacdonaldFlowKernel*` prove
`MacdonaldFlow.clearedWordIdentity` in four steps, numbered as in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. This module completes step 3. It rewrites the
cut inequalities of a return table as one inequality for each set of
sources. It then shows that a finite monomial sum equal to a shift sum
at every regular alphabet keeps its value when the terms violating a
cut are discarded. The cuts are imposed one source set at a time.

## Notation

Let s ∈ ℕ be the capacity of a table entry, r : {0, …, n−1} → ℕ the sink
demands (the row sums) and c : {0, …, n−1} → ℕ the source degrees (the
column sums). The return-table cuts (`MacdonaldFlow.Table.Cuts`) are
the inequalities

    ∑_{i ∈ A} rᵢ − ∑_{j ∈ B} cⱼ ≤ s |A| (n − |B|)

for every set A of sinks and every set B of sources. The right side is
the total capacity of the entries in the rows A and the columns outside
B. When r and c have equal totals, the cuts hold if and only if r and c
are the row and column sums of a real n by n table with entries in
[0, s] (`MacdonaldFlow.Table.exists_iff`).

The bound δ_{s,r}(B) := ∑ᵢ max(0, rᵢ − s |Bᶜ|) (`forced`), the scaled
alphabet u^{m 1_B} x with letters u^m xⱼ for j ∈ B and xⱼ otherwise
(`scale`), and the terminal function Π_{s,r}(x; a) := ∏ᵢ [T^(rᵢ)] 𝔰_a
(`sinkProduct`), where 𝔰_a is the sink series after the shift vector a
(`sink`), are those of `MacdonaldFlowKernelSourceScaling`. The shift sum 𝒟_w F(a) for the
alphabet x is that of `MacdonaldFlowKernelWord`.

## Main results

* `MacdonaldFlow.Kernel.cuts_iff_forced`: the return-table cuts hold if
  and only if δ_{s,r}(B) ≤ ∑_{j ∈ B} cⱼ for every set B of sources.
* `MacdonaldFlow.Kernel.restrict_cuts`: let w be a word with at most s
  entries. If a finite signed monomial sum in the source letters equals
  𝒟_w Π_{s,r}(x; ·)(0) at every regular alphabet x, then the subsum over
  the terms whose source degrees satisfy the return-table cuts has the
  same value at every regular alphabet.

## Sources

This is step 3 of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
“From edges to shifts”. Return tables are defined in
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2,
condition 3, and their cut conditions are stated in
`notes/inprogress/macdonald_flow_polytope/lattice_flags.md`, §3. A
written proof of the support bound (7) is in the note
`bdd_triple_kernel.md`, §3, subsection “Proof of the support bound”, on
the unpushed branch `codex/bdd-circular-lattice` (commit `f8eca6e`).
-/

noncomputable section

open Finset SymFun

namespace MacdonaldFlow.Kernel

open Classical

variable {n : ℕ}

/-- The return-table cuts in terms of source sets alone. For sink demands r
and source degrees c, the inequalities
∑_{i ∈ A} rᵢ − ∑_{j ∈ B} cⱼ ≤ s |A| (n − |B|) for all sink sets A and
source sets B hold if and only if δ_{s,r}(B) ≤ ∑_{j ∈ B} cⱼ for
every source set B. For fixed B the strongest inequality has A equal to
the set of sinks i with rᵢ ≥ s |Bᶜ|. The equivalence does not use the
equality of the total demand and the total source degree. That equality
is a separate condition for a return table. -/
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

/-- Scaling the letters of B by u^m multiplies a monomial by u^m to the
power of its total degree on B:
∏ⱼ yⱼ^(cⱼ) = (u^m)^(∑_{j ∈ B} cⱼ) ∏ⱼ xⱼ^(cⱼ) for y := u^{m 1_B} x. -/
theorem scale_monomial (x : Fin n → QQt) (c : Fin n → ℕ) (B : Finset (Fin n)) (m : ℕ) :
    (∏ j, scale B x m j ^ c j) = (u^m)^(∑ j ∈ B, c j) * ∏ j, x j ^ c j := by
  have he : (∑ j ∈ B, c j) = ∑ j, if j ∈ B then c j else 0 := by
    rw [← sum_filter]
    simp
  rw [he,← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ B <;> simp [scale, hj, mul_pow]

/-- Imposing the return-table cuts without changing the value. Let r be the
sink demands, w a word with at most s entries and ∑_{i ∈ S} bᵢ ∏ⱼ xⱼ^(c_{ij})
a finite signed sum of monomials in the source letters. Suppose it
equals 𝒟_w Π_{s,r}(x; ·)(0) at every regular alphabet x. Then at every
regular alphabet the subsum over the i ∈ S whose source degrees c_{i·}
satisfy the return-table cuts for r has the same value.

The proof imposes the inequality δ_{s,r}(B) ≤ ∑_{j ∈ B} c_{ij} for
one source set B at a time. Scaling the letters of B by u^m gives a sum
of order at least δ_{s,r}(B) by `path_order`. By `HasOrderAtLeast.restrict`
the terms of lower degree on B sum to zero. Since the identity holds at
every regular alphabet after each step, the induction continues over
the other source sets. No individual excluded term need vanish. -/
theorem restrict_cuts {s : ℕ} {α : Type*} (r : Fin n → ℕ)
    (S : Finset α) (c : α → Fin n → ℕ) (b : α → QQt) (w : List ℕ) (hw : w.length ≤ s)
    (he : ∀ x : Fin n → QQt, Regular x →
      ∑ i ∈ S, b i * ∏ j, x j ^ c i j = shiftSum x (sinkProduct s r x) w 0)
    {x : Fin n → QQt} (hx : Regular x) :
    ∑ i ∈ S with Table.Cuts s (fun l => (r l : ℝ)) (fun j => (c i j : ℝ)), b i * ∏ j, x j ^ c i j =
      shiftSum x (sinkProduct s r x) w 0 := by
  have hh (D : Finset (Finset (Fin n))) (x : Fin n → QQt) (hx : Regular x) :
      ∑ i ∈ S with ∀ B ∈ D, forced s r B ≤ ∑ j ∈ B, c i j,
        b i * ∏ j, x j ^ c i j = shiftSum x (sinkProduct s r x) w 0 := by
    induction D using Finset.induction_on generalizing x with
    | empty => simpa using he x hx
    | @insert B D _ ih =>
      let T := S.filter fun i => ∀ A ∈ D, forced s r A ≤ ∑ j ∈ A, c i j
      have ht : S.filter (fun i => ∀ A ∈ insert B D, forced s r A ≤ ∑ j ∈ A, c i j) =
          T.filter (fun i => forced s r B ≤ ∑ j ∈ B, c i j) := by
        ext i
        simp [T, and_left_comm, and_comm]
      rw [ht]
      refine Eq.trans (HasOrderAtLeast.restrict T (fun i => ∑ j ∈ B, c i j)
        (fun i => b i * ∏ j, x j ^ c i j) ?_) (ih x hx)
      have hs := path_order (s := s) hx B r w 0 (by simp [hw])
      convert hs using 1
      funext m
      rw [← ih _ (hx.scale B m)]
      exact sum_congr rfl fun i _ => by rw [scale_monomial, mul_left_comm]
  simpa only [cuts_iff_forced, mem_univ, forall_const] using hh univ x hx
end MacdonaldFlow.Kernel
