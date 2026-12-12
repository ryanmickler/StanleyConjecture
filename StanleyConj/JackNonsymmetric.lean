import StanleyConj.JackTableauRotation

/-!
# Recursive construction of nonsymmetric Jack polynomials

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Corollary 4.2 and Proposition
4.3, p. 7, the remark after Theorem 4.6, p. 9, and the proof of Theorem 5.1, p. 13. We define
`nonsymF` using creation and adjacent transposition in the `F` normalization. This definition
uses neither tableaux nor the eigenfunction characterization. `JackOrbitMinimum` later
identifies its monic normalization by a limit of interpolation polynomials.
-/

noncomputable section
open scoped Classical
open KnopInterp Finset MvPolynomial
namespace SymFun.KnopSahi
local notation "K" => RatFunc ℚ
variable {n : ℕ}

/-- Index of the last nonempty row, or zero for the empty composition. On nonempty
compositions, subtracting this index from `n` counts trailing zero rows. -/
def lastOccupiedRow (a : Fin (n+1) → ℕ) : ℕ :=
  univ.sup fun j => if a j ≠ 0 then j.val else 0

/-- If a nonzero composition ends in zero, some positive row can move down one place into an
empty row so that the number of trailing zeros strictly decreases. -/
theorem exists_swap_decreasing_trailing_zeros (a : Fin (n+1) → ℕ)
    (ha : a ≠ 0) (hz : a (Fin.last n) = 0) :
    ∃ i : Fin n, 0 < a i.castSucc ∧ a i.succ = 0 ∧
      n - lastOccupiedRow (a ∘ stepSwap i) < n - lastOccupiedRow a := by
  let S := univ.filter fun j => a j ≠ 0
  have hne : S.Nonempty := by
    by_contra h
    exact ha (funext fun j => by
      by_contra hj
      exact h ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩)
  let j := S.max' hne
  have hj : a j ≠ 0 := (mem_filter.mp (S.max'_mem hne)).2
  have hjn : j.val < n := by
    have h : j ≠ Fin.last n := fun h => hj (h.symm ▸ hz)
    exact (Fin.lt_last_iff_ne_last.mpr h)
  let i : Fin n := ⟨j.val, hjn⟩
  have he : i.castSucc = j := Fin.ext rfl
  have hsup : lastOccupiedRow a ≤ j.val := by
    apply Finset.sup_le
    intro k hk
    split_ifs with h
    · exact S.le_max' k (mem_filter.mpr ⟨hk, h⟩)
    · exact Nat.zero_le _
  refine ⟨i, by rw [he]; exact Nat.pos_of_ne_zero hj, ?_, ?_⟩
  · by_contra h
    have hk : i.succ ≤ j := S.le_max' _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact (Fin.castSucc_lt_succ (i := i)).not_ge (he ▸ hk)
  · have hk : i.succ.val ≤ lastOccupiedRow (a ∘ stepSwap i) := by
      have h := le_sup (f := fun k => if (a ∘ stepSwap i) k ≠ 0 then k.val else 0) (mem_univ i.succ)
      rw [if_pos (show (a ∘ stepSwap i) i.succ ≠ 0 by simp [stepSwap, he, hj])] at h
      exact h
    have hi : i.succ.val = j.val + 1 := rfl
    omega

/-- Nonsymmetric Jack polynomial in the `F` normalization, defined recursively as in the proof
of Knop–Sahi Theorem 5.1, p. 13. For a nonempty diagram we undo creation when the last row is
occupied. Otherwise we move a positive row down to reduce the number of trailing zeros and
solve the transposition relation for `F_a`. -/
def nonsymF (a : Fin (n+1) → ℕ) : MvPolynomial (Fin (n+1)) K :=
  if ha : a = 0 then 1 else
  if hz : a (Fin.last n) = 0 then
    let i := (exists_swap_decreasing_trailing_zeros a ha hz).choose
    let b := a ∘ stepSwap i
    let d := hook b i.succ 0
    let f := nonsymF b
    C d⁻¹ * (C (d - 1) * rename (stepSwap i) f + f)
  else
    C (hook a (Fin.last n) 0) * raise (nonsymF (KnopInterp.star a))
termination_by (size a, n - lastOccupiedRow a)
decreasing_by
  · apply Prod.Lex.right'
    · exact (size_comp_perm _ _).le
    · exact (exists_swap_decreasing_trailing_zeros a ha hz).choose_spec.2.2
  · exact Prod.Lex.left _ _ (by have := size_star hz; omega)

/-- For every composition in a nonempty alphabet, the recursively defined `F_a` is the sum of
the content monomials of 0-admissible fillings weighted by their 0-critical hooks.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 5.1, first identity,
p. 13. Lemmas 5.2 and 5.3 give the same recursion for `tableauF` and `nonsymF`, starting from
the empty diagram. -/
theorem knop_sahi1996_thm_5_1_nonsymmetric (a : Fin (n+1) → ℕ) :
    nonsymF a = tableauF a := by
  induction a using nonsymF.induct with
  | case1 => rw [nonsymF, dif_pos rfl, tableauF_zero]
  | case2 a ha hz i b ih =>
    have hs : 0 < a i.castSucc ∧ a i.succ = 0 :=
      ⟨(exists_swap_decreasing_trailing_zeros a ha hz).choose_spec.1,
        (exists_swap_decreasing_trailing_zeros a ha hz).choose_spec.2.1⟩
    have hm := knop_sahi1996_lem_5_2_empty_row_swap (a := b) (i := i)
      (by simp [b, stepSwap, hs.2]) (by simpa [b, stepSwap] using hs.1)
    have he : b ∘ (stepSwap i).symm = a := funext fun j => by simp [b]
    rw [he] at hm
    rw [nonsymF, dif_neg ha, dif_pos hz]
    change C (hook b i.succ 0)⁻¹ * (C (hook b i.succ 0 - 1) *
      rename (stepSwap i) (nonsymF b) + nonsymF b) = _
    rw [show nonsymF b = tableauF b from ih, ← hm, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ (hook_ne_zero _ _ _), map_one, one_mul]
  | case3 a ha hz ih =>
    have h := knop_sahi1996_lem_5_3_tableau_rotation (KnopInterp.star a)
    rw [unstar_star hz] at h
    rw [nonsymF, dif_neg ha, dif_neg hz, ih, ← h]

end SymFun.KnopSahi
