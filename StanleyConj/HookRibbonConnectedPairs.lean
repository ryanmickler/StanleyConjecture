import StanleyConj.HookRibbonConnectedBlocks
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Independent subwords on the two blocks

For two nonempty blocks of possibly different sizes, split the internal word of
`exists_block_word` into a word for each block. This gives the independent words needed
in GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished, `bdd_circular_subwords.md` at `52e4bc7`, §2, Lemma 3 and §4, Proposition 5.
Each relative order is a permutation on its own block, numbered from zero.
-/

namespace SymFun.HookRibbon.Words

variable {r s : ℕ}

/-- The permutation acting by `u` on the first `r` positions and by `v` on the last `s`,
with the second block numbered from zero internally. -/
def blockSum (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)) :
    Equiv.Perm (Fin (r + s)) :=
  finSumFinEquiv.permCongr (u.sumCongr v)

/-- Evaluation on the first block. -/
@[simp] theorem blockSum_left (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)) (x : Fin r) :
    blockSum u v (x.castAdd s) = (u x).castAdd s := by
  simp [blockSum, Equiv.permCongr_apply]

/-- Evaluation on the second block. -/
@[simp] theorem blockSum_right (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin s)) (x : Fin s) :
    blockSum u v (x.natAdd r) = (v x).natAdd r := by
  simp [blockSum, Equiv.permCongr_apply]

/-- The two relative orders are determined by their combined permutation. -/
theorem blockSum_inj {u u' : Equiv.Perm (Fin r)} {v v' : Equiv.Perm (Fin s)} :
    blockSum u v = blockSum u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    constructor
    · apply Equiv.Perm.ext
      intro x
      simpa using congrArg (fun f : Equiv.Perm (Fin (r + s)) => f (x.castAdd s)) h
    · apply Equiv.Perm.ext
      intro x
      simpa using congrArg (fun f : Equiv.Perm (Fin (r + s)) => f (x.natAdd r)) h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Combining two unchanged blocks leaves the entire list unchanged. -/
@[simp] theorem blockSum_one :
    blockSum (1 : Equiv.Perm (Fin r)) (1 : Equiv.Perm (Fin s)) = 1 := by
  rw [blockSum, Equiv.Perm.sumCongr_one]
  exact Equiv.permCongr_refl _

/-- Composition of orders internal to the blocks is componentwise. -/
theorem blockSum_mul (u u' : Equiv.Perm (Fin r)) (v v' : Equiv.Perm (Fin s)) :
    blockSum u v * blockSum u' v' = blockSum (u * u') (v * v') := by
  rw [blockSum, blockSum, blockSum, ← Equiv.permCongr_mul, Equiv.Perm.sumCongr_mul]

/-- Numbering the two blocks consecutively sends a transposition to the transposition
of the corresponding positions in the full list. -/
theorem permCongr_swap (x y : Fin r ⊕ Fin s) :
    finSumFinEquiv.permCongr (Equiv.swap x y) =
      Equiv.swap (finSumFinEquiv x) (finSumFinEquiv y) := by
  apply Equiv.Perm.ext
  intro z
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, finSumFinEquiv.injective.swap_apply]

/-- Every allowed adjacent swap acts in exactly one of the two blocks. -/
theorem WithinBlock.cases {i : Fin (r + 1 + s)} (hi : WithinBlock (r + 1) i) :
    (∃ j : Fin r, adj i = blockSum (adj j) (1 : Equiv.Perm (Fin (s + 1)))) ∨
    (∃ j : Fin s, adj i = blockSum (1 : Equiv.Perm (Fin (r + 1))) (adj j)) := by
  simp only [WithinBlock, Fin.val_castSucc, Fin.val_succ] at hi
  by_cases h : i.val < r + 1
  · let j : Fin r := ⟨i.val, by omega⟩
    refine .inl ⟨j, ?_⟩
    rw [blockSum, adj, adj, Equiv.Perm.sumCongr_swap_one, permCongr_swap,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]
    rfl
  · let j : Fin s := ⟨i.val - (r + 1), by omega⟩
    refine .inr ⟨j, ?_⟩
    rw [blockSum, adj, adj, Equiv.Perm.sumCongr_one_swap, permCongr_swap,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_right]
    congr 1 <;> apply Fin.ext <;> simp only [Fin.val_natAdd, Fin.val_castSucc, Fin.val_succ, j] <;>
      omega

/-- Prepending a step gives either a suffix output or the result of renaming that output. -/
theorem attains_cons_iff_exists {i : Fin r} {w : List (Fin r)} {σ : Equiv.Perm (Fin (r + 1))} :
    Attains (i :: w) σ ↔ Attains w σ ∨ ∃ τ, Attains w τ ∧ σ = adj i * τ := by
  rw [attains_cons]
  apply or_congr_right
  constructor
  · intro h
    exact ⟨_, h, (adj_mul_adj_mul _ _).symm⟩
  · rintro ⟨τ, h, rfl⟩
    rwa [adj_mul_adj_mul]

/-- A word that never swaps across the cut has two independent words of relative
orders. An arbitrary subword projects to a subword in each block, and the flags of the
two projected words may be chosen independently. -/
theorem exists_split_words (w : List (Fin (r + 1 + s))) (hw : ∀ i ∈ w, WithinBlock (r + 1) i) :
    ∃ (U : List (Fin r)) (V : List (Fin s)), ∀ σ,
      Attains w σ ↔ ∃ u v, Attains U u ∧ Attains V v ∧ σ = blockSum u v := by
  induction w with
  | nil =>
    refine ⟨[], [], ?_⟩
    intro σ
    simp
  | cons i w ih =>
    obtain ⟨hi, ht⟩ := List.forall_mem_cons.mp hw
    obtain ⟨U, V, he⟩ := ih ht
    rcases hi.cases with ⟨j, hj⟩ | ⟨j, hj⟩
    · refine ⟨j :: U, V, ?_⟩
      intro σ
      simp only [attains_cons_iff_exists, he, hj]
      constructor
      · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨_, ⟨u, v, hu, hv, rfl⟩, rfl⟩)
        · exact ⟨u, v, .inl hu, hv, rfl⟩
        · exact ⟨adj j * u, v, .inr ⟨u, hu, rfl⟩, hv, by rw [blockSum_mul, one_mul]⟩
      · rintro ⟨u, v, hu | ⟨u', hu', rfl⟩, hv, rfl⟩
        · exact .inl ⟨u, v, hu, hv, rfl⟩
        · exact .inr ⟨_, ⟨u', v, hu', hv, rfl⟩, by rw [blockSum_mul, one_mul]⟩
    · refine ⟨U, j :: V, ?_⟩
      intro σ
      simp only [attains_cons_iff_exists, he, hj]
      constructor
      · rintro (⟨u, v, hu, hv, rfl⟩ | ⟨_, ⟨u, v, hu, hv, rfl⟩, rfl⟩)
        · exact ⟨u, v, hu, .inl hv, rfl⟩
        · exact ⟨u, adj j * v, hu, .inr ⟨v, hv, rfl⟩, by rw [blockSum_mul, one_mul]⟩
      · rintro ⟨u, v, hu, hv | ⟨v', hv', rfl⟩, rfl⟩
        · exact .inl ⟨u, v, hu, hv, rfl⟩
        · exact .inr ⟨_, ⟨u, v', hu, hv', rfl⟩, by rw [blockSum_mul, one_mul]⟩

/-- Lemma 3, with two independent words for §4. Given any feasible output `σ` of a
word on blocks of sizes `r + 1` and `s + 1`, there are words `U` and `V` on the two
blocks such that all qualifying reduced outputs and only those are obtained by
performing independent reduced subwords of `U` and `V` after the increasing shuffle. -/
theorem exists_block_words {w : List (Fin (r + 1 + s))} {σ : Equiv.Perm (Fin (r + 1 + s + 1))}
    {D : Set (Fin (r + 1 + s + 1))} (hw : Attains w σ) (hd : HasBlocks (r + 1) D σ) :
    ∃ ρ, ∃ (U : List (Fin r)) (V : List (Fin s)), IsShuffle (r + 1) D ρ ∧
      ∀ τ, ReducedAttains w τ ∧ HasBlocks (r + 1) D τ ↔
        ∃ u v, ReducedAttains U u ∧ ReducedAttains V v ∧ τ = ρ * blockSum u v := by
  obtain ⟨ρ, W, hρ, hW, he⟩ := exists_block_word_of_attains hw hd
  obtain ⟨U, V, hUV⟩ := exists_split_words W hW
  refine ⟨ρ, U, V, hρ, ?_⟩
  intro τ
  simp only [reducedAttains_iff, he, hUV, inv_mul_eq_iff_eq_mul]

/-- A permutation internal to the blocks preserves the membership prescription. -/
theorem HasBlocks.blockSum_mul {D : Set (Fin (r + (s + 1)))} {ρ : Equiv.Perm (Fin (r + (s + 1)))}
    (h : HasBlocks r D ρ) (u : Equiv.Perm (Fin r)) (v : Equiv.Perm (Fin (s + 1))) :
    HasBlocks r D (ρ * blockSum u v) := by
  intro x
  rw [Equiv.Perm.mul_apply, h]
  induction x using Fin.addCases (m := r) (n := s + 1) with
  | left i => simp
  | right i => simp; omega

/-- The permutation increasing on both blocks is unique for a fixed prescription. -/
theorem IsShuffle.unique {k : ℕ} {D : Set (Fin (r + 1))} {ρ τ : Equiv.Perm (Fin (r + 1))}
    (h : IsShuffle k D ρ) (h' : IsShuffle k D τ) : ρ = τ := by
  have le : ∀ (f g : Equiv.Perm (Fin (r + 1))), IsShuffle k D f → IsShuffle k D g →
      ∀ x, x ≤ f⁻¹ (g x) := by
    intro f g hf hg
    have mono : StrictMono (fun x => f⁻¹ (g x)) := by
      intro x y hxy
      have hx := (hf.blocks.pos (g x)).trans (hg.blocks x)
      have hy := (hf.blocks.pos (g y)).trans (hg.blocks y)
      by_cases hs : x.val < k ↔ y.val < k
      · by_contra! hn
        rcases hn.eq_or_lt with he | hl
        · exact hxy.ne (g.injective (f⁻¹.injective he.symm))
        · have hlt := hf.increasing hl (hy.trans (hs.symm.trans hx.symm))
          exact (hg.increasing hxy hs).not_gt (by simpa using hlt)
      · change f⁻¹ (g x) < f⁻¹ (g y)
        omega
    intro x
    induction x using Fin.induction with
    | zero => exact Fin.zero_le _
    | succ i ih =>
      have hlt : f⁻¹ (g i.castSucc) < f⁻¹ (g i.succ) := mono Fin.castSucc_lt_succ
      rw [Fin.le_def, Fin.val_succ]
      rw [Fin.le_def, Fin.val_castSucc] at ih
      omega
  apply Equiv.Perm.ext
  intro x
  have h₁ := le ρ τ h h' x
  have h₂ := le τ ρ h' h (ρ⁻¹ (τ x))
  have he := le_antisymm h₁ (by simpa using h₂)
  simpa using congrArg ρ he

/-- For a specified shuffle, feasibility gives independent words that test any pair of
relative orders directly. This form takes arbitrary subwords on both sides. -/
theorem IsShuffle.exists_words {D : Set (Fin (r + 1 + s + 1))}
    {ρ σ : Equiv.Perm (Fin (r + 1 + s + 1))} {w : List (Fin (r + 1 + s))}
    (h : IsShuffle (r + 1) D ρ) (hw : Attains w σ) (hd : HasBlocks (r + 1) D σ) :
    ∃ (U : List (Fin r)) (V : List (Fin s)), ∀ u v,
      Attains w (ρ * blockSum u v) ↔ Attains U u ∧ Attains V v := by
  obtain ⟨τ, U, V, ht, he⟩ := exists_block_words hw hd
  obtain rfl := h.unique ht
  refine ⟨U, V, ?_⟩
  intro u v
  simpa [reducedAttains_iff, h.blocks.blockSum_mul u v, blockSum_inj] using
    he (ρ * blockSum u v)

end SymFun.HookRibbon.Words
