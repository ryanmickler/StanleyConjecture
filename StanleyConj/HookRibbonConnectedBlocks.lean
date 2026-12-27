import StanleyConj.HookRibbonConnectedSubwords

/-!
# Subwords with prescribed blocks

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §2, Lemma 3. We allow any cut `k` of the `m + 1`
positions, including empty blocks. For a feasible prescription `D`, `exists_block_word`
produces an increasing shuffle `ρ` and a single word of swaps internal to the blocks. Its
reduced subword outputs are exactly the relative orders `ρ⁻¹ * σ` of the permitted reduced
subword outputs `σ` of the given word.

The induction first works with all subwords. When the two names of the first step are
in different blocks, deletion forces an equivalent realization skipping or using that
step. Within a block we simply prepend the swap in the relative numbering. Reduction
of flaggings then proves the result for reduced subwords.
-/

namespace SymFun.HookRibbon.Words

variable {m k : ℕ} {i : Fin m} {σ ρ : Equiv.Perm (Fin (m + 1))}
  {D : Set (Fin (m + 1))} {w : List (Fin m)}

/-- In the output `σ`, the positions before the cut `k` contain exactly the letters of `D`. -/
def HasBlocks (k : ℕ) (D : Set (Fin (m + 1))) (σ : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∀ x, σ x ∈ D ↔ x.val < k

/-- The shuffle for a prescription puts the letters of each block in increasing order. -/
structure IsShuffle (k : ℕ) (D : Set (Fin (m + 1))) (ρ : Equiv.Perm (Fin (m + 1))) : Prop where
  /-- The first block has the prescribed letters. -/
  blocks : HasBlocks k D ρ
  /-- Each block is increasing in the original letter order. -/
  increasing : ∀ ⦃x y⦄, x < y → (x.val < k ↔ y.val < k) → ρ x < ρ y

/-- The two positions of the adjacent swap lie on the same side of the cut. -/
def WithinBlock (k : ℕ) (i : Fin m) : Prop := i.castSucc.val < k ↔ i.succ.val < k

/-- A letter belongs to the first block exactly when its position is before the cut. -/
theorem HasBlocks.pos (h : HasBlocks k D σ) (a : Fin (m + 1)) :
    (σ⁻¹ a).val < k ↔ a ∈ D := by
  simpa [Equiv.Perm.inv_def] using (h (σ⁻¹ a)).symm

/-- A letter in the first block precedes every letter of the second block. -/
theorem HasBlocks.lt (h : HasBlocks k D σ) {a b : Fin (m + 1)} (ha : a ∈ D) (hb : b ∉ D) :
    σ⁻¹ a < σ⁻¹ b :=
  Fin.lt_def.mpr <| lt_of_lt_of_le ((h.pos a).mpr ha) (not_lt.mp (mt (h.pos b).mp hb))

/-- After renaming two letters, exchange their membership in the prescription as well. -/
theorem hasBlocks_adj_mul :
    HasBlocks k ((adj i) ⁻¹' D) (adj i * σ) ↔ HasBlocks k D σ := by
  simp [HasBlocks]

/-- Swapping names from one block preserves the membership prescription. -/
theorem preimage_adj_eq (h : i.castSucc ∈ D ↔ i.succ ∈ D) : (adj i) ⁻¹' D = D := by
  ext x
  rw [Set.mem_preimage, adj, Equiv.swap_apply_def]
  split_ifs with hx hy
  · subst x
    exact h.symm
  · subst x
    exact h
  · rfl

/-- Renaming consecutive letters in different blocks preserves the internal increasing
orders. No within-block pair can be the pair whose order changes. -/
theorem IsShuffle.rename (h : IsShuffle k ((adj i) ⁻¹' D) ρ)
    (hd : ¬ (i.castSucc ∈ D ↔ i.succ ∈ D)) : IsShuffle k D (adj i * ρ) := by
  refine ⟨?_, ?_⟩
  · exact (hasBlocks_adj_mul (i := i) (D := D) (k := k) (σ := adj i * ρ)).mp
      (by simpa using h.blocks)
  intro x y hxy hs
  have h₁ := h.increasing hxy hs
  have h₂ : adj i (ρ x) ∈ D ↔ adj i (ρ y) ∈ D :=
    (h.blocks x).trans (hs.trans (h.blocks y).symm)
  refine (adj_lt_adj_iff i ?_ ?_).mpr h₁
  · rintro ⟨hx, hy⟩
    have ex : ρ x = i.castSucc := Fin.ext hx
    have ey : ρ y = i.succ := Fin.ext hy
    exact hd (by simpa [ex, ey, adj] using h₂.symm)
  · rw [Fin.lt_def] at h₁
    omega

/-- Two consecutive names in one block occur at consecutive positions in the shuffle.
Thus renaming them there is a swap of adjacent positions internal to that block. -/
theorem IsShuffle.exists_within (h : IsShuffle k D ρ) (hs : i.castSucc ∈ D ↔ i.succ ∈ D) :
    ∃ j, WithinBlock k j ∧ adj i * ρ = ρ * adj j := by
  let x := ρ⁻¹ i.castSucc
  let y := ρ⁻¹ i.succ
  have hx : ρ x = i.castSucc := by simp [x]
  have hy : ρ y = i.succ := by simp [y]
  have hxy : x.val < k ↔ y.val < k := (h.blocks.pos _).trans (hs.trans (h.blocks.pos _).symm)
  have hlt : x < y := by
    rcases lt_trichotomy x y with hlt | he | hgt
    · exact hlt
    · rw [he, hy] at hx
      exact absurd hx Fin.castSucc_lt_succ.ne'
    · have := h.increasing hgt hxy.symm
      rw [hx, hy] at this
      exact absurd this Fin.castSucc_lt_succ.not_gt
  have hsucc : y.val = x.val + 1 := by
    by_contra hne
    let z : Fin (m + 1) := ⟨x.val + 1, by omega⟩
    have hz : z.val = x.val + 1 := rfl
    have h₁ := h.increasing (show x < z by omega) (by omega)
    have h₂ := h.increasing (show z < y by omega) (by omega)
    rw [hx] at h₁
    rw [hy] at h₂
    change i.val < (ρ z).val at h₁
    change (ρ z).val < i.val + 1 at h₂
    omega
  let j : Fin m := ⟨x.val, by omega⟩
  have hj : j.castSucc = x := Fin.ext rfl
  have hj' : j.succ = y := Fin.ext hsucc.symm
  refine ⟨j, by rwa [WithinBlock, hj, hj'], ?_⟩
  rw [adj, adj, Equiv.mul_swap_eq_swap_mul, hj, hj', hx, hy]

/-- When the two names end in increasing order, the first step can always be skipped.
If used, the suffix inverted them and we can delete that crossing instead. -/
theorem attains_cons_of_lt (h : σ⁻¹ i.castSucc < σ⁻¹ i.succ) :
    Attains (i :: w) σ ↔ Attains w σ := by
  rw [attains_cons, or_iff_left_iff_imp]
  intro hw
  have hi : LInv (adj i * σ) i.castSucc i.succ :=
    ⟨Fin.castSucc_lt_succ, by simpa [mul_inv_rev, adj, Equiv.swap_inv] using h⟩
  have he : Attains w (adj i * (adj i * σ)) := hw.swap hi
  rwa [adj_mul_adj_mul] at he

/-- When the names end inverted, we may always take the first step. If skipped,
delete their crossing in the suffix and take the first step instead. -/
theorem attains_cons_of_gt (h : σ⁻¹ i.succ < σ⁻¹ i.castSucc) :
    Attains (i :: w) σ ↔ Attains w (adj i * σ) := by
  rw [attains_cons, or_iff_right_iff_imp]
  exact fun hw => hw.swap (a := i.castSucc) (b := i.succ) ⟨Fin.castSucc_lt_succ, h⟩

/-- For a feasible prescription, all subwords giving that membership pattern have
relative orders described by one word using only positions internal to the blocks. -/
theorem exists_block_word_of_attains (hw : Attains w σ) (hd : HasBlocks k D σ) :
    ∃ ρ u, IsShuffle k D ρ ∧ (∀ j ∈ u, WithinBlock k j) ∧
      ∀ τ, Attains w τ ∧ HasBlocks k D τ ↔ Attains u (ρ⁻¹ * τ) := by
  induction w generalizing σ D with
  | nil =>
    obtain rfl := attains_nil.mp hw
    refine ⟨1, [], ⟨hd, fun _ _ h _ => h⟩, by simp, ?_⟩
    intro τ
    simp only [attains_nil, _root_.inv_one, one_mul, and_iff_left_iff_imp]
    rintro rfl
    exact hd
  | cons i w ih =>
    by_cases hs : i.castSucc ∈ D ↔ i.succ ∈ D
    · have same : ∀ τ, HasBlocks k D (adj i * τ) ↔ HasBlocks k D τ := by
        intro τ
        simpa only [preimage_adj_eq hs] using
          (hasBlocks_adj_mul (i := i) (D := D) (k := k) (σ := τ))
      obtain ⟨τ, ht, hb⟩ : ∃ τ, Attains w τ ∧ HasBlocks k D τ := by
        rcases attains_cons.mp hw with ht | ht
        · exact ⟨σ, ht, hd⟩
        · exact ⟨adj i * σ, ht, (same _).mpr hd⟩
      obtain ⟨ρ, u, hρ, hu, he⟩ := ih ht hb
      obtain ⟨j, hj, hjρ⟩ := hρ.exists_within hs
      refine ⟨ρ, j :: u, hρ, ?_, ?_⟩
      · simpa using And.intro hj hu
      intro π
      have hmul : ρ⁻¹ * (adj i * π) = adj j * (ρ⁻¹ * π) := by
        apply mul_left_cancel (a := ρ)
        rw [mul_inv_cancel_left, ← mul_assoc, ← hjρ, mul_assoc, mul_inv_cancel_left]
      rw [attains_cons, attains_cons, or_and_right, ← hmul, ← he π, ← he (adj i * π), same]
    by_cases ha : i.castSucc ∈ D
    · have hb : i.succ ∉ D := fun hb => hs (iff_of_true ha hb)
      obtain ⟨ρ, u, hρ, hu, he⟩ := ih ((attains_cons_of_lt (hd.lt ha hb)).mp hw) hd
      refine ⟨ρ, u, hρ, hu, ?_⟩
      intro τ
      rw [← he]
      exact and_congr_left fun h => attains_cons_of_lt (h.lt ha hb)
    · have hb : i.succ ∈ D := by
        by_contra hn
        exact hs (iff_of_false ha hn)
      obtain ⟨ρ, u, hρ, hu, he⟩ := ih ((attains_cons_of_gt (hd.lt hb ha)).mp hw)
        ((hasBlocks_adj_mul (i := i)).mpr hd)
      refine ⟨adj i * ρ, u, hρ.rename hs, hu, ?_⟩
      intro τ
      rw [mul_inv_rev, show (adj i)⁻¹ = adj i from Equiv.swap_inv .., mul_assoc, ← he,
        hasBlocks_adj_mul]
      exact and_congr_left fun h => attains_cons_of_gt (h.lt hb ha)

/-- Lemma 3 in word form. For any cut and set of first-block letters, either no reduced
subword has the prescribed blocks, or there is an increasing shuffle `ρ` and one word `u`
internal to the blocks. An output occurs with the prescription exactly when, relative
to `ρ`, it is the output of a reduced subword of `u`. There is no cardinality hypothesis
on `D`, since a feasible prescription already has the required size. -/
theorem exists_block_word (w : List (Fin m)) (k : ℕ) (D : Set (Fin (m + 1))) :
    (¬ ∃ σ, ReducedAttains w σ ∧ HasBlocks k D σ) ∨
      ∃ ρ u, IsShuffle k D ρ ∧ (∀ j ∈ u, WithinBlock k j) ∧
        ∀ τ, ReducedAttains w τ ∧ HasBlocks k D τ ↔ ReducedAttains u (ρ⁻¹ * τ) := by
  simp only [reducedAttains_iff]
  by_cases h : ∃ σ, Attains w σ ∧ HasBlocks k D σ
  · obtain ⟨σ, hw, hd⟩ := h
    exact .inr (exists_block_word_of_attains hw hd)
  · exact .inl h

end SymFun.HookRibbon.Words
