import StanleyConj.HookRibbonConnectedPairs

/-!
# The subword order by deletion of inversions

We prove the independence assertion of GPT Astra 6.3, *Connectivity for a fixed matching
in the hook degeneration*, unpublished, `bdd_circular_subwords.md` at `52e4bc7`, §2,
Lemma 2, and the maximum property used in Lemma 3.

Instead of connecting different reduced expressions by braid moves, we use predicates
closed under exchanging inverted pairs. If `P` is closed, then so is the condition that
both an order and its renaming by one adjacent swap satisfy `P`. Inductively choose a
reduced sublist of a word, keeping its first step exactly when it adds an inversion to
the chosen suffix. Every such closed predicate containing the chosen output contains all
subword outputs. Since attainability itself is closed by crossing deletion, this proves
the subword property, including for nonreduced ambient words. This module gives the
paper's formulation (1) separately. The joined-word proof uses only the independent
words of `HookRibbonConnectedPairs`.
-/

namespace SymFun.HookRibbon.Words

variable {m : ℕ} {i : Fin m} {w W : List (Fin m)}
  {σ τ π : Equiv.Perm (Fin (m + 1))}

/-- The output using every step of `w`. -/
def wordPerm (w : List (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  out (w.map fun i => (i, true))

/-- The empty word gives the identity order. -/
@[simp] theorem wordPerm_nil : wordPerm ([] : List (Fin m)) = 1 := rfl

/-- The first step acts by renaming the letters in the output of the remaining steps. -/
@[simp] theorem wordPerm_cons (i : Fin m) (w : List (Fin m)) :
    wordPerm (i :: w) = adj i * wordPerm w := by
  simp [wordPerm, step]

/-- A word is reduced when the inversion count of its full output is its length. -/
def IsReducedWord (w : List (Fin m)) : Prop := inv (wordPerm w) = w.length

/-- The subword order of §2. A reduced word for `τ` has a reduced subword for `σ`. -/
def SubwordLE (σ τ : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∃ w, IsReducedWord w ∧ wordPerm w = τ ∧ ReducedAttains w σ

/-- Every word attains its full output. -/
theorem attains_wordPerm (w : List (Fin m)) : Attains w (wordPerm w) :=
  ⟨w.map fun i => (i, true), by simp [Function.comp_def], rfl⟩

/-- A subword output has at most as many inversions as there are available steps. -/
theorem Attains.inv_le (h : Attains w σ) : inv σ ≤ w.length := by
  obtain ⟨L, rfl, rfl⟩ := h
  have h₁ : inv (out L) ≤ flags L := by simpa using inv_mul_out_le 1 L
  rw [List.length_map]
  exact h₁.trans List.countP_le_length

/-- Any realization using a sublist is available in the larger word. -/
theorem Attains.mono (hs : W.Sublist w) (h : Attains W σ) : Attains w σ := by
  induction hs generalizing σ with
  | slnil => exact h
  | cons _ _ ih => exact attains_cons.mpr (.inl (ih h))
  | cons_cons _ _ ih => exact attains_cons.mpr ((attains_cons.mp h).imp ih ih)

/-- A predicate on orders is closed under exchanging any pair of inverted letters. -/
def InversionClosed (P : Equiv.Perm (Fin (m + 1)) → Prop) : Prop :=
  ∀ ⦃σ a b⦄, P σ → LInv σ a b → P (Equiv.swap a b * σ)

/-- Crossing deletion gives closure of the output set of any word. -/
theorem inversionClosed_attains (w : List (Fin m)) : InversionClosed (Attains w) :=
  fun _ _ _ hw hi => hw.swap hi

/-- For a closed predicate we may require it on both choices of the first flag.
Renaming consecutive letters preserves the order of every other pair, and for the
renamed pair itself the two choices interchange. -/
theorem InversionClosed.adj_pair {P : Equiv.Perm (Fin (m + 1)) → Prop}
    (hp : InversionClosed P) (i : Fin m) :
    InversionClosed (fun σ => P σ ∧ P (adj i * σ)) := by
  rintro σ a b ⟨hσ, hiσ⟩ hab
  refine ⟨hp hσ hab, ?_⟩
  by_cases he : a.val = i.val ∧ b.val = i.val + 1
  · have ha : a = i.castSucc := Fin.ext he.1
    have hb : b = i.succ := Fin.ext he.2
    rw [ha, hb, adj, Equiv.swap_mul_self_mul]
    exact hσ
  have hlt : adj i a < adj i b := by
    refine (adj_lt_adj_iff i he ?_).mpr hab.1
    have := hab.1
    omega
  rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc]
  exact hp hiσ ⟨hlt, by simpa [mul_inv_rev, adj, Equiv.swap_inv] using hab.2⟩

/-- Choose a reduced sublist whose output forces every subword output under inversion
closure. At a descent of the chosen suffix, deleting that inversion gives the other
possible first-step output. At an ascent keep the step and delete the new inversion
to recover the suffix output. -/
theorem exists_dominating_sublist (w : List (Fin m)) :
    ∃ W, W.Sublist w ∧ IsReducedWord W ∧
      ∀ P, InversionClosed P → P (wordPerm W) → ∀ σ, Attains w σ → P σ := by
  induction w with
  | nil =>
    refine ⟨[], .refl _, inv_one, ?_⟩
    intro P _ h σ hs
    rwa [attains_nil.mp hs]
  | cons i w ih =>
    obtain ⟨W, hs, hr, hW⟩ := ih
    have lift : ∀ P, InversionClosed P → P (wordPerm W) → P (adj i * wordPerm W) →
        ∀ σ, Attains (i :: w) σ → P σ := by
      intro P hp h h' σ hw
      have hu := hW _ (hp.adj_pair i) ⟨h, h'⟩
      rcases attains_cons.mp hw with hw | hw
      · exact (hu _ hw).1
      · simpa only [adj_mul_adj_mul] using (hu _ hw).2
    have hne : (wordPerm W)⁻¹ i.castSucc ≠ (wordPerm W)⁻¹ i.succ :=
      (wordPerm W)⁻¹.injective.ne Fin.castSucc_lt_succ.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨i :: W, hs.cons_cons i, ?_, ?_⟩
      · rw [IsReducedWord, wordPerm_cons, inv_adj_mul_of_lt hlt, hr, List.length_cons]
      intro P hp h
      rw [wordPerm_cons] at h
      refine lift P hp ?_ h
      have hi : LInv (adj i * wordPerm W) i.castSucc i.succ :=
        ⟨Fin.castSucc_lt_succ, by simpa [mul_inv_rev, adj, Equiv.swap_inv] using hlt⟩
      have ht : P (adj i * (adj i * wordPerm W)) := hp h hi
      rwa [adj_mul_adj_mul] at ht
    · refine ⟨W, hs.cons i, hr, ?_⟩
      intro P hp h
      exact lift P hp h (hp h (a := i.castSucc) (b := i.succ) ⟨Fin.castSucc_lt_succ, hgt⟩)

/-- Every word has a reduced sublist with exactly the same subword outputs. Thus the
words constructed in the prescribed-block recursion can themselves be made reduced. -/
theorem exists_reduced_sublist (w : List (Fin m)) :
    ∃ W, W.Sublist w ∧ IsReducedWord W ∧ ∀ σ, Attains w σ ↔ Attains W σ := by
  obtain ⟨W, hs, hr, hW⟩ := exists_dominating_sublist w
  exact ⟨W, hs, hr, fun σ =>
    ⟨hW _ (inversionClosed_attains W) (attains_wordPerm W) σ, fun h => h.mono hs⟩⟩

/-- If a word attains the full output of a reduced word, it attains all its subword
outputs. The dominating sublist of a reduced word must have full length since its
subwords still realize that full output. -/
theorem IsReducedWord.transfer (hr : IsReducedWord W) (hw : Attains w (wordPerm W))
    (hσ : Attains W σ) : Attains w σ := by
  obtain ⟨U, hs, _, hu⟩ := exists_dominating_sublist W
  have hU := hu _ (inversionClosed_attains U) (attains_wordPerm U) _ (attains_wordPerm W)
  have he : U = W := hs.eq_of_length_le (hr ▸ hU.inv_le)
  subst U
  exact hu _ (inversionClosed_attains w) hw σ hσ

/-- Lemma 2, independence of the chosen reduced word. Each reduced word for `τ`
realizes all `σ` below `τ` in the subword order. -/
theorem IsReducedWord.subwordLE_iff (hr : IsReducedWord w) :
    SubwordLE σ (wordPerm w) ↔ ReducedAttains w σ := by
  constructor
  · rintro ⟨W, hW, he, hw⟩
    exact reducedAttains_iff.mpr (hW.transfer (he.symm ▸ attains_wordPerm w)
      (reducedAttains_iff.mp hw))
  · exact fun h => ⟨w, hr, rfl, h⟩

/-- Transitivity of the subword order, using transfer to an arbitrary realization of
the intermediate permutation. -/
theorem SubwordLE.trans (h : SubwordLE σ τ) (h' : SubwordLE τ π) : SubwordLE σ π := by
  obtain ⟨W, hW, rfl, hw⟩ := h
  obtain ⟨U, hU, rfl, hu⟩ := h'
  exact ⟨U, hU, rfl, reducedAttains_iff.mpr (hW.transfer (reducedAttains_iff.mp hu)
    (reducedAttains_iff.mp hw))⟩

/-- The attainable orders have a maximum, the full output of a reduced sublist, and
are exactly the orders below it. The chosen sublist is available for subsequent joins. -/
theorem exists_subword_maximum (w : List (Fin m)) :
    ∃ W, W.Sublist w ∧ IsReducedWord W ∧
      ∀ σ, ReducedAttains w σ ↔ SubwordLE σ (wordPerm W) := by
  obtain ⟨W, hs, hr, he⟩ := exists_reduced_sublist w
  refine ⟨W, hs, hr, ?_⟩
  intro σ
  rw [hr.subwordLE_iff, reducedAttains_iff, reducedAttains_iff, he]

/-- Lemma 3, equation (1), allowing two different positive block sizes. Either the
prescription is infeasible or there are two reduced words for the block maxima.
In the latter case every pair below these maxima occurs independently, and every
qualifying output arises from such a pair after the increasing shuffle. -/
theorem exists_block_maxima {r s : ℕ} (w : List (Fin (r + 1 + s)))
    (D : Set (Fin (r + 1 + s + 1))) :
    (¬ ∃ σ, ReducedAttains w σ ∧ HasBlocks (r + 1) D σ) ∨
      ∃ ρ, ∃ (U : List (Fin r)) (V : List (Fin s)),
        IsShuffle (r + 1) D ρ ∧ IsReducedWord U ∧ IsReducedWord V ∧
          ∀ τ, ReducedAttains w τ ∧ HasBlocks (r + 1) D τ ↔
            ∃ u v, SubwordLE u (wordPerm U) ∧ SubwordLE v (wordPerm V) ∧
              τ = ρ * blockSum u v := by
  by_cases h : ∃ σ, ReducedAttains w σ ∧ HasBlocks (r + 1) D σ
  · obtain ⟨_, hw, hd⟩ := h
    obtain ⟨ρ, A, B, hρ, he⟩ := exists_block_words (reducedAttains_iff.mp hw) hd
    obtain ⟨U, _, hu, ha⟩ := exists_subword_maximum A
    obtain ⟨V, _, hv, hb⟩ := exists_subword_maximum B
    refine .inr ⟨ρ, U, V, hρ, hu, hv, ?_⟩
    intro τ
    simp only [he, ha, hb]
  · exact .inl h

end SymFun.HookRibbon.Words
