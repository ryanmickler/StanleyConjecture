import StanleyConj.HookRibbonConnectedPaths

/-!
# The comparison test for a shortest path

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*, unpublished,
`bdd_circular_subwords.md` at `52e4bc7`, §3, Lemma 4, equation (2). We prove just the
comparison test on lists and its exact correction term. Agreement of particular pairs of
grid letters with the required comparisons is a separate question.
-/

namespace SymFun.HookRibbon.Words

open Finset

variable {m : ℕ}

/-- The distance between two lists counts the pairs inverted in precisely one of
them. The inversion sets here are indexed by letters, hence the inverses. -/
theorem inv_relative (d u : Equiv.Perm (Fin (m + 1))) :
    inv (d⁻¹ * u) = (invSet d⁻¹ \ invSet u⁻¹).card + (invSet u⁻¹ \ invSet d⁻¹).card := by
  let e := Equiv.prodComm (Fin (m + 1)) (Fin (m + 1))
  have hd : Disjoint (invSet d⁻¹ \ invSet u⁻¹)
      ((invSet u⁻¹ \ invSet d⁻¹).map e.toEmbedding) := by
    apply disjoint_left.mpr
    rintro ⟨a, b⟩ ha hb
    rw [mem_map_equiv] at hb
    exact (mem_invSet.mp (mem_sdiff.mp ha).1).1.not_gt
      (mem_invSet.mp (mem_sdiff.mp hb).1).1
  rw [← card_map e.toEmbedding (s := invSet u⁻¹ \ invSet d⁻¹), ← card_union_of_disjoint hd]
  refine card_equiv (Equiv.prodCongr u u) ?_
  rintro ⟨x, y⟩
  simp only [mem_invSet, mem_union, mem_sdiff, mem_map_equiv, e, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  by_cases hxy : x = y
  · subst y
    simp
  have hne := u.injective.ne hxy
  have hne' := d.symm.injective.ne hne
  omega

/-- The excess of the two path lengths over the direct distance is twice the number
of comparisons reversed at the cut on which the two ends agree. -/
theorem path_length_eq (d u : Equiv.Perm (Fin (m + 1))) :
    inv u + inv (d⁻¹ * u) = inv d + 2 * (invSet u⁻¹ \ invSet d⁻¹).card := by
  rw [inv_relative, ← inv_inverse u, ← inv_inverse d]
  have hu := card_sdiff_add_card_inter (invSet u⁻¹) (invSet d⁻¹)
  have hd := card_sdiff_add_card_inter (invSet d⁻¹) (invSet u⁻¹)
  rw [inter_comm] at hd
  unfold inv
  omega

/-- A path through `u` is shortest exactly when `u` has no inversion absent from
the final order `d`. Both are numbered by the initial order. -/
theorem shortest_iff_subset (d u : Equiv.Perm (Fin (m + 1))) :
    Shortest d u ↔ invSet u⁻¹ ⊆ invSet d⁻¹ := by
  rw [Shortest, path_length_eq, ← sdiff_eq_empty_iff_subset, ← card_eq_zero]
  omega

/-- Equation (2) holds exactly when every pair in the same relative order at the two
ends has that relative order at the cut. The initial order is the identity. -/
theorem shortest_iff_comparisons (d u : Equiv.Perm (Fin (m + 1))) :
    Shortest d u ↔ ∀ a b, a < b → d⁻¹ a < d⁻¹ b → u⁻¹ a < u⁻¹ b := by
  rw [shortest_iff_subset]
  constructor
  · intro h a b hab hd
    apply lt_of_le_of_ne _ (u⁻¹.injective.ne hab.ne)
    exact not_lt.mp fun hu => hd.not_gt
      (mem_invSet.mp (h ((mem_invSet (q := (a, b))).mpr ⟨hab, hu⟩))).2
  · intro h
    rintro ⟨a, b⟩ hx
    obtain ⟨hab, hu⟩ := mem_invSet.mp hx
    refine mem_invSet.mpr ⟨hab, lt_of_le_of_ne ?_ (d⁻¹.injective.ne hab.ne')⟩
    exact not_lt.mp fun hd => hu.not_gt (h a b hab hd)

end SymFun.HookRibbon.Words
