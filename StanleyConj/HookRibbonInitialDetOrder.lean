import StanleyConj.HookRibbonInitialTraceChart

/-!
# Order of a determinant along a rank condition

Codex, `bdd_circular_facets.md` §2, proof of Lemma 3 at 52e4bc7
(unpublished). This form of the order estimate works over a commutative
ring. On the selected rows, each selected column is a combination of r
fixed vectors modulo the ideal. Multilinearity and alternatingness bound
the number of factors outside the ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix

variable {R : Type} [CommRing R] {n k r : ℕ} {I : Ideal R}
  {A : Matrix (Fin n) (Fin n) R} {L D : Finset (Fin n)}

/-- A full subrectangle in I gives one factor for every unavoidable
intersection of selected rows with selected columns. -/
theorem det_order_zero (h : ∀ j ∈ D, ∀ i ∈ L, A i j ∈ I)
    (hc : k+n ≤ L.card + D.card) : A.det ∈ I^k := by
  classical
  rw [Matrix.det_apply']
  apply Ideal.sum_mem
  intro σ _
  apply Ideal.mul_mem_left
  let T := D.filter fun j => σ j ∈ L
  have hn : (D.filter fun j => σ j ∉ L).card ≤ (Lᶜ).card := by
    apply card_le_card_of_injOn σ
    · exact fun j hj => mem_compl.mpr (mem_filter.mp hj).2
    · exact σ.injective.injOn
  rw [card_compl,Fintype.card_fin] at hn
  have hL : L.card ≤ n := by simpa using card_le_univ L
  have ht : k ≤ T.card := by
    have := card_filter_add_card_filter_not (s := D) (fun j => σ j ∈ L)
    unfold T
    omega
  have he : (∏ j ∈ T, A (σ j) j) ∈ I^T.card := by
    rw [← Finset.prod_const]
    exact Ideal.prod_mem_prod fun j hj => h _ (mem_filter.mp hj).1 _ (mem_filter.mp hj).2
  rw [← prod_mul_prod_compl T]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ht he)

/-- A determinant containment verified on individual allowed vectors
in the columns of D extends to their spans. -/
theorem det_on_column_span (I : Ideal R) (V : Set (Fin n → R)) (D : Finset (Fin n))
    (h : ∀ A : Matrix (Fin n) (Fin n) R, (∀ j ∈ D, A.col j ∈ V) → A.det ∈ I)
    (A : Matrix (Fin n) (Fin n) R) (ha : ∀ j ∈ D, A.col j ∈ Submodule.span R V) :
    A.det ∈ I := by
  suffices ∀ T : Finset (Fin n), ∀ B : Matrix (Fin n) (Fin n) R,
      (∀ j ∈ D, B.col j ∈ Submodule.span R V) →
      (∀ j ∈ D, j ∉ T → B.col j ∈ V) → B.det ∈ I from
    this D A ha (fun _ hj hn => (hn hj).elim)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun B _ hb => h B fun j hj => hb j hj (notMem_empty _)
  | @insert i T hi ih =>
    intro B hb hs
    by_cases hd : i ∈ D
    · have he : ∀ w ∈ Submodule.span R V, (B.updateCol i w).det ∈ I := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem v hv =>
          have same (j) (hj : j ≠ i) : (B.updateCol i v).col j = B.col j := by
            funext x
            simp [hj]
          have here : (B.updateCol i v).col i = v := by funext x; simp
          apply ih
          · intro j hj
            by_cases he : j = i
            · rw [he,here]; exact Submodule.subset_span hv
            rw [same _ he]
            exact hb j hj
          · intro j hj hn
            by_cases he : j = i
            · rwa [he,here]
            rw [same _ he]
            exact hs j hj (by simp [he,hn])
        | zero =>
          rw [Matrix.det_eq_zero_of_column_eq_zero i (by simp)]
          exact I.zero_mem
        | add u v _ _ hu hv => rw [det_updateCol_add]; exact I.add_mem hu hv
        | smul c x _ hx => rw [det_updateCol_smul]; exact I.mul_mem_left _ hx
      have hh : B.updateCol i (B.col i) = B := by
        ext j k
        by_cases hk : k = i <;> simp [hk]
      simpa only [hh] using he _ (hb i hd)
    · exact ih B hb fun j hj hn => hs j hj (by
        have hne : j ≠ i := fun he => hd (he ▸ hj)
        simp [hne,hn])

/-- With r available columns, the guaranteed order is the
unavoidable intersection size less r. This applies also when
r is zero and when the requested order k is zero. -/
theorem det_order_span (U : Matrix (Fin n) (Fin r) R)
    (V : Matrix (Fin r) (Fin n) R)
    (h : ∀ j ∈ D, ∀ i ∈ L, A i j - (U * V) i j ∈ I)
    (hc : k+n+r ≤ L.card + D.card) : A.det ∈ I^k := by
  classical
  let W : Set (Fin n → R) := {w | ∀ i ∈ L, w i ∈ I} ∪ Set.range U.col
  apply det_on_column_span _ W D
  · intro M hm
    let P := D.filter fun j => ∀ i ∈ L, M i j ∈ I
    by_cases hz : M.det = 0
    · rw [hz]; exact Ideal.zero_mem _
    have hU : ∀ j ∈ D \ P, M.col j ∈ Set.range U.col := by
      intro j hj
      obtain ⟨hd,hp⟩ := mem_sdiff.mp hj
      exact (hm j hd).resolve_left fun he => hp (mem_filter.mpr ⟨hd,he⟩)
    have hle : (D \ P).card ≤ r := by
      have hin : Set.InjOn M.col ↑(D \ P) := by
        intro i _ j _ he
        exact of_not_not fun hne => hz (det_zero_of_column_eq hne (fun t => congrFun he t))
      rw [← card_image_of_injOn hin]
      apply le_trans (b := (univ.image U.col).card)
      · apply card_le_card
        intro v hv
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
        obtain ⟨i,hi⟩ := hU j hj
        exact mem_image.mpr ⟨i,mem_univ _,hi⟩
      · simpa using (card_image_le (f := U.col) (s := univ))
    rw [card_sdiff_of_subset (show P ⊆ D from filter_subset _ _)] at hle
    exact det_order_zero (D := P) (L := L) (fun _ hj => (mem_filter.mp hj).2) (by omega)
  · intro j hj
    have hv : (U*V).col j ∈ Submodule.span R W := by
      rw [show (U*V).col j = ∑ i, V i j • U.col i by
        funext x; simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i,rfl⟩))
    have hw : A.col j - (U*V).col j ∈ Submodule.span R W :=
      Submodule.subset_span (Or.inl (h j hj))
    exact (sub_add_cancel _ _ : A.col j - (U*V).col j + (U*V).col j = A.col j) ▸ add_mem hw hv

end SymFun.HookRibbon.Circular
