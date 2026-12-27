import StanleyConj.HookRibbonInitialDifferential
import StanleyConj.HookRibbonToursStack

/-!
# Rank lower bounds from the top matching

Codex, `bdd_circular_loops.md` §§4–5 (5), (7) and (8), at 52e4bc7.
Subtract the physical position from the potential. A nonzero entry
weakly increases the result, and equality occurs only on the top
matching. Hence each colour has a nonsingular minor indexed by its
marked sources.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p a b : ℕ} {S : Finset (LSite p)} {L R : List (ℕ × ℕ)}

/-- A square submatrix with nonzero diagonal and strictly increasing
weights at all nonzero off-diagonal entries is nonsingular. -/
theorem rank_of_weighted_pivots {I : Type} [Fintype I] (A : Matrix (Fin p) (Fin p) ℂ)
    (r s : I → Fin p) (w : I → ℤ)
    (hd : ∀ i, A (r i) (s i) ≠ 0)
    (hu : ∀ i j, i ≠ j → A (r i) (s j) ≠ 0 → w j < w i) :
    Fintype.card I ≤ A.rank := by
  classical
  have hn : (A.submatrix r s).det ≠ 0 := by
    rw [det_apply,sum_eq_single (1 : Equiv.Perm I)]
    · simpa using prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => hd i)
    · intro σ _ hσ
      suffices (∏ i, (A.submatrix r s) (σ i) i) = 0 by rw [this,smul_zero]
      by_contra hprod
      have he (i : I) : A (r (σ i)) (s i) ≠ 0 := prod_ne_zero_iff.mp hprod i (mem_univ _)
      have hl : (∑ i, w i) < ∑ i, w (σ i) := by
        apply sum_lt_sum
        · intro i _
          by_cases h : σ i = i
          · rw [h]
          exact (hu _ _ h (he i)).le
        · obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
            by_contra! h
            exact hσ (Equiv.ext h)
          exact ⟨i,mem_univ _,hu _ _ hi (he i)⟩
      exact hl.ne (Equiv.sum_comp σ w).symm
    · simp
  exact (rank_of_det_ne_zero hn).symm.le.trans (rank_submatrix_le A _ _)

/-- Marked source indices of one colour. -/
def markedColumns (S : Finset (LSite p)) (t : Bool) :=
  univ.filter fun i : Fin p => 2*i.val+t.toNat ∈ marked S

/-- Telescoping the zero-or-one drops counts the marked columns. -/
theorem card_markedColumns (S : Finset (LSite p)) (t : Bool) :
    (markedColumns S t).card = chainLenFrom S t 0 := by
  let f := chainLenFrom S t
  have he (i : Fin p) : (if 2*i.val+t.toNat ∈ marked S then 1 else 0) + f (i.val+1) = f i := by
    have hs := Tours.chainLen_step S t i.val
    unfold f
    simp only [Tours.marked_iff_drop S t i.isLt]
    split <;> omega
  have h0 : f p = 0 := by
    have hh := Tours.chainLen_width S t p
    unfold f
    omega
  have hsum := (Fin.sum_univ_succ (fun i : Fin (p+1) => f i.val)).symm.trans
    (Fin.sum_univ_castSucc (fun i : Fin (p+1) => f i.val))
  simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,h0,add_zero] at hsum
  have hh := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  exact Nat.add_right_cancel (hh.trans hsum.symm)

/-- Each marked source of a line face has a matching target of the
opposite colour. Indices here are in the original physical order. -/
theorem marked_target (hs : LineFace a b S) (t : Bool) (i : markedColumns S t) :
    ∃ j : Fin p, (2*i.val.val+t.toNat,2*j.val+(!t).toNat) ∈ label S := by
  have hm := (Tours.marked_iff_start hs _).mp (mem_filter.mp i.property).2
  obtain ⟨⟨u,v⟩,he,hu⟩ := List.mem_map.mp hm
  obtain ⟨_,hv,hpar,_⟩ := (Tours.label_matching S).arc _ he
  simp only at hu hv hpar
  subst u
  refine ⟨⟨v/2,by omega⟩,?_⟩
  have hh : 2*(v/2)+(!t).toNat = v := by cases t <;> simp at hpar ⊢ <;> omega
  simpa only [hh] using he

/-- The entries of a candidate differential satisfy (7)–(8), without
any rank or square-zero assumption. -/
structure MatchingEntries (L R : List (ℕ × ℕ)) (h : ℕ → ℤ) (x : NCoord p → ℂ) : Prop where
  /-- On a matched edge the normalized entry is the prescribed sign. -/
  matched : ∀ c, MatchedArrow L R c → heightChange h c = arrowLength c ∧
    x c = signedMatching _ L R c
  /-- All other nonzero entries have strictly greater order. -/
  extra : ∀ c, ¬ MatchedArrow L R c → x c ≠ 0 → (arrowLength c : ℤ) < heightChange h c

variable {h : ℕ → ℤ} {x : NCoord p → ℂ}

/-- After subtracting physical position, a top matching entry
preserves the weight and has coefficient one. -/
theorem MatchingEntries.top (he : MatchingEntries L R h x)
    {c : NCoord p} {S : Finset (LSite p)} (hl : L = label S) (hc : arrowEnds c ∈ L) :
    heightChange h c = signedStep true c ∧ x c = 1 := by
  subst L
  have ht := ((Tours.label_matching S).arc _ hc).1
  have hp := arrowLength_pos c
  have hu := arrowEnds_sub c
  have hs : sitePos (coordSite c) = true := by
    unfold signedStep at hu
    split at hu
    · assumption
    · omega
  have hm : MatchedArrow (label S) R c := by simp [MatchedArrow,arrowEdge,hs,hc]
  exact ⟨by rw [(he.matched c hm).1,signedStep,ite_eq_left hs],
    by rw [(he.matched c hm).2,signedMatching_apply,ite_eq_left hm,ite_eq_left hs]⟩

/-- Every other nonzero entry strictly increases the adjusted weight,
including matched arrows on the opposite line. -/
theorem MatchingEntries.off (he : MatchingEntries L R h x)
    {c : NCoord p} (hc : arrowEnds c ∉ L) (hx : x c ≠ 0) :
    signedStep true c < heightChange h c := by
  by_cases hm : MatchedArrow L R c
  · have hn : sitePos (coordSite c) ≠ true := by
      intro hs
      exact hc (by simpa [MatchedArrow,arrowEdge,hs] using hm)
    rw [(he.matched c hm).1,signedStep,ite_eq_right hn]
    have := arrowLength_pos c
    omega
  · have := he.extra c hm hx
    have := arrowLength_pos c
    unfold signedStep
    split <;> omega

/-- A matrix entry in physical coordinates has the expected source
and target positions. -/
theorem arrowEnds_entry (t : Bool) (i j : Fin p) :
    arrowEnds (lineEntry true t i j) = (2*i.val+t.toNat,2*j.val+(!t).toNat) := by
  cases t <;> simp [arrowEnds,lineEntry]

/-- Each colour has rank at least its number of marked top sources.
No conditions on the lower matching are needed for this inference. -/
theorem MatchingEntries.rank_le (he : MatchingEntries (label S) R h x)
    (hs : LineFace a b S) (t : Bool) :
    chainLenFrom S t 0 ≤ (if t then matB x else matA x).rank := by
  choose r hr using marked_target hs t
  let u (i : markedColumns S t) := 2*i.val.val+t.toNat
  let v (i : markedColumns S t) := 2*(r i).val+(!t).toNat
  let w (i : markedColumns S t) := h (u i) - (u i : ℤ)
  let c (i j : markedColumns S t) := lineEntry true t j.val (r i)
  have hc (i j) : arrowEnds (c i j) = (u j,v i) := arrowEnds_entry _ _ _
  have hm (i j) : (if t then matB x else matA x) (r i) j.val = x (c i j) := by
    cases t <;> rfl
  have ht (i) : h (v i) - h (u i) = (v i : ℤ) - (u i : ℤ) ∧ x (c i i) = 1 := by
    have hd := he.top (S := S) (c := c i i) rfl (by rw [hc]; exact hr i)
    rw [← arrowEnds_sub,heightChange,hc] at hd
    exact hd
  rw [← card_markedColumns,← Fintype.card_coe]
  apply rank_of_weighted_pivots _ r Subtype.val w
  · intro i
    rw [hm,(ht i).2]
    exact one_ne_zero
  · intro i j hne hn
    rw [hm] at hn
    have hoff : arrowEnds (c i j) ∉ label S := by
      rw [hc]
      intro hbad
      have eq := List.inj_on_of_nodup_map (Tours.label_matching S).ends hbad (hr i) rfl
      have ha : u j = u i := congrArg Prod.fst eq
      unfold u at ha
      exact hne (Subtype.ext (Fin.ext (by omega)))
    have hlt := he.off hoff hn
    rw [← arrowEnds_sub,heightChange,hc] at hlt
    simp only at hlt
    have := (ht i).1
    unfold w
    omega

end SymFun.HookRibbon.Circular
