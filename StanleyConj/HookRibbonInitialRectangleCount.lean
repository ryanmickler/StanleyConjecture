import StanleyConj.HookRibbonInitialKernelEnds

/-!
# Counting the available kernel endpoints

Codex, `bdd_circular_facets.md` §§3–4, (1)–(3), at 52e4bc7
(unpublished). We count the endpoints D directly from adjacent interval
ranks. For the opposite colour we bound the corner ranks of the full
incoming matrix, before discarding unselected columns.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p a b : ℕ} {S : Finset (LSite p)} {pos t : Bool} {x : NCoord p → ℂ}
  {J : Fin p → Fin p}

/-- A chain uses each eligible column at most once. At a corner,
the strict triangle removes one further possible column. -/
theorem rectLength_width (S : Finset (LSite p)) (t corner : Bool) (l u : ℕ) :
    rectLength S t corner l u ≤ u+1 - (l + if corner then t.toNat else 0) := by
  obtain ⟨C,_,hc,he,hb⟩ := rectChain_max S t corner l u
  rw [← he,← Nat.card_Ico]
  apply card_le_card_of_injOn (fun e => e.src.val + if corner then t.toNat else 0)
  · intro e he
    have ht : e.src.val + e.col.toNat ≤ e.tgt.val := e.property
    rw [hc.1 e he] at ht
    obtain ⟨hl,hu⟩ := hb e he
    apply mem_Ico.mpr
    cases corner <;> simp only [Bool.false_eq_true,↓reduceIte] at hu ⊢ <;> omega
  · exact fun e he f hf h => hc.2.1 _ he _ hf (Fin.ext (Nat.add_right_cancel h))

/-- The mixed chain test (1) bounds the interval rank plus the
opposite corner rank. The shift records the physical order of the
two colours, including when one of the rectangles is empty. -/
theorem rectLength_mixed (hs : LineFace a b S) (t : Bool) (l u : ℕ) :
    rectLength S t false (l + (!t).toNat) u + rectLength S (!t) true l u ≤
      u+1 - (l + (!t).toNat) := by
  obtain ⟨C,hc,ht,ec,hb⟩ := rectChain_max S t false (l + (!t).toNat) u
  obtain ⟨D,hd,ht',ed,hb'⟩ := rectChain_max S (!t) true l u
  by_cases hn : C.Nonempty
  · by_cases hn' : D.Nonempty
    · by_contra! bad
      apply hs.2.2 t C (mem_powerset.mpr hc) D (mem_powerset.mpr hd) ht ht' hn hn'
      intro i hi j hj
      have low : l + (!t).toNat ≤ i := by
        rcases mem_union.mp hi with h|h
        · obtain ⟨e,he,rfl⟩ := mem_image.mp h
          exact (hb e he).1
        · obtain ⟨e,he,rfl⟩ := mem_image.mp h
          have := (hb' e he).1
          cases t <;> simp <;> omega
      have high : j ≤ u := by
        rcases mem_union.mp hj with h|h <;> obtain ⟨e,he,rfl⟩ := mem_image.mp h
        · exact (hb e he).2
        · exact (hb' e he).2
      omega
    · have hh := rectLength_width S t false (l + (!t).toNat) u
      rw [not_nonempty_iff_eq_empty.mp hn',card_empty] at ed
      simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hh
      omega
  · have hh := rectLength_width S (!t) true l u
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at ec
    simp only [↓reduceIte] at hh
    omega

/-- The size of the part of the partial permutation with source
in I at least l and target at most u. -/
def endCount (I : Finset (Fin p)) (J : Fin p → Fin p) (l u : ℕ) :=
  (I.filter fun i => l ≤ i.val ∧ (J i).val ≤ u).card

/-- Equation (2) for the minimal endpoints J. The count telescopes
the zero drops in interval ranks. -/
theorem KernelEnds.count (hJ : KernelEnds S t J) (l u : ℕ) (hu : u < p) :
    endCount (markedColumns S t)ᶜ J l u + rectLength S t false l u = u+1-l := by
  have empty (k : ℕ) (hk : u < k) :
      endCount (markedColumns S t)ᶜ J k u + rectLength S t false k u = u+1-k := by
    have he : ((markedColumns S t)ᶜ.filter fun i => k ≤ i.val ∧ (J i).val ≤ u) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := (mem_filter.mp hi).2
      have := hJ.le i
      omega
    have hw := rectLength_width S t false k u
    rw [endCount,he,card_empty]
    omega
  by_cases hl : l ≤ u+1
  · induction hl using Nat.decreasingInduction with
    | self => exact empty _ (by omega)
    | of_succ k hk ih =>
      let i : Fin p := ⟨k,by omega⟩
      let D (r : ℕ) := (markedColumns S t)ᶜ.filter fun j => r ≤ j.val ∧ (J j).val ≤ u
      have hi : i.val = k := rfl
      have hd : i ∈ D k ↔ rectLength S t false k u = rectLength S t false (k+1) u := by
        simp only [D,mem_filter,mem_compl,hi,le_refl,true_and]
        exact hJ.drop i u (by omega)
      have he : D k = if i ∈ D k then insert i (D (k+1)) else D (k+1) := by
        ext j
        by_cases hj : j = i
        · subst j
          split
          · exact iff_of_true (by assumption) (mem_insert_self _ _)
          · exact iff_of_false (by assumption) (by simp [D,hi])
        · have hn : j.val ≠ k := fun h => hj (Fin.ext h)
          have he : k ≤ j.val ↔ k+1 ≤ j.val := by omega
          split <;> simp only [D,mem_insert,hj,false_or,mem_filter,he]
      have hn : i ∉ D (k+1) := by simp [D,hi]
      have hw : rectLength S t false k u ≤ rectLength S t false (k+1) u + 1 :=
        (Tours.chainLen_step _ _ _).2
      have hm : rectLength S t false (k+1) u ≤ rectLength S t false k u :=
        (Tours.chainLen_step _ _ _).1
      change (D (k+1)).card + _ = _ at ih
      change (D k).card + _ = _
      rw [he]
      split
      · rename_i h
        have := hd.mp h
        rw [card_insert_of_notMem hn]
        omega
      · rename_i h
        have := mt hd.mpr h
        omega
  · exact empty l (by omega)

/-- Every corner of the entire incoming block is dominated by D,
with column thresholds shifted to the next opposite position.
Projection to the marked columns can be done after this comparison. -/
theorem KernelEnds.dominates (hJ : KernelEnds S t J) (hs : LineFace a b S)
    (hx : x ∈ lineExact pos S) (l u : ℕ) (hu : u < p) :
    (rectPad (localBlocks pos x (!t)) true l u).rank ≤
      endCount (markedColumns S t)ᶜ J (l + (!t).toNat) u := by
  rw [lineExact_rank hx]
  have := hJ.count (l + (!t).toNat) u hu
  have := rectLength_mixed hs t l u
  omega

end SymFun.HookRibbon.Circular
