import StanleyConj.HookRibbonInitialCornerDelete

/-!
# The corner comparison for a partial permutation

Codex, `bdd_circular_chains.md` §4, orbit comparison in the proof of
Lemma 5 and `bdd_circular_facets.md` §4 (5), both at 52e4bc7
(unpublished). We specialize directly to any matrix with the prescribed
upper bounds. The induction changes its last pivot by a rank-one
perturbation and then deletes the attained pivot. This does not require
a second partial permutation or a Bruhat order theorem.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix

variable {p d a b : ℕ} {I : Finset (Fin p)} {J : Fin p → Fin p}
  {A : Matrix (Fin p) (Fin p) ℂ} {k c : Fin p} {w r : Fin p → ℂ}

/-- The zero matrix always belongs to the family. -/
theorem incomingFamily_zero (I : Finset (Fin p)) (J : Fin p → Fin p) (d : ℕ) :
    0 ∈ incomingFamily I J d := by
  refine ⟨1,0,?_,by simp,by simp,by simp⟩
  intro i j h
  change i < j at h
  simp [h.ne]

/-- Reinsert the cleared pivot. Its target column of g is free
because no other ray uses it. -/
theorem LastRay.reinsert (hk : LastRay I d k c) (hj : Set.InjOn J ↑I)
    (hw : firstRows p (J k).val w = 0) (hd : w (J k) = 1)
    (hr : ∀ j, c < j → r j = 0) (ha : A ∈ incomingFamily (I.erase k) J d) :
    A + vecMulVec w r ∈ incomingFamily I J d := by
  obtain ⟨g,C,hg,hg',hc,he⟩ := ha
  let g' := Matrix.of fun i j => if j = J k then w i else g i j
  let C' := Matrix.of fun j i => if j = k then r i else C j i
  refine ⟨g',C',?_,?_,?_,?_⟩
  · intro i j h
    change i < j at h
    change (if j = J k then w i else g i j) = 0
    split
    next h' =>
      subst j
      exact (firstRows_zero _ _).mp hw _ h
    next => exact hg h
  · intro i
    by_cases h : i = J k
    · subst i
      simp [g',hd]
    · simp [g',h,hg']
  · intro j i hn
    by_cases h : j = k
    · subst j
      have hi : i ≤ c := le_of_not_gt fun h => hn (by simp [C',hr _ h])
      exact ⟨hk.mem,by have := hk.shift; omega⟩
    have hh := hc j i (fun h' => hn (by simp [C',h,h']))
    exact ⟨(mem_erase.mp hh.1).2,hh.2⟩
  · intro s i
    have hz : C k i = 0 := of_not_not fun h => (mem_erase.mp (hc k i h).1).1 rfl
    have hv (j : Fin p) : g' s (J j) * C' j i =
        g s (J j) * C j i + if j = k then w s * r i else 0 := by
      by_cases h : j = k
      · subst j
        simp [g',C',hz]
      by_cases h0 : C j i = 0
      · simp [C',h,h0]
      have hjk : J j ≠ J k := fun he =>
        h (hj (mem_erase.mp (hc j i h0).1).2 hk.mem he)
      simp [g',C',h,hjk]
    simp only [Matrix.add_apply,vecMulVec_apply,he,hv,sum_add_distrib]
    simp

/-- **Single matrix comparison.** Every matrix bounded by the
shifted corner capacities belongs to every set containing the family
and stable under affine specializations. -/
theorem CornerBound.limits (h : CornerBound I J d A) (hj : Set.InjOn J ↑I) :
    A ∈ affineLimits (incomingFamily I J d) := by
  induction I using Finset.strongInductionOn generalizing A with
  | _ I ih =>
    intro P hp hs
    by_cases hex : ∃ i ∈ I, d ≤ i.val
    · obtain ⟨i,hi,hi'⟩ := hex
      obtain ⟨k,hk,hmax⟩ := I.exists_max_image id ⟨i,hi⟩
      have hki : i ≤ k := hmax i hi
      let c : Fin p := ⟨k.val-d,by omega⟩
      have hlast : LastRay I d k c := ⟨hk,hmax,by simp only [c]; omega⟩
      apply hlast.reduce h P hs
      intro M hm hn
      obtain ⟨w,r,hw,hd,hr,hb⟩ := hlast.delete hm hn
      have hsmall := ih (I.erase k) (erase_ssubset hk) hb
        (hj.mono (show (↑(I.erase k) : Set (Fin p)) ⊆ ↑I from erase_subset _ _))
      have hres := hsmall (fun B => P (B + vecMulVec w r))
        (fun B hB => hp _ (hlast.reinsert hj hw hd hr hB))
        (fun B N he => hs (B + vecMulVec w r) N fun z hz => by
          rw [add_right_comm]
          exact he z hz)
      simpa only [sub_add_cancel] using hres
    · have hz : A = 0 := by
        ext r j
        apply h.entry (le_refl p) (l := 0) _ r j r.isLt (Nat.zero_le _)
        intro i hi hl
        exact (hex ⟨i,hi,by omega⟩).elim
      rw [hz]
      exact hp _ (incomingFamily_zero _ _ _)

/-- The shifted corner comparison holds for all square sizes, shifts
and partial permutations, without triangularity of the ray list. -/
theorem cornerComparison_holds (p : ℕ) : CornerComparison p :=
  fun _ _ _ hj _ h => (cornerBound_of_rank h).limits hj

/-- **Equation (5), all line faces.** Every point at the exact
rectangle ranks lies in the closure of the endpoint family. -/
theorem rectangleComparison_holds {S : Finset (LSite p)} (hs : LineFace a b S) :
    RectangleComparison S :=
  rectangleComparison_of_corner hs (cornerComparison_holds p)

/-- **All ranks.** Only the simultaneous weak-rank diagonal
degeneration of §2 is needed for facet exclusion. -/
theorem excludeFacetPowers_of_diagonal
    (hd : ∀ S ∈ supports (a+b+1) a b ∪ supports (a+b+1) b a, RectangleDiagonal S) :
    ExcludeFacetPowers a b :=
  excludeFacetPowers_of_corner hd (cornerComparison_holds _)

end SymFun.HookRibbon.Circular
