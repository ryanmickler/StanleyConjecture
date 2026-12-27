import StanleyConj.HookRibbonInitialPathRead

/-!
# From a signed entry to a physical arc

Codex, *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c` (unpublished). A physical Y index is reversed in the
traversal. Either of the two matrix coordinates between X and Y gives
the same alternatives for the unoriented edge.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Tours Finset

variable {p : ℕ} {S T : Finset (LSite p)} {i j : Fin p}

/-- A nonzero signed matching entry in either direction is an
arc on the original line or an arc on the reflected line. -/
theorem signedMatching_arc
    (h : signedMatching _ (label S) (label T) (.A i j) ≠ 0 ∨
      signedMatching _ (label S) (label T) (.B j i) ≠ 0) :
    arcAt p (label S) j.val i.rev.val ∨ arcAt p (label T) i.rev.val j.val := by
  have hslot (c : NCoord p) (hc : signedMatching _ (label S) (label T) c ≠ 0) :
      (pathTo c).1 = (!sitePos (coordSite c)) ∧
          slotArc p (label S) (label T) (!sitePos (coordSite c)) (pathTo c).2 (pathFrom c).2 ∨
      (pathFrom c).1 = (!sitePos (coordSite c)) ∧
          slotArc p (label S) (label T) (!sitePos (coordSite c)) (pathFrom c).2 (pathTo c).2 := by
    apply pathArc_slot
    apply (matchedArrow_iff_pathArc c).mp
    by_contra hn
    exact hc (by rw [signedMatching_apply,ite_eq_right hn])
  rcases h with h|h
  · rcases hslot _ h with ⟨he,ha⟩|⟨he,ha⟩
    · rw [← he] at ha
      exact Or.inr ha
    · rw [← he] at ha
      exact Or.inl ha
  · rcases hslot _ h with ⟨he,ha⟩|⟨he,ha⟩
    · rw [← he] at ha
      exact Or.inl ha
    · rw [← he] at ha
      exact Or.inr ha

/-- The two traversal arc lists determine the cut independently
of the arrow orientation. P and Q may be arbitrary extensions of
the two partial matchings to permutations. -/
theorem traversal_cut_of_extensions
    {C : Finset (Fin p)} {J : ↥C → Fin p} {σ : Equiv.Perm ↥C}
    {P Q : Equiv.Perm (Fin p)}
    (hp : ∀ i j : Fin p, arcAt p (label S) i.val j.val → P i = j)
    (hq : ∀ i j : Fin p, arcAt p (label T) i.val j.val → Q i = j)
    (top : ∀ k : ↥C, arcAt p (label S) k.val.val (J k).val)
    (bot : ∀ k : ↥C, arcAt p (label T) (J k).val (σ k).val.val)
    (h : arcAt p (label S) j.val i.rev.val ∨ arcAt p (label T) i.rev.val j.val) :
    j ∈ C ↔ i ∈ univ.image (fun k => (J k).rev) := by
  have ht (k : ↥C) : P k.val = J k := hp _ _ (top k)
  have hb (k : ↥C) : Q (J k) = (σ k).val := hq _ _ (bot k)
  constructor
  · intro hj
    let k : ↥C := ⟨j,hj⟩
    rcases h with h|h
    · refine mem_image.mpr ⟨k,mem_univ _,?_⟩
      rw [← ht,show k.val = j from rfl,hp _ _ h,Fin.rev_rev]
    · refine mem_image.mpr ⟨σ.symm k,mem_univ _,?_⟩
      have he : J (σ.symm k) = i.rev := by
        apply Q.injective
        rw [hb,σ.apply_symm_apply,hq _ _ h]
      rw [he,Fin.rev_rev]
  · intro hi
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    rw [Fin.rev_rev] at h
    rcases h with h|h
    · have he : j = k.val := P.injective ((hp _ _ h).trans (ht k).symm)
      exact he.symm ▸ k.property
    · rw [← hq _ _ h,hb]
      exact (σ k).property

end SymFun.HookRibbon.Circular
