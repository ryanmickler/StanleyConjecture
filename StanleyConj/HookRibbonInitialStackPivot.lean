import StanleyConj.HookRibbonInitialLocalSeed

/-!
# Pivot choices for the stack matching

Codex, `bdd_circular_facets.md` §3, Lemma 4 at 52e4bc7 (unpublished).
For the closure argument below we clear a shortest remaining nonmatching
entry, in place of requiring all successive generic pivots to be nonzero
at once. Planarity and the absence of unmatched interior points give a
pivot in its row or its column.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix

variable {p a b : ℕ} {S : Finset (LSite p)} {M : LineBlocks p}
  {pos t : Bool} {i j k : Fin p} {D : Finset (LocalSlot p)}

/-- If a marked source could use a nonmatching target, it can either
copy its own pivot to a later row or copy the desired row's pivot
from a later column. -/
theorem StackAllowed.pivot (h : StackAllowed S t i j) (hs : LineFace a b S)
    (hn : localArc t i j ∉ label S) :
    (∃ k < j, localArc t i k ∈ label S) ∨ (∃ k > i, localArc t k j ∈ label S) := by
  obtain ⟨hi,hj,hij⟩ := h
  obtain ⟨l,hl⟩ := marked_target hs t ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  change localArc t i l ∈ label S at hl
  rcases lt_trichotomy l j with h|rfl|h
  · exact Or.inl ⟨l,h,hl⟩
  · exact (hn hl).elim
  right
  let y := 2*j.val+(!t).toNat
  have hxy : 2*i.val+t.toNat < y := by unfold y; cases t <;> simp at hij ⊢ <;> omega
  have hy : y < 2*l.val+(!t).toNat := by unfold y; omega
  obtain ⟨⟨x,z⟩,hx,hh⟩ := (Tours.label_matching S).inside _ hl y hxy hy
  obtain ⟨hlt,_,hpar,hmark,_⟩ := (Tours.label_matching S).arc _ hx
  simp only at hlt hpar hmark hh
  rcases hh with hh|hh
  · rw [hh] at hmark
    exact (hj (of_decide_eq_true hmark)).elim
  subst z
  have hxi : 2*i.val+t.toNat < x := by
    rcases lt_trichotomy x (2*i.val+t.toNat) with h|h|h
    · exact (hy.not_gt ((Tours.label_matching S).planar _ hx _ hl h hxy)).elim
    · have he := List.inj_on_of_nodup_map (Tours.label_matching S).starts hx hl h
      exact (hy.ne (congrArg Prod.snd he)).elim
    · exact h
  have he : x = 2*(x/2)+t.toNat := by
    unfold y at hpar
    cases t <;> simp at hpar ⊢ <;> omega
  have hy' : y < 2*p := by unfold y; cases t <;> simp; omega
  refine ⟨⟨x/2,by omega⟩,by change i.val < x/2; omega,?_⟩
  change (2*(x/2)+t.toNat,y) ∈ label S
  rwa [← he]

/-- Width measured in same-colour indices. Each clearing operation
strictly increases this quantity on every new nonmatching entry. -/
def slotWidth (e : LocalSlot p) := e.2.2.val - e.2.1.val

/-- The remaining set D may contain all matching positions. Its
restriction matters only off the matching. -/
def StackMask (S : Finset (LSite p)) (D : Finset (LocalSlot p)) (M : LineBlocks p) : Prop :=
  ∀ t i j, M t j i ≠ 0 → StackAllowed S t i j ∧
    (localArc t i j ∈ label S ∨ (t,i,j) ∈ D)

/-- When specializing a pivot to zero it suffices to know the claim
with that one pivot nonzero. All other entries may vary freely. -/
theorem StackMask.pivot_nonzero (h : StackMask S D M) (hp : localArc t i j ∈ label S)
    (H : ∀ N, StackMask S D N → N t j i ≠ 0 → InMatching pos (label S) N) :
    InMatching pos (label S) M := by
  by_cases hn : M t j i = 0
  · let P : LineBlocks p := fun s => Matrix.of fun y x =>
      if (s,x,y) = (t,i,j) then 1 else 0
    apply InMatching.affine (N := P)
    intro z hz
    refine H _ ?_ (by simp [P,hn,hz])
    intro s x y he
    by_cases hh : (s,x,y) = (t,i,j)
    · cases hh
      exact ⟨stackAllowed_of_label hp,Or.inl hp⟩
    · apply h
      simp only [Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
        P,Matrix.of_apply,ite_eq_right hh,smul_zero,add_zero] at he
      exact he
  · exact H M h hn

/-- Uniqueness of the column of a pivot row. -/
theorem localArc_source_unique (h : localArc t i j ∈ label S)
    (hk : localArc t k j ∈ label S) : i = k := by
  have he := congrArg Prod.fst (List.inj_on_of_nodup_map (Tours.label_matching S).ends h hk rfl)
  simp only [localArc] at he
  omega

/-- Uniqueness of the row of a pivot column. -/
theorem localArc_target_unique (h : localArc t i j ∈ label S)
    (hk : localArc t i k ∈ label S) : j = k := by
  have he := congrArg Prod.snd (List.inj_on_of_nodup_map (Tours.label_matching S).starts h hk rfl)
  simp only [localArc] at he
  omega

end SymFun.HookRibbon.Circular
