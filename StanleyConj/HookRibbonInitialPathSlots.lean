import StanleyConj.HookRibbonToursLabels

/-!
# The two extra blanks and the cut for a matching overlay

We use the permutation method in `HookRibbonToursCycles` for the two odd
paths in Codex, `bdd_circular_loops.md` §5 at 52e4bc7 (unpublished).
Undo only the final advance of the blanks. The resulting even
permutation fixes ordinary blanks, switches sides on every other slot
and traverses every physical arc of the two matchings.
-/

namespace SymFun.HookRibbon.Circular

open Tours Finset Equiv Equiv.Perm

variable {a b p : ℕ}

/-- The blank with no prescribed fixed exit on side s. -/
def endSlot (a b : ℕ) (s : Bool) : Slot (a+b+1) := (false,extra a b s)

/-- Physical vertices and the two extra blanks. -/
def activeSlot (a b : ℕ) (z : Slot (a+b+1)) : Prop :=
  z.1 = true ∨ z = endSlot a b false ∨ z = endSlot a b true

/-- The left label uses side false in the tour coordinates.
An arc imposes a transition from the local X to the local Y. -/
def slotArc (p : ℕ) (L R : List (ℕ × ℕ)) (s : Bool) (i j : Fin p) : Prop :=
  arcAt p (if s then R else L) i.val j.val

/-- Permutation data extracted from the joined grids with the blank
advance removed. -/
structure PathSlots (a b : ℕ) (L R : List (ℕ × ℕ)) where
  /-- The modified permutation of the two joined grids. -/
  σ : Perm (Slot (a+b+1))
  /-- Removing the advance reverses the sign. -/
  even : sign σ = 1
  /-- Ordinary blanks are fixed. -/
  fixed : ∀ z, ¬activeSlot a b z → σ z = z
  /-- Each active transition changes side. -/
  flip : ∀ z, activeSlot a b z → (σ z).2.1 = (!z.2.1)
  /-- Physical-to-physical transitions are precisely the arcs. -/
  step : ∀ s i j, σ (true,s,i) = (true,!s,j) ↔ slotArc (a+b+1) L R s i j

/-- The inverse advance on the blanks alone. -/
noncomputable def undoAdvance (a b : ℕ) : Perm (Slot (a+b+1)) :=
  Equiv.prodCongrRight fun c : Bool => if c then Equiv.refl _ else (advance a b)⁻¹

/-- Undoing the advance is odd. -/
theorem sign_undoAdvance (a b : ℕ) : sign (undoAdvance a b) = -1 := by
  rw [undoAdvance,sign_prodCongrRight]
  simp [sign_advance]

/-- Physical connections still switch lines, while outputs on blanks
now just exchange the two extras. -/
theorem undo_connection (a b : ℕ) (s : Bool) (i : Fin (a+b+1)) :
    undoAdvance a b (connection a b (false,s,i)) = (true,!s,i) ∧
    undoAdvance a b (connection a b (true,s,i)) = (false,extras a b (s,i)) := by
  cases s <;> simp [undoAdvance,connection,switchLine]

/-- An active input with a blank output must exit at its own extra
position before the two extras are exchanged. -/
theorem active_blank_exit {S : Finset (LSite p)} (h : S ∈ supports p a b)
    {i j : ℕ} (hj : j < p) (hi : p ≤ i ∨ i = a) (he : exitPos S i = p+j) : j = a := by
  by_contra hn
  have hu := (exitPos S).injective (he.trans (fixed_blank_exits_general h hj hn).symm)
  omega

/-- Construct the modified permutation and identify its action from
the two line supports and the compatible overlay. -/
theorem pathSlots_nonempty {S T : Finset (LSite (a+b+1))}
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (hc : compatible (a+b+1) (label S) (label T) = true) :
    Nonempty (PathSlots a b (label S) (label T)) := by
  let p := a+b+1
  let F := S.disjSum T
  let W (s : Bool) := if s then T else S
  have hf : F ∈ circularFacets a b := mem_image.mpr
    ⟨(S,T),mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,hc⟩,rfl⟩
  obtain ⟨τ,sg,he⟩ := joined_perm F
  let σ := undoAdvance a b * (connection a b * τ)
  have read (c s : Bool) (i : Fin p) :
      readSlot (τ (c,s,i)) = (s,exitPos (W s) ((if c then p else 0) + i.val)) := by
    rw [he,pos_line]
    rfl
  have step (c s : Bool) (i j : Fin p) (d : Bool) :
      τ (c,s,i) = (d,s,j) ↔
        exitPos (W s) ((if c then p else 0) + i.val) = (if d then p else 0)+j.val := by
    rw [← read_injective.eq_iff,read]
    simp [readSlot,p]
  have physical (c s : Bool) (i j : Fin p) :
      σ (c,s,i) = (true,!s,j) ↔ exitPos (W s) ((if c then p else 0)+i.val) = j.val := by
    change (undoAdvance a b * connection a b) (τ (c,s,i)) = _ ↔ _
    have hu : (undoAdvance a b * connection a b) (false,s,j) = (true,!s,j) :=
      (undo_connection a b s j).1
    rw [← hu,(undoAdvance a b * connection a b).injective.eq_iff,step]
    simp
  refine ⟨σ,?_,?_,?_,?_⟩
  · rw [show σ = _ * (_ * _) from rfl,map_mul,map_mul,sign_undoAdvance,sign_connection,sg,
      ← pow_add,card_facet hf]
    have hh := two_mul_choose_two_add p
    have hu : p + (p^2-1) = 2*(p.choose 2 + (a+b))+1 := by unfold p at *; rw [sq]; omega
    rw [hu,pow_succ,pow_mul]
    simp
  · rintro ⟨c,s,i⟩ hn
    have hd : c = false := by cases c <;> simp [activeSlot] at hn ⊢
    subst c
    have ne : i.val ≠ (if s then b else a) := by
      cases s <;> simp [activeSlot,endSlot,extra,Fin.ext_iff] at hn ⊢ <;> assumption
    have ex : exitPos (W s) i = p+i.val := by
      cases s
      · exact fixed_blank_exits_general hs i.isLt ne
      · exact fixed_blank_exits_general ht i.isLt ne
    have eq := (step false s i i true).mpr (by simpa using ex)
    rw [show σ = _ * (_ * _) from rfl,mul_apply,mul_apply,eq,(undo_connection a b s i).2]
    cases s <;> simp [extras,Equiv.swap_apply_def,Fin.ext_iff] at ne ⊢ <;> simp [ne]
  · rintro ⟨c,s,i⟩ ha
    obtain ⟨⟨d,r,j⟩,hj⟩ : ∃ y, τ (c,s,i) = y := ⟨_,rfl⟩
    have hr : r = s := by
      have hr := read c s i
      rw [hj] at hr
      exact congrArg Prod.fst hr
    subst r
    have eq := (step c s i j d).mp hj
    rw [show σ = _ * (_ * _) from rfl,mul_apply,mul_apply,hj]
    cases d
    · rw [(undo_connection a b s j).1]
    · rw [(undo_connection a b s j).2]
      have et : j.val = if s then b else a := by
        cases s
        · apply active_blank_exit hs j.isLt _ eq
          cases c <;> simp [activeSlot,endSlot,extra,Fin.ext_iff,p] at ha ⊢; omega
        · apply active_blank_exit ht j.isLt _ eq
          cases c <;> simp [activeSlot,endSlot,extra,Fin.ext_iff,p] at ha ⊢; omega
      cases s <;> simp [extras,Equiv.swap_apply_def,Fin.ext_iff] at et ⊢ <;> simp [et]
  · intro s i j
    rw [physical]
    cases s
    · exact exitPos_iff_arcAt_general hs i.isLt j.isLt
    · exact exitPos_iff_arcAt_general ht i.isLt j.isLt

end SymFun.HookRibbon.Circular
