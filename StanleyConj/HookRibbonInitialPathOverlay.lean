import StanleyConj.HookRibbonInitialPathVertices
import StanleyConj.HookRibbonInitialPathSolve

/-!
# An ordered path diagram for every compatible pair

Codex, `bdd_circular_loops.md` §5 (6)–(8), at 52e4bc7 (unpublished). We
use the forest potential for the two arc lists and the cycle through the
second extra blank for the cut. The matrix orientation on each arc is
independent of the tour traversal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Tours Finset

variable {a b p : ℕ} {S T : Finset (LSite p)} {x y : Blank p} {s : Bool}

/-- A matrix arrow in its local orientation. The tour side is the
negation of this orientation. -/
def pathArc (S T : Finset (LSite p)) (s : Bool) (x y : Blank p) : Prop :=
  (pathPos s y,pathPos s x) ∈ label (if s then S else T)

/-- Directed edges increase the appropriate local coordinate. -/
theorem pathArc_lt (h : pathArc S T s x y) : pathPos s y < pathPos s x :=
  ((label_matching (if s then S else T)).arc (pathPos s y,pathPos s x) h).1

/-- The physical colours at the two endpoints are different. -/
theorem pathArc_odd (h : pathArc S T s x y) : x.1 ≠ y.1 :=
  fun he => ((label_matching (if s then S else T)).arc (pathPos s y,pathPos s x) h).2.2.1 ((pathPos_parity s y x).mpr he.symm)

/-- A directed edge of either label induces a step of the modified
tour in one of the two directions. -/
theorem pathArc_slot (h : pathArc S T s x y) :
    (x.1 = (!s) ∧ slotArc p (label S) (label T) (!s) x.2 y.2) ∨
    (y.1 = (!s) ∧ slotArc p (label S) (label T) (!s) y.2 x.2) := by
  have hne := pathArc_odd h
  obtain ⟨c,i⟩ := x
  obtain ⟨d,j⟩ := y
  cases s <;> cases c <;> cases d <;>
    simp [pathArc,slotArc,arcAt,pathPos,physicalX] at hne h ⊢ <;> first | exact Or.inl h | exact Or.inr h

/-- The unbalanced component chosen by the extra blank is invariant
under both directed matchings. -/
theorem pathArc_cut {S T : Finset (LSite (a+b+1))} {x y : Blank (a+b+1)}
    (P : PathSlots a b (label S) (label T)) (h : pathArc S T s x y) :
    P.chosen x.1 x.2 ↔ P.chosen y.1 y.2 := by
  have hne := pathArc_odd h
  obtain ⟨hx,he⟩|⟨hy,he⟩ := pathArc_slot h
  · have hy : y.1 = !(!s) := by cases s <;> simp_all
    rw [hx,hy]
    exact P.chosen_step he
  · have hx : x.1 = !(!s) := by cases s <;> simp_all
    rw [hx,hy]
    exact (P.chosen_step he).symm

/-- At least one of two distinct same-colour vertices lies on a
matching edge in each orientation. -/
theorem pathArc_covered (hs : S ∈ supports p a b) (ht : T ∈ supports p b a)
    (s : Bool) (x y : Blank p) (hne : x ≠ y) (he : x.1 = y.1) :
    ∃ l, pathArc S T s x l ∨ pathArc S T s l x ∨ pathArc S T s y l ∨ pathArc S T s l y := by
  let U := if s then S else T
  by_cases hx : Paired (label U) (pathPos s x)
  · obtain ⟨l,h|h⟩ := paired_partner hx
    · exact ⟨l,.inl h⟩
    · exact ⟨l,.inr (.inl h)⟩
  by_cases hy : Paired (label U) (pathPos s y)
  · obtain ⟨l,h|h⟩ := paired_partner hy
    · exact ⟨l,.inr (.inr (.inl h))⟩
    · exact ⟨l,.inr (.inr (.inr h))⟩
  have hu : U ∈ supports p (if s then a else b) (if s then b else a) := by
    cases s
    · exact ht
    · exact hs
  exact (hne (pathPos_injective s (free_same_parity hu (pathPos_lt _ _) (pathPos_lt _ _)
    ((pathPos_parity s x y).mpr he) hx hy))).elim

/-- Both oriented matching lists admit a single physical potential. -/
theorem pathArc_potential (hc : compatible p (label S) (label T) = true) :
    ∃ h : ℕ → ℤ, ∀ s x y, pathArc S T s x y →
      h (pathPos true x) - h (pathPos true y) = (pathPos s x : ℤ) - pathPos s y := by
  obtain ⟨h,ht,hb⟩ := overlay_potential (L := label S) (R := reflectedEdges p (label T))
    hc (fun e => (e.2 : ℤ) - e.1) (fun e => (e.1 : ℤ) - e.2)
  refine ⟨h,?_⟩
  rintro (_|_) x y he
  · have hx := pathPos_reflect false x
    have hy := pathPos_reflect false y
    simp only [Bool.not_false] at hx hy
    have hu : (pathPos true x,pathPos true y) ∈ reflectedEdges p (label T) := by
      refine List.mem_map.mpr ⟨(pathPos false y,pathPos false x),he,?_⟩
      simp only [Prod.ext_iff]
      omega
    have hv := hb _ hu
    simp only at hv
    omega
  · exact ht _ he

/-- The ordered diagram used by the square-zero construction. -/
def overlayDiagram {S T : Finset (LSite (a+b+1))}
    (hs : S ∈ supports (a+b+1) a b) (ht : T ∈ supports (a+b+1) b a)
    (P : PathSlots a b (label S) (label T)) (h : ℕ → ℤ)
    (hh : ∀ s x y, pathArc S T s x y →
      h (pathPos true x) - h (pathPos true y) = (pathPos s x : ℤ) - pathPos s y) :
    PathDiagram (Blank (a+b+1)) where
  loc := pathPos
  inj := pathPos_injective
  reflect s x y := (pathPos_reflect s x).trans (pathPos_reflect s y).symm
  col := Prod.fst
  part x := P.chosen x.1 x.2
  height x := h (pathPos true x)
  arc := pathArc S T
  forward := pathArc_lt
  odd := pathArc_odd
  closed := pathArc_cut P
  step := fun {s x y} => hh s x y
  source := by
    intro s x y z hy hz
    unfold pathArc at hy hz
    have he := List.inj_on_of_nodup_map (label_matching _).ends hy hz rfl
    exact pathPos_injective s (congrArg Prod.fst he)
  target := by
    intro s x y z hx hz
    unfold pathArc at hx hz
    have he := List.inj_on_of_nodup_map (label_matching _).starts hx hz rfl
    exact pathPos_injective s (congrArg Prod.snd he)
  separate := by
    intro s x y z hx hz
    unfold pathArc at hx hz
    have h₁ := ((label_matching _).arc _ hx).2.2.2.1
    have h₂ := ((label_matching _).arc _ hz).2.2.2.2
    exact (by decide : true ≠ false) (h₁.symm.trans h₂)
  planar := by
    intro s i j k l ha hb
    unfold pathArc at ha hb
    exact (label_matching _).planar _ ha _ hb
  inside := by
    intro s i j k ha hi hj
    unfold pathArc at ha
    exact paired_partner (s := s) (x := k) ((label_matching _).inside _ ha _ hi hj)
  covered := pathArc_covered hs ht

end SymFun.HookRibbon.Circular
