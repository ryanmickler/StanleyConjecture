import StanleyConj.HookRibbonLoopParityComponent

/-!
# Overlay components and cycles of the relative permutation

For the last paragraph of *Exact prefix and circular counts*, §5,
`prefix_count.md` at `6ea539c` (unpublished), one edge of each matching
gives one step on the X vertices. We identify the equivalence classes on
the physical line with the resulting orbits and prove the obstruction on
a single component of a larger overlay.
-/

namespace SymFun.HookRibbon.Circular.Tours.LoopParity

open Finset Equiv Equiv.Perm Relation

variable {α β : Type} {X : α → ℕ} {Y : β → ℕ} {P Q : α ≃ β}

/-- An edge of the overlay in physical coordinates. Orient both lists
from X to Y only to define adjacency. Its equivalence closure ignores
the direction. Repeated edges are still counted in both matchings. -/
def edge (X : α → ℕ) (Y : β → ℕ) (P Q : α ≃ β) (a b : ℕ) : Prop :=
  ∃ i, a = X i ∧ (b = Y (P i) ∨ b = Y (Q i))

/-- Project each Y vertex along its Q edge. Every edge of the overlay
then projects inside one orbit of the relative permutation. -/
theorem sameCycle_of_connected (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j) {x y : α}
    (path : EqvGen (edge X Y P Q) (X x) (X y)) :
    (relative P Q).SameCycle x y := by
  classical
  let : Nonempty α := ⟨x⟩
  let : Nonempty β := ⟨P x⟩
  let proj (a : ℕ) := if a ∈ Set.range X then Function.invFun X a
    else Q.symm (Function.invFun Y a)
  have px (i : α) : proj (X i) = i := by
    simp [proj,Function.leftInverse_invFun ix i]
  have py (j : β) : proj (Y j) = Q.symm j := by
    have out : Y j ∉ Set.range X := fun ⟨i,hi⟩ => dis i j hi
    unfold proj
    rw [ite_eq_right out,Function.leftInverse_invFun iy j]
  have along {a b : ℕ} (h : EqvGen (edge X Y P Q) a b) :
      (relative P Q).SameCycle (proj a) (proj b) := by
    induction h with
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | rel _ _ h =>
      obtain ⟨i,rfl,h⟩ := h
      rw [px]
      rcases h with rfl | rfl
      · rw [py]
        exact sameCycle_apply_right.mpr (.refl (relative P Q) i)
      rw [py,Q.symm_apply_apply]
  simpa only [px] using along path

/-- Each iterate of the relative permutation can be reached along
alternating P and Q edges. -/
theorem connected_of_sameCycle [Fintype α] {x y : α} (h : (relative P Q).SameCycle x y) :
    EqvGen (edge X Y P Q) (X x) (X y) := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rw [pow_zero,one_apply]; exact .refl _
  | succ n ih =>
    rw [pow_succ',mul_apply]
    let i := (relative P Q ^ n) x
    exact .trans _ (X i) _ ih (.trans _ (Y (P i)) _
      (.rel _ _ ⟨i,rfl,.inl rfl⟩)
      (.symm _ _ (.rel _ _ ⟨relative P Q i,rfl,.inr (by simp [relative])⟩)))

/-- Connectivity between X vertices in the physical overlay is equivalent
to having one orbit, including when the two matchings share their only edge. -/
theorem cycle_iff_connected [Fintype α] (ix : Function.Injective X)
    (iy : Function.Injective Y) (dis : ∀ i j, X i ≠ Y j) :
    (relative P Q).IsCycleOn Set.univ ↔
      ∀ x y, EqvGen (edge X Y P Q) (X x) (X y) := by
  exact ⟨fun h x y => connected_of_sameCycle (h.2 (Set.mem_univ x) (Set.mem_univ y)),
    fun h => ⟨(relative P Q).bijective.bijOn_univ,fun x _ y _ =>
      sameCycle_of_connected ix iy dis (h x y)⟩⟩

/-- The sum of the A counts on a connected nonempty overlay is odd.
No separate hypothesis on the relative permutation is required. -/
theorem odd_of_connected [Fintype α] (ix : Function.Injective X)
    (iy : Function.Injective Y) (dis : ∀ i j, X i ≠ Y j)
    (hp : Planar X Y P) (hq : Planar X Y Q)
    (conn : ∀ x y, EqvGen (edge X Y P Q) (X x) (X y)) (x : α) :
    Odd (topA X Y P + bottomA X Y Q) :=
  odd_of_cycle ix iy dis hp hq ((cycle_iff_connected ix iy dis).mpr conn) x

/-- Filtering a finite component by a condition on its X vertices
counts the same elements on the subtype and in the original finset. -/
theorem count_subtype (C : Finset α) (p : α → Prop) [DecidablePred p] :
    (univ.filter fun i : ↥C => p i.val).card = (C.filter p).card := by
  classical
  apply card_bij (fun i _ => i.val)
  · exact fun i hi => mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  intro i hi
  obtain ⟨mem,ok⟩ := mem_filter.mp hi
  exact ⟨⟨i,mem⟩,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩

/-- The parity obstruction on any one nonempty finite orbit of two
matching bijections. The ambient sets may be infinite. Both counts use
the X names in the original component C, with opposite arrow directions. -/
theorem odd_on_component (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j) (hp : Planar X Y P) (hq : Planar X Y Q)
    {C : Finset α} (ne : C.Nonempty) (cy : (relative P Q).IsCycleOn ↑C) :
    Odd ((C.filter fun i => X i < Y (P i)).card + (C.filter fun i => Y (Q i) < X i).card) := by
  classical
  let σ : Perm ↥C := (relative P Q).subtypePerm (fun _ => cy.apply_mem_iff)
  let A : ↥C → ℕ := fun i => X i.val
  let B : ↥C → ℕ := fun i => Y (Q i.val)
  have matchP (i : ↥C) : B (σ i) = Y (P i.val) := by
    change Y (Q (Q.symm (P i.val))) = _
    rw [Q.apply_symm_apply]
  have ht : Planar A B σ := by
    intro i j diff
    rw [matchP,matchP]
    exact hp i.val j.val (fun h => diff (Subtype.ext h))
  have hb : Planar A B (Equiv.refl ↥C) :=
    fun i j diff => hq i.val j.val (fun h => diff (Subtype.ext h))
  obtain ⟨x,hx⟩ := ne
  have odd := odd_of_cycle (X := A) (Y := B) (ix.comp Subtype.val_injective)
    (iy.comp (Q.injective.comp Subtype.val_injective)) (fun i j => dis i.val (Q j.val))
    ht hb cy.subtypePerm ⟨x,hx⟩
  simp only [topA,bottomA,matchP,Equiv.refl_apply] at odd
  rw [← count_subtype C (fun i => X i < Y (P i)),← count_subtype C (fun i => Y (Q i) < X i)]
  exact odd

end SymFun.HookRibbon.Circular.Tours.LoopParity
