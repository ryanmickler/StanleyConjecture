import StanleyConj.HookRibbonConnectedGridEscape
import StanleyConj.HookRibbonConnectedSlotColour

/-!
# Compatibility implies generation of the indiscrete relation

GPT Astra 6.3, *Interval bounds and changes of matching in the hook degeneration*,
unpublished `bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 8, and *A
Boolean interval partition of the residual circular complex*, `residual_tour.md`
at `2253b1a`, §2, Lemma 2. Ordinary ranks use the slot circuit through the two
cuts. In residual ranks every component avoiding 0 would yield a nonempty closed
physical colouring. The latter argument includes a zero rank and the empty
physical grid.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv Equiv.Perm

variable {p a b : ℕ} {L R : Finset (LSite p)}

/-- In the ordinary circuit all local point colours coincide if
constant within blocks and equal at identified physical points. -/
theorem slot_constant (hp : p = a+b+1) (hl : L ∈ supports p a b) (hr : R ∈ supports p b a)
    (hc : compatible p (label L) (label R)) (C : Bool → ℕ → Prop)
    (agree : ∀ s i, i ∈ range (p+1) → i ≠ 0 → (C s i ↔ C (!s) (mirror p i)))
    (cl : Invariant (range (p+1)) (gridBlocks a L) (C false))
    (cr : Invariant (range (p+1)) (gridBlocks b R) (C true)) :
    ∀ i ∈ range (p+1), ∀ j ∈ range (p+1), C false i ↔ C false j := by
  have rule : CircuitRule p a b (connect a b) := by subst p; exact circuitRule a b
  have hf : L.disjSum R ∈ pairedFacets p a b :=
    mem_image.mpr ⟨(L,R),mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hc⟩,rfl⟩
  obtain ⟨σ,hs,cy⟩ := rule.2 _ hf
  let V := fun w : Slot p => slotColour p a C (readSlot w)
  have step (w : Slot p) : V (σ w) ↔ V w := by
    unfold V
    rw [hs,pos_line]
    have bd := read_lt w
    generalize readSlot w = z at bd ⊢
    obtain ⟨s,k⟩ := z
    cases s
    · exact colour_transition (s := false) hp agree hl cl bd
    · exact colour_transition (s := true) hp agree hr cr bd
  have point (i : ℕ) (hi : i ∈ range (p+1)) : ∃ w, V w ↔ C false i := by
    have line := (grid_coords L hi (a := a) (by omega)).1
    obtain ⟨w,hw⟩ := exists_read false line.1
    refine ⟨w,?_⟩
    unfold V
    rw [hw,colour_line (s := false) hp line]
    have := mem_range.mp hi
    rw [show gridInput p a i + 1 - p = i by unfold gridInput; split <;> omega]
  intro i hi j hj
  obtain ⟨u,hu⟩ := point i hi
  obtain ⟨v,hv⟩ := point j hj
  obtain ⟨n,hn⟩ := (cy.2 (mem_univ u) (mem_univ v)).exists_nat_pow_eq
  refine hu.symm.trans (Iff.trans ?_ hv)
  rw [← hn]
  clear hn
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [pow_succ',mul_apply,step]
    exact ih

/-- An invariant of the cut partition can be read on the original
opposite side by giving 0 the value of another member of its block. -/
theorem uncut_colour {t : ℕ → ℕ} {P : ℕ → Prop}
    (h : ∃ i ∈ range (p+1), i ≠ 0 ∧ t 0 = t i)
    (inv : Invariant (range (p+1)) (opposite p true t) P) :
    ∃ Q, Invariant (range (p+1)) t Q ∧
      ∀ i ∈ range (p+1), i ≠ 0 → (Q i ↔ P (mirror p i)) := by
  obtain ⟨k,hk,nk,ek⟩ := h
  let u := fun i : ℕ => if i = 0 then k else i
  have mem (i : ℕ) (hi : i ∈ range (p+1)) : u i ∈ range (p+1) := by
    unfold u
    split <;> assumption
  have nz (i : ℕ) : u i ≠ 0 := by unfold u; split <;> assumption
  have eq (i : ℕ) : t (u i) = t i := by unfold u; split <;> simp_all
  refine ⟨fun i => P (mirror p (u i)),?_,fun i _ hi => by simp [u,hi]⟩
  intro i j hi hj e
  apply inv (mirror_mem (mem i hi)) (mirror_mem (mem j hj))
  apply isolate_eq.mpr
  simp only [Function.comp_apply,mirror_twice (mem i hi),mirror_twice (mem j hj),
    mirror_eq_zero (mem i hi),mirror_eq_zero (mem j hj),eq,nz,e,and_self,iff_self]

/-- The first partition and the reflected opposite partition with
0 isolated are joined for every compatible ordinary pair. -/
theorem joined_ordinary (hp : p = a+b+1) (hl : L ∈ supports p a b) (hr : R ∈ supports p b a)
    (hc : compatible p (label L) (label R)) :
    Joined (range (p+1)) (opposite p true (gridBlocks b R)) (gridBlocks a L) := by
  intro P inv left
  obtain ⟨Q,right,agree⟩ := uncut_colour (ordinary_zero (by omega) hr) inv
  apply slot_constant hp hl hr hc (fun s => if s then Q else P) _ left right
  intro s i hi ne
  cases s
  · have e := agree _ (mirror_mem hi) (mt (mirror_eq_zero hi).mp ne)
    rw [mirror_twice hi] at e
    exact e.symm
  · exact agree _ hi ne

/-- With both extra points retained, compatibility forces every
point to have the same invariant predicates as 0. -/
theorem joined_residual (hl : L ∈ supports p a b) (hr : R ∈ supports p b a)
    (hc : compatible p (label L) (label R)) :
    Joined (range (p+1)) (opposite p false (gridBlocks b R)) (gridBlocks a L) := by
  intro P inv left
  let W := fun i => ¬(P i ↔ P 0)
  have z : ¬W 0 := fun h => h Iff.rfl
  have e := escape_of_compatible hl hr hc W (W ∘ mirror p) z (by simpa using z)
  have col : ∀ i ∈ range (p+1), W i ↔ (W ∘ mirror p) (mirror p (mate a L i)) := by
    intro i hi
    obtain ⟨hm,eq,_⟩ := grid_pred hl hi
    simp only [Function.comp_apply,mirror_twice hm,W,left hi hm eq]
  have col' : ∀ i ∈ range (p+1), (W ∘ mirror p) i ↔ W (mirror p (mate b R i)) := by
    intro i hi
    obtain ⟨hm,eq,_⟩ := grid_pred hr hi
    have same := inv (mirror_mem hi) (mirror_mem hm) (by
      change gridBlocks b R (mirror p (mirror p i)) = gridBlocks b R (mirror p (mirror p _))
      rwa [mirror_twice hi,mirror_twice hm])
    simp only [Function.comp_apply,W,same]
  have all (i : ℕ) (hi : i ∈ range (p+1)) : P i ↔ P 0 := not_not.mp (e col col' i hi).1
  exact fun i hi j hj => (all i hi).trans (all j hj).symm

end SymFun.HookRibbon.Circle
