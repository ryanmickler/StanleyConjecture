import StanleyConj.HookRibbonInitialPathSlots

/-!
# The odd path with more X vertices

For the rank argument in Codex, `bdd_circular_loops.md` §5, at 52e4bc7
(unpublished), this is a parity proof using the modified tour
permutation. The two extra blanks belong to distinct cycles. In the
cycle through the second extra there is one more physical X than
physical Y, since the side switches at every step.
-/

namespace SymFun.HookRibbon.Circular

open Tours Finset Equiv Equiv.Perm

variable {a b : ℕ} {L R : List (ℕ × ℕ)}

namespace PathSlots

variable (P : PathSlots a b L R)

/-- Every physical orbit reaches a blank in the modified permutation. -/
theorem reaches_blank (hc : compatible (a+b+1) L R = true) (z : Slot (a+b+1)) :
    ∃ w, P.σ.SameCycle z (false,w) := by
  apply orbit_has_blank hc P.σ _ z
  intro s i hp
  have e : P.σ (true,s,i) = (true,!s,(P.σ (true,s,i)).2.2) := by
    exact Prod.ext hp (Prod.ext (P.flip _ (Or.inl rfl)) rfl)
  exact ⟨_,e,(P.step _ _ _).mp e⟩

/-- Every active slot lies on a cycle through one of the two extras. -/
theorem reaches_extra (hc : compatible (a+b+1) L R = true) (z : Slot (a+b+1))
    (hz : activeSlot a b z) :
    P.σ.SameCycle (endSlot a b true) z ∨ P.σ.SameCycle (endSlot a b false) z := by
  obtain ⟨w,hw⟩ := P.reaches_blank hc z
  have ha : activeSlot a b (false,w) := by
    by_contra hn
    exact hn (hw.eq_of_right (P.fixed _ hn) ▸ hz)
  rcases ha with h|h|h
  · contradiction
  · exact Or.inr (h ▸ hw.symm)
  · exact Or.inl (h ▸ hw.symm)

/-- A cycle through the second extra contains no ordinary blank. -/
theorem active_of_same {z : Slot (a+b+1)} (h : P.σ.SameCycle (endSlot a b true) z) :
    activeSlot a b z := by
  by_contra hn
  exact hn ((h.eq_of_right (P.fixed _ hn)) ▸ (show activeSlot a b (endSlot a b true)
    from .inr (.inr rfl)))

/-- Count a subset by summing its natural indicator. -/
theorem count_indicator {E : Type} [Fintype E] (A : E → Prop) [DecidablePred A] :
    (univ.filter A).card = ∑ x, if A x then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]

/-- The number of active slots counts both sets of physical inputs
and just one blank from each side. -/
theorem active_card (a b : ℕ) [DecidablePred (activeSlot a b)] :
    (univ.filter (activeSlot a b)).card = 2*(a+b+1)+2 := by
  rw [count_indicator]
  have he (s : Bool) (i : Fin (a+b+1)) :
      (if activeSlot a b (false,s,i) then (1 : ℕ) else 0) =
      if i = (extra a b s).2 then 1 else 0 := by
    cases s <;> simp [activeSlot,endSlot,extra]
  have hp (s : Bool) (i : Fin (a+b+1)) :
      (if activeSlot a b (true,s,i) then (1 : ℕ) else 0) = 1 :=
    ite_eq_left (Or.inl rfl)
  simp only [Slot,Blank,Fintype.sum_prod_type,Fintype.sum_bool,hp,he]
  simp
  omega

/-- A single active cycle would be an even-length cycle and therefore
odd as a permutation. Compatibility rules out any cycle avoiding the
blanks, so the two extras must be separated. -/
theorem extras_separate (hc : compatible (a+b+1) L R = true) :
    ¬ P.σ.SameCycle (endSlot a b true) (endSlot a b false) := by
  classical
  intro h
  have he (z) : P.σ.SameCycle (endSlot a b true) z ↔ activeSlot a b z :=
    ⟨P.active_of_same,fun hz => (P.reaches_extra hc z hz).elim id (fun e => h.trans e)⟩
  have hσ : P.σ.cycleOf (endSlot a b true) = P.σ := by
    apply Equiv.ext
    intro z
    rw [cycleOf_apply]
    split
    next => rfl
    next hn => exact (P.fixed _ (mt (he _).mpr hn)).symm
  have hs := sign_orbit P.σ (endSlot a b true)
  rw [hσ,P.even] at hs
  simp_rw [he] at hs
  rw [active_card,pow_add,pow_mul] at hs
  norm_num at hs

/-- Membership of a physical input in the cycle containing the second
extra. Physical X inputs have side false. -/
def chosen (s : Bool) (i : Fin (a+b+1)) : Prop :=
  P.σ.SameCycle (endSlot a b true) (true,s,i)

/-- Every physical matching edge respects the cut. -/
theorem chosen_step {s : Bool} {i j : Fin (a+b+1)} (h : slotArc (a+b+1) L R s i j) :
    P.chosen s i ↔ P.chosen (!s) j := by
  unfold chosen
  rw [← (P.step s i j).mpr h,sameCycle_apply_right]

open scoped Classical in
/-- The cycle through the second extra has one more physical X than
physical Y. The extra itself counts on the Y side. -/
theorem imbalance (hc : compatible (a+b+1) L R = true)
    :
    (univ.filter (P.chosen true)).card + 1 = (univ.filter (P.chosen false)).card := by
  classical
  let x := endSlot a b true
  let f (s : Bool) (z : Slot (a+b+1)) : ℕ := if P.σ.SameCycle x z ∧ z.2.1 = s then 1 else 0
  have he (z) : f false (P.σ z) = f true z := by
    by_cases h : P.σ.SameCycle x z
    · have hs := P.flip z (P.active_of_same h)
      simp [f,sameCycle_apply_right,h,hs]
    · simp [f,sameCycle_apply_right,h]
  have hblank (s : Bool) (i : Fin (a+b+1)) :
      P.σ.SameCycle x (false,s,i) ↔ (false,s,i) = x := by
    refine ⟨fun h => ?_,fun h => h ▸ SameCycle.rfl⟩
    rcases P.active_of_same h with hh|hh|hh
    · contradiction
    · exact (P.extras_separate hc (hh ▸ h)).elim
    · exact hh
  have hsum (s) : (∑ z, f s z) =
      (univ.filter (fun i => P.chosen s i)).card + if s then 1 else 0 := by
    rw [count_indicator]
    simp only [Slot,Blank,Fintype.sum_prod_type,Fintype.sum_bool,f,hblank,chosen]
    cases s <;> simp [x,endSlot,extra]
  have hh := Equiv.sum_comp P.σ (f false)
  simp_rw [he] at hh
  rw [hsum,hsum] at hh
  simpa only [Bool.false_eq_true,↓reduceIte,add_zero] using hh

end PathSlots

end SymFun.HookRibbon.Circular
