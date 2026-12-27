import StanleyConj.HookRibbonToursInteriorLegal

/-!
# From endpoint order to the rank and mixed bounds

For Lemma 3 of GPT Astra 6.3, *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at `8709e14`,
§3, we test a proposed new pairing by the order of each pair and
the half used at the join. The only additional restriction for
ordinary ranks is that the two extra slots are not partners.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Connected Finset Equiv

variable {p a b i j t : ℕ} {C : Decisions} {P : ℕ → Perm ℕ}

/-- Arbitrary decisions in the two completed grids stay within the frontier. -/
theorem RunsJoined.bounded (h : RunsJoined p C P) (hi : i < 2*p) (ht : t ≤ length p) :
    P t i < 2*p := by
  induction t with
  | zero => rw [h.start]; exact hi
  | succ t ih =>
    have pre := ih (by omega)
    obtain ⟨hc,e⟩ := time_cell ht
    have step := h.step (decide (p*p ≤ t)) _ hc
    dsimp only at step
    rw [e] at step
    rw [step]
    have := lower_bound ht
    split
    · exact pre
    · rw [trans_apply,swap_apply_def]; split_ifs <;> omega

/-- Correct positions for the fixed blanks, and a right exit
precisely for those extended X inputs preceding their Y partner. -/
structure OrderedEnds (p a : ℕ) (P : ℕ → Perm ℕ) : Prop where
  /-- The output and the half on every fixed path. -/
  fixed : ∀ i < p, i ≠ a → P (length p) i = p+i ∧ (P (p*p) i < p ↔ i < a)
  /-- The prescribed half of every other path. -/
  block : ∀ i, onLine p a i → (p ≤ P (p*p) i ↔ Xcoord p i < Ycoord p (P (length p) i))

/-- Complementary positions in the forward squares join to inputs
ordered as required by the mixed rectangle inequalities. -/
theorem OrderedEnds.later (h : OrderedEnds p a P) (run : RunsJoined p C P) :
    Later p C := by
  intro c x y hx hy hphys hr meet
  cases c
  · have e := run.partner (run.bounded hx le_rfl) meet
    have left : onLine p a x := ⟨hx,fun lt => (hphys.not_gt lt).elim⟩
    have lt := (h.block x left).mp (by rw [run.first le_rfl]; exact hr)
    unfold Xcoord Ycoord at lt
    simp only [Bool.toNat_false]; omega
  · rw [Nat.add_comm (finish p C true x)] at meet
    have e := run.partner (run.bounded hy le_rfl) meet
    have inY : onLine p a y := by
      refine ⟨hy,fun ly => ?_⟩
      by_contra ne
      have := (h.fixed y ly ne).1
      omega
    have lt : P (p*p) y < p := by
      change finish p C false y + finish p C true x + 1 = 2*p at meet
      rw [run.first le_rfl]
      change finish p C false y < p
      omega
    have ord := mt (h.block y inY).mpr lt.not_ge
    unfold Xcoord Ycoord at ord
    simp only [Bool.toNat_true]; omega

/-- A blank reaches the top in the first square only below rank `a`. -/
theorem OrderedEnds.first_blank (h : OrderedEnds p a P) (hi : i < p)
    (top : P (p*p) i < p) : i < a := by
  by_cases ne : i ≠ a
  · exact (h.fixed i hi ne).2.mp top
  have ord := mt (h.block i ⟨by omega,fun _ => not_ne_iff.mp ne⟩).mpr top.not_ge
  unfold Xcoord Ycoord at ord
  omega

/-- If a nonfixed X input ends at a blank, it ends at the extra blank. -/
theorem OrderedEnds.extra (h : OrderedEnds p a P) (run : RunsJoined p C P)
    (hi : onLine p a i) (bl : p ≤ P (length p) i) : P (length p) i = p+a := by
  have bound := run.bounded hi.1 le_rfl
  by_contra ne
  have eq := (h.fixed (P (length p) i-p) (by omega) (by omega)).1
  have same : i = P (length p) i-p := (P (length p)).injective (by omega)
  have := hi.2 (by omega)
  omega

/-- Both top-blank bounds, for ordinary and residual ranks. The
exceptional B blank can reach the top only when the extras are paired. -/
theorem OrderedEnds.blanks (h : OrderedEnds p a P) (run : RunsJoined p C P)
    (hp : p ≤ a+b+1) (extras : p = a+b+1 → P (length p) a ≠ p+a)
    (c : Bool) (j : ℕ) (hj : j < p) (ht : finish p C c j < p) :
    j < (if c then b else a) := by
  cases c
  · exact h.first_blank hj (by rw [run.first le_rfl]; exact ht)
  change j < b
  let i := (finish p C false).symm (2*p-1-finish p C true j)
  have hi : i < 2*p := finish_input_lt _ _ (by omega)
  have meet : finish p C false i + finish p C true j + 1 = 2*p := by
    unfold i
    rw [apply_symm_apply]
    omega
  have e := run.partner (run.bounded hi le_rfl) meet
  have right : p ≤ P (p*p) i := by
    rw [run.first le_rfl]; change p ≤ finish p C false i; omega
  by_cases fixed : i < p ∧ i ≠ a
  · obtain ⟨out,block⟩ := h.fixed i fixed.1 fixed.2
    have := fixed.2
    omega
  have line : onLine p a i := ⟨hi,fun lt => by omega⟩
  have ord := (h.block i line).mp right
  have out := h.extra run line (by omega)
  unfold Xcoord Ycoord at ord
  by_contra! bad
  have same := line.2 (by omega)
  exact extras (by omega) (by rwa [same] at out)

end SymFun.HookRibbon.Circular.Tours
