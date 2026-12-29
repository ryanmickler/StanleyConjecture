import StanleyConj.HiveCorner

/-!
# A cut or a strict variation on a small flat pattern

We prove a finite alternative on the incidence nodes. A free edge
permits a unit transfer either way. At a marked pair, a negative to
positive transfer is allowed. If every pair also permits the reverse
transfer, summing the witnesses increases every marked slack. Otherwise
the nodes reachable from a separated positive endpoint define a cut.
-/

noncomputable section
open TriGrid Finset
open scoped Classical
namespace Hive.Grid

variable {n : ℕ} {f : Vtx → ℚ} {p : Vtx} {t : Fin 3}

/-- Compatible balances with nonnegative marked slacks. -/
def Good (y : Node n f → ℚ) : Prop :=
  Compatible y ∧ ∀ p t (ht : Mark n f p t), 0 ≤ y (plus ht)

/-- The zero balance is allowed. -/
theorem good_zero : Good (0 : Node n f → ℚ) := by
  refine ⟨?_,by simp⟩
  constructor <;> intros <;> simp

/-- Allowed balances are closed under addition. -/
theorem Good.add {y z : Node n f → ℚ} (hy : Good y) (hz : Good z) : Good (y+z) := by
  refine ⟨⟨fun p hp => by simp [hy.1.up, hz.1.up], fun q hq => by simp [hy.1.down,hz.1.down],
    fun p t ht => ?_⟩,fun p t ht => add_nonneg (hy.2 p t ht) (hz.2 p t ht)⟩
  simp only [Pi.add_apply]
  linarith [hy.1.pair p t ht, hz.1.pair p t ht]

/-- Unit difference of nodes. -/
def diff (a b : Node n f) : Node n f → ℚ := Pi.single a 1 - Pi.single b 1

/-- The two directions of a pair differ. -/
theorem next_ne_prev (t : Fin 3) : t + 1 ≠ t + 2 := by revert t; decide

/-- One unit of slack at a single marked pair is an allowed balance. -/
theorem good_diff (ht : Mark n f p t) : Good (diff (plus ht) (minus ht)) := by
  refine ⟨⟨fun _ _ => by simp [diff,plus,minus],
    fun _ _ => by simp [diff,plus,minus], ?_⟩,?_⟩
  all_goals
    intro w s hs
    by_cases hw : w = p
    · subst w
      by_cases he : s = t
      · subst s; simp [diff,plus,minus,(next_ne_prev t).symm]
      · simp [diff,plus,minus,he]
    · simp [diff,plus,minus,hw]

/-- The incidence map restricted to the retained interior edges. -/
def incidence (n : ℕ) (f : Vtx → ℚ) := (matrix n f).comp (extend n f)

/-- A transfer from `a` to `b` is realizable up to an allowed balance. -/
def Reach (a b : Node n f) : Prop :=
  ∃ (z : Free n f → ℚ) (y : Node n f → ℚ), Good y ∧ incidence n f z = y + diff a b

/-- A node reaches itself. -/
theorem reach_refl (a : Node n f) : Reach a a :=
  ⟨0,0,good_zero,by simp [diff]⟩

/-- Consecutive transfers compose because the intermediate coordinate cancels. -/
theorem Reach.trans {a b c : Node n f} (h : Reach a b) (h' : Reach b c) : Reach a c := by
  obtain ⟨x,y,hy,he⟩ := h
  obtain ⟨z,w,hw,he'⟩ := h'
  refine ⟨x+z,y+w,hy.add hw,?_⟩
  rw [map_add,he,he']
  unfold diff
  abel

/-- The transfer from the negative to the positive endpoint of a marked
pair is absorbed by a positive unit of slack. -/
theorem reach_back (ht : Mark n f p t) : Reach (minus ht) (plus ht) := by
  refine ⟨0,_,good_diff ht,?_⟩
  rw [map_zero]; unfold diff; abel

/-- A retained interior edge allows transfers in both directions. -/
theorem reach_edge (hf : SmallFlatspaces n f) {d : Fin 3}
    (hp : Up n p) (hq : Down n (across p d)) (hd : ¬ Mark n f p d)
    {a b : Node n f} (ha : Pos p d a) (hb : Neg (across p d) d b) :
    Reach a b ∧ Reach b a := by
  obtain ⟨u,v,hu,hv,h⟩ := column hf ⟨(p,d),hp,hq,hd⟩
  have ea : a = u := (pos_unique hf hp hd).unique ha hu
  have eb : b = v := (neg_unique hf hq (by simpa using hd :
    ¬ Mark n f (adj (across p d) d) d)).unique hb hv
  subst u; subst v
  let z : Free n f → ℚ := Pi.single ⟨(p,d),hp,hq,hd⟩ 1
  have he : incidence n f z = diff a b := h 1
  exact ⟨⟨z,0,good_zero,by rw [zero_add, he]⟩,
    ⟨-z,0,good_zero,by rw [map_neg,zero_add,he]; unfold diff; abel⟩⟩

/-- If every marked pair permits the reverse transfer, the incidence
image contains compatible balances at least one on all positive nodes. -/
theorem simultaneous (h : ∀ p t (ht : Mark n f p t), Reach (plus ht) (minus ht)) :
    ∃ z, Good (incidence n f z) ∧
      ∀ p t (ht : Mark n f p t), 1 ≤ incidence n f z (plus ht) := by
  suffices ∀ S : Finset (Node n f), ∃ z, Good (incidence n f z) ∧
      ∀ p t (ht : Mark n f p t), plus ht ∈ S → 1 ≤ incidence n f z (plus ht) by
    obtain ⟨z,hz,he⟩ := this univ
    exact ⟨z,hz,fun p t ht => he p t ht (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by rw [map_zero]; exact good_zero, by simp⟩
  | @insert v S _ ih =>
    obtain ⟨z,hz,he⟩ := ih
    by_cases hv : ∃ p t, ∃ ht : Mark n f p t, v = plus ht
    · obtain ⟨p,t,ht,rfl⟩ := hv
      obtain ⟨x,y,hy,hx⟩ := h p t ht
      refine ⟨x+z, by rw [map_add,hx]; exact (hy.add (good_diff ht)).add hz,?_⟩
      intro w i hi hm
      rw [map_add,hx,Pi.add_apply]
      rcases mem_insert.mp hm with eq | mem
      · rw [eq,Pi.add_apply]
        have hd : diff (plus ht) (minus ht) (plus ht) = 1 := by
          simp [diff,plus,minus]
        rw [hd]
        linarith [hy.2 p t ht,hz.2 p t ht]
      · exact le_add_of_nonneg_of_le ((hy.add (good_diff ht)).2 w i hi) (he w i hi mem)
    · refine ⟨z,hz,fun p t ht hm => he p t ht ?_⟩
      exact (mem_insert.mp hm).resolve_left (fun e => hv ⟨p,t,ht,e.symm⟩)

/-- A cut is constant across retained edges, closed under negative to
positive transfers and separates at least one marked pair. -/
structure Cut (n : ℕ) (f : Vtx → ℚ) where
  side : Node n f → Prop
  edge : ∀ p d, Up n p → Down n (across p d) → ¬Mark n f p d →
    ∀ a b, Pos p d a → Neg (across p d) d b → (side a ↔ side b)
  closed : ∀ p t (ht : Mark n f p t), side (minus ht) → side (plus ht)
  separates : ∃ p t, ∃ ht : Mark n f p t, side (plus ht) ∧ ¬ side (minus ht)

/-- Either there is a zero-boundary variation whose slack is at least
one on every flat rhombus, or the incidence equations admit a cut. -/
theorem variation_or_cut (hf : SmallFlatspaces n f) :
    (∃ g : Vtx → ℚ, (∀ v, v ∉ TriGrid.Inner n → g v = 0) ∧
      ∀ p k, Flat n f p k → 1 ≤ slack g p k) ∨ Nonempty (Cut n f) := by
  by_cases h : ∀ p t (ht : Mark n f p t), Reach (plus ht) (minus ht)
  · obtain ⟨z,hz,he⟩ := simultaneous h
    obtain ⟨g,hg,_,hs⟩ := reconstruct hf z hz.1
    exact Or.inl ⟨g,hg,on_flat (P := fun r => 1 ≤ r) (fun p t ht =>
      by rw [hs p t ht]; exact he p t ht)⟩
  · push Not at h
    obtain ⟨p,t,ht,hno⟩ := h
    refine Or.inr ⟨⟨Reach (plus ht),?_,fun _ _ hs h => h.trans (reach_back hs),
      p,t,ht,reach_refl _,hno⟩⟩
    intro w d hw hq hd a b ha hb
    have hr := reach_edge hf hw hq hd ha hb
    exact ⟨fun h => h.trans hr.1,fun h => h.trans hr.2⟩

end Hive.Grid
