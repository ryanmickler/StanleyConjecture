import StanleyConj.HookRibbonConnectedArcCount
import StanleyConj.HookRibbonConnectedGridPrevious
import StanleyConj.HookRibbonLiftLength

/-!
# Physical scores of a doubled partition

This identifies both physical scores of `Circular.Tours.IntervalBounds`
with equation (9) in GPT Astra 6.3, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 7. We use the
physical X input of each pair as summation index, even when the arc
begins at Y.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours Equiv

variable {p a b s v t : ℕ} {c : Bool} {x f : ℕ → ℕ} {E : Perm ℕ}
  {P S : Finset (LSite p)}

/-- Greedy prefix counts for the prescribed set, using signed
arithmetic for the resulting upper bounds. -/
def gridCounts (P : Finset (LSite p)) (c : Bool) (s n : ℕ) : ℤ :=
  countGE (exits P c) (p+s) n

/-- Prefix counts have increasing differences on every grid,
independently of the existence of a support. -/
theorem grid_prefix (P : Finset (LSite p)) : PrefixCounts (gridCounts P) := by
  intro c i j n m ij nm
  induction m, nm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    unfold gridCounts at *
    rw [countGE_succ,countGE_succ]
    split_ifs <;> omega

/-- A physical index i+1 reads Y at f(i+1), with index zero for a blank. -/
def ReadsPhysical (p : ℕ) (E : Perm ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < p, p - E (p+i) = f (i+1)

/-- The partition of any actual support supplies the physical predecessor map. -/
theorem reads_support (hs : S ∈ supports p a b) :
    ReadsPhysical p (exitPos S) (previous (range (p+1)) (gridBlocks a S)) := by
  intro i hi
  rw [← mate_succ a]
  exact (grid_pred hs (mem_range.mpr (by omega))).unique
    (previous_spec _ (mem_range.mpr (by omega))) (mem_range.mpr (by omega))
    (fun _ _ _ _ => Iff.rfl)

/-- The physical score counts exactly the X indices of internal arcs.
The score ignores all X blanks, including an actual extra input. -/
theorem ReadsPhysical.score (h : ReadsPhysical p E f) (a : ℕ) (c : Bool) (s v : ℕ) :
    physicalScore p a E c s v = (arcIndices f c s (min v p)).card := by
  rw [physicalScore_sum,two_mul,sum_range_add]
  let score := fun z => arcScore c (2*(s+1)+c.toNat) (2*(v+1)+(!c).toNat)
    (Xcoord p z) (Ycoord p (E z))
  have blanks : ∑ i ∈ range p, score i = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    cases c <;> simp only [score,arcScore,Xcoord,Bool.false_eq_true,ite_false,ite_true,
      Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;> split <;> omega
  rw [blanks,zero_add]
  let test := fun i => i+1 ∈ arcIndices f c s (min v p)
  have bij : ((range p).filter test).card = (arcIndices f c s (min v p)).card := by
    apply card_bij (fun i _ => i+1)
    · exact fun _ hi => (mem_filter.mp hi).2
    · exact fun _ _ _ _ e => Nat.succ.inj e
    · intro j hj
      have := mem_Ioc.mp (mem_filter.mp hj).1
      exact ⟨j-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by
        unfold test; rwa [Nat.sub_add_cancel (by omega)]⟩,by omega⟩
  rw [← bij,show ((range p).filter test).card = ∑ i ∈ range p, (if test i then 1 else 0 : ℕ) by
    simp]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hi'' := h _ hi'
  cases c <;> simp only [arcScore,Xcoord,Ycoord,test,arcIndices,mem_filter,mem_Ioc,
    Bool.toNat_true,Bool.toNat_false,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ite_false,ite_true] <;> split_ifs <;> omega

/-- The internal counts are the block deficits on the two types of
tested intervals. -/
theorem ReadsPhysical.blocks (h : ReadsPhysical p E (previous (range (p+1)) x))
    (c : Bool) (_sv : s ≤ v) (vp : v ≤ p) (a : ℕ) :
    physicalScore p a E c s v + count x (tested p c s v) =
      if c then v-s else count x (range (p+1)) := by
  rw [h.score,min_eq_left vp]
  cases c
  · exact count_A (fun _ hi => previous_spec _ hi) vp
  · exact count_B (fun _ hi => previous_spec _ hi) vp

end SymFun.HookRibbon.Circle
