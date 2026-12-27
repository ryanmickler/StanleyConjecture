import StanleyConj.HookRibbonLiftPredecessors
import StanleyConj.HookRibbonConnectedGridRank
import StanleyConj.HookRibbonLift

/-!
# Turning three cyclic cuts into six alternating ends

In the doubling in GPT Astra 6.3, *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 7, Y
indices run backwards along the physical outputs. We place the extra X and Y first, as in
*A Boolean interval partition of the residual circular complex*, `residual_tour.md` at
`786eebf`, §2, Lemma 2. The unresolved matching joins each X cut to the Y preceding the
previous cut. This gives the three diameters of §5 of the interval note, even when the six
ends include a paired extra in one resolution.
-/

namespace SymFun.HookRibbon.Circle

open Finset Equiv Circular Circular.Tours

variable {p a b i j k : ℕ} {S T : Finset (LSite p)} {U : Finset ℕ} {x y : ℕ → ℕ}

/-- At full first rank there is only the discrete partition. In a
change of label all circle inputs, including 0, are therefore actual. -/
theorem rank_lt_of_label_ne (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (diff : label S ≠ label T) : a < p := by
  by_contra! ge
  have inj {R : Finset (LSite p)} (hr : R ∈ supports p a b) :
      Set.InjOn (gridBlocks a R) (range (p+1)) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    rw [card_range]
    exact (Nat.succ_le_succ ge).trans_eq (grid_count hr).symm
  apply diff
  apply (grid_same_iff hs ht).mp
  intro i j hi hj
  exact ⟨fun e => congrArg _ (inj hs hi hj e),fun e => congrArg _ (inj ht hi hj e)⟩

/-- The joined output representing Yᵢ when the extra pair is real. -/
def gridOutput (p a i : ℕ) := if i = 0 then p+a else p-i

/-- A joined output in the extended line has its original Y coordinate. -/
theorem gridOutput_coord (a : ℕ) (hi : i ∈ range (p+1)) :
    Ycoord p (gridOutput p a i) = 2*i+1 := by
  rw [mem_range] at hi
  unfold Ycoord gridOutput
  split <;> omega

/-- Convert the circle matching back to joined exits at all actual
inputs. A zero mate gives the unique possible extra blank. -/
theorem exitPos_mate (hs : S ∈ supports p a b) (ha : a < p) (hi : i ∈ range (p+1)) :
    exitPos S (gridInput p a i) = gridOutput p a (mate a S i) := by
  have := output_onLine hs (grid_coords S hi (by omega : ¬ (i = 0 ∧ p ≤ a))).1
  rw [mate,ite_eq_right (by omega)]
  unfold gridOutput
  split <;> omega

/-- A single transposition restores the common triple of outputs
from each of the three possible resolutions. -/
theorem restore_triple {D : Perm ℕ} {u v w : ℕ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (vals : (D i = w ∧ D j = v ∧ D k = u) ∨
      (D i = u ∧ D j = w ∧ D k = v) ∨ (D i = v ∧ D j = u ∧ D k = w)) :
    ∃ E, IsResolution E D i j k ∧ E i = u ∧ E j = v ∧ E k = w := by
  have undo (s t : ℕ) : D = (swap s t).trans ((swap s t).trans D) := by
    ext z
    simp
  rcases vals with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · refine ⟨_,Or.inr (Or.inl (undo i k)),?_⟩
    simp only [trans_apply,swap_apply_left,swap_apply_right,
      swap_apply_of_ne_of_ne ij.symm jk,a,b,c,and_self]
  · refine ⟨_,Or.inr (Or.inr (undo j k)),?_⟩
    simp only [trans_apply,swap_apply_left,swap_apply_right,
      swap_apply_of_ne_of_ne ij ik,a,b,c,and_self]
  · refine ⟨_,Or.inl (undo i j),?_⟩
    simp only [trans_apply,swap_apply_left,swap_apply_right,
      swap_apply_of_ne_of_ne ik.symm jk.symm,a,b,c,and_self]

/-- Starting with either grid on the line, undo its resolution. The
three new partners depend only on U and the three common cuts. -/
theorem restore_grid (hs : S ∈ supports p a b) (ha : a < p)
    (same : Same (range (p+1)) (gridBlocks a S) x)
    (sub : U ⊆ range (p+1)) (cl : Closed (range (p+1)) U x) (two : count x U = 2)
    (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) (ij : i < j) (jk : j < k)
    (inc : cuts U x ⊆ {i,j,k}) :
    ∃ E, IsResolution E (exitPos S) (gridInput p a i) (gridInput p a j) (gridInput p a k) ∧
      E (gridInput p a i) = gridOutput p a (back U k) ∧
      E (gridInput p a j) = gridOutput p a (back U i) ∧
      E (gridInput p a k) = gridOutput p a (back U j) := by
  have ne {s t : ℕ} (lt : s < t) : gridInput p a s ≠ gridInput p a t := by
    unfold gridInput
    split <;> split <;> omega
  refine restore_triple (ne ij) (ne (ij.trans jk)) (ne jk) ?_
  rw [exitPos_mate hs ha (sub hi),exitPos_mate hs ha (sub hj),exitPos_mate hs ha (sub hk)]
  have vals := pred_triples sub cl two ((grid_nc hs).rename same)
    (fun _ h => (grid_pred hs h).rename h same) (grid_double hs).inj hi hj hk ij jk inc
  rcases vals with ⟨s,t,u⟩ | ⟨s,t,u⟩ | ⟨s,t,u⟩ <;> simp [s,t,u]

/-- Between successive X cuts lies the Y belonging to the preceding
point of the latter cut. The predecessor of the first cut may occur
on either side of the chosen linear order. -/
theorem diameter_order {E : Perm ℕ} (ha : a < p) (sub : U ⊆ range (p+1))
    (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) (ij : i < j) (jk : j < k)
    (ei : E (gridInput p a i) = gridOutput p a (back U k))
    (ej : E (gridInput p a j) = gridOutput p a (back U i))
    (ek : E (gridInput p a k) = gridOutput p a (back U j)) :
    SixEnds p E (gridInput p a i) (gridInput p a j) (gridInput p a k) := by
  have coord {t : ℕ} (ht : t ∈ U) : Xcoord p (gridInput p a t) = 2*t := by
    have := mem_range.mp (sub ht)
    unfold Xcoord gridInput
    split <;> omega
  unfold SixEnds
  dsimp only
  rw [ei,ej,ek,coord hi,coord hj,coord hk,gridOutput_coord a (sub (back_mem hi)),
    gridOutput_coord a (sub (back_mem hj)),gridOutput_coord a (sub (back_mem hk))]
  obtain ⟨_,a₁⟩ := back_order hi hk
  obtain ⟨b₁,b₂⟩ := back_order hj hi
  obtain ⟨c₁,c₂⟩ := back_order hk hj
  omega

end SymFun.HookRibbon.Circle
