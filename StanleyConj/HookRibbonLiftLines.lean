import StanleyConj.HookRibbonLiftDiameters
import StanleyConj.HookRibbonConnectedGridRidges

/-!
# Lifting every circle line to a common ridge

This proves the line-to-exchange direction of translation 2 in
`shelling.md` at `787214f`, §2, for two available labels on a line. The
single-side result uses the resolutions in *Interval bounds and changes
of matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, Theorem 2, §5, and GPT Astra
6.3, *A Boolean interval partition of the residual circular complex*,
unpublished `residual_tour.md` at `786eebf`, §4, Lemma 5. The other grid
plays no role.
-/

namespace SymFun.HookRibbon.Circle

open Finset Equiv Circular Circular.Tours

variable {p a b i j k : ℕ} {S T : Finset (LSite p)} {U : Finset ℕ} {x y : ℕ → ℕ}

/-- Except at a common cut, both grids have the same exit. Off U the
block is unchanged, and within U both use the previous point of U. -/
theorem Line.exits_off (line : Line (range (p+1)) U x y)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (ha : a < p)
    (sx : Same (range (p+1)) (gridBlocks a S) x) (ty : Same (range (p+1)) (gridBlocks a T) y)
    (cuts3 : cuts U x ∪ cuts U y = {i,j,k}) {z : ℕ}
    (zi : z ≠ gridInput p a i) (zj : z ≠ gridInput p a j) (zk : z ≠ gridInput p a k) :
    exitPos S z = exitPos T z := by
  by_cases out : 2*p ≤ z
  · rw [exitPos_fixed _ out,exitPos_fixed _ out]
  by_cases fixed : z < p ∧ z ≠ a
  · rw [fixed_blank_exits_general hs fixed.1 fixed.2,fixed_blank_exits_general ht fixed.1 fixed.2]
  let t := z+1-p
  have ht' : t ∈ range (p+1) := mem_range.mpr (by unfold t; omega)
  have e : gridInput p a t = z := by unfold gridInput t; split <;> omega
  rw [← e,exitPos_mate hs ha ht',exitPos_mate ht ha ht']
  congr 1
  have s := (grid_pred hs ht').rename ht' sx
  have u := (grid_pred ht ht').rename ht' ty
  by_cases inside : t ∈ U
  · have no : t ∉ cuts U x ∪ cuts U y := by
      rw [cuts3,mem_insert,mem_insert,mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact zi e.symm
      · exact zj e.symm
      · exact zk e.symm
    exact (s.eq_back inside line.1.sub line.1.first (fun h => no (mem_union_left _ h))).trans
      (u.eq_back inside line.1.sub line.1.second (fun h => no (mem_union_right _ h))).symm
  exact line.1.toSameOff.pred_eq ht' inside s u

/-- **The circle line gives one crossing diagram.** For two different
available labels on a line the three common cuts give real inputs of
the extended word. The two joined permutations are resolutions of
the same three diameters, with all other partners unchanged. -/
theorem GridLine.sixEnds (line : GridLine a S T)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (diff : label S ≠ label T) :
    ∃ E i j k, onLine p a i ∧ onLine p a j ∧ onLine p a k ∧ SixEnds p E i j k ∧
      IsResolution E (exitPos S) i j k ∧ IsResolution E (exitPos T) i j k := by
  obtain ⟨x,y,U,sx,ty,h⟩ := line
  obtain ⟨i,j,k,ij,jk,hi,hj,hk,e⟩ := h.sorted
  have ha := rank_lt_of_label_ne hs ht diff
  have sub := h.1.sub
  obtain ⟨E,s,ei,ej,ek⟩ := restore_grid hs ha sx sub h.1.first h.1.two hi hj hk ij jk
    (e ▸ (show cuts U x ⊆ cuts U x ∪ cuts U y from subset_union_left))
  obtain ⟨F,t,fi,fj,fk⟩ := restore_grid ht ha ty sub h.1.second h.1.other hi hj hk ij jk
    (e ▸ (show cuts U y ⊆ cuts U x ∪ cuts U y from subset_union_right))
  have eq : E = F := by
    ext z
    by_cases zi : z = gridInput p a i
    · rw [zi,ei,fi]
    by_cases zj : z = gridInput p a j
    · rw [zj,ej,fj]
    by_cases zk : z = gridInput p a k
    · rw [zk,ek,fk]
    rw [← s.rest zi zj zk,← t.rest zi zj zk,h.exits_off hs ht ha sx ty e zi zj zk]
  subst F
  have real {z : ℕ} (hz : z ∈ U) : onLine p a (gridInput p a z) :=
    (grid_coords S (sub hz) (by omega : ¬ (z = 0 ∧ p ≤ a))).1
  exact ⟨E,_,_,_,real hi,real hj,real hk,diameter_order ha sub hi hj hk ij jk ei ej ek,s,t⟩

/-- **Every available line lifts over every prescription.** In all
ranks, two distinct labels represented over P on one circle line
admit representatives over P differing by a single site exchange.
The construction includes fixed-label paths to the chosen witnesses. -/
theorem liftsLines_holds (a b : ℕ) (P : Finset (LSite p)) : LiftsLines a b P := by
  intro S T hs ht ps pt diff line
  obtain ⟨E,i,j,k,hi,hj,hk,h,s,t⟩ := line.sixEnds hs ht diff
  obtain ⟨X,hx,Y,hy,x,y,px,py,_,size,_⟩ := h.lift_paths hi hj hk hs ht ps pt diff s t
  exact ⟨X,Y,hx,hy,px,py,x,y,size⟩

end SymFun.HookRibbon.Circle
