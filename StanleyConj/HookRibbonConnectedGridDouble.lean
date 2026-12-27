import StanleyConj.HookRibbonConnectedDouble
import StanleyConj.HookRibbonToursPlanar
import StanleyConj.HookRibbonConnectedLabels

/-!
# The doubled matching of a largest support

We use the cut before X₀ from GPT Astra 6.3, *A Boolean interval
partition of the residual circular complex*, unpublished
`residual_tour.md` at `2253b1a`, §1, Lemma 1 and §2, Lemma 2. The same
cut in ordinary ranks rotates the last extra X of
`bdd_circular_intervals.md` at `52e4bc7`, §6, Proposition 7, to the
front. At full first rank there is no spare blank. We add the pair X₀ Y₀
in that case.
-/

namespace SymFun.HookRibbon.Circle

open Finset Circular Circular.Tours

variable {p a b i j : ℕ} {S T : Finset (LSite p)}

/-- The joined input for point i, using the first nonfixed blank for 0
when it exists. Positive indices start at 1. -/
def gridInput (p a i : ℕ) := if i = 0 then a else p+(i-1)

/-- The Y index matched to Xᵢ on the extended circle. Physical outputs
are reversed. Any blank output represents Y₀. -/
def mate (a : ℕ) (S : Finset (LSite p)) (i : ℕ) :=
  if i = 0 ∧ p ≤ a then 0 else p - exitPos S (gridInput p a i)

/-- The partition of the circle 0 through p read from a grid. -/
noncomputable def gridBlocks (a : ℕ) (S : Finset (LSite p)) :=
  blockName (range (p+1)) (mate a S)

/-- A positive input uses its physical path, with reversed exit index. -/
theorem mate_succ (a : ℕ) (S : Finset (LSite p)) (i : ℕ) :
    mate a S (i+1) = p - exitPos S (p+i) := by simp [mate,gridInput]

/-- Every mate lies on the circle. -/
theorem mate_mem (a : ℕ) (S : Finset (LSite p)) (i : ℕ) :
    mate a S i ∈ range (p+1) := by
  rw [mem_range]
  unfold mate
  split <;> omega

/-- At an actual nonfixed path the doubled coordinates are exactly
the two extended coordinates of the tour and ridge tests. -/
theorem grid_coords (S : Finset (LSite p)) (hi : i ∈ range (p+1))
    (real : ¬ (i = 0 ∧ p ≤ a)) :
    onLine p a (gridInput p a i) ∧
    Xcoord p (gridInput p a i) = 2*i ∧
    Ycoord p (exitPos S (gridInput p a i)) = 2*mate a S i+1 := by
  rw [mate,ite_eq_right real]
  rw [mem_range] at hi
  unfold onLine Xcoord Ycoord gridInput
  split <;> exact ⟨⟨by omega,by omega⟩,by omega,rfl⟩

/-- At full first rank no physical X can exit to a blank. -/
theorem mate_pos (hs : S ∈ supports p a b) (ha : p ≤ a)
    (hi : i ∈ range (p+1)) (pos : i ≠ 0) : 0 < mate a S i := by
  cases i with
  | zero => contradiction
  | succ i =>
    rw [mate_succ]
    rw [mem_range] at hi
    have bd : exitPos S (p+i) < 2*p := pos_lt _ _ le_rfl (by omega)
    have := exitPos_extra_general hs (i := i) (by omega)
    omega

/-- Noncrossing and injectivity for the extended grid matching. The
virtual zero pair at full rank is disjoint from every physical pair. -/
theorem grid_double (hs : S ∈ supports p a b) : Double (range (p+1)) (mate a S) := by
  have arcs (i j : ℕ) (hi : i ∈ range (p+1)) (hj : j ∈ range (p+1)) (ne : i ≠ j) :
      mate a S i ≠ mate a S j ∧ uncrossed (2*i) (2*mate a S i+1) (2*j) (2*mate a S j+1) := by
    by_cases h : i = 0 ∧ p ≤ a
    · obtain ⟨rfl,ha⟩ := h
      have := mate_pos hs ha hj ne.symm
      rw [show mate a S 0 = 0 by simp [mate,ha]]
      unfold uncrossed insideArc
      omega
    by_cases g : j = 0 ∧ p ≤ a
    · obtain ⟨rfl,ha⟩ := g
      have := mate_pos hs ha hi ne
      rw [show mate a S 0 = 0 by simp [mate,ha]]
      unfold uncrossed insideArc
      omega
    obtain ⟨li,xi,yi⟩ := grid_coords S hi h
    obtain ⟨lj,xj,yj⟩ := grid_coords S hj g
    have diff : gridInput p a i ≠ gridInput p a j := by
      intro e
      rw [e] at xi
      omega
    have yn := y_ne hs li lj diff
    have u := extended_uncrossed hs li lj diff
    rw [xi,yi,xj,yj] at u
    exact ⟨by omega,u⟩
  refine ⟨fun _ _ => mate_mem _ _ _,fun i hi j hj h =>
    Classical.byContradiction (fun e => (arcs _ _ hi hj e).1 h),?_⟩
  intro i j hi hj
  by_cases e : i = j
  · subst j
    omega
  obtain ⟨ne,u⟩ := arcs _ _ hi hj e
  unfold uncrossed insideArc at u
  omega

/-- The partition read from the grid is noncrossing. -/
theorem grid_nc (hs : S ∈ supports p a b) : NC (range (p+1)) (gridBlocks a S) :=
  (grid_double hs).nc

/-- **The circle correspondence on actual supports.** A physical Xᵢ
or the extra X₀ is matched to the Y of its cyclic predecessor. -/
theorem grid_pred (hs : S ∈ supports p a b) (hi : i ∈ range (p+1)) :
    Predecessor (range (p+1)) (gridBlocks a S) i (mate a S i) :=
  (grid_double hs).pred hi

/-- The label determines the circle partition, and equality up to
renaming of blocks is enough to recover the label as an ordered list. -/
theorem grid_same_iff (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) :
    Same (range (p+1)) (gridBlocks a S) (gridBlocks a T) ↔ label S = label T := by
  rw [← exitPos_eq_iff_label_general hs ht]
  constructor
  · intro eq
    ext i
    by_cases hi : 2*p ≤ i
    · rw [exitPos_fixed _ hi,exitPos_fixed _ hi]
    by_cases fixed : i < p ∧ i ≠ a
    · rw [fixed_blank_exits_general hs fixed.1 fixed.2,fixed_blank_exits_general ht fixed.1 fixed.2]
    let k := i+1-p
    have hk : k ∈ range (p+1) := mem_range.mpr (by unfold k; omega)
    have real : ¬ (k = 0 ∧ p ≤ a) := by unfold k; omega
    have e : gridInput p a k = i := by unfold gridInput k; split <;> omega
    have me := (grid_pred hs hk).unique (grid_pred ht hk) hk eq
    obtain ⟨li,_,ys⟩ := grid_coords S hk real
    have yt := (grid_coords T hk real).2.2
    rw [e] at li ys yt
    have := output_onLine hs li
    have := output_onLine ht li
    unfold Ycoord at ys yt
    omega
  · intro h
    have eq : mate a S = mate a T := by funext i; simp only [mate,h]
    unfold gridBlocks
    rw [eq]
    exact fun _ _ _ _ => Iff.rfl

end SymFun.HookRibbon.Circle
