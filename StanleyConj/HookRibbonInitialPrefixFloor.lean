import StanleyConj.HookRibbonInitialPrefixGrid

/-!
# Completing the boundary of a chain height

Codex, `bdd_circular_heights.md` §4, formula (7) and the diagonal
description following (8), at 52e4bc7. We use the edge reached first
along the increasing diagonal, with truncated subtraction for the
distance to the edge.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p i j : ℕ} {f g : ℕ → ℕ} {h z : ℕ → ℕ → ℕ}

/-- A height on a closed square, including the two zero axes.
Only the values through index `p` are constrained. -/
structure HeightGrid (p : ℕ) (h : ℕ → ℕ → ℕ) : Prop where
  /-- The initial source prefix is empty. -/
  left : ∀ j, j ≤ p → h 0 j = 0
  /-- The initial target prefix is empty. -/
  right : ∀ i, i ≤ p → h i 0 = 0
  /-- Increasing the source prefix does not decrease height. -/
  fst : ∀ i j, i < p → j ≤ p → h i j ≤ h (i+1) j
  /-- Increasing the target prefix does not decrease height. -/
  snd : ∀ i j, i ≤ p → j < p → h i j ≤ h i (j+1)
  /-- The diagonal increments are at most one. -/
  diag : ∀ i j, i < p → j < p → h (i+1) (j+1) ≤ h i j + 1

/-- The height of any support is a height grid. -/
theorem blockHeight_grid (t : Bool) (S : Finset (NCoord p)) :
    HeightGrid p (blockHeight t S) where
  left j _ := Nat.eq_zero_of_le_zero ((blockHeight_le_min t S 0 j).trans (min_le_left _ _))
  right i _ := Nat.eq_zero_of_le_zero ((blockHeight_le_min t S i 0).trans (min_le_right _ _))
  fst _ _ _ _ := blockHeight_mono _ _ (Nat.le_succ _) le_rfl
  snd _ _ _ _ := blockHeight_mono _ _ le_rfl (Nat.le_succ _)
  diag _ _ _ _ := blockHeight_diag _ _ _ _

/-- Pointwise maxima preserve all grid inequalities. -/
theorem HeightGrid.sup (hh : HeightGrid p h) (hz : HeightGrid p z) :
    HeightGrid p (fun i j => max (h i j) (z i j)) where
  left j hj := by simp [hh.left j hj,hz.left j hj]
  right i hi := by simp [hh.right i hi,hz.right i hi]
  fst i j hi hj := max_le_max (hh.fst _ _ hi hj) (hz.fst _ _ hi hj)
  snd i j hi hj := max_le_max (hh.snd _ _ hi hj) (hz.snd _ _ hi hj)
  diag i j hi hj := by
    have := hh.diag _ _ hi hj
    have := hz.diag _ _ hi hj
    omega

/-- A boundary path starts at zero with steps zero or one. -/
structure PrefixPath (p : ℕ) (f : ℕ → ℕ) : Prop where
  /-- The empty prefix. -/
  zero : f 0 = 0
  /-- The two allowed step sizes. -/
  step : ∀ k, k < p → f k ≤ f (k+1) ∧ f (k+1) ≤ f k + 1

/-- A path cannot rise above its index. -/
theorem PrefixPath.le (hf : PrefixPath p f) (hi : i ≤ p) : f i ≤ i := by
  induction i with
  | zero => exact hf.zero.le
  | succ k ih => exact (hf.step k hi).2.trans (Nat.succ_le_succ (ih (by omega)))

/-- The boundary perpendicular to the target direction is a path. -/
theorem HeightGrid.source (hh : HeightGrid p h) : PrefixPath p (fun i => h i p) := by
  refine ⟨hh.left _ le_rfl,fun k hk => ⟨hh.fst _ _ hk le_rfl,?_⟩⟩
  cases p with
  | zero => omega
  | succ p => exact (hh.diag k p hk (Nat.lt_succ_self _)).trans (Nat.succ_le_succ (hh.snd k p hk.le (Nat.lt_succ_self _)))

/-- The other boundary is also a path. -/
theorem HeightGrid.target (hh : HeightGrid p h) : PrefixPath p (h p) := by
  refine ⟨hh.right _ le_rfl,fun k hk => ⟨hh.snd _ _ le_rfl hk,?_⟩⟩
  cases p with
  | zero => omega
  | succ p => exact (hh.diag p k (Nat.lt_succ_self _) hk).trans (Nat.succ_le_succ (hh.fst p k (Nat.lt_succ_self _) hk.le))

/-- The floor for two prescribed boundary paths, computed along the
diagonal through the site. The first path gives the values at (i,p). -/
def prefixFloor (p : ℕ) (f g : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i ≤ j then f (i+(p-j)) - (p-j) else g (j+(p-i)) - (p-i)

/-- On the other side of the diagonal the two paths exchange roles.
Agreement at the corner ensures the same formula on the diagonal. -/
theorem prefixFloor_swap (hc : f p = g p) (hi : i ≤ p) :
    prefixFloor p f g i j = prefixFloor p g f j i := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [prefixFloor,hij.le,hij.not_ge]
  · simp [prefixFloor,Nat.add_sub_of_le hi,hc]
  · simp [prefixFloor,hij.le,hij.not_ge]

/-- Increasing the source index either advances one path or
shortens the distance to the other path by one. -/
theorem prefixFloor_fst (hf : PrefixPath p f) (hg : PrefixPath p g)
    (hc : f p = g p) (hi : i < p) (hj : j ≤ p) :
    prefixFloor p f g i j ≤ prefixFloor p f g (i+1) j := by
  by_cases hlt : i < j
  · simp only [prefixFloor, hlt.le, show i+1 ≤ j from hlt]
    have he : i+1+(p-j) = i+(p-j)+1 := by omega
    rw [he]
    exact Nat.sub_le_sub_right (hf.step _ (by omega : i+(p-j) < p)).1 _
  · rw [prefixFloor_swap hc hi.le, prefixFloor_swap hc hi]
    simp only [prefixFloor, show j ≤ i by omega, show j ≤ i+1 by omega]
    have he : j+(p-i) = j+(p-(i+1))+1 := by omega
    rw [he]
    have := (hg.step _ (by omega : j+(p-(i+1)) < p)).2
    have aux : ∀ a b c d : ℕ, a ≤ b+1 → c = d+1 → a-c ≤ b-d := by intros; omega
    exact aux _ _ _ _ this (by omega)

/-- A positive floor rises by one along the diagonal. This is the
extra property needed for the recurrence with an inserted floor. -/
theorem prefixFloor_diag (f g : ℕ → ℕ) (hi : i < p) (hj : j < p) :
    prefixFloor p f g i j = prefixFloor p f g (i+1) (j+1) - 1 := by
  simp only [prefixFloor, Nat.add_le_add_iff_right]
  split
  · rw [show i+1+(p-(j+1)) = i+(p-j) by omega]
    omega
  · rw [show j+1+(p-(i+1)) = j+(p-i) by omega]
    omega

/-- The diagonal formula defines a height with the prescribed edges. -/
theorem prefixFloor_grid (hf : PrefixPath p f) (hg : PrefixPath p g)
    (hc : f p = g p) : HeightGrid p (prefixFloor p f g) where
  left j hj := by
    simp [prefixFloor, Nat.sub_eq_zero_of_le (hf.le (Nat.sub_le p j))]
  right i hi := by
    rw [prefixFloor_swap hc hi]
    simp [prefixFloor, Nat.sub_eq_zero_of_le (hg.le (Nat.sub_le p i))]
  fst _ _ hi hj := prefixFloor_fst hf hg hc hi hj
  snd i j hi hj := by
    rw [prefixFloor_swap hc hi,prefixFloor_swap (j := j+1) hc hi]
    exact prefixFloor_fst hg hf hc.symm hj hi
  diag i j hi hj := by
    have := prefixFloor_diag f g hi hj
    omega

/-- On the source edge the distance to the boundary is zero. -/
theorem prefixFloor_source (f g : ℕ → ℕ) (hi : i ≤ p) : prefixFloor p f g i p = f i := by
  simp [prefixFloor,hi]

/-- The target edge gives the second path, including the common corner. -/
theorem prefixFloor_target (hc : f p = g p) (hi : i ≤ p) : prefixFloor p f g p i = g i := by
  rw [prefixFloor_swap hc le_rfl, prefixFloor_source _ _ hi]

end SymFun.HookRibbon.Circular
