import StanleyConj.HookRibbonInitialPrefixFloor

/-!
# Inserting a floor in the height recurrence

Codex, `bdd_circular_heights.md` §4, formulas (6) and (8), at 52e4bc7.
The local rule distinguishes permitted sites (unit diagonal increases)
from required sites (strict increases above both neighbours and the
floor). The rule determines the whole grid.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {p : ℕ} {h z : ℕ → ℕ → ℕ} {S : Finset (NCoord p)} {t : Bool}

/-- A site is permitted at a unit diagonal increase. -/
def permittedSite (h : ℕ → ℕ → ℕ) (i j : ℕ) : Prop :=
  h (i+1) (j+1) = h i j + 1

/-- A site is required if neither neighbour nor the floor explains its height. -/
def requiredSite (h z : ℕ → ℕ → ℕ) (i j : ℕ) : Prop :=
  max (max (h i (j+1)) (h (i+1) j)) (z (i+1) (j+1)) < h (i+1) (j+1)

/-- The interval test in one block. -/
def BlockFits (t : Bool) (S : Finset (NCoord p)) (h z : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y : Fin p, (requiredSite h z x.val y.val → lineEntry true t x y ∈ S) ∧
    (lineEntry true t x y ∈ S → permittedSite h x.val y.val)

/-- With a floor that rises whenever positive, the actual support
satisfies both interval tests for its completed height. -/
theorem blockFits_max (t : Bool) (S : Finset (NCoord p))
    (hd : ∀ i j, i < p → j < p → z i j = z (i+1) (j+1) - 1) :
    BlockFits t S (fun i j => max (blockHeight t S i j) (z i j)) z := by
  intro x y
  constructor
  · intro hr
    by_contra hn
    simp only [requiredSite,blockHeight_of_notMem hn] at hr
    omega
  · intro hm
    simp only [permittedSite,blockHeight_of_mem hm]
    have := hd _ _ x.isLt y.isLt
    omega

/-- The local tests determine the completed height uniquely. This
direction uses the diagonal rule at occupied sites and monotonicity
of the floor at absent sites. -/
theorem BlockFits.eq (hf : BlockFits t S h z) (hh : HeightGrid p h)
    (hgZ : HeightGrid p z) (hd : ∀ i j, i < p → j < p → z i j = z (i+1) (j+1) - 1)
    (hz : ∀ i j, i ≤ p → j ≤ p → z i j ≤ h i j)
    (i j : ℕ) (hi : i ≤ p) (hj : j ≤ p) :
    h i j = max (blockHeight t S i j) (z i j) := by
  have hg := blockHeight_grid t S
  have hb := hz i j hi hj
  induction i generalizing j with
  | zero =>
    rw [hh.left j hj,hg.left j hj]
    rw [hh.left j hj] at hb
    omega
  | succ i ih =>
    induction j with
    | zero =>
      rw [hh.right _ hi,hg.right _ hi]
      rw [hh.right _ hi] at hb
      omega
    | succ j jh =>
      let x : Fin p := ⟨i,hi⟩
      let y : Fin p := ⟨j,hj⟩
      have hi' : i ≤ p := by omega
      have hj' : j ≤ p := by omega
      have hv := ih (j+1) hi' hj (hz _ _ hi' hj)
      have hw := jh hj' (hz _ _ hi hj')
      have hdiag := ih j hi' hj' (hz _ _ hi' hj')
      have h₁ := hh.fst i (j+1) hi hj
      have h₂ := hh.snd (i+1) j hi hj
      by_cases hm : lineEntry true t x y ∈ S
      · have hp : h (i+1) (j+1) = h i j + 1 := (hf x y).2 hm
        have he : blockHeight t S (i+1) (j+1) = blockHeight t S i j + 1 :=
          blockHeight_of_mem hm
        have hzd := hd i j hi hj
        have hlow : z i j + 1 ≤ blockHeight t S i j + 1 ∨
            z i j + 1 ≤ z (i+1) (j+1) := by
          by_cases h₀ : z i j ≤ blockHeight t S i j
          · exact Or.inl (Nat.succ_le_succ h₀)
          · exact Or.inr (by omega)
        omega
      · have hp : h (i+1) (j+1) ≤ max (max (h i (j+1)) (h (i+1) j)) (z (i+1) (j+1)) :=
          le_of_not_gt (fun hr => hm ((hf x y).1 hr))
        have he : blockHeight t S (i+1) (j+1) =
            max (blockHeight t S i (j+1)) (blockHeight t S (i+1) j) :=
          blockHeight_of_notMem hm
        have hz₁ := hgZ.fst i (j+1) hi hj
        have hz₂ := hgZ.snd (i+1) j hi hj
        omega

end SymFun.HookRibbon.Circular
