import StanleyConj.HookRibbonInitialPrefixFloor

/-!
# Complementary prefix boundaries

Codex, `bdd_circular_heights.md` §4, “A unique choice of the two
heights”, at 52e4bc7. Complete A first, independently of the support on
B. Since V = Bᵀ, the complementary edge for each source prefix is a
target prefix on the other block.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

variable {a b k : ℕ} {S : Finset (NCoord (a+b+1))}

/-- The smallest allowed boundary for the first height. -/
def prefixBase (a b k : ℕ) := min a (k-b)

/-- Complementary steps through the penultimate index, then a flat step. -/
def prefixComplement (a b : ℕ) (f : ℕ → ℕ) (k : ℕ) := min (a+b) k - f k

/-- The fixed floor on A has the smallest allowed edges. -/
def firstFloor (a b : ℕ) := prefixFloor (a+b+1) (prefixBase a b) (prefixBase a b)

/-- The first height is the maximum of the chain height of A and the fixed floor. -/
def firstGrid (a b : ℕ) (S : Finset (NCoord (a+b+1))) (i j : ℕ) :=
  max (blockHeight false S i j) (firstFloor a b i j)

/-- The boundary on B depends only on the first height. -/
def secondFloor (a b : ℕ) (S : Finset (NCoord (a+b+1))) :=
  prefixFloor (a+b+1) (prefixComplement a b (firstGrid a b S (a+b+1)))
    (prefixComplement a b (fun i => firstGrid a b S i (a+b+1)))

/-- The second height is completed using the complementary boundary. -/
def secondGrid (a b : ℕ) (S : Finset (NCoord (a+b+1))) (i j : ℕ) :=
  max (blockHeight true S i j) (secondFloor a b S i j)

/-- The fixed boundary is a path. -/
theorem prefixBase_path (a b : ℕ) : PrefixPath (a+b+1) (prefixBase a b) := by
  constructor
  · simp [prefixBase]
  · intro k hk
    unfold prefixBase
    omega

/-- The complementary steps give another path if the last step is flat. -/
theorem prefixComplement_path {f : ℕ → ℕ} (hf : PrefixPath (a+b+1) f)
    (hl : f (a+b) = f (a+b+1)) : PrefixPath (a+b+1) (prefixComplement a b f) := by
  constructor
  · simp [prefixComplement]
  · intro k hk
    have := hf.step k hk
    unfold prefixComplement
    by_cases he : k = a+b
    · subst k
      omega
    · omega

/-- The first completion is a height grid for arbitrary supports. -/
theorem firstGrid_grid (a b : ℕ) (S : Finset (NCoord (a+b+1))) :
    HeightGrid (a+b+1) (firstGrid a b S) :=
  (blockHeight_grid false S).sup
    (prefixFloor_grid (prefixBase_path a b) (prefixBase_path a b) rfl)

/-- The penultimate and final values on both first edges are the full rank. -/
theorem PrefixFace.first_end (h : PrefixFace a b S) (hk : a+b ≤ k) (hk' : k ≤ a+b+1) :
    firstGrid a b S k (a+b+1) = a ∧ firstGrid a b S (a+b+1) k = a := by
  have hc : blockHeight false S (a+b+1) (a+b+1) ≤ a := h.1
  have h₁ := (blockHeight_mono false S hk' le_rfl).trans hc
  have h₂ := (blockHeight_mono false S le_rfl hk').trans hc
  unfold firstGrid firstFloor
  rw [prefixFloor_source _ _ hk',prefixFloor_target rfl hk']
  unfold prefixBase
  omega

/-- Flat final steps on the first edges make the complementary floor a grid. -/
theorem PrefixFace.secondFloor_grid (h : PrefixFace a b S) :
    HeightGrid (a+b+1) (secondFloor a b S) := by
  have hg := firstGrid_grid a b S
  have h₁ := h.first_end le_rfl (Nat.le_succ _)
  have h₂ := (h.first_end (Nat.le_succ _) le_rfl).1
  exact prefixFloor_grid (prefixComplement_path hg.target (h₁.2.trans h₂.symm))
      (prefixComplement_path hg.source (h₁.1.trans h₂.symm)) rfl

/-- The second completion is the maximum of two height grids. -/
theorem PrefixFace.second_grid (h : PrefixFace a b S) :
    HeightGrid (a+b+1) (secondGrid a b S) :=
  (blockHeight_grid true S).sup h.secondFloor_grid

/-- The completed heights attain the prescribed ranks at the common corner. -/
theorem PrefixFace.corners (h : PrefixFace a b S) :
    firstGrid a b S (a+b+1) (a+b+1) = a ∧ secondGrid a b S (a+b+1) (a+b+1) = b := by
  have ha := (h.first_end (Nat.le_succ _) le_rfl).1
  have hb : blockHeight true S (a+b+1) (a+b+1) ≤ b := h.2.1
  refine ⟨ha,?_⟩
  unfold secondGrid secondFloor
  rw [prefixFloor_source _ _ le_rfl]
  simp only [prefixComplement,ha]
  omega

/-- Completing the heights makes both prefix sums exact, including at zero. -/
theorem PrefixFace.edges (h : PrefixFace a b S) (hk : k < a+b+1) :
    firstGrid a b S k (a+b+1) + secondGrid a b S (a+b+1) k = k ∧
    firstGrid a b S (a+b+1) k + secondGrid a b S k (a+b+1) = k := by
  by_cases hk0 : k = 0
  · subst k
    simp [(firstGrid_grid a b S).left _ le_rfl,(firstGrid_grid a b S).right _ le_rfl,
      h.second_grid.left _ le_rfl,h.second_grid.right _ le_rfl]
  have h₁ : blockHeight false S (a+b+1) k + blockHeight true S k (a+b+1) ≤ k :=
    h.2.2.1 k (by omega) hk
  have h₂ : blockHeight false S k (a+b+1) + blockHeight true S (a+b+1) k ≤ k :=
    h.2.2.2 k (by omega) hk
  have hc : blockHeight true S (a+b+1) (a+b+1) ≤ b := h.2.1
  have hv := (blockHeight_mono true S hk.le le_rfl).trans hc
  have hw := (blockHeight_mono true S le_rfl hk.le).trans hc
  unfold secondGrid secondFloor
  rw [prefixFloor_target (by rfl) hk.le,prefixFloor_source _ _ hk.le]
  simp only [prefixComplement,firstGrid,firstFloor,prefixFloor_source _ _ hk.le,
    prefixFloor_target (f := prefixBase a b) (g := prefixBase a b) rfl hk.le,prefixBase]
  omega

end SymFun.HookRibbon.Circular
