import StanleyConj.HookRibbonInitialPrefixCard
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Ordering the actual prefix intervals by their two completed heights

Codex, `bdd_circular_heights.md` at `52e4bc7`, §4 after (9). On
inclusion of supports the first grid is pointwise monotone. When it
stays fixed the second floor stays fixed too, so the second grid is then
pointwise monotone. Comparing their sums lexicographically suffices to
distinguish the upper endpoints of nested supports.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Geo Finset

variable {p a b : ℕ} {S T : Finset (NCoord (a+b+1))}

/-- Enlarging the support preserves every chain in the given rectangle. -/
theorem blockHeight_of_subset {U V : Finset (NCoord p)} (hu : U ⊆ V)
    (t : Bool) (i j : ℕ) : blockHeight t U i j ≤ blockHeight t V i j := by
  obtain ⟨s,r,hs,hr,hi,hj,h⟩ := blockHeight_chain t U i j
  exact BlockChain.le_height ⟨s,r,hs,hr,hi,hj,fun z => hu (h z)⟩

/-- Every subset of a prefix face satisfies the four prefix bounds. -/
theorem prefixFace_of_subset (ht : PrefixFace a b T) (hs : S ⊆ T) : PrefixFace a b S := by
  have h (t : Bool) (i j : ℕ) : squareHeight t S i j ≤ squareHeight t T i j := by
    cases t
    · exact blockHeight_of_subset hs false j i
    · exact blockHeight_of_subset hs true i j
  exact ⟨(h _ _ _).trans ht.1, (h _ _ _).trans ht.2.1,
    fun n hn he => (Nat.add_le_add (h _ _ _) (h _ _ _)).trans (ht.2.2.1 n hn he),
    fun n hn he => (Nat.add_le_add (h _ _ _) (h _ _ _)).trans (ht.2.2.2 n hn he)⟩

/-- Sum a height over the closed square, including both outer edges. -/
def gridSum (p : ℕ) (g : ℕ → ℕ → ℕ) :=
  ∑ z : Fin (p+1) × Fin (p+1), g z.1 z.2

/-- With pointwise comparison in one direction and comparison of sums
in the reverse direction, both grids agree throughout the square. -/
theorem grid_eq_of_sum {g h : ℕ → ℕ → ℕ}
    (hle : ∀ i j, i ≤ p → j ≤ p → g i j ≤ h i j)
    (hs : gridSum p h ≤ gridSum p g) :
    ∀ i j, i ≤ p → j ≤ p → g i j = h i j := by
  have hpt (z : Fin (p+1) × Fin (p+1)) (_ : z ∈ univ) :
      g z.1 z.2 ≤ h z.1 z.2 := hle _ _ (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt)
  intro i j hi hj
  exact (sum_eq_sum_iff_of_le hpt).mp (le_antisymm (sum_le_sum hpt) hs)
    (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩) (mem_univ _)

/-- Compare the sum of the first completed grid, then the sum of the
second. The final ordering can break ties arbitrarily. -/
def prefixKey (a b : ℕ) (U : Finset (NCoord (a+b+1))) : ℕ ×ₗ ℕ :=
  toLex (gridSum (a+b+1) (firstGrid a b U), gridSum (a+b+1) (secondGrid a b U))

/-- Every face has the same ordering key as its own upper endpoint. -/
theorem prefixKey_top (hs : PrefixFace a b S) :
    prefixKey a b (prefixTop a b S) = prefixKey a b S := by
  obtain ⟨h₁,h₂⟩ := hs.recover (T := prefixTop a b S)
    ⟨prefixBottom_subset_top a b S,Subset.refl _⟩
  symm
  unfold prefixKey gridSum
  apply congrArg toLex
  apply Prod.ext
  · exact sum_congr rfl fun z _ => h₁ _ _ (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt)
  · exact sum_congr rfl fun z _ => h₂ _ _ (Nat.le_of_lt_succ z.1.isLt) (Nat.le_of_lt_succ z.2.isLt)

/-- A subface with no smaller key must belong to the same interval.
The second floor is compared only after the first grids agree. -/
theorem prefixTop_eq_of_key (hs : S ⊆ T) (hk : prefixKey a b T ≤ prefixKey a b S) :
    prefixTop a b S = prefixTop a b T := by
  have h₁ (i j : ℕ) : firstGrid a b S i j ≤ firstGrid a b T i j :=
    max_le_max (blockHeight_of_subset hs false i j) le_rfl
  have hsum : gridSum (a+b+1) (firstGrid a b S) ≤ gridSum (a+b+1) (firstGrid a b T) :=
    sum_le_sum fun z _ => h₁ z.1 z.2
  obtain ⟨he,hg⟩ := (Prod.Lex.toLex_le_toLex.mp hk).resolve_left (not_lt.mpr hsum)
  have ha := grid_eq_of_sum (p := a+b+1) (fun i j _ _ => h₁ i j) he.le
  have h₂ (i j : ℕ) (hi : i ≤ a+b+1) (hj : j ≤ a+b+1) :
      secondGrid a b S i j ≤ secondGrid a b T i j :=
    max_le_max (blockHeight_of_subset hs true i j) (secondFloor_eq ha i j hi hj).le
  have hb := grid_eq_of_sum h₂ hg
  classical
  ext x
  cases x with
  | A j i =>
    unfold prefixTop prefixSites
    rw [mem_filter,mem_filter]
    simp only [permittedSite,
      ha (i.val+1) (j.val+1) i.isLt j.isLt,ha i j i.isLt.le j.isLt.le]
  | B j i =>
    unfold prefixTop prefixSites
    rw [mem_filter,mem_filter]
    simp only [permittedSite,
      hb (i.val+1) (j.val+1) i.isLt j.isLt,hb i j i.isLt.le j.isLt.le]

end SymFun.HookRibbon.Circular.FiniteTransfer
