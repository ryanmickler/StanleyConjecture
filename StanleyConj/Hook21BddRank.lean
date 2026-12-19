import StanleyConj.Hook21BddPivotExchange

/-!
# Rank bounds from pairs of coordinates

In §5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), the count
uses the rank of the square columns and the number of excluded
edges. We combine these counts by adding the two coordinates of
each matching pair. On a fixed sign class the exclusions force
one coordinate to vanish or the two to agree. The sum therefore
determines the pair. For the even matching one pair is redundant
by equality of the two side totals.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice.Balance

open Finset Subdivision

variable {m : ℕ} {F S : Finset (Index m)} {x : Index m → ℚ}

/-- The linear form evaluating a row coordinate before projection. -/
def U (i : Fin (m+1)) := price (fun a : Index m => (vector a).1 i)

/-- The linear form evaluating a column coordinate before projection. -/
def V (j : Fin (m+1)) := price (fun a : Index m => (vector a).2 j)

/-- The projected row coordinates are the full ones except at the last
index. -/
theorem project_row (x : Index m → ℚ) (i : Fin m) :
    project m x (.inl i) = U i.castSucc x := by
  simp only [project, U, price, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, ray]
  rfl

/-- The projected column coordinates omit the first index. -/
theorem project_col (x : Index m → ℚ) (j : Fin m) :
    project m x (.inr j) = V j.succ x := by
  simp only [project, V, price, Fintype.linearCombination_apply, Finset.sum_apply,
    Pi.smul_apply, ray]
  rfl

/-- The two full sums agree for arbitrary rational coefficients since
each label has balanced demands. -/
theorem totals (x : Index m → ℚ) : (∑ i, U i x) = ∑ j, V j x := by
  simp only [U, V, price, Fintype.linearCombination_apply]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin (m+1))))]
  apply sum_congr rfl
  intro a _
  rw [← smul_sum, ← smul_sum, ← Int.cast_sum, ← Int.cast_sum]
  rw [show (∑ i, (vector a).1 i) = ∑ j, (vector a).2 j from (feasible_vector a).1]

/-- Equality on all active labels gives equality of the corresponding
coordinate sums. -/
theorem price_congr {f g : Index m → ℤ} (hx : active x ⊆ S)
    (h : ∀ a ∈ S, f a = g a) : price f x = price g x := by
  simp only [price, Fintype.linearCombination_apply]
  apply sum_congr rfl
  intro a _
  by_cases ha : a ∈ S
  · rw [h a ha]
  · rw [active_subset.mp hx a ha, zero_smul, zero_smul]

/-- A coordinate unused by the active labels vanishes on the combination. -/
theorem price_zero {f : Index m → ℤ} (hx : active x ⊆ S)
    (h : ∀ a ∈ S, f a = 0) : price f x = 0 := by
  rw [price_congr (g := fun _ => 0) hx h]
  simp [price, Fintype.linearCombination_apply]

/-- Combining a row and a column detects both on any support where
one coordinate is absent or both are equal on all generators. -/
theorem pair_zero (hx : active x ⊆ S) (i j : Fin (m+1))
    (hs : (∀ a ∈ S, (vector a).1 i = 0) ∨ (∀ a ∈ S, (vector a).2 j = 0) ∨
      (∀ a ∈ S, (vector a).1 i = (vector a).2 j))
    (he : U i x + V j x = 0) : U i x = 0 ∧ V j x = 0 := by
  rcases hs with h | h | h
  · have : U i x = 0 := price_zero hx h
    exact ⟨this, by linarith⟩
  · have : V j x = 0 := price_zero hx h
    exact ⟨by linarith, this⟩
  · have : U i x = V j x := price_congr hx h
    constructor <;> linarith

/-- If vanishing of the indicated `m` coordinate sums forces all
projected demands to vanish, an independent subfamily has at most
`m` labels. -/
theorem rank_bound (hf : Independent (project m) F) (hs : S ⊆ F)
    (a b : Fin m → Fin (m+1))
    (h : ∀ x : Index m → ℚ, active x ⊆ S → (∀ i, U (a i) x + V (b i) x = 0) →
      project m x = 0) : S.card ≤ m := by
  let L : (Index m → ℚ) →ₗ[ℚ] (Fin m → ℚ) := LinearMap.pi fun i => U (a i) + V (b i)
  have hi : Function.Injective (L.comp (Subdivision.extend S)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hx := active_extend S z
    have he := h (Subdivision.extend S z) hx (fun i => congrFun hz i)
    apply extend_injective S
    rw [map_zero]
    exact hf _ (hx.trans hs) he
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The full demands of an ordinary square. -/
theorem square_entries {i j : Fin (m+1)} (h : (i,j) ≠ corner m) (u v : Fin (m+1)) :
    (vector (.inl (i,j) : Index m)).1 u = -(if u = i then 1 else 0) ∧
    (vector (.inl (i,j) : Index m)).2 v = -(if v = j then 1 else 0) := by
  simp [vector, h, squareVec, pairVec, unit, Pi.single_apply]

end UnionCorr.Zeta.HookFan.Lattice.Balance
