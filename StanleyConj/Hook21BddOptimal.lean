import StanleyConj.Hook21BddObjective

/-!
# Independent minimizing supports

This proves the support assertions of §5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). We work over the rationals. A dependence on the
positive coordinates allows a motion up to the first vanishing
coordinate. Choosing its sign to improve the score reduces the search
to finitely many independent supports.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Subdivision

open Finset

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]

/-- The set of nonzero coefficients in a representation. -/
def active (x : I → ℚ) : Finset I := univ.filter fun i => x i ≠ 0

/-- Membership in the support is equivalent to a nonzero coefficient. -/
@[simp] theorem mem_active {x : I → ℚ} {i : I} : i ∈ active x ↔ x i ≠ 0 := by simp [active]

/-- A subfamily is independent if the only relation supported on it
is zero. The linear map sends each coefficient vector to its demand. -/
def Independent (A : (I → ℚ) →ₗ[ℚ] V) (F : Finset I) : Prop :=
  ∀ d, active d ⊆ F → A d = 0 → d = 0

/-- On an independent support there is at most one representation
of a given vector. -/
theorem Independent.unique {A : (I → ℚ) →ₗ[ℚ] V} {F : Finset I} (h : Independent A F)
    {x y : I → ℚ} (hx : active x ⊆ F) (hy : active y ⊆ F) (he : A x = A y) : x = y := by
  apply sub_eq_zero.mp
  apply h _ _ (by rw [map_sub, he, sub_self])
  intro i hi
  by_contra hn
  have hz : x i = 0 := Classical.byContradiction fun ht => hn (hx (mem_active.mpr ht))
  have hw : y i = 0 := Classical.byContradiction fun ht => hn (hy (mem_active.mpr ht))
  exact mem_active.mp hi (by simp [hz, hw])

/-- Move in a direction that removes some positive coefficient, stopping
at the first zero. Coordinates outside the original support need only
be nonincreasing in the subtracted direction. -/
theorem to_boundary {x d : I → ℚ} (hx : 0 ≤ x)
    (hs : ∀ i, 0 < d i → 0 < x i) (hd : ∃ i, 0 < d i) :
    ∃ a : ℚ, 0 < a ∧ 0 ≤ x - a • d ∧ ∃ i, 0 < d i ∧ (x - a • d) i = 0 := by
  let s := univ.filter fun i => 0 < d i
  have hn : s.Nonempty := by simpa [s, Finset.Nonempty] using hd
  obtain ⟨i, hi, hm⟩ := exists_min_image s (fun j => x j / d j) hn
  have hdi := (mem_filter.mp hi).2
  let a := x i / d i
  have ha : 0 < a := div_pos (hs i hdi) hdi
  refine ⟨a, ha, ?_, i, hdi, ?_⟩
  · intro j
    change 0 ≤ x j - a * d j
    apply sub_nonneg.mpr
    by_cases hj : 0 < d j
    · exact (le_div_iff₀ hj).mp (hm j (mem_filter.mpr ⟨mem_univ _, hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hj)).trans (hx j)
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hdi.ne').symm

variable (A : (I → ℚ) →ₗ[ℚ] V) (c : Objective I)

/-- A vector is optimal if it has nonnegative coefficients and least
score among all nonnegative representations of its image. -/
def Optimal (x : I → ℚ) : Prop :=
  0 ≤ x ∧ ∀ y, 0 ≤ y → A y = A x → c.score x ≤ c.score y

/-- A dependent support admits a strictly improving representation on
a strictly smaller support. -/
theorem improve {x : I → ℚ} (hx : 0 ≤ x) (h : ¬Independent A (active x)) :
    ∃ y, 0 ≤ y ∧ A y = A x ∧ c.score y < c.score x ∧ active y ⊂ active x := by
  unfold Independent at h
  push Not at h
  obtain ⟨d, hd, he, hn⟩ := h
  have hp : ∃ u, active u ⊆ active x ∧ A u = 0 ∧ c.score 0 < c.score u := by
    rcases lt_or_gt_of_ne (c.injective.ne hn) with hl | hl
    · refine ⟨-d, by simpa [active] using hd, by rw [map_neg, he, neg_zero], ?_⟩
      simpa using c.add_lt hl (-d)
    · exact ⟨d, hd, he, hl⟩
  obtain ⟨u, hu, he, hl⟩ := hp
  have hs (i) (hi : 0 < u i) : 0 < x i :=
    lt_of_le_of_ne (hx i) (mem_active.mp (hu (mem_active.mpr hi.ne'))).symm
  obtain ⟨a, ha, hy, i, hi, hz⟩ := to_boundary hx hs (c.exists_pos hl)
  refine ⟨x - a • u, hy, by rw [map_sub, map_smul, he, smul_zero, sub_zero], ?_, ?_⟩
  · simpa using c.add_lt (c.smul_lt hl ha) (x - a • u)
  · refine ⟨?_, fun hc => mem_active.mp (hc (mem_active.mpr (hs i hi).ne')) hz⟩
    intro j hj
    by_contra hne
    have hz : x j = 0 := by simpa using hne
    have hw : u j = 0 := by simpa using mt (fun h => hu h) hne
    exact mem_active.mp hj (by simp [hz, hw])

/-- Every feasible representation can be replaced by one on independent
columns at no larger score. -/
theorem reduce {x : I → ℚ} (hx : 0 ≤ x) :
    ∃ y, 0 ≤ y ∧ A y = A x ∧ c.score y ≤ c.score x ∧ Independent A (active y) := by
  by_cases h : Independent A (active x)
  · exact ⟨x, hx, rfl, le_rfl, h⟩
  obtain ⟨y, hy, he, hl, hs⟩ := improve A c hx h
  obtain ⟨z, hz, he', hl', hi⟩ := reduce hy
  exact ⟨z, hz, he'.trans he, hl'.trans hl.le, hi⟩
termination_by (active x).card
decreasing_by exact Finset.card_lt_card hs

/-- A least-score representation exists whenever the vector is
representable. This uses only finitely many independent supports. -/
theorem exists_optimal {r : V} (hr : ∃ x, 0 ≤ x ∧ A x = r) :
    ∃ x, Optimal A c x ∧ A x = r := by
  classical
  let S := {x | 0 ≤ x ∧ A x = r ∧ Independent A (active x)}
  have hf : S.Finite := by
    refine Set.Finite.of_injOn (Set.mapsTo_univ active S) ?_ (Set.finite_univ (α := Finset I))
    intro x hx y hy he
    exact hx.2.2.unique (Finset.Subset.refl _) (by rw [he]) (hx.2.1.trans hy.2.1.symm)
  have hn : S.Nonempty := by
    obtain ⟨x, hx, he⟩ := hr
    obtain ⟨y, hy, he', _, hi⟩ := reduce A c hx
    exact ⟨y, hy, he'.trans he, hi⟩
  obtain ⟨x, hx, hm⟩ := Set.exists_min_image S c.score hf hn
  refine ⟨x, ⟨hx.1, fun y hy he => ?_⟩, hx.2.1⟩
  obtain ⟨z, hz, he', hl, hi⟩ := reduce A c hy
  exact (hm z ⟨hz, he'.trans (he.trans hx.2.1), hi⟩).trans hl

variable {A c} {x y : I → ℚ}

/-- The score distinguishes all representations, so the minimizer is unique. -/
theorem Optimal.unique (hx : Optimal A c x) (hy : Optimal A c y)
    (h : A x = A y) : x = y :=
  c.injective (le_antisymm (hx.2 y hy.1 h.symm) (hy.2 x hx.1 h))

/-- The projected columns of every minimizing support are independent. -/
theorem Optimal.independent (hx : Optimal A c x) : Independent A (active x) := by
  by_contra h
  obtain ⟨y, hy, he, hl, _⟩ := improve A c hx.1 h
  exact hl.not_ge (hx.2 y hy he)

/-- Every nonnegative representation on a minimizing support is optimal
for its own demand. Otherwise a positive multiple of the improvement
would strictly improve the original score. -/
theorem Optimal.restrict (hx : Optimal A c x) (hy : 0 ≤ y) (hs : active y ⊆ active x) :
    Optimal A c y := by
  refine ⟨hy, ?_⟩
  intro z hz he
  by_contra! hl
  by_cases h : y = 0
  · subst y
    obtain ⟨i, hi⟩ := c.exists_pos (show c.score 0 < c.score (-z) by
      simpa using c.add_lt hl (-z))
    exact (neg_nonpos.mpr (hz i)).not_gt hi
  have hd : ∃ i, 0 < y i := by
    by_contra! hn
    exact h (le_antisymm hn hy)
  have hk (i) (hi : 0 < y i) : 0 < x i :=
    lt_of_le_of_ne (hx.1 i) (mem_active.mp (hs (mem_active.mpr hi.ne'))).symm
  obtain ⟨a, ha, hr, _⟩ := to_boundary hx.1 hk hd
  have hle := hx.2 (a • z + (x - a • y)) (fun i =>
    add_nonneg (mul_nonneg ha.le (hz i)) (hr i))
    (by rw [map_add, map_sub, map_smul, map_smul, he, add_sub_cancel])
  have hu := c.add_lt (c.smul_lt hl ha) (x - a • y)
  rw [add_sub_cancel] at hu
  exact hu.not_ge hle

end UnionCorr.Zeta.HookFan.Subdivision
