import StanleyConj.Hook21BddCells

/-!
# Successive differences on half-open cones

For §6 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), after
differences in directions `S` the remaining points have no predecessor
in those directions. A difference in one further direction imposes
the corresponding condition and leaves the earlier ones unchanged.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Subdivision

open Finset

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℚ V]
  {A : (I → ℚ) →ₗ[ℚ] V} {b : V} {F S : Finset I} {x : I → ℚ} {i : I}

/-- Coordinates on the half-open cone after clearing the rays in
`S`. At a displacement coefficient of positive sign the interval
is `[0,1)`; otherwise it is `(0,1]`. -/
def Cut (A : (I → ℚ) →ₗ[ℚ] V) (b : V) (F S : Finset I) (x : I → ℚ) : Prop :=
  0 ≤ x ∧ active x ⊆ F ∧ ∃ w, active w ⊆ F ∧ A w = b ∧
    (∀ i ∈ F, x i = 0 → 0 < w i) ∧ (∀ i ∈ S, x i ≤ 1 ∧ (x i = 1 → w i ≤ 0))

omit [DecidableEq I] in
/-- Before taking differences the region is the entire assigned cone. -/
theorem cut_empty : Cut A b F ∅ x ↔ Assigned A b F x := by simp [Cut, Assigned]

omit [DecidableEq I] in
/-- Forgetting the upper bounds gives the half-open cone. -/
theorem Cut.assigned (h : Cut A b F S x) : Assigned A b F x := by
  obtain ⟨hx, hs, w, hw, he, hh, _⟩ := h
  exact ⟨hx, hs, w, hw, he, hh⟩

omit [DecidableEq I] in
/-- After all differences the coefficients lie in the closed unit
interval, regardless of the endpoint convention. -/
theorem Cut.bounds (h : Cut A b F F x) (i : I) : x i ∈ Set.Icc (0 : ℚ) 1 := by
  obtain ⟨hx, hs, _, _, _, _, hh⟩ := h
  refine ⟨hx i, ?_⟩
  by_cases hi : i ∈ F
  · exact (hh i hi).1
  · rw [active_subset.mp hs i hi]; exact zero_le_one

/-- Adding a unit in a direction still open at the top stays within
the same region. -/
theorem Cut.add (h : Cut A b F S x) (hi : i ∈ F) (hn : i ∉ S) :
    Cut A b F S (x + Pi.single i 1) := by
  obtain ⟨hx, hs, w, hw, he, hh, ht⟩ := h
  refine ⟨?_, ?_, w, hw, he, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simpa using add_nonneg (hx i) (show (0 : ℚ) ≤ 1 from zero_le_one)
    · simpa [Pi.single_eq_of_ne hj] using hx j
  · exact active_subset.mpr fun j hj => by
      simp [active_subset.mp hs j hj, Pi.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction)]
  · intro j hj hz
    by_cases hji : j = i
    · subst j
      have hxi : 0 ≤ x i := hx i
      simp only [Pi.add_apply, Pi.single_eq_same] at hz
      linarith
    · exact hh j hj (by simpa [Pi.single_eq_of_ne hji] using hz)
  · intro j hj
    have hji : j ≠ i := by rintro rfl; contradiction
    simpa [Pi.single_eq_of_ne hji] using ht j hj

/-- Clearing another direction leaves exactly the points with no
predecessor in that direction. Independence identifies the two
displacement vectors used by the membership tests. -/
theorem cut_insert (hf : Independent A F) (hi : i ∈ F) (hn : i ∉ S) :
    Cut A b F (insert i S) x ↔ Cut A b F S x ∧ ¬Cut A b F S (x - Pi.single i 1) := by
  constructor
  · rintro ⟨hx, hs, w, hw, he, hh, ht⟩
    refine ⟨⟨hx, hs, w, hw, he, hh, fun j hj => ht j (mem_insert_of_mem hj)⟩, ?_⟩
    rintro ⟨hy, _, u, hu, hu', hk, _⟩
    have hwu := hf.unique hw hu (he.trans hu'.symm)
    subst u
    obtain ⟨hl, hr⟩ := ht i (mem_insert_self _ _)
    have h₁ : 0 ≤ x i - 1 := by simpa using hy i
    have heq : x i = 1 := by linarith
    exact (hr heq).not_gt (hk i hi (by simp [heq]))
  · rintro ⟨⟨hx, hs, w, hw, he, hh, ht⟩, hneg⟩
    refine ⟨hx, hs, w, hw, he, hh, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · by_contra hbad
      have hle : 1 ≤ x j := le_of_not_gt fun hlt => hbad ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
      apply hneg
      refine ⟨?_, ?_, w, hw, he, ?_, ?_⟩
      · intro k
        by_cases hk : k = j
        · subst k; simpa using sub_nonneg.mpr hle
        · simpa [Pi.single_eq_of_ne hk] using hx k
      · exact active_subset.mpr fun k hk => by
          simp [active_subset.mp hs k hk, Pi.single_eq_of_ne (show k ≠ j by rintro rfl; contradiction)]
      · intro k hk hz
        by_cases hkj : k = j
        · subst k
          have heq : x j = 1 := by simpa [sub_eq_zero] using hz
          exact lt_of_not_ge fun hn' => hbad ⟨heq.le, fun _ => hn'⟩
        · exact hh k hk (by simpa [Pi.single_eq_of_ne hkj] using hz)
      · intro k hk
        have hkj : k ≠ j := by rintro rfl; contradiction
        simpa [Pi.single_eq_of_ne hkj] using ht k hk
    · exact ht j hj

end UnionCorr.Zeta.HookFan.Subdivision
