import StanleyConj.Hook21BddSupportSpace
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Half-open assignment to minimizing supports

We prove the displacement rule of §6 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), using rational coefficients only. Instead of moving
`r` by a small multiple of `b`, consider `t • r + b` for large rational
`t`. Some minimizing support occurs for arbitrarily large `t`. On
that support the coefficients are affine in `t`, so their signs
eventually stabilize. This also treats `r = 0`.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Subdivision

open Finset Filter

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℚ V]
  {A : (I → ℚ) →ₗ[ℚ] V} {c : Objective I} {b r : V} {F G : Finset I} {x y w : I → ℚ}

/-- A cell is the full support of some optimal representation. -/
def Cell (A : (I → ℚ) →ₗ[ℚ] V) (c : Objective I) (F : Finset I) : Prop :=
  ∃ x, Optimal A c x ∧ active x = F

/-- Every cell has independent columns. -/
theorem Cell.independent (h : Cell A c F) : Independent A F := by
  obtain ⟨x, hx, rfl⟩ := h
  exact hx.independent

/-- All nonnegative coefficients on the cell give optimal representations. -/
theorem Cell.optimal (h : Cell A c F) (hx : 0 ≤ x) (hs : active x ⊆ F) :
    Optimal A c x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact hy.restrict hx hs

/-- A point belongs to the half-open part of a cell when a zero
coordinate inside it has strictly positive displacement. -/
def Assigned (A : (I → ℚ) →ₗ[ℚ] V) (b : V) (F : Finset I) (x : I → ℚ) : Prop :=
  0 ≤ x ∧ active x ⊆ F ∧ ∃ w, active w ⊆ F ∧ A w = b ∧
    ∀ i ∈ F, x i = 0 → 0 < w i

/-- Vanishing outside a support is preserved by affine combination. -/
theorem active_affine {x w : I → ℚ} (hx : active x ⊆ F) (hw : active w ⊆ F) (t : ℚ) :
    active (t • x + w) ⊆ F := by
  exact active_subset.mpr fun i hi => by
    simp [active_subset.mp hx i hi, active_subset.mp hw i hi]

/-- The displacement from an assigned point gives exactly the chosen
support for all sufficiently large scales. -/
theorem Assigned.eventually (hx : Assigned A b F x) :
    ∀ᶠ t : ℚ in atTop, ∃ z, 0 ≤ z ∧ active z = F ∧ A z = t • A x + b := by
  obtain ⟨hn, hs, w, hw, he, hk⟩ := hx
  have hall : ∀ᶠ t : ℚ in atTop, ∀ i ∈ F, 0 < t * x i + w i := by
    rw [eventually_all_finset]
    intro i hi
    rcases (show 0 ≤ x i from hn i).eq_or_lt with hz | hp
    · exact Eventually.of_forall fun _ => by simpa [← hz] using hk i hi hz.symm
    · filter_upwards [eventually_gt_atTop (-w i / x i)] with t ht
      linarith [(div_lt_iff₀ hp).mp ht]
  filter_upwards [hall] with t ht
  have ha := active_affine hs hw t
  refine ⟨t • x + w, ?_, Subset.antisymm ha ?_, by rw [map_add, map_smul, he]⟩
  · intro i
    by_cases hi : i ∈ F
    · exact (ht i hi).le
    · exact (active_subset.mp ha i hi).ge
  · exact fun i hi => mem_active.mpr (ht i hi).ne'

/-- Different cells cannot claim the same point under the same
displacement, since the displaced minimizer is unique. -/
theorem Assigned.unique (hx : Assigned A b F x) (hy : Assigned A b G y)
    (hf : Cell A c F) (hg : Cell A c G) (he : A x = A y) : F = G := by
  obtain ⟨t, ⟨u, hu, hfu, hpu⟩, v, hv, hgv, hpv⟩ :=
    (hx.eventually.and hy.eventually).exists
  have h₁ := hf.optimal hu hfu.subset
  have h₂ := hg.optimal hv hgv.subset
  have h := h₁.unique h₂ (by rw [hpu, hpv, he])
  rw [← hfu, ← hgv, h]

/-- A support occurring for arbitrarily large scales gives coefficients
for the original demand and the displacement separately. -/
theorem affine_solution (h : ∃ᶠ t : ℚ in atTop, ∃ z, active z = F ∧ A z = t • r + b) :
    ∃ x w, active x ⊆ F ∧ active w ⊆ F ∧ A x = r ∧ A w = b := by
  obtain ⟨s, u, hu, he⟩ := h.exists
  obtain ⟨t, ht, v, hv, hk⟩ := frequently_atTop'.mp h s
  let x := (t - s)⁻¹ • (v - u)
  have hx : active x ⊆ F := by
    exact active_subset.mpr fun i hi => by
      simp [x, active_subset.mp hu.subset i hi, active_subset.mp hv.subset i hi]
  have hp : A x = r := by
    dsimp only [x]
    rw [map_smul, map_sub, hk, he, add_sub_add_right_eq_sub, ← sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr ht.ne')]
  refine ⟨x, u - s • x, hx, ?_, hp, by rw [map_sub, map_smul, hp, he, add_sub_cancel_left]⟩
  exact active_subset.mpr fun i hi => by
    simp [active_subset.mp hu.subset i hi, active_subset.mp hx i hi]

/-- Every rational demand is assigned to a minimizing cell, provided
the map admits nonnegative representations of all demands. -/
theorem exists_assigned (c : Objective I) (hs : ∀ r, ∃ x, 0 ≤ x ∧ A x = r) (b r : V) :
    ∃ F x, Cell A c F ∧ Assigned A b F x ∧ A x = r := by
  classical
  have h : ∃ᶠ t : ℚ in atTop, ∃ F : Finset I, ∃ z, Optimal A c z ∧ active z = F ∧
      A z = t • r + b := by
    apply Frequently.of_forall
    intro t
    obtain ⟨z, hz, he⟩ := exists_optimal A c (hs (t • r + b))
    exact ⟨_, z, hz, rfl, he⟩
  obtain ⟨F, hf⟩ := frequently_exists.mp h
  obtain ⟨t, z, hz, he, _⟩ := hf.exists
  have hc : Cell A c F := ⟨z, hz, he⟩
  obtain ⟨x, w, hx, hw, hp, hq⟩ := affine_solution
    (hf.mono fun _ ⟨v, _, hv, hv'⟩ => ⟨v, hv, hv'⟩)
  have hl : ∃ᶠ t : ℚ in atTop, ∀ i ∈ F, 0 < t * x i + w i := by
    apply hf.mono
    rintro s ⟨u, hu, hu', hu''⟩ i hi
    have hux := hc.independent.unique (active_affine hx hw s) hu'.subset
      (by rw [map_add, map_smul, hp, hq, hu''])
    have hpos : 0 < u i := lt_of_le_of_ne (hu.1 i)
      (mem_active.mp (hu'.symm ▸ hi : i ∈ active u)).symm
    change 0 < (s • x + w) i
    rwa [hux]
  refine ⟨F, x, hc, ⟨?_, hx, w, hw, hq, ?_⟩, hp⟩
  · intro i
    by_cases hi : i ∈ F
    · change 0 ≤ x i
      by_contra! hn
      obtain ⟨s, hs', hh⟩ := frequently_atTop'.mp hl (w i / -x i)
      linarith [(div_lt_iff₀ (neg_pos.mpr hn)).mp hs', hh i hi]
    · exact (active_subset.mp hx i hi).ge
  · intro i hi hz
    obtain ⟨s, hs'⟩ := hl.exists
    simpa [hz] using hs' i hi

end UnionCorr.Zeta.HookFan.Subdivision
