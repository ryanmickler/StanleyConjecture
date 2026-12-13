import StanleyConj.ZetaStripPresentation

/-!
# The block description of the hook matrix symmetry group

The normal form in §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
is written as a product in the library's linear symmetry group. The basis
change uses the graph convention of `Zeta.Group.actY` with s = 1. Its
determinant factors on a and b are reciprocal, so the two remaining pivot
scalars are free. Transposition, when present, acts last.

The conditional argument here separates the block reduction from the
quadratic presentation. `ZetaStripMinors` proves the block reduction and
`ZetaStripClassification` proves the converse directly by shears and
dilations, without assuming the quadratic presentation.
-/

open Geo MvPolynomial Matrix
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ

/-- The ordinary changes of bases and optional simultaneous transpose.
The matrix blocks change by A ↦ h⁻¹Ag⁻¹ and B ↦ gBh before transposition.
The factor on b is det(gh), and the factor on a is its inverse. -/
def BasisChange (E : GLY) : Prop :=
  ∃ g h : Mat, g.det ≠ 0 ∧ h.det ≠ 0 ∧
    ((∀ z, E.val *ᵥ z = Zeta.Group.actY g h 1 z) ∨
      ∀ z, E.val *ᵥ z = Zeta.Group.trY (Zeta.Group.actY g h 1 z))

/-- Any basis change in the graph convention acts on the full scheme cone. -/
theorem BasisChange.mem_linSymm {E : GLY} (hE : BasisChange E) : E ∈ linSymm I := by
  obtain ⟨g, h, hg, hh, he⟩ := hE
  apply linSymm_le_tangentConeIdeal
  change (Yideal n).map (linSubst E) ≤ Yideal n
  rw [MonSymm.map_le_iff]
  intro f hf
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  have heval : (aeval (R := ℂ) z).comp (linSubst E) = aeval (R := ℂ) (E.val *ᵥ z) := by
    ext i
    simp [mulVec, dotProduct]
  rw [← AlgHom.comp_apply, heval]
  apply mem_vanishingIdeal_iff.mp hf
  have ha := Zeta.Group.actY_mem_Yset hg hh one_ne_zero hz
  rcases he with h₁ | h₂
  · rwa [h₁]
  · rw [h₂]
    exact Zeta.Group.trY_mem_Yset ha

/-- The component and rank-one preserver step of §3. Changes of bases
and transpose reduce every symmetry to block form. Here Q and R are still
arbitrary linear endomorphisms. -/
def BlockReduction (n : ℕ) : Prop :=
  ∀ F ∈ linSymm (tangentConeIdeal (Yideal n)),
    ∃ (E H : GL (YCoord n) ℂ) (v w : ℂ)
      (Q R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
      (l : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ) (N : Matrix (Fin n) (Fin n) ℂ),
      BasisChange E ∧ F = E * H ∧ v ≠ 0 ∧ w ≠ 0 ∧ HasBlocks H v w Q R l N

/-- The normal form of the strip GSG. The normalized map sends a to
va + l(A), fixes A, sends B to vwB + R(A) + bN, and sends b to wb.
The basis change acts after this map. -/
def StripNormalForm (F : GLY) : Prop :=
  ∃ (E H : GLY) (v w : ℂ) (R : Mat →ₗ[ℂ] Mat) (l : Mat →ₗ[ℂ] ℂ) (N : Mat),
    BasisChange E ∧ F = E * H ∧ v ≠ 0 ∧ w ≠ 0 ∧ MinorShear R ∧
      HasBlocks H v w ((v*w) • LinearMap.id) R l N

/-- Once the block reduction is given, the upper bound uses only the
scheme equations established directly from the graph. -/
theorem normalForm_of_mem_linSymm (hn : 4 ≤ n) (hb : BlockReduction n)
    {F : GLY} (hF : F ∈ linSymm I) : StripNormalForm F := by
  obtain ⟨E, H, v, w, Q, R, l, N, hE, rfl, hv, hw, h⟩ := hb F hF
  have hH : H ∈ linSymm I := by
    simpa using (linSymm I).mul_mem ((linSymm I).inv_mem hE.mem_linSymm) hF
  obtain ⟨hq, hr⟩ := h.necessary hn hH
  have he : Q = (v*w) • LinearMap.id := LinearMap.ext hq
  exact ⟨E, H, v, w, R, l, N, hE, rfl, hv, hw, hr, he ▸ h⟩

/-- Given the scheme presentation, every matrix in the normal form preserves
the tangent ideal. This direction is independent of the block reduction. -/
theorem StripNormalForm.mem_linSymm (hn : 4 ≤ n) (hp : QuadricPresentation n)
    {F : GLY} (hF : StripNormalForm F) : F ∈ linSymm I := by
  obtain ⟨E, H, v, w, R, l, N, hE, rfl, _, _, hr, h⟩ := hF
  exact (linSymm I).mul_mem hE.mem_linSymm ((h.mem_linSymm_iff hn hp).mpr ⟨fun _ => rfl, hr⟩)

/-- For n ≥ 4, the block reduction and the scheme presentation together
identify the full linear stabilizer with the strip normal forms of §§2–3.
This is a membership criterion on complex matrices. -/
theorem mem_linSymm_iff_stripNormalForm (hn : 4 ≤ n)
    (hb : BlockReduction n) (hp : QuadricPresentation n) (F : GLY) :
    F ∈ linSymm I ↔ StripNormalForm F :=
  ⟨normalForm_of_mem_linSymm hn hb, StripNormalForm.mem_linSymm hn hp⟩

end
end UnionCorr.StripCone
