import StanleyConj.ZetaStripTranspose

/-!
# The group formula for the hook matrix cone

The formula in §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e,
12 December 2026) is an isomorphism of groups of complex points here.
The direct factors are the quotient by the common scalar and the two
pivot scalars. Transposition acts by exchanging the inverse transposes
of the matrix representatives. The resulting group acts on the additive
shear parameters by conjugation of the corresponding transformations.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr.StripCone
noncomputable section
open MonSymm
variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "GLY" => GL (YCoord n) ℂ

local notation "G" => (linSymm (tangentConeIdeal (Yideal n)))
local notation "D" => (blockGroup n)
local notation "GLN" => GL (Fin n) ℂ
local notation "V" => YCoord n → ℂ
local notation "Torus" => ℂˣ × ℂˣ

local notation "C₂" => Multiplicative (ZMod 2)

/-- Conjugation by transposition has a representative in the direct product. -/
theorem exists_swapped (hn : 4 ≤ n) (x : DirectFactors hn) :
    ∃ y : DirectFactors hn, transposeBlock n * directHom hn x = directHom hn y * transposeBlock n := by
  obtain ⟨⟨g,h⟩,t,rfl⟩ := factors_surj hn x
  exact ⟨_,transpose_direct hn g h t⟩

/-- The induced map on the direct product. -/
def swapped (hn : 4 ≤ n) (x : DirectFactors hn) : DirectFactors hn :=
  (exists_swapped hn x).choose

/-- Transposition intertwines the actions of the two sets of parameters. -/
theorem swapped_spec (hn : 4 ≤ n) (x : DirectFactors hn) :
    transposeBlock n * directHom hn x = directHom hn (swapped hn x) * transposeBlock n :=
  (exists_swapped hn x).choose_spec

/-- In representatives the induced map exchanges the two inverse transposes
and leaves the pivot scalars unchanged. -/
theorem swapped_factors (hn : 4 ≤ n) (g h : GLN) (t : Torus) :
    swapped hn (factors hn (g,h) t) = factors hn (dualMatrix h,dualMatrix g) t := by
  apply direct_injective hn
  exact mul_right_cancel ((swapped_spec hn _).symm.trans (transpose_direct hn g h t))

/-- The induced map squares to the identity. -/
theorem swapped_involutive (hn : 4 ≤ n) : Function.Involutive (swapped hn) := by
  intro x
  apply direct_injective hn
  apply mul_right_cancel (b := transposeBlock n)
  rw [← swapped_spec, ← mul_left_cancel_iff (a := transposeBlock n)]
  rw [← mul_assoc, transpose_sq, one_mul, ← mul_assoc, swapped_spec, mul_assoc,
    transpose_sq, mul_one]

/-- The automorphism of the direct factors induced by simultaneous transpose. -/
def transposeAut (hn : 4 ≤ n) : MulAut (DirectFactors hn) where
  toFun := swapped hn
  invFun := swapped hn
  left_inv := swapped_involutive hn
  right_inv := swapped_involutive hn
  map_mul' x y := by
    apply direct_injective hn
    apply mul_right_cancel (b := transposeBlock n)
    rw [← swapped_spec, map_mul, map_mul, ← mul_assoc, swapped_spec, mul_assoc, swapped_spec,
      mul_assoc]

/-- An element squaring to one gives a representation of the two-element group. -/
def involutionHom {K : Type} [Group K] (s : K) (hs : s*s = 1) : C₂ →* K where
  toFun b := if b.toAdd = 0 then 1 else s
  map_one' := if_pos rfl
  map_mul' a b := by
    have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    change (if a.toAdd + b.toAdd = 0 then 1 else s) =
      (if a.toAdd = 0 then 1 else s) * (if b.toAdd = 0 then 1 else s)
    rcases cases₂ a.toAdd with ha | ha <;> rcases cases₂ b.toAdd with hb | hb <;>
      simp [ha, hb, hs, show (1 : ZMod 2) + 1 = 0 by decide]

/-- The C₂ action on P(n,n) and the pivot torus. -/
def transposeAction (hn : 4 ≤ n) : C₂ →* MulAut (DirectFactors hn) :=
  involutionHom (transposeAut hn) (by
    apply MulEquiv.ext
    intro x
    exact swapped_involutive hn x)

/-- The two-element subgroup represented by simultaneous transposition. -/
def transposeHom (n : ℕ) : C₂ →* blockGroup n :=
  involutionHom (transposeBlock n) (transpose_sq n)

/-- The abstract group of changes of bases, pivot scalings and optional transpose. -/
abbrev BlockFactors (hn : 4 ≤ n) := SemidirectProduct (DirectFactors hn) (C₂) (transposeAction hn)

/-- The action of the semidirect product on the two coordinate blocks. -/
def blockHom (hn : 4 ≤ n) : BlockFactors hn →* D :=
  SemidirectProduct.lift (directHom hn) (transposeHom n) (by
    intro b
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    by_cases h : b.toAdd = 0
    · have hb : b = 1 := Multiplicative.toAdd.injective h
      rw [hb, map_one, map_one]
      simp
    · simp only [transposeAction, transposeHom, involutionHom, MonoidHom.coe_mk,
        OneHom.coe_mk, if_neg h]
      change directHom hn (swapped hn x) = transposeBlock n * directHom hn x * (transposeBlock n)⁻¹
      rw [swapped_spec, mul_inv_cancel_right])

/-- The direct-product image and its transpose coset are disjoint. -/
theorem blockHom_injective (hn : 4 ≤ n) : Function.Injective (blockHom hn) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨x,b⟩ he
  change directHom hn x * (if b.toAdd = 0 then 1 else transposeBlock n) = 1 at he
  split at he
  next h =>
    rw [mul_one] at he
    exact SemidirectProduct.ext (direct_injective hn (he.trans (map_one _).symm))
      (Multiplicative.toAdd.injective h)
  next h =>
    exact False.elim (transpose_not_direct hn x (mul_right_cancel (he.trans (transpose_sq n).symm)))

/-- The two cosets exhaust the entire block diagonal subgroup. -/
theorem blockHom_surjective (hn : 4 ≤ n) : Function.Surjective (blockHom hn) := by
  intro F
  obtain ⟨x,h|h⟩ := block_cosets hn F
  · refine ⟨⟨x,1⟩,?_⟩
    change directHom hn x * transposeHom n 1 = F
    rw [map_one, mul_one, h]
  · refine ⟨⟨swapped hn x,Multiplicative.ofAdd 1⟩,?_⟩
    change directHom hn (swapped hn x) *
      (if (1 : ZMod 2) = 0 then 1 else transposeBlock n) = F
    rw [if_neg one_ne_zero, h, swapped_spec]

/-- The block diagonal subgroup is the semidirect product of P(n,n) times
the pivot torus by the transposition involution. -/
def blockEquiv (hn : 4 ≤ n) : BlockFactors hn ≃* D :=
  MulEquiv.ofBijective (blockHom hn) ⟨blockHom_injective hn, blockHom_surjective hn⟩

/-- The action on the independent shear coordinates is conjugation by
the corresponding block transformation, expressed via `shearEquiv`. -/
def parameterAction (hn : 4 ≤ n) :
    BlockFactors hn →* MulAut (Multiplicative (ShearParameters n)) :=
  (MulAut.congr (shearEquiv hn).symm).toMonoidHom.comp
    ((blockAction hn).comp (blockEquiv hn).toMonoidHom)

/-- The group of complex points in the strip formula, with its two specified
semidirect products. -/
abbrev StripGroup (hn : 4 ≤ n) :=
  SemidirectProduct (Multiplicative (ShearParameters n)) (BlockFactors hn) (parameterAction hn)

/-- **Full group formula for the hook matrix cone.** For every n ≥ 4 the
group of all linear symmetries of the scheme cone at zero is isomorphic
to the additive shear space extended by (P(n,n) × (ℂˣ)²) ⋊ C₂.
The kernel describing P(n,n) is `leftRight_ker`, the involution is
`swapped_factors`, and the shear dimension is `finrank_shearParameters`.
This is the complex-points version of §§2–3 of `notes/geometric_symmetries/hook_matrix_cone.md`
(f9ffd46e, 12 December 2026). -/
def stripGSGEquiv (hn : 4 ≤ n) : StripGroup hn ≃* G :=
  (SemidirectProduct.congr (φ₁ := parameterAction hn) (φ₂ := blockAction hn)
    (shearEquiv hn) (blockEquiv hn) (by
      intro g
      apply MulEquiv.ext
      intro p
      change shearEquiv hn ((shearEquiv hn).symm
        (blockAction hn (blockEquiv hn g) (shearEquiv hn p))) = _
      rw [MulEquiv.apply_symm_apply]
      rfl)).trans (stripGroupEquiv hn)

/-- For the matrix model indexed by the Littlewood–Richardson coefficient
c ≥ 3, the size is n = c + 1. The reduction of a geometric triple to this
model is a separate input to the application of the group formula. -/
def stripGSGEquivOfCoeff {c : ℕ} (hc : 3 ≤ c) :
    StripGroup (show 4 ≤ c+1 by omega) ≃* linSymm (tangentConeIdeal (Yideal (c+1))) :=
  stripGSGEquiv (by omega)

end
end UnionCorr.StripCone
