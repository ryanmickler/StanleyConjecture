import StanleyConj.HookRibbonWeightedCoefficient
import StanleyConj.HookRibbonSmoothGradingCoefficient

/-!
# Refined equivariant nonnegativity for a hook input

For the triple `(μ, (1+r,1^l); lam)`, distinguish the lengths `r,l` of the
hook from the residual ranks `a,b` of the matrix presentation. The latter
subtract the horizontal and vertical edge counts of `lam / μ`.

`RefinedHookNonnegativity` records the geometric grading, the character
formula and its positivity range. The reduction isolates two inputs
about the ordinary circular complex of size `a+b+1`. The proof of both
inputs and the application of the reduction are in
`StanleyConj.HookRibbonNonnegativity`. See
`notes/hook_family/refined_equivariant.md` for the proof and the roles
of the physical variables, scalar dilation and weighted dilation.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {μ ν lam : YoungDiagram} {r l a b : ℕ}

/-- Fix the geometric grading `D` and a homomorphism `u` on its character lattice.
For every field map sending the physical parameters to Laurent monomials, the
full equivariant Macdonald coefficient has a positive normalization of order
`2 * lam.size`. The map acts on the signed monomial of Claim K too. Existence
of the field map is a hypothesis on the substitution. -/
def PositiveInPlane {σ L : Type} [Fintype σ] {B : TangentCoordinates μ ν lam}
    (D : ConeGrading B L) (u : (L →₀ ℤ) →+ (σ → ℤ)) : Prop :=
  ∀ (φ : QQt →+* Rat σ) (q t : σ → ℤ), φ macQ = laurent q → φ macT = laurent t →
    PositiveNormalization lam.size (torusCoefficient D φ u)

/-- For a smooth presentation, the `2 * lam.size` normal equations may
be oriented independently. Reorient their Euler factors and absorb the physical
signed monomial into the normalization. A trivial character gives zero. -/
theorem SmoothGrading.positiveInPlane {σ : Type} [Fintype σ]
    {B : TangentCoordinates μ ν lam} {D : ConeGrading B (SmoothBasis (2*lam.size))}
    (h : SmoothGrading D) (w : Fin (2*lam.size) → σ → ℤ) (hw : ∀ i, Oriented (w i)) :
    PositiveInPlane D (smoothMap w) := by
  have hp : PositiveNormalization lam.size (restrictedCoefficient D (smoothMap w)) := by
    rw [h.restriction]
    obtain ⟨_, _, j, _, _, _, _⟩ := h
    let M := Finset.univ.val.map (smoothNormal (B.weight ∘ j))
    have ho : ∀ γ ∈ M, Oriented (smoothMap w γ) := by
      intro γ hγ
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hγ
      rw [smoothMap_normal]
      exact hw i
    have he := linear_positive_of_oriented (N := lam.size) (smoothMap w) M ho (by simp [M])
    simp only [M, Multiset.map_map, Function.comp_def, smoothMap_normal] at he
    exact he
  exact fun φ q t hq ht => hp.torusCoefficient φ q t hq ht

/-- The character formula at residual ranks `a,b` with `p = a+b+1`.
One grading `D` of the geometric tangent cone works simultaneously for every
finite set of variables, matrix chamber `c` and list `w` of normal characters.

The restricted K-polynomial is the product of the normal Euler factors and
`matrixK a b c`. This equality allows arbitrary `w`. If the exponents of each
`w i` have one weak sign, the full coefficient also satisfies `PositiveInPlane`.
Signs may differ between equations. The assertion concerns characters and
does not identify the tangent cone with the two-pivot fibre. -/
def MatrixHookCharacters (μ lam : YoungDiagram) (r l a b : ℕ) : Prop :=
  ∃ (B : TangentCoordinates μ (hookShape r l) lam)
    (v : YCoord (a+b+1) → TBasis →₀ ℤ)
    (D : ConeGrading B (GermBasis (a+b+1) (NormalIndex μ lam r l))),
    GermGrading a b v (normalList μ lam r l) D ∧
    ∀ (σ : Type) [Fintype σ] (c : Chamber σ (a+b+1)) (w : NormalIndex μ lam r l → σ → ℤ),
      restrictedCoefficient D (c.germMap w) =
        (∏ i, (1 - laurent (w i))) * matrixK a b c ∧
      ((∀ i, Oriented (w i)) → PositiveInPlane D (c.germMap w))

/-- On Schur support the hook multiplicity is the binomial coefficient
for the two residual ranks. It is at least one, so excluding multiplicity
one puts the triple in the matrix case. -/
theorem one_lt_lrCoeff_of_nontrivial (hc : 0 < _root_.lrCoeff μ (hookShape r l) lam)
    (hne : _root_.lrCoeff μ (hookShape r l) lam ≠ 1) :
    1 < _root_.lrCoeff μ (hookShape r l) lam := by
  obtain ⟨hle, hd, hsq, hH, hV⟩ := schurSupported_hook_iff.mp hc
  have eq := lrCoeff_hook_of_edges hle hsq hd (Nat.sub_add_cancel hH).symm
    (Nat.sub_add_cancel hV).symm
  rw [eq] at hc hne ⊢
  exact lt_of_le_of_ne (by exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)) (Ne.symm hne)

/-- At multiplicity greater than one, use the hook chart to choose the
grading before restricting any characters. The initial ideal hypothesis gives
the circular numerator for the two-pivot fibre. A partition of its faces
into Boolean intervals with facet upper ends then proves positivity.
The two ranks are the arm and leg lengths less the corresponding skew edges. -/
theorem matrixHookCharacters_of_initial (hc : 1 < _root_.lrCoeff μ (hookShape r l) lam)
    (ha : a = r - skewHEdges μ lam) (hb : b = l - skewVEdges μ lam)
    (hi : PivotSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b)) :
    MatrixHookCharacters μ lam r l a b := by
  obtain ⟨A, B, v, D, hg, h⟩ := hook_germ_grading hc ha hb
  obtain ⟨_, hd, _⟩ := schurSupported_hook_iff.mp (lt_trans zero_lt_one hc)
  have hs : lam.size = μ.size + (hookShape r l).size := by rw [size_hookShape]; omega
  refine ⟨B, v, D, h, ?_⟩
  intro σ _ c w
  refine ⟨h.restriction hs hg.1 hg.2.1 (pivotSquarefreeInitial_iff.mp hi).1 c w, ?_⟩
  intro hw φ q t hq ht
  exact (h.restricted_positive hg hi hp c w hw).torusCoefficient φ q t hq ht

/-- **Refined equivariant nonnegativity for a hook as second input.**
For `ν = (1+r,1^l)` and output size `N`, the ordinary Littlewood–Richardson
coefficient distinguishes three cases.

* Off support, the equivariant coefficient vanishes for every grading.
* At multiplicity one, a smooth grading gives `2N` linear Euler factors.
* At larger multiplicity, `MatrixHookCharacters` gives the normal Euler
  factors and the circular K-polynomial at the two residual ranks.

In either supported case the grading is chosen once. For oriented equation
characters and the stated chambers, the coefficient is zero or its signed
Laurent normalization has a mixed difference expansion of order `2N`.
The assertion is about the sum over all contributions to the coefficient. -/
def RefinedHookNonnegativity (μ lam : YoungDiagram) (r l : ℕ) : Prop :=
  (¬ 0 < _root_.lrCoeff μ (hookShape r l) lam) ∧
    (∀ (σ L : Type) [Fintype σ] (B : TangentCoordinates μ (hookShape r l) lam)
      (D : ConeGrading B L) (φ : QQt →+* Rat σ) (u : (L →₀ ℤ) →+ (σ → ℤ)),
      torusCoefficient D φ u = 0) ∨
  _root_.lrCoeff μ (hookShape r l) lam = 1 ∧
    (∃ (B : TangentCoordinates μ (hookShape r l) lam) (D : ConeGrading B (SmoothBasis (2*lam.size))),
      SmoothGrading D ∧ ∀ (σ : Type) [Fintype σ] (w : Fin (2*lam.size) → σ → ℤ),
        restrictedCoefficient D (smoothMap w) = (∏ i, (1 - laurent (w i))) ∧
        ((∀ i, Oriented (w i)) → PositiveInPlane D (smoothMap w))) ∨
  1 < _root_.lrCoeff μ (hookShape r l) lam ∧
    MatrixHookCharacters μ lam r l (r - skewHEdges μ lam) (l - skewVEdges μ lam)

/-- **Reduction for all hooks, including rows and columns.** The Horn
criterion treats vanishing and smoothness treats multiplicity one. Only the
last case needs the two uniform inputs, since then both residual ranks are
positive. They are the squarefree initial ideal of the scheme fibre and a
Boolean interval partition of the ordinary circular faces. Applying them
after the chart construction gives the assertion for all `μ, lam, r, l`. -/
theorem refinedHookNonnegativity_of_initial
    (hi : ∀ a b : ℕ, 0 < a → 0 < b → PivotSquarefreeInitial a b)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → FacetIntervals (circularFacets a b))
    (μ lam : YoungDiagram) (r l : ℕ) : RefinedHookNonnegativity μ lam r l := by
  by_cases hc : 0 < _root_.lrCoeff μ (hookShape r l) lam
  · right
    by_cases h1 : _root_.lrCoeff μ (hookShape r l) lam = 1
    · obtain ⟨B, D, h⟩ := exists_smoothGrading h1
      exact Or.inl ⟨h1, B, D, h, fun _ _ w => ⟨h.restriction w, h.positiveInPlane w⟩⟩
    · have h := one_lt_lrCoeff_of_nontrivial hc h1
      obtain ⟨ha,hb⟩ := positive_ranks_of_nontrivial hc h1 rfl rfl
      exact Or.inr ⟨h, matrixHookCharacters_of_initial h rfl rfl (hi _ _ ha hb) (hp _ _ ha hb)⟩
  · exact Or.inl ⟨hc, fun _ _ _ _ D φ u => hook_torusCoefficient_zero D φ u hc⟩

end SymFun.HookRibbon.Characters
