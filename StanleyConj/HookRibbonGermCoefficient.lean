import StanleyConj.HookRibbonGermTorus

/-!
# The refined coefficient for a stabilized matrix germ

The enlarged torus can be evaluated in any matrix chamber and with
arbitrary independent monomials on the linear equations. On each matrix
weight we check the restriction to the variables of the chamber. This
includes both pivots. The geometric coefficient then has the Euler
product of the linear equations times the circular K-polynomial.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial Circular

variable {p a b : ℕ} {σ E : Type}

/-- The chamber exponent of an ordinary monomial in hook variables. -/
def Chamber.monomialWeight (c : Chamber σ p) (m : HookVar p →₀ ℕ) (i : σ) : ℤ :=
  (∑ v, m v • c.exponent v : σ →₀ ℕ) i

/-- Matrix rows have character `Y_i⁻¹`, columns have character `X_j`
and the loop character is the ratio of the two plane characters. -/
def Chamber.matrixAxis (c : Chamber σ p) : GBasis p → σ → ℤ
  | .row i => -c.monomialWeight (yExp i)
  | .col j => c.monomialWeight (xExp j)
  | .beta => (fun i => (c.exponent .q i : ℤ)) - (fun i => (c.exponent .t i : ℤ))

/-- Extend the row, column and loop exponents to the matrix lattice. -/
def Chamber.matrixMap (c : Chamber σ p) : Wt p →+ (σ → ℤ) :=
  (Finsupp.linearCombination ℤ c.matrixAxis).toAddMonoidHom

/-- Restrict to a matrix chamber and prescribe a separate integral
exponent vector for each linear equation. Free coordinates that have
only the physical grading contribute no factor to the numerator. -/
def Chamber.germMap (c : Chamber σ p) (r : E → σ → ℤ) :
    (GermBasis p E →₀ ℤ) →+ (σ → ℤ) :=
  let extra := (extraSplit p E).toLinearMap.toAddMonoidHom.comp
    ((AddMonoidHom.snd _ _).comp (physicalSplit p E).toLinearMap.toAddMonoidHom)
  (c.matrixMap.comp ((AddMonoidHom.fst _ _).comp extra)) +
    (Finsupp.linearCombination ℤ r).toAddMonoidHom.comp ((AddMonoidHom.snd _ _).comp extra)

/-- Evaluation sends each tagged linear equation to the prescribed
character, independently of all the matrix variables. -/
theorem Chamber.germMap_normal (c : Chamber σ p) (r : E → σ → ℤ)
    (n : E → TBasis →₀ ℤ) (i : E) :
    c.germMap r (germNormal p n i) = r i := by
  simp [germMap, germNormal]

/-- On a matrix coordinate the evaluation is determined by `wY`.
The physical degree may be unrelated to the chamber degrees. -/
theorem Chamber.germMap_weight (c : Chamber σ (a+b+1)) (r : E → σ → ℤ)
    (v : YCoord (a+b+1) → TBasis →₀ ℤ) (y : YCoord (a+b+1)) :
    c.germMap r (germWeights a b E v y) = c.matrixMap (wY a b y) := by
  simp [germMap, germWeights]

variable [Fintype σ]

/-- Signed multiples of a character correspond to integral powers. -/
theorem laurent_zsmul (m : σ → ℤ) (k : ℤ) : laurent (k • m) = laurent m ^ k := by
  simp only [laurent, Pi.smul_apply, smul_eq_mul, mul_comm k, zpow_mul, Finset.prod_zpow]

/-- The Laurent character of the opposite vector is the inverse. -/
theorem laurent_neg (m : σ → ℤ) : laurent (-m) = (laurent m)⁻¹ := by
  simp [laurent, zpow_neg, Finset.prod_inv_distrib]

/-- The chamber exponent evaluates to the specified ordinary monomial. -/
theorem Chamber.laurent_monomialWeight (c : Chamber σ p) (m : HookVar p →₀ ℕ) :
    laurent (c.monomialWeight m) = mono c.values m := by
  unfold monomialWeight values
  rw [laurent_nat, mono_character]

/-- The matrix restriction agrees with the circular character on every
weight, including determinant weights and arbitrary negative powers. -/
theorem Chamber.laurent_matrixMap (c : Chamber σ p) (γ : Wt p) :
    laurent (c.matrixMap γ) =
      matrixCharacter (c.values .q / c.values .t) (nodeXU c.values) (nodeYU c.values) γ := by
  have h := c.admissible.distinct
  induction γ using Finsupp.induction_linear with
  | zero => simp [laurent, matrixCharacter]
  | add x y hx hy =>
    rw [map_add, laurent_add, hx, hy, matrixCharacter_add h.beta h.X_ne h.Y_ne]
  | single i k =>
    simp only [matrixMap, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single,
      laurent_zsmul, matrixCharacter]
    rw [Finsupp.prod_single_index (by simp)]
    cases i with
    | row i => rw [matrixAxis, laurent_neg, laurent_monomialWeight]; rfl
    | col j => rw [matrixAxis, laurent_monomialWeight]; rfl
    | beta =>
      rw [matrixAxis, sub_eq_add_neg, laurent_add, laurent_neg, laurent_nat, laurent_nat]
      simp only [values, div_eq_mul_inv]


variable {μ ν lam : YoungDiagram} {A B : TangentCoordinates μ ν lam} [Fintype E]
  {v : YCoord (a+b+1) → TBasis →₀ ℤ} {n : E → TBasis →₀ ℤ}
  {D : ConeGrading B (GermBasis (a+b+1) E)}

/-- **Character formula in a matrix chamber.** If the pivot fibre has
the stated ideal, restriction of the constructed torus gives precisely
the circular K-polynomial times the Euler factors of the equations.
There is no orientation hypothesis on these factors for the identity. -/
theorem GermGrading.restriction (h : GermGrading a b v n D)
    (hs : lam.size = μ.size + ν.size) (hv : ∀ i, v i .deg = 1)
    (hJ : IsHomogeneousIdeal v (tangentConeIdeal (Yideal a b))) (hZ : PivotFibre a b)
    (c : Chamber σ (a+b+1)) (r : E → σ → ℤ) :
    restrictedCoefficient D (c.germMap r) =
      (∏ i : E, (1 - laurent (r i))) * matrixK a b c := by
  classical
  have hg := germWeights_homogeneous a b E v hJ
  have hpos := germWeights_positive a b E v hv
  rw [restrictedCoefficient, ite_eq_left hs]
  change evaluate (c.germMap r) (kPoly D.weight B.coneIdeal) = _
  rw [h.2, evaluate_altSumM _ _ _ (kPoly_support_finite _ hpos _ hg),
    evaluate_tangentCone_Y_of_weights _ _ c hpos hg (fun i => by
      rw [Chamber.germMap_weight, Chamber.laurent_matrixMap]) (vRegular_of_pivotFibre hZ) hZ]
  simp only [Multiset.map_map, Function.comp_def, Chamber.germMap_normal]
  rfl

/-- For a stabilized matrix germ the character formula yields a
positive normalization for every oriented assignment to the equations.
The initial ideal and the interval partition are hypotheses. They are
proved in all ranks as `pivotSquarefreeInitial_holds` and
`circularIntervals_holds`. -/
theorem GermGrading.restricted_positive (h : GermGrading a b v n D)
    (hg : StabilizedGerm A a b v n) (hi : PivotSquarefreeInitial a b)
    (hp : FacetIntervals (circularFacets a b)) (c : Chamber σ (a+b+1))
    (r : E → σ → ℤ) (hr : ∀ i, Oriented (r i)) :
    PositiveNormalization lam.size (restrictedCoefficient D (c.germMap r)) := by
  classical
  by_cases hs : lam.size = μ.size + ν.size
  · obtain ⟨hZ, hI⟩ := pivotSquarefreeInitial_iff.mp hi
    rw [h.restriction hs hg.1 hg.2.1 hZ]
    let M := Finset.univ.val.map (germNormal (a+b+1) n)
    have ho : ∀ γ ∈ M, Oriented (c.germMap r γ) := by
      intro γ hγ
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hγ
      rw [Chamber.germMap_normal]
      exact hr i
    have he := matrixK_positive_of_oriented (N := lam.size) (c.germMap r) M c hI hp ho
      (by simpa [M] using hg.count hs)
    simp only [M, Multiset.map_map, Function.comp_def, Chamber.germMap_normal] at he
    exact he
  · left
    simp [restrictedCoefficient, hs]

/-- In independent plane variables the signed monomial of Claim K
preserves the normalization of the restricted cone character. -/
theorem GermGrading.positive (h : GermGrading a b v n D)
    (hg : StabilizedGerm A a b v n) (hi : PivotSquarefreeInitial a b)
    (hp : FacetIntervals (circularFacets a b)) (c : Chamber σ (a+b+1))
    (r : E → σ → ℤ) (hr : ∀ i, Oriented (r i)) (ι : Fin 2 ↪ σ) :
    PositiveNormalization lam.size (torusCoefficient D (planeMap ι) (c.germMap r)) := by
  exact (h.restricted_positive hg hi hp c r hr).independent ι

omit [Fintype σ] in
/-- **A single geometric grading for every chamber.** With positive
residual ranks the same ambient torus works for every choice of
variables, oriented characters and plane axes. The specialization
formula and positivity refer to the very same cone grading. -/
theorem StabilizedGerm.equivariant (hg : StabilizedGerm A a b v n)
    (ha : 0 < a) (hb : 0 < b) (hs : lam.size = μ.size + ν.size)
    (hi : PivotSquarefreeInitial a b) (hp : FacetIntervals (circularFacets a b)) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (GermBasis (a+b+1) E)),
      GermGrading a b v n D ∧
      ∀ (τ : Type) [Fintype τ] (c : Chamber τ (a+b+1)) (r : E → τ → ℤ),
        restrictedCoefficient D (c.germMap r) = (∏ i : E, (1 - laurent (r i))) * matrixK a b c ∧
        ((∀ i, Oriented (r i)) → ∀ ι : Fin 2 ↪ τ,
          PositiveNormalization lam.size (torusCoefficient D (planeMap ι) (c.germMap r))) := by
  obtain ⟨B, D, h⟩ := hg.grading ha hb
  refine ⟨B, D, h, ?_⟩
  intro τ _ c r
  exact ⟨h.restriction hs hg.1 hg.2.1 (pivotSquarefreeInitial_iff.mp hi).1 c r,
    h.positive hg hi hp c r⟩

end SymFun.HookRibbon.Characters
