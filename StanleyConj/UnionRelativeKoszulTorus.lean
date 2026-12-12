import StanleyConj.UnionOrderedChartTorus

/-!
# The torus action on the relative ordered Koszul complex

Over a moving base, coordinate directions and coefficient maps both transform
semilinearly. Conjugation therefore acts on alternating forms over the base
ring and intertwines their coordinate differential.
-/

open MvPolynomial UnionCorr.Window.AidealAux
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

variable {η R : Type*} [Fintype η] [CommRing R] [Algebra ℂ R]
variable (b : (TBasis → ℂˣ) →* (R →ₐ[ℂ] R))
local notation "T" => (TBasis → ℂˣ)
local notation "V" => ((η × Fin 2) →₀ R)

/-- Translating a linear combination of plane directions scales each
coordinate by its character and acts on its coefficient by the base action. -/
def orderedDirectionTorus : Representation ℂ T V where
  toFun τ := {
    toFun := fun v => Finsupp.equivFunOnFinite.symm fun i =>
      (chiU (orderedPlaneWeight i) τ : ℂ) • b τ (v i)
    map_add' := fun v w => by ext i; simp [smul_add]
    map_smul' := fun c v => by ext i; simpa using smul_comm (chiU (orderedPlaneWeight i) τ : ℂ) c (b τ (v i)) }
  map_one' := by ext v i; simp [chiU_one]
  map_mul' τ υ := by
    apply LinearMap.ext
    intro v
    ext i
    simp [Module.End.mul_apply, chiU_mul, smul_smul]

/-- The direction action scales a base multiple semilinearly. Its
inverse cancels the coefficient action when pulling back an alternating form. -/
theorem orderedDirectionTorus_smul (τ : T) (r : R) (v : V) :
    orderedDirectionTorus b τ (r • v) = b τ r • orderedDirectionTorus b τ v := by
  ext i
  simp [orderedDirectionTorus, Algebra.smul_def, mul_left_comm]

variable {I J : Ideal (MvPolynomial (η × Fin 2) R)}
variable (hI : ∀ τ, I ≤ I.comap (orderedFamilyScale η (b τ) τ))
variable (hJ : ∀ τ, J ≤ J.comap (orderedFamilyScale η (b τ) τ))
local notation "M" => MvPolynomial (η × Fin 2) R ⧸ I
local notation "N" => MvPolynomial (η × Fin 2) R ⧸ J
local notation "sM" => orderedFamilyQuotientTorus η b I hI
local notation "sN" => orderedFamilyQuotientTorus η b J hJ
local notation "D" => orderedDirectionTorus (η := η) b

omit [Fintype η] in
/-- Conjugation of base-linear coefficient maps is a complex-linear
torus representation, also when the torus acts nontrivially on the base. -/
def orderedFamilyHomTorus : Representation ℂ T (M →ₗ[R] N) where
  toFun τ := {
    toFun := orderedFamilyHomScale b hI hJ τ
    map_add' := fun f g => LinearMap.ext fun x => (sN τ).map_add _ _
    map_smul' := fun c f => LinearMap.ext fun x => (sN τ).toLinearMap.map_smul c _ }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change sN 1 (f (sM (1 : T)⁻¹ x)) = f x
    simp
  map_mul' τ υ := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change sN (τ * υ) (f (sM (τ * υ)⁻¹ x)) = sN τ (sN υ (f (sM υ⁻¹ (sM τ⁻¹ x))))
    rw [mul_inv_rev, map_mul, map_mul]
    rfl

local notation "H" => orderedFamilyHomTorus b hI hJ

omit [Fintype η] in
/-- Scalar multiplication of a coefficient map transforms by the
corresponding scalar on the translated affine base. -/
theorem orderedFamilyHomTorus_smul (τ : T) (r : R) (f : M →ₗ[R] N) :
    H τ (r • f) = b τ r • H τ f :=
  LinearMap.ext fun _ => orderedFamilyQuotientTorus_smul η b J hJ τ r _

/-- The relative torus representation on base-multilinear alternating
forms. It translates the coefficient map and pulls every direction back
by the inverse torus element, so that base multilinearity is preserved. -/
def orderedFamilyFormTorus (n : ℕ) : Representation ℂ T (V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) where
  toFun τ := {
    toFun := fun a => {
      toFun := fun v => H τ (a ((D τ⁻¹) ∘ v))
      map_update_add' := by
        intro _ v i x y
        simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
      map_update_smul' := by
        intro _ v i r x
        simp only [Function.comp_update, orderedDirectionTorus_smul, AlternatingMap.map_update_smul,
          orderedFamilyHomTorus_smul]
        change (b τ * b τ⁻¹) r • _ = r • _
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      map_eq_zero_of_eq' := by
        intro v i j hij hne
        rw [a.map_eq_zero_of_eq _ (congrArg (D τ⁻¹) hij) hne, map_zero] }
    map_add' := fun a c => AlternatingMap.ext fun v => (H τ).map_add _ _
    map_smul' := fun r a => AlternatingMap.ext fun v => (H τ).map_smul r _ }
  map_one' := by
    apply LinearMap.ext
    intro a
    exact AlternatingMap.ext fun v => by change H 1 (a ((D (1 : T)⁻¹) ∘ v)) = a v; simp; rfl
  map_mul' τ υ := by
    apply LinearMap.ext
    intro a
    apply AlternatingMap.ext
    intro v
    change H (τ * υ) (a ((D (τ * υ)⁻¹) ∘ v)) = H τ (H υ (a ((D υ⁻¹) ∘ (D τ⁻¹) ∘ v)))
    rw [mul_inv_rev, map_mul, map_mul]
    rfl

omit [Algebra ℂ R] in
/-- A relative coordinate Koszul operator is the sum of the individual
coordinate commutators with coefficients given by the direction vector. -/
private theorem coordinateKoszulAction_eq_sum (v : V) (f : M →ₗ[R] N) :
    coordinateKoszulAction M N v f = ∑ i, v i • coordinateKoszulD₀ M N f i := by
  classical
  apply LinearMap.ext
  intro x
  rw [coordinateKoszulAction_apply, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finset.sum_smul, map_sum, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_assoc, smul_assoc, map_smul, ← smul_sub]
  rfl

/-- Translating the direction and conjugating the coefficient map
intertwine the full relative coordinate operator over any equivariant base. -/
theorem orderedFamilyHomTorus_koszulAction (τ : T) (v : V) (f : M →ₗ[R] N) :
    H τ (coordinateKoszulAction M N v f) = coordinateKoszulAction M N (D τ v) (H τ f) := by
  rw [coordinateKoszulAction_eq_sum, map_sum, coordinateKoszulAction_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [orderedFamilyHomTorus_smul]
  change b τ (v i) • orderedFamilyHomScale b hI hJ τ _ = _ • _
  rw [orderedFamilyHomScale_coordinate, smul_smul]
  apply congrArg (· • coordinateKoszulD₀ M N (H τ f) i)
  change _ = (chiU (orderedPlaneWeight i) τ : ℂ) • b τ (v i)
  rw [Algebra.smul_def, mul_comm]

/-- In every degree the relative torus action commutes with the Koszul
differential on alternating forms. Each signed term translates the
omitted coordinate and conjugates the corresponding coefficient map. -/
theorem orderedFamilyFormTorus_differential (τ : T) (n : ℕ) (a : V [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)) :
    orderedFamilyFormTorus b hI hJ (n+1) τ (koszulCochainDifferential (coordinateKoszulAction M N) n a) =
      koszulCochainDifferential (coordinateKoszulAction M N) n (orderedFamilyFormTorus b hI hJ n τ a) := by
  apply AlternatingMap.ext
  intro v
  change H τ (koszulCochainDifferential _ n a ((D τ⁻¹) ∘ v)) = _
  simp only [koszulCochainDifferential_apply, map_sum, LinearMap.map_smul_of_tower]
  apply Finset.sum_congr rfl
  intro i _
  rw [orderedFamilyHomTorus_koszulAction]
  simp only [Function.comp_apply, Representation.self_inv_apply]
  rfl

section Blocks
variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "Y" => ι ⊕ κ
local notation "Vb" => ((Y × Fin 2) →₀ R)
local notation "Io" => orderedSpectrumFibreIdeal lam Y p
local notation "Ji" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂

/-- Permuting the two blocks and translating the relative direction
vector commute, since a label permutation fixes its plane direction. -/
private theorem orderedDirectionTorus_permute (τ : T) (g : Equiv.Perm ι × Equiv.Perm κ) (v : Vb) :
    orderedDirectionTorus b τ (permuteDirections g v) = permuteDirections g (orderedDirectionTorus b τ v) := by
  let e := (g.1.sumCongr g.2).prodCongr (Equiv.refl (Fin 2))
  ext i
  change (chiU (orderedPlaneWeight i) τ : ℂ) • b τ (Finsupp.mapDomain e v i) =
    Finsupp.mapDomain e (orderedDirectionTorus b τ v) i
  rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply]
  rfl

omit [Fintype η] in
/-- A label permutation on an ordered quotient commutes with simultaneous
scaling of its coefficients and plane variables. -/
private theorem orderedFamilyQuotientTorus_relabel (e : Equiv.Perm η) (r : M ≃ₐ[R] M)
    (hr : ∀ f : MvPolynomial (η × Fin 2) R,
      r (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (rename (fun v => (e v.1, v.2)) f))
    (τ : T) (x : M) : sM τ (r x) = r (sM τ x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hr]
  change Ideal.Quotient.mk I (orderedFamilyScale η (b τ) τ (rename _ f)) =
    r (Ideal.Quotient.mk I (orderedFamilyScale η (b τ) τ f))
  rw [hr, orderedFamilyScale_rename]

set_option maxHeartbeats 1000000 in
/-- The relative torus acts on the block-invariant term in every degree.
Simultaneous relabelling commutes with geometric scaling on all arguments
and on both ordered algebras. -/
def orderedFamilyInvariantTorus
    (ho : ∀ τ : T, Io ≤ (Io).comap (orderedFamilyScale Y (b τ) τ))
    (hi : ∀ τ : T, Ji ≤ (Ji).comap (orderedFamilyScale Y (b τ) τ)) (n : ℕ) :
    Representation ℂ T (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) := by
  refine (orderedFamilyFormTorus b ho hi n).subrepresentation
    ((orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n).restrictScalars ℂ) ?_
  intro τ a ha g v x
  let e := g.1.sumCongr g.2
  let s := orderedFamilyQuotientTorus Y b Io ho
  let t := orderedFamilyQuotientTorus Y b Ji hi
  let d := orderedDirectionTorus (η := Y) b
  let r := orderedSpectrumFibreRelabel e p
  let u := orderedSpectrumFibreProductRelabel g p₁ p₂
  have hr (w) : s τ⁻¹ (r w) = r (s τ⁻¹ w) :=
    orderedFamilyQuotientTorus_relabel b ho e r (orderedSpectrumFibreRelabel_mk e p) _ w
  have hu (w) : t τ (u w) = u (t τ w) :=
    orderedFamilyQuotientTorus_relabel b hi e u (orderedSpectrumFibreProductRelabel_mk g p₁ p₂) _ w
  change t τ (a (fun j => d τ⁻¹ (permuteDirections g (v j))) (s τ⁻¹ (r x))) =
    u (t τ (a (fun j => d τ⁻¹ (v j)) (s τ⁻¹ x)))
  have hperm (w : Vb) : d τ⁻¹ (permuteDirections g w) = permuteDirections g (d τ⁻¹ w) :=
    orderedDirectionTorus_permute b τ⁻¹ g w
  simp_rw [hperm]
  rw [hr]
  exact (congrArg (t τ) (ha g _ _)).trans (hu _)

/-- The differential of the block-invariant relative complex is
equivariant in every degree on any affine base carrying the geometric
actions on the output and the ordered input product. -/
theorem orderedFamilyInvariantTorus_differential
    (ho : ∀ τ : T, Io ≤ (Io).comap (orderedFamilyScale Y (b τ) τ))
    (hi : ∀ τ : T, Ji ≤ (Ji).comap (orderedFamilyScale Y (b τ) τ)) (τ : T) (n : ℕ)
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) :
    orderedFamilyInvariantTorus (ι := ι) (κ := κ) b p p₁ p₂ ho hi (n+1) τ
        (orderedFibreInvariantDifferential p p₁ p₂ n a) =
      orderedFibreInvariantDifferential p p₁ p₂ n (orderedFamilyInvariantTorus (ι := ι) (κ := κ) b p p₁ p₂ ho hi n τ a) :=
  Subtype.ext (orderedFamilyFormTorus_differential b ho hi τ n a.val)

/-- On the invariant degree-zero term of the actual relative complex,
the normalized trace transforms by the geometric action on its base. -/
theorem orderedFamilyInvariantTorus_traceZero
    (ho : ∀ τ : T, Io ≤ (Io).comap (orderedFamilyScale Y (b τ) τ))
    (hi : ∀ τ : T, Ji ≤ (Ji).comap (orderedFamilyScale Y (b τ) τ)) (τ : T) (d : ℕ)
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0) :
    orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ d
      (orderedFamilyInvariantTorus (ι := ι) (κ := κ) b p p₁ p₂ ho hi 0 τ a) =
      b τ (orderedFamilyTraceZeroCochain (ι := ι) (κ := κ) p p₁ p₂ d a) := by
  change orderedFamilyTraceAtOne (ι := ι) (κ := κ) p p₁ p₂ d
    (orderedFamilyHomScale b ho hi τ (a.val ((orderedDirectionTorus b τ⁻¹) ∘ 0))) = _
  have hz : ((orderedDirectionTorus (η := Y) b τ⁻¹) ∘ (0 : Fin 0 → Vb)) = 0 := Subsingleton.elim _ _
  rw [hz]
  exact orderedFamilyTraceAtOne_equivariant p p₁ p₂ b τ d ho hi _

end Blocks

section Monomial
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (μ ν lam : YoungDiagram)
local notation "Z" => (1 : (TBasis → ℂˣ) →* (ℂ →ₐ[ℂ] ℂ))
local notation "Y" => ι ⊕ κ
local notation "p" => monomialChartPoint lam
local notation "p₁" => monomialChartPoint μ
local notation "p₂" => monomialChartPoint ν
local notation "Io" => orderedSpectrumFibreIdeal lam Y p
local notation "Ji" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂

/-- Scaling preserves the monomial output fibre over the trivial complex
base because every border entry of its chart point vanishes. -/
theorem monomialOrderedOutput_stable (ρ : YoungDiagram) (η : Type*) [Fintype η] (τ : T) :
    let I := orderedSpectrumFibreIdeal ρ η (monomialChartPoint ρ)
    I ≤ I.comap (orderedFamilyScale η (Z τ) τ) := by
  apply orderedFamilyScale_preserves
  intro v
  simp [monomialChartPoint_coordinate]

/-- The ordered input product at a monomial triple is stable under the
same plane action, including when the two input supports coincide. -/
theorem monomialOrderedInputs_stable (τ : T) :
    Ji ≤ (Ji).comap (orderedFamilyScale Y (Z τ) τ) := by
  apply orderedFamilyScale_preserves_product <;> intro v <;> simp [monomialChartPoint_coordinate]

/-- At the trivial complex base the semilinear direction action is the
plane scaling used in the fixed-fibre trace calculation. -/
private theorem orderedDirectionTorus_at_field (t : PlaneTorus) :
    orderedDirectionTorus (η := η) Z (planeTorusParameter t) = planeDirectionRepresentation η t := by
  classical
  apply (Finsupp.basisSingleOne : Module.Basis (η × Fin 2) ℂ _).ext
  intro i
  change orderedDirectionTorus (η := η) Z (planeTorusParameter t) (Finsupp.single i 1) =
    Finsupp.linearCombination ℂ (fun v : η × Fin 2 => (t v.2 : ℂ) • Finsupp.single v 1) (Finsupp.single i 1)
  rw [Finsupp.linearCombination_single, one_smul]
  ext j
  change (chiU (orderedPlaneWeight j) (planeTorusParameter t) : ℂ) • (Finsupp.single i (1 : ℂ)) j = (t i.2 : ℂ) • (Finsupp.single i (1 : ℂ)) j
  by_cases h : i = j
  · subst j
    obtain ⟨a, d⟩ := i
    fin_cases d <;> simp [orderedPlaneWeight, dirWt, planeTorusParameter, chiU]
  · simp [Finsupp.single_eq_of_ne' h]

omit [Fintype η] in
/-- On a homogeneous complex quotient the relative quotient action at a
plane parameter agrees with the fixed-fibre action on every element. -/
private theorem orderedFamilyQuotientTorus_at_field {I : Ideal (MvPolynomial (η × Fin 2) ℂ)}
    (hg : Geo.IsHomogeneousIdeal orderedPlaneWeight I)
    (hs : ∀ τ, I ≤ I.comap (orderedFamilyScale η (Z τ) τ))
    (t : PlaneTorus) (x : MvPolynomial (η × Fin 2) ℂ ⧸ I) :
    orderedFamilyQuotientTorus η Z I hs (planeTorusParameter t) x = orderedQuotientTorus I hg t x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [orderedQuotientTorus_mk]
  change Ideal.Quotient.mk I (orderedFamilyScale η (AlgHom.id ℂ ℂ) (planeTorusParameter t) f) = _
  rw [orderedFamilyScale_at_field]

/-- On the complex monomial fibre the relative torus acts in every
block-invariant Koszul degree by exactly the cochain action used to
compute the Tor Euler character. -/
theorem orderedFamilyInvariantTorus_at_monomial (n : ℕ) (t : PlaneTorus) :
    orderedFamilyInvariantTorus (ι := ι) (κ := κ) Z p p₁ p₂ (monomialOrderedOutput_stable lam Y)
      (monomialOrderedInputs_stable (ι := ι) (κ := κ) μ ν) n (planeTorusParameter t) =
      fixedInvariantCochainTorus (ι := ι) (κ := κ) μ ν lam n t := by
  let ho := monomialOrderedOutput_stable lam Y
  let hi := monomialOrderedInputs_stable (ι := ι) (κ := κ) μ ν
  let U := orderedQuotientTorus Io (orderedSpectrumFibreIdeal_homogeneous lam Y)
  let W := orderedQuotientTorus Ji (orderedSpectrumFibreProductIdeal_homogeneous μ ν ι κ)
  have hinv : (planeTorusParameter t)⁻¹ = planeTorusParameter t⁻¹ := by
    funext k
    cases k <;> simp [planeTorusParameter]
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro x
  change orderedFamilyQuotientTorus Y Z Ji hi (planeTorusParameter t)
      (a.val (fun j => orderedDirectionTorus Z (planeTorusParameter t)⁻¹ (v j))
        (orderedFamilyQuotientTorus Y Z Io ho (planeTorusParameter t)⁻¹ x)) =
    W t (a.val (fun j => planeDirectionRepresentation Y t⁻¹ (v j)) (U t⁻¹ x))
  simp_rw [hinv, orderedDirectionTorus_at_field]
  rw [orderedFamilyQuotientTorus_at_field (orderedSpectrumFibreIdeal_homogeneous lam Y),
    orderedFamilyQuotientTorus_at_field (orderedSpectrumFibreProductIdeal_homogeneous μ ν ι κ)]

end Monomial


end
end UnionCorr.Isospectral
