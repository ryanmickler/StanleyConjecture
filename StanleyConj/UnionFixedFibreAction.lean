import StanleyConj.UnionFixedFibreGrading
import StanleyConj.WGAChartIso

/-!
# The plane torus on the ordered fixed-point complex

The two coordinate characters act simultaneously on the ordered algebras and
on the directions in the Koszul complex. Conjugation on the coefficient Hom
and inverse action on the arguments give the action on an alternating cochain.
This is the grading convention of the ordered plane before evaluating its two
characters in the variables of Appendix C.
-/

open MvPolynomial Geo UnionCorr.Window.AidealAux CategoryTheory

namespace UnionCorr.Isospectral
noncomputable section

/-- The two factors of the plane torus independently scale the two labelled coordinates. -/
abbrev PlaneTorus := Fin 2 → ℂˣ

/-- On the existing chart weight lattice the plane torus acts trivially
in the auxiliary total-degree coordinate. -/
def planeTorusParameter (t : PlaneTorus) : TBasis → ℂˣ
  | .e1 => t 0
  | .e2 => t 1
  | .deg => 1

variable {η : Type*}
local notation "B" => MvPolynomial (η × Fin 2) ℂ

/-- Pullback under scaling of all ordered points multiplies each coordinate
by its plane character, independently of its label. -/
def orderedPlaneScale (t : PlaneTorus) : B →ₐ[ℂ] B := aeval fun v => C (t v.2 : ℂ) * X v

/-- A weight-homogeneous polynomial is an eigenvector under simultaneous
scaling of all labels, with eigenvalue given by its weight. -/
theorem orderedPlaneScale_homogeneous (t : PlaneTorus) {f : B} {γ : TBasis →₀ ℤ}
    (hf : IsWeightedHomogeneous orderedPlaneWeight f γ) :
    orderedPlaneScale t f = (chiU γ (planeTorusParameter t) : ℂ) • f := by
  apply MvPolynomial.funext
  intro z
  have he : (aeval z).comp (orderedPlaneScale t) =
      aeval (torusAct orderedPlaneWeight (planeTorusParameter t) z) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨v,d⟩
    fin_cases d <;> simp [orderedPlaneScale, torusAct, orderedPlaneWeight, chiU, dirWt, planeTorusParameter]
  change (aeval z) (orderedPlaneScale t f) = _
  rw [← AlgHom.comp_apply, he, aeval_eq_eval, WGA.ChartNum.eval_torusAct_of_hom _ _ _ hf,
    MvPolynomial.smul_eq_C_mul, map_mul, eval_C]

/-- Scaling by the plane torus preserves the equations of any homogeneous
ordered quotient, including nonreduced fibres. -/
private theorem orderedPlaneScale_preserves (I : Ideal B) (hI : IsHomogeneousIdeal orderedPlaneWeight I)
    (t : PlaneTorus) : I ≤ I.comap (orderedPlaneScale t) := by
  classical
  intro f hf
  change orderedPlaneScale t f ∈ I
  rw [← finsum_weightedHomogeneousComponent orderedPlaneWeight f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f), map_sum]
  apply Ideal.sum_mem
  intro γ _
  rw [orderedPlaneScale_homogeneous t (weightedHomogeneousComponent_mem _ _ _)]
  exact Submodule.smul_of_tower_mem I _ (hI f hf γ)

/-- The action of the two-dimensional torus on a homogeneous ordered quotient.
The generators are the classes of the individual labelled coordinates. -/
def orderedQuotientTorus (I : Ideal B) (hI : IsHomogeneousIdeal orderedPlaneWeight I) :
    Representation ℂ PlaneTorus (B ⧸ I) where
  toFun t := (Ideal.quotientMapₐ I (orderedPlaneScale t) (orderedPlaneScale_preserves I hI t)).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (orderedPlaneScale 1 f) = Ideal.Quotient.mk I f
    have he : (orderedPlaneScale (η := η) 1) = AlgHom.id ℂ B := by
      apply MvPolynomial.algHom_ext
      intro v
      simp [orderedPlaneScale]
    rw [he]
    rfl
  map_mul' t u := by
    apply LinearMap.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I (orderedPlaneScale (t*u) f) = Ideal.Quotient.mk I (orderedPlaneScale t (orderedPlaneScale u f))
    have he : orderedPlaneScale (η := η) (t*u) = (orderedPlaneScale t).comp (orderedPlaneScale u) := by
      apply MvPolynomial.algHom_ext
      intro v
      simp [orderedPlaneScale, mul_left_comm, mul_comm]
    rw [he]
    rfl

/-- Each torus element acts by an algebra automorphism on the entire ordered
quotient, preserving its unit and its multiplication trace. -/
def orderedQuotientTorusEquiv (I : Ideal B) (hI : IsHomogeneousIdeal orderedPlaneWeight I)
    (t : PlaneTorus) : (B ⧸ I) ≃ₐ[ℂ] (B ⧸ I) :=
  let r := orderedQuotientTorus I hI
  AlgEquiv.ofBijective (Ideal.quotientMapₐ I (orderedPlaneScale t) (orderedPlaneScale_preserves I hI t))
    ⟨(show Function.LeftInverse (r t⁻¹) (r t) from r.inv_self_apply t).injective,
     (show Function.RightInverse (r t⁻¹) (r t) from r.self_inv_apply t).surjective⟩

/-- On polynomial representatives the quotient action scales the original
labelled variables, before quotienting by the fibre equations. -/
theorem orderedQuotientTorus_mk (I : Ideal B) (hI : IsHomogeneousIdeal orderedPlaneWeight I)
    (t : PlaneTorus) (f : B) : orderedQuotientTorus I hI t (Ideal.Quotient.mk I f) =
      Ideal.Quotient.mk I (orderedPlaneScale t f) := rfl

/-- Permuting the ordered labels commutes with scaling each plane direction. -/
private theorem rename_orderedPlaneScale {κ : Type*} (e : η → κ) (t : PlaneTorus) (f : B) :
    (rename (fun v => (e v.1, v.2))) (orderedPlaneScale t f) =
      orderedPlaneScale t (rename (fun v => (e v.1, v.2)) f) := by
  have he : (rename (fun v : η × Fin 2 => (e v.1, v.2))).comp (orderedPlaneScale t) =
      (orderedPlaneScale t).comp (rename (fun v => (e v.1, v.2))) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [orderedPlaneScale]
  exact AlgHom.congr_fun he f

/-- Any label permutation preserving a homogeneous fibre quotient commutes
with its torus action. This applies to both ordered algebras in the kernel. -/
private theorem orderedQuotientTorus_relabel (I : Ideal B) (hI : IsHomogeneousIdeal orderedPlaneWeight I)
    (e : η → η) (r : (B ⧸ I) ≃ₐ[ℂ] (B ⧸ I))
    (hr : ∀ f, r (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (rename (fun v => (e v.1, v.2)) f))
    (t : PlaneTorus) (x : B ⧸ I) :
    orderedQuotientTorus I hI t (r x) = r (orderedQuotientTorus I hI t x) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [hr, orderedQuotientTorus_mk, orderedQuotientTorus_mk, hr, rename_orderedPlaneScale]

/-- Scaling the coordinate directions is compatible with the degree-one
polynomial in the Koszul commutator. -/
def planeDirectionRepresentation (η : Type*) :
    Representation ℂ PlaneTorus ((η × Fin 2) →₀ ℂ) where
  toFun t := Finsupp.linearCombination ℂ fun v => (t v.2 : ℂ) • Finsupp.single v 1
  map_one' := by
    apply (Finsupp.basisSingleOne : Module.Basis (η × Fin 2) ℂ _).ext
    intro i
    simp
  map_mul' t u := by
    apply (Finsupp.basisSingleOne : Module.Basis (η × Fin 2) ℂ _).ext
    intro i
    simp [Module.End.mul_apply, mul_comm]

/-- The linear polynomial attached to a scaled coordinate vector is the
torus translate of the original polynomial. -/
private theorem linearCombination_planeDirection (t : PlaneTorus) (v : (η × Fin 2) →₀ ℂ) :
    Finsupp.linearCombination ℂ X (planeDirectionRepresentation η t v) =
      orderedPlaneScale t (Finsupp.linearCombination ℂ X v) := by
  have he : (Finsupp.linearCombination ℂ X).comp (planeDirectionRepresentation η t) =
      (orderedPlaneScale t).toLinearMap.comp (Finsupp.linearCombination ℂ X) := by
    apply (Finsupp.basisSingleOne : Module.Basis (η × Fin 2) ℂ _).ext
    intro i
    simp [planeDirectionRepresentation, orderedPlaneScale, MvPolynomial.smul_eq_C_mul]
  exact LinearMap.congr_fun he v

/-- The quotient action intertwines multiplication by a coordinate direction
with multiplication by its torus translate. -/
private theorem orderedQuotientTorus_smul (I : Ideal B) (hI : IsHomogeneousIdeal orderedPlaneWeight I)
    (t : PlaneTorus) (v : (η × Fin 2) →₀ ℂ) (x : B ⧸ I) :
    orderedQuotientTorus I hI t ((Finsupp.linearCombination ℂ (X (R := ℂ)) v) • x) =
      Finsupp.linearCombination ℂ (X (R := ℂ)) (planeDirectionRepresentation η t v) • orderedQuotientTorus I hI t x := by
  let f := Finsupp.linearCombination ℂ (X (R := ℂ)) v
  let q := Ideal.quotientMapₐ I (orderedPlaneScale t) (orderedPlaneScale_preserves I hI t)
  rw [linearCombination_planeDirection]
  change q (Ideal.Quotient.mk I f * x) = Ideal.Quotient.mk I (orderedPlaneScale t f) * q x
  rw [map_mul]
  rfl

section Cochains
variable {ι κ : Type*} [Fintype ι] [Fintype κ] (μ ν lam : YoungDiagram)
local notation "p" => monomialChartPoint lam
local notation "p₁" => monomialChartPoint μ
local notation "p₂" => monomialChartPoint ν
local notation "Labels" => (ι ⊕ κ) × Fin 2
local notation "V" => (Labels →₀ ℂ)
local notation "I" => orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
local notation "J" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂
local notation "M" => (MvPolynomial Labels ℂ ⧸ I)
local notation "N" => (MvPolynomial Labels ℂ ⧸ J)
local notation "U" => orderedQuotientTorus I (orderedSpectrumFibreIdeal_homogeneous lam (ι ⊕ κ))
local notation "W" => orderedQuotientTorus J (orderedSpectrumFibreProductIdeal_homogeneous μ ν ι κ)
local notation "D" => planeDirectionRepresentation (ι ⊕ κ)
local notation "T" => Representation.linHom U W
local notation "F" => formRepresentation D T

omit [Fintype ι] [Fintype κ] in
/-- Scaling a plane direction and independently permuting the two blocks of
labels commute on the free coordinate module. -/
private theorem planeDirection_permute (t : PlaneTorus) (g : Equiv.Perm ι × Equiv.Perm κ) (v : V) :
    D t (permuteDirections g v) = permuteDirections g (D t v) := by
  have he : (D t).comp (permuteDirections g) = (permuteDirections g).comp (D t) := by
    apply (Finsupp.basisSingleOne : Module.Basis Labels ℂ V).ext
    intro j
    simp [planeDirectionRepresentation, permuteDirections]
  exact LinearMap.congr_fun he v

/-- Before taking block invariants, the plane torus acts on every alternating
coordinate cochain by its actions on the directions and both ordered algebras. -/
def fixedOrderedCochainTorus (n : ℕ) : Representation ℂ PlaneTorus (V [⋀^Fin n]→ₗ[ℂ] (M →ₗ[ℂ] N)) := F n

set_option maxHeartbeats 1000000 in
/-- The torus acts on each block-invariant Koszul cochain space at a triple
of monomial points. The action on the arguments is contragredient and the
action on the coefficient Hom is conjugation. -/
def fixedInvariantCochainTorus (n : ℕ) :
    Representation ℂ PlaneTorus (orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) := by
  refine (fixedOrderedCochainTorus μ ν lam n).subrepresentation _ ?_
  intro t a ha g v x
  let e := g.1.sumCongr g.2
  let r := orderedSpectrumFibreRelabel e p
  let s := orderedSpectrumFibreProductRelabel g p₁ p₂
  have hr (x : M) : U t⁻¹ (r x) = r (U t⁻¹ x) :=
    orderedQuotientTorus_relabel _ _ e r (orderedSpectrumFibreRelabel_mk e p) _ x
  have hs (y : N) : W t (s y) = s (W t y) :=
    orderedQuotientTorus_relabel _ _ e s (orderedSpectrumFibreProductRelabel_mk g p₁ p₂) _ y
  change W t (a (fun j => D t⁻¹ (permuteDirections g (v j))) (U t⁻¹ (r x))) =
    s (W t (a (fun j => D t⁻¹ (v j)) (U t⁻¹ x)))
  simp_rw [planeDirection_permute]
  rw [hr]
  exact (congrArg (W t) (ha g _ _)).trans (hs _)

set_option maxHeartbeats 1000000 in
/-- The block-invariant differential is equivariant for the two scaling
characters of the plane in every degree. -/
theorem fixedInvariantCochainTorus_differential (t : PlaneTorus) (n : ℕ)
    (a : orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ n) :
    fixedInvariantCochainTorus μ ν lam (n+1) t (orderedFibreInvariantDifferential p p₁ p₂ n a) =
      orderedFibreInvariantDifferential p p₁ p₂ n (fixedInvariantCochainTorus μ ν lam n t a) := by
  let P := Finsupp.linearCombination ℂ (X : Labels → MvPolynomial Labels ℂ)
  have hcomm (v : V) (φ : M →ₗ[ℂ] N) (x : M) :
      W t (coordinateKoszulAction M N (D t⁻¹ v) φ (U t⁻¹ x)) = coordinateKoszulAction M N v (T t φ) x := by
    change W t (P (D t⁻¹ v) • φ (U t⁻¹ x) - φ (P (D t⁻¹ v) • U t⁻¹ x)) =
      P v • W t (φ (U t⁻¹ x)) - W t (φ (U t⁻¹ (P v • x)))
    rw [map_sub, orderedQuotientTorus_smul, Representation.self_inv_apply, orderedQuotientTorus_smul]
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro x
  change W t ((koszulCochainDifferential (coordinateKoszulAction M N) n a.val)
    (fun j => D t⁻¹ (v j)) (U t⁻¹ x)) =
      (koszulCochainDifferential (coordinateKoszulAction M N) n (F n t a.val) v) x
  simp only [koszulCochainDifferential_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, LinearMap.map_smul_of_tower]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg _ (hcomm (v i) (a.val (fun j => D t⁻¹ (i.removeNth v j))) x)

end Cochains
end
end UnionCorr.Isospectral
