import StanleyConj.UnionExteriorCharacter
import StanleyConj.UnionFixedKernelCharacter

/-!
# The ordered fibre characters in the union kernel

We compute the Lefschetz trace of a plane scaling composed with a permutation
of the labels on the ordered Koszul complex. Its coefficient Hom contributes
one character for each of the three monomial fibres. The exterior directions
contribute a single determinant.
-/

open MvPolynomial
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

/-- Scale the two plane coordinates and permute the labels in the fibre over
a monomial ideal. The action is on the finite fibre algebra, retaining its
nilpotents. With the matching number of labels, this is the fibre whose
bigraded character occurs in Haiman, *Hilbert schemes, polygraphs, and the
Macdonald positivity conjecture*, §3.9, equations (55)–(56) and Theorem 2. -/
def orderedMonomialFibreAction {η : Type*} [Fintype η] (lam : YoungDiagram)
    (t : PlaneTorus) (g : Equiv.Perm η) :=
  (orderedSpectrumFibreRelabel g (monomialChartPoint lam)).trans
    (orderedQuotientTorusEquiv _ (orderedSpectrumFibreIdeal_homogeneous lam η) t)

/-- The character at a plane scaling and a label permutation is the ordinary
trace of their joint action on the ordered fibre algebra. -/
def orderedMonomialFibreCharacter {η : Type*} [Fintype η] (lam : YoungDiagram)
    (t : PlaneTorus) (g : Equiv.Perm η) : ℂ :=
  LinearMap.trace ℂ _ (orderedMonomialFibreAction lam t g).toLinearMap

/-- The action on a labelled coordinate changes its label and multiplies it
by the torus character of its plane direction. -/
theorem orderedMonomialFibreAction_X {η : Type*} [Fintype η] (lam : YoungDiagram)
    (t : PlaneTorus) (g : Equiv.Perm η) (i : η) (d : Fin 2) :
    orderedMonomialFibreAction lam t g (Ideal.Quotient.mk _ (X (i,d))) =
      (t d : ℂ) • Ideal.Quotient.mk _ (X (g i,d)) := by
  change Ideal.Quotient.mk _ (orderedPlaneScale t (rename (Prod.map g id) (X (i,d)))) = _
  rw [rename_X]
  change Ideal.Quotient.mk _ (orderedPlaneScale t (X (g i,d))) = _
  rw [show orderedPlaneScale t (X (g i,d)) = (t d : ℂ) • X (g i,d) by
    simp [orderedPlaneScale, MvPolynomial.smul_eq_C_mul]]
  exact (Ideal.Quotient.mkₐ ℂ _).toLinearMap.map_smul _ _

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (μ ν lam : YoungDiagram)
local notation "G" => Equiv.Perm ι × Equiv.Perm κ
local notation "p" => monomialChartPoint lam
local notation "p₁" => monomialChartPoint μ
local notation "p₂" => monomialChartPoint ν
local notation "I" => orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
local notation "J" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂
local notation "U" => orderedQuotientTorus I (orderedSpectrumFibreIdeal_homogeneous lam (ι ⊕ κ))
local notation "W" => orderedQuotientTorus J (orderedSpectrumFibreProductIdeal_homogeneous μ ν ι κ)

/-- The character of the input product is the product of the characters of
the individual fibres. This uses the tensor decomposition of their coordinate
rings and holds for arbitrary plane parameters and block permutations. -/
theorem trace_orderedInputProduct (t : PlaneTorus) (g : G) :
    LinearMap.trace ℂ _ ((W t).comp (inputProductRepresentation p₁ p₂ g)) =
      orderedMonomialFibreCharacter μ t g.1 * orderedMonomialFibreCharacter ν t g.2 := by
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := ι) (κ := κ) p₁ p₂
  let T := (orderedSpectrumFibreProductRelabel g p₁ p₂).trans
    (orderedQuotientTorusEquiv _ (orderedSpectrumFibreProductIdeal_homogeneous μ ν ι κ) t)
  let A := orderedMonomialFibreAction μ t g.1
  let B := orderedMonomialFibreAction ν t g.2
  let S := Algebra.TensorProduct.congr A B
  let u := E.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ J)
  have hE (c : ℂ) (x : MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ ⧸ J) :
      E (c • x) = c • E x := E.toLinearMap.map_smul c x
  have hX (i : ι ⊕ κ) (d : Fin 2) :
      T (Ideal.Quotient.mk _ (X (i,d))) = (t d : ℂ) •
        Ideal.Quotient.mk _ (X ((g.1.sumCongr g.2) i,d)) := by
    change W t (orderedSpectrumFibreProductRelabel g p₁ p₂ _) = _
    rw [orderedSpectrumFibreProductRelabel_mk, rename_X, orderedQuotientTorus_mk]
    rw [show orderedPlaneScale t (X (Prod.map (g.1.sumCongr g.2) id (i,d))) =
      (t d : ℂ) • X ((g.1.sumCongr g.2) i,d) by simp [orderedPlaneScale, MvPolynomial.smul_eq_C_mul]]
    exact (Ideal.Quotient.mkₐ ℂ _).toLinearMap.map_smul _ _
  have he : S.toAlgHom.comp u = E.toAlgHom.comp (T.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ J)) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i | j, d⟩
    · change S (E (Ideal.Quotient.mk _ (X (Sum.inl i,d)))) = E (T (Ideal.Quotient.mk _ _))
      rw [hX, hE]
      simp only [E, S, Equiv.sumCongr_apply, Sum.map_inl, orderedSpectrumFibreProductQuotientEquiv_inl,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        A, orderedMonomialFibreAction_X, map_one, TensorProduct.smul_tmul']
    · change S (E (Ideal.Quotient.mk _ (X (Sum.inr j,d)))) = E (T (Ideal.Quotient.mk _ _))
      rw [hX, hE]
      simp only [E, S, Equiv.sumCongr_apply, Sum.map_inr, orderedSpectrumFibreProductQuotientEquiv_inr,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        B, orderedMonomialFibreAction_X, map_one, TensorProduct.tmul_smul]
  have hc : E.toLinearEquiv.conj T.toLinearMap = TensorProduct.map A.toLinearMap B.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change E (T (E.symm (E _))) = S (E _)
    rw [E.symm_apply_apply]
    exact (AlgHom.congr_fun he f).symm
  let := orderedSpectrumFibre_finite (ι := ι) p₁
  let := orderedSpectrumFibre_finite (ι := κ) p₂
  change LinearMap.trace ℂ _ T.toLinearMap = _
  rw [← LinearMap.trace_conj' T.toLinearMap E.toLinearEquiv, hc]
  exact LinearMap.trace_tensorProduct' A.toLinearMap B.toLinearMap

/-- On the free module of labelled plane directions, first scale each
coordinate and then send its label through the specified permutation. -/
def orderedKoszulDirections {η : Type*} (t : PlaneTorus) (g : Equiv.Perm η) :=
  (Finsupp.lmapDomain ℂ ℂ (Prod.map g (id : Fin 2 → Fin 2))).comp
    (planeDirectionRepresentation η t)

set_option maxHeartbeats 800000 in
/-- Changing the label set conjugates the combined scaling and permutation
on the ordered fibre algebra. Its ordinary trace therefore depends only
on the labelled permutation up to isomorphism. -/
theorem orderedMonomialFibreCharacter_relabel (e : ι ≃ κ)
    (t : PlaneTorus) (g : Equiv.Perm ι) :
    orderedMonomialFibreCharacter lam t (e.permCongr g) = orderedMonomialFibreCharacter lam t g := by
  let E := orderedSpectrumFibreRelabel e p
  let A := orderedMonomialFibreAction lam t g
  let B := orderedMonomialFibreAction lam t (e.permCongr g)
  let Q := Ideal.Quotient.mkₐ ℂ (orderedSpectrumFibreIdeal lam ι p)
  have he : E.toAlgHom.comp (A.toAlgHom.comp Q) = B.toAlgHom.comp (E.toAlgHom.comp Q) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,d⟩
    change E (A (Ideal.Quotient.mk _ (X (i,d)))) = B (E (Ideal.Quotient.mk _ (X (i,d))))
    simp only [A, E, B, orderedMonomialFibreAction_X, map_smul, orderedSpectrumFibreRelabel_mk,
      rename_X, Prod.map_apply, id_eq, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hc : E.toLinearEquiv.conj A.toLinearMap = B.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := E.toLinearEquiv.surjective y
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact AlgHom.congr_fun he f
  change LinearMap.trace ℂ _ B.toLinearMap = _
  rw [← hc]
  exact LinearMap.trace_conj' A.toLinearMap E.toLinearEquiv

omit [Fintype ι] [Fintype κ] in
/-- The Koszul determinant is likewise invariant under transport of the
labelled permutation. Relabelling is a change of basis fixing the two
plane directions. -/
theorem orderedKoszulDet_relabel (e : ι ≃ κ) (t : PlaneTorus) (g : Equiv.Perm ι) :
    LinearMap.det (1 - orderedKoszulDirections t (e.permCongr g)) =
      LinearMap.det (1 - orderedKoszulDirections t g) := by
  let E : ((ι × Fin 2) →₀ ℂ) ≃ₗ[ℂ] ((κ × Fin 2) →₀ ℂ) :=
    Finsupp.domLCongr (e.prodCongr (Equiv.refl _))
  have he : E.toLinearMap.comp (1 - orderedKoszulDirections t g) =
      (1 - orderedKoszulDirections t (e.permCongr g)).comp E.toLinearMap := by
    apply (Finsupp.basisSingleOne : Module.Basis (ι × Fin 2) ℂ _).ext
    rintro ⟨i,d⟩
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_coe, map_sub]
    simp [orderedKoszulDirections, planeDirectionRepresentation, E]
  have hc : E.conj (1 - orderedKoszulDirections t g) =
      1 - orderedKoszulDirections t (e.permCongr g) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    simpa only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using LinearMap.congr_fun he x
  rw [← hc, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj]

/-- The operator on a Koszul argument for the dual torus trace first scales
the two directions and then pulls the labels back by the inverse block
permutation. Its Euler factor is `det(1 - blockKoszulDirections t g)`. -/
def blockKoszulDirections (t : PlaneTorus) (g : G) :=
  orderedKoszulDirections t ((g.1.sumCongr g.2)⁻¹)

set_option maxHeartbeats 800000 in
/-- In each ordered Koszul degree, the joint trace factors into the trace
of the exterior directions and the three ordered-fibre characters. The two
input fibres carry the inverse torus parameter, while the output fibre
carries the inverse permutation. -/
theorem fixedOrderedCochain_trace_eq_fibreCharacters (t : PlaneTorus) (g : G) (n : ℕ) :
    LinearMap.trace ℂ _ ((fixedOrderedCochainTorus (ι := ι) (κ := κ) μ ν lam n t⁻¹).comp
      (orderedCochainRepresentation p p₁ p₂ n g)) =
      LinearMap.trace ℂ _ (exteriorPower.map n (blockKoszulDirections t g)) *
        (orderedMonomialFibreCharacter lam t (g.1⁻¹.sumCongr g.2⁻¹) *
          (orderedMonomialFibreCharacter μ t⁻¹ g.1 * orderedMonomialFibreCharacter ν t⁻¹ g.2)) := by
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let := orderedSpectrumFibreProduct_finite (ι := ι) (κ := κ) p₁ p₂
  let u := (outputRepresentation (ι := ι) (κ := κ) p g⁻¹).comp (U t)
  let w := (W t⁻¹).comp (inputProductRepresentation p₁ p₂ g)
  let H := (Representation.linHom U W t⁻¹).comp
    (Representation.linHom (outputRepresentation p) (inputProductRepresentation p₁ p₂) g)
  have hH : LinearMap.trace ℂ _ H = LinearMap.trace ℂ _ u * LinearMap.trace ℂ _ w := by
    apply trace_hom_pre_post
    intro a x
    change W t⁻¹ (inputProductRepresentation p₁ p₂ g (a (outputRepresentation (ι := ι) (κ := κ) p g⁻¹ (U t⁻¹⁻¹ x)))) = _
    rw [inv_inv]
    rfl
  have hu : LinearMap.trace ℂ _ u = orderedMonomialFibreCharacter lam t (g.1⁻¹.sumCongr g.2⁻¹) := by
    exact LinearMap.trace_comp_comm' (U t) (outputRepresentation (ι := ι) (κ := κ) p g⁻¹)
  have hw := trace_orderedInputProduct μ ν t⁻¹ g
  rw [← hu, ← hw, ← hH]
  apply trace_alternating_pre_post
  intro a v
  change H (a (fun i => directionRepresentation ι κ ℂ g⁻¹
    (planeDirectionRepresentation (ι ⊕ κ) t⁻¹⁻¹ (v i)))) = _
  rw [inv_inv]
  rfl

open Classical in
/-- The Euler character of the fixed dual homology is the average over
`Sᵣ × Sₛ` of the three ordered-fibre characters times the Koszul determinant.
This evaluates the alternating cochain traces before identifying the
geometric restriction or invoking Haiman's Frobenius formula. -/
theorem fixedDualHomology_eulerTrace_eq_fibreCharacters (t : PlaneTorus) :
    let m := 2 * (Fintype.card ι + Fintype.card κ)
    ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n * LinearMap.trace ℂ _
        (fixedDualHomologyTorus (ι := ι) (κ := κ) μ ν lam n t) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, LinearMap.det (1 - blockKoszulDirections t g) *
        (orderedMonomialFibreCharacter lam t (g.1⁻¹.sumCongr g.2⁻¹) *
          (orderedMonomialFibreCharacter μ t⁻¹ g.1 * orderedMonomialFibreCharacter ν t⁻¹ g.2)) := by
  classical
  intro m
  rw [fixedDualHomology_eulerTrace_eq_block_average]
  simp_rw [fixedOrderedCochain_trace_eq_fibreCharacters]
  let c : ℂ := (Fintype.card G : ℂ)⁻¹
  let F (g : G) := orderedMonomialFibreCharacter lam t (g.1⁻¹.sumCongr g.2⁻¹) *
    (orderedMonomialFibreCharacter μ t⁻¹ g.1 * orderedMonomialFibreCharacter ν t⁻¹ g.2)
  let D (g : G) (n : ℕ) := LinearMap.trace ℂ _ (exteriorPower.map n (blockKoszulDirections t g))
  change ∑ n ∈ Finset.range (m+1), (-1 : ℂ)^n * (c * ∑ g : G, D g n * F g) = _
  simp_rw [mul_left_comm ((-1 : ℂ)^_) c]
  rw [← Finset.mul_sum]
  apply congrArg (c * ·)
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_mul]
  have hm : Module.finrank ℂ (((ι ⊕ κ) × Fin 2) →₀ ℂ) = m := by
    simp [m, Module.finrank_finsupp_self, Fintype.card_prod, Fintype.card_sum, Nat.mul_comm]
  rw [← hm]
  simpa only [F, mul_assoc] using
    congrArg (· * F g) (alternating_trace_exteriorPower (blockKoszulDirections t g))

end
end UnionCorr.Isospectral
