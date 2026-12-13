import StanleyConj.UnionDisjointEtale
import StanleyConj.UnionFKSupport
import StanleyConj.UnionHilbertChow
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Ordered coordinates on the disjoint-union chart

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
Lemma 3.3.1 ([arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2)),
identifies the disjoint-block open in the isospectral Hilbert scheme with the
corresponding open in the product. The tensor product chart below places the
two sets of label coordinates in the same polynomial ring as the coordinates
of the union.
-/

open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

section PolynomialTensor

variable {K A B : Type*} [CommSemiring K] [CommSemiring A] [CommSemiring B]
variable [Algebra K A] [Algebra K B]
variable {ι κ : Type*}

/-- Places the first polynomial algebra in the left label block and extends its coefficients to the
tensor product. -/
private def polynomialTensorLeft :
    MvPolynomial (ι × Fin 2) A →ₐ[K] MvPolynomial ((ι ⊕ κ) × Fin 2) (A ⊗[K] B) :=
  aevalTower ((IsScalarTower.toAlgHom K (A ⊗[K] B) _).comp includeLeft)
    (fun p => X (Sum.inl p.1, p.2))

/-- Places the second polynomial algebra in the right label block and extends its coefficients to
the tensor product. -/
private def polynomialTensorRight :
    MvPolynomial (κ × Fin 2) B →ₐ[K] MvPolynomial ((ι ⊕ κ) × Fin 2) (A ⊗[K] B) :=
  aevalTower ((IsScalarTower.toAlgHom K (A ⊗[K] B) _).comp includeRight)
    (fun p => X (Sum.inr p.1, p.2))

/-- Combines the two labelled polynomial algebras into a single polynomial algebra over their
tensor-product coefficients. -/
private def polynomialTensorHom :
    MvPolynomial (ι × Fin 2) A ⊗[K] MvPolynomial (κ × Fin 2) B →ₐ[K]
      MvPolynomial ((ι ⊕ κ) × Fin 2) (A ⊗[K] B) :=
  lift polynomialTensorLeft polynomialTensorRight (fun _ _ => Commute.all _ _)

/-- On the first tensor factor the combined polynomial map is the left label inclusion. -/
@[simp] private theorem polynomialTensorHom_comp_left :
    (polynomialTensorHom (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp includeLeft =
      polynomialTensorLeft :=
  lift_comp_includeLeft _ _ (fun _ _ => Commute.all _ _)

/-- On the second tensor factor the combined polynomial map is the right label inclusion. -/
@[simp] private theorem polynomialTensorHom_comp_right :
    (polynomialTensorHom (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp includeRight =
      polynomialTensorRight :=
  lift_comp_includeRight' _ _ (fun _ _ => Commute.all _ _)

/-- Splits a polynomial in the combined labels back into the tensor product of the two polynomial
algebras. -/
private def polynomialTensorInv :
    MvPolynomial ((ι ⊕ κ) × Fin 2) (A ⊗[K] B) →ₐ[K]
      MvPolynomial (ι × Fin 2) A ⊗[K] MvPolynomial (κ × Fin 2) B :=
  aevalTower (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A _)
    (IsScalarTower.toAlgHom K B _)) (fun p =>
      Sum.elim (fun i => includeLeft (R := K) (S := K) (X (i, p.2)))
        (fun j => includeRight (R := K) (X (j, p.2))) p.1)

/-- Splitting after combining recovers every element of the tensor product of the two polynomial
algebras. -/
private theorem polynomialTensor_leftInverse :
    Function.LeftInverse (polynomialTensorInv (K := K) (A := A) (B := B) (ι := ι) (κ := κ))
      polynomialTensorHom := by
  have h : (polynomialTensorInv (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp
      polynomialTensorHom =
      AlgHom.id K (MvPolynomial (ι × Fin 2) A ⊗[K] MvPolynomial (κ × Fin 2) B) := by
    apply Algebra.TensorProduct.ext
    · rw [AlgHom.comp_assoc, polynomialTensorHom_comp_left, AlgHom.id_comp]
      apply AlgHom.coe_ringHom_injective
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [polynomialTensorLeft, polynomialTensorInv]
      · intro i
        simp [polynomialTensorLeft, polynomialTensorInv]
    · change ((polynomialTensorInv (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp
          polynomialTensorHom).comp includeRight =
        (AlgHom.id K _).comp includeRight
      rw [AlgHom.comp_assoc, polynomialTensorHom_comp_right, AlgHom.id_comp]
      apply AlgHom.coe_ringHom_injective
      apply MvPolynomial.ringHom_ext
      · intro b
        simp [polynomialTensorRight, polynomialTensorInv]
      · intro j
        simp [polynomialTensorRight, polynomialTensorInv]
  exact DFunLike.congr_fun h

/-- Combining after splitting recovers every polynomial in the joint label variables. -/
private theorem polynomialTensor_rightInverse :
    Function.RightInverse (polynomialTensorInv (K := K) (A := A) (B := B) (ι := ι) (κ := κ))
      polynomialTensorHom := by
  have h : (polynomialTensorHom (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp
      polynomialTensorInv =
      AlgHom.id K (MvPolynomial ((ι ⊕ κ) × Fin 2) (A ⊗[K] B)) := by
    apply AlgHom.coe_ringHom_injective
    apply MvPolynomial.ringHom_ext
    · have hc : (polynomialTensorHom (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A (MvPolynomial (ι × Fin 2) A))
            (IsScalarTower.toAlgHom K B (MvPolynomial (κ × Fin 2) B))) =
          IsScalarTower.toAlgHom K (A ⊗[K] B) (MvPolynomial ((ι ⊕ κ) × Fin 2) (A ⊗[K] B)) := by
        apply Algebra.TensorProduct.ext
        · rw [AlgHom.comp_assoc, map_comp_includeLeft, ← AlgHom.comp_assoc,
            polynomialTensorHom_comp_left]
          simp [polynomialTensorLeft]
        · change ((polynomialTensorHom (K := K) (A := A) (B := B) (ι := ι) (κ := κ)).comp
            (Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A (MvPolynomial (ι × Fin 2) A))
              (IsScalarTower.toAlgHom K B (MvPolynomial (κ × Fin 2) B)))).comp includeRight =
            (IsScalarTower.toAlgHom K (A ⊗[K] B) _).comp includeRight
          rw [AlgHom.comp_assoc, map_comp_includeRight, ← AlgHom.comp_assoc,
            polynomialTensorHom_comp_right]
          simp [polynomialTensorRight]
      intro c
      simpa [polynomialTensorInv] using DFunLike.congr_fun hc c
    · rintro ⟨i | j, d⟩
      · simp [polynomialTensorInv, polynomialTensorLeft, polynomialTensorHom]
      · simp [polynomialTensorInv, polynomialTensorRight, polynomialTensorHom]
  exact DFunLike.congr_fun h

end PolynomialTensor

/-- The two ordered input charts are a polynomial ring over the product of their
Hilbert charts, with labels indexed by the disjoint sum. -/
def orderedChartProductEquiv (μ ν : YoungDiagram) (ι κ : Type*) :
    OrderedChartRing μ ι ⊗[ℂ] OrderedChartRing ν κ ≃ₐ[ℂ]
      MvPolynomial ((ι ⊕ κ) × Fin 2) (PairChartRing μ ν) :=
  AlgEquiv.ofAlgHom polynomialTensorHom polynomialTensorInv
    (AlgHom.ext polynomialTensor_rightInverse) (AlgHom.ext polynomialTensor_leftInverse)

variable {μ ν lam : YoungDiagram} {ι κ : Type*}
variable (e : Cell lam ≃ Cell μ ⊕ Cell ν)

/-- The determinant open with the ordered coordinates of both blocks adjoined. -/
abbrev OrderedDisjointUnionChart (ι κ : Type*) :=
  MvPolynomial ((ι ⊕ κ) × Fin 2) (DisjointUnionChart e)

/-- Extend both sets of coordinates from the product of the ordered input charts
to the determinant open. -/
def orderedChartProductHom (ι κ : Type*) :
    OrderedChartRing μ ι ⊗[ℂ] OrderedChartRing ν κ →ₐ[ℂ] OrderedDisjointUnionChart e ι κ :=
  (mapAlgHom (R := ℂ) (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))).comp
    (orderedChartProductEquiv μ ν ι κ).toAlgHom

/-- Include the coefficients of the disjoint-union chart in its ordered chart. -/
def orderedDisjointCoefficients :
    DisjointUnionChart e →ₐ[ℂ] OrderedDisjointUnionChart e ι κ :=
  IsScalarTower.toAlgHom ℂ (DisjointUnionChart e) _

/-- On the first input chart the product map specializes its coefficients and places its ordered
points in the left block. -/
private theorem orderedChartProductHom_comp_left :
    (orderedChartProductHom e ι κ).comp includeLeft =
      aevalTower ((orderedDisjointCoefficients (ι := ι) (κ := κ) e).comp
        ((IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)).comp includeLeft))
        (fun p => X (Sum.inl p.1, p.2)) := by
  unfold orderedChartProductHom
  rw [AlgHom.comp_assoc, show (orderedChartProductEquiv μ ν ι κ).toAlgHom =
    polynomialTensorHom from rfl, polynomialTensorHom_comp_left]
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [polynomialTensorLeft, orderedDisjointCoefficients]
  · intro i
    simp [polynomialTensorLeft]

/-- On the second input chart the product map specializes its coefficients and places its ordered
points in the right block. -/
private theorem orderedChartProductHom_comp_right :
    (orderedChartProductHom e ι κ).comp includeRight =
      aevalTower ((orderedDisjointCoefficients (ι := ι) (κ := κ) e).comp
        ((IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)).comp includeRight))
        (fun p => X (Sum.inr p.1, p.2)) := by
  unfold orderedChartProductHom
  rw [AlgHom.comp_assoc, show (orderedChartProductEquiv μ ν ι κ).toAlgHom =
    polynomialTensorHom from rfl, polynomialTensorHom_comp_right]
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [polynomialTensorRight, orderedDisjointCoefficients]
  · intro j
    simp [polynomialTensorRight]

set_option maxSynthPendingDepth 4 in
/-- Extending an ideal to the ordered determinant open commutes with taking its radical. -/
private theorem map_orderedChartProductHom_radical
    (I : Ideal (OrderedChartRing μ ι ⊗[ℂ] OrderedChartRing ν κ)) :
    I.radical.map (orderedChartProductHom e ι κ).toRingHom =
      (I.map (orderedChartProductHom e ι κ).toRingHom).radical := by
  let R := MvPolynomial ((ι ⊕ κ) × Fin 2) (PairChartRing μ ν)
  let S := OrderedDisjointUnionChart e ι κ
  let b := orderedChartProductEquiv μ ν ι κ
  let : Algebra R S := MvPolynomial.algebraMvPolynomial
  let : IsLocalization.Away (C (σ := (ι ⊕ κ) × Fin 2) (pairChartDet e)) S := by
    change IsLocalization (Submonoid.powers (C (σ := (ι ⊕ κ) × Fin 2) (pairChartDet e))) S
    rw [← Submonoid.map_powers]
    exact MvPolynomial.isLocalization _ _
  change I.radical.map ((algebraMap R S).comp b.toRingEquiv.toRingHom) =
    (I.map ((algebraMap R S).comp b.toRingEquiv.toRingHom)).radical
  rw [← Ideal.map_map, ← Ideal.map_map,
    Ideal.map_radical_of_surjective (f := b.toRingEquiv.toRingHom) b.surjective,
    IsLocalization.map_radical (Submonoid.powers (C (pairChartDet e)))]
  intro x hx
  have he : b x = 0 := hx
  exact (b.injective (he.trans (map_zero b).symm)) ▸ I.zero_mem

/-- The unreduced ordered-spectrum equations on the ambient chart. -/
abbrev orderedChartSpectrumIdeal (μ : YoungDiagram) (ι : Type*) [Fintype ι] :
    Ideal (OrderedChartRing μ ι) :=
  spectrumIdeal (orderedChartCoordinates μ ι).1 (orderedChartCoordinates μ ι).2
    (orderedChartPoints μ ι)

set_option maxSynthPendingDepth 4 in
/-- The restriction of the product of the reduced input charts to the determinant
open is the radical of the extended product equations. -/
theorem map_orderedSpectrum_productIdeal [Fintype ι] [Fintype κ] :
    let I := orderedChartSpectrumIdeal μ ι
    let J := orderedChartSpectrumIdeal ν κ
    let g := (orderedChartProductHom e ι κ).toRingHom
    (productIdeal I.radical J.radical).map g = ((productIdeal I J).map g).radical := by
  dsimp only
  rw [← productIdeal_radical, map_orderedChartProductHom_radical]

/-- Over a finite-type complex target the specialized universal ordered spectrum ideal has the same
radical as the spectrum equations of the specialized family. -/
private theorem radical_map_orderedChartSpectrumIdeal {S : Type*} [CommRing S] [Algebra ℂ S]
    [Algebra.FiniteType ℂ S] [Fintype ι] (f : ChartRing μ →ₐ[ℂ] S) (P : ι → Fin 2 → S) :
    let z := chartHomEquiv μ f
    ((orderedChartSpectrumIdeal μ ι).map (aevalTower f fun p => P p.1 p.2)).radical =
      (spectrumIdeal z.1 z.2 P).radical := by
  let g := aevalTower f (fun p : ι × Fin 2 => P p.1 p.2)
  let z := orderedChartCoordinates μ ι
  have hz : (⟨g ∘ z.1, z.2.map g.toRingHom⟩ : {u : ChartVar μ → S // IsChartPoint μ u}) =
      chartHomEquiv μ f := by
    apply Subtype.ext
    funext v
    change g (C (Ideal.Quotient.mk _ (X v))) = f (Ideal.Quotient.mk _ (X v))
    exact aevalTower_C _ _ _
  have hp : (fun i => g ∘ orderedChartPoints μ ι i) = P := by
    funext i d
    exact aevalTower_X _ _ (i, d)
  change ((spectrumIdeal z.1 z.2 (orderedChartPoints μ ι)).map g.toRingHom).radical = _
  rw [radical_map_spectrumIdeal z.2 (orderedChartPoints μ ι) g]
  let F (u : {u : ChartVar μ → S // IsChartPoint μ u}) (Q : ι → Fin 2 → S) :=
    (spectrumIdeal u.1 u.2 Q).radical
  change F ⟨g ∘ z.1, z.2.map g.toRingHom⟩ (fun i => g ∘ orderedChartPoints μ ι i) =
    F (chartHomEquiv μ f) P
  exact congrArg₂ F hz hp

/-- Pull back the ordered output chart along disjoint union, keeping the label coordinates. -/
def orderedDisjointUnionOutputHom (ι κ : Type*) :
    OrderedChartRing lam (ι ⊕ κ) →ₐ[ℂ] OrderedDisjointUnionChart e ι κ :=
  mapAlgHom (R := ℂ) (disjointUnionChartHom e)

set_option maxSynthPendingDepth 4 in
/-- Pulling the output spectrum equations to the ordered disjoint-union chart commutes with passage
to the radical. -/
private theorem map_orderedDisjointUnionOutput_radical [Fintype ι] [Fintype κ] :
    let I := orderedChartSpectrumIdeal lam (ι ⊕ κ)
    let d := orderedDisjointUnionOutputHom e ι κ
    I.radical.map d.toRingHom = (I.map d.toRingHom).radical := by
  let : Algebra.FiniteType ℂ (DisjointUnionChart e) := disjointUnionChart_finiteType e
  exact (pullback_orderedSpectrum_radical_disjointUnionChart e (ι ⊕ κ)).trans
    (radical_map_spectrumIdeal (orderedChartCoordinates lam (ι ⊕ κ)).2
      (orderedChartPoints lam (ι ⊕ κ)) (orderedDisjointUnionOutputHom e ι κ)).symm

/-- Postcomposition of polynomial evaluation over the chart ring applies the target map to both
coefficients and point coordinates. -/
private theorem algHom_comp_aevalTower {S T : Type*} [CommRing S] [CommRing T]
    [Algebra ℂ S] [Algebra ℂ T] (g : S →ₐ[ℂ] T) (f : ChartRing μ →ₐ[ℂ] S)
    (P : ι → S) : g.comp (aevalTower f P) = aevalTower (g.comp f) (g ∘ P) := by
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp

/-- The output chart homomorphism evaluates the output family at the combined tuple of labelled
points. -/
private theorem orderedDisjointUnionOutputHom_eq :
    orderedDisjointUnionOutputHom e ι κ =
      aevalTower ((orderedDisjointCoefficients (ι := ι) (κ := κ) e).comp (disjointUnionChartHom e)) X := by
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [orderedDisjointUnionOutputHom, orderedDisjointCoefficients]
  · intro p
    simp [orderedDisjointUnionOutputHom]

set_option maxSynthPendingDepth 4 in
/-- Haiman, Lemma 3.3.1 on monomial-basis charts. After localizing where the
ordered labels lie in their assigned blocks, the pullback of the reduced ordered
output chart has exactly the ideal of the product of the reduced input charts. -/
theorem map_orderedSpectrum_disjoint_eq_product [Fintype ι] [Fintype κ]
    (s : OrderedDisjointUnionChart e ι κ) {T : Type*} [CommRing T]
    [Algebra ℂ T] [Algebra (OrderedDisjointUnionChart e ι κ) T]
    [IsScalarTower ℂ (OrderedDisjointUnionChart e ι κ) T]
    [IsLocalization.Away s T] [Algebra.FiniteType ℂ T]
    (a : MvPolynomial (Fin 2) T)
    (ha : a ∈ (disjointUnionFactors e ((IsScalarTower.toAlgHom ℂ _ T).comp
      (orderedDisjointCoefficients (ι := ι) (κ := κ) e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e ((IsScalarTower.toAlgHom ℂ _ T).comp
      (orderedDisjointCoefficients (ι := ι) (κ := κ) e))).2)
    (hP : ∀ i : ι, IsUnit (1 - eval (fun d => algebraMap (OrderedDisjointUnionChart e ι κ) T
      (X (Sum.inl i, d))) a))
    (hQ : ∀ j : κ, IsUnit (eval (fun d => algebraMap (OrderedDisjointUnionChart e ι κ) T
      (X (Sum.inr j, d))) a)) :
    let r := IsScalarTower.toAlgHom ℂ (OrderedDisjointUnionChart e ι κ) T
    (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical.map
        (r.comp (orderedDisjointUnionOutputHom e ι κ)).toRingHom =
      (productIdeal (orderedChartSpectrumIdeal μ ι).radical
        (orderedChartSpectrumIdeal ν κ).radical).map (r.comp (orderedChartProductHom e ι κ)).toRingHom := by
  dsimp only
  let r := IsScalarTower.toAlgHom ℂ (OrderedDisjointUnionChart e ι κ) T
  let f := r.comp (orderedDisjointCoefficients (ι := ι) (κ := κ) e)
  let L : ChartRing μ →ₐ[ℂ] T := f.comp ((IsScalarTower.toAlgHom ℂ (PairChartRing μ ν)
    (DisjointUnionChart e)).comp includeLeft)
  let M : ChartRing ν →ₐ[ℂ] T := f.comp ((IsScalarTower.toAlgHom ℂ (PairChartRing μ ν)
    (DisjointUnionChart e)).comp includeRight)
  let P : ι → Fin 2 → T := fun i d => r (X (Sum.inl i, d))
  let Q : κ → Fin 2 → T := fun j d => r (X (Sum.inr j, d))
  let u := chartHomEquiv μ L
  let v := chartHomEquiv ν M
  let w := chartHomEquiv lam (f.comp (disjointUnionChartHom e))
  have hu : pointIdeal lam w.1 = pointIdeal μ u.1 ⊓ pointIdeal ν v.1 :=
    chartFamilyEquiv_comp_disjointUnionChartHom e f
  have hleft : ((r.comp (orderedChartProductHom e ι κ)).comp includeLeft) =
      aevalTower L (fun p => P p.1 p.2) := by
    rw [AlgHom.comp_assoc, orderedChartProductHom_comp_left, algHom_comp_aevalTower]
    rfl
  have hright : ((r.comp (orderedChartProductHom e ι κ)).comp includeRight) =
      aevalTower M (fun p => Q p.1 p.2) := by
    rw [AlgHom.comp_assoc, orderedChartProductHom_comp_right, algHom_comp_aevalTower]
    rfl
  have hout : r.comp (orderedDisjointUnionOutputHom e ι κ) =
      aevalTower (f.comp (disjointUnionChartHom e)) (fun p => Sum.elim P Q p.1 p.2) := by
    rw [orderedDisjointUnionOutputHom_eq, algHom_comp_aevalTower, ← AlgHom.comp_assoc]
    congr 1
    funext p
    rcases p with ⟨i | j, d⟩ <;> rfl
  have heq := spectrumIdeal_disjoint_eq_sup u.2 v.2 w.2 hu P Q a ha hb hP hQ
  change (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical.map
      (r.toRingHom.comp (orderedDisjointUnionOutputHom e ι κ).toRingHom) =
    (productIdeal (orderedChartSpectrumIdeal μ ι).radical
      (orderedChartSpectrumIdeal ν κ).radical).map
        (r.toRingHom.comp (orderedChartProductHom e ι κ).toRingHom)
  rw [← Ideal.map_map, ← Ideal.map_map, map_orderedDisjointUnionOutput_radical e,
    map_orderedSpectrum_productIdeal e]
  change Ideal.map (algebraMap _ T) _ = Ideal.map (algebraMap _ T) _
  rw [IsLocalization.map_radical (Submonoid.powers s),
    IsLocalization.map_radical (Submonoid.powers s), Ideal.map_map, Ideal.map_map]
  change ((orderedChartSpectrumIdeal lam (ι ⊕ κ)).map
    (r.comp (orderedDisjointUnionOutputHom e ι κ))).radical = _
  rw [hout, radical_map_orderedChartSpectrumIdeal, heq]
  let g := r.comp (orderedChartProductHom e ι κ)
  change (spectrumIdeal u.1 u.2 P ⊔ spectrumIdeal v.1 v.2 Q).radical =
    ((productIdeal (orderedChartSpectrumIdeal μ ι) (orderedChartSpectrumIdeal ν κ)).map g).radical
  simp only [productIdeal, Ideal.map_sup]
  rw [Ideal.map_mapₐ, Ideal.map_mapₐ, hleft, hright, Ideal.radical_sup]
  conv_rhs => rw [Ideal.radical_sup]
  rw [radical_map_orderedChartSpectrumIdeal L P, radical_map_orderedChartSpectrumIdeal M Q]

/-- A selector exists on the determinant open because the two families are disjoint. -/
theorem exists_disjointUnionChart_selector :
    ∃ a, a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1 ∧
      1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp
    (isCoprime_disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e)))
  exact ⟨a, ha, (eq_sub_of_add_eq' hab) ▸ hb⟩

/-- The principal open where each ordered label lies in its assigned block, as
tested by the chosen selector polynomial. -/
def orderedBlockDenominator [Fintype ι] [Fintype κ]
    (a : MvPolynomial (Fin 2) (DisjointUnionChart e)) : OrderedDisjointUnionChart e ι κ :=
  let b := MvPolynomial.map (orderedDisjointCoefficients (ι := ι) (κ := κ) e).toRingHom a
  (∏ i : ι, (1 - eval (fun d => X (Sum.inl i, d)) b)) *
    ∏ j : κ, eval (fun d => X (Sum.inr j, d)) b

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxSynthPendingDepth 4 in
/-- The comparison of the reduced total spaces on the principal open obtained
by inverting all the selector evaluations at once. -/
theorem map_orderedSpectrum_disjoint_eq_product_away [Fintype ι] [Fintype κ]
    (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2) :
    let D := OrderedDisjointUnionChart e ι κ
    let s := orderedBlockDenominator (ι := ι) (κ := κ) e a
    let r := IsScalarTower.toAlgHom ℂ D (Localization.Away s)
    (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical.map
        (r.comp (orderedDisjointUnionOutputHom e ι κ)).toRingHom =
      (productIdeal (orderedChartSpectrumIdeal μ ι).radical (orderedChartSpectrumIdeal ν κ).radical).map
        (r.comp (orderedChartProductHom e ι κ)).toRingHom := by
  let D := OrderedDisjointUnionChart e ι κ
  let s := orderedBlockDenominator (ι := ι) (κ := κ) e a
  let T := Localization.Away s
  let r := IsScalarTower.toAlgHom ℂ D T
  let g := orderedDisjointCoefficients (ι := ι) (κ := κ) e
  let f := r.comp g
  let b := MvPolynomial.map f.toRingHom a
  let : Algebra.FiniteType ℂ (DisjointUnionChart e) := disjointUnionChart_finiteType e
  let : Algebra.FiniteType ℂ D := inferInstanceAs (Algebra.FiniteType ℂ
    (MvPolynomial ((ι ⊕ κ) × Fin 2) (DisjointUnionChart e)))
  let : Algebra.FinitePresentation D T := IsLocalization.Away.finitePresentation s
  let : Algebra.FiniteType ℂ T := Algebra.FiniteType.trans (S := D) ‹_›
    (Algebra.FiniteType.of_finitePresentation (R := D) (A := T))
  have hf := disjointUnionFactors_map e (AlgHom.id ℂ (DisjointUnionChart e)) f
  rw [AlgHom.comp_id] at hf
  have ha' : b ∈ (disjointUnionFactors e f).1 := by
    rw [hf]
    exact Ideal.mem_map_of_mem _ ha
  have hb' : 1 - b ∈ (disjointUnionFactors e f).2 := by
    rw [hf, ← map_one (MvPolynomial.map f.toRingHom), ← map_sub]
    exact Ideal.mem_map_of_mem _ hb
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := T) s
  have heval (p : Fin 2 → D) : r (eval p (MvPolynomial.map g.toRingHom a)) = eval (r ∘ p) b := by
    change r.toRingHom (eval p (MvPolynomial.map g.toRingHom a)) = eval (r ∘ p) b
    rw [map_eval, MvPolynomial.map_map]
    rfl
  have hs : r s = (∏ i : ι, ((1 : T) - eval (fun d => r (X (Sum.inl i, d))) b)) *
      ∏ j : κ, eval (fun d => r (X (Sum.inr j, d))) b := by
    dsimp only [s, orderedBlockDenominator]
    rw [map_mul, map_prod, map_prod]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      rw [map_sub, map_one]
      exact congrArg (fun x : T => 1 - x) (heval (fun d => X (Sum.inl i, d)))
    · apply Finset.prod_congr rfl
      intro j _
      exact heval (fun d => X (Sum.inr j, d))
  change IsUnit (r s) at hunit
  rw [hs, IsUnit.mul_iff, IsUnit.prod_univ_iff, IsUnit.prod_univ_iff] at hunit
  exact map_orderedSpectrum_disjoint_eq_product e s b ha' hb' hunit.1 hunit.2

set_option maxSynthPendingDepth 4 in
/-- The affine comparison for a prescribed splitting of a fixed Hilbert point,
as used in Appendix F, Theorem F.1, Step 5. The ordered plane coordinates remain
variables. The radicals are taken on the total spaces before specializing the
Hilbert chart coefficients. -/
theorem specialize_orderedSpectrum_disjoint_eq_product [Fintype ι] [Fintype κ]
    (p : DisjointUnionChart e →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2) :
    let R := MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ
    let h : OrderedDisjointUnionChart e ι κ →ₐ[ℂ] R := mapAlgHom p
    let S := Localization.Away (h (orderedBlockDenominator e a))
    let g := (IsScalarTower.toAlgHom ℂ R S).comp h
    (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical.map
        (g.comp (orderedDisjointUnionOutputHom e ι κ)).toRingHom =
      (productIdeal (orderedChartSpectrumIdeal μ ι).radical (orderedChartSpectrumIdeal ν κ).radical).map
        (g.comp (orderedChartProductHom e ι κ)).toRingHom := by
  let D := OrderedDisjointUnionChart e ι κ
  let R := MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ
  let h : D →ₐ[ℂ] R := mapAlgHom p
  let s := orderedBlockDenominator (ι := ι) (κ := κ) e a
  let T := Localization.Away s
  let S := Localization.Away (h s)
  let g := (IsScalarTower.toAlgHom ℂ R S).comp h
  let d := (orderedDisjointUnionOutputHom e ι κ).toRingHom
  let m := (orderedChartProductHom e ι κ).toRingHom
  let I := (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical
  let J := productIdeal (K := ℂ) (orderedChartSpectrumIdeal μ ι).radical
    (orderedChartSpectrumIdeal ν κ).radical
  have hu : IsUnit (g s) := IsLocalization.Away.algebraMap_isUnit (S := S) (h s)
  let l : T →+* S := IsLocalization.Away.lift s (g := g.toRingHom) hu
  have hl : l.comp (algebraMap D T) = g.toRingHom := IsLocalization.Away.lift_comp s hu
  have he : I.map ((algebraMap D T).comp d) = J.map ((algebraMap D T).comp m) :=
    map_orderedSpectrum_disjoint_eq_product_away (ι := ι) (κ := κ) e a ha hb
  have hs := congrArg (Ideal.map l) he
  simp only [Ideal.map_map] at hs
  change I.map ((l.comp (algebraMap D T)).comp d) =
    J.map ((l.comp (algebraMap D T)).comp m) at hs
  rw [hl] at hs
  exact hs

/-- Pullback of the reduced isospectral chart to an affine chart family over `R`.
The radical is taken on the total space before extending its ideal to `R`. At a
complex Hilbert point this gives the scheme-theoretic fibre, including its nilpotents. -/
def orderedSpectrumFibreIdeal {R : Type*} [CommRing R] [Algebra ℂ R]
    (μ : YoungDiagram) (ι : Type*) [Fintype ι]
    (p : ChartRing μ →ₐ[ℂ] R) : Ideal (MvPolynomial (ι × Fin 2) R) :=
  (orderedChartSpectrumIdeal μ ι).radical.map (mapAlgHom p)

set_option maxSynthPendingDepth 4 in
/-- The ordered coordinates on the scheme-theoretic fibre still have the spectrum
of the original family after extending that family to the fibre ring. -/
theorem orderedSpectrumFibre_hasOrderedSpectrum [Fintype ι]
    (p : ChartRing μ →ₐ[ℂ] ℂ) :
    let I := orderedSpectrumFibreIdeal μ ι p
    let T := MvPolynomial (ι × Fin 2) ℂ ⧸ I
    HasOrderedSpectrum ((chartFamilyEquiv μ p).1.map (MvPolynomial.map (algebraMap ℂ T)))
      (fun i d => Ideal.Quotient.mk I (X (i, d))) := by
  let I := orderedSpectrumFibreIdeal μ ι p
  let T := MvPolynomial (ι × Fin 2) ℂ ⧸ I
  let q := Ideal.Quotient.mk I
  let f : OrderedChartRing μ ι →+* T := q.comp (MvPolynomial.map p.toRingHom)
  let z := orderedChartCoordinates μ ι
  let w := chartHomEquiv μ p
  have hp : Function.Surjective p.toRingHom := fun c => ⟨algebraMap ℂ (ChartRing μ) c, p.commutes c⟩
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective.comp (MvPolynomial.map_surjective _ hp)
  have hz : f ∘ z.1 = algebraMap ℂ T ∘ w.1 := by
    funext v
    change q (MvPolynomial.map p.toRingHom (C (Ideal.Quotient.mk _ (X v)))) =
      q (C (p (Ideal.Quotient.mk _ (X v))))
    exact congrArg q (MvPolynomial.map_C p.toRingHom _)
  have hP : (fun i => f ∘ orderedChartPoints μ ι i) = fun i d => q (X (i, d)) := by
    funext i d
    change q (MvPolynomial.map p.toRingHom (X (i, d))) = q (X (i, d))
    rw [MvPolynomial.map_X]
  have hbot : Ideal.map f (orderedChartSpectrumIdeal μ ι) = ⊥ := by
    change Ideal.map (q.comp (MvPolynomial.map p.toRingHom)) _ = ⊥
    rw [← Ideal.map_map]
    exact Ideal.map_mk_eq_bot_of_le (Ideal.map_mono Ideal.le_radical)
  have he := (map_spectrumIdeal_of_surjective f hf z.2 (orderedChartPoints μ ι)).symm.trans hbot
  have hs := (hasOrderedSpectrum_pointIdeal_iff (z.2.map f) _).mpr
    ((spectrumIdeal_eq_bot_iff _ _).mp he)
  rw [hz, hP, ← map_pointIdeal (algebraMap ℂ T) w.2] at hs
  exact hs

/-- A polynomial vanishing in the finite subscheme has nilpotent value at each
ordered point in its isospectral fibre. -/
theorem orderedSpectrumFibre_isNilpotent_eval [Fintype ι] (p : ChartRing μ →ₐ[ℂ] ℂ)
    (a : MvPolynomial (Fin 2) ℂ) (ha : a ∈ (chartFamilyEquiv μ p).1) (i : ι) :
    IsNilpotent (Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ ι p)
      (eval (fun d => X (i, d)) (MvPolynomial.map C a))) := by
  let I := orderedSpectrumFibreIdeal μ ι p
  let T := MvPolynomial (ι × Fin 2) ℂ ⧸ I
  let q := Ideal.Quotient.mk I
  change IsNilpotent (q (eval (fun d => X (i, d)) (MvPolynomial.map C a)))
  rw [map_eval, MvPolynomial.map_map]
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact ⟨1, Subsingleton.elim _ _⟩
  · exact (orderedSpectrumFibre_hasOrderedSpectrum (ι := ι) p).isNilpotent_eval_of_mem
      (Ideal.mem_map_of_mem _ ha) i

/-- Vanishing on the support suffices for nilpotence of the ordered evaluation
on the scheme-theoretic fibre. -/
theorem orderedSpectrumFibre_isNilpotent_eval_of_mem_radical [Fintype ι]
    (p : ChartRing μ →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 2) ℂ)
    (ha : a ∈ (chartFamilyEquiv μ p).1.radical) (i : ι) :
    IsNilpotent (Ideal.Quotient.mk (orderedSpectrumFibreIdeal μ ι p)
      (eval (fun d => X (i, d)) (MvPolynomial.map C a))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := orderedSpectrumFibre_isNilpotent_eval p (a ^ n) hn i
  refine ⟨n * m, ?_⟩
  simpa only [map_pow, pow_mul] using hm

/-- A polynomial vanishing on the reduced plane family evaluates nilpotently at each label in any
quotient satisfying the renamed ordered fibre equations. -/
private theorem orderedSpectrumFibre_isNilpotent_renamed_eval [Fintype ι] {σ : Type*}
    (p : ChartRing μ →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 2) ℂ)
    (ha : a ∈ (chartFamilyEquiv μ p).1.radical) (i : ι) (k : ι × Fin 2 → σ)
    (J : Ideal (MvPolynomial σ ℂ)) (hk : (orderedSpectrumFibreIdeal μ ι p).map (rename k) ≤ J) :
    IsNilpotent (Ideal.Quotient.mk J (eval (fun d => X (k (i, d))) (MvPolynomial.map C a))) := by
  let I := orderedSpectrumFibreIdeal μ ι p
  let r : MvPolynomial (ι × Fin 2) ℂ →+* MvPolynomial σ ℂ := (rename k).toRingHom
  let q := Ideal.quotientMap J r (Ideal.map_le_iff_le_comap.mp (show I.map r ≤ J from hk))
  have he := (orderedSpectrumFibre_isNilpotent_eval_of_mem_radical p a ha i).map q
  rw [Ideal.quotientMap_mk] at he
  have hc : r.comp C = C := RingHom.ext fun c => rename_C k c
  have hv : (fun d : Fin 2 => r (X (i, d))) = fun d => X (k (i, d)) :=
    funext fun d => rename_X k (i, d)
  rw [map_eval, MvPolynomial.map_map, hc] at he
  exact hv ▸ he

/-- A selector for the two supports is invertible in the coordinate ring of the
product of the fixed fibres, as required in the containment test of Theorem F.1,
Step 5. The assumptions concern the supports, so they also apply when the given
factor ideals have the same supports as a prescribed splitting. -/
theorem isUnit_orderedSpectrumFibre_product_selector [Fintype ι] [Fintype κ]
    (p : ChartRing μ →ₐ[ℂ] ℂ) (q : ChartRing ν →ₐ[ℂ] ℂ)
    (a : MvPolynomial (Fin 2) ℂ) (ha : a ∈ (chartFamilyEquiv μ p).1.radical)
    (hb : 1 - a ∈ (chartFamilyEquiv ν q).1.radical) :
    let J := (orderedSpectrumFibreIdeal μ ι p).map (rename (fun v => ((Sum.inl v.1 : ι ⊕ κ), v.2))) ⊔
      (orderedSpectrumFibreIdeal ν κ q).map (rename (fun v => (Sum.inr v.1, v.2)))
    let b : MvPolynomial (Fin 2) (MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ) := MvPolynomial.map C a
    IsUnit (Ideal.Quotient.mk J ((∏ i : ι, (1 - eval (fun d => X (Sum.inl i, d)) b)) *
      ∏ j : κ, eval (fun d => X (Sum.inr j, d)) b)) := by
  dsimp only
  rw [map_mul, IsUnit.mul_iff, map_prod, map_prod, IsUnit.prod_univ_iff, IsUnit.prod_univ_iff]
  constructor
  · intro i
    rw [map_sub, map_one]
    exact (orderedSpectrumFibre_isNilpotent_renamed_eval p a ha i _ _ le_sup_left).isUnit_one_sub
  · intro j
    let J := (orderedSpectrumFibreIdeal μ ι p).map (rename (fun v => ((Sum.inl v.1 : ι ⊕ κ), v.2))) ⊔
      (orderedSpectrumFibreIdeal ν κ q).map (rename (fun v => (Sum.inr v.1, v.2)))
    have h := (orderedSpectrumFibre_isNilpotent_renamed_eval q (1 - a) hb j
      (fun v => ((Sum.inr v.1 : ι ⊕ κ), v.2)) J le_sup_right).isUnit_one_sub
    simpa only [map_sub, map_one, sub_sub_cancel] using h

/-- The fixed-point specialization of the reduced Hilbert–Chow fibre product in
Haiman, Definition 3.2.4, gives the same scheme-theoretic fibre ideal. -/
theorem orderedSpectrumFibreIdeal_eq_chartChowFibre (μ : YoungDiagram)
    (p : ChartRing μ →ₐ[ℂ] ℂ) :
    ∃ q : ReducedChartRing μ →+* ℂ, q.comp (Ideal.Quotient.mk _) = p.toRingHom ∧
      orderedSpectrumFibreIdeal μ (Cell μ) p = (chartChowFibreIdeal μ).radical.map
        (MvPolynomial.map (σ := Cell μ × Fin 2) q) := by
  have hp (x : ChartRing μ) (hx : x ∈ (⊥ : Ideal (ChartRing μ)).radical) : p x = 0 := by
    obtain ⟨n, hn⟩ := hx
    exact ((show IsNilpotent x from ⟨n, Ideal.mem_bot.mp hn⟩).map p).eq_zero
  let q : ReducedChartRing μ →+* ℂ := Ideal.Quotient.lift _ p.toRingHom hp
  have hq : q.comp (Ideal.Quotient.mk _) = p.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  refine ⟨q, hq, ?_⟩
  rw [specialize_chartChowFibreIdeal_radical]
  have hcomp : (MvPolynomial.map q).comp (reducedOrderedChartMap μ) =
      MvPolynomial.map (σ := Cell μ × Fin 2) p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, reducedOrderedChartMap, MvPolynomial.map_C]
      exact congrArg C (DFunLike.congr_fun hq c)
    · intro i
      simp only [RingHom.comp_apply, reducedOrderedChartMap, MvPolynomial.map_X]
  rw [hcomp]
  rfl

set_option synthInstance.maxHeartbeats 60000 in
set_option maxSynthPendingDepth 4 in
/-- On the selector open for a given splitting of the fixed Hilbert point, the
output fibre ideal equals the sum of the two factor fibre ideals extended in their
respective blocks of ordered variables. This is the affine ideal equality for that
splitting in Theorem F.1, Step 5. -/
theorem orderedSpectrumFibreIdeal_disjoint_eq_product [Fintype ι] [Fintype κ]
    (p : DisjointUnionChart e →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2) :
    let R := MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ
    let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
    let h : OrderedDisjointUnionChart e ι κ →ₐ[ℂ] R := mapAlgHom p
    let s := h (orderedBlockDenominator e a)
    let r := IsScalarTower.toAlgHom ℂ R (Localization.Away s)
    (orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e))).map r =
      ((orderedSpectrumFibreIdeal μ ι (q.comp includeLeft)).map
        (rename (fun v => (Sum.inl v.1, v.2))) ⊔
       (orderedSpectrumFibreIdeal ν κ (q.comp includeRight)).map
        (rename (fun v => (Sum.inr v.1, v.2)))).map r := by
  let R := MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ
  let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
  let h : OrderedDisjointUnionChart e ι κ →ₐ[ℂ] R := mapAlgHom p
  let r := IsScalarTower.toAlgHom ℂ R (Localization.Away (h (orderedBlockDenominator e a)))
  let d := orderedDisjointUnionOutputHom e ι κ
  let m := orderedChartProductHom e ι κ
  let f := p.comp (disjointUnionChartHom e)
  let L : ChartRing μ →ₐ[ℂ] ℂ := q.comp includeLeft
  let M : ChartRing ν →ₐ[ℂ] ℂ := q.comp includeRight
  let j : (ι × Fin 2) → (ι ⊕ κ) × Fin 2 := fun v => (Sum.inl v.1, v.2)
  let k : (κ × Fin 2) → (ι ⊕ κ) × Fin 2 := fun v => (Sum.inr v.1, v.2)
  have hd : h.comp d = mapAlgHom f := by
    apply AlgHom.coe_ringHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [h, d, f, orderedDisjointUnionOutputHom]
      exact (MvPolynomial.map_C p.toRingHom _).trans (MvPolynomial.map_C f.toRingHom c).symm
    · intro i
      simp [h, d, f, orderedDisjointUnionOutputHom]
      exact (MvPolynomial.map_X p.toRingHom i).trans (MvPolynomial.map_X f.toRingHom i).symm
  have hL : (h.comp m).comp includeLeft = (rename j).comp (mapAlgHom L) := by
    rw [AlgHom.comp_assoc, orderedChartProductHom_comp_left]
    apply AlgHom.coe_ringHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [h, L, q, orderedDisjointCoefficients]
      exact MvPolynomial.map_C _ _
    · intro i
      simp [h, j]
      exact MvPolynomial.map_X _ _
  have hM : (h.comp m).comp includeRight = (rename k).comp (mapAlgHom M) := by
    rw [AlgHom.comp_assoc, orderedChartProductHom_comp_right]
    apply AlgHom.coe_ringHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [h, M, q, orderedDisjointCoefficients]
      exact MvPolynomial.map_C _ _
    · intro i
      simp [h, k]
      exact MvPolynomial.map_X _ _
  have he : (orderedChartSpectrumIdeal lam (ι ⊕ κ)).radical.map (r.comp (h.comp d)) =
      (productIdeal (orderedChartSpectrumIdeal μ ι).radical (orderedChartSpectrumIdeal ν κ).radical).map
        (r.comp (h.comp m)) := specialize_orderedSpectrum_disjoint_eq_product e p a ha hb
  rw [hd, productIdeal, Ideal.map_sup, Ideal.map_mapₐ, Ideal.map_mapₐ,
    AlgHom.comp_assoc, hL, AlgHom.comp_assoc, hM] at he
  change (orderedSpectrumFibreIdeal lam (ι ⊕ κ) f).map r =
    ((orderedSpectrumFibreIdeal μ ι L).map (rename j) ⊔
     (orderedSpectrumFibreIdeal ν κ M).map (rename k)).map r
  simpa only [orderedSpectrumFibreIdeal, Ideal.map_sup, Ideal.map_mapₐ, AlgHom.comp_assoc] using he

/-- After specialization the block denominator is the product of one minus the selector on left
labels and the selector itself on right labels. -/
private theorem specialize_orderedBlockDenominator [Fintype ι] [Fintype κ]
    (p : DisjointUnionChart e →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 2) (DisjointUnionChart e)) :
    let b : MvPolynomial (Fin 2) (MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ) :=
      MvPolynomial.map C (MvPolynomial.map p.toRingHom a)
    (mapAlgHom p) (orderedBlockDenominator (ι := ι) (κ := κ) e a) =
      (∏ i : ι, (1 - eval (fun d => X (Sum.inl i, d)) b)) *
        ∏ j : κ, eval (fun d => X (Sum.inr j, d)) b := by
  let h : OrderedDisjointUnionChart e ι κ →ₐ[ℂ] MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ := mapAlgHom p
  let f := orderedDisjointCoefficients (ι := ι) (κ := κ) e
  have hc : h.toRingHom.comp f.toRingHom = C.comp p.toRingHom :=
    RingHom.ext fun c => MvPolynomial.map_C p.toRingHom c
  have heval (i : ι ⊕ κ) :
      h (eval (fun d => X (i, d)) (MvPolynomial.map f.toRingHom a)) =
        eval (fun d => X (i, d)) (MvPolynomial.map C (MvPolynomial.map p.toRingHom a)) := by
    change h.toRingHom (eval (fun d => X (i, d)) (MvPolynomial.map f.toRingHom a)) = _
    rw [map_eval, MvPolynomial.map_map, hc, ← MvPolynomial.map_map]
    have hX : (h.toRingHom ∘ fun d : Fin 2 => X (i, d)) = fun d => X (i, d) :=
      funext fun d => MvPolynomial.map_X p.toRingHom (i, d)
    rw [hX]
  change h (orderedBlockDenominator e a) = _
  dsimp only [orderedBlockDenominator]
  simp only [map_mul, map_prod, map_sub, map_one]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun x => 1 - x) (heval (Sum.inl i))
  · apply Finset.prod_congr rfl
    intro j _
    exact heval (Sum.inr j)

/-- The ideal of the fibre product over `R` of two ordered families. The two
sets of equations use their respective blocks of the common plane coordinates. -/
abbrev orderedSpectrumFibreProductIdeal {R : Type*} [CommRing R] [Algebra ℂ R]
    {μ' ν' : YoungDiagram} (ι κ : Type*) [Fintype ι] [Fintype κ]
    (p : ChartRing μ' →ₐ[ℂ] R) (q : ChartRing ν' →ₐ[ℂ] R) :
    Ideal (MvPolynomial ((ι ⊕ κ) × Fin 2) R) :=
  (orderedSpectrumFibreIdeal μ' ι p).map (rename (fun v => (Sum.inl v.1, v.2))) ⊔
    (orderedSpectrumFibreIdeal ν' κ q).map (rename (fun v => (Sum.inr v.1, v.2)))

set_option maxSynthPendingDepth 4 in
/-- The localized fibre equality gives the containment comparison in Step 5.
The tested product can come from a different pair of Hilbert points, provided
the selector matches their two supports. -/
theorem orderedSpectrumFibreIdeal_le_product_iff [Fintype ι] [Fintype κ]
    {μ' ν' : YoungDiagram} (p : DisjointUnionChart e →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ' →ₐ[ℂ] ℂ) (p₂ : ChartRing ν' →ₐ[ℂ] ℂ)
    (a : MvPolynomial (Fin 2) (DisjointUnionChart e))
    (ha : a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).1)
    (hb : 1 - a ∈ (disjointUnionFactors e (AlgHom.id ℂ (DisjointUnionChart e))).2)
    (ha₀ : MvPolynomial.map p.toRingHom a ∈ (chartFamilyEquiv μ' p₁).1.radical)
    (hb₀ : 1 - MvPolynomial.map p.toRingHom a ∈ (chartFamilyEquiv ν' p₂).1.radical) :
    let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
    let J := orderedSpectrumFibreProductIdeal ι κ p₁ p₂
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e)) ≤ J ↔
      orderedSpectrumFibreProductIdeal ι κ (q.comp includeLeft) (q.comp includeRight) ≤ J := by
  let s := (mapAlgHom p) (orderedBlockDenominator (ι := ι) (κ := κ) e a)
  let T := Localization.Away s
  let q := p.comp (IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e))
  let F := orderedSpectrumFibreIdeal lam (ι ⊕ κ) (p.comp (disjointUnionChartHom e))
  let G := orderedSpectrumFibreProductIdeal ι κ (q.comp includeLeft) (q.comp includeRight)
  let J := orderedSpectrumFibreProductIdeal ι κ p₁ p₂
  have hs : IsUnit (Ideal.Quotient.mk J s) := by
    dsimp only [s]
    rw [specialize_orderedBlockDenominator e p a]
    exact isUnit_orderedSpectrumFibre_product_selector p₁ p₂ _ ha₀ hb₀
  have he : F.map (algebraMap _ T) = G.map (algebraMap _ T) :=
    orderedSpectrumFibreIdeal_disjoint_eq_product e p a ha hb
  change F ≤ J ↔ G ≤ J
  rw [ideal_le_iff_map_away_of_isUnit (T := T) F J hs, he,
    ← ideal_le_iff_map_away_of_isUnit (T := T) G J hs]

end

end UnionCorr.Isospectral
