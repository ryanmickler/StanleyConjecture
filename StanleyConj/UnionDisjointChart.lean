import StanleyConj.UnionChartFamily
import StanleyConj.UnionIsospectralSplit
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# A determinant for the disjoint-union chart

The selected monomials form a basis of the direct product of the two quotient
algebras precisely when their coordinate determinant is a unit. This condition
implies comaximality by lifting `(0, 1)` to a plane polynomial. Under Chinese
remaindering the same monomials then form the selected basis of the union ideal.
Compare Haiman, arXiv:math/0010246v2, the discussion of monomial ideals following
Proposition 3.2.2 and Lemma 3.3.1 for the disjoint union of the two families.
-/

open MvPolynomial
open scoped Matrix TensorProduct

namespace UnionCorr.Isospectral

noncomputable section

variable {R : Type*} [CommRing R]
variable {μ ν lam : YoungDiagram} {L M : Ideal (MvPolynomial (Fin 2) R)}

/-- The pair of images of an output monomial in the factor quotients. -/
def unionMonomialImages (lam : YoungDiagram) (L M : Ideal (MvPolynomial (Fin 2) R)) :
    Cell lam → (MvPolynomial (Fin 2) R ⧸ L) × (MvPolynomial (Fin 2) R ⧸ M) :=
  fun c => (Ideal.Quotient.mk L (cellMono c.1), Ideal.Quotient.mk M (cellMono c.1))

/-- Determinant of the proposed output monomials in the two given factor bases. -/
def disjointUnionDet (hL : MonomialBasisOf μ L) (hM : MonomialBasisOf ν M)
    (e : Cell lam ≃ Cell μ ⊕ Cell ν) : R :=
  (((Module.Basis.mk hL.1 hL.2.ge).prod (Module.Basis.mk hM.1 hM.2.ge)).reindex e.symm).det
    (unionMonomialImages lam L M)

/-- If the diagonal images of the output monomials span the product of the two input quotients,
their defining ideals are comaximal. -/
private theorem isCoprime_of_span_unionMonomialImages
    (h : Submodule.span R (Set.range (unionMonomialImages lam L M)) = ⊤) : IsCoprime L M := by
  let f := (Ideal.Quotient.mkₐ R L).prod (Ideal.Quotient.mkₐ R M)
  have hf : Function.Surjective f.toLinearMap := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    exact LinearMap.mem_range.mpr ⟨cellMono c.1, rfl⟩
  obtain ⟨a, ha⟩ := hf (0, 1)
  have haL : Ideal.Quotient.mk L a = 0 := congrArg Prod.fst ha
  have haM : Ideal.Quotient.mk M a = 1 := congrArg Prod.snd ha
  refine Ideal.isCoprime_iff_exists.mpr ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp haL, 1 - a, ?_, ?_⟩
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, haM, sub_self]
  · rw [add_comm, sub_add_cancel]

/-- The determinant open is exactly the locus where the factors are disjoint and their
intersection lies in the selected chart of the Hilbert scheme of the union. -/
theorem isUnit_disjointUnionDet_iff (hL : MonomialBasisOf μ L) (hM : MonomialBasisOf ν M)
    (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    IsUnit (disjointUnionDet hL hM e) ↔ IsCoprime L M ∧ MonomialBasisOf lam (L ⊓ M) := by
  rw [disjointUnionDet, ← Module.Basis.is_basis_iff_det]
  constructor
  · rintro ⟨hli, hsp⟩
    have hc := isCoprime_of_span_unionMonomialImages hsp
    let crt := quotientInfAlgEquiv R L M hc
    let b := (Module.Basis.mk hli hsp.ge).map crt.symm.toLinearEquiv
    have hb (c : Cell lam) : b c = Ideal.Quotient.mk (L ⊓ M) (cellMono c.1) := by
      apply crt.injective
      simp only [b, Module.Basis.map_apply, Module.Basis.mk_apply]
      change crt (crt.symm _) = _
      rw [crt.apply_symm_apply]
      exact (quotientInfAlgEquiv_mk R L M hc _).symm
    refine ⟨hc, ?_⟩
    unfold MonomialBasisOf
    rw [← funext hb]
    exact ⟨b.linearIndependent, b.span_eq⟩
  · rintro ⟨hc, h⟩
    let crt := quotientInfAlgEquiv R L M hc
    let b := (Module.Basis.mk h.1 h.2.ge).map crt.toLinearEquiv
    have hb (c : Cell lam) : b c = unionMonomialImages lam L M c := by
      simp only [b, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, Module.Basis.mk_apply]
      exact quotientInfAlgEquiv_mk R L M hc _
    rw [← funext hb]
    exact ⟨b.linearIndependent, b.span_eq⟩

/-- The coordinates of a plane polynomial in the monomial basis of a chart quotient. -/
private def chartValue {ρ : YoungDiagram} {z : ChartVar ρ → R} (hz : IsChartPoint ρ z)
    (f : MvPolynomial (Fin 2) R) : Cell ρ → R :=
  ChartBasis.ev hz f *ᵥ fun c => if c.1 = (0, 0) then 1 else 0

/-- Reading the chart value of a polynomial gives the basis coefficients of its quotient class. -/
private theorem repr_chart_mk {ρ : YoungDiagram} {z : ChartVar ρ → R} (hz : IsChartPoint ρ z)
    (f : MvPolynomial (Fin 2) R) (c : Cell ρ) :
    let h := (chart_monomialBasis ρ z hz).1
    (Module.Basis.mk h.1 h.2.ge).repr (Ideal.Quotient.mk (pointIdeal ρ z) f) c =
      chartValue hz f c := by
  let I := pointIdeal ρ z
  have h := (chart_monomialBasis ρ z hz).1
  let b : Module.Basis (Cell ρ) R (MvPolynomial (Fin 2) R ⧸ I) := Module.Basis.mk h.1 h.2.ge
  have h0 : (0, 0) ∈ ρ.cells := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.2
  have hv : chartValue hz f = ChartBasis.phi hz h0 f := by
    rw [chartValue, ChartBasis.phi_apply]
    congr 1
    funext j
    simp only [Pi.single_apply, Subtype.ext_iff]
  have hf : Ideal.Quotient.mk I f = ∑ i, chartValue hz f i • b i := by
    simp only [b, Module.Basis.mk_apply, hv]
    rw [← ChartBasis.mk_sum, Ideal.Quotient.eq, ChartBasis.mem_pointIdeal_iff hz h0, map_sub,
      ChartBasis.phi_sum, sub_self]
  change b.repr (Ideal.Quotient.mk I f) c = chartValue hz f c
  rw [hf, b.repr_sum_self]

/-- Extending coefficients along a ring map commutes with taking the chart coordinates of a plane
polynomial. -/
private theorem map_chartValue {S : Type*} [CommRing S] {ρ : YoungDiagram} {z : ChartVar ρ → R}
    (hz : IsChartPoint ρ z) (f : R →+* S) (g : MvPolynomial (Fin 2) R) (c : Cell ρ) :
    f (chartValue hz g c) = chartValue (hz.map f) (MvPolynomial.map f g) c := by
  rw [chartValue, chartValue, RingHom.map_mulVec, ← RingHom.mapMatrix_apply, ChartBasis.map_ev]
  congr 1
  funext i
  by_cases h : i.1 = (0, 0) <;> simp [h]

/-- The determinant testing the output basis commutes with coefficient specialization. -/
theorem map_disjointUnionDet {S : Type*} [CommRing S] {z : ChartVar μ → R} {w : ChartVar ν → R}
    (hz : IsChartPoint μ z) (hw : IsChartPoint ν w) (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (f : R →+* S) :
    f (disjointUnionDet (chart_monomialBasis μ z hz).1 (chart_monomialBasis ν w hw).1 e) =
      disjointUnionDet (chart_monomialBasis μ (f ∘ z) (hz.map f)).1
        (chart_monomialBasis ν (f ∘ w) (hw.map f)).1 e := by
  rw [disjointUnionDet, disjointUnionDet, Module.Basis.det_apply, Module.Basis.det_apply]
  refine (RingHom.map_det f _).trans (congrArg Matrix.det ?_)
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply,
    Module.Basis.repr_reindex_apply,
    Equiv.symm_symm]
  have hm : MvPolynomial.map f (cellMono j.1) = cellMono j.1 := by
    simp [cellMono, MvPolynomial.map_X]
  cases e i with
  | inl k =>
    simp only [Module.Basis.prod_repr_inl, unionMonomialImages]
    exact (congrArg f (repr_chart_mk hz (cellMono j.1) k)).trans <|
      (hm ▸ map_chartValue hz f (cellMono j.1) k).trans
        (repr_chart_mk (hz.map f) (cellMono j.1) k).symm
  | inr k =>
    simp only [Module.Basis.prod_repr_inr, unionMonomialImages]
    exact (congrArg f (repr_chart_mk hw (cellMono j.1) k)).trans <|
      (hm ▸ map_chartValue hw f (cellMono j.1) k).trans
        (repr_chart_mk (hw.map f) (cellMono j.1) k).symm

/-- Coordinate ring of the product of two monomial-basis charts. -/
abbrev PairChartRing (μ ν : YoungDiagram) := ChartRing μ ⊗[ℂ] ChartRing ν

/-- The left chart coordinates over the product of the two chart rings. -/
def pairChartLeft (μ ν : YoungDiagram) :=
  chartHomEquiv (R := PairChartRing μ ν) μ
    (Algebra.TensorProduct.includeLeft : ChartRing μ →ₐ[ℂ] PairChartRing μ ν)

/-- The right chart coordinates over the product of the two chart rings. -/
def pairChartRight (μ ν : YoungDiagram) :=
  chartHomEquiv (R := PairChartRing μ ν) ν
    (Algebra.TensorProduct.includeRight : ChartRing ν →ₐ[ℂ] PairChartRing μ ν)

/-- The determinant on the universal product chart whose principal open is the
disjoint pairs for which the union has the chosen monomial basis. -/
def pairChartDet (e : Cell lam ≃ Cell μ ⊕ Cell ν) : PairChartRing μ ν :=
  disjointUnionDet (chart_monomialBasis μ _ (pairChartLeft μ ν).2).1
    (chart_monomialBasis ν _ (pairChartRight μ ν).2).1 e

/-- The disjoint-union chart of the two inputs with the specified output basis. -/
abbrev DisjointUnionChart (e : Cell lam ≃ Cell μ ⊕ Cell ν) : Type :=
  Localization.Away (pairChartDet (μ := μ) (ν := ν) (lam := lam) e)

/-- The image of the universal determinant is a unit precisely for pairs of chart
families that are disjoint and whose union lies in the output chart. -/
theorem isUnit_map_pairChartDet_iff {S : Type*} [CommRing S] (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (f : PairChartRing μ ν →+* S) :
    let L := pointIdeal μ (f ∘ (pairChartLeft μ ν).1)
    let M := pointIdeal ν (f ∘ (pairChartRight μ ν).1)
    IsUnit (f (pairChartDet e)) ↔ IsCoprime L M ∧ MonomialBasisOf lam (L ⊓ M) := by
  dsimp only [pairChartDet]
  exact (congrArg IsUnit (map_disjointUnionDet (pairChartLeft μ ν).2 (pairChartRight μ ν).2 e f)).to_iff.trans
    (isUnit_disjointUnionDet_iff (chart_monomialBasis μ _ ((pairChartLeft μ ν).2.map f)).1
      (chart_monomialBasis ν _ ((pairChartRight μ ν).2.map f)).1 e)

set_option maxSynthPendingDepth 4 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction from the product of the two charts to the determinant open. -/
def pairChartLocalization (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    PairChartRing μ ν →+* DisjointUnionChart (μ := μ) (ν := ν) (lam := lam) e :=
  algebraMap (PairChartRing μ ν) (DisjointUnionChart (μ := μ) (ν := ν) (lam := lam) e)

/-- On the pair determinant open the two universal ideals are comaximal and their intersection has
the output diagram as monomial basis. -/
private theorem disjointUnionChart_condition (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    let q := pairChartLocalization e
    let L := pointIdeal μ (q ∘ (pairChartLeft μ ν).1)
    let M := pointIdeal ν (q ∘ (pairChartRight μ ν).1)
    IsCoprime L M ∧ MonomialBasisOf lam (L ⊓ M) := by
  let q := pairChartLocalization e
  apply (isUnit_map_pairChartDet_iff e q).mp
  exact IsLocalization.Away.algebraMap_isUnit
    (S := DisjointUnionChart (μ := μ) (ν := ν) (lam := lam) e) (pairChartDet e)

/-- Pullback along disjoint union on the determinant open, with target the indicated
monomial-basis chart of the Hilbert scheme of the union. -/
def disjointUnionChartHom (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    ChartRing lam →ₐ[ℂ] DisjointUnionChart (μ := μ) (ν := ν) (lam := lam) e :=
  (chartFamilyEquiv (R := DisjointUnionChart (μ := μ) (ν := ν) (lam := lam) e) lam).symm
    ⟨_, (disjointUnionChart_condition e).2⟩

/-- The classified quotient is exactly the intersection of the two universal factor ideals. -/
theorem chartFamilyEquiv_disjointUnionChartHom (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    let q := pairChartLocalization e
    (chartFamilyEquiv (R := DisjointUnionChart (μ := μ) (ν := ν) (lam := lam) e) lam
      (disjointUnionChartHom e)).1 =
      pointIdeal μ (q ∘ (pairChartLeft μ ν).1) ⊓ pointIdeal ν (q ∘ (pairChartRight μ ν).1) := by
  dsimp only [disjointUnionChartHom]
  rw [Equiv.apply_symm_apply]

end

end UnionCorr.Isospectral
