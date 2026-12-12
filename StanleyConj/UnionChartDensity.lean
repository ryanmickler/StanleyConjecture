import StanleyConj.UnionCommutingPencil
import StanleyConj.UnionFibreAlternant
import StanleyConj.UnionIsospectralInvariants
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix

/-!
# Deformation of commuting matrices in a monomial-basis chart

The monomial columns of a cyclic vector give a change of basis on the open set where
their determinant is a unit. This allows polynomial pencils of commuting pairs to
induce deformations inside the prescribed Hilbert chart.
-/

open Matrix Filter Topology

namespace UnionCorr
namespace Isospectral

noncomputable section

variable {R : Type*} [CommRing R] {μ : YoungDiagram}

/-- Selects the matrix assigned to the plane coordinate indexed by the direction. -/
private def dirMatrix (A B : Matrix (Cell μ) (Cell μ) R) : Dir → Matrix (Cell μ) (Cell μ) R
  | .x => A
  | .y => B

/-- The columns are the chart monomials evaluated at the pair and applied to a fixed vector. -/
def monomialOrbitMatrix (A B : Matrix (Cell μ) (Cell μ) R) (v : Cell μ → R) :
    Matrix (Cell μ) (Cell μ) R :=
  Matrix.of fun i c => ((A ^ c.1.2 * B ^ c.1.1) *ᵥ v) i

/-- The column indexed by a cell is the corresponding matrix monomial applied to the chosen vector. -/
private theorem monomialOrbitMatrix_column
    (A B : Matrix (Cell μ) (Cell μ) R) (v : Cell μ → R) (c : Cell μ) :
    monomialOrbitMatrix A B v *ᵥ Pi.single c 1 = (A ^ c.1.2 * B ^ c.1.1) *ᵥ v := by
  ext i
  simp [Matrix.mulVec_single, monomialOrbitMatrix]

/-- Expresses a coordinate matrix in the monomial orbit basis when the orbit determinant is a unit. -/
private def normalizedMatrix (A B : Matrix (Cell μ) (Cell μ) R) (v : Cell μ → R)
    (d : Dir) : Matrix (Cell μ) (Cell μ) R :=
  (monomialOrbitMatrix A B v)⁻¹ * (dirMatrix A B d * monomialOrbitMatrix A B v)

/-- Reads the border coefficients of the two matrices after changing to the monomial orbit basis. -/
private def normalizedCoords (A B : Matrix (Cell μ) (Cell μ) R) (v : Cell μ → R) :
    ChartVar μ → R :=
  fun c => normalizedMatrix A B v c.1.1 c.1.2.1 c.1.2.2

/-- For a commuting pair with invertible orbit matrix, the border coefficients recover the whole
conjugated multiplication matrix. -/
private theorem mulMat_normalizedCoords {A B : Matrix (Cell μ) (Cell μ) R}
    (h : Commute A B) {v : Cell μ → R} (hv : IsUnit (monomialOrbitMatrix A B v).det) (d : Dir) :
    mulMat μ (normalizedCoords A B v) d = normalizedMatrix A B v d := by
  let N := monomialOrbitMatrix A B v
  ext b c
  by_cases hc : step d c.1 ∈ μ.cells
  · let s : Cell μ := ⟨step d c.1, hc⟩
    have hstep : dirMatrix A B d * (A ^ c.1.2 * B ^ c.1.1) = A ^ s.1.2 * B ^ s.1.1 := by
      cases d
      · change A * (A ^ c.1.2 * B ^ c.1.1) = A ^ (c.1.2 + 1) * B ^ c.1.1
        rw [pow_succ', Matrix.mul_assoc]
      · change B * (A ^ c.1.2 * B ^ c.1.1) = A ^ c.1.2 * B ^ (c.1.1 + 1)
        rw [← Matrix.mul_assoc, (h.pow_left _).symm.eq, Matrix.mul_assoc, pow_succ']
    have hcol : normalizedMatrix A B v d *ᵥ Pi.single c 1 = Pi.single s 1 := by
      unfold normalizedMatrix
      rw [← Matrix.mulVec_mulVec (Pi.single c 1) N⁻¹ (dirMatrix A B d * N),
        ← Matrix.mulVec_mulVec (Pi.single c 1) (dirMatrix A B d) N,
        monomialOrbitMatrix_column, Matrix.mulVec_mulVec v (dirMatrix A B d), hstep,
        ← monomialOrbitMatrix_column, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hv,
        Matrix.one_mulVec]
    have he := congrFun ((ChartBasis.mulMat_mulVec_single (z := normalizedCoords A B v) d c hc).trans hcol.symm) b
    simpa [Matrix.mulVec_single, Matrix.col] using he
  · exact dif_pos hc

/-- A commuting pair whose monomial orbit is a basis determines a point of the diagram chart. -/
private theorem normalizedCoords_isChartPoint {A B : Matrix (Cell μ) (Cell μ) R}
    (h : Commute A B) {v : Cell μ → R} (hv : IsUnit (monomialOrbitMatrix A B v).det) :
    IsChartPoint μ (normalizedCoords A B v) := by
  let N := monomialOrbitMatrix A B v
  change Commute (mulMat μ _ .x) (mulMat μ _ .y)
  rw [mulMat_normalizedCoords h hv, mulMat_normalizedCoords h hv]
  change N⁻¹ * (A * N) * (N⁻¹ * (B * N)) = N⁻¹ * (B * N) * (N⁻¹ * (A * N))
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left N _ hv]
  rw [← Matrix.mul_assoc A B N, ← Matrix.mul_assoc B A N, h.eq]

/-- At a chart point containing the origin cell, the monomial orbit of the unit vector is the
standard basis. -/
private theorem monomialOrbitMatrix_chart {z : ChartVar μ → R} (hz : IsChartPoint μ z)
    (h0 : (0, 0) ∈ μ.cells) :
    monomialOrbitMatrix (mulMat μ z .x) (mulMat μ z .y) (Pi.single ⟨(0, 0), h0⟩ 1) = 1 := by
  ext i c
  have h := congrFun (ChartBasis.ev_cellMono_mulVec hz h0 c) i
  rw [cellMono, map_mul, map_pow, map_pow] at h
  change ((ChartBasis.ev hz (ChartBasis.dirVar .x) ^ _ *
    ChartBasis.ev hz (ChartBasis.dirVar .y) ^ _) *ᵥ _) i = _ at h
  rw [ChartBasis.ev_dirVar, ChartBasis.ev_dirVar] at h
  simpa [monomialOrbitMatrix, Matrix.one_apply, Pi.single_apply, eq_comm] using h

/-- Normalizing the multiplication matrices at the unit vector recovers the original chart
coordinates. -/
private theorem normalizedCoords_chart {z : ChartVar μ → R} (hz : IsChartPoint μ z)
    (h0 : (0, 0) ∈ μ.cells) :
    normalizedCoords (mulMat μ z .x) (mulMat μ z .y) (Pi.single ⟨(0, 0), h0⟩ 1) = z := by
  funext c
  rcases c with ⟨⟨d, i, j⟩, hc⟩
  unfold normalizedCoords normalizedMatrix
  have hi : (1 : Matrix (Cell μ) (Cell μ) R)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  rw [monomialOrbitMatrix_chart hz h0, hi, Matrix.one_mul, Matrix.mul_one]
  cases d <;> exact dif_pos hc

/-- Changing to an invertible orbit basis preserves all traces of powers of the first matrix. -/
private theorem powerTraceMatrix_normalized {A B : Matrix (Cell μ) (Cell μ) R}
    {v : Cell μ → R} (hv : IsUnit (monomialOrbitMatrix A B v).det) :
    powerTraceMatrix (normalizedMatrix A B v .x) = powerTraceMatrix A := by
  let N := monomialOrbitMatrix A B v
  let X := normalizedMatrix A B v .x
  have hs : SemiconjBy N X A := Matrix.mul_nonsing_inv_cancel_left N (A * N) hv
  have ht (k : ℕ) : (X ^ k).trace = (A ^ k).trace := by
    calc
      _ = (N⁻¹ * (N * X ^ k)).trace := by rw [Matrix.nonsing_inv_mul_cancel_left N _ hv]
      _ = (N⁻¹ * (A ^ k * N)).trace := by rw [(hs.pow_right k).eq]
      _ = _ := by rw [Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_right N _ hv]
  exact Matrix.ext fun _ _ => ht _

/-- Complex matrices with rows and columns indexed by the cells of the chart diagram. -/
private abbrev ComplexChartMatrix (μ : YoungDiagram) := Matrix (Cell μ) (Cell μ) ℂ

/-- The orbit matrix of a fixed vector varies continuously in a continuous family of matrix pairs. -/
private theorem continuous_monomialOrbitMatrix
    {A B : ℂ → ComplexChartMatrix μ} (hA : Continuous A) (hB : Continuous B)
    (v : Cell μ → ℂ) : Continuous fun t => monomialOrbitMatrix (A t) (B t) v := by
  apply continuous_matrix
  intro i j
  change Continuous fun t => (((A t) ^ j.1.2 * (B t) ^ j.1.1) *ᵥ v) i
  fun_prop

/-- The normalized border coordinates are continuous wherever the monomial orbit determinant is
nonzero. -/
private theorem continuousAt_normalizedCoords
    {A B : ℂ → ComplexChartMatrix μ} (hA : Continuous A) (hB : Continuous B)
    (v : Cell μ → ℂ) {t : ℂ} (hv : (monomialOrbitMatrix (A t) (B t) v).det ≠ 0) :
    ContinuousAt (fun s => normalizedCoords (A s) (B s) v) t := by
  let N := fun s => monomialOrbitMatrix (A s) (B s) v
  have hN : Continuous N := continuous_monomialOrbitMatrix hA hB v
  have hNinv : ContinuousAt (fun s => (N s)⁻¹) t :=
    (continuousAt_matrix_inv (N t) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hv)).comp
      hN.continuousAt
  rw [continuousAt_pi]
  intro w
  rcases w with ⟨⟨d, i, j⟩, _⟩
  cases d
  · change ContinuousAt (fun s => ((N s)⁻¹ * (A s * N s)) i j) t
    exact continuousAt_pi.mp (continuousAt_pi.mp (hNinv.mul (hA.continuousAt.mul hN.continuousAt)) i) j
  · change ContinuousAt (fun s => ((N s)⁻¹ * (B s * N s)) i j) t
    exact continuousAt_pi.mp (continuousAt_pi.mp (hNinv.mul (hB.continuousAt.mul hN.continuousAt)) i) j

/-- Vanishing along a continuous family of normalized charts extends to parameter zero when its
orbit matrix is invertible there and the excluded polynomial is nonzero. -/
private theorem eval_normalizedCoords_eq_zero_of_cofinite
    (f : MvPolynomial (ChartVar μ) ℂ) {A B : ℂ → ComplexChartMatrix μ}
    (hA : Continuous A) (hB : Continuous B) (v : Cell μ → ℂ) {q : Polynomial ℂ} (hq : q ≠ 0)
    (h0 : (monomialOrbitMatrix (A 0) (B 0) v).det ≠ 0)
    (hf : ∀ t, q.eval t ≠ 0 → (monomialOrbitMatrix (A t) (B t) v).det ≠ 0 →
      MvPolynomial.eval (normalizedCoords (A t) (B t) v) f = 0) :
    MvPolynomial.eval (normalizedCoords (A 0) (B 0) v) f = 0 := by
  have hN := (continuous_monomialOrbitMatrix hA hB v).matrix_det.continuousAt (x := (0 : ℂ))
  have hgood : ∃ᶠ t in 𝓝 (0 : ℂ), q.eval t ≠ 0 := by
    have hd := dense_univ.sdiff_finite (Polynomial.finite_setOfPred_isRoot hq)
    exact (mem_closure_iff_frequently.mp (hd (0 : ℂ))).mono fun _ ht => ht.2
  have hz := (hgood.and_eventually (hN.eventually_ne h0)).mono fun t ht => hf t ht.1 ht.2
  have hc := (MvPolynomial.continuous_eval f).continuousAt.comp (continuousAt_normalizedCoords hA hB v h0)
  exact tendsto_nhds_unique_of_frequently_eq hc tendsto_const_nhds hz

/-- Evaluates each polynomial entry of a matrix at the same complex parameter. -/
private def specializeMatrix (A : Matrix (Cell μ) (Cell μ) (Polynomial ℂ)) (t : ℂ) :
    ComplexChartMatrix μ :=
  (Polynomial.aeval t).mapMatrix A

/-- Entrywise specialization of a polynomial matrix gives a continuous complex matrix family. -/
private theorem continuous_specializeMatrix (A : Matrix (Cell μ) (Cell μ) (Polynomial ℂ)) :
    Continuous (specializeMatrix A) :=
  continuous_matrix fun i j => (A i j).continuous

/-- Specializing a matrix of constant polynomials recovers the original matrix. -/
private theorem specializeMatrix_const (A : ComplexChartMatrix μ) (t : ℂ) :
    specializeMatrix ((Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix A) t = A := by
  ext i j
  simp [specializeMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]

/-- Specializing the matrix pencil at zero recovers its first endpoint. -/
private theorem specializeMatrix_pencil_zero (A D : ComplexChartMatrix μ) :
    specializeMatrix (matrixPencil A D) 0 = A := by
  change (Polynomial.aeval (0 : ℂ)).mapMatrix _ = _
  rw [eval_matrixPencil]
  simp

/-- Specializing the matrix pencil at one recovers its second endpoint. -/
private theorem specializeMatrix_pencil_one (A D : ComplexChartMatrix μ) :
    specializeMatrix (matrixPencil A D) 1 = D := by
  change (Polynomial.aeval (1 : ℂ)).mapMatrix _ = _
  rw [eval_matrixPencil]
  simp

/-- The determinant of the power-trace matrix commutes with specialization of the parameter. -/
private theorem det_powerTraceMatrix_specialize
    (A : Matrix (Cell μ) (Cell μ) (Polynomial ℂ)) (t : ℂ) :
    (powerTraceMatrix A).det.eval t = (powerTraceMatrix (specializeMatrix A t)).det := by
  let e : Polynomial ℂ →+* ℂ := (Polynomial.aeval t).toRingHom
  change e (powerTraceMatrix A).det = (powerTraceMatrix (e.mapMatrix A)).det
  rw [RingHom.map_det, map_powerTraceMatrix]

/-- For a constant vector, specializing the power-orbit determinant gives the orbit determinant of
the specialized matrix. -/
private theorem det_powerOrbitMatrix_specialize
    (A : Matrix (Cell μ) (Cell μ) (Polynomial ℂ)) (w : Cell μ → ℂ) (t : ℂ) :
    (powerOrbitMatrix A (Polynomial.C ∘ w)).det.eval t =
      (powerOrbitMatrix (specializeMatrix A t) w).det := by
  let e : Polynomial ℂ →+* ℂ := (Polynomial.aeval t).toRingHom
  change e (powerOrbitMatrix A (Polynomial.C ∘ w)).det = (powerOrbitMatrix (e.mapMatrix A) w).det
  rw [RingHom.map_det, map_powerOrbitMatrix]
  have he : e ∘ (Polynomial.C ∘ w) = w := funext fun i => Polynomial.aeval_C (x := t) (w i)
  rw [he]

/-- Vanishing on the nonzero power-trace determinant locus extends to the normalized chart of a
commuting pair when the first matrix has a cyclic vector and the monomial orbit is a basis. -/
private theorem eval_normalizedCoords_eq_zero_of_cyclic
    (f : MvPolynomial (ChartVar μ) ℂ)
    (hf : ∀ (z : ChartVar μ → ℂ), IsChartPoint μ z →
      (powerTraceMatrix (mulMat μ z .x)).det ≠ 0 → MvPolynomial.eval z f = 0)
    {A B : ComplexChartMatrix μ} (h : Commute A B) (v : Cell μ → ℂ)
    (hv : (monomialOrbitMatrix A B v).det ≠ 0) {w : Cell μ → ℂ}
    (hw : IsCyclicVector (Matrix.toLinAlgEquiv' A) w) :
    MvPolynomial.eval (normalizedCoords A B v) f = 0 := by
  let E : ComplexChartMatrix μ ≃ₐ[ℂ] Module.End ℂ (Cell μ → ℂ) := Matrix.toLinAlgEquiv'
  obtain ⟨p, hp⟩ := hw.exists_aeval_eq_of_commute (h.symm.map E)
  have hB : Polynomial.aeval A p = B :=
    E.injective ((Polynomial.aeval_algHom_apply E A p).symm.trans hp)
  let β : Cell μ → ℂ := fun i => ((Fintype.equivFin (Cell μ) i).val : ℂ)
  have hβ : Function.Injective β :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin (Cell μ)).injective)
  let D := Matrix.diagonal β
  let X := matrixPencil A D
  let Y := Polynomial.aeval X p
  have hX0 : specializeMatrix X 0 = A := specializeMatrix_pencil_zero A D
  have hY (t : ℂ) : specializeMatrix Y t = Polynomial.aeval (specializeMatrix X t) p :=
    (Polynomial.aeval_algHom_apply (Polynomial.aeval t).mapMatrix X p).symm
  have hY0 : specializeMatrix Y 0 = B := by rw [hY, hX0, hB]
  have hq : (powerTraceMatrix X).det ≠ 0 := by
    intro hzero
    have he := det_powerTraceMatrix_specialize X 1
    rw [hzero, Polynomial.eval_zero, specializeMatrix_pencil_one A D] at he
    exact det_powerTraceMatrix_diagonal_ne_zero β hβ he.symm
  have hc := eval_normalizedCoords_eq_zero_of_cofinite f
    (continuous_specializeMatrix X) (continuous_specializeMatrix Y) v hq
    (by rwa [hX0, hY0])
  rw [hX0, hY0] at hc
  apply hc
  intro t hqt hvt
  let A' := specializeMatrix X t
  let B' := specializeMatrix Y t
  have hab : Commute A' B' := by
    change Commute A' (specializeMatrix Y t)
    rw [hY]
    simpa only [Polynomial.aeval_X] using
      (Commute.all (Polynomial.X : Polynomial ℂ) p).map (Polynomial.aeval A')
  have hunit := isUnit_iff_ne_zero.mpr hvt
  apply hf _ (normalizedCoords_isChartPoint hab hunit)
  rw [mulMat_normalizedCoords hab hunit, powerTraceMatrix_normalized hunit]
  exact (det_powerTraceMatrix_specialize X t) ▸ hqt

/-- On a nonempty complex diagram chart, a polynomial vanishing wherever the power-trace
determinant is nonzero vanishes at every chart point. -/
private theorem eval_chart_eq_zero_of_powerTrace
    (f : MvPolynomial (ChartVar μ) ℂ)
    (hf : ∀ (z : ChartVar μ → ℂ), IsChartPoint μ z →
      (powerTraceMatrix (mulMat μ z .x)).det ≠ 0 → MvPolynomial.eval z f = 0)
    {z : ChartVar μ → ℂ} (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells) :
    MvPolynomial.eval z f = 0 := by
  let A := mulMat μ z .x
  let B := mulMat μ z .y
  let E : ComplexChartMatrix μ ≃ₐ[ℂ] Module.End ℂ (Cell μ → ℂ) := Matrix.toLinAlgEquiv'
  let v : Cell μ → ℂ := Pi.single ⟨(0, 0), h0⟩ 1
  obtain ⟨d, w, hcomm, hw⟩ := exists_commute_isCyclicVector (E B)
  let D := E.symm d
  have hd : Commute B D := by simpa [D] using hcomm.map E.symm
  let X := matrixPencil A D
  let Y := (Polynomial.C : ℂ →+* Polynomial ℂ).mapMatrix B
  have hc : Commute Y X := commute_matrixPencil (show Commute A B from hz).symm hd
  have hX0 : specializeMatrix X 0 = A := specializeMatrix_pencil_zero A D
  have hY (t : ℂ) : specializeMatrix Y t = B := specializeMatrix_const B t
  have hq : (powerOrbitMatrix X (Polynomial.C ∘ w)).det ≠ 0 := by
    intro hzero
    have he := det_powerOrbitMatrix_specialize X w 1
    rw [hzero, Polynomial.eval_zero, specializeMatrix_pencil_one A D] at he
    apply (isCyclicVector_toLin_iff D w).mp _ he.symm
    change IsCyclicVector (E (E.symm d)) w
    simpa only [AlgEquiv.apply_symm_apply] using hw
  have hzero := eval_normalizedCoords_eq_zero_of_cofinite f
    (continuous_specializeMatrix X) (continuous_specializeMatrix Y) v hq
    (by rw [hX0, hY, monomialOrbitMatrix_chart hz h0, Matrix.det_one]; exact one_ne_zero)
  rw [hX0, hY, normalizedCoords_chart hz h0] at hzero
  apply hzero
  intro t hqt hvt
  have h := hc.symm.map (Polynomial.aeval t).mapMatrix
  have hw' := (isCyclicVector_toLin_iff (specializeMatrix X t) w).mpr
    ((det_powerOrbitMatrix_specialize X w t) ▸ hqt)
  exact eval_normalizedCoords_eq_zero_of_cyclic f hf h v hvt hw'

/-- A nonzero power-trace determinant gives an ordering of the chart spectrum by pairwise distinct
plane points. -/
private theorem exists_injective_orderedSpectrum_of_powerTrace (p : ChartRing μ →ₐ[ℂ] ℂ)
    (hn : (powerTraceMatrix (mulMat μ (chartHomEquiv μ p).1 .x)).det ≠ 0) :
    ∃ P : Cell μ → Fin 2 → ℂ, Function.Injective P ∧ HasOrderedSpectrum (chartFamilyEquiv μ p).1 P := by
  let hz := (chartHomEquiv μ p).2
  obtain ⟨P, hP⟩ := exists_orderedTrace hz
  refine ⟨P, ?_, ?_⟩
  · have hx : Function.Injective (fun i => P i 0) :=
      injective_of_det_powerTraceMatrix_ne_zero hn fun k => by
        have he (i : Cell μ) : MvPolynomial.eval (P i) (ChartBasis.dirVar .x) = P i 0 :=
          MvPolynomial.eval_X 0
        simpa only [map_pow, ChartBasis.ev_dirVar, he] using hP (ChartBasis.dirVar .x ^ k)
    exact fun i j h => hx (congrFun h 0)
  · exact (hasOrderedSpectrum_pointIdeal_iff hz P).mpr ((charpoly_eq_iff_trace_eq hz P).mpr hP)

/-- Applying a chart-ring point to a polynomial class evaluates that polynomial at the
corresponding border coordinates. -/
private theorem chart_apply_mk (p : ChartRing μ →ₐ[ℂ] ℂ) (f : MvPolynomial (ChartVar μ) ℂ) :
    p (Ideal.Quotient.mk (chartIdeal μ) f) = MvPolynomial.eval (chartHomEquiv μ p).1 f := by
  change (p.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal μ))) f = _
  rw [MvPolynomial.aeval_unique (p.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal μ))),
    MvPolynomial.aeval_eq_eval]
  rfl

/-- Distinct-point configurations are dense in every complex monomial-basis chart.

This proves the chart density consequence of Fogarty's theorem recorded in Haiman,
Proposition 3.2.2. It uses the commuting-matrix deformation via the centralizer
described in Basili, §2, and the density statement in Haiman (1994), Proposition 6.1.1. -/
theorem chartDistinctPointsDense (μ : YoungDiagram) : ChartDistinctPointsDense μ := by
  classical
  intro a ha p
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  by_cases h0 : (0, 0) ∈ μ.cells
  · rw [chart_apply_mk]
    apply eval_chart_eq_zero_of_powerTrace f _ (chartHomEquiv μ p).2 h0
    intro z hz hn
    let q := (chartHomEquiv μ).symm ⟨z, hz⟩
    have hq : chartHomEquiv μ q = ⟨z, hz⟩ := (chartHomEquiv μ).apply_symm_apply _
    obtain ⟨P, hi, hs⟩ := exists_injective_orderedSpectrum_of_powerTrace q (by simpa only [hq] using hn)
    simpa only [chart_apply_mk, hq] using ha q P hi hs
  · have : IsEmpty (Cell μ) :=
      ⟨fun c => h0 (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.2)⟩
    obtain ⟨q, P, hi, hs⟩ := exists_distinct_orderedSpectrum_chart μ
    have hpq : p = q := (chartHomEquiv μ).injective
      (Subtype.ext (funext fun c => isEmptyElim c.1.2.1))
    rw [hpq]
    exact ha q P hi hs

/-- Each label of the isospectral fibre recovers the full input subscheme. -/
theorem comap_orderedSpectrumFibreIdeal_eq (p : ChartRing μ →ₐ[ℂ] ℂ) (i : Cell μ) :
    (orderedSpectrumFibreIdeal μ (Cell μ) p).comap (MvPolynomial.rename (Prod.mk i)) =
      (chartFamilyEquiv μ p).1 :=
  comap_orderedSpectrumFibreIdeal_eq_of_dense_distinct (chartDistinctPointsDense μ) p i

/-- Recovery also holds for any set of labels of the right cardinality. -/
theorem comap_orderedSpectrumFibreIdeal_eq_of_card {ι : Type*} [Fintype ι]
    (p : ChartRing μ →ₐ[ℂ] ℂ) (hι : Fintype.card ι = Fintype.card (Cell μ)) (i : ι) :
    (orderedSpectrumFibreIdeal μ ι p).comap (MvPolynomial.rename (Prod.mk i)) =
      (chartFamilyEquiv μ p).1 := by
  let e : ι ≃ Cell μ := Fintype.equivOfCardEq hι
  let r := MvPolynomial.rename (R := ℂ) (e.prodCongr (Equiv.refl (Fin 2)))
  refine le_antisymm (fun f hf => ?_) (chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal p i)
  change MvPolynomial.rename (Prod.mk i) f ∈ orderedSpectrumFibreIdeal μ ι p at hf
  have hm := Ideal.mem_map_of_mem r hf
  rw [map_rename_orderedSpectrumFibreIdeal e p] at hm
  apply SetLike.le_def.mp (le_of_eq (comap_orderedSpectrumFibreIdeal_eq p (e i)))
  change MvPolynomial.rename (Prod.mk (e i)) f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p
  have he : (e.prodCongr (Equiv.refl (Fin 2))) ∘ Prod.mk i = Prod.mk (e i) := funext fun _ => rfl
  simpa only [r, MvPolynomial.rename_rename, he] using hm

/-- At disjoint inputs, the output fibre contains the product precisely when the
output plane ideal is the intersection of the input ideals. The inputs may be
nonreduced or empty, and all three Hilbert points can be given in their own charts. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf {ν lam : YoungDiagram}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ≤ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ↔
        (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 :=
  orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery_or_empty p p₁ p₂ hc hι hκ
    (fun ⟨i⟩ => ⟨i, comap_orderedSpectrumFibreIdeal_eq_of_card p₁ hι i⟩)
    (fun ⟨j⟩ => ⟨j, comap_orderedSpectrumFibreIdeal_eq_of_card p₂ hκ j⟩)

end
end Isospectral
end UnionCorr
