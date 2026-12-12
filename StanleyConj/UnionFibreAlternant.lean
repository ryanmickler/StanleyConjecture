import StanleyConj.UnionIsospectralFibre
import StanleyConj.WGADensePoints
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Alternating coefficients of isospectral fibres

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
[Proposition 3.7.2 and equations (38)–(39)](https://arxiv.org/pdf/math/0010246v2#page=17),
uses alternation to map a product of functions on the labelled points to the
top exterior power of the tautological quotient. We use the chart basis to
express this map as a determinant with values in the chart ring.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr.Isospectral

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]
variable {μ : YoungDiagram} {z : ChartVar μ → R}

/-- Extracts the two plane exponents belonging to one label of an ordered monomial. -/
private def labelExponent (d : Cell μ × Fin 2 →₀ ℕ) (i : Cell μ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => d (i, j))

/-- Assembling the separate label exponents and restricting to one label recovers its original
exponent. -/
private theorem labelExponent_sum_mapDomain (d : Cell μ → Fin 2 →₀ ℕ) (i : Cell μ) :
    labelExponent (∑ k, Finsupp.mapDomain (Prod.mk k) (d k)) i = d i := by
  classical
  ext j
  change (∑ k, Finsupp.mapDomain (Prod.mk k) (d k)) (i, j) = d i j
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.mapDomain_apply (fun _ _ h => congrArg Prod.snd h) _ j
  · intro k _ hk
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨l, h⟩; exact hk (congrArg Prod.fst h))
  · simp

/-- The determinant coefficient of an ordered polynomial in the basis of the
plane quotient. The rows of the determinant correspond to the point labels. -/
def orderedAlternatingCoefficient (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells) :
    MvPolynomial (Cell μ × Fin 2) R →ₗ[R] R :=
  (MvPolynomial.basisMonomials (Cell μ × Fin 2) R).constr R fun d =>
    (Matrix.of fun i => ChartBasis.phi hz h0 (monomial (labelExponent d i) 1)).det

/-- For a monic labelled monomial the alternating coefficient is the determinant of the
chart-coordinate vectors of its one-label factors. -/
@[simp] private theorem orderedAlternatingCoefficient_monomial_one
    (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells) (d : Cell μ × Fin 2 →₀ ℕ) :
    orderedAlternatingCoefficient hz h0 (monomial d 1) =
      (Matrix.of fun i => ChartBasis.phi hz h0 (monomial (labelExponent d i) 1)).det :=
  Module.Basis.constr_basis _ _ _ _

/-- On a product of one polynomial at each label, the alternating coefficient
is the determinant of the coordinate rows of those polynomials. -/
theorem orderedAlternatingCoefficient_prod
    (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells) (f : Cell μ → MvPolynomial (Fin 2) R) :
    orderedAlternatingCoefficient hz h0 (∏ i, rename (Prod.mk i) (f i)) =
      (Matrix.of fun i => ChartBasis.phi hz h0 (f i)).det := by
  let m := (MultilinearMap.mkPiAlgebra R (Cell μ) (MvPolynomial (Cell μ × Fin 2) R)).compLinearMap
    (fun i => (rename (R := R) (Prod.mk i : Fin 2 → Cell μ × Fin 2)).toLinearMap)
  let a := (orderedAlternatingCoefficient hz h0).compMultilinearMap m
  let b := (Matrix.detRowAlternating (n := Cell μ) (R := R)).toMultilinearMap.compLinearMap
    (fun _ => ChartBasis.phi hz h0)
  have he : a = b := by
    apply Module.Basis.ext_multilinear (fun _ => MvPolynomial.basisMonomials (Fin 2) R)
    intro d
    change orderedAlternatingCoefficient hz h0 (∏ i, rename (Prod.mk i) (monomial (d i) 1)) =
      (Matrix.of fun i => ChartBasis.phi hz h0 (monomial (d i) 1)).det
    simp only [rename_monomial, ← monomial_sum_one, orderedAlternatingCoefficient_monomial_one,
      labelExponent_sum_mapDomain]
  exact DFunLike.congr_fun he f

/-- The coefficients of a polynomial in the chart monomial basis commute with base change. -/
private theorem map_chartPhi (g : R →+* S) (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (f : MvPolynomial (Fin 2) R) (j : Cell μ) :
    g (ChartBasis.phi hz h0 f j) = ChartBasis.phi (hz.map g) h0 (MvPolynomial.map g f) j := by
  rw [ChartBasis.phi_apply, ChartBasis.phi_apply, RingHom.map_mulVec, ← RingHom.mapMatrix_apply,
    ChartBasis.map_ev]
  congr 1
  funext k
  by_cases hk : k = ⟨(0, 0), h0⟩ <;> simp [hk]

/-- Alternating coefficients commute with specialization of the chart ring. -/
theorem map_orderedAlternatingCoefficient
    (g : R →+* S) (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (f : MvPolynomial (Cell μ × Fin 2) R) :
    g (orderedAlternatingCoefficient hz h0 f) =
      orderedAlternatingCoefficient (hz.map g) h0 (MvPolynomial.map g f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    have he : g (orderedAlternatingCoefficient hz h0 (monomial d 1)) =
        orderedAlternatingCoefficient (hz.map g) h0 (monomial d 1) := by
      simp only [orderedAlternatingCoefficient_monomial_one]
      refine (RingHom.map_det g _).trans (congrArg Matrix.det ?_)
      ext i j
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_monomial, map_one] using
        map_chartPhi g hz h0 (monomial (labelExponent d i) 1) j
    have hr : monomial d r = r • (monomial d 1 : MvPolynomial (Cell μ × Fin 2) R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hs : monomial d (g r) = g r • (monomial d 1 : MvPolynomial (Cell μ × Fin 2) S) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [map_monomial, hr, hs]
    simp only [LinearMap.map_smul, smul_eq_mul, map_mul, he]
  | add f h hf hh => simp only [map_add, hf, hh]

/-- Replacing one row of the identity matrix by a vector gives the entry on that row's diagonal as
the determinant. -/
private theorem det_updateRow_one (v : Cell μ → R) (i : Cell μ) :
    ((1 : Matrix (Cell μ) (Cell μ) R).updateRow i v).det = v i := by
  classical
  have hv : (∑ j : Cell μ, v j • (1 : Matrix (Cell μ) (Cell μ) R) j) = v := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply, smul_eq_mul]
  simpa only [hv, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix (Cell μ) (Cell μ) R) i v

/-- An ordered family ideal over a complex algebra annihilated by the alternating coefficient contracts
to the plane ideal in every slot. The proof chooses a complementary set of
chart monomials for each coefficient of the class in the tautological basis. -/
theorem comap_orderedSpectrumFibreIdeal_eq_of_alternatingCoefficient
    [Algebra ℂ R] (p : ChartRing μ →ₐ[ℂ] R) (i : Cell μ)
    (h0 : (0, 0) ∈ μ.cells)
    (hvan : ∀ f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p,
      orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0 f = 0) :
    (orderedSpectrumFibreIdeal μ (Cell μ) p).comap (rename (Prod.mk i)) =
      (chartFamilyEquiv μ p).1 := by
  classical
  refine le_antisymm ?_ (chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal p i)
  intro a ha
  let hz := (chartHomEquiv μ p).2
  change a ∈ pointIdeal μ (chartHomEquiv μ p).1
  rw [ChartBasis.mem_pointIdeal_iff hz h0]
  ext j
  let e := Equiv.swap i j
  let f (k : Cell μ) : MvPolynomial (Fin 2) R := if k = i then a else cellMono (e k).1
  have hm : (∏ k, rename (Prod.mk k) (f k)) ∈ orderedSpectrumFibreIdeal μ (Cell μ) p := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact Ideal.mul_mem_right _ _ (by simpa [f] using ha)
  have h := hvan _ hm
  rw [orderedAlternatingCoefficient_prod] at h
  have hmat : (Matrix.of fun k => ChartBasis.phi hz h0 (f k)) =
      ((1 : Matrix (Cell μ) (Cell μ) R).updateRow (e i) (ChartBasis.phi hz h0 a)).submatrix e id := by
    ext k l
    by_cases hk : k = i
    · subst k
      simp [f]
    · have hk' : e k ≠ e i := fun hki => hk (e.injective hki)
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.updateRow_apply, hk', hk, f,
        if_false, id_eq, ChartBasis.phi_apply]
      rw [ChartBasis.ev_cellMono_mulVec]
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  change (Matrix.of fun k => ChartBasis.phi hz h0 (f k)).det = 0 at h
  rw [hmat, Matrix.det_permute, det_updateRow_one, show e i = j from Equiv.swap_apply_left _ _] at h
  have hu : IsUnit (((Equiv.Perm.sign e : ℤˣ) : ℤ) : R) :=
    (Equiv.Perm.sign e).isUnit.map (Int.castRingHom R)
  exact hu.mul_right_eq_zero.mp h

/-- Evaluations of the chart basis, with the point labels as columns. -/
def chartEvaluationMatrix (P : Cell μ → Fin 2 → R) : Matrix (Cell μ) (Cell μ) R :=
  Matrix.of fun j i => eval (P i) (cellMono j.1)

/-- At a plane point where the family ideal vanishes, evaluate a polynomial by expanding its
quotient class in the cell monomial basis. -/
private theorem eval_eq_sum_phi (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (P : Fin 2 → R) (hP : pointIdeal μ z ≤ RingHom.ker (eval P)) (f : MvPolynomial (Fin 2) R) :
    eval P f = ∑ j, ChartBasis.phi hz h0 f j * eval P (cellMono j.1) := by
  have hm : f - ∑ j, ChartBasis.phi hz h0 f j • cellMono j.1 ∈ pointIdeal μ z := by
    rw [ChartBasis.mem_pointIdeal_iff hz h0, map_sub, ChartBasis.phi_sum, sub_self]
  have he := sub_eq_zero.mp (by
    simpa only [RingHom.mem_ker, map_sub] using hP hm)
  simpa only [map_sum, smul_eq_C_mul, map_mul, eval_C] using he

/-- For a product of one-label factors, multiplying the alternating coefficient by the evaluation
determinant gives the signed sum of the relabelled evaluations. -/
private theorem alternating_evaluations_prod (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (P : Cell μ → Fin 2 → R) (hP : ∀ i, pointIdeal μ z ≤ RingHom.ker (eval (P i)))
    (f : Cell μ → MvPolynomial (Fin 2) R) :
    orderedAlternatingCoefficient hz h0 (∏ i, rename (Prod.mk i) (f i)) * (chartEvaluationMatrix P).det =
      ∑ σ : Equiv.Perm (Cell μ), Equiv.Perm.sign σ •
        aeval (fun j : Cell μ × Fin 2 => P (σ.symm j.1) j.2) (∏ i, rename (Prod.mk i) (f i)) := by
  classical
  have hm : (Matrix.of fun i => ChartBasis.phi hz h0 (f i)) * chartEvaluationMatrix P =
      Matrix.of (fun i j => eval (P j) (f i)) := by
    ext i j
    simp only [Matrix.mul_apply, chartEvaluationMatrix, Matrix.of_apply]
    exact (eval_eq_sum_phi hz h0 (P j) (hP j) (f i)).symm
  rw [orderedAlternatingCoefficient_prod, ← Matrix.det_mul, hm, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  rw [map_prod, ← Equiv.prod_comp σ (fun i : Cell μ =>
    aeval (fun j : Cell μ × Fin 2 => P (σ.symm j.1) j.2) (rename (Prod.mk i) (f i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [aeval_rename]
  change eval (P i) (f (σ i)) = eval (P (σ.symm (σ i))) (f (σ i))
  rw [Equiv.symm_apply_apply]

/-- A monic ordered monomial factors as the product of its one-label monomials. -/
private theorem monomial_eq_prod_labelExponent (d : Cell μ × Fin 2 →₀ ℕ) :
    (monomial d 1 : MvPolynomial (Cell μ × Fin 2) R) =
      ∏ i, rename (Prod.mk i) (monomial (labelExponent d i) 1) := by
  simp only [rename_monomial, ← monomial_sum_one]
  congr 1
  apply congrArg (monomial (R := R))
  apply Finsupp.ext
  rintro ⟨i, j⟩
  exact (DFunLike.congr_fun (labelExponent_sum_mapDomain (labelExponent d) i) j).symm

/-- Multiplying the alternating coefficient by the determinant of the basis
evaluations gives the signed sum of evaluations over permutations of the points. -/
theorem orderedAlternatingCoefficient_mul_det_eval (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (P : Cell μ → Fin 2 → R) (hP : ∀ i, pointIdeal μ z ≤ RingHom.ker (eval (P i)))
    (f : MvPolynomial (Cell μ × Fin 2) R) :
    orderedAlternatingCoefficient hz h0 f * (chartEvaluationMatrix P).det =
      ∑ σ : Equiv.Perm (Cell μ), Equiv.Perm.sign σ •
        aeval (fun j : Cell μ × Fin 2 => P (σ.symm j.1) j.2) f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    have h := alternating_evaluations_prod hz h0 P hP (fun i => monomial (labelExponent d i) 1)
    rw [← monomial_eq_prod_labelExponent d] at h
    have hr : monomial d r = r • (monomial d 1 : MvPolynomial (Cell μ × Fin 2) R) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hr, LinearMap.map_smul, smul_mul_assoc, h, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [MvPolynomial.smul_eq_C_mul, map_mul, aeval_C, ← smul_eq_mul, smul_comm]
    rfl
  | add f g hf hg =>
    simp only [map_add, smul_add, Finset.sum_add_distrib, add_mul, hf, hg]

/-- Polynomial evaluation on a finite family of distinct plane points over a field realizes every
function on the labels. -/
private theorem surjective_eval_of_injective {K : Type*} [Field K]
    (P : Cell μ → Fin 2 → K) (hP : Function.Injective P) :
    Function.Surjective (fun f : MvPolynomial (Fin 2) K => fun i => eval (P i) f) := by
  let I (i : Cell μ) := RingHom.ker (eval (P i))
  have hI (i : Cell μ) : (I i).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, eval_C a⟩)
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    let := hI i
    let := hI j
    apply Ideal.isCoprime_of_isMaximal
    intro he
    apply hij (hP ?_)
    funext d
    have hmem : X d - C (P i d) ∈ I i := by simp [I, RingHom.mem_ker]
    have hm : X d - C (P i d) ∈ I j := he ▸ hmem
    have hzero : eval (P j) (X d - C (P i d)) = 0 := RingHom.mem_ker.mp hm
    exact (sub_eq_zero.mp (by simpa only [map_sub, eval_X, eval_C] using hzero)).symm
  intro u
  obtain ⟨f, hf⟩ := Ideal.pi_mkQ_surjective hc (fun i => Ideal.Quotient.mk (I i) (C (u i)))
  refine ⟨f, funext fun i => ?_⟩
  have he : f - C (u i) ∈ I i := Ideal.Quotient.eq.mp (congrFun hf i)
  have hz : eval (P i) (f - C (u i)) = 0 := RingHom.mem_ker.mp he
  exact sub_eq_zero.mp (by simpa only [map_sub, eval_C] using hz)

/-- Evaluating a quotient monomial basis at as many distinct points of the family as there are
basis elements gives an invertible matrix. -/
theorem isUnit_det_chartEvaluationMatrix {K : Type*} [Field K]
    {z : ChartVar μ → K} (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (P : Cell μ → Fin 2 → K) (hP : ∀ i, pointIdeal μ z ≤ RingHom.ker (eval (P i)))
    (hi : Function.Injective P) : IsUnit (chartEvaluationMatrix P).det := by
  classical
  apply (Matrix.isUnit_iff_isUnit_det (chartEvaluationMatrix P)).mp
  apply Matrix.vecMul_surjective_iff_isUnit.mp
  intro u
  obtain ⟨f, hf⟩ := surjective_eval_of_injective P hi u
  refine ⟨ChartBasis.phi hz h0 f, funext fun i => ?_⟩
  change (∑ j, ChartBasis.phi hz h0 f j * eval (P i) (cellMono j.1)) = u i
  exact (eval_eq_sum_phi hz h0 (P i) (hP i) f).symm.trans (congrFun hf i)

/-- The distinct-point density statement for a monomial chart, expressed by
testing functions at complex points. This is the chart form of the density
consequence of Fogarty's theorem in Haiman, Proposition 3.2.2. -/
def ChartDistinctPointsDense (μ : YoungDiagram) : Prop :=
  ∀ a : ChartRing μ, (∀ (p : ChartRing μ →ₐ[ℂ] ℂ) (P : Cell μ → Fin 2 → ℂ),
    Function.Injective P → HasOrderedSpectrum (chartFamilyEquiv μ p).1 P → p a = 0) →
      ∀ p : ChartRing μ →ₐ[ℂ] ℂ, p a = 0

/-- Over a chart point with pairwise distinct ordered spectrum, the alternating coefficient
annihilates the isospectral fibre ideal. -/
private theorem orderedAlternatingCoefficient_eq_zero_of_distinct
    (p : ChartRing μ →ₐ[ℂ] ℂ) (h0 : (0, 0) ∈ μ.cells)
    (P : Cell μ → Fin 2 → ℂ) (hi : Function.Injective P)
    (hs : HasOrderedSpectrum (chartFamilyEquiv μ p).1 P)
    (f : MvPolynomial (Cell μ × Fin 2) ℂ) (hf : f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p) :
    orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0 f = 0 := by
  let hz := (chartHomEquiv μ p).2
  have hP (i : Cell μ) : pointIdeal μ (chartHomEquiv μ p).1 ≤ RingHom.ker (eval (P i)) :=
    fun a ha => RingHom.mem_ker.mpr (hs.isNilpotent_eval_of_mem ha i).eq_zero
  have hzero (σ : Equiv.Perm (Cell μ)) :
      aeval (fun j : Cell μ × Fin 2 => P (σ.symm j.1) j.2) f = 0 := by
    have hQ : HasOrderedSpectrum (chartFamilyEquiv μ p).1 (fun i => P (σ.symm i)) := by
      refine ⟨hs.finite, hs.free, fun b => (hs.charpoly_eq b).trans ?_⟩
      exact (Equiv.prod_comp σ.symm (fun i => Polynomial.X - Polynomial.C (eval (P i) b))).symm
    exact (orderedSpectrumFibreIdeal_le_ker_iff p _).mpr hQ hf
  apply (isUnit_det_chartEvaluationMatrix hz h0 P hP hi).mul_left_eq_zero.mp
  rw [orderedAlternatingCoefficient_mul_det_eval hz h0 P hP]
  simp only [hzero, smul_zero, Finset.sum_const_zero]

/-- The universal alternating coefficient specializes to the alternating coefficient calculated at
the chart point. -/
theorem map_universal_orderedAlternatingCoefficient [Algebra ℂ R] (p : ChartRing μ →ₐ[ℂ] R)
    (h0 : (0, 0) ∈ μ.cells) (f : OrderedChartRing μ (Cell μ)) :
    p (orderedAlternatingCoefficient (chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))).2 h0 f) =
      orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0 (MvPolynomial.map p.toRingHom f) := by
  let z := chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))
  have hz : (⟨p.toRingHom ∘ z.1, z.2.map p.toRingHom⟩ : {w : ChartVar μ → R // IsChartPoint μ w}) =
      chartHomEquiv μ p := by
    apply Subtype.ext
    funext c
    rfl
  let E (w : {w : ChartVar μ → R // IsChartPoint μ w}) :=
    orderedAlternatingCoefficient w.2 h0 (MvPolynomial.map p.toRingHom f)
  calc
    p (orderedAlternatingCoefficient z.2 h0 f) = E ⟨p.toRingHom ∘ z.1, z.2.map p.toRingHom⟩ :=
      map_orderedAlternatingCoefficient p.toRingHom z.2 h0 f
    _ = E (chartHomEquiv μ p) := congrArg E hz

/-- Density of the distinct-point locus makes the alternating coefficient
annihilate every fixed fibre ideal. Reduction is taken in the total chart
before specializing its coefficients. -/
theorem orderedAlternatingCoefficient_vanishes_on_fibre
    (hdense : ChartDistinctPointsDense μ) (p : ChartRing μ →ₐ[ℂ] ℂ) (h0 : (0, 0) ∈ μ.cells)
    (f : MvPolynomial (Cell μ × Fin 2) ℂ) (hf : f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p) :
    orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0 f = 0 := by
  have hp : Function.Surjective p.toRingHom := fun c => ⟨_, p.commutes c⟩
  obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective
    (MvPolynomial.map p.toRingHom) (map_surjective _ hp)).mp hf
  have h := hdense (orderedAlternatingCoefficient (chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))).2 h0 g)
    (fun q P hi hs => (map_universal_orderedAlternatingCoefficient q h0 g).trans
      (orderedAlternatingCoefficient_eq_zero_of_distinct q h0 P hi hs _
        (Ideal.mem_map_of_mem (mapAlgHom q) hg))) p
  exact (map_universal_orderedAlternatingCoefficient p h0 g).symm.trans h

/-- Contraction recovers the plane ideal of any fibre on a chart with dense
distinct-point locus. In particular the plane ideal can be nonreduced. -/
theorem comap_orderedSpectrumFibreIdeal_eq_of_dense_distinct
    (hdense : ChartDistinctPointsDense μ) (p : ChartRing μ →ₐ[ℂ] ℂ) (i : Cell μ) :
    (orderedSpectrumFibreIdeal μ (Cell μ) p).comap (rename (Prod.mk i)) =
      (chartFamilyEquiv μ p).1 := by
  have h0 := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
  exact comap_orderedSpectrumFibreIdeal_eq_of_alternatingCoefficient p i h0
    (orderedAlternatingCoefficient_vanishes_on_fibre hdense p h0)

/-- The matrix of the trace pairing on pairs of chart monomials. -/
private def chartTraceMatrix (hz : IsChartPoint μ z) : Matrix (Cell μ) (Cell μ) R :=
  Matrix.of fun i j => (ChartBasis.ev hz (cellMono i.1 * cellMono j.1)).trace

/-- The matrix of the chart trace pairing commutes with extension of coefficients. -/
private theorem map_chartTraceMatrix (g : R →+* S) (hz : IsChartPoint μ z) :
    g.mapMatrix (chartTraceMatrix hz) = chartTraceMatrix (hz.map g) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, chartTraceMatrix, Matrix.of_apply]
  rw [AddMonoidHom.map_trace g]
  change (g.mapMatrix (ChartBasis.ev hz _)).trace = _
  rw [ChartBasis.map_ev]
  simp only [cellMono, map_mul, map_pow, MvPolynomial.map_X]

/-- At an ordered spectrum the trace matrix is the monomial evaluation matrix times its transpose,
including when labels coincide. -/
private theorem chartTraceMatrix_eq (p : ChartRing μ →ₐ[ℂ] ℂ) (P : Cell μ → Fin 2 → ℂ)
    (hs : HasOrderedSpectrum (chartFamilyEquiv μ p).1 P) :
    chartTraceMatrix (chartHomEquiv μ p).2 = (chartEvaluationMatrix P) * (chartEvaluationMatrix P)ᵀ := by
  classical
  have h := (charpoly_eq_iff_trace_eq (chartHomEquiv μ p).2 P).mp
    ((hasOrderedSpectrum_pointIdeal_iff (chartHomEquiv μ p).2 P).mp hs)
  ext i j
  change (ChartBasis.ev (chartHomEquiv μ p).2 (cellMono i.1 * cellMono j.1)).trace =
    ∑ k, eval (P k) (cellMono i.1) * eval (P k) (cellMono j.1)
  rw [h]
  simp only [map_mul]

/-- The determinant of the trace pairing in the universal chart monomial basis. -/
private def chartTraceDet (μ : YoungDiagram) : ChartRing μ :=
  (chartTraceMatrix (chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))).2).det

/-- At an ordered spectrum the universal trace determinant specializes to the square of the
monomial evaluation determinant. -/
private theorem chartTraceDet_eq (p : ChartRing μ →ₐ[ℂ] ℂ) (P : Cell μ → Fin 2 → ℂ)
    (hs : HasOrderedSpectrum (chartFamilyEquiv μ p).1 P) :
    p (chartTraceDet μ) = (chartEvaluationMatrix P).det ^ 2 := by
  let z := chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))
  have hz : (⟨p.toRingHom ∘ z.1, z.2.map p.toRingHom⟩ : {w : ChartVar μ → ℂ // IsChartPoint μ w}) =
      chartHomEquiv μ p := by
    apply Subtype.ext
    funext c
    rfl
  let T (w : {w : ChartVar μ → ℂ // IsChartPoint μ w}) := chartTraceMatrix w.2
  have ht : p.toRingHom.mapMatrix (chartTraceMatrix z.2) = T (chartHomEquiv μ p) := by
    calc
      _ = T ⟨p.toRingHom ∘ z.1, z.2.map p.toRingHom⟩ := map_chartTraceMatrix p.toRingHom z.2
      _ = _ := congrArg T hz
  calc
    _ = (p.toRingHom.mapMatrix (chartTraceMatrix z.2)).det := RingHom.map_det p.toRingHom _
    _ = (T (chartHomEquiv μ p)).det := congrArg Matrix.det ht
    _ = _ := by
      change (chartTraceMatrix (chartHomEquiv μ p).2).det = _
      rw [chartTraceMatrix_eq p P hs, Matrix.det_mul, Matrix.det_transpose, pow_two]

/-- Every complex chart point kills the nilradical of the chart ring. -/
private theorem chartPoint_eq_zero_of_mem_radical_bot (p : ChartRing μ →ₐ[ℂ] ℂ)
    {a : ChartRing μ} (h : a ∈ (⊥ : Ideal (ChartRing μ)).radical) : p a = 0 := by
  obtain ⟨n, hn⟩ := h
  exact ((show IsNilpotent a from ⟨n, Ideal.mem_bot.mp hn⟩).map p).eq_zero

set_option maxSynthPendingDepth 4 in
/-- For an irreducible reduced chart with one distinct-point configuration, the
trace determinant cuts out a dense open of distinct-point configurations. This
separates the density input in the alternating-coefficient argument from the
linear algebra on each fixed fibre. -/
theorem chartDistinctPointsDense_of_isDomain
    [IsDomain (ReducedChartRing μ)]
    (hn : ∃ (p : ChartRing μ →ₐ[ℂ] ℂ) (P : Cell μ → Fin 2 → ℂ),
      Function.Injective P ∧ HasOrderedSpectrum (chartFamilyEquiv μ p).1 P) : ChartDistinctPointsDense μ := by
  intro a ha p
  let d := chartTraceDet μ
  have hd : ∀ q : ChartRing μ →ₐ[ℂ] ℂ, q (a * d) = 0 := by
    intro q
    rw [map_mul]
    by_cases hq : q d = 0
    · rw [hq, mul_zero]
    · obtain ⟨P, hP⟩ := exists_orderedTrace (chartHomEquiv μ q).2
      have hs := (hasOrderedSpectrum_pointIdeal_iff (chartHomEquiv μ q).2 P).mpr
        ((charpoly_eq_iff_trace_eq (chartHomEquiv μ q).2 P).mpr hP)
      have hi : Function.Injective P := by
        intro i j hij
        by_contra hne
        have hdet : (chartEvaluationMatrix P).det = 0 := Matrix.det_zero_of_column_eq hne (by
          intro k
          change eval (P i) (cellMono k.1) = eval (P j) (cellMono k.1)
          rw [hij])
        exact hq (by simp [d, chartTraceDet_eq q P hs, hdet])
      rw [ha q P hi hs, zero_mul]
  have hmem : a * d ∈ (⊥ : Ideal (ChartRing μ)).radical := by
    have he : (Ideal.span {a * d}).radical = (⊥ : Ideal (ChartRing μ)).radical := by
      apply radical_eq_of_le_ker_iff (K := ℂ)
      intro q
      simp only [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, bot_le, iff_true]
      exact hd q
    rw [← he]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  let f : ChartRing μ →+* ReducedChartRing μ := Ideal.Quotient.mk _
  have hfd : f d ≠ 0 := by
    intro hz
    obtain ⟨q, P, hi, hs⟩ := hn
    have h0 : q d = 0 := chartPoint_eq_zero_of_mem_radical_bot q (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hdP : (chartEvaluationMatrix P).det ^ 2 = 0 := (chartTraceDet_eq q P hs).symm.trans h0
    have hr : ∀ i, pointIdeal μ (chartHomEquiv μ q).1 ≤ RingHom.ker (eval (P i)) :=
      fun i _ ha => RingHom.mem_ker.mpr ((hs.isNilpotent_eval_of_mem ha i).eq_zero)
    rcases isEmpty_or_nonempty (Cell μ) with hE | hN
    · let : IsEmpty (Cell μ) := hE
      exact one_ne_zero (by simpa only [Matrix.det_isEmpty, one_pow] using hdP)
    · let i := Classical.choice hN
      have h0 := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
      exact ((isUnit_det_chartEvaluationMatrix (chartHomEquiv μ q).2 h0 P hr hi).pow 2).ne_zero hdP
  have hmul : f a * f d = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  exact chartPoint_eq_zero_of_mem_radical_bot p
    (Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp hmul).resolve_right hfd))

/-- The ideal of a finite family of distinct complex plane points has those points as its ordered
spectrum. -/
private theorem hasOrderedSpectrum_ker_piEval
    (P : Cell μ → Fin 2 → ℂ) (hi : Function.Injective P) :
    HasOrderedSpectrum (RingHom.ker (AlgHom.pi (R := ℂ) (A := fun _ : Cell μ => ℂ) (fun i => aeval (P i)))) P := by
  classical
  let E : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (Cell μ → ℂ) := AlgHom.pi (fun i => aeval (P i))
  let I := RingHom.ker E
  let A := MvPolynomial (Fin 2) ℂ ⧸ I
  let e : A ≃ₐ[ℂ] (Cell μ → ℂ) :=
    Ideal.quotientKerAlgEquivOfSurjective (f := E) (surjective_eval_of_injective P hi)
  let b := Pi.basisFun ℂ (Cell μ)
  let b' := b.map e.symm.toLinearEquiv
  let : Module.Finite ℂ A := Module.Finite.of_basis b'
  let : Module.Free ℂ A := Module.Free.of_basis b'
  refine ⟨‹_›, ‹_›, fun f => ?_⟩
  change (Algebra.lmul ℂ A (Ideal.Quotient.mk I f)).charpoly = orderedPolynomial P f
  let L := Algebra.lmul ℂ A (Ideal.Quotient.mk I f)
  have hconj : e.toLinearEquiv.conj L = Algebra.lmul ℂ (Cell μ → ℂ) (E f) := by
    apply LinearMap.ext
    intro x
    funext i
    change e (Ideal.Quotient.mk I f * e.symm x) i = ((E f) * x) i
    rw [map_mul, AlgEquiv.apply_symm_apply]
    rfl
  have hm : LinearMap.toMatrix b b (Algebra.lmul ℂ (Cell μ → ℂ) (E f)) =
      Matrix.diagonal (fun i => eval (P i) f) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change eval (P i) f * (Pi.single j (1 : ℂ) : Cell μ → ℂ) i = _
    by_cases h : i = j <;> simp [h]
  rw [← e.toLinearEquiv.charpoly_conj, hconj, ← LinearMap.charpoly_toMatrix _ b,
    hm, Matrix.charpoly_diagonal, orderedPolynomial]

open WGA.DensePoints in
/-- Each monomial chart contains a configuration of distinct points. A
nonzero value of its basis alternant gives the required Hilbert point. -/
theorem exists_distinct_orderedSpectrum_chart (μ : YoungDiagram) :
    ∃ (p : ChartRing μ →ₐ[ℂ] ℂ) (P : Cell μ → Fin 2 → ℂ),
      Function.Injective P ∧ HasOrderedSpectrum (chartFamilyEquiv μ p).1 P := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Cell μ × Fin 2 → ℂ, eval v (vdmPoly (Equiv.refl (Cell μ))) ≠ 0 := by
    by_contra! h
    exact vdmPoly_ne_zero _ (MvPolynomial.funext fun v => by rw [h v, map_zero])
  let P (i : Cell μ) (d : Fin 2) := v (i, d)
  have hV : (valMat P (Equiv.refl (Cell μ))).det ≠ 0 := by
    rw [eval_vdmPoly] at hv
    exact hv
  have hi : Function.Injective P := by
    intro i j h
    by_contra hne
    exact hV (Matrix.det_zero_of_row_eq hne (by
      funext k
      change eval (P i) (cellMono k.1) = eval (P j) (cellMono k.1)
      rw [h]))
  let E : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] (Cell μ → ℂ) := AlgHom.pi (fun i => aeval (P i))
  let I := RingHom.ker E
  have hI : I = MvPolynomial.vanishingIdeal ℂ (Set.range P) := by
    ext f
    rw [mem_vanishingIdeal_iff]
    change (fun i => eval (P i) f) = 0 ↔ _
    constructor
    · rintro hf _ ⟨i, rfl⟩
      exact congrFun hf i
    · intro hf
      funext i
      exact hf _ ⟨i, rfl⟩
  have hb : MonomialBasisOf μ I := hI.symm ▸ monomialBasis_points P (Equiv.refl (Cell μ)) hV
  let p : ChartRing μ →ₐ[ℂ] ℂ := (chartFamilyEquiv μ).symm ⟨I, hb⟩
  have hp : (chartFamilyEquiv μ p).1 = I := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  refine ⟨p, P, hi, ?_⟩
  rw [hp]
  exact hasOrderedSpectrum_ker_piEval P hi

/-- A reduced chart domain suffices for recovery of the full, possibly
nonreduced, input ideal by contraction to any one label. -/
theorem comap_orderedSpectrumFibreIdeal_eq_of_isDomain
    [IsDomain (ReducedChartRing μ)] (p : ChartRing μ →ₐ[ℂ] ℂ) (i : Cell μ) :
    (orderedSpectrumFibreIdeal μ (Cell μ) p).comap (rename (Prod.mk i)) =
      (chartFamilyEquiv μ p).1 :=
  comap_orderedSpectrumFibreIdeal_eq_of_dense_distinct
    (chartDistinctPointsDense_of_isDomain (exists_distinct_orderedSpectrum_chart μ)) p i

/-- The affine Step 5 criterion for disjoint inputs on charts whose reductions
are integral. The input ideals themselves can have arbitrary nilpotents. -/
theorem orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_isDomain_charts {ν lam : YoungDiagram}
    [IsDomain (ReducedChartRing μ)] [IsDomain (ReducedChartRing ν)]
    (p : ChartRing lam →ₐ[ℂ] ℂ) (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (i : Cell μ) (j : Cell ν) :
    orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) p ≤ orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂ ↔
      (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 :=
  orderedSpectrumFibreIdeal_le_product_iff_eq_inf_of_input_recovery p p₁ p₂ hc i j rfl rfl
    (comap_orderedSpectrumFibreIdeal_eq_of_isDomain p₁ i)
    (comap_orderedSpectrumFibreIdeal_eq_of_isDomain p₂ j)

end

end UnionCorr.Isospectral
