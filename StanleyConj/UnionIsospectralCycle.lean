import StanleyConj.UnionIsospectralChart
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Ordered spectra and cycles over an algebraically closed field

For a finite plane quotient the characteristic polynomial of multiplication is the
product over its support, with each factor repeated according to the dimension of
the corresponding local summand. In characteristic zero the traces determine this
cycle, hence determine all of the characteristic polynomials.
-/

namespace UnionCorr.Isospectral

open MvPolynomial

noncomputable section

/-- The characteristic polynomial of a finite block diagonal matrix is the product of the
characteristic polynomials of its blocks. -/
private theorem chart_charpoly_blockDiagonal {K η : Type*} [Field K] [Fintype η]
    [dη : DecidableEq η]
    {d : η → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (M : ∀ i, Matrix (d i) (d i) K) :
    (Matrix.blockDiagonal' M).charpoly = ∏ i, (M i).charpoly := by
  let : LinearOrder η := LinearOrder.lift' (Fintype.equivFin η) (Fintype.equivFin η).injective
  let : DecidableEq η := dη
  have h : (Matrix.blockDiagonal' M).BlockTriangular (fun i => i.1) := by
    rintro ⟨j, a⟩ ⟨i, b⟩ hij
    exact Matrix.blockDiagonal'_apply_ne M a b (ne_of_gt hij)
  rw [Matrix.charpoly, h.charmatrix.det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  let e : d i ≃ {j : (k : η) × d k // j.1 = i} :=
    { toFun := fun a => ⟨⟨i, a⟩, rfl⟩
      invFun := fun j => j.2 ▸ j.1.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨j, a⟩, hji⟩
        change j = i at hji
        subst j
        rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext a b : 1
  simp only [Matrix.submatrix_apply, Matrix.toSquareBlock_def, Matrix.of_apply,
    Matrix.charmatrix_apply]
  change Matrix.diagonal (fun _ : (k : η) × d k => Polynomial.X) ⟨i, a⟩ ⟨i, b⟩ -
      Polynomial.C (Matrix.blockDiagonal' M ⟨i, a⟩ ⟨i, b⟩) = _
  simp [Matrix.diagonal_apply]

/-- Multiplication on a finite product of finite-dimensional algebras has characteristic polynomial
equal to the product of those on the factors. -/
private theorem charpoly_lmul_pi {K η : Type*} [Field K] [Fintype η]
    (A : η → Type*) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    [∀ i, Module.Finite K (A i)] (x : ∀ i, A i) :
    (Algebra.lmul K (∀ i, A i) x).charpoly = ∏ i, (Algebra.lmul K (A i) (x i)).charpoly := by
  classical
  let b (i : η) := Module.Free.chooseBasis K (A i)
  let M (i : η) := LinearMap.toMatrix (b i) (b i) (Algebra.lmul K (A i) (x i))
  have hm : LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
      (Algebra.lmul K (∀ i, A i) x) = Matrix.blockDiagonal' M := by
    ext ⟨i, a⟩ ⟨j, c⟩
    rw [LinearMap.toMatrix_apply', Pi.basis_apply, Pi.basis_repr]
    change ((b i).repr (x i * Pi.single j (b j c) i)) a = _
    by_cases hij : i = j
    · subst j
      rw [Pi.single_eq_same, Matrix.blockDiagonal'_apply_eq]
      change _ = LinearMap.toMatrix (b i) (b i) (Algebra.lmul K (A i) (x i)) a c
      rw [LinearMap.toMatrix_apply']
      rfl
    · rw [Pi.single_eq_of_ne hij, mul_zero, map_zero, Finsupp.zero_apply,
        Matrix.blockDiagonal'_apply_ne _ _ _ hij]
  rw [← LinearMap.charpoly_toMatrix _ (Pi.basis b), hm, chart_charpoly_blockDiagonal]
  simp [M]

/-- An isomorphism of finite free algebras over a commutative ring preserves
the characteristic polynomial of multiplication. The multiplication operators
are conjugate, so this applies to translations of families over nonreduced bases. -/
theorem charpoly_lmul_congr {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Module.Finite K A] [Module.Finite K B] [Module.Free K A] [Module.Free K B]
    (e : A ≃ₐ[K] B) (x : A) :
    (Algebra.lmul K A x).charpoly = (Algebra.lmul K B (e x)).charpoly := by
  rw [← e.toLinearEquiv.charpoly_conj]
  congr 1
  apply LinearMap.ext
  intro y
  change e (x * e.symm y) = e x * y
  rw [map_mul, AlgEquiv.apply_symm_apply]

/-- If an element differs from a scalar by a nilpotent, its multiplication operator has that scalar
as its sole root with multiplicity equal to the dimension. -/
private theorem charpoly_lmul_of_nilpotent_sub {K A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] {a : A} {c : K}
    (hc : IsNilpotent (a - algebraMap K A c)) :
    (Algebra.lmul K A a).charpoly = (Polynomial.X - Polynomial.C c) ^ Module.finrank K A := by
  have hn := (hc.map (Algebra.lmul K A)).charpoly_eq_X_pow_finrank
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.charpoly_sub_smul] at hn
  have h := congrArg (fun p : Polynomial K => p.comp (Polynomial.X - Polynomial.C c)) hn
  simpa only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
    sub_add_cancel, Polynomial.comp_X, Polynomial.pow_comp] using h

/-- Identifies the residue field at a maximal ideal of a finite algebra over an algebraically
closed field with the base field. -/
private def quotientSupportPoint {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Module.Finite K A] (m : MaximalSpectrum A) : (A ⧸ m.asIdeal) ≃ₐ[K] K :=
  (AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m.asIdeal))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

set_option maxHeartbeats 800000 in
/-- The characteristic polynomials of a finite plane quotient are given by a multiset
of plane points. In the proof each maximal ideal contributes its residue point with
multiplicity the dimension of the corresponding Artinian factor. This is the local
multiplicity calculation following equation (18) in Haiman, arXiv:math/0010246v2,
p. 9, applied to multiplication by an arbitrary plane polynomial. -/
theorem exists_cycle_charpoly {K : Type*} [Field K] [IsAlgClosed K]
    (I : Ideal (MvPolynomial (Fin 2) K)) [Module.Finite K (MvPolynomial (Fin 2) K ⧸ I)] :
    ∃ Z : Multiset (Fin 2 → K), ∀ f : MvPolynomial (Fin 2) K,
      (Algebra.lmul K (MvPolynomial (Fin 2) K ⧸ I) (Ideal.Quotient.mk I f)).charpoly =
        (Z.map fun P => Polynomial.X - Polynomial.C (eval P f)).prod := by
  classical
  let A := MvPolynomial (Fin 2) K ⧸ I
  let : IsArtinianRing A := IsArtinianRing.of_finite K A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  have hn' : (nilradical A) ^ (n + 1) = ⊥ := by
    rw [pow_succ, show nilradical A ^ n = 0 from hn, zero_mul, Ideal.zero_eq_bot]
  let B (m : MaximalSpectrum A) := A ⧸ m.asIdeal ^ (n + 1)
  let : ∀ m, Module.Finite K (B m) := fun m =>
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K (m.asIdeal ^ (n + 1))).toLinearMap
      Ideal.Quotient.mk_surjective
  let e : A ≃ₐ[K] ∀ m, B m :=
    ((((AlgEquiv.quotientBot A A).symm.trans (Ideal.quotientEquivAlgOfEq A hn'.symm)).trans
      (IsArtinianRing.quotNilradicalPowEquivPi A (n + 1)))).restrictScalars K
  let : Module.Finite K (∀ m, B m) := Module.Finite.equiv e.toLinearEquiv
  let : Module.Free K (∀ m, B m) := Module.Free.of_equiv e.toLinearEquiv
  have he (x : A) (m : MaximalSpectrum A) : e x m = Ideal.Quotient.mk _ x := rfl
  let F (m : MaximalSpectrum A) : MvPolynomial (Fin 2) K →ₐ[K] K :=
    (quotientSupportPoint (K := K) m).toAlgHom.comp
      ((Ideal.Quotient.mkₐ K m.asIdeal).comp (Ideal.Quotient.mkₐ K I))
  let P (m : MaximalSpectrum A) : Fin 2 → K := fun i => F m (X i)
  have hF (m : MaximalSpectrum A) (f : MvPolynomial (Fin 2) K) :
      F m f = eval (P m) f := by
    have h : F m = aeval (P m) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact (aeval_X (P m) i).symm
    exact DFunLike.congr_fun h f
  let ℓ (m : MaximalSpectrum A) := Module.finrank K (B m)
  refine ⟨∑ m, Multiset.replicate (ℓ m) (P m), fun f => ?_⟩
  change (Algebra.lmul K A (Ideal.Quotient.mk I f)).charpoly = _
  rw [charpoly_lmul_congr (B := (∀ m, B m)) e, charpoly_lmul_pi B]
  rw [← Multiset.mapAddMonoidHom_apply, map_sum]
  simp only [Multiset.mapAddMonoidHom_apply, Multiset.map_replicate, Multiset.prod_sum,
    Multiset.prod_replicate]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [he]
  apply charpoly_lmul_of_nilpotent_sub
  let x : A := Ideal.Quotient.mk I f
  let c := eval (P m) f
  have hmc : x - algebraMap K A c ∈ m.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    apply (quotientSupportPoint (K := K) m).injective
    change F m f = (quotientSupportPoint (K := K) m) (algebraMap K (A ⧸ m.asIdeal) c)
    rw [hF, AlgEquiv.commutes]
    rfl
  refine ⟨n + 1, ?_⟩
  change (Ideal.Quotient.mk (m.asIdeal ^ (n + 1)) x - algebraMap K (B m) c) ^ (n + 1) = 0
  rw [show algebraMap K (B m) c = Ideal.Quotient.mk _ (algebraMap K A c) from rfl,
    ← map_sub, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hmc _)

/-- Summing a polynomial indicator over a multiset of plane points recovers the multiplicity of its
selected point. -/
private theorem sum_eval_indicator {K : Type*} [Field K]
    [DecidableEq (Fin 2 → K)]
    (S : Multiset (Fin 2 → K)) (P : Fin 2 → K) (f : MvPolynomial (Fin 2) K)
    (hf : ∀ Q ∈ S, eval Q f = if Q = P then 1 else 0) :
    (S.map fun Q => eval Q f).sum = (S.count P : K) := by
  classical
  induction S using Multiset.induction_on with
  | empty => simp
  | cons Q S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, hf Q (Multiset.mem_cons_self _ _),
      ih (fun Q' hQ' => hf Q' (Multiset.mem_cons_of_mem hQ')), Multiset.count_cons]
    by_cases h : P = Q
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

/-- Over a field of characteristic zero the sums of evaluations of plane polynomials
determine a multiset of plane points, including multiplicities. -/
theorem cycle_eq_of_sum_eval_eq {K : Type*} [Field K] [CharZero K]
    (S T : Multiset (Fin 2 → K))
    (h : ∀ f : MvPolynomial (Fin 2) K,
      (S.map fun Q => eval Q f).sum = (T.map fun Q => eval Q f).sum) : S = T := by
  classical
  apply Multiset.ext.mpr
  intro P
  let U := (S + T).toFinset.erase P
  let d (Q : Fin 2 → K) := if Q 0 = P 0 then (1 : Fin 2) else 0
  let g (Q : Fin 2 → K) :=
    C ((P (d Q) - Q (d Q))⁻¹) * (X (d Q) - C (Q (d Q)))
  let f := ∏ Q ∈ U, g Q
  have hf (Q : Fin 2 → K) (hQ : Q ∈ S + T) : eval Q f = if Q = P then 1 else 0 := by
    by_cases hQP : Q = P
    · subst Q
      simp only [f, map_prod]
      apply Finset.prod_eq_one
      intro Q hQ
      have hn := (Finset.mem_erase.mp hQ).1
      have hd : P (d Q) ≠ Q (d Q) := by
        by_cases h0 : Q 0 = P 0
        · simp only [d, h0, if_true]
          intro h1
          apply hn
          funext i
          fin_cases i
          · exact h0
          · exact h1.symm
        · simpa only [d, h0, if_false] using Ne.symm h0
      simp [g, sub_ne_zero.mpr hd]
    · rw [if_neg hQP, show f = ∏ Q ∈ U, g Q from rfl, map_prod]
      apply Finset.prod_eq_zero (i := Q)
      · exact Finset.mem_erase.mpr ⟨hQP, Multiset.mem_toFinset.mpr hQ⟩
      · simp [g]
  apply (Nat.cast_injective (R := K))
  rw [← sum_eval_indicator S P f (fun Q hQ => hf Q (Multiset.mem_add.mpr (Or.inl hQ))),
    ← sum_eval_indicator T P f (fun Q hQ => hf Q (Multiset.mem_add.mpr (Or.inr hQ)))]
  exact h f

/-- When the characteristic polynomial is given as a product of linear factors, the trace is the
sum of their roots with multiplicity. -/
private theorem trace_eq_sum_of_charpoly {K η : Type*} [Field K] [IsAlgClosed K]
    [Fintype η] [DecidableEq η] (M : Matrix η η K) (s : Multiset K)
    (h : M.charpoly = (s.map fun a => Polynomial.X - Polynomial.C a).prod) :
    M.trace = s.sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, h, Polynomial.roots_multiset_prod_X_sub_C]

/-- On a chart over an algebraically closed field of characteristic zero, the ordered
cycle matches the quotient if and only if all traces agree with sums of point evaluations.
This is equivalent to matching the characteristic polynomials. -/
theorem charpoly_eq_iff_trace_eq {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {μ : YoungDiagram} {z : ChartVar μ → K} (hz : IsChartPoint μ z)
    {ι : Type*} [Fintype ι] (P : ι → Fin 2 → K) :
    (∀ f, (ChartBasis.ev hz f).charpoly = orderedPolynomial P f) ↔
      ∀ f, (ChartBasis.ev hz f).trace = ∑ i, eval (P i) f := by
  classical
  let S := Finset.univ.val.map P
  have hprod (f : MvPolynomial (Fin 2) K) : orderedPolynomial P f =
      (S.map fun Q => Polynomial.X - Polynomial.C (eval Q f)).prod := by
    rw [orderedPolynomial, Finset.prod_eq_multiset_prod]
    simp [S]
  have hsum (f : MvPolynomial (Fin 2) K) :
      ∑ i, eval (P i) f = (S.map fun Q => eval Q f).sum := by
    rw [Finset.sum_eq_multiset_sum]
    simp [S]
  refine ⟨fun h f => ?_, fun h f => ?_⟩
  · rw [hsum]
    apply trace_eq_sum_of_charpoly
    simpa only [Multiset.map_map, Function.comp_def] using (h f).trans (hprod f)
  · let hI := (chart_monomialBasis μ z hz).1
    let b : Module.Basis (Cell μ) K (MvPolynomial (Fin 2) K ⧸ pointIdeal μ z) :=
      Module.Basis.mk hI.1 hI.2.ge
    let : Module.Finite K (MvPolynomial (Fin 2) K ⧸ pointIdeal μ z) := Module.Finite.of_basis b
    obtain ⟨T, hT⟩ := exists_cycle_charpoly (pointIdeal μ z)
    have ht (g : MvPolynomial (Fin 2) K) : (ChartBasis.ev hz g).charpoly =
        (T.map fun Q => Polynomial.X - Polynomial.C (eval Q g)).prod :=
      (ChartBasis.charpoly_ev_eq_lmul hz g).trans (hT g)
    have htrace (g : MvPolynomial (Fin 2) K) : (ChartBasis.ev hz g).trace =
        (T.map fun Q => eval Q g).sum := by
      apply trace_eq_sum_of_charpoly
      simpa only [Multiset.map_map, Function.comp_def] using ht g
    have he : T = S := cycle_eq_of_sum_eval_eq T S fun g =>
      (htrace g).symm.trans ((h g).trans (hsum g))
    rw [ht, he, hprod]

/-- A chart point over an algebraically closed field has an enumeration of its cycle
indexed by the monomial basis, with equality of all the multiplication traces. -/
theorem exists_orderedTrace {K : Type*} [Field K] [IsAlgClosed K]
    {μ : YoungDiagram} {z : ChartVar μ → K} (hz : IsChartPoint μ z) :
    ∃ P : Cell μ → Fin 2 → K, ∀ f : MvPolynomial (Fin 2) K,
      (ChartBasis.ev hz f).trace = ∑ i, eval (P i) f := by
  let hI := (chart_monomialBasis μ z hz).1
  let b : Module.Basis (Cell μ) K (MvPolynomial (Fin 2) K ⧸ pointIdeal μ z) :=
    Module.Basis.mk hI.1 hI.2.ge
  let : Module.Finite K (MvPolynomial (Fin 2) K ⧸ pointIdeal μ z) := Module.Finite.of_basis b
  obtain ⟨T, hT⟩ := exists_cycle_charpoly (pointIdeal μ z)
  have ht (f : MvPolynomial (Fin 2) K) : (ChartBasis.ev hz f).charpoly =
      (T.map fun Q => Polynomial.X - Polynomial.C (eval Q f)).prod :=
    (ChartBasis.charpoly_ev_eq_lmul hz f).trans (hT f)
  have hdim : Fintype.card (Cell μ) = T.card := by
    have he : (ChartBasis.ev hz 0).charpoly = (Polynomial.X : Polynomial K) ^ T.card := by
      rw [ht]
      simp only [map_zero, sub_zero]
      rw [show (T.map fun _ => (Polynomial.X : Polynomial K)) =
        Multiset.replicate T.card Polynomial.X from Multiset.map_const .., Multiset.prod_replicate]
    simpa only [Matrix.charpoly_natDegree_eq_dim, Polynomial.natDegree_X_pow] using
      congrArg Polynomial.natDegree he
  obtain ⟨l, rfl⟩ := Quotient.exists_rep T
  let e : Cell μ ≃ Fin l.length := Fintype.equivOfCardEq (by simpa using hdim)
  refine ⟨fun i => l.get (e i), fun f => ?_⟩
  calc
    _ = ((l : Multiset (Fin 2 → K)).map fun Q => eval Q f).sum := by
      apply trace_eq_sum_of_charpoly
      simpa only [Multiset.map_map, Function.comp_def, Multiset.quot_mk_to_coe] using ht f
    _ = ∑ i : Fin l.length, eval (l.get i) f := by
      change (l.map fun Q => eval Q f).sum = _
      conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
      rfl
    _ = _ := (e.sum_comp (fun i => eval (l.get i) f)).symm

variable {R : Type*} [CommRing R] {μ : YoungDiagram} {z : ChartVar μ → R}
    {ι : Type*} [Fintype ι]

/-- For each plane monomial, the trace of multiplication is required to equal the sum of
the values of that monomial at the ordered points. -/
def traceIdeal (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) : Ideal R :=
  Ideal.span (Set.range fun d : Fin 2 →₀ ℕ =>
    (ChartBasis.ev hz (monomial d 1)).trace - ∑ i, eval (P i) (monomial d 1))

/-- A trace identity against an ordered tuple of points extends from monomials to all plane
polynomials by linearity. -/
private theorem trace_eq_of_trace_eq_monomial (hz : IsChartPoint μ z) (P : ι → Fin 2 → R)
    (h : ∀ d : Fin 2 →₀ ℕ, (ChartBasis.ev hz (monomial d 1)).trace =
      ∑ i, eval (P i) (monomial d 1)) (f : MvPolynomial (Fin 2) R) :
    (ChartBasis.ev hz f).trace = ∑ i, eval (P i) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [← mul_one a, ← C_mul_monomial, map_mul, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, ← Algebra.smul_def, Matrix.trace_smul, h, smul_eq_mul,
      Finset.mul_sum]
    congr 1
    funext i
    simp only [map_mul, MvPolynomial.algebraMap_eq, eval_C]
  | add f g hf hg =>
    simp only [map_add, Matrix.trace_add, hf, hg, Finset.sum_add_distrib]

/-- The monomial trace equations specialize under any ring map. Their vanishing is
equivalent to the trace identity for every plane polynomial over the target. -/
theorem traceIdeal_le_ker_iff {S : Type*} [CommRing S] (q : R →+* S)
    (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) :
    traceIdeal hz P ≤ RingHom.ker q ↔
      ∀ f, (ChartBasis.ev (hz.map q) f).trace = ∑ i, eval (q ∘ P i) f := by
  rw [traceIdeal, Ideal.span_le, Set.range_subset_iff]
  have he (d : Fin 2 →₀ ℕ) :
      q ((ChartBasis.ev hz (monomial d 1)).trace - ∑ i, eval (P i) (monomial d 1)) =
        (ChartBasis.ev (hz.map q) (monomial d 1)).trace -
          ∑ i, eval (q ∘ P i) (monomial d 1) := by
    rw [map_sub, AddMonoidHom.map_trace]
    change (q.mapMatrix (ChartBasis.ev hz (monomial d 1))).trace - _ = _
    rw [ChartBasis.map_ev, map_monomial, map_one, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_eval, map_monomial, map_one]
  simp only [SetLike.mem_coe, RingHom.mem_ker, he, sub_eq_zero]
  exact ⟨fun h => trace_eq_of_trace_eq_monomial _ _ h, fun h d => h (monomial d 1)⟩

/-- The residue algebra at a closed point of a finite-type algebra over an
algebraically closed field is the ground field. This is the weak
Nullstellensatz, [Stacks Project, Theorem 10.34.1](https://stacks.math.columbia.edu/tag/00FV). -/
def closedPointResidueEquiv (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra.FiniteType K R] (m : Ideal R) [m.IsMaximal] : (R ⧸ m) ≃ₐ[K] K := by
  let : Field (R ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite K (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  exact (AlgEquiv.ofBijective (Algebra.ofId K (R ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm

/-- Two ideals in a finite-type algebra over an algebraically closed field have the same
radical if they vanish at the same field-valued points. -/
theorem radical_eq_of_le_ker_iff {K : Type*} [Field K] [IsAlgClosed K]
    [Algebra K R] [Algebra.FiniteType K R] (I J : Ideal R)
    (h : ∀ f : R →ₐ[K] K, I ≤ RingHom.ker f ↔ J ≤ RingHom.ker f) :
    I.radical = J.radical := by
  let : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K) (B := R)
  rw [Ideal.radical_eq_jacobson, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.jacobson]
  congr 1
  ext m
  change (I ≤ m ∧ m.IsMaximal) ↔ (J ≤ m ∧ m.IsMaximal)
  by_cases hm : m.IsMaximal
  · let e := closedPointResidueEquiv K m
    let f := e.toAlgHom.comp (Ideal.Quotient.mkₐ K m)
    have hker : RingHom.ker f = m := by
      ext x
      simp only [RingHom.mem_ker, f, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        EmbeddingLike.map_eq_zero_iff, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    simp only [hm, and_true]
    simpa only [hker] using h f
  · simp [hm]

/-- On any finite-type chart over an algebraically closed field of characteristic zero,
the trace equations and the characteristic-polynomial equations have the same radical. -/
theorem spectrumIdeal_radical_eq_traceIdeal_radical {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K] [Algebra K R] [Algebra.FiniteType K R]
    (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) :
    (spectrumIdeal z hz P).radical = (traceIdeal hz P).radical := by
  apply radical_eq_of_le_ker_iff (K := K)
  intro f
  have hf : Function.Surjective f.toRingHom := fun x => ⟨algebraMap K R x, by simp⟩
  have hspec : spectrumIdeal z hz P ≤ RingHom.ker f ↔
      ∀ g, (ChartBasis.ev (hz.map f.toRingHom) g).charpoly =
        orderedPolynomial (fun i => f.toRingHom ∘ P i) g := by
    refine ⟨fun h => ?_, spectrumIdeal_le_ker_of_charpoly f.toRingHom hz P⟩
    apply (spectrumIdeal_eq_bot_iff _ _).mp
    rw [← map_spectrumIdeal_of_surjective f.toRingHom hf hz P, eq_bot_iff]
    exact Ideal.map_le_iff_le_comap.mpr h
  exact hspec.trans ((charpoly_eq_iff_trace_eq _ _).trans
    (traceIdeal_le_ker_iff f.toRingHom hz P).symm)

/-- Equality of the defining ideals of the two reduced total spaces on the universal chart. -/
theorem orderedSpectrumChart_radical_eq_traceIdeal_radical (μ : YoungDiagram) (ι : Type*)
    [Fintype ι] :
    (spectrumIdeal (orderedChartCoordinates μ ι).1
      (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι)).radical =
    (traceIdeal (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι)).radical := by
  let : Algebra.FiniteType ℂ (OrderedChartRing μ ι) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  exact spectrumIdeal_radical_eq_traceIdeal_radical (K := ℂ) _ _

/-- The two reduced chart quotients are isomorphic over the ambient ring. The equivalence
preserves the image of every chart coefficient and every ordered coordinate. -/
def reducedSpectrumTraceEquiv (μ : YoungDiagram) (ι : Type*) [Fintype ι] :=
  Ideal.quotientEquivAlgOfEq (OrderedChartRing μ ι) (A := OrderedChartRing μ ι)
    (orderedSpectrumChart_radical_eq_traceIdeal_radical μ ι)

/-- Specializing the ideals of the two reduced total spaces gives equal ideals.
In particular, a fibre of the trace formulation does not need to be reduced to
compare it with the corresponding fibre of the characteristic-polynomial formulation. -/
theorem map_orderedSpectrumChart_radical_eq_map_traceIdeal_radical
    {μ : YoungDiagram} {ι : Type*} [Fintype ι] {S : Type*} [CommRing S]
    (q : OrderedChartRing μ ι →+* S) :
    Ideal.map q (spectrumIdeal (orderedChartCoordinates μ ι).1
      (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι)).radical =
    Ideal.map q (traceIdeal (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι)).radical :=
  congrArg (Ideal.map q) (orderedSpectrumChart_radical_eq_traceIdeal_radical μ ι)

end

end UnionCorr.Isospectral
