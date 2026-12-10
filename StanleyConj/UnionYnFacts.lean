import StanleyConj.UnionStairDefs

/-!
# Gradings of `Y_n`

This file gives the grading of the variety `Y_n` of `UnionGerm.lean` by the torus of rank `2n`. It
proves that for `n ≥ 3` the weights of the coordinates form a positive grading, that the ideal of
`Y_n` is homogeneous for it, and that `Y_n` is not empty. `UnionYnClass.lean` and
`UnionStaircaseTC.lean` use these facts.

**Sources.** `union_correspondence_note.tex` (version of 7 December 2026, "the note" below), §3 and
the proof of Corollary 6.3 (iii) (ours, unpublished). The file is elementary and uses no external
source.

Notation: the torus of rank `2n` has the lattice `Wt n` with basis `row_i`, `col_j` (`i, j < n`)
and `β`. Write `t_ij = row_i + col_j` and `hookLp = ∑_i t_ii - (n - 1) β`, the weight of the lower
hook of the pivot (`GeoVarieties.lean`). `χ : Wt n → ℤ` is the homomorphism with the values
`chiYVal n` on the basis. `Y_n`, `V'_n ⊕ ℂ`, `A`, `B`, `b_p = B_p`, `a_p` are as in
`UnionYnClass.lean`.

* `wY_positive`: for `n ≥ 3` the torus of rank `2n` acts on `V'_n ⊕ ℂ` with positive weights, through
  the one-parameter subgroup `row_i ↦ 0`, `col_j ↦ 2(n-1)(n-2)`, `β ↦ n(2n-3)`. Then
  `χ(t_ij) = 2(n-1)(n-2)`, `χ(β - t_ij) = 3n - 4`, `χ(-hookLp) = n(n-1)`, `χ(hookLp + β) = n(n-2)`.
  (The note writes `t_ij ↦ 1`, `β ↦ b` with `n/(n-1) < b < n/(n-2)`; here `b = n(2n-3)/(2(n-1)(n-2))`.)
* `Yideal_homogeneous`: `Y_n` is stable under the torus of rank `2n`.
* `Yideal_ne_top`: `Y_n` is not empty.

The proof of `Yideal_homogeneous` follows `Pideal_homogeneous`. `Yideal n` is the kernel of the
ring map `YnFacts.Ymap n : ℂ[V'_n ⊕ ℂ] → ℂ[B][b_p, b_p⁻¹]`, `A ↦ adj(B)/b_p`, `B ↦ B`,
`b_p ↦ b_p`, `a_p ↦ -det(B)/b_p²` (`YnFacts.Yideal_eq_ker`): a Laurent polynomial over `ℂ[B]` that
vanishes at every `(B, b_p)` with `b_p ≠ 0` is zero. The map `Ymap n` intertwines the coactions
of the torus (`YnFacts.psiYL_comp`), with `adj(B)_ij` of weight `t_ij - hookLp` and `det B` of
weight `nβ - ∑_i t_ii`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

-- Mathlib builds with this depth; without it the `CommSemiring` instances of
-- `AddMonoidAlgebra (LaurentPolynomial (BRing n)) (Wt n)` are stuck in `liftC` and `psiYL`.
set_option maxSynthPendingDepth 3

namespace StairTC

open Geo.PLem

namespace YnFacts

variable {n : ℕ}

/-! ## Positivity -/

/-- The values of the positive homomorphism: `row_i ↦ 0`, `col_j ↦ 2(n-1)(n-2)`, `β ↦ n(2n-3)`. -/
def chiYVal (n : ℕ) : GBasis n → ℤ
  | .row _ => 0
  | .col _ => 2 * ((n : ℤ) - 1) * ((n : ℤ) - 2)
  | .beta => (n : ℤ) * (2 * n - 3)

/-! ## A point of `Y_n` -/

/-- The point of `Yset n` with `B = 1`, `b_p = 1`, `A = 1` and `a_p = -1`. -/
def yOne (n : ℕ) : YCoord n → ℂ
  | .ap => -1
  | .c (.A i j) => if i = j then 1 else 0
  | .c (.B j i) => if j = i then 1 else 0
  | .c .Bp => 1

/-- At `yOne n` the matrix `B` is the identity. -/
theorem matBY_yOne : matBY (yOne n) = 1 := by
  ext j i
  simp [matBY, yOne, Matrix.one_apply]

/-- `yOne n` lies in `Yset n`. -/
theorem yOne_mem : yOne n ∈ Yset n := by
  refine ⟨by simp [yOne], fun i j => ?_, ?_⟩
  · rw [matBY_yOne, Matrix.adjugate_one]
    simp [yOne, Matrix.one_apply]
  · rw [matBY_yOne, Matrix.det_one]
    simp [yOne]

/-! ## `Y_n` as a kernel -/

/-- The ring map `ℂ[V'_n ⊕ ℂ] → ℂ[B][b_p, b_p⁻¹]` with `A ↦ adj(B)/b_p`, `B ↦ B`, `b_p ↦ b_p`
and `a_p ↦ -det(B)/b_p²`. -/
def Ymap (n : ℕ) : MvPolynomial (YCoord n) ℂ →ₐ[ℂ] LaurentPolynomial (BRing n) :=
  aeval fun m => match m with
    | .ap => LaurentPolynomial.C (-(Bgen n).det) * LaurentPolynomial.T (-2)
    | .c (.A i j) => LaurentPolynomial.C ((Bgen n).adjugate i j) * LaurentPolynomial.T (-1)
    | .c (.B j i) => LaurentPolynomial.C (X (j, i))
    | .c .Bp => LaurentPolynomial.T 1

/-- The matrix with the entry `b (j, i)` in row `j`, column `i`. -/
def matOf (b : Fin n × Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun j i => b (j, i)

/-- The point of `Yset n` with `B = matOf b` and `b_p = t`. -/
def ptY (b : Fin n × Fin n → ℂ) (t : ℂˣ) : YCoord n → ℂ
  | .ap => -(matOf b).det / (t : ℂ) ^ 2
  | .c (.A i j) => (matOf b).adjugate i j / t
  | .c (.B j i) => b (j, i)
  | .c .Bp => t

/-- `ptY b t` lies in `Yset n`. -/
theorem ptY_mem (b : Fin n × Fin n → ℂ) (t : ℂˣ) : ptY b t ∈ Yset n :=
  ⟨t.ne_zero, fun _ _ => rfl, rfl⟩

/-- Every point of `Yset n` is a point `ptY b t`. -/
theorem eq_ptY {z : YCoord n → ℂ} (hz : z ∈ Yset n) :
    z = ptY (fun p => z (.c (.B p.1 p.2))) (Units.mk0 _ hz.1) := by
  funext m
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · exact hz.2.2
  · exact hz.2.1 i j
  · rfl
  · rfl

/-- Evaluation `ℂ[B][b_p, b_p⁻¹] → ℂ` at `B = matOf b`, `b_p = t`. -/
def evY (b : Fin n × Fin n → ℂ) (t : ℂˣ) : LaurentPolynomial (BRing n) →+* ℂ :=
  laurentLift (eval b) ((Units.coeHom ℂ).comp (zpowersHom ℂˣ t))

/-- `evY b t` sends a constant `x ∈ ℂ[B]` to its value at `b`. -/
theorem evY_C (b : Fin n × Fin n → ℂ) (t : ℂˣ) (x : BRing n) :
    evY b t (LaurentPolynomial.C x) = eval b x :=
  laurentLift_C _ _ _

/-- `evY b t` sends `T^k` to `t^k`. -/
theorem evY_T (b : Fin n × Fin n → ℂ) (t : ℂˣ) (k : ℤ) :
    evY b t (LaurentPolynomial.T k) = (t : ℂ) ^ k := by
  rw [evY, laurentLift_T, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd,
    Units.coeHom_apply, Units.val_zpow_eq_zpow_val]

/-- The generic matrix evaluated at `b` is `matOf b`. -/
theorem eval_Bgen (b : Fin n × Fin n → ℂ) : (eval b).mapMatrix (Bgen n) = matOf b := by
  ext j i
  simp [Bgen, matOf]

/-- The entries of `adj(B)` evaluated at `b` are those of `adj(matOf b)`. -/
theorem eval_adjugate (b : Fin n × Fin n → ℂ) (i j : Fin n) :
    eval b ((Bgen n).adjugate i j) = (matOf b).adjugate i j := by
  rw [show eval b ((Bgen n).adjugate i j) = ((eval b).mapMatrix (Bgen n).adjugate) i j from rfl,
    RingHom.map_adjugate, eval_Bgen]

/-- `det B` evaluated at `b` is `det (matOf b)`. -/
theorem eval_det (b : Fin n × Fin n → ℂ) : eval b (Bgen n).det = (matOf b).det := by
  rw [RingHom.map_det, eval_Bgen]

/-- Evaluating `Ymap n f` at `(matOf b, t)` is evaluating `f` at `ptY b t`. -/
theorem evY_comp (b : Fin n × Fin n → ℂ) (t : ℂˣ) :
    (evY b t).comp (Ymap n).toRingHom = eval (ptY b t) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C,
      LaurentPolynomial.algebraMap_apply, evY_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
  · intro m
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, eval_X]
    rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · rw [Ymap, aeval_X, _root_.map_mul, evY_C, evY_T, map_neg, eval_det]
      simp only [ptY, zpow_neg, div_eq_mul_inv]
      norm_cast
    · rw [Ymap, aeval_X, _root_.map_mul, evY_C, evY_T, eval_adjugate]
      simp only [ptY, zpow_neg, zpow_one, div_eq_mul_inv]
    · rw [Ymap, aeval_X, evY_C, eval_X]
      rfl
    · rw [Ymap, aeval_X, evY_T, zpow_one]
      rfl

/-- `evY b t` on the image of a polynomial in `b_p` over `ℂ[B]`. -/
theorem evY_toLaurent (b : Fin n × Fin n → ℂ) (t : ℂˣ) (p : Polynomial (BRing n)) :
    evY b t (Polynomial.toLaurent p) = Polynomial.eval (t : ℂ) (p.map (eval b)) := by
  have h : (evY b t).comp Polynomial.toLaurent =
      (Polynomial.evalRingHom (t : ℂ)).comp (Polynomial.mapRingHom (eval b)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [Polynomial.toLaurent_C, evY_C]
    · simp [Polynomial.toLaurent_X, evY_T]
  simpa using RingHom.congr_fun h p

/-- A Laurent polynomial in `b_p` over `ℂ[B]` that vanishes at every `(B, b_p)` with `b_p ≠ 0` is
zero. -/
theorem laurent_eq_zero (g : LaurentPolynomial (BRing n)) (h : ∀ b t, evY b t g = 0) : g = 0 := by
  obtain ⟨N, g', hg'⟩ := LaurentPolynomial.exists_T_pow g
  have h1 : ∀ b, g'.map (eval b) = 0 := by
    intro b
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro x hx
    have hx0 : x ≠ 0 := hx
    have e := evY_toLaurent b (Units.mk0 x hx0) g'
    rw [Units.val_mk0, hg', _root_.map_mul, h, zero_mul] at e
    exact e.symm
  have h2 : g' = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    apply MvPolynomial.funext
    intro b
    rw [map_zero, ← Polynomial.coeff_map, h1 b, Polynomial.coeff_zero]
  rw [h2, map_zero] at hg'
  have e : g = g * LaurentPolynomial.T N * LaurentPolynomial.T (-N) := by
    rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  rw [e, ← hg', zero_mul]

/-- `Yideal n` is the kernel of `Ymap n`. -/
theorem Yideal_eq_ker : Yideal n = RingHom.ker (Ymap n) := by
  ext f
  rw [Yideal, mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro hf
    apply laurent_eq_zero
    intro b t
    have e := RingHom.congr_fun (evY_comp b t) f
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e
    rw [e]
    exact hf _ (ptY_mem b t)
  · intro hf z hz
    have e := RingHom.congr_fun (evY_comp (fun p => z (.c (.B p.1 p.2))) (Units.mk0 _ hz.1)) f
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf, map_zero] at e
    rw [eq_ptY hz]
    exact e.symm

/-! ## The coaction on `ℂ[B][b_p, b_p⁻¹]` -/

/-- `ℂ[B] → ℂ[B][Γ]`, `B_ji ↦ B_ji e^{β - t_ij}`. -/
def psiB0 (n : ℕ) : BRing n →+* AddMonoidAlgebra (BRing n) (Wt n) :=
  eval₂Hom (AddMonoidAlgebra.singleZeroRingHom.comp (algebraMap ℂ (BRing n)))
    (fun p => AddMonoidAlgebra.single (bet - tt p.2 p.1) (X p))

/-- `psiB0` sends `B` to `diag(e^{β - col_j}) · B · diag(e^{-row_i})`. -/
theorem psiB0_mapMatrix : (psiB0 n).mapMatrix (Bgen n) =
    Matrix.diagonal (fun j => AddMonoidAlgebra.single (bet - col j) 1) *
      (AddMonoidAlgebra.singleZeroRingHom (M := Wt n)).mapMatrix (Bgen n) *
      Matrix.diagonal (fun i => AddMonoidAlgebra.single (-row i) 1) := by
  refine Matrix.ext fun j i => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Bgen, psiB0, eval₂Hom_X',
    Matrix.diagonal_mul, Matrix.mul_diagonal, singleZeroRingHom_eq]
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one,
    tt]
  congr 1
  abel

/-- `adj(B)_ij` has weight `∑_{i' ≠ i} -row_i' + ∑_{j' ≠ j} (β - col_j')`. -/
theorem psiB0_adjugate (i j : Fin n) :
    psiB0 n ((Bgen n).adjugate i j) = AddMonoidAlgebra.single
      (∑ i' ∈ Finset.univ.erase i, -row i' + ∑ j' ∈ Finset.univ.erase j, (bet - col j'))
      ((Bgen n).adjugate i j) := by
  rw [show psiB0 n ((Bgen n).adjugate i j) = ((psiB0 n).mapMatrix (Bgen n).adjugate) i j from rfl,
    RingHom.map_adjugate, psiB0_mapMatrix, Matrix.adjugate_mul_distrib,
    Matrix.adjugate_mul_distrib, Matrix.adjugate_diagonal, Matrix.adjugate_diagonal,
    ← RingHom.map_adjugate]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, AddMonoidAlgebra.prod_single,
    Finset.prod_const_one, RingHom.mapMatrix_apply, Matrix.map_apply, singleZeroRingHom_eq]
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one,
    zero_add]

/-- `det B` has weight `∑_j (β - col_j) + ∑_i -row_i`. -/
theorem psiB0_det : psiB0 n (Bgen n).det = AddMonoidAlgebra.single
    (∑ j : Fin n, (bet - col j) + ∑ i : Fin n, -row i) (Bgen n).det := by
  rw [RingHom.map_det, psiB0_mapMatrix, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, ← RingHom.map_det, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.prod_single, singleZeroRingHom_eq,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  simp

/-- The map `ℂ[B][Γ] → L[Γ]` induced by the inclusion `ℂ[B] ⊆ L = ℂ[B][b_p, b_p⁻¹]`. -/
def liftC (n : ℕ) :
    AddMonoidAlgebra (BRing n) (Wt n) →+* AddMonoidAlgebra (LaurentPolynomial (BRing n)) (Wt n) :=
  AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp LaurentPolynomial.C)
    (AddMonoidAlgebra.of _ _) (fun _ _ => Commute.all _ _)

/-- `liftC` sends `b e^a` to `b e^a`. -/
theorem liftC_single (a : Wt n) (b : BRing n) :
    liftC n (AddMonoidAlgebra.single a b) = AddMonoidAlgebra.single a (LaurentPolynomial.C b) := by
  show AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single a b) = _
  rw [AddMonoidAlgebra.liftNC_single, AddMonoidHom.coe_coe, RingHom.comp_apply,
    singleZeroRingHom_eq, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- `T^k ↦ T^k e^{-k hookLp}`. -/
def psiYT (n : ℕ) :
    Multiplicative ℤ →* AddMonoidAlgebra (LaurentPolynomial (BRing n)) (Wt n) where
  toFun k := AddMonoidAlgebra.single (-(Multiplicative.toAdd k • hookLp n))
    (LaurentPolynomial.T (Multiplicative.toAdd k))
  map_one' := by
    rw [toAdd_one, zero_smul, neg_zero, LaurentPolynomial.T_zero]
    rfl
  map_mul' a b := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, add_smul, neg_add, LaurentPolynomial.T_add]

/-- The coaction on `ℂ[B][b_p, b_p⁻¹]` for the grading with `deg B_ji = β - t_ij` and
`deg b_p = -hookLp`. -/
def psiYL (n : ℕ) :
    LaurentPolynomial (BRing n) →+* AddMonoidAlgebra (LaurentPolynomial (BRing n)) (Wt n) :=
  laurentLift ((liftC n).comp (psiB0 n)) (psiYT n)

/-- `psiYL` on a constant of `ℂ[B]` is `psiB0`. -/
theorem psiYL_C (x : BRing n) : psiYL n (LaurentPolynomial.C x) = liftC n (psiB0 n x) :=
  laurentLift_C _ _ _

/-- `psiYL` sends `T^k` to `T^k e^{-k hookLp}`. -/
theorem psiYL_T (k : ℤ) :
    psiYL n (LaurentPolynomial.T k) =
      AddMonoidAlgebra.single (-(k • hookLp n)) (LaurentPolynomial.T k) := by
  rw [psiYL, laurentLift_T]
  rfl

/-- The weight of `-det(B)/b_p²` is `hookLp + β`. -/
theorem weight_ap :
    ∑ j : Fin n, (bet - col j) + ∑ i : Fin n, -row i + -((-2 : ℤ) • hookLp n) = hookLp n + bet := by
  simp only [hookLp, tt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, sub_smul, one_smul, ← natCast_zsmul]
  abel

/-- `Ymap n` intertwines the coactions: `Ymap` respects the gradings. -/
theorem psiYL_comp : (psiYL n).comp (Ymap n).toRingHom = coact (Ymap n) (wY (n := n)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C,
      LaurentPolynomial.algebraMap_apply, psiYL_C, MvPolynomial.algebraMap_eq, psiB0,
      eval₂Hom_C, RingHom.comp_apply, singleZeroRingHom_eq, liftC_single, coact, eval₂Hom_C,
      RingHom.comp_apply, singleZeroRingHom_eq, LaurentPolynomial.algebraMap_apply,
      MvPolynomial.algebraMap_eq]
  · intro m
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coact, eval₂Hom_X']
    rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · have h : Ymap n (X .ap) =
          LaurentPolynomial.C (-(Bgen n).det) * LaurentPolynomial.T (-2) := by
        rw [Ymap, aeval_X]
      rw [h, _root_.map_mul, psiYL_C, psiYL_T, map_neg, psiB0_det, ← AddMonoidAlgebra.single_neg,
        liftC_single, AddMonoidAlgebra.single_mul_single, weight_ap]
      rfl
    · have h : Ymap n (X (.c (.A i j))) =
          LaurentPolynomial.C ((Bgen n).adjugate i j) * LaurentPolynomial.T (-1) := by
        rw [Ymap, aeval_X]
      rw [h, _root_.map_mul, psiYL_C, psiYL_T, psiB0_adjugate, liftC_single,
        AddMonoidAlgebra.single_mul_single, neg_smul, one_smul, neg_neg, expo_identity]
      rfl
    · have h : Ymap n (X (.c (.B j i))) = LaurentPolynomial.C (X (j, i)) := by
        rw [Ymap, aeval_X]
      rw [h, psiYL_C, psiB0, eval₂Hom_X', liftC_single]
      rfl
    · have h : Ymap n (X (.c .Bp)) = LaurentPolynomial.T 1 := by
        rw [Ymap, aeval_X]
      rw [h, psiYL_T, one_smul]
      rfl

end YnFacts

open YnFacts

/-- For `n ≥ 3`, the weights `wY` of the torus of rank `2n` on `V'_n ⊕ ℂ` form a positive grading:
the homomorphism `χ` with values `chiYVal n` is positive on every coordinate weight. -/
theorem wY_positive (n : ℕ) (hn : 3 ≤ n) : IsPositiveGrading (wY (n := n)) := by
  have h3 : (3 : ℤ) ≤ n := by exact_mod_cast hn
  refine ⟨chiOf (chiYVal n), fun m => ?_⟩
  rcases m with _ | m
  · simp only [wY, map_add, chiOf_hookLp, chiOf_bet, chiYVal, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  · cases m with
    | A i j =>
      simp only [wY, wP, chiOf_tt, chiYVal, zero_add]
      nlinarith
    | B j i =>
      simp only [wY, wP, map_sub, chiOf_tt, chiOf_bet, chiYVal, zero_add]
      nlinarith
    | Bp =>
      simp only [wY, wP, map_neg, chiOf_hookLp, chiYVal, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith

/-- The ideal of `Y_n` is homogeneous for the weights `wY` of the torus of rank `2n`: `Y_n` is
stable under that torus. -/
theorem Yideal_homogeneous (n : ℕ) : IsHomogeneousIdeal (wY (n := n)) (Yideal n) := by
  intro f hf γ
  rw [Yideal_eq_ker, RingHom.mem_ker] at hf ⊢
  rw [← coact_apply, ← psiYL_comp, RingHom.comp_apply]
  simp [hf]

/-- The ideal of `Y_n` is proper: `Y_n` contains the point `yOne n`. -/
theorem Yideal_ne_top (n : ℕ) : Yideal n ≠ ⊤ := by
  rw [Ideal.ne_top_iff_one, Yideal, mem_vanishingIdeal_iff]
  intro h
  have e := h _ yOne_mem
  rw [map_one] at e
  exact one_ne_zero e

end StairTC

end

end UnionCorr
