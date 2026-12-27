import StanleyConj.HookRibbonNodalDensity
import StanleyConj.HookRibbonNodalJacobian
import StanleyConj.GenTCMaps

/-!
# A common parametrization for the matrix comparison

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, proof of (9). We test the extended
matrix ideal before translation on all changes of basis of the universal
nodal pair. For a fixed change of basis this is a polynomial test,
including at zero pivots. In the other direction we use the cyclic
pencil, so the resulting ideal is the entire ideal of the reduced
closure times the affine space of triangular changes.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr MvPolynomial

variable {a b : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pack the four coefficient blocks of (6) and the two triangular
changes into the parameter ordering. -/
def params (D : Data ℂ a b) (w : Changes ℂ a b) : Param a b → ℂ :=
  Sum.elim (Sum.elim (Sum.elim D.P D.Q) (Sum.elim (fun _ => D.U) (fun _ => D.V))) w

/-- Packing and then reading all data of (6) recovers the original data. -/
theorem dataOf_params (D : Data ℂ a b) (w : Changes ℂ a b) :
    dataOf (params D w) = D := rfl

/-- Reading the two triangular changes after packing recovers both lists. -/
theorem changesOf_params (D : Data ℂ a b) (w : Changes ℂ a b) :
    changesOf (params D w) = w := rfl

/-- All parameter coordinates are accounted for by these two operations. -/
theorem params_dataOf (r : Param a b → ℂ) :
    params (dataOf r) (changesOf r) = r := by
  funext c
  rcases c with ((i|j)|(u|v))|k <;> rfl

/-- Specializing the universal border entries gives the nodal chart at
the chosen parameter value. -/
theorem eval_generic_chart (r : Param a b → ℂ) :
    eval r ∘ (generic a b).chart = (dataOf r).chart := by
  funext v
  change eval r ((generic a b).chart v) = _
  rcases v with ⟨⟨d,c,k⟩,h⟩
  cases d <;> simp only [Data.chart] <;> split <;>
    simp [Data.endX, Data.endY, Data.vecQ, Data.vecP, Finset.sum_apply, Pi.smul_apply,
      ex, ey, generic, dataOf, apply_ite (eval r)]

/-- Specialization commutes with both multiplication matrices. -/
theorem eval_generic (r : Param a b → ℂ) (d : Dir) :
    (eval r).mapMatrix (mulMat _ (generic a b).chart d) =
      mulMat _ (dataOf r).chart d := by
  rw [map_mulMat, eval_generic_chart]

/-- Evaluating a triangular change commutes with evaluating its matrix
argument and coefficient list. -/
theorem eval_terms {σ : Type} {n : ℕ} (r : σ → ℂ)
    (c : Fin n → MvPolynomial σ ℂ) (M : Family σ ι) :
    (eval r).mapMatrix (terms c M) = terms (eval r ∘ c) ((eval r).mapMatrix M) := by
  have he (x : MvPolynomial σ ℂ) (L : Family σ ι) :
      (eval r).mapMatrix (x • L) = eval r x • (eval r).mapMatrix L := by
    ext i j
    exact map_mul (eval r) x (L i j)
  simp only [terms, map_sum, he, map_pow, Function.comp_apply]

/-- Specialization commutes with the physical ordinate. -/
theorem eval_planeY (r : Param a b → ℂ) :
    (eval r).mapMatrix (planeY a b) = (dataOf r).physicalY (changesOf r) := by
  unfold planeY Data.physicalY Data.matY Data.matX
  rw [map_add, eval_terms, eval_generic, eval_generic]
  simp [genericChanges, changesOf, Function.comp_def]

/-- Specialization commutes with the physical abscissa. -/
theorem eval_planeX (r : Param a b → ℂ) :
    (eval r).mapMatrix (planeX a b) = (dataOf r).physicalX (changesOf r) := by
  change (eval r).mapMatrix ((generic a b).matX +
    terms (genericChanges a b ∘ Sum.inl) (planeY a b)) = _
  rw [map_add, eval_terms, eval_planeY, Data.matX, eval_generic]
  simp [genericChanges, changesOf, Data.physicalX, Function.comp_def, Data.matX]

/-- Matrix coordinates together with the free changes of variables. -/
abbrev ModelIdx (a b : ℕ) := YCoord (a+b+1) ⊕ (Fin b ⊕ Fin a)

/-- The matrix ideal with the free coefficients adjoined, before
translating to the skew point. -/
def modelIdeal (a b : ℕ) : Ideal (MvPolynomial (ModelIdx a b) ℂ) :=
  (Yideal a b).map (rename Sum.inl)

variable (T : Matrix (Fin (a+b+1)) (Cell (hookShape a b)) ℂ)
  (S : Matrix (Cell (hookShape a b)) (Fin (a+b+1)) ℂ)

/-- The common nodal parameters in the matrix coordinates, after
changing basis by `T` with inverse `S`. -/
def modelPoint (D : Data ℂ a b) (w : Changes ℂ a b) : ModelIdx a b → ℂ :=
  Sum.elim (pointOf (T * D.matX * S) (T * D.matY * S) D.U D.V) w

/-- Top coefficients recover the parameter lists on every conjugate,
with arbitrary pivots. -/
theorem recover_conjugate (hTS : T * S = 1) (hST : S * T = 1) (D : Data ℂ a b) :
    recover a b (T * D.matX * S) (T * D.matY * S) D.U D.V = D := by
  have he (M : Matrix (Cell (hookShape a b)) (Cell (hookShape a b)) ℂ) :
      (T * M * S).charpoly = M.charpoly :=
    charpoly_intertwine _ M T S ((Fintype.card_fin _).trans (Data.card_cells a b).symm)
      hTS hST (by rw [Matrix.mul_assoc, hST, Matrix.mul_one])
  have ht (i j : ℕ) (M : Matrix (Cell (hookShape a b)) (Cell (hookShape a b)) ℂ) :
      topCoeffs i j (T * M * S) = topCoeffs i j M := by
    funext k
    rw [topCoeffs, topCoeffs, he]
  rw [recover, ht, ht]
  exact D.recover_matrices

/-- With nonzero pivot product every such conjugate satisfies (1). -/
theorem conjugate_mem_Yopen (hTS : T * S = 1) (hST : S * T = 1)
    (D : Data ℂ a b) (hz : D.U * D.V ≠ 0) :
    pointOf (T * D.matX * S) (T * D.matY * S) D.U D.V ∈ Yopen a b := by
  have he (M N : Matrix (Cell (hookShape a b)) (Cell (hookShape a b)) ℂ)
      (hm : M * N = (D.U * D.V) • (1 : Matrix _ _ ℂ)) :
      T * M * S * (T * N * S) = (D.U * D.V) • (1 : Matrix _ _ ℂ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (T * M), hST,
      Matrix.mul_one, Matrix.mul_assoc T, hm, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hTS]
  refine ⟨hz, he _ _ D.matX_mul_matY, he _ _ D.matY_mul_matX, ?_⟩
  change (T * D.matX * S).det = (-1)^(a+b+1) * D.U * (D.U * D.V)^b
  rw [← D.det_matX, Matrix.det_eq_sign_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    charpoly_intertwine _ D.matX T S ((Fintype.card_fin _).trans (Data.card_cells a b).symm)
      hTS hST (by rw [Matrix.mul_assoc, hST, Matrix.mul_one]), Fintype.card_fin,
    Data.card_cells]

/-- Polynomial version of the same parametrization, with fixed change
of basis and all chart parameters independent. -/
def modelFamily : ModelIdx a b → MvPolynomial (Param a b) ℂ
  | .inl (.A i j) => (T.map (C (σ := Param a b)) *
      (generic a b).matX * S.map (C (σ := Param a b))) i j
  | .inl (.B i j) => (T.map (C (σ := Param a b)) *
      (generic a b).matY * S.map (C (σ := Param a b))) i j
  | .inl .U => (generic a b).U
  | .inl .V => (generic a b).V
  | .inr i => X (.inr i)

/-- The polynomial family specializes to the indicated conjugate and
the original free parameters. -/
theorem eval_modelFamily (r : Param a b → ℂ) :
    eval r ∘ modelFamily T S = modelPoint T S (dataOf r) (changesOf r) := by
  have he (d : Dir) :
      (T.map (C (σ := Param a b)) *
        mulMat _ (generic a b).chart d * S.map (C (σ := Param a b))).map (eval r) =
        T * mulMat _ (dataOf r).chart d * S := by
    rw [Matrix.map_mul, Matrix.map_mul,
      show (Matrix.map T (C : ℂ →+* MvPolynomial (Param a b) ℂ)).map (eval r) = T by ext; simp,
      show (Matrix.map S (C : ℂ →+* MvPolynomial (Param a b) ℂ)).map (eval r) = S by ext; simp]
    exact congrArg (fun M => T * M * S) (eval_generic r d)
  funext c
  rcases c with (⟨i,j⟩|⟨i,j⟩|⟨⟩|⟨⟩)|k
  · exact congrArg (fun M => M i j) (he .x)
  · exact congrArg (fun M => M i j) (he .y)
  · exact eval_X _
  · exact eval_X _
  · exact eval_X _

/-- A polynomial identity on the complement of a nonzero polynomial
extends throughout the affine parameter space. -/
theorem extend_polynomial {σ : Type} (d f : MvPolynomial σ ℂ) (hd : d ≠ 0)
    (hf : ∀ r, eval r d ≠ 0 → eval r f = 0) : f = 0 := by
  apply (mul_eq_zero.mp (show d * f = 0 from ?_)).resolve_left hd
  apply MvPolynomial.funext
  intro r
  rw [_root_.map_mul, map_zero]
  by_cases h : eval r d = 0
  · rw [h, zero_mul]
  rw [hf r h, mul_zero]

/-- Testing the extended ideal on every nodal conjugate is valid even
at zero pivots. The calculation takes place before forming the cone. -/
theorem eval_modelPoint (hTS : T * S = 1) (hST : S * T = 1)
    (f : MvPolynomial (ModelIdx a b) ℂ) (hf : f ∈ modelIdeal a b)
    (D : Data ℂ a b) (w : Changes ℂ a b) : eval (modelPoint T S D w) f = 0 := by
  have he (r : Param a b → ℂ) :
      eval r (aeval (modelFamily T S) f) = eval (modelPoint T S (dataOf r) (changesOf r)) f := by
    rw [← eval_modelFamily]
    exact comp_aeval_apply _ (aeval r) _
  have hzero : aeval (modelFamily T S) f = 0 := by
    apply extend_polynomial ((generic a b).U * (generic a b).V) _
      (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    intro r hr
    rw [he]
    have hz : (dataOf r).U * (dataOf r).V ≠ 0 := by
      simpa [generic, dataOf] using hr
    exact eval_eq_zero_of_mem_map_rename_inl (Yopen a b) f hf
      (conjugate_mem_Yopen T S hTS hST (dataOf r) hz) _
  have h := he (params D w)
  rw [hzero, map_zero, dataOf_params, changesOf_params] at h
  exact h.symm

/-- Equality of ideals tested on the common parametrization. Necessity
uses polynomial extension in the pivots. Sufficiency follows from
cyclic approximation and simultaneous conjugacy. -/
theorem mem_modelIdeal_iff (f : MvPolynomial (ModelIdx a b) ℂ) :
    f ∈ modelIdeal a b ↔
    ∀ (P : Matrix (Fin (a+b+1)) (Cell (hookShape a b)) ℂ)
      (Q : Matrix (Cell (hookShape a b)) (Fin (a+b+1)) ℂ),
      P * Q = 1 → Q * P = 1 → ∀ D w, eval (modelPoint P Q D w) f = 0 := by
  refine ⟨fun hf P Q hPQ hQP => eval_modelPoint P Q hPQ hQP f hf, fun hf => ?_⟩
  apply mem_map_rename_inl_vanishing (Yopen a b)
  intro x hx w
  have hs : {y ∈ Yopen a b | ∃ v, (powerOrbitMatrix (ymatA y) v).det ≠ 0} ⊆
      {y | eval (Sum.elim y w) f = 0} := by
    rintro y ⟨hy, v, hv⟩
    obtain ⟨P,Q,hPQ,hQP,hA,hB⟩ := conjugate_recoverPoint hy v hv
    have he : modelPoint P Q (recoverPoint a b y) w = Sum.elim y w := by
      unfold modelPoint
      rw [← hA, ← hB, Matrix.mul_assoc, Matrix.mul_assoc, hPQ, Matrix.mul_one, Matrix.mul_one]
      funext i
      rcases i with (⟨_,_⟩|⟨_,_⟩|⟨⟩|⟨⟩)|_ <;> rfl
    change eval (Sum.elim y w) f = 0
    rw [← he]
    exact hf P Q hPQ hQP _ _
  have hc : Continuous (fun y : YCoord (a+b+1) → ℂ => Sum.elim y w) := by
    apply continuous_pi
    rintro (i|j)
    · exact continuous_apply i
    · exact continuous_const
  exact closure_minimal hs
    (isClosed_eq ((MvPolynomial.continuous_eval f).comp hc) continuous_const)
    (mem_closure_cyclic hx)

end SymFun.HookRibbon.Nodal
