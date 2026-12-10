import StanleyConj.KTTHookModelStep18
import StanleyConj.KTTHookModelCH
import StanleyConj.KTTHookModelTC

/-!
# `KTT.HookModel`: `G ∘ Ξ` vanishes on `Y_s × ℂ^{s-1}` for `G` in the ideal of `𝒜°_T` (Step 19)

Proves the identities satisfied by a point of `Y°_s`, and that the point `Ξ(y)` lies in `𝒜°_T`
when `D_v(Y) ≠ 0`. They are used for Step 19, that `G ∘ Ξ` vanishes on `Y_s × ℂ^{s-1}` for `G` in
the ideal of `𝒜°_T` (`KTTHookModelYFamily.lean`).

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Lemma 4.4 (`lem:atY`, Step 14), Lemma 4.2 (`lem:realize`, Step 12)
and Step 19.

* `psiB_eq_ψP`, `commute_A_Y`, `B_mul_A`, `aeval_ψP_uOf`, `A_mul_A`: at a point of `Y°_s` the tuple
  `u = u(y)` satisfies the identities (4.1) of the note (`eq:hyp`): `AY = YA`, `(Y - e) A = ab`,
  `ψ(Y) = bA`, `A² = tA + a ψ^1(Y)`. Here `y = (a_p, A, B, b_p; e, p)` is the point, `Y = B + e`,
  and `u(y)` has the coordinates `(e, p, a, b, t, ψ)` of `KTTHookModelDefs.lean`.
* `hMat`: the matrix `h` with the columns `v, Yv, …, Y^{s-2}v, Av`; `Ym_realize`, `Qm_realize`:
  `Yh = h 𝖸`, `Ah = h 𝖰` (Lemma 4.2).
* `det_krylov`: `b det h = D_v(Y)`, the determinant of the matrix with the columns `Y^j v`.
* `xiPt_mem_Aset`: if `D_v(Y) ≠ 0`, the point `Ξ(y)` lies in `𝒜°_T` (the claim (5.5), `eq:cyc`).

The family of Step 19 and the ideal form are in `KTTHookModelYFamily.lean`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {k : ℕ}

/-! ## The tuple of a point of `Y°_s` -/

theorem aeval_add_smul_comp (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) (q : ℂ[X]) :
    aeval (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (q.comp (X - C e)) = aeval B q := by
  rw [aeval_comp, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, add_sub_cancel_right]

/-- `ψ_B` is monic of degree `s - 1`, so it is `ψ(y)` for its coefficients. -/
theorem psiB_eq_ψP (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) (u : PVar k → ℂ)
    (hu : ∀ i, u (.ψ i) = (psiB B e).coeff i) : ψP u = psiB B e := by
  set χ := B.charpoly with hχ
  have hχm : χ.Monic := Matrix.charpoly_monic B
  have hχd : χ.natDegree = k + 2 := by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdd : χ.divX.natDegree = k + 1 := by
    rw [natDegree_divX_eq_natDegree_tsub_one, hχd]
    rfl
  have hdl : χ.divX.leadingCoeff = 1 := by
    rw [leadingCoeff, hdd, coeff_divX, ← hχd]
    exact hχm.leadingCoeff
  have hxe : (X - C e : ℂ[X]).natDegree = 1 := natDegree_X_sub_C e
  have hq1 : (psiB B e).coeff (k + 1) = 1 := by
    have h := coeff_comp_degree_mul_degree (p := χ.divX) (q := X - C e) (by rw [hxe]; exact one_ne_zero)
    rw [hdd, hxe, mul_one, hdl, leadingCoeff_X_sub_C, one_pow, mul_one] at h
    exact h
  have hqd : (psiB B e).natDegree ≤ k + 1 := by
    have := natDegree_comp_le (p := χ.divX) (q := X - C e)
    rw [hdd, hxe, mul_one] at this
    exact this
  have hqd' : (psiB B e).natDegree = k + 1 :=
    le_antisymm hqd (le_natDegree_of_ne_zero (by rw [hq1]; exact one_ne_zero))
  have hmon : (psiB B e).Monic := by
    rw [Monic, leadingCoeff, hqd', hq1]
  rw [hmon.as_sum, hqd', ψP, ← Fin.sum_univ_eq_sum_range (fun i => C ((psiB B e).coeff i) * X ^ i)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hu]

theorem dd_psiB (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) :
    dd e (psiB B e) = B.charpoly.divX.divX.comp (X - C e) := by
  refine ((dd_unique e (r := (psiB B e).eval e) ?_).1).symm
  have h := congrArg (fun q => q.comp (X - C e)) (divX_mul_X_add B.charpoly.divX)
  simp only [add_comp, mul_comp, X_comp, C_comp] at h
  have he : (psiB B e).eval e = B.charpoly.divX.coeff 0 := by
    rw [psiB, eval_comp, eval_sub, eval_X, eval_C, sub_self, coeff_zero_eq_eval_zero]
  rw [he, mul_comm]
  exact h

section Hyp

variable (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (ap bp e : ℂ) (p : Fin k → ℂ)
  (hbp : bp ≠ 0) (hA : bp • A = B.adjugate) (hap : ap * bp ^ 2 = -B.det)

include hbp hA

theorem A_eq_inv_smul : A = bp⁻¹ • B.adjugate := by
  rw [← hA, smul_smul, inv_mul_cancel₀ hbp, one_smul]

omit hbp hA in
theorem uOf_ab : uOf A B ap bp e p .a * uOf A B ap bp e p .b = -(ap * bp) := by
  show (-1) ^ (k + 2) * ap * ((-1) ^ (k + 1) * bp) = _
  have h := neg_one_pow_mul_self (S := ℂ) (k + 1)
  rw [pow_succ]
  calc (-1) ^ (k + 1) * (-1) * ap * ((-1) ^ (k + 1) * bp) =
      -(((-1) ^ (k + 1) * (-1) ^ (k + 1)) * (ap * bp)) := by ring
    _ = -(ap * bp) := by rw [h, one_mul]

include hap in
/-- At a point of `Y°_s` (`b_p ≠ 0`, `b_p A = adj(B)`, `a_p b_p² = -det B`), `B A = a b · 1`, which
is `-a_p b_p · 1`. -/
theorem B_mul_A : B * A = (uOf A B ap bp e p .a * uOf A B ap bp e p .b) •
    (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
  rw [uOf_ab A B ap bp e p, A_eq_inv_smul A B bp hbp hA, Matrix.mul_smul, Matrix.mul_adjugate,
    smul_smul]
  congr 1
  field_simp
  linear_combination hap

include hap in
theorem A_mul_B : A * B = (uOf A B ap bp e p .a * uOf A B ap bp e p .b) •
    (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
  rw [uOf_ab A B ap bp e p, A_eq_inv_smul A B bp hbp hA, Matrix.smul_mul, Matrix.adjugate_mul,
    smul_smul]
  congr 1
  field_simp
  linear_combination hap

include hap in
/-- At a point of `Y°_s` (`b_p ≠ 0`, `b_p A = adj(B)`, `a_p b_p² = -det B`), `A` commutes with
`Y = B + e`. -/
theorem commute_A_Y : A * (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) =
    (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) * A := by
  rw [Matrix.mul_add, Matrix.add_mul, A_mul_B A B ap bp e 0 hbp hA hap,
    B_mul_A A B ap bp e 0 hbp hA hap, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

/- Proof (source). `hook_model_algebraic.tex`, Step 14 (proof of Lemma 4.4): "By \eqref{eq:psiB}
and \eqref{eq:CH1}, $\psi(Y)=\chi^{(1)}(B)=(-1)^{s-1}\adj(B)=bA$. By \eqref{eq:CH2} divided by
$b_p^2$ and \eqref{eq:psiB}, $A^2=\tr(A)\,A+(-1)^{s-1}\det(B)\,b_p^{-2}\,\chi^{(2)}(B)
=tA+(-1)^sa_p\,\psi^1(Y)$." In the Lean proof `psiB_eq_ψP` identifies $\psi_B$ with the polynomial
$\psi$ of the tuple (it is monic of degree $s-1$), `aeval_add_smul_comp` is the substitution
$y \mapsto B + e$, and `dd_psiB` is the last identity of `eq:psiB`. The part $\psi(e) = bt$ of the
note (that is, $u(y) \in P$) is not used. -/
omit hbp in
/-- `ψ(Y) = b A` (`eq:hyp`, from `eq:CH1`). -/
theorem aeval_ψP_uOf : aeval (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ))
    (ψP (uOf A B ap bp e p)) = uOf A B ap bp e p .b • A := by
  rw [psiB_eq_ψP B e _ (fun i => rfl), psiB, aeval_add_smul_comp, aeval_divX_charpoly,
    show k + 2 - 1 = k + 1 from rfl, ← hA, smul_smul]
  rfl

include hap in
/-- `A² = t A + a ψ^1(Y)` (`eq:hyp`, from `eq:CH2`). -/
theorem A_mul_A : A * A = uOf A B ap bp e p .t • A + uOf A B ap bp e p .a •
    aeval (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (dd e (ψP (uOf A B ap bp e p))) := by
  rw [psiB_eq_ψP B e _ (fun i => rfl), dd_psiB, aeval_add_smul_comp]
  have h := adjugate_mul_adjugate (k + 2) B
  rw [show k + 2 - 1 = k + 1 from rfl] at h
  have htr : B.adjugate.trace = bp * A.trace := by
    rw [← hA, Matrix.trace_smul, smul_eq_mul]
  have e1 : A * A = (bp⁻¹ * bp⁻¹) • (B.adjugate * B.adjugate) := by
    rw [A_eq_inv_smul A B bp hbp hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hd : B.det = -(ap * bp ^ 2) := by linear_combination hap
  have hadj : B.adjugate = bp • A := hA.symm
  show _ = A.trace • A + ((-1) ^ (k + 2) * ap) • _
  rw [e1, h, htr, hd, hadj, pow_succ (-1 : ℂ) (k + 1)]
  match_scalars
  · field_simp
  · field_simp

end Hyp

/-! ## Lemma 4.2 -/

section Realize

/-- The matrix `h` with the columns `Y^i v` (`i ≤ k`) and `A v`. -/
def hMat (Y A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (v : Fin (k + 2) → ℂ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  Matrix.of fun r j => if (j : ℕ) < k + 1 then ((Y ^ (j : ℕ)).mulVec v) r else (A.mulVec v) r

theorem aeval_mulVec_of_degLe (Y : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (v : Fin (k + 2) → ℂ)
    {φ : ℂ[X]} (hφ : DegLe k φ) :
    (aeval Y φ).mulVec v = ∑ i : Fin (k + 1), φ.coeff i • (Y ^ (i : ℕ)).mulVec v := by
  conv_lhs => rw [sum_eq_of_degLe hφ]
  rw [map_sum, finset_sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, aeval_X_pow, Matrix.smul_mulVec]

theorem hMat_mulVec (Y A : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (v : Fin (k + 2) → ℂ) {φ : ℂ[X]}
    (hφ : DegLe k φ) (c : ℂ) :
    (hMat Y A v).mulVec (toV φ c) = (aeval Y φ).mulVec v + c • A.mulVec v := by
  rw [aeval_mulVec_of_degLe Y v hφ]
  ext r
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [hMat, Matrix.of_apply, Fin.coe_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl,
    if_false, toV_castSucc, toV_last, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct]
    ring
  · simp only [Matrix.mulVec, dotProduct]
    ring

variable {A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ} {ap bp e : ℂ} {p : Fin k → ℂ}
  (hbp : bp ≠ 0) (hA : bp • A = B.adjugate) (hap : ap * bp ^ 2 = -B.det) (v : Fin (k + 2) → ℂ)

include hbp hA hap

/- Proof (source). `hook_model_algebraic.tex`, Step 12: "Column by column, with \eqref{eq:model}
and \eqref{eq:hyp}; for a polynomial $\phi$ of degree at most $s-2$, $h[\phi]=\phi(Y)v$. [...]
$Yh\be_{s-2}=Y^{s-1}v=\psi(Y)v-(\psi-y^{s-1})(Y)v=b\,Av-h[\psi-y^{s-1}]=h\,\sY\be_{s-2}$.
$Yh\be_x=YAv=e\,Av+ab\,v=h\,\sY\be_x$." The Lean proof compares the two matrices on all vectors
`toV φ c` at once (`matrix_ext_toV`). -/
/-- **Lemma 4.2**: `Y h = h 𝖸`. -/
theorem Ym_realize :
    (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) *
        hMat (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) A v =
      hMat (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) A v * Ym (uOf A B ap bp e p) := by
  set Y := B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) with hY
  set u := uOf A B ap bp e p with hu
  have hψ := aeval_ψP_uOf A B ap bp e p hA
  have hYA : Y * A = (u .a * u .b) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) + e • A := by
    rw [hY, Matrix.add_mul, B_mul_A A B ap bp e p hbp hA hap, Matrix.smul_mul, Matrix.one_mul]
  refine matrix_ext_toV fun φ c hφ => ?_
  have hd : DegLe k (X * φ - φ.coeff k • ψP u + c • C (u .a * u .b)) :=
    (degLe_fY u hφ).add ((degLe_C _).smul c)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMat_mulVec Y A v hφ, Ym_mulVec u hφ,
    hMat_mulVec Y A v hd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hYA]
  have e1 : Y * aeval Y φ = aeval Y (X * φ) := by rw [map_mul, aeval_X]
  rw [e1, map_add, map_sub, map_smul, map_smul, hψ, aeval_C, Algebra.algebraMap_eq_smul_one]
  show _ = (aeval Y (X * φ) - φ.coeff k • u .b • A + c • (u .a * u .b) • 1).mulVec v +
    (u .b * φ.coeff k + c * e) • A.mulVec v
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  module

/- Proof (source). `hook_model_algebraic.tex`, Step 12: "For $i\le s-2$:
$Y^i=e^i+(Y-e)\,(y^i)^1(Y)$, so $Ah\be_i=AY^iv=e^iAv+ab\,(y^i)^1(Y)v=h\,\sQ\be_i$.
$Ah\be_x=A^2v=t\,Av+a\,\psi^1(Y)v=h\,\sQ\be_x$." The Lean proof uses
$\phi(Y) = (Y-e)\phi^1(Y) + \phi(e)$ for every $\phi$ of degree at most $s-2$. -/
/-- **Lemma 4.2**: `A h = h 𝖰`. -/
theorem Qm_realize :
    A * hMat (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) A v =
      hMat (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) A v * Qm (uOf A B ap bp e p) := by
  set Y := B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) with hY
  set u := uOf A B ap bp e p with hu
  have hAA := A_mul_A A B ap bp e p hbp hA hap
  refine matrix_ext_toV fun φ c hφ => ?_
  have hd : DegLe k ((u .a * u .b) • dd (u .e) φ + c • (C (u .a) * dd (u .e) (ψP u))) :=
    ((hφ.divDiff _).smul _).add ((((degLe_ψP u).dd_pred _).C_mul _).smul c)
  have hφs : aeval Y φ = (B * aeval Y (dd e φ)) + φ.eval e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
    conv_lhs => rw [← dd_spec e φ]
    rw [map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, hY, add_sub_cancel_right]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMat_mulVec Y A v hφ, Qm_mulVec u hφ,
    hMat_mulVec Y A v hd, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hAA, hφs, Matrix.mul_add, ← Matrix.mul_assoc,
    A_mul_B A B ap bp e p hbp hA hap]
  rw [map_add, map_smul, map_smul, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one]
  show _ = ((u .a * u .b) • aeval Y (dd e φ) + c • ((u .a • 1) * aeval Y (dd e (ψP u)))).mulVec v +
    (φ.eval e + c * u .t) • A.mulVec v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  module

/-- The matrix with the columns `Y^j v`. -/
def krylov (Y : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (v : Fin (k + 2) → ℂ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  Matrix.of fun r j => ((Y ^ (j : ℕ)).mulVec v) r

end Realize

/-- Two matrices with the same columns are equal. -/
theorem matrix_ext_cols {M N : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ}
    (hc : ∀ i : ℕ, i < k + 1 → M.mulVec (toV (X ^ i) 0) = N.mulVec (toV (X ^ i) 0))
    (hl : M.mulVec (toV 0 1) = N.mulVec (toV 0 1)) : M = N := by
  ext r j
  by_cases hj : (j : ℕ) < k + 1
  · have := congrFun (hc j hj) r
    rwa [mulVec_toV_X_pow _ hj, mulVec_toV_X_pow _ hj] at this
  · have hjl : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    have := congrFun hl r
    rwa [mulVec_toV_zero_one, mulVec_toV_zero_one, ← hjl] at this

/-- The upper triangular matrix with the columns `e_j` (`j ≤ k`) and `[y^{k+1} - ψ] + b e_x`. -/
def Tm (u : PVar k → ℂ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  mkM LinearMap.id 0 (X ^ (k + 1) - ψP u) (u .b)

theorem det_Tm (u : PVar k → ℂ) : (Tm u).det = u .b := by
  have hT : (Tm u).BlockTriangular id := by
    intro i j hji
    have hj : (j : ℕ) < k + 1 := by have := i.isLt; simp only [id] at hji; omega
    simp only [Tm, mkM_apply, if_pos hj, LinearMap.id_apply, toV_apply, coeff_X_pow]
    split_ifs with h1 h2 <;> first | rfl | (exfalso; simp only [id] at hji; omega)
  rw [Matrix.det_of_upperTriangular hT, Fin.prod_univ_castSucc, Finset.prod_eq_one, one_mul]
  · simp [Tm, mkM_apply, toV_apply]
  · intro i _
    simp [Tm, mkM_apply, toV_apply, coeff_X_pow, Fin.is_le i]

section Krylov

variable {A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ} {ap bp e : ℂ} {p : Fin k → ℂ}
  (hA : bp • A = B.adjugate) (v : Fin (k + 2) → ℂ)

include hA

/- Proof (source). `hook_model_algebraic.tex`, Step 14: "Last, $b\,Av=\psi(Y)v=Y^{s-1}v+\sum_i
\psi_iY^iv$, so $b\det h=\det(v,Yv,\dots,Y^{s-1}v)=D_v(Y)$." The Lean proof writes this column
operation as `krylov Y v = h * Tm u` with the upper triangular matrix `Tm u` of determinant `b`. -/
/-- `D_v(Y) = det h · b` (Lemma 4.4, last sentence). -/
theorem det_krylov :
    (krylov (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) v).det =
      (hMat (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) A v).det *
        uOf A B ap bp e p .b := by
  set Y := B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) with hY
  set u := uOf A B ap bp e p with hu
  have hK : krylov Y v = hMat Y A v * Tm u := by
    refine matrix_ext_cols (fun i hi => ?_) ?_
    · rw [← Matrix.mulVec_mulVec, Tm, mkM_mulVec _ _ _ _ (degLe_X_pow (by omega))]
      simp only [LinearMap.id_apply, zero_smul, add_zero, LinearMap.zero_apply, zero_mul]
      rw [hMat_mulVec Y A v (degLe_X_pow (by omega)), zero_smul, add_zero, aeval_X_pow]
      ext r
      rw [mulVec_toV_X_pow _ hi]
      rfl
    · rw [← Matrix.mulVec_mulVec, Tm, mkM_mulVec _ _ _ _ degLe_zero]
      simp only [LinearMap.id_apply, one_smul, zero_add, LinearMap.zero_apply, one_mul]
      have hd : DegLe k (X ^ (k + 1) - ψP u) := by
        have := degLe_fY u (degLe_X_pow (k := k) le_rfl)
        rwa [coeff_X_pow_self, one_smul, ← pow_succ'] at this
      rw [hMat_mulVec Y A v hd, map_sub, aeval_X_pow, aeval_ψP_uOf A B ap bp e p hA,
        Matrix.sub_mulVec, Matrix.smul_mulVec, sub_add_cancel]
      ext r
      rw [mulVec_toV_zero_one]
      rfl
  rw [hK, Matrix.det_mul, det_Tm]

end Krylov

/-! ## The point `Ξ(y)` lies in `𝒜°_T` -/

variable {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/- Proof (source). `hook_model_algebraic.tex`, Step 19, the claim (5.5) (`eq:cyc`): "by
Lemma~\ref{lem:atY} the tuple $u(y)\in P$, the matrices $A$, $Y=B+e$ and the vector $v$ satisfy
the hypotheses of Lemma~\ref{lem:realize}, with $\det h=D_v(B)/b\ne0$; its conclusion is
$\Xi(y)=(A+p(Y),Y,\zeta(u(y)))\in\cA^\circ_T$." Lemma 4.2 then puts $g := h\,\sU$, so that
$Xg = g\,X_\nu(\zeta(u))$ and $Yg = g\,Y_\nu(\zeta(u))$, and Lemma 4.1 applies. The Lean proof
departs from the note in two places: (1) it does not use $u(y) \in P$ (that is, $\delta(u(y)) = 0$)
and the inclusion $\zeta(P) \subset U_\nu$ of Lemma 2.3; the chart condition
$X_\nu Y_\nu = Y_\nu X_\nu$ follows from the conjugation by $g$, since $X = A + p(Y)$ and $Y$
commute; (2) the determinant $D_v$ is taken of $Y = B + e$ instead of $B$ (the two are equal; the
Lean proof needs only $D_v(Y)$). -/
/-- **The claim (5.5)**: at a point of `Y°_s` with `D_v(Y) ≠ 0`, `Ξ(y) ∈ 𝒜°_T`. -/
theorem xiPt_mem_Aset (A B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (ap bp e : ℂ) (p : Fin k → ℂ)
    (hbp : bp ≠ 0) (hA : bp • A = B.adjugate) (hap : ap * bp ^ 2 = -B.det) (v : Fin (k + 2) → ℂ)
    (hK : (krylov (B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) v).det ≠ 0) :
    xiPt ι A B (uOf A B ap bp e p) ∈ Window.Aset μ (hook21 k) lam := by
  set Y := B + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) with hY
  set u := uOf A B ap bp e p with hu
  set h := hMat Y A v with hh
  have hdet : h.det ≠ 0 := by
    intro h0
    apply hK
    rw [det_krylov (ap := ap) (p := p) hA v, ← hh, h0, zero_mul]
  have hunit : IsUnit h.det := isUnit_iff_ne_zero.2 hdet
  have hYh : Y * h = h * Ym u := Ym_realize hbp hA hap v
  have hAh : A * h = h * Qm u := Qm_realize hbp hA hap v
  have hhi : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hunit
  have hih : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h hunit
  have hUU := Uinv_mul_Um u
  have hUU' := Um_mul_Uinv u
  set H := h * Um u with hH
  set H' := Uinv u * h⁻¹ with hH'
  have h1 : H * H' = 1 := by
    rw [hH, hH', Matrix.mul_assoc, ← Matrix.mul_assoc (Um u), hUU', Matrix.one_mul, hhi]
  have h2 : H' * H = 1 := by
    rw [hH, hH', Matrix.mul_assoc, ← Matrix.mul_assoc h⁻¹, hih, Matrix.one_mul, hUU]
  set X' := A + aeval Y (pP u) with hX'
  have hYconj : Y = h * Ym u * h⁻¹ := by
    rw [← hYh, Matrix.mul_assoc, hhi, Matrix.mul_one]
  have hpY : aeval Y (pP u) * h = h * aeval (Ym u) (pP u) := by
    rw [hYconj, aeval_conj _ _ _ hhi hih, Matrix.mul_assoc, hih, Matrix.mul_one]
  have hXh : X' * h = h * (Qm u + aeval (Ym u) (pP u)) := by
    rw [hX', Matrix.add_mul, hAh, hpY, Matrix.mul_add]
  have hXH : X' * H = H * Xmod u := by
    calc X' * H = X' * h * Um u := by rw [hH, Matrix.mul_assoc]
      _ = h * (Qm u + aeval (Ym u) (pP u)) * Um u := by rw [hXh]
      _ = H * Xmod u := by
        rw [hH, Xmod]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Um u) (Uinv u), hUU', Matrix.one_mul]
  have hYH : Y * H = H * Ymod u := by
    calc Y * H = Y * h * Um u := by rw [hH, Matrix.mul_assoc]
      _ = h * Ym u * Um u := by rw [hYh]
      _ = H * Ymod u := by
        rw [hH, Ymod]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Um u) (Uinv u), hUU', Matrix.one_mul]
  -- the point
  set z := xiPt ι A B u with hz
  have hzinr : z ∘ Sum.inr = chartPt (Xmod u) (Ymod u) := rfl
  have hmulX : mulMat (hook21 k) (z ∘ Sum.inr) .x =
      (Xmod u).submatrix (cellEquiv k) (cellEquiv k) := by
    rw [hzinr]
    conv_rhs => rw [← chartMat_chartPt_x (isChartShape_model u), chartMat, Matrix.submatrix_submatrix]
    simp
  have hmulY : mulMat (hook21 k) (z ∘ Sum.inr) .y =
      (Ymod u).submatrix (cellEquiv k) (cellEquiv k) := by
    rw [hzinr]
    conv_rhs => rw [← chartMat_chartPt_y (isChartShape_model u), chartMat, Matrix.submatrix_submatrix]
    simp
  have hue : u .e = e := rfl
  have hmatX : Window.matAt z .x = X'.submatrix ι ι := by
    ext k' l'
    simp [Window.matAt, hz, xiPt, hX', hY, hue]
  have hmatY : Window.matAt z .y = Y.submatrix ι ι := by
    ext k' l'
    simp [Window.matAt, hz, xiPt, hY, hue]
  have hconj : ∀ P₁ P₂ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ,
      H' * P₁ * H * (H' * P₂ * H) = H' * (P₁ * P₂) * H := by
    intro P₁ P₂
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H H', h1, Matrix.one_mul]
  have eX : Xmod u = H' * X' * H := by
    rw [Matrix.mul_assoc, hXH, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have eY : Ymod u = H' * Y * H := by
    rw [Matrix.mul_assoc, hYH, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hAY : A * Y = Y * A := commute_A_Y A B ap bp e hbp hA hap
  have hXY : X' * Y = Y * X' := by
    rw [hX', Matrix.add_mul, hAY, (commute_aeval_self Y (pP u)).eq, ← Matrix.mul_add]
  have hXmY : Xmod u * Ymod u = Ymod u * Xmod u := by
    rw [eX, eY, hconj, hconj, hXY]
  refine mem_Aset_of_conj z ?_ (H.submatrix ι (cellEquiv k)) (H'.submatrix (cellEquiv k) ι)
    ?_ ?_ ?_ ?_
  · unfold IsChartPoint
    rw [hmulX, hmulY, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hXmY]
  · rw [Matrix.submatrix_mul_equiv, h1, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, h2, Matrix.submatrix_one_equiv]
  · rw [hmatX, hmulX, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hXH]
  · rw [hmatY, hmulY, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hYH]

end

end Hook

end KTT

end UnionCorr
