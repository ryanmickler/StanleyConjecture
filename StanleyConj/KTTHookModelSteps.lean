import StanleyConj.KTTHookModelPoints

/-!
# `KTT.HookModel`: `Θ ∘ Ξ = id`, `Ξ ∘ Θ = id` on `𝒜°_T`, and the base points

Proves that the maps `Θ` and `Ξ` are inverse to each other (`Θ ∘ Ξ = id` as polynomial maps, and
`Ξ ∘ Θ = id` on `𝒜°_T`), and that they exchange the base points `a_T` and `y_T`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed): Step 16 (`XiS_ThS`), Lemma 4.3 and Step 13 (`conj_of_mem_Aset`),
Step 17 (`xiAt_thetaAt`), Step 20 (`thetaAt_zero`, `xiAt_yPt`).
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {k : ℕ} {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/-- `(-1)^n (-1)^n = 1` in every commutative ring. -/
theorem neg_one_pow_mul_self {S : Type*} [CommRing S] (n : ℕ) : ((-1 : S) ^ n) * (-1) ^ n = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-! ## Step 16 -/

theorem MA_map_XiS (d : Dir) : (MA ι d).map (XiS ι) = (match d with
    | .x => AgY k + aeval (BgY k + uY k .e •
        (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ))) (pP (uY k))
    | .y => BgY k + uY k .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ))) := by
  refine Matrix.ext fun i j => ?_
  cases d <;>
  · simp only [Matrix.map_apply, MA, map_add, XiS, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      xiPt, Equiv.apply_symm_apply, MvPolynomial.algebraMap_eq]
    exact add_sub_cancel _ _

theorem ZA_map_XiS (d : Dir) : (ZA (μ := μ) (lam := lam) d).map (XiS ι) = (match d with
    | .x => Xmod (uY k)
    | .y => Ymod (uY k)) := by
  rw [ZA, ← AlgHom.coe_toRingHom, chartMat_map]
  have h : (XiS ι : MvPolynomial (AC μ lam k) ℂ →+* MvPolynomial (YC k) ℂ) ∘
      (fun v => MvPolynomial.X (Sum.inr v)) = chartPt (Xmod (uY k)) (Ymod (uY k)) := by
    funext v
    simp [XiS, xiPt]
  rw [h, chartMat_chartPt (isChartShape_model _)]
  cases d <;> rfl

/- Proof (source). `hook_model_algebraic.tex`, Step 16: "Let $y=(a_p,A,B,b_p;e,p)$. By
\eqref{eq:kz}, $\kappa(\zeta(u(y)))=u(y)$, whose first four coordinates are $e$, $p$,
$(-1)^sa_p$, $(-1)^{s-1}b_p$. So $\Theta(\Xi(y))=\big(a_p,\ A+p(B+e)-p(B+e),\ (B+e)-e,\
b_p;\ e,p\big)=y$." In the Lean proof the identity is one of algebra maps on the polynomial ring of
`𝔸_Y`: `Ξ^*` applied to the coordinates of `Θ` gives `thetaPt` of the images, by `thetaPt_map`,
`kap_map` and `kap_model`. -/
/-- **Step 16**: `Θ ∘ Ξ = id` as polynomial maps. -/
theorem XiS_ThS (v : YC k) : XiS ι (ThS ι (MvPolynomial.X v)) = MvPolynomial.X v := by
  have h := thetaPt_map (XiS ι : MvPolynomial (AC μ lam k) ℂ →+* MvPolynomial (YC k) ℂ)
    (MA ι .x) (MA ι .y) (kap (ZA (μ := μ) (lam := lam) .x) (ZA .y))
  simp only [AlgHom.coe_toRingHom] at h
  rw [MA_map_XiS, MA_map_XiS] at h
  rw [← AlgHom.coe_toRingHom, kap_map] at h
  simp only [AlgHom.coe_toRingHom] at h
  rw [ZA_map_XiS, ZA_map_XiS, kap_model] at h
  rw [ThS, MvPolynomial.aeval_X]
  have h2 := congrFun h v
  simp only [Function.comp_apply] at h2
  rw [h2]
  rcases v with (_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) | j
  · show (-1) ^ (k + 2) * ((-1) ^ (k + 2) * _) = _
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
  · show (AgY k + _ - _) i j = _
    rw [add_sub_cancel_right]
    rfl
  · show (BgY k + _ - _) j i = _
    rw [add_sub_cancel_right]
    rfl
  · show (-1) ^ (k + 1) * ((-1) ^ (k + 1) * _) = _
    rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
  · simp only [thetaPt]
    split_ifs with hj
    · show MvPolynomial.X (Sum.inr (eIdx k)) = _
      congr 2
      exact Fin.ext hj.symm
    · show MvPolynomial.X (Sum.inr (pIdx _)) = _
      congr 2
      exact Fin.ext (by simp only [pIdx]; omega)

/-! ## Conjugation -/

section Conj

variable {S : Type*} [CommRing S] {s : ℕ}

/-- For `H' = H⁻¹` (`H H' = 1` and `H' H = 1`), `adj(H M H') = H adj(M) H'`. -/
theorem adjugate_conj (H H' M : Matrix (Fin s) (Fin s) S) (h1 : H * H' = 1) (h2 : H' * H = 1) :
    (H * M * H').adjugate = H * M.adjugate * H' := by
  have hH : H.adjugate = H.det • H' := by
    calc H.adjugate = H.adjugate * (H * H') := by rw [h1, Matrix.mul_one]
      _ = H.det • H' := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hH' : H'.adjugate = H'.det • H := by
    calc H'.adjugate = H'.adjugate * (H' * H) := by rw [h2, Matrix.mul_one]
      _ = H'.det • H := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hd : H'.det * H.det = 1 := by rw [← Matrix.det_mul, h2, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hH, hH']
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [mul_comm, hd, one_smul]

/-- If `H H' = 1`, then `det(H M H') = det M`. -/
theorem det_conj (H H' M : Matrix (Fin s) (Fin s) S) (h1 : H * H' = 1) :
    (H * M * H').det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (H.det), mul_assoc, ← Matrix.det_mul, h1,
    Matrix.det_one, mul_one]

/-- If `H' H = 1`, then `tr(H M H') = tr M`. -/
theorem trace_conj (H H' M : Matrix (Fin s) (Fin s) S) (h2 : H' * H = 1) :
    (H * M * H').trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem charpoly_conj (H H' M : Matrix (Fin s) (Fin s) S) (h1 : H * H' = 1) :
    (H * M * H').charpoly = M.charpoly := by
  have e : Matrix.charmatrix (H * M * H') =
      H.map Polynomial.C * Matrix.charmatrix M * H'.map Polynomial.C := by
    have hC : H.map Polynomial.C * H'.map Polynomial.C = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hs : H.map Polynomial.C * Matrix.scalar (Fin s) (X : S[X]) =
        Matrix.scalar (Fin s) (X : S[X]) * H.map Polynomial.C :=
      (Matrix.scalar_commute (X : S[X]) (fun r => Commute.all X r) (H.map Polynomial.C)).eq.symm
    simp only [Matrix.charmatrix, Matrix.mul_sub, Matrix.sub_mul]
    rw [hs, Matrix.mul_assoc (Matrix.scalar (Fin s) (X : S[X])), hC, Matrix.mul_one]
    congr 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
  rw [Matrix.charpoly, Matrix.charpoly, e, det_conj _ _ _ (by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)])]

end Conj

/-! ## Lemma 4.3 -/

/-- The chart matrices of the point `z ∘ Sum.inr`. -/
abbrev ZF (z : AC μ lam k → ℂ) (d : Dir) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  chartMat (z ∘ Sum.inr) d

/-- The tuple `κ(z)`. -/
abbrev kapAt (z : AC μ lam k → ℂ) : PVar k → ℂ := kap (ZF z .x) (ZF z .y)

theorem chartMat_comm_of_mem {z : AC μ lam k → ℂ} (hz : z ∈ Window.Aset μ (hook21 k) lam) :
    ZF z .x * ZF z .y = ZF z .y * ZF z .x := by
  have h : IsChartPoint (hook21 k) (z ∘ Sum.inr) := hz.2.2.1
  unfold IsChartPoint at h
  rw [ZF, ZF, chartMat, chartMat, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

/- Proof (source). `hook_model_algebraic.tex`, Lemma 4.3 (`lem:atA`) and Step 13: "By
Lemma~\ref{lem:Unu}, $u\in P$ and $z=\zeta(u)$. By \eqref{eq:zeta}, $Xh=h\,(\sQ+p(\sY))$ and
$Yh=h\,\sY$ at $u$, hence $p(Y)h=h\,p(\sY)$ and \eqref{eq:AB}." Here $g$ is the matrix of
Lemma 4.1 (`exists_conj_of_mem_Aset`), $h = g\,\sU^{-1}$, and the Lean statement gives $h$ and
$h^{-1}$ and the two conjugations (4.2) of the note, with the boxes and the cells numbered by
`Fin (k + 2)`. -/
/-- **Lemma 4.3**: if `λ/μ` has `k + 2` boxes, then at a point `z` of `𝒜°_T`, with `u = κ(z)`,
`δ(u) = 0`, `z` is the chart point of `u`, and `X - p(Y) = h 𝖰 h⁻¹`, `Y - e = h (𝖸 - e) h⁻¹`. -/
theorem conj_of_mem_Aset (hsize : Fintype.card (Window.Skew μ lam) = k + 2)
    {z : AC μ lam k → ℂ} (hz : z ∈ Window.Aset μ (hook21 k) lam) :
    ∃ H H' : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ, H * H' = 1 ∧ H' * H = 1 ∧
      matF ι z .x - aeval (matF ι z .y) (pP (kapAt z)) = H * Qm (kapAt z) * H' ∧
      matF ι z .y - kapAt z .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) =
        H * (Ym (kapAt z) - kapAt z .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) * H' ∧
      dlt (kapAt z) = 0 ∧ ZF z .x = Xmod (kapAt z) ∧ ZF z .y = Ymod (kapAt z) := by
  set u := kapAt z with hu
  obtain ⟨hδ, hZy0, hZx0⟩ := kap_chart (isChartShape_chartMat (z ∘ Sum.inr)) (chartMat_comm_of_mem hz)
  have hZy : ZF z .y = Ymod u := hZy0
  have hZx : ZF z .x = Xmod u := hZx0
  obtain ⟨P, Q, hPQ, hQP, hX, hY⟩ :=
    exists_conj_of_mem_Aset z hz (by rw [hsize, card_cell_hook21])
  set G := P.submatrix ι.symm (cellEquiv k).symm with hG
  set G' := Q.submatrix (cellEquiv k).symm ι.symm with hG'
  have hGG : G * G' = 1 := by
    rw [hG, hG', Matrix.submatrix_mul_equiv, hPQ, Matrix.submatrix_one_equiv]
  have hGG' : G' * G = 1 := by
    rw [hG, hG', Matrix.submatrix_mul_equiv, hQP, Matrix.submatrix_one_equiv]
  have hXG : matF ι z .x * G = G * ZF z .x := by
    rw [matF, hG, ZF, chartMat, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hX]
  have hYG : matF ι z .y * G = G * ZF z .y := by
    rw [matF, hG, ZF, chartMat, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hY]
  have hUU := Uinv_mul_Um u
  have hUU' := Um_mul_Uinv u
  set H := G * Uinv u with hH
  set H' := Um u * G' with hH'
  have h1 : H * H' = 1 := by
    rw [hH, hH', Matrix.mul_assoc, ← Matrix.mul_assoc (Uinv u), hUU, Matrix.one_mul, hGG]
  have h2 : H' * H = 1 := by
    rw [hH, hH', Matrix.mul_assoc, ← Matrix.mul_assoc G', hGG', Matrix.one_mul, hUU']
  have hYz : matF ι z .y = H * Ym u * H' := by
    have : matF ι z .y = G * ZF z .y * G' := by
      rw [← hYG, Matrix.mul_assoc, hGG, Matrix.mul_one]
    rw [this, hZy, Ymod, hH, hH']
    simp only [Matrix.mul_assoc]
  have hXz : matF ι z .x = H * (Qm u + aeval (Ym u) (pP u)) * H' := by
    have : matF ι z .x = G * ZF z .x * G' := by
      rw [← hXG, Matrix.mul_assoc, hGG, Matrix.mul_one]
    rw [this, hZx, Xmod, hH, hH']
    simp only [Matrix.mul_assoc]
  refine ⟨H, H', h1, h2, ?_, ?_, hδ, hZx, hZy⟩
  · rw [hXz, hYz, aeval_conj _ _ _ h1 h2, Matrix.mul_add, Matrix.add_mul, add_sub_cancel_right]
  · rw [hYz, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

/-! ## Step 17 -/

theorem divX_X_mul_sub_C {S : Type*} [CommRing S] (q : S[X]) (c : S) : (X * q - C c).divX = q := by
  ext n
  rw [coeff_divX, coeff_sub, coeff_X_mul, coeff_C, if_neg (Nat.succ_ne_zero n), sub_zero]

/- Proof (source). `hook_model_algebraic.tex`, Step 17: "Let $\mathsf x=(X,Y,z)$ and $u,A,B$ as in
Lemma~\ref{lem:atA}, so $\Theta(\mathsf x)=((-1)^sa,A,B,(-1)^{s-1}b;e,p)$. By \eqref{eq:atA},
$\tr A=t$ and $\chi^{(1)}(w)=\psi(w+e)$ for $\chi(w)=\det(w-B)$, so $\psi_B=\psi$. Hence
$u(\Theta(\mathsf x))=u$, and $\Xi(\Theta(\mathsf x))=(A+p(Y),\,B+e,\,\zeta(u))=(X,Y,z)$, by
$z=\zeta(u)$." In the Lean proof $\tr A = t$ is `trace_conj` and `trace_Qm`, and
$\chi_B = \chi_{\sY - e}$ is `charpoly_conj` and `charpoly_Ym_sub`. -/
/-- **Step 17**: if `λ/μ` has `k + 2` boxes, then `Ξ(Θ(z)) = z` for every `z ∈ 𝒜°_T`. -/
theorem xiAt_thetaAt (hsize : Fintype.card (Window.Skew μ lam) = k + 2)
    {z : AC μ lam k → ℂ} (hz : z ∈ Window.Aset μ (hook21 k) lam) :
    xiAt ι (thetaAt ι z) = z := by
  obtain ⟨H, H', h1, h2, hA, hB, hδ, hZx, hZy⟩ := conj_of_mem_Aset ι hsize hz
  set u := kapAt z with hu
  have hmA : matAy (thetaAt ι z) = matF ι z .x - aeval (matF ι z .y) (pP u) := by
    ext i j
    rfl
  have hmB : matBy (thetaAt ι z) = matF ι z .y - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
    ext i j
    rfl
  have huAt : uAt (thetaAt ι z) = u := by
    funext v
    rcases v with _ | j | _ | _ | _ | i
    · show thetaAt ι z (.inr (eIdx k)) = u .e
      simp [thetaAt, thetaPt, eIdx, hu]
    · show thetaAt ι z (.inr (pIdx j)) = u (.p j)
      simp only [thetaAt, thetaPt, pIdx, Nat.add_one_ne_zero, dif_neg, not_false_eq_true,
        Nat.add_sub_cancel, Fin.eta, hu]
    · show (-1) ^ (k + 2) * ((-1) ^ (k + 2) * _) = _
      rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    · show (-1) ^ (k + 1) * ((-1) ^ (k + 1) * _) = _
      rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    · show (matAy (thetaAt ι z)).trace = _
      rw [hmA, hA, trace_conj _ _ _ h2, trace_Qm]
    · show (psiB (matBy (thetaAt ι z)) _).coeff i = _
      have he : thetaAt ι z (.inr (eIdx k)) = u .e := by simp [thetaAt, thetaPt, eIdx, hu]
      rw [he, hmB, hB, psiB, charpoly_conj _ _ _ h1, charpoly_Ym_sub, divX_X_mul_sub_C,
        comp_assoc]
      simp only [add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
      exact coeff_ψP_lt u i i.isLt
  funext v
  rw [xiAt, huAt, hmA, hmB]
  rcases v with ⟨d, k', l'⟩ | v
  · cases d
    · show (matF ι z .x - aeval (matF ι z .y) (pP u) +
          aeval (matF ι z .y - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) +
            u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (pP u)) (ι k') (ι l') -
          algebraMap ℂ ℂ (Window.skewMat μ lam .x k' l') = z (.inl (.x, k', l'))
      rw [sub_add_cancel, sub_add_cancel]
      simp [matF, Window.matAt]
    · show (matF ι z .y - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) +
          u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (ι k') (ι l') -
          algebraMap ℂ ℂ (Window.skewMat μ lam .y k' l') = z (.inl (.y, k', l'))
      rw [sub_add_cancel]
      simp [matF, Window.matAt]
  · show chartPt (Xmod u) (Ymod u) v = z (.inr v)
    rw [← hZx, ← hZy, ZF, ZF, chartPt_chartMat]
    rfl

end

end Hook

end KTT

end UnionCorr
