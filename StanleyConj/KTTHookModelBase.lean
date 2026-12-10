import StanleyConj.KTTHookModelSteps

/-!
# `KTT.HookModel`: the base points (Step 20)

Proves that the maps `Θ` and `Ξ` send the base point `a_T` to `y_T` and `y_T` to `a_T`:
`Θ(a_T) = y_T` and `Ξ(y_T) = a_T`. In the coordinates centred at `a_T` the point `a_T` is
`0`. Here `Θ` and `Ξ` are the maps of Step 15 (`thetaAt`, `xiAt`, `KTTHookModelPoints.lean`), `κ`
is the map of Step 4 (`kap`, `KTTHookModelChart.lean`), `a_T` is the base point, the origin of
the coordinates `AC μ λ k` of `𝔸_A`, which are centred at `a_T`, and `y_T` is the point
`(0, X_T, Y_T, 0; 0, 0)` (`yPt`), with `X_T`, `Y_T` the matrices of multiplication by `x`, `y`
on the boxes of `λ/μ`.

* `kap_chartMat_zero`: `κ(0) = 0` (the tuple of the monomial ideal `I_ν`).
* `thetaAt_zero`: `Θ(a_T) = y_T`.
* `charpoly_skewMat_y`: `Y_T` is nilpotent, so its characteristic polynomial is `w^s` (the note
  orders the boxes by rows to make `Y_T` strictly triangular; the Lean proof uses that a nonzero
  entry of `Y_T^n` joins two boxes whose rows differ by `n`).
* `xiAt_yPt`: `Ξ(y_T) = a_T`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Step 20.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {k : ℕ} {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/-! ## `κ(0) = 0` -/

theorem chartMat_zero_free {S : Type*} [CommRing S] (d : Dir) (r j : Fin (k + 2))
    (h : step d ((cellEquiv k).symm j).1 ∉ (hook21 k).cells) :
    chartMat (0 : ChartVar (hook21 k) → S) d r j = 0 := by
  rw [chartMat, Matrix.submatrix_apply, mulMat, dif_pos h]
  rfl

theorem step_last_not_mem (d : Dir) :
    step d ((cellEquiv k).symm (Fin.last (k + 1))).1 ∉ (hook21 k).cells := by
  rw [step_mem_iff]
  simp only [Fin.val_last]
  omega

theorem step_k_not_mem :
    step .y ((cellEquiv k).symm (Fin.last k).castSucc).1 ∉ (hook21 k).cells := by
  rw [step_mem_iff]
  simp

/-- `κ(0) = 0`: the tuple of the monomial ideal. -/
theorem kap_chartMat_zero :
    kap (chartMat (0 : ChartVar (hook21 k) → ℂ) .x) (chartMat 0 .y) = 0 := by
  set Zx := chartMat (0 : ChartVar (hook21 k) → ℂ) .x
  set Zy := chartMat (0 : ChartVar (hook21 k) → ℂ) .y
  have hE : kE Zy = 0 := chartMat_zero_free _ _ _ (step_last_not_mem _)
  have hR : kR Zy = 0 := by
    rw [kR]
    have : (fun r => Zy r (Fin.last (k + 1))) = 0 :=
      funext fun r => chartMat_zero_free _ _ _ (step_last_not_mem _)
    rw [this]
    simp [ofV]
  have hp : kp Zy = 0 := by
    rw [kp, hR]
    have h := dd_C (kE Zy) (0 : ℂ)
    rwa [C_0] at h
  have hB : kB Zy = 0 := chartMat_zero_free _ _ _ step_k_not_mem
  have hQ : kQ Zx Zy = Zx := by rw [kQ, hp, map_zero, sub_zero]
  have hQ2 : kQ2 Zx Zy = 0 := by
    rw [kQ2, hQ, ← Matrix.mulVec_mulVec, (isChartShape_chartMat _).mulVec_x]
    funext r
    rw [mulVec_toV_zero_one]
    exact chartMat_zero_free _ _ _ (step_last_not_mem _)
  funext v
  rcases v with _ | j | _ | _ | _ | i
  · exact hE
  · show (kp Zy).coeff j = 0
    rw [hp, coeff_zero]
  · show kQ2 Zx Zy _ = 0
    rw [hQ2]
    rfl
  · exact hB
  · show kQ2 Zx Zy _ = 0
    rw [hQ2]
    rfl
  · show -Zy i.castSucc (Fin.last k).castSucc - kB Zy * (kp Zy).coeff i = 0
    have hz : Zy i.castSucc (Fin.last k).castSucc = 0 := chartMat_zero_free _ _ _ step_k_not_mem
    rw [hz, hB, zero_mul, neg_zero, sub_zero]

theorem pP_zero {R : Type*} [CommRing R] : pP (0 : PVar k → R) = 0 := by
  simp [pP]

theorem ψP_zero {R : Type*} [CommRing R] : ψP (0 : PVar k → R) = X ^ (k + 1) := by
  simp [ψP]

/- Proof (source). `hook_model_algebraic.tex`, Step 20: "$X_\nu(0)\be_0=\be_x$ and the other columns
of $X_\nu(0)$ are $0$; $Y_\nu(0)\be_i=\be_{i+1}$ for $i\le s-3$ and its other columns are $0$. So in
$\kappa(0)$: $e=0$, $r=0$, $p=0$, $b=0$, $\psi_i=0$, $Q(0)=X_\nu(0)$, $Q(0)^2\be_0=X_\nu(0)\be_x=0$,
$t=a=0$: $\kappa(0)=0$, and $\Theta(X_T,Y_T,0)=(0,X_T,Y_T,0;0,0)$." -/
/-- **Step 20, first part**: `Θ(a_T) = y_T`. -/
theorem thetaAt_zero : thetaAt ι (0 : AC μ lam k → ℂ) = yPt μ lam ι := by
  have hk : kap (chartMat ((0 : AC μ lam k → ℂ) ∘ Sum.inr) .x)
      (chartMat ((0 : AC μ lam k → ℂ) ∘ Sum.inr) .y) = 0 := kap_chartMat_zero
  funext v
  rw [thetaAt, hk]
  rcases v with (_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) | j
  · simp [thetaPt, yPt, yPtY]
  · simp [thetaPt, yPt, yPtY, pP_zero, matF, Window.matAt]
  · simp [thetaPt, yPt, yPtY, matF, Window.matAt]
  · simp [thetaPt, yPt, yPtY]
  · simp only [thetaPt, yPt, Sum.elim_inr, Pi.zero_apply]
    split_ifs <;> rfl

/-! ## `Y_T` is nilpotent -/

theorem skewMat_y_pow_ne_zero (n : ℕ) (a b : Window.Skew μ lam)
    (h : (Window.skewMat μ lam .y ^ n) a b ≠ 0) : a.1.1 = b.1.1 + n := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    split_ifs at h with hab
    · rw [hab, add_zero]
    · exact absurd rfl h
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at h
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hc
    have e1 := ih a c h1
    rw [Window.skewMat] at h2
    split_ifs at h2 with hcb
    · have e2 : c.1.1 = b.1.1 + 1 := by rw [hcb]; rfl
      omega
    · exact absurd rfl h2

theorem isNilpotent_skewMat_y : IsNilpotent (Window.skewMat μ lam .y) := by
  refine ⟨(Finset.univ.sup fun a : Window.Skew μ lam => a.1.1) + 1, ?_⟩
  ext a b
  by_contra h
  have e := skewMat_y_pow_ne_zero _ a b h
  have hle : a.1.1 ≤ Finset.univ.sup fun a : Window.Skew μ lam => a.1.1 :=
    Finset.le_sup (f := fun a : Window.Skew μ lam => a.1.1) (Finset.mem_univ a)
  omega

/-- The matrix `Y_T` of multiplication by `y` on the boxes of `λ/μ` has characteristic polynomial
`w^s`, with `s` the number of boxes. -/
theorem charpoly_skewMat_y :
    (Window.skewMat μ lam .y).charpoly = X ^ Fintype.card (Window.Skew μ lam) := by
  have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (isNilpotent_skewMat_y (μ := μ) (lam := lam))
  exact sub_eq_zero.1 h.eq_zero

/-! ## `Ξ(y_T) = a_T` -/

theorem Xmod_zero_mulVec {φ : ℂ[X]} (hφ : DegLe k φ) (c : ℂ) :
    (Xmod (0 : PVar k → ℂ)).mulVec (toV φ c) = toV 0 (φ.eval 0) := by
  have hU : (Um (0 : PVar k → ℂ)).mulVec (toV φ c) = toV φ c := by
    rw [Um_mulVec _ hφ, pP_zero, smul_zero, add_zero]
  rw [Xmod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU, pP_zero, map_zero, add_zero,
    Qm_mulVec _ hφ]
  simp only [Pi.zero_apply, mul_zero, zero_smul, map_zero, zero_mul, smul_zero, add_zero]
  rw [Uinv_mulVec _ degLe_zero, pP_zero, smul_zero, sub_zero]

theorem chartPt_model_zero : chartPt (Xmod (0 : PVar k → ℂ)) (Ymod 0) = 0 := by
  funext ⟨⟨d, b, c⟩, hv⟩
  have hc : c = (cellEquiv k).symm (cellEquiv k c) := ((cellEquiv k).symm_apply_apply c).symm
  set j := cellEquiv k c with hj
  rw [hc, step_mem_iff] at hv
  push_neg at hv
  have hjl := j.isLt
  cases d
  · show Xmod 0 (cellEquiv k b) j = 0
    have hj0 : (j : ℕ) ≠ 0 := hv.2 rfl
    rcases Nat.lt_or_ge (j : ℕ) (k + 1) with hjk | hjk
    · have h := mulVec_toV_X_pow (Xmod (0 : PVar k → ℂ)) hjk (cellEquiv k b)
      rw [Xmod_zero_mulVec (degLe_X_pow (by omega)), eval_pow, eval_X,
        zero_pow hj0] at h
      rw [show j = ⟨j, by omega⟩ from rfl, ← h]
      simp [toV_apply]
    · have hjl' : j = Fin.last (k + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hjl', ← mulVec_toV_zero_one (Xmod 0) (cellEquiv k b), Xmod_zero_mulVec degLe_zero]
      simp [toV_apply]
  · show Ymod 0 (cellEquiv k b) j = 0
    have hjk : k ≤ (j : ℕ) := hv.1 rfl
    rcases Nat.lt_or_ge (j : ℕ) (k + 1) with hjk' | hjk'
    · have hjk3 : (j : ℕ) = k := by omega
      have hjk2 : j = (Fin.last k).castSucc := Fin.ext (by rw [Fin.coe_castSucc, Fin.val_last, hjk3])
      rw [hjk2, Ymod_apply_k, ψP_zero, pP_zero]
      simp [toV_apply]
    · have hjl' : j = Fin.last (k + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hjl', Ymod_apply_last, pP_zero]
      simp [toV_apply]

/- Proof (source). `hook_model_algebraic.tex`, Step 20: "For the second: the diagonal entries of
$X_T$ are $0$, so $\tr X_T=0$; in an enumeration of $S$ by increasing row, $Y_T$ is strictly lower
triangular, so $\det(w-Y_T)=w^s$, $\chi^{(1)}=w^{s-1}$ and, with $e=0$, $\psi_{Y_T}=y^{s-1}$. So
$u(y_T)=0$. At $u=0$, \eqref{eq:model} gives $\sU=1$, [...] so $\zeta(0)=0$ and
$\Xi(y_T)=(X_T,Y_T,0)$." The Lean proof derives $\det(w - Y_T) = w^s$ from the nilpotency of $Y_T$
(`charpoly_skewMat_y`) instead of an ordering of the boxes, and computes the free entries of the
model matrices at $u = 0$ (`chartPt_model_zero`). -/
/-- **Step 20, second part**: `Ξ(y_T) = a_T` (the origin of the coordinates centred at `a_T`). -/
theorem xiAt_yPt (hsize : Fintype.card (Window.Skew μ lam) = k + 2) :
    xiAt ι (yPt μ lam ι) = 0 := by
  have hA : matAy (yPt μ lam ι) = (Window.skewMat μ lam .x).submatrix ι.symm ι.symm := rfl
  have hB : matBy (yPt μ lam ι) = (Window.skewMat μ lam .y).submatrix ι.symm ι.symm := rfl
  have hu : uAt (yPt μ lam ι) = 0 := by
    funext v
    rcases v with _ | j | _ | _ | _ | i
    · rfl
    · rfl
    · simp [uAt, uOf, yPt, yPtY]
    · simp [uAt, uOf, yPt, yPtY]
    · show (matAy (yPt μ lam ι)).trace = 0
      rw [hA, Matrix.trace]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.submatrix_apply, Window.skewMat, step]
      refine if_neg ?_
      intro h
      have := congrArg Prod.snd h
      simp at this
    · show (psiB (matBy (yPt μ lam ι)) (yPt μ lam ι (.inr (eIdx k)))).coeff i = 0
      have he : yPt μ lam ι (.inr (eIdx k)) = 0 := rfl
      have hc : (matBy (yPt μ lam ι)).charpoly = X ^ (k + 2) := by
        rw [hB, ← Matrix.reindex_apply, Matrix.charpoly_reindex, charpoly_skewMat_y, hsize]
      rw [he, psiB, hc, map_zero, sub_zero, comp_X]
      have : (X ^ (k + 2) : ℂ[X]).divX = X ^ (k + 1) := by
        ext n
        rw [coeff_divX, coeff_X_pow, coeff_X_pow]
        simp
      rw [this, coeff_X_pow, if_neg (by have := i.isLt; omega)]
  funext v
  rw [xiAt, hu]
  rcases v with ⟨d, k', l'⟩ | v
  · cases d
    · show (matAy (yPt μ lam ι) + aeval (matBy (yPt μ lam ι) + (0 : ℂ) • 1) (pP 0)) (ι k') (ι l') -
        algebraMap ℂ ℂ (Window.skewMat μ lam .x k' l') = 0
      rw [pP_zero, map_zero, add_zero, hA]
      simp
    · show (matBy (yPt μ lam ι) + (0 : ℂ) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (ι k') (ι l') -
        algebraMap ℂ ℂ (Window.skewMat μ lam .y k' l') = 0
      rw [zero_smul, add_zero, hB]
      simp
  · show chartPt (Xmod 0) (Ymod 0) v = 0
    rw [chartPt_model_zero]
    rfl

end

end Hook

end KTT

end UnionCorr
