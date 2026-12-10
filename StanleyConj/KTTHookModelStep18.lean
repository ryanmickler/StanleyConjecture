import StanleyConj.KTTHookModelBase

/-!
# `KTT.HookModel`: `f ∘ Θ` vanishes on `𝒜°_T` for `f` in the ideal of `Y_s` (Step 18)

Proves that `f ∘ Θ` vanishes on `𝒜°_T` for every polynomial `f` in the ideal of
`Y_s × ℂ^{s-1}`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Step 18.

* `eval_eq_zero_of_curve`: a polynomial that vanishes along a polynomial curve outside a finite
  set of parameters vanishes at every point of the curve (a polynomial in one variable over `ℂ`
  with infinitely many zeros is `0`).
* `yOf H H' u`: the point `((-1)^s a, H 𝖰 H', H (𝖸 - e) H', (-1)^{s-1} b)`; `yOf_mem_Yset`: for
  `H' = H⁻¹` it lies in the set `Y°_s` of the points with `b_p ≠ 0` when `δ(u) = 0` and `b ≠ 0`
  (by `eq:adj`).
* `ThS_mem_Aideal` (Step 18): `f ∘ Θ` lies in the ideal of `𝒜°_T` for `f` in the ideal of
  `Y_s × ℂ^{s-1}`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {k : ℕ}

/-! ## Polynomials along a curve -/

theorem eval_curve {σ : Type*} (γ : σ → ℂ[X]) (f : MvPolynomial σ ℂ) (τ : ℂ) :
    (MvPolynomial.aeval γ f).eval τ = MvPolynomial.eval (fun v => (γ v).eval τ) f := by
  have h : (Polynomial.evalRingHom τ).comp
      (MvPolynomial.aeval γ : MvPolynomial σ ℂ →ₐ[ℂ] ℂ[X]).toRingHom =
      MvPolynomial.eval (fun v => (γ v).eval τ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro v
      simp
  exact RingHom.congr_fun h f

/-- A polynomial that vanishes at the points of a polynomial curve with parameters outside a finite
set vanishes at all its points. -/
theorem eval_eq_zero_of_curve {σ : Type*} (γ : σ → ℂ[X]) (f : MvPolynomial σ ℂ) {S : Set ℂ}
    (hS : S.Finite) (h : ∀ τ, τ ∉ S → MvPolynomial.eval (fun v => (γ v).eval τ) f = 0) (τ₀ : ℂ) :
    MvPolynomial.eval (fun v => (γ v).eval τ₀) f = 0 := by
  have h0 : MvPolynomial.aeval γ f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun τ hτ => ?_) hS.infinite_compl
    rw [Set.mem_setOf_eq, IsRoot.def, eval_curve]
    exact h τ hτ
  rw [← eval_curve, h0, eval_zero]

/-! ## The points `yOf` -/

section YOf

variable {S : Type*} [CommRing S]

/-- The point `((-1)^s a, H 𝖰 H', H (𝖸 - e) H', (-1)^{s-1} b)` of `V'_s ⊕ ℂ`, for two matrices
`H`, `H'` (used with `H' = H⁻¹`). -/
def yOf (H H' : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (u : PVar k → S) : YCoord (k + 2) → S
  | .ap => (-1) ^ (k + 2) * u .a
  | .c (.A i j) => (H * Qm u * H') i j
  | .c (.B j i) => (H * (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S)) * H') j i
  | .c .Bp => (-1) ^ (k + 1) * u .b

theorem yOf_map {S' : Type*} [CommRing S'] (f : S →+* S') (H H' : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (u : PVar k → S) : f ∘ yOf H H' u = yOf (H.map f) (H'.map f) (f ∘ u) := by
  funext v
  rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · simp [yOf]
  · show f ((H * Qm u * H') i j) = (H.map f * Qm (f ∘ u) * H'.map f) i j
    rw [← Qm_map, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  · show f ((H * (Ym u - u .e • 1) * H') j i) =
      (H.map f * (Ym (f ∘ u) - (f ∘ u) .e • 1) * H'.map f) j i
    rw [← Ym_sub_map, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  · simp [yOf]

end YOf

/- Proof (source). `hook_model_algebraic.tex`, Step 18, (5.3) (label `eq:bne0`): "if $b\ne0$, the
first four coordinates of $\Theta(\mathsf x)$ are a point of $Y^\circ_s$: with $b_p=(-1)^{s-1}b$ and
$a_p=(-1)^sa$, \eqref{eq:atA} says $b_pA=\adj(B)$ and $a_pb_p^2=-\det B$." The Lean proof uses
`eq:adj` at $u$ (`adjugate_Ym_sub`, `det_Ym_sub`) and the conjugation by $h$ (`adjugate_conj`,
`det_conj`). -/
/-- For `H' = H⁻¹` (`H H' = 1` and `H' H = 1`) and a tuple with `δ(u) = 0` and `b ≠ 0`, the point
`yOf H H' u` lies in `Y°_s`. -/
theorem yOf_mem_Yset (H H' : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (h1 : H * H' = 1)
    (h2 : H' * H = 1) (u : PVar k → ℂ) (hδ : dlt u = 0) (hb : u .b ≠ 0) :
    yOf H H' u ∈ Yset (k + 2) := by
  set M := Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) with hM
  have hMat : matBY (yOf H H' u) = H * M * H' := by
    ext j i
    rfl
  have hsq : ((-1 : ℂ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := neg_one_pow_mul_self _
  have hadjM : M.adjugate = ((-1 : ℂ) ^ (k + 1) * u .b) • Qm u := by
    have h := adjugate_Ym_sub u
    rw [hδ, zero_smul, add_zero] at h
    have h' := congrArg (fun N => ((-1 : ℂ) ^ (k + 1)) • N) h
    simp only [smul_smul, hsq, one_smul] at h'
    rw [hM, h', mul_comm]
  have hbp : (-1 : ℂ) ^ (k + 1) * u .b ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hb
  refine ⟨hbp, fun i j => ?_, ?_⟩
  · show (H * Qm u * H') i j = _
    rw [hMat, adjugate_conj _ _ _ h1 h2, hadjM, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul]
    show _ = (-1 : ℂ) ^ (k + 1) * u .b * (H * Qm u * H') i j / ((-1) ^ (k + 1) * u .b)
    rw [mul_div_cancel_left₀ _ hbp]
  · show (-1 : ℂ) ^ (k + 2) * u .a = _
    rw [hMat, det_conj _ _ _ h1, hM, det_Ym_sub]
    show _ = -((-1) ^ (k + 3) * (u .a * u .b ^ 2)) / ((-1) ^ (k + 1) * u .b) ^ 2
    have e1 : ((-1 : ℂ) ^ (k + 1) * u .b) ^ 2 = u .b ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
    have e2 : (-1 : ℂ) ^ (k + 3) = -(-1) ^ (k + 2) := by rw [pow_succ]; ring
    rw [e1, e2]
    field_simp

/-! ## Step 18 -/

variable {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/-- The tuple `u_τ` of the note's (5.4), as polynomials in `τ`: `b ↦ b + τ`, `ψ_0 ↦ ψ_0 + τ t`. -/
def uCurve (u : PVar k → ℂ) : PVar k → ℂ[X] := fun w =>
  C (u w) + (if w = .b then X else 0) + (if w = .ψ 0 then C (u .t) * X else 0)

theorem uCurve_eval (u : PVar k → ℂ) (τ : ℂ) (w : PVar k) :
    (uCurve u w).eval τ = u w + (if w = .b then τ else 0) + (if w = .ψ 0 then u .t * τ else 0) := by
  simp only [uCurve, eval_add, eval_C]
  split_ifs <;> simp

theorem dlt_uCurve (u : PVar k → ℂ) (τ : ℂ) :
    dlt (fun w => (uCurve u w).eval τ) = dlt u := by
  have hψ : ψP (fun w => (uCurve u w).eval τ) = ψP u + C (u .t * τ) := by
    rw [ψP, ψP, add_assoc]
    congr 1
    simp only [uCurve_eval, reduceCtorEq, if_false, add_zero, PVar.ψ.injEq]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, add_zero, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, C_add]
    ring
  rw [dlt, dlt, hψ, eval_add, eval_C]
  simp only [uCurve_eval, reduceCtorEq, if_false, add_zero, if_true]
  ring

/- Proof (source). `hook_model_algebraic.tex`, Step 18: "for $\tau\in\CC$ let
$u_\tau:=(e,\,p,\,a,\,b+\tau,\,t,\,\psi+\tau t)$ [...] Then
$\delta(u_\tau)=\psi(e)+\tau t-(b+\tau)t=\delta(u)=0$ [...] By \eqref{eq:bne0} for
$\mathsf x_\tau$, $f(\Theta(\mathsf x_\tau))=0$ for every $\tau\ne-b$. The coordinates of
$\mathsf x_\tau$ are polynomials in $\tau$, so $\tau\mapsto f(\Theta(\mathsf x_\tau))$ is a
polynomial with infinitely many zeros; it is $0$, and its value at $\tau=0$ is
$f(\Theta(\mathsf x))$." The Lean proof does not form the points $\mathsf x_\tau$ of $\cA^\circ_T$:
it uses the curve $\tau \mapsto ((-1)^sa,\ h\sQ(u_\tau)h^{-1},\ h(\sY(u_\tau)-e)h^{-1},\
(-1)^{s-1}(b+\tau))$ in $V'_s\oplus\CC$ directly (`yOf`), whose points with $b + \tau \ne 0$ lie in
$Y^\circ_s$ by `yOf_mem_Yset`, and whose point at $\tau = 0$ is the first four coordinates of
$\Theta(\mathsf x)$ by Lemma 4.3. -/
/-- **Step 18**: if `λ/μ` has `k + 2` boxes, then `f ∘ Θ` vanishes at every point `z` of `𝒜°_T`
(`Aset`) for `f` in the ideal of `Y_s`. -/
theorem eval_thetaAt_eq_zero (hsize : Fintype.card (Window.Skew μ lam) = k + 2)
    {z : AC μ lam k → ℂ} (hz : z ∈ Window.Aset μ (hook21 k) lam) (f : MvPolynomial (YCoord (k + 2)) ℂ)
    (hf : f ∈ Yideal (k + 2)) : MvPolynomial.eval (thetaAt ι z ∘ Sum.inl) f = 0 := by
  obtain ⟨H, H', h1, h2, hA, hB, hδ, -, -⟩ := conj_of_mem_Aset ι hsize hz
  set u := kapAt z with hu
  have hpt : thetaAt ι z ∘ Sum.inl = yOf H H' u := by
    funext v
    rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
    · rfl
    · show (matF ι z .x - aeval (matF ι z .y) (pP u)) i j = _
      rw [hA]
      rfl
    · show (matF ι z .y - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) j i = _
      rw [hB]
      rfl
    · rfl
  -- the curve
  set γ := yOf (H.map C) (H'.map C) (uCurve u) with hγ
  have hγτ : ∀ τ : ℂ, (fun v => (γ v).eval τ) = yOf H H' (fun w => (uCurve u w).eval τ) := by
    intro τ
    have h := yOf_map (Polynomial.evalRingHom τ) (H.map C) (H'.map C) (uCurve u)
    have hH : ∀ N : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ,
        (N.map C).map (Polynomial.evalRingHom τ) = N := fun N => by
      ext i j
      simp
    rw [hH, hH] at h
    exact h
  have hu0 : (fun w => (uCurve u w).eval 0) = u := by
    funext w
    rw [uCurve_eval]
    simp
  rw [hpt, ← hu0, ← hγτ]
  refine eval_eq_zero_of_curve γ f (Set.finite_singleton (-u .b)) (fun τ hτ => ?_) 0
  rw [hγτ]
  refine (MvPolynomial.mem_vanishingIdeal_iff.1 hf) _
    (yOf_mem_Yset H H' h1 h2 _ (by rw [dlt_uCurve]; exact hδ) ?_)
  rw [uCurve_eval]
  simp only [if_true, reduceCtorEq, if_false, add_zero]
  intro h0
  exact hτ (by rw [Set.mem_singleton_iff]; linear_combination h0)

/-- **Step 18, ideal form**: if `λ/μ` has `k + 2` boxes, then `f ↦ f ∘ Θ` maps the ideal of
`Y_s × ℂ^{s-1}` into the ideal of `𝒜°_T`. -/
theorem ThS_mem_Aideal (hsize : Fintype.card (Window.Skew μ lam) = k + 2)
    (f : MvPolynomial (YC k) ℂ) (hf : f ∈ YLideal (k + 2) (k + 2 - 1)) :
    ThS ι f ∈ Window.Aideal μ (hook21 k) lam := by
  have hle : YLideal (k + 2) (k + 2 - 1) ≤
      (Window.Aideal μ (hook21 k) lam).comap (ThS ι : MvPolynomial (YC k) ℂ →+* _) := by
    rw [YLideal, Ideal.map_le_iff_le_comap]
    intro g hg
    rw [Ideal.mem_comap, Ideal.mem_comap, Window.Aideal, MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    rw [RingHom.coe_coe, MvPolynomial.aeval_eq_eval, eval_ThS, MvPolynomial.eval_rename]
    exact eval_thetaAt_eq_zero ι hsize hz g hg
  exact hle hf

end

end Hook

end KTT

end UnionCorr
