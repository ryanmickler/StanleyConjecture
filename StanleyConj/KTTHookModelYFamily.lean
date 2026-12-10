import StanleyConj.KTTHookModelStep19

/-!
# `KTT.HookModel`: Step 19, the family `B_τ`

Defines the family `B_τ` of Step 19 through a point of `Y°_s × ℂ^{s-1}` and proves its properties.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Step 19: for a point `y = (a_p, A, B, b_p; e, p)` of
`Y°_s × ℂ^{s-1}`, the family `B_τ = (1 - τ) B + τ C` with
`y_τ = (-det(B_τ)/b_p², adj(B_τ)/b_p, B_τ, b_p; e, p)` and `D(τ)` a polynomial in `τ` with
`D(1) = 1`.

The Lean proof uses `C = C₀ - e` with `C₀` the matrix `e_j ↦ e_{j+1}` (`shiftM`), so that
`B_1 + e = C₀` and `D(τ) = D_{e_0}(B_τ + e)` has `D(1) = 1`; the note uses `C = C₀` and
`D(τ) = D_{e_0}(B_τ)`. The two determinants `D_v(B)` and `D_v(B + e)` are equal (note, end of
Step 14); the Lean proof uses only `D_v(B + e)`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {k : ℕ}

/-- The matrix `C₀` with `C₀ e_j = e_{j+1}` and `C₀ e_{k+1} = 0`. -/
def shiftM (k : ℕ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  Matrix.of fun r j => if (r : ℕ) = j + 1 then 1 else 0

theorem shiftM_pow_single : ∀ (j : ℕ) (hj : j < k + 2),
    ((shiftM k) ^ j).mulVec (Pi.single 0 1) = Pi.single (⟨j, hj⟩ : Fin (k + 2)) 1
  | 0, _ => by rw [pow_zero, Matrix.one_mulVec]; rfl
  | j + 1, hj => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftM_pow_single j (by omega)]
    ext r
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, shiftM, Matrix.of_apply, Pi.single_apply,
      Fin.ext_iff]

theorem krylov_shiftM : krylov (shiftM k) (Pi.single 0 1) = 1 := by
  ext r j
  rw [krylov, Matrix.of_apply, shiftM_pow_single j j.isLt, Matrix.one_apply, Pi.single_apply]

/-- The matrix with the columns `Y^j v`, over any commutative ring. -/
def krylovS {S : Type*} [CommRing S] (Y : Matrix (Fin (k + 2)) (Fin (k + 2)) S)
    (v : Fin (k + 2) → S) : Matrix (Fin (k + 2)) (Fin (k + 2)) S :=
  Matrix.of fun r j => ((Y ^ (j : ℕ)).mulVec v) r

theorem krylovS_map {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S')
    (Y : Matrix (Fin (k + 2)) (Fin (k + 2)) S) (v : Fin (k + 2) → S) :
    (krylovS Y v).map f = krylovS (Y.map f) (f ∘ v) := by
  ext r j
  simp only [krylovS, Matrix.map_apply, Matrix.of_apply, RingHom.map_mulVec]
  rw [show (Y ^ (j : ℕ)).map f = (Y.map f) ^ (j : ℕ) by
    rw [← RingHom.mapMatrix_apply, map_pow]
    rfl]

/-! ## The curve -/

/-- `B_τ = (1 - τ) B + τ (C₀ - e)`, as a matrix of polynomials in `τ`. -/
def Bcurve (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ[X] :=
  (1 - X : ℂ[X]) • B.map C + (X : ℂ[X]) • (shiftM k - e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)).map C

/-- `B_τ` at `τ`. -/
def Bat (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e τ : ℂ) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ :=
  (1 - τ) • B + τ • (shiftM k - e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ))

theorem Bcurve_map (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e τ : ℂ) :
    (Bcurve B e).map (Polynomial.evalRingHom τ) = Bat B e τ := by
  ext i j
  simp [Bcurve, Bat]

/-- The point `y_τ = (-det(B_τ)/b_p², adj(B_τ)/b_p, B_τ, b_p)` of `V'_s ⊕ ℂ`, as polynomials in `τ`. -/
def yCurve (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (bp e : ℂ) : YCoord (k + 2) → ℂ[X]
  | .ap => C (-(bp ^ 2)⁻¹) * (Bcurve B e).det
  | .c (.A i j) => C bp⁻¹ * (Bcurve B e).adjugate i j
  | .c (.B j i) => Bcurve B e j i
  | .c .Bp => C bp

/-- The point `y_τ` at `τ`. -/
def yAt (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (bp e τ : ℂ) : YCoord (k + 2) → ℂ
  | .ap => -(bp ^ 2)⁻¹ * (Bat B e τ).det
  | .c (.A i j) => bp⁻¹ * (Bat B e τ).adjugate i j
  | .c (.B j i) => Bat B e τ j i
  | .c .Bp => bp

theorem yCurve_eval (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (bp e τ : ℂ) :
    (fun v => (yCurve B bp e v).eval τ) = yAt B bp e τ := by
  have hdet : (Bcurve B e).det.eval τ = (Bat B e τ).det := by
    rw [← Bcurve_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have hadj : ∀ i j, ((Bcurve B e).adjugate i j).eval τ = (Bat B e τ).adjugate i j := by
    intro i j
    rw [← Bcurve_map, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
    rfl
  have hB : ∀ j i, (Bcurve B e j i).eval τ = Bat B e τ j i := by
    intro j i
    rw [← Bcurve_map]
    rfl
  funext v
  rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · simp only [yCurve, yAt, eval_mul, eval_C, hdet]
  · simp only [yCurve, yAt, eval_mul, eval_C, hadj]
  · exact hB j i
  · simp only [yCurve, yAt, eval_C]

theorem yAt_mem (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) {bp : ℂ} (hbp : bp ≠ 0) (e τ : ℂ) :
    yAt B bp e τ ∈ Yset (k + 2) := by
  have hB : matBY (yAt B bp e τ) = Bat B e τ := by
    ext j i
    rfl
  refine ⟨hbp, fun i j => ?_, ?_⟩
  · show bp⁻¹ * (Bat B e τ).adjugate i j = _
    rw [hB]
    show _ = _ / bp
    field_simp
  · show -(bp ^ 2)⁻¹ * (Bat B e τ).det = _
    rw [hB]
    show _ = _ / bp ^ 2
    field_simp

theorem yAt_zero {y : YCoord (k + 2) → ℂ} (hy : y ∈ Yset (k + 2)) (e : ℂ) :
    yAt (matBY y) (y (.c .Bp)) e 0 = y := by
  obtain ⟨hbp, hA, hap⟩ := hy
  have hB0 : Bat (matBY y) e 0 = matBY y := by simp [Bat]
  funext v
  rcases v with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · show -(y (.c .Bp) ^ 2)⁻¹ * (Bat (matBY y) e 0).det = y .ap
    rw [hB0, hap]
    field_simp
  · show (y (.c .Bp))⁻¹ * (Bat (matBY y) e 0).adjugate i j = y (.c (.A i j))
    rw [hB0, hA i j]
    field_simp
  · show Bat (matBY y) e 0 j i = _
    rw [hB0]
    rfl
  · rfl

/-- `D(1) = 1`: since `B_1 + e = C₀`, the matrix with the columns `(B_1 + e)^j e_0` is the identity,
and its determinant is `1`. -/
theorem det_krylov_one (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) :
    (krylov (Bat B e 1 + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (toV 1 0)).det = 1 := by
  have h1 : Bat B e 1 + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) = shiftM k := by
    simp [Bat]
  have h2 : (toV (k := k) (1 : ℂ[X]) 0) = Pi.single 0 1 := by
    rw [show (1 : ℂ[X]) = X ^ 0 from (pow_zero _).symm, toV_X_pow_zero (by omega)]
    rfl
  rw [h1, h2, krylov_shiftM, Matrix.det_one]

/-- The polynomial `D(τ) = D_{e_0}(B_τ + e)`. -/
def Dcurve (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) : ℂ[X] :=
  (krylovS (Bcurve B e + C e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ[X]))
    (fun r => C (toV (k := k) (1 : ℂ[X]) 0 r))).det

theorem Dcurve_eval (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e τ : ℂ) :
    (Dcurve B e).eval τ =
      (krylov (Bat B e τ + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (toV 1 0)).det := by
  have hm : (Bcurve B e + C e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ[X])).map
      (Polynomial.evalRingHom τ) = Bat B e τ + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) := by
    rw [Matrix.map_add _ (map_add _), Bcurve_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hv : (⇑(Polynomial.evalRingHom τ) ∘ fun r => C (toV (k := k) (1 : ℂ[X]) 0 r)) = toV 1 0 := by
    funext r
    simp
  rw [Dcurve, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, krylovS_map, hm, hv]
  rfl

theorem Dcurve_ne_zero (B : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) (e : ℂ) : Dcurve B e ≠ 0 := by
  intro h
  have := Dcurve_eval B e 1
  rw [h, eval_zero, det_krylov_one] at this
  exact zero_ne_one this

/-! ## Step 19 -/

variable {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/- Proof (source). `hook_model_algebraic.tex`, Step 19: "In general, let $k_0,\dots,k_{s-1}$ be the
enumeration of $S$, [...] $C\in\gl_S$ the matrix with $C\be_{k_i}=\be_{k_{i+1}}$ for $i\le s-2$
and $C\be_{k_{s-1}}=0$, $v_0:=\be_{k_0}$, and for $\tau\in\CC$
$B_\tau:=(1-\tau)B+\tau C$, $y_\tau:=\big(-\det(B_\tau)/b_p^2,\ \adj(B_\tau)/b_p,\ B_\tau,\ b_p;\
e,p\big)$. The first four coordinates of $y_\tau$ are a point of $Y^\circ_s$, $y_0=y$, and
$D(\tau):=D_{v_0}(B_\tau)$ is a polynomial in $\tau$ with $D(1)=D_{v_0}(C)=1$. So $D$ has finitely
many zeros, and by \eqref{eq:cyc} $G(\Xi(y_\tau))=0$ for the other $\tau$. The polynomial
$\tau\mapsto G(\Xi(y_\tau))$ is therefore $0$, and its value at $\tau=0$ is $G(\Xi(y))$." The Lean
proof uses $C = C_0 - e$ and $D(\tau) = D_{v_0}(B_\tau + e)$ (see the module docstring), and the
indices of the boxes through `ι`. A polynomial on `𝔸_Y` that vanishes on `Y°_s × ℂ^{s-1}` lies in
the ideal of `Y_s × ℂ^{s-1}` by `mem_map_rename_inl_vanishing` (the first sentence of
Step 22). -/
/-- **Step 19**: `G ↦ G ∘ Ξ` maps the ideal of `𝒜°_T` into the ideal of `Y_s × ℂ^{s-1}`, with
`s = k + 2`. -/
theorem XiS_mem_YLideal (G : MvPolynomial (AC μ lam k) ℂ) (hG : G ∈ Window.Aideal μ (hook21 k) lam) :
    XiS ι G ∈ YLideal (k + 2) (k + 2 - 1) := by
  rw [YLideal, Yideal]
  apply mem_map_rename_inl_vanishing
  intro y hy w
  have hbp : y (.c .Bp) ≠ 0 := hy.1
  set B := matBY y with hB
  set e := w (eIdx k) with he
  set γ : YC k → ℂ[X] := Sum.elim (yCurve B (y (.c .Bp)) e) (fun j => C (w j)) with hγ
  have hγτ : ∀ τ : ℂ, (fun v => (γ v).eval τ) = Sum.elim (yAt B (y (.c .Bp)) e τ) w := by
    intro τ
    funext v
    rcases v with v | j
    · show (yCurve B (y (.c .Bp)) e v).eval τ = _
      rw [← yCurve_eval]
      rfl
    · simp [hγ]
  have h0 : Sum.elim y w = (fun v => (γ v).eval 0) := by
    rw [hγτ, hB, yAt_zero hy]
  rw [h0]
  refine eval_eq_zero_of_curve γ (XiS ι G) (Polynomial.finite_setOf_isRoot (Dcurve_ne_zero B e))
    (fun τ hτ => ?_) 0
  rw [hγτ, eval_XiS]
  refine (MvPolynomial.mem_vanishingIdeal_iff.1 hG) _ ?_
  set pt := Sum.elim (yAt B (y (.c .Bp)) e τ) w with hpt
  have hmA : matAy pt = (y (.c .Bp))⁻¹ • (Bat B e τ).adjugate := by
    ext i j
    rfl
  have hmB : matBy pt = Bat B e τ := by
    ext j i
    rfl
  have hD : (krylov (matBy pt + e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)) (toV 1 0)).det ≠ 0 := by
    rw [hmB, ← Dcurve_eval]
    exact hτ
  exact xiPt_mem_Aset ι (matAy pt) (matBy pt) (pt (.inl .ap)) (y (.c .Bp)) e (fun j => w (pIdx j))
    hbp (by rw [hmA, hmB, smul_smul, mul_inv_cancel₀ hbp, one_smul])
    (by
      show -(y (.c .Bp) ^ 2)⁻¹ * (Bat B e τ).det * y (.c .Bp) ^ 2 = -(matBy pt).det
      rw [hmB]
      field_simp)
    (toV 1 0) hD

end

end Hook

end KTT

end UnionCorr
