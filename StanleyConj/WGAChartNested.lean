import StanleyConj.WGAChartNum

/-!
# Proposition 2.3 (`NestedChart`)

`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026, ours and
unpublished), Proposition 2.3 (`prop:nested`, lines 251–304). Parts:
* (i) `nested_iff`: `I(z_3) ⊆ I(z_1)` exactly when `π X_λ = X_μ π` and `π Y_λ = Y_μ π`;
* (ii) `psi_mem_xc`, `psiInv_psi`, `psiInv_mem_nestDom`, `psi_psiInv`: `Ψ` and `Ψ'` are mutually
  inverse between `nestDom` and `𝒳^c`;
* (iii) `exists_basis`: `X`, `Y` are the matrices of `x`, `y` on `I(z_1)/I(z_3)` in a basis;
* (iv) `image_unionGL`: `Ψ(𝔏°_T × GL_S) = Π°_dis`.

The matrices `Θ⁻¹ = [[g, 0], [π_S, 1]]` and `Θ = [[g⁻¹, 0], [-π_S g⁻¹, 1]]` of the proof of (ii)
are `thetaInv` and `theta`. The basis of `ℂ^{B_λ}` ordered as `S`, then `B_μ`, is the bijection
`bE : S ⊕ B_μ ≃ B_λ`.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

namespace ChartNest

variable (μ ν lam : YoungDiagram)

/-! ## The basis of `ℂ^{B_λ}` ordered as `S`, then `B_μ` -/

/-- The bijection `S ⊕ B_μ ≃ B_λ` for `μ ⊆ λ` (the identity on cells). -/
def bE (h : μ ≤ lam) : BIdx μ lam ≃ Cell lam where
  toFun i := ⟨bcell i, ChartNum.bcell_mem μ lam h i⟩
  invFun := toB μ lam
  left_inv i := ChartNum.toB_bcell μ lam i _
  right_inv b := Subtype.ext (ChartNum.bcell_toB μ lam b)

theorem bE_symm_apply (h : μ ≤ lam) (b : Cell lam) : (bE μ lam h).symm b = toB μ lam b := rfl

theorem lamBlk_eq {R : Type*} [CommRing R] (h : μ ≤ lam) (z : ChartVar lam → R) (d : Dir) :
    lamBlk μ lam z d = (mulMat lam z d).submatrix (bE μ lam h) (bE μ lam h) := by
  ext i j
  simp only [lamBlk, Matrix.of_apply, lamEntry, Matrix.submatrix_apply, bE, Equiv.coe_fn_mk,
    dif_pos (ChartNum.bcell_mem μ lam h i), dif_pos (ChartNum.bcell_mem μ lam h j)]

/-- `π(z_1)` with its columns ordered as `S`, then `B_μ`. -/
def piB (z : ChartVar μ → ℂ) : Matrix (Cell μ) (BIdx μ lam) ℂ :=
  Matrix.of fun b j => piCol μ z (bcell j) b

theorem piB_eq (h : μ ≤ lam) (z : ChartVar μ → ℂ) :
    piB μ lam z = (piLam μ lam z).submatrix id (bE μ lam h) := rfl

/-- Two matrices whose reindexings by the same bijections of rows and columns agree are equal. -/
theorem submatrix_inj {m n m' n' : Type*} (e₁ : m' ≃ m) (e₂ : n' ≃ n) {M N : Matrix m n ℂ}
    (hMN : M.submatrix e₁ e₂ = N.submatrix e₁ e₂) : M = N := by
  ext i j
  have := congrFun (congrFun hMN (e₁.symm i)) (e₂.symm j)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply] using this

/-! ## Matrices that intertwine two pairs -/

section Intertwine

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem intertwine_pow {A : Matrix n n ℂ} {A' : Matrix m m ℂ} {P : Matrix m n ℂ}
    (hA : P * A = A' * P) (k : ℕ) : P * A ^ k = A' ^ k * P := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih => rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hA,
      Matrix.mul_assoc]

/-- If `P A = A' P` and `P B = B' P`, then `P f(A, B) = f(A', B') P`. -/
theorem intertwine_evalPair {A B : Matrix n n ℂ} {A' B' : Matrix m m ℂ} {P : Matrix m n ℂ}
    (hA : P * A = A' * P) (hB : P * B = B' * P) (f : Plane) :
    P * evalPair A B f = evalPair A' B' f * P := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [ChartBasis.evalPair_monomial, ChartBasis.evalPair_monomial, Matrix.mul_smul,
      Matrix.smul_mul, ← Matrix.mul_assoc, intertwine_pow hA, Matrix.mul_assoc,
      intertwine_pow hB, Matrix.mul_assoc]
  | add p q hp hq =>
    rw [ChartBasis.evalPair_add, ChartBasis.evalPair_add, Matrix.mul_add, Matrix.add_mul, hp, hq]

/-- If a linear map `β` satisfies `β ∘ A = A' ∘ β` and `β ∘ B = B' ∘ β`, then
`β (f(A, B) u) = f(A', B') (β u)`. -/
theorem intertwine_lin_evalPair {A B : Matrix n n ℂ} {A' B' : Matrix m m ℂ}
    (β : (n → ℂ) →ₗ[ℂ] (m → ℂ)) (hA : ∀ u, β (A *ᵥ u) = A' *ᵥ β u)
    (hB : ∀ u, β (B *ᵥ u) = B' *ᵥ β u) (f : Plane) (u : n → ℂ) :
    β (evalPair A B f *ᵥ u) = evalPair A' B' f *ᵥ β u := by
  have hAk : ∀ k u, β (A ^ k *ᵥ u) = A' ^ k *ᵥ β u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', ← Matrix.mulVec_mulVec, hA, ih, pow_succ', ← Matrix.mulVec_mulVec]
  have hBk : ∀ k u, β (B ^ k *ᵥ u) = B' ^ k *ᵥ β u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [pow_succ', ← Matrix.mulVec_mulVec, hB, ih, pow_succ', ← Matrix.mulVec_mulVec]
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [ChartBasis.evalPair_monomial, ChartBasis.evalPair_monomial, Matrix.smul_mulVec,
      Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAk,
      hBk]
  | add p q hp hq =>
    rw [ChartBasis.evalPair_add, ChartBasis.evalPair_add, Matrix.add_mulVec, Matrix.add_mulVec,
      map_add, hp, hq]

omit [Fintype m] [DecidableEq m] in
/-- A matrix is determined by its products with the basis vectors. -/
theorem matrix_eq_of_mulVec {M N : Matrix m n ℂ}
    (h : ∀ c, M *ᵥ Pi.single c 1 = N *ᵥ Pi.single c 1) : M = N := by
  ext b c
  have := congrFun (h c) b
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using this

end Intertwine

/-! ## Part (i) -/

section PartI

variable {μ lam}

theorem ev_cellMono {z : ChartVar μ → ℂ} (hz : IsChartPoint μ z) (b : ℕ × ℕ) :
    ChartBasis.ev hz (cellMono b) = cellMat (mulMat μ z .x) (mulMat μ z .y) b := by
  rw [cellMono, map_mul, map_pow, map_pow]
  show ChartBasis.ev hz (ChartBasis.dirVar .x) ^ b.2 * ChartBasis.ev hz (ChartBasis.dirVar .y) ^ b.1 = _
  rw [ChartBasis.ev_dirVar, ChartBasis.ev_dirVar]
  rfl

theorem phi_cellMono {z : ChartVar μ → ℂ} (hz : IsChartPoint μ z) (h0 : (0, 0) ∈ μ.cells)
    (b : ℕ × ℕ) : ChartBasis.phi hz h0 (cellMono b) = piCol μ z b := by
  rw [ChartBasis.phi_apply, ev_cellMono, piCol, eZeroC_eq μ h0]

theorem piLam_mulVec_single (z : ChartVar μ → ℂ) (c : Cell lam) :
    piLam μ lam z *ᵥ Pi.single c 1 = piCol μ z c.1 := by
  rw [Matrix.mulVec_single_one]
  funext b
  simp only [piLam, Matrix.col_apply, Matrix.of_apply]

/-- For `I(z_3) ⊆ I(z_1)`: `π(z_1) (f(X_λ, Y_λ) e_0) = f(X_μ, Y_μ) e_0`. -/
theorem piLam_phi {z1 : ChartVar μ → ℂ} {z3 : ChartVar lam → ℂ} (hz1 : IsChartPoint μ z1)
    (hz3 : IsChartPoint lam z3) (h0 : (0, 0) ∈ μ.cells) (h0' : (0, 0) ∈ lam.cells)
    (hle : pointIdeal lam z3 ≤ pointIdeal μ z1) (g : Plane) :
    piLam μ lam z1 *ᵥ ChartBasis.phi hz3 h0' g = ChartBasis.phi hz1 h0 g := by
  set v := ChartBasis.phi hz3 h0' g with hv
  have hmem : g - ∑ c : Cell lam, v c • cellMono c.1 ∈ pointIdeal lam z3 := by
    rw [ChartBasis.mem_pointIdeal_iff hz3 h0', map_sub, ChartBasis.phi_sum, sub_self]
  have h1 := hle hmem
  rw [ChartBasis.mem_pointIdeal_iff hz1 h0, map_sub, sub_eq_zero] at h1
  rw [h1, map_sum]
  simp only [map_smul, phi_cellMono hz1 h0]
  funext b
  simp only [Matrix.mulVec, dotProduct, piLam, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- **Proposition 2.3 (i)** (note lines 254–256, proof lines 266–270). For `μ ⊆ λ` with
`(0, 0) ∈ μ` and chart points `z_1` of `μ` and `z_3` of `λ`, `I(z_3) ⊆ I(z_1)`
(`pointIdeal lam z3 ≤ pointIdeal μ z1`) if and only if
`piLam μ lam z1 * mulMat lam z3 d = mulMat μ z1 d * piLam μ lam z1` for both directions `d`, where
`mulMat · · d` is the matrix of multiplication by the variable of direction `d`. -/
theorem nested_iff (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (z1 : ChartVar μ → ℂ)
    (z3 : ChartVar lam → ℂ) (hz1 : IsChartPoint μ z1) (hz3 : IsChartPoint lam z3) :
    pointIdeal lam z3 ≤ pointIdeal μ z1 ↔
      ∀ d, piLam μ lam z1 * mulMat lam z3 d = mulMat μ z1 d * piLam μ lam z1 := by
  have h0' : (0, 0) ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h h0
  constructor
  · intro hle d
    apply matrix_eq_of_mulVec
    intro c
    have ec : (Pi.single c 1 : Cell lam → ℂ) = ChartBasis.phi hz3 h0' (cellMono c.1) :=
      (ChartBasis.ev_cellMono_mulVec hz3 h0' c).symm
    have hstep3 : ∀ m, mulMat lam z3 d *ᵥ ChartBasis.phi hz3 h0' m =
        ChartBasis.phi hz3 h0' (ChartBasis.dirVar d * m) := by
      intro m
      rw [ChartBasis.phi_apply, ChartBasis.phi_apply, map_mul, ChartBasis.ev_dirVar,
        Matrix.mulVec_mulVec]
    have hstep1 : ∀ m, mulMat μ z1 d *ᵥ ChartBasis.phi hz1 h0 m =
        ChartBasis.phi hz1 h0 (ChartBasis.dirVar d * m) := by
      intro m
      rw [ChartBasis.phi_apply, ChartBasis.phi_apply, map_mul, ChartBasis.ev_dirVar,
        Matrix.mulVec_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ec, hstep3,
      piLam_phi hz1 hz3 h0 h0' hle, piLam_phi hz1 hz3 h0 h0' hle, hstep1]
  · intro hπ f hf
    have hev : ∀ g, piLam μ lam z1 * evalPair (mulMat lam z3 .x) (mulMat lam z3 .y) g =
        evalPair (mulMat μ z1 .x) (mulMat μ z1 .y) g * piLam μ lam z1 :=
      intertwine_evalPair (hπ .x) (hπ .y)
    have hf3 : evalPair (mulMat lam z3 .x) (mulMat lam z3 .y) f = 0 := by
      rw [ChartBasis.pointIdeal_eq_ker hz3, RingHom.mem_ker] at hf
      exact hf
    rw [ChartBasis.mem_pointIdeal_iff hz1 h0, ChartBasis.phi_apply]
    have h2 := congrArg (fun M => M *ᵥ Pi.single (⟨(0, 0), h0'⟩ : Cell lam) 1) (hev f)
    simp only [hf3, Matrix.mul_zero, Matrix.zero_mulVec] at h2
    rw [← Matrix.mulVec_mulVec, piLam_mulVec_single, piCol_mem μ z1 ⟨(0, 0), h0⟩] at h2
    exact h2.symm

end PartI

/-! ## The matrices `Θ⁻¹` and `Θ` -/

section Theta

/-- `Θ⁻¹ = [[g, 0], [π_S, 1]]` (note line 277). -/
def thetaInv (x : LVar μ ν lam → ℂ) : Matrix (BIdx μ lam) (BIdx μ lam) ℂ :=
  Matrix.fromBlocks (gOf μ ν lam x) 0 (piS μ lam (zOneL μ ν lam x)) 1

/-- `Θ = [[g⁻¹, 0], [-π_S g⁻¹, 1]]` (note line 276). -/
def theta (x : LVar μ ν lam → ℂ) : Matrix (BIdx μ lam) (BIdx μ lam) ℂ :=
  Matrix.fromBlocks (gOf μ ν lam x)⁻¹ 0 (-(piS μ lam (zOneL μ ν lam x) * (gOf μ ν lam x)⁻¹)) 1

variable {μ ν lam}

theorem thetaInv_mul_theta {x : LVar μ ν lam → ℂ} (hx : (gOf μ ν lam x).det ≠ 0) :
    thetaInv μ ν lam x * theta μ ν lam x = 1 := by
  have hu : IsUnit (gOf μ ν lam x).det := isUnit_iff_ne_zero.2 hx
  rw [thetaInv, theta, Matrix.fromBlocks_multiply, Matrix.mul_nonsing_inv _ hu,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, add_neg_cancel, neg_zero]

theorem theta_mul_thetaInv {x : LVar μ ν lam → ℂ} (hx : (gOf μ ν lam x).det ≠ 0) :
    theta μ ν lam x * thetaInv μ ν lam x = 1 := by
  have hu : IsUnit (gOf μ ν lam x).det := isUnit_iff_ne_zero.2 hx
  rw [thetaInv, theta, Matrix.fromBlocks_multiply, Matrix.nonsing_inv_mul _ hu,
    ← Matrix.fromBlocks_one]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.neg_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, neg_add_cancel, neg_zero]

theorem theta_mulVec_eZero (x : LVar μ ν lam → ℂ) :
    theta μ ν lam x *ᵥ eZero μ lam = eZero μ lam := by
  rw [theta, Matrix.fromBlocks_mulVec]
  funext i
  rcases i with k | c
  · simp [eZero]
  · simp [eZero]

/-- `(P A Q)^k = P A^k Q` when `P Q = 1` and `Q P = 1`. -/
theorem conj_pow' {n : Type*} [Fintype n] [DecidableEq n] {P Q A : Matrix n n ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (k : ℕ) : (P * A * Q) ^ k = P * A ^ k * Q := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPQ]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * A ^ k * Q * (P * A * Q) = P * A ^ k * (Q * P) * A * Q := by
          simp only [Matrix.mul_assoc]
      _ = P * (A ^ k * A) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- For mutually inverse `P`, `Q` and every cell `b`, `m_b(P A Q, P B Q) = P m_b(A, B) Q`. -/
theorem cellMat_conj {n : Type*} [Fintype n] [DecidableEq n] {P Q A B : Matrix n n ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (b : ℕ × ℕ) :
    cellMat (P * A * Q) (P * B * Q) b = P * cellMat A B b * Q := by
  rw [cellMat, cellMat, conj_pow' hPQ hQP, conj_pow' hPQ hQP]
  calc P * A ^ b.2 * Q * (P * B ^ b.1 * Q) = P * A ^ b.2 * (Q * P) * B ^ b.1 * Q := by
        simp only [Matrix.mul_assoc]
    _ = P * (A ^ b.2 * B ^ b.1) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Theta

/-! ## Part (ii), from `nestDom` to `𝒳^c` -/

section Forward

variable {μ ν lam}

/-- The two block equations of `π X_λ = X_μ π` in the basis ordered as `S`, `B_μ`:
`π_S X^{SS} + X^{μS} = X_μ π_S` and `π_S X^{Sμ} + X^{μμ} = X_μ`. -/
theorem piB_blocks (h : μ ≤ lam) (z1 : ChartVar μ → ℂ) (z3 : ChartVar lam → ℂ) (d : Dir)
    (hπ : piLam μ lam z1 * mulMat lam z3 d = mulMat μ z1 d * piLam μ lam z1) :
    piS μ lam z1 * (lamBlk μ lam z3 d).toBlocks₁₁ + (lamBlk μ lam z3 d).toBlocks₂₁ =
        mulMat μ z1 d * piS μ lam z1 ∧
      piS μ lam z1 * (lamBlk μ lam z3 d).toBlocks₁₂ + (lamBlk μ lam z3 d).toBlocks₂₂ =
        mulMat μ z1 d := by
  have hB : piB μ lam z1 * lamBlk μ lam z3 d = mulMat μ z1 d * piB μ lam z1 := by
    rw [piB_eq μ lam h, lamBlk_eq μ lam h, Matrix.submatrix_mul_equiv, hπ]
    ext b j
    simp only [Matrix.submatrix_apply, id, Matrix.mul_apply]
  have hpiB_inl : ∀ b k, piB μ lam z1 b (.inl k) = piS μ lam z1 b k := fun _ _ => rfl
  have hpiB_inr : ∀ b c, piB μ lam z1 b (.inr c) = (1 : Matrix (Cell μ) (Cell μ) ℂ) b c := by
    intro b c
    show piCol μ z1 c.1 b = _
    rw [piCol_mem μ z1 c]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  constructor
  · ext b l
    have := congrFun (congrFun hB b) (.inl l)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, hpiB_inl, hpiB_inr, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁,
      Matrix.of_apply]
    rw [this]
  · ext b c
    have := congrFun (congrFun hB b) (.inr c)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, hpiB_inl, hpiB_inr, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq'] at this
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂,
      Matrix.of_apply]
    rw [this]

/-- The columns `c ∈ B_μ` of `X^{Sμ}` with `step d c ∈ B_μ` are `0` (note line 248). -/
theorem lamBlk₁₂_eq_zero (h : μ ≤ lam) (z3 : ChartVar lam → ℂ) (d : Dir) (k : Skew μ lam)
    (c : Cell μ) (hc : step d c.1 ∈ μ.cells) : (lamBlk μ lam z3 d).toBlocks₁₂ k c = 0 := by
  have hk : k.1 ∈ lam.cells := (Finset.mem_sdiff.1 k.2).1
  have hk' : k.1 ∉ μ.cells := (Finset.mem_sdiff.1 k.2).2
  have hcl : c.1 ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h c.2
  have hcl' : step d c.1 ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h hc
  have hne : k.1 ≠ step d c.1 := by
    intro e
    exact hk' (e ▸ hc)
  simp only [Matrix.toBlocks₁₂, Matrix.of_apply, lamBlk, lamEntry, bcell, mulMat]
  simp [hk, hcl, hcl', hne]

/-- The `z_1`-component of `Ψ(x)` is the `z_1`-component of `x`:
`zOne μ ν lam (psiMap μ ν lam x) = zOneL μ ν lam x`. -/
theorem zOne_psiMap (x : LVar μ ν lam → ℂ) :
    zOne μ ν lam (psiMap μ ν lam x) = zOneL μ ν lam x := rfl

theorem zTwo_psiMap (x : LVar μ ν lam → ℂ) :
    zTwo μ ν lam (psiMap μ ν lam x) = zTwoL μ ν lam x := rfl

theorem xyM_psiMap (x : LVar μ ν lam → ℂ) (d : Dir) :
    xyM μ ν lam (psiMap μ ν lam x) d =
      gOf μ ν lam x * ((lamBlk μ lam (zThreeL μ ν lam x) d).toBlocks₁₁ -
          (lamBlk μ lam (zThreeL μ ν lam x) d).toBlocks₁₂ * piS μ lam (zOneL μ ν lam x)) *
        (gOf μ ν lam x)⁻¹ := by
  ext k l
  simp only [xyM, psiMap]
  ring

theorem pqM_psiMap (h : μ ≤ lam) (x : LVar μ ν lam → ℂ) (d : Dir) :
    pqM μ ν lam (psiMap μ ν lam x) d =
      gOf μ ν lam x * (lamBlk μ lam (zThreeL μ ν lam x) d).toBlocks₁₂ := by
  ext k c
  simp only [pqM]
  by_cases hc : step d c.1 ∈ μ.cells
  · rw [dif_neg (not_not.2 hc), Matrix.mul_apply]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [lamBlk₁₂_eq_zero h _ d l c hc, mul_zero]
  · rw [dif_pos hc]
    rfl

/-- **`𝐗 = Θ⁻¹ X_λ(z_3) Θ` and `𝐘 = Θ⁻¹ Y_λ(z_3) Θ` at `y = Ψ(z_1, z_2, z_3, g)`** (note
lines 278–281). -/
theorem bigM_psi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) (d : Dir) :
    bigM μ ν lam (psiMap μ ν lam x) d =
      thetaInv μ ν lam x * lamBlk μ lam (zThreeL μ ν lam x) d * theta μ ν lam x := by
  obtain ⟨⟨hz1, hz3, hle⟩, hdet⟩ := hx
  have hπ := (nested_iff h h0 (zOneL μ ν lam x) (zThreeL μ ν lam x) hz1 hz3).1 hle d
  obtain ⟨hb1, hb2⟩ := piB_blocks h _ _ d hπ
  have hL := (Matrix.fromBlocks_toBlocks (lamBlk μ lam (zThreeL μ ν lam x) d)).symm
  rw [bigM, xyM_psiMap, pqM_psiMap h, zOne_psiMap, thetaInv, theta]
  conv_rhs => rw [hL]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, Matrix.mul_zero,
    Matrix.mul_one, hb1, hb2]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, rfl, ?_, rfl⟩
  · simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
  · simp only [Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]

/-- `w_b = Θ⁻¹ e_b` at `y = Ψ(z_1, z_2, z_3, g)` (note line 282). -/
theorem wVec_psi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) (b : ℕ × ℕ) (hb : b ∈ lam.cells) :
    wVec μ ν lam (psiMap μ ν lam x) b =
      thetaInv μ ν lam x *ᵥ Pi.single (toB μ lam ⟨b, hb⟩) 1 := by
  rw [wVec, bigM_psi h h0 hx, bigM_psi h h0 hx, cellMat_conj (thetaInv_mul_theta hx.2)
    (theta_mul_thetaInv hx.2), ← Matrix.mulVec_mulVec, theta_mulVec_eZero,
    ← Matrix.mulVec_mulVec, ChartNum.cellMat_lamBlk μ lam h h0 _ b hb]

/-- `Ω = Θ⁻¹` at `y = Ψ(z_1, z_2, z_3, g)` (note line 283). -/
theorem omegaM_psi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) : omegaM μ ν lam (psiMap μ ν lam x) = thetaInv μ ν lam x := by
  ext i j
  show wVec μ ν lam (psiMap μ ν lam x) (bcell j) i = _
  rw [wVec_psi h h0 hx (bcell j) (ChartNum.bcell_mem μ lam h j), ChartNum.toB_bcell]
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]

/-- `G ∘ Ψ = g` (note line 259). -/
theorem gM_psi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) : gM μ ν lam (psiMap μ ν lam x) = gOf μ ν lam x := by
  ext k l
  show omegaM μ ν lam (psiMap μ ν lam x) (.inl k) (.inl l) = _
  rw [omegaM_psi h h0 hx]
  rfl

theorem omegaM_inv_psi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) : (omegaM μ ν lam (psiMap μ ν lam x))⁻¹ = theta μ ν lam x := by
  rw [omegaM_psi h h0 hx]
  exact Matrix.inv_eq_left_inv (theta_mul_thetaInv hx.2)

/-- **`Ψ' ∘ Ψ = id` on `nestDom`** (Proposition 2.3 (ii), note lines 282–284). -/
theorem psiInv_psi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) : psiInv μ ν lam (psiMap μ ν lam x) = x := by
  funext v
  rcases v with (v | v | v) | p
  · rfl
  · rfl
  · obtain ⟨⟨d, b, c⟩, hv⟩ := v
    show ((omegaM μ ν lam (psiMap μ ν lam x))⁻¹ * bigM μ ν lam (psiMap μ ν lam x) d *
      omegaM μ ν lam (psiMap μ ν lam x)) (toB μ lam b) (toB μ lam c) = _
    rw [omegaM_inv_psi h h0 hx, omegaM_psi h h0 hx, bigM_psi h h0 hx]
    have e : theta μ ν lam x * (thetaInv μ ν lam x * lamBlk μ lam (zThreeL μ ν lam x) d *
        theta μ ν lam x) * thetaInv μ ν lam x = lamBlk μ lam (zThreeL μ ν lam x) d := by
      simp only [← Matrix.mul_assoc, theta_mul_thetaInv hx.2, Matrix.one_mul]
      rw [Matrix.mul_assoc, theta_mul_thetaInv hx.2, Matrix.mul_one]
    rw [e]
    simp only [lamBlk, Matrix.of_apply, lamEntry, ChartNum.bcell_toB, dif_pos b.2, dif_pos c.2,
      mulMat, dif_pos hv]
    rfl
  · show gM μ ν lam (psiMap μ ν lam x) p.1 p.2 - _ = _
    rw [gM_psi h h0 hx]
    simp only [gOf, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    ring

/-- **`Ψ` maps `nestDom` into `𝒳^c`** (Proposition 2.3 (ii), note lines 278–281). -/
theorem psi_mem_xc (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) : psiMap μ ν lam x ∈ xcSet μ ν lam := by
  have hz3 : IsChartPoint lam (zThreeL μ ν lam x) := hx.1.2.1
  have hc : bigM μ ν lam (psiMap μ ν lam x) .x * bigM μ ν lam (psiMap μ ν lam x) .y =
      bigM μ ν lam (psiMap μ ν lam x) .y * bigM μ ν lam (psiMap μ ν lam x) .x := by
    have hL : lamBlk μ lam (zThreeL μ ν lam x) .x * lamBlk μ lam (zThreeL μ ν lam x) .y =
        lamBlk μ lam (zThreeL μ ν lam x) .y * lamBlk μ lam (zThreeL μ ν lam x) .x := by
      rw [lamBlk_eq μ lam h, lamBlk_eq μ lam h, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, hz3]
    rw [bigM_psi h h0 hx, bigM_psi h h0 hx]
    calc thetaInv μ ν lam x * lamBlk μ lam (zThreeL μ ν lam x) .x * theta μ ν lam x *
          (thetaInv μ ν lam x * lamBlk μ lam (zThreeL μ ν lam x) .y * theta μ ν lam x) =
        thetaInv μ ν lam x * (lamBlk μ lam (zThreeL μ ν lam x) .x *
          lamBlk μ lam (zThreeL μ ν lam x) .y) * theta μ ν lam x := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (theta μ ν lam x), theta_mul_thetaInv hx.2, Matrix.one_mul]
      _ = thetaInv μ ν lam x * (lamBlk μ lam (zThreeL μ ν lam x) .y *
          lamBlk μ lam (zThreeL μ ν lam x) .x) * theta μ ν lam x := by rw [hL]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (theta μ ν lam x), theta_mul_thetaInv hx.2, Matrix.one_mul]
  obtain ⟨hxy, hE, -⟩ := (bigM_comm_iff μ ν lam _).1 hc
  refine ⟨?_, hx.1.1, hE, hxy⟩
  rw [gM_psi h h0 hx]
  exact hx.2

end Forward

/-! ## Part (ii), from `𝒳^c` to `nestDom` -/

section Backward

variable {μ ν lam}

theorem xc_comm {y : AVar μ ν lam → ℂ} (hy : y ∈ xcSet μ ν lam) :
    bigM μ ν lam y .x * bigM μ ν lam y .y = bigM μ ν lam y .y * bigM μ ν lam y .x :=
  (bigM_comm_iff μ ν lam y).2 ⟨hy.2.2.2, hy.2.2.1, hy.2.1⟩

theorem omegaM_unit {y : AVar μ ν lam → ℂ} (hy : y ∈ xcSet μ ν lam) :
    IsUnit (omegaM μ ν lam y).det := by
  rw [det_omegaM]
  exact isUnit_iff_ne_zero.2 hy.1

theorem omegaM_mulVec_single (y : AVar μ ν lam → ℂ) (j : BIdx μ lam) :
    omegaM μ ν lam y *ᵥ Pi.single j 1 = wVec μ ν lam y (bcell j) := by
  funext i
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, omegaM, Matrix.of_apply]

theorem bigM_mulVec_wVec {y : AVar μ ν lam → ℂ}
    (hc : bigM μ ν lam y .x * bigM μ ν lam y .y = bigM μ ν lam y .y * bigM μ ν lam y .x)
    (d : Dir) (b : ℕ × ℕ) : bigM μ ν lam y d *ᵥ wVec μ ν lam y b = wVec μ ν lam y (step d b) := by
  cases d
  · exact wVec_step_x μ ν lam y b
  · exact wVec_step_y μ ν lam y hc b

/-- **`X_λ(z_3) = Ω⁻¹ 𝐗 Ω`** for the `z_3` of `Ψ'(y)`, `y ∈ 𝒳^c` (note lines 286–289): the
columns `c` with `xc ∈ B_λ` of `Ω⁻¹ 𝐗 Ω` are `e_{xc}` because `𝐗 w_c = w_{xc}`, and the same for
`𝐘` because `𝐗` and `𝐘` commute. -/
theorem lamBlk_psiInv (h : μ ≤ lam) {y : AVar μ ν lam → ℂ} (hy : y ∈ xcSet μ ν lam) (d : Dir) :
    lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) d =
      (omegaM μ ν lam y)⁻¹ * bigM μ ν lam y d * omegaM μ ν lam y := by
  have hu := omegaM_unit hy
  have hc := xc_comm hy
  ext i j
  have hi := ChartNum.bcell_mem μ lam h i
  have hj := ChartNum.bcell_mem μ lam h j
  simp only [lamBlk, Matrix.of_apply, lamEntry, dif_pos hi, dif_pos hj, mulMat]
  by_cases hs : step d (bcell j) ∈ lam.cells
  · rw [dif_neg (not_not.2 hs)]
    have key : ((omegaM μ ν lam y)⁻¹ * bigM μ ν lam y d * omegaM μ ν lam y) *ᵥ Pi.single j 1 =
        Pi.single (toB μ lam ⟨step d (bcell j), hs⟩) 1 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, omegaM_mulVec_single,
        bigM_mulVec_wVec hc]
      have e : wVec μ ν lam y (step d (bcell j)) =
          omegaM μ ν lam y *ᵥ Pi.single (toB μ lam ⟨step d (bcell j), hs⟩) 1 := by
        rw [omegaM_mulVec_single, ChartNum.bcell_toB]
      rw [e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    have := congrFun key i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at this
    refine Eq.trans ?_ this.symm
    by_cases hb : bcell i = step d (bcell j)
    · rw [if_pos hb, if_pos ((ChartNum.eq_toB_iff μ lam i _ hi).2 hb)]
    · rw [if_neg hb, if_neg (fun e => hb ((ChartNum.eq_toB_iff μ lam i _ hi).1 e))]
  · rw [dif_pos hs]
    show ((omegaM μ ν lam y)⁻¹ * bigM μ ν lam y d * omegaM μ ν lam y)
      (toB μ lam ⟨bcell i, hi⟩) (toB μ lam ⟨bcell j, hj⟩) = _
    rw [ChartNum.toB_bcell, ChartNum.toB_bcell]

/-- `z_3 ∈ U_λ` for the `z_3` of `Ψ'(y)`, `y ∈ 𝒳^c` (note lines 288–289). -/
theorem psiInv_chart (h : μ ≤ lam) {y : AVar μ ν lam → ℂ} (hy : y ∈ xcSet μ ν lam) :
    IsChartPoint lam (zThreeL μ ν lam (psiInv μ ν lam y)) := by
  have hu := omegaM_unit hy
  have hc := xc_comm hy
  have hL : lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) .x *
      lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) .y =
      lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) .y *
      lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) .x := by
    rw [lamBlk_psiInv h hy, lamBlk_psiInv h hy]
    calc (omegaM μ ν lam y)⁻¹ * bigM μ ν lam y .x * omegaM μ ν lam y *
          ((omegaM μ ν lam y)⁻¹ * bigM μ ν lam y .y * omegaM μ ν lam y) =
        (omegaM μ ν lam y)⁻¹ * (bigM μ ν lam y .x * bigM μ ν lam y .y) * omegaM μ ν lam y := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (omegaM μ ν lam y), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
      _ = (omegaM μ ν lam y)⁻¹ * (bigM μ ν lam y .y * bigM μ ν lam y .x) * omegaM μ ν lam y := by
          rw [hc]
      _ = _ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (omegaM μ ν lam y), Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [lamBlk_eq μ lam h, lamBlk_eq μ lam h, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv] at hL
  exact submatrix_inj _ _ hL

theorem mul_piLam_submatrix (h : μ ≤ lam) (z1 : ChartVar μ → ℂ) (M : Matrix (Cell μ) (Cell μ) ℂ) :
    (M * piLam μ lam z1).submatrix id (bE μ lam h) = M * (piLam μ lam z1).submatrix id (bE μ lam h) := by
  ext b j
  simp only [Matrix.submatrix_apply, id, Matrix.mul_apply]

/-- **`π(z_1) X_λ(z_3) = X_μ(z_1) π(z_1)`** for `y ∈ 𝒳^c` (note lines 289–290): the lower rows of
`Ω X_λ(z_3) = 𝐗 Ω`. -/
theorem psiInv_nested_rel (h : μ ≤ lam) {y : AVar μ ν lam → ℂ} (hy : y ∈ xcSet μ ν lam)
    (d : Dir) :
    piLam μ lam (zOne μ ν lam y) * mulMat lam (zThreeL μ ν lam (psiInv μ ν lam y)) d =
      mulMat μ (zOne μ ν lam y) d * piLam μ lam (zOne μ ν lam y) := by
  have hu := omegaM_unit hy
  have hΩ : omegaM μ ν lam y * lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) d =
      bigM μ ν lam y d * omegaM μ ν lam y := by
    rw [lamBlk_psiInv h hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mul]
  have hrow : ∀ (b : Cell μ) (i : BIdx μ lam),
      omegaM μ ν lam y (.inr b) i = piB μ lam (zOne μ ν lam y) b i :=
    fun b i => wVec_inr μ ν lam y (bcell i) b
  have hB : piB μ lam (zOne μ ν lam y) * lamBlk μ lam (zThreeL μ ν lam (psiInv μ ν lam y)) d =
      mulMat μ (zOne μ ν lam y) d * piB μ lam (zOne μ ν lam y) := by
    ext b j
    have := congrFun (congrFun hΩ (.inr b)) j
    simp only [Matrix.mul_apply, hrow] at this
    rw [Matrix.mul_apply, this, Fintype.sum_sum_type, Matrix.mul_apply]
    simp only [bigM, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add, hrow]
  rw [piB_eq μ lam h, lamBlk_eq μ lam h, Matrix.submatrix_mul_equiv,
    ← mul_piLam_submatrix h] at hB
  exact submatrix_inj (Equiv.refl _) (bE μ lam h) hB

/-- **`Ψ'` maps `𝒳^c` into `nestDom`** (Proposition 2.3 (ii), note lines 284–290). -/
theorem psiInv_mem_nestDom (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {y : AVar μ ν lam → ℂ}
    (hy : y ∈ xcSet μ ν lam) : psiInv μ ν lam y ∈ nestDom μ ν lam := by
  have hz1 : IsChartPoint μ (zOne μ ν lam y) := hy.2.1
  refine ⟨⟨hz1, psiInv_chart h hy, ?_⟩, ?_⟩
  · exact (nested_iff h h0 _ _ hz1 (psiInv_chart h hy)).2 (fun d => psiInv_nested_rel h hy d)
  · rw [ChartNum.gOf_psiInv]
    exact hy.1

/-- **`Ψ ∘ Ψ' = id` on `𝒳^c`** (Proposition 2.3 (ii), note lines 290–291). -/
theorem psi_psiInv (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {y : AVar μ ν lam → ℂ}
    (hy : y ∈ xcSet μ ν lam) : psiMap μ ν lam (psiInv μ ν lam y) = y := by
  have hx := psiInv_mem_nestDom h h0 hy
  have hu := omegaM_unit hy
  have hti : thetaInv μ ν lam (psiInv μ ν lam y) = omegaM μ ν lam y := by
    rw [thetaInv, ChartNum.gOf_psiInv, omegaM_eq]
    rfl
  have ht : theta μ ν lam (psiInv μ ν lam y) = (omegaM μ ν lam y)⁻¹ := by
    rw [← hti]
    exact (Matrix.inv_eq_left_inv (theta_mul_thetaInv hx.2)).symm
  have hB : ∀ d, bigM μ ν lam (psiMap μ ν lam (psiInv μ ν lam y)) d = bigM μ ν lam y d := by
    intro d
    rw [bigM_psi h h0 hx, hti, ht, lamBlk_psiInv h hy]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  funext w
  rcases w with v | v | v | v
  · rfl
  · obtain ⟨⟨d, k, c⟩, hv⟩ := v
    have := congrFun (congrFun (hB d) (.inl k)) (.inr c)
    simp only [bigM, Matrix.fromBlocks_apply₁₂, pqM, dif_pos hv] at this
    exact this
  · obtain ⟨d, k, l⟩ := v
    have := congrFun (congrFun (hB d) (.inl k)) (.inl l)
    simp only [bigM, Matrix.fromBlocks_apply₁₁, xyM] at this
    exact add_left_cancel this
  · rfl

end Backward

/-! ## Part (iii) -/

section PartIII

variable {μ ν lam}

/-- A vector of `ℂ^S ⊕ ℂ^{B_μ}` as a vector of `ℂ^{B_λ}`. -/
def toLam (w : BIdx μ lam → ℂ) : Cell lam → ℂ := fun b => w (toB μ lam b)

theorem mulMat_mulVec_toLam (h : μ ≤ lam) (z : ChartVar lam → ℂ) (d : Dir) (w : BIdx μ lam → ℂ) :
    mulMat lam z d *ᵥ toLam w = toLam (lamBlk μ lam z d *ᵥ w) := by
  funext b
  rw [lamBlk_eq μ lam h, Matrix.submatrix_mulVec_equiv]
  simp only [toLam, Function.comp_apply]
  rw [show (bE μ lam h) (toB μ lam b) = b from (bE μ lam h).apply_symm_apply b]
  rfl

/-- The basis of `I(z_1)/I(z_3)` of note line 293, as an injective linear map from `ℂ^S` to
`ℂ^{B_λ}`: `u ↦ Θ (u, 0)`, the combination with coefficients `u` of the columns of `Θ` indexed
by `S`. -/
def betaMap (x : LVar μ ν lam → ℂ) : (Skew μ lam → ℂ) →ₗ[ℂ] (Cell lam → ℂ) where
  toFun u := toLam (theta μ ν lam x *ᵥ Sum.elim u 0)
  map_add' u u' := by
    have e : (Sum.elim (u + u') 0 : BIdx μ lam → ℂ) = Sum.elim u 0 + Sum.elim u' 0 := by
      funext i; rcases i with i | i <;> simp
    rw [e, Matrix.mulVec_add]
    rfl
  map_smul' a u := by
    have e : (Sum.elim (a • u) 0 : BIdx μ lam → ℂ) = a • Sum.elim u 0 := by
      funext i; rcases i with i | i <;> simp
    rw [e, Matrix.mulVec_smul]
    rfl

theorem betaMap_apply (x : LVar μ ν lam → ℂ) (u : Skew μ lam → ℂ) :
    betaMap x u = toLam (theta μ ν lam x *ᵥ Sum.elim u 0) := rfl

theorem toLam_injective (h : μ ≤ lam) {w w' : BIdx μ lam → ℂ} (hw : toLam w = toLam w') :
    w = w' := by
  funext i
  have := congrFun hw (bE μ lam h i)
  simpa only [toLam, ← bE_symm_apply μ lam h, Equiv.symm_apply_apply] using this

theorem betaMap_injective (h : μ ≤ lam) {x : LVar μ ν lam → ℂ} (hx : (gOf μ ν lam x).det ≠ 0) :
    Function.Injective (betaMap x) := by
  intro u u' huu
  rw [betaMap_apply, betaMap_apply] at huu
  have h1 := toLam_injective h huu
  have h2 := congrArg (fun w => thetaInv μ ν lam x *ᵥ w) h1
  simp only [Matrix.mulVec_mulVec, thetaInv_mul_theta hx, Matrix.one_mulVec] at h2
  funext k
  exact congrFun h2 (.inl k)

theorem thetaInv_mulVec_inr (x : LVar μ ν lam → ℂ) (w : BIdx μ lam → ℂ) (b : Cell μ) :
    (thetaInv μ ν lam x *ᵥ w) (.inr b) = (piB μ lam (zOneL μ ν lam x) *ᵥ w) b := by
  have h1 : ∀ c, piB μ lam (zOneL μ ν lam x) b (.inr c) = (1 : Matrix (Cell μ) (Cell μ) ℂ) b c := by
    intro c
    show piCol μ (zOneL μ ν lam x) c.1 b = _
    rw [piCol_mem μ _ c]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  simp only [thetaInv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, h1]
  rfl

theorem piLam_mulVec_toLam (h : μ ≤ lam) (z1 : ChartVar μ → ℂ) (w : BIdx μ lam → ℂ) :
    piLam μ lam z1 *ᵥ toLam w = piB μ lam z1 *ᵥ w := by
  funext b
  simp only [Matrix.mulVec, dotProduct, toLam]
  rw [← Equiv.sum_comp (bE μ lam h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← bE_symm_apply μ lam h, Equiv.symm_apply_apply]
  rfl

/-- For `μ ⊆ λ` and `det g ≠ 0`, the image of `β` is the kernel of `π(z_1)` in `ℂ^{B_λ}`. -/
theorem mem_range_betaMap (h : μ ≤ lam) {x : LVar μ ν lam → ℂ} (hx : (gOf μ ν lam x).det ≠ 0)
    (v : Cell lam → ℂ) : v ∈ Set.range (betaMap x) ↔ piLam μ lam (zOneL μ ν lam x) *ᵥ v = 0 := by
  set w : BIdx μ lam → ℂ := fun i => v (bE μ lam h i) with hw
  have hvw : toLam w = v := by
    funext b
    simp only [toLam, hw]
    rw [show (bE μ lam h) (toB μ lam b) = b from (bE μ lam h).apply_symm_apply b]
  constructor
  · rintro ⟨u, rfl⟩
    rw [betaMap_apply, piLam_mulVec_toLam h]
    funext b
    rw [← thetaInv_mulVec_inr, Matrix.mulVec_mulVec, thetaInv_mul_theta hx, Matrix.one_mulVec]
    rfl
  · intro hv
    refine ⟨fun k => (thetaInv μ ν lam x *ᵥ w) (.inl k), ?_⟩
    have e : Sum.elim (fun k => (thetaInv μ ν lam x *ᵥ w) (.inl k)) 0 =
        thetaInv μ ν lam x *ᵥ w := by
      funext i
      rcases i with k | b
      · rfl
      · rw [Sum.elim_inr, Pi.zero_apply, thetaInv_mulVec_inr, ← piLam_mulVec_toLam h, hvw, hv]
        rfl
    rw [betaMap_apply, e, Matrix.mulVec_mulVec, theta_mul_thetaInv hx, Matrix.one_mulVec, hvw]

/-- `β (X u) = X_λ(z_3) β u` and `β (Y u) = Y_λ(z_3) β u` (note line 294). -/
theorem betaMap_intertwine (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) (d : Dir) (u : Skew μ lam → ℂ) :
    betaMap x (xyM μ ν lam (psiMap μ ν lam x) d *ᵥ u) =
      mulMat lam (zThreeL μ ν lam x) d *ᵥ betaMap x u := by
  have hLΘ : lamBlk μ lam (zThreeL μ ν lam x) d * theta μ ν lam x =
      theta μ ν lam x * bigM μ ν lam (psiMap μ ν lam x) d := by
    rw [bigM_psi h h0 hx]
    simp only [← Matrix.mul_assoc, theta_mul_thetaInv hx.2, Matrix.one_mul]
  rw [betaMap_apply, betaMap_apply, mulMat_mulVec_toLam h, Matrix.mulVec_mulVec, hLΘ,
    ← Matrix.mulVec_mulVec, mulVec_elim_zero_of_ut (bigM_toBlocks₂₁ μ ν lam _ d),
    bigM_toBlocks₁₁]

theorem phi_eq {z : ChartVar lam → ℂ} (hz : IsChartPoint lam z) (h0' : (0, 0) ∈ lam.cells)
    (f : Plane) :
    ChartBasis.phi hz h0' f = evalPair (mulMat lam z .x) (mulMat lam z .y) f *ᵥ eZeroC lam := by
  rw [ChartBasis.phi_apply, eZeroC_eq lam h0']
  rfl

theorem phi_mul {z : ChartVar lam → ℂ} (hz : IsChartPoint lam z) (h0' : (0, 0) ∈ lam.cells)
    (f g : Plane) :
    ChartBasis.phi hz h0' (f * g) =
      evalPair (mulMat lam z .x) (mulMat lam z .y) f *ᵥ ChartBasis.phi hz h0' g := by
  rw [ChartBasis.phi_apply, ChartBasis.phi_apply, map_mul, ← Matrix.mulVec_mulVec]
  rfl

theorem phi_surjective {z : ChartVar lam → ℂ} (hz : IsChartPoint lam z) (h0' : (0, 0) ∈ lam.cells)
    (v : Cell lam → ℂ) : ∃ g, ChartBasis.phi hz h0' g = v :=
  ⟨_, ChartBasis.phi_sum hz h0' v⟩

/-- The image of `β` is the image of `I(z_1)` in `ℂ[x, y]/I(z_3) = ℂ^{B_λ}`. -/
theorem mem_range_betaMap_iff_phi (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) (g : Plane) :
    ChartBasis.phi (hx.1.2.1 : IsChartPoint lam (zThreeL μ ν lam x))
        (YoungDiagram.cells_subset_iff.2 h h0) g ∈ Set.range (betaMap x) ↔
      g ∈ pointIdeal μ (zOneL μ ν lam x) := by
  have hz1 : IsChartPoint μ (zOneL μ ν lam x) := hx.1.1
  rw [mem_range_betaMap h hx.2, piLam_phi hz1 hx.1.2.1 h0 _ hx.1.2.2,
    ChartBasis.mem_pointIdeal_iff hz1 h0]

/-- **Proposition 2.3 (iii)** (note lines 260–261, proof lines 292–294). For `μ ⊆ λ`,
`(0, 0) ∈ μ` and `x ∈ nestDom μ ν lam`, there is an injective linear map
`β : (Skew μ lam → ℂ) → (Cell lam → ℂ)` whose range is the set of the vectors `f(X, Y) e_0` with
`f` in `pointIdeal μ (zOneL μ ν lam x)`, where `X`, `Y` are the matrices
`mulMat lam (zThreeL μ ν lam x) d` for `d = .x, .y` and `e_0 = eZeroC lam` (`evalPair`), and `β`
sends `xyM μ ν lam (psiMap μ ν lam x) d` to `mulMat lam (zThreeL μ ν lam x) d`:
`β (xyM … d *ᵥ u) = mulMat … d *ᵥ β u` for both directions `d`. -/
theorem exists_basis (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) :
    ∃ β : (Skew μ lam → ℂ) →ₗ[ℂ] (Cell lam → ℂ),
      Function.Injective β ∧
      Set.range β = {v | ∃ f ∈ pointIdeal μ (zOneL μ ν lam x),
        evalPair (mulMat lam (zThreeL μ ν lam x) .x) (mulMat lam (zThreeL μ ν lam x) .y) f *ᵥ
          eZeroC lam = v} ∧
      ∀ (d : Dir) (u : Skew μ lam → ℂ),
        β (xyM μ ν lam (psiMap μ ν lam x) d *ᵥ u) = mulMat lam (zThreeL μ ν lam x) d *ᵥ β u := by
  have hz3 : IsChartPoint lam (zThreeL μ ν lam x) := hx.1.2.1
  have h0' : (0, 0) ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h h0
  refine ⟨betaMap x, betaMap_injective h hx.2, ?_, betaMap_intertwine h h0 hx⟩
  ext v
  constructor
  · intro hv
    obtain ⟨g, rfl⟩ := phi_surjective hz3 h0' v
    exact ⟨g, (mem_range_betaMap_iff_phi h h0 hx g).1 hv, (phi_eq hz3 h0' g).symm⟩
  · rintro ⟨f, hf, rfl⟩
    rw [← phi_eq hz3 h0']
    exact (mem_range_betaMap_iff_phi h h0 hx f).2 hf

/-- **The annihilator of `(X, Y)`**: `f(X, Y) = 0` exactly when `f I(z_1) ⊆ I(z_3)`, for
`y = Ψ(z_1, z_2, z_3, g)` with `(z_1, z_3) ∈ N`. This is what (iii) gives for the proof of (iv). -/
theorem evalPair_eq_zero_iff (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ nestDom μ ν lam) (f : Plane) :
    evalPair (xyM μ ν lam (psiMap μ ν lam x) .x) (xyM μ ν lam (psiMap μ ν lam x) .y) f = 0 ↔
      ∀ g ∈ pointIdeal μ (zOneL μ ν lam x), f * g ∈ pointIdeal lam (zThreeL μ ν lam x) := by
  have hz3 : IsChartPoint lam (zThreeL μ ν lam x) := hx.1.2.1
  have h0' : (0, 0) ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h h0
  have hint : ∀ u, betaMap x (evalPair (xyM μ ν lam (psiMap μ ν lam x) .x)
      (xyM μ ν lam (psiMap μ ν lam x) .y) f *ᵥ u) =
      evalPair (mulMat lam (zThreeL μ ν lam x) .x) (mulMat lam (zThreeL μ ν lam x) .y) f *ᵥ
        betaMap x u :=
    intertwine_lin_evalPair (betaMap x) (betaMap_intertwine h h0 hx .x)
      (betaMap_intertwine h h0 hx .y) f
  constructor
  · intro hf g hg
    obtain ⟨u, hu⟩ : ∃ u, betaMap x u = ChartBasis.phi hz3 h0' g :=
      (mem_range_betaMap_iff_phi h h0 hx g).2 hg
    rw [ChartBasis.mem_pointIdeal_iff hz3 h0', phi_mul, ← hu, ← hint, hf, Matrix.zero_mulVec,
      map_zero]
  · intro hf
    apply matrix_eq_of_mulVec
    intro c
    rw [Matrix.zero_mulVec]
    obtain ⟨g, hg⟩ := phi_surjective hz3 h0' (betaMap x (Pi.single c 1))
    have hgI : g ∈ pointIdeal μ (zOneL μ ν lam x) :=
      (mem_range_betaMap_iff_phi h h0 hx g).1 ⟨_, hg.symm⟩
    apply betaMap_injective h hx.2
    rw [hint, ← hg, ← phi_mul, map_zero]
    exact (ChartBasis.mem_pointIdeal_iff hz3 h0' _).1 (hf g hgI)

end PartIII

/-! ## Part (iv) -/

section PartIV

variable {μ ν lam}

theorem matAt_eq (y : AVar μ ν lam → ℂ) (d : Dir) :
    Window.matAt (fun v => y (.inr (.inr v))) d = xyM μ ν lam y d := rfl

theorem evalPair_mulVec_mem_span {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (f : Plane) (v : n → ℂ) :
    evalPair A B f *ᵥ v ∈ Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (A ^ p.1 * B ^ p.2) *ᵥ v) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [ChartBasis.evalPair_monomial, Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(d 0, d 1), rfl⟩)
  | add p q hp hq =>
    rw [ChartBasis.evalPair_add, Matrix.add_mulVec]
    exact Submodule.add_mem _ hp hq

theorem span_evalPair_eq_zero {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hc : A * B = B * A) (f : Plane) :
    f ∈ Ideal.span {g | evalPair A B g = 0} ↔ evalPair A B f = 0 := by
  have e : Ideal.span {g | evalPair A B g = 0} = RingHom.ker (ChartBasis.evalHom hc) := by
    rw [← Ideal.span_eq (RingHom.ker (ChartBasis.evalHom hc))]
    rfl
  rw [e, RingHom.mem_ker]
  rfl

theorem exists_add_eq_one {I J : Ideal Plane} (hIJ : I ⊔ J = ⊤) :
    ∃ a ∈ I, ∃ b ∈ J, a + b = 1 := by
  have h1 : (1 : Plane) ∈ I ⊔ J := by rw [hIJ]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  exact ⟨a, ha, b, hb, hab⟩

theorem unionGL_subset_nestDom {x : LVar μ ν lam → ℂ} (hx : x ∈ unionGL μ ν lam) :
    x ∈ nestDom μ ν lam := by
  obtain ⟨⟨hz1, -, hz3, -, hI⟩, hdet⟩ := hx
  refine ⟨⟨hz1, hz3, ?_⟩, hdet⟩
  show pointIdeal lam (zThreeL μ ν lam x) ≤ pointIdeal μ (zOneL μ ν lam x)
  have hI' : pointIdeal lam (zThreeL μ ν lam x) =
      pointIdeal μ (zOneL μ ν lam x) ⊓ pointIdeal ν (zTwoL μ ν lam x) := hI
  rw [hI']
  exact inf_le_left

/-- **`Ψ(𝔏°_T × GL_S) ⊆ Π°_dis`** (note lines 297–300). -/
theorem psi_mem_piDis (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {x : LVar μ ν lam → ℂ}
    (hx : x ∈ unionGL μ ν lam) : psiMap μ ν lam x ∈ piDisSet μ ν lam := by
  have hn := unionGL_subset_nestDom hx
  obtain ⟨⟨-, hz2, hz3, hcop, hI⟩, -⟩ := hx
  have hz2' : IsChartPoint ν (zTwoL μ ν lam x) := hz2
  have hz3' : IsChartPoint lam (zThreeL μ ν lam x) := hz3
  have hcop' : pointIdeal μ (zOneL μ ν lam x) ⊔ pointIdeal ν (zTwoL μ ν lam x) = ⊤ := hcop
  have hI' : pointIdeal lam (zThreeL μ ν lam x) =
      pointIdeal μ (zOneL μ ν lam x) ⊓ pointIdeal ν (zTwoL μ ν lam x) := hI
  have h0' : (0, 0) ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h h0
  obtain ⟨hdetG, hz1, hE, hxy⟩ := psi_mem_xc h h0 hn
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_eq_one hcop'
  set X := xyM μ ν lam (psiMap μ ν lam x) .x
  set Y := xyM μ ν lam (psiMap μ ν lam x) .y
  -- the annihilator of `(X, Y)` is `I(z_2)`
  have hann : ∀ f, evalPair X Y f = 0 ↔ f ∈ pointIdeal ν (zTwoL μ ν lam x) := by
    intro f
    rw [evalPair_eq_zero_iff h h0 hn]
    constructor
    · intro hf
      have e : f = f * a + f * b := by rw [← mul_add, hab, mul_one]
      rw [e]
      refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hb)
      have := hf a ha
      rw [hI'] at this
      exact this.2
    · intro hf g hg
      rw [hI']
      exact ⟨Ideal.mul_mem_left _ _ hg, Ideal.mul_mem_right _ _ hf⟩
  refine ⟨⟨hdetG, hz1, hE, ?_, ?_, hz2', ?_⟩, hcop'⟩
  · exact hxy
  · -- cyclic: the image of `a` in `I(z_1)/I(z_3)` generates it
    obtain ⟨v0, hv0⟩ : ∃ v0, betaMap x v0 = ChartBasis.phi hz3' h0' a :=
      (mem_range_betaMap_iff_phi h h0 hn a).2 ha
    refine ⟨v0, ?_⟩
    rw [eq_top_iff]
    intro u _
    obtain ⟨g, hg⟩ := phi_surjective hz3' h0' (betaMap x u)
    have hgI : g ∈ pointIdeal μ (zOneL μ ν lam x) :=
      (mem_range_betaMap_iff_phi h h0 hn g).1 ⟨_, hg.symm⟩
    have hgb : g * b ∈ pointIdeal lam (zThreeL μ ν lam x) := by
      rw [hI']
      exact ⟨Ideal.mul_mem_right _ _ hgI, Ideal.mul_mem_left _ _ hb⟩
    have hu : u = evalPair X Y g *ᵥ v0 := by
      apply betaMap_injective h hn.2
      rw [intertwine_lin_evalPair (betaMap x) (betaMap_intertwine h h0 hn .x)
        (betaMap_intertwine h h0 hn .y), hv0, ← phi_mul, ← hg]
      have e : g = g * a + g * b := by rw [← mul_add, hab, mul_one]
      conv_lhs => rw [e]
      rw [map_add, (ChartBasis.mem_pointIdeal_iff hz3' h0' _).1 hgb, add_zero]
    rw [hu]
    exact evalPair_mulVec_mem_span X Y g v0
  · show pointIdeal ν (zTwoL μ ν lam x) = Ideal.span {f | evalPair X Y f = 0}
    ext f
    rw [span_evalPair_eq_zero hxy, hann]

/-- **`Π°_dis ⊆ Ψ(𝔏°_T × GL_S)`** (note lines 300–303). -/
theorem psiInv_mem_unionGL (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) {y : AVar μ ν lam → ℂ}
    (hy : y ∈ piDisSet μ ν lam) : psiInv μ ν lam y ∈ unionGL μ ν lam := by
  obtain ⟨⟨hdetG, hz1, hE, hA⟩, hcop⟩ := hy
  obtain ⟨hxy0, -, hz2, hann⟩ := hA
  have hxy : xyM μ ν lam y .x * xyM μ ν lam y .y = xyM μ ν lam y .y * xyM μ ν lam y .x := hxy0
  have hxc : y ∈ xcSet μ ν lam := ⟨hdetG, hz1, hE, hxy⟩
  have hn := psiInv_mem_nestDom h h0 hxc
  have hpsi := psi_psiInv h h0 hxc
  set x := psiInv μ ν lam y with hxdef
  have hz2' : IsChartPoint ν (zTwoL μ ν lam x) := hz2
  have hcop' : pointIdeal μ (zOneL μ ν lam x) ⊔ pointIdeal ν (zTwoL μ ν lam x) = ⊤ := hcop
  have hX : ∀ d, xyM μ ν lam (psiMap μ ν lam x) d = xyM μ ν lam y d := fun d => by rw [hpsi]
  have hann' : ∀ f, f ∈ pointIdeal ν (zTwoL μ ν lam x) ↔
      evalPair (xyM μ ν lam (psiMap μ ν lam x) .x) (xyM μ ν lam (psiMap μ ν lam x) .y) f = 0 := by
    intro f
    have e : pointIdeal ν (zTwoL μ ν lam x) =
        Ideal.span {f | evalPair (xyM μ ν lam y .x) (xyM μ ν lam y .y) f = 0} := hann
    rw [e, span_evalPair_eq_zero hxy, hX, hX]
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_eq_one hcop'
  refine ⟨⟨hn.1.1, hz2', hn.1.2.1, hcop', ?_⟩, hn.2⟩
  show pointIdeal lam (zThreeL μ ν lam x) =
    pointIdeal μ (zOneL μ ν lam x) ⊓ pointIdeal ν (zTwoL μ ν lam x)
  apply le_antisymm
  · refine le_inf hn.1.2.2 fun f hf => ?_
    rw [hann', evalPair_eq_zero_iff h h0 hn]
    intro g _
    exact Ideal.mul_mem_right _ _ hf
  · rintro f ⟨hf1, hf2⟩
    have e : f = f * a + b * f := by rw [mul_comm b f, ← mul_add, hab, mul_one]
    rw [e]
    refine Ideal.add_mem _ ?_ ?_
    · exact (evalPair_eq_zero_iff h h0 hn f).1 ((hann' f).1 hf2) a ha
    · exact (evalPair_eq_zero_iff h h0 hn b).1 ((hann' b).1 hb) f hf1

/-- **Proposition 2.3 (iv)** (note line 262, proof lines 295–304). For `μ ⊆ λ` with `(0, 0) ∈ μ`,
the image of `unionGL μ ν lam` under `psiMap` is `piDisSet μ ν lam`. -/
theorem image_unionGL (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) :
    psiMap μ ν lam '' unionGL μ ν lam = piDisSet μ ν lam := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact psi_mem_piDis h h0 hx
  · intro hy
    refine ⟨psiInv μ ν lam y, psiInv_mem_unionGL h h0 hy, ?_⟩
    obtain ⟨⟨hdetG, hz1, hE, hA⟩, -⟩ := hy
    exact psi_psiInv h h0 ⟨hdetG, hz1, hE, hA.1⟩

end PartIV

end ChartNest

/- Proof (source). Note, Proposition 2.3 (lines 251–304). In TeX, with
$\pi = \pi(z_1)$, $X_\lambda = X_\lambda(z_3)$ written in the basis of $\mathbb C^{B_\lambda}$
ordered as $S$, then $B_\mu$:

(i) If $\pi X_\lambda = X_\mu \pi$ and $\pi Y_\lambda = Y_\mu\pi$, then
$\pi f(X_\lambda, Y_\lambda) = f(X_\mu, Y_\mu)\pi$, so for $f \in I(z_3)$:
$f(X_\mu,Y_\mu)e_0 = f(X_\mu,Y_\mu)\pi e_0 = \pi f(X_\lambda, Y_\lambda)e_0 = 0$, and
$f \in I(z_1)$. Conversely, if $I(z_3) \subseteq I(z_1)$, then
$\pi\,(g(X_\lambda,Y_\lambda)e_0) = g(X_\mu,Y_\mu)e_0$ for every $g$: with
$g(X_\lambda,Y_\lambda)e_0 = \sum_c v_c e_c$, the polynomial $g - \sum_c v_c m_c$ lies in
$I(z_3) \subseteq I(z_1)$. Applying this to $g = m_c$ and $g = x\,m_c$ gives
$\pi X_\lambda e_c = X_\mu \pi e_c$.

(ii) With $\Theta^{-1} = \begin{pmatrix} g & 0\\ \pi_S & 1\end{pmatrix}$, the lower rows of
$\Theta^{-1}$ are $\pi$, and the two block equations of $\pi X_\lambda = X_\mu \pi$ give
$\mathbf X = \Theta^{-1}X_\lambda\Theta$ at $y = \Psi(z_1,z_2,z_3,g)$ (the columns $c$ of
$X^{S\mu}$ with $xc \in B_\mu$ vanish). So $\mathbf X$, $\mathbf Y$ commute, and $XY = YX$ and
$\mathcal E = 0$ by (2.3). Since $\Theta e_0 = e_0$ and $m_b(X_\lambda,Y_\lambda)e_0 = e_b$, the
vectors $w_b$ are $\Theta^{-1}e_b$. So $\Omega = \Theta^{-1}$, $G = g$ and
$\Omega^{-1}\mathbf X\Omega = X_\lambda$, that is $\Psi'\Psi = \mathrm{id}$. Conversely, for
$y \in \mathcal X^c$, $\mathbf X w_b = w_{xb}$ and $\mathbf Y w_b = w_{yb}$, and the $w_b$ are a
basis ($\det\Omega = \det G \neq 0$), so $\Omega^{-1}\mathbf X\Omega = X_\lambda(z_3)$ for the
$z_3$ of $\Psi'(y)$, and these matrices commute. The lower rows of
$\Omega X_\lambda = \mathbf X\Omega$ give $\pi X_\lambda = X_\mu\pi$, so $(z_1, z_3) \in N$ by
(i). With $g = G$, $\Theta^{-1} = \Omega$, so $\Psi\Psi'(y) = y$ by the first part.

(iii) $\beta(u) := \Theta(u, 0)$. It is injective, $\beta(Xu) = X_\lambda\beta(u)$ because
$X_\lambda\Theta = \Theta\mathbf X$ and $\mathbf X$ is block upper triangular, and its image is the
kernel of $\pi$ (the lower rows of $\Theta^{-1}$), which by (i) is the set of the
$g(X_\lambda,Y_\lambda)e_0$ with $g \in I(z_1)$.

(iv) By (iii), $f(X, Y) = 0$ exactly when $f\,I(z_1) \subseteq I(z_3)$. If
$I(z_3) = I(z_1) \cap I(z_2)$ and $a + b = 1$ with $a \in I(z_1)$, $b \in I(z_2)$, this holds
exactly when $f \in I(z_2)$, and the image of $a$ generates $I(z_1)/I(z_3)$: for $g \in I(z_1)$,
$g - ga = gb \in I(z_3)$. So $(X, Y, z_2) \in \mathcal A^\circ_T$ and
$\Psi(z_1,z_2,z_3,g) \in \Pi^\circ_{\rm dis}$. Conversely, for $y \in \Pi^\circ_{\rm dis}$ and
$x = \Psi'(y)$: $f \in I(z_3)$ gives $f\,I(z_1) \subseteq I(z_3)$, so $f(X,Y) = 0$ and
$f \in I(z_2)$. An $f \in I(z_1) \cap I(z_2)$ is $fa + bf$ with $fa, bf \in I(z_3)$.
So $I(z_3) = I(z_1) \cap I(z_2)$.

Departures from the note. (iii) is stated in the model $\mathbb C[x,y]/I(z_3) = \mathbb C^{B_\lambda}$
of the chart, as an injective linear map onto the image of $I(z_1)$. In (iv) the inclusion
$I(z_1) \cap I(z_2) \subseteq I(z_3)$ is proved with $f = fa + bf$ instead of
$I(z_1)\cap I(z_2) = I(z_1)I(z_2)$ and the comparison of colengths, so the hypothesis
$|\lambda| = |\mu| + |\nu|$ is not needed. -/
/-- **Proposition 2.3** (`NestedChart`), all four parts, for `μ ⊆ λ` and `μ ≠ ∅`. (i) The nesting
`I(z_3) ⊆ I(z_1)` holds exactly when `π X_λ = X_μ π` and `π Y_λ = Y_μ π` (`nested_iff`). (ii) `Ψ`
and `Ψ'` are mutually inverse between `nestDom` and `𝒳^c`. (iii) The matrices `X`, `Y` of
`Ψ(z_1, z_2, z_3, g)` are the matrices of `x`, `y` on `I(z_1)/I(z_3)` in a basis
(`exists_basis`). (iv) `Ψ(𝔏°_T × GL_S) = Π°_dis` (`image_unionGL`). -/
theorem nestedChart : NestedChart := by
  intro μ ν lam h h0
  exact ⟨ChartNest.nested_iff h h0,
    fun x hx => ⟨ChartNest.psi_mem_xc h h0 hx, ChartNest.psiInv_psi h h0 hx⟩,
    fun y hy => ⟨ChartNest.psiInv_mem_nestDom h h0 hy, ChartNest.psi_psiInv h h0 hy⟩,
    fun x hx => ChartNest.exists_basis h h0 hx, ChartNest.image_unionGL h h0⟩

end

end WGA

end UnionCorr
