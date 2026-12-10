import StanleyConj.WGAChartDefs
import StanleyConj.WGAChartCount
import StanleyConj.UnionChartBasis

/-!
# The matrices `𝐗`, `𝐘`, the vectors `w_b`, the matrix `Ω`, and Lemma 2.1

`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026, ours and
unpublished), §2 (lines 174–216). Notation (`𝐗`, `𝐘`, `w_b`, `Ω`, `B_μ`, `π_b`,
`G`, `ℰ`, `B°`, `𝔸`) as in `WGAChartDefs.lean`.
* Block upper triangular matrices (`ut_mul`, `ut_pow`, `ut_cellMat`, `ut_evalPair`).
* The columns of `𝐗`, `𝐘` in the places of `B_μ` (`bigM_mulVec_single`).
* `w_b = e_b` for `b ∈ B_μ` (`wVec_mem`), `𝐗 w_b = w_{xb}` (`wVec_step_x`), and `𝐘 w_b = w_{yb}`
  when `𝐗`, `𝐘` commute (`wVec_step_y`). The lower part of `w_b` is `π_b` (`wVec_inr`).
* `Ω = [[G, 0], [π_S, 1]]` (`omegaM_eq`) and formula (2.3) for `[𝐗, 𝐘]` (`bigM_comm_sub`).
* Lemma 2.1 (`trivialColumns`).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## Block upper triangular matrices -/

section Blocks

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem eq_fromBlocks_of_toBlocks₂₁ {P : Matrix (m ⊕ n) (m ⊕ n) R} (hP : P.toBlocks₂₁ = 0) :
    P = Matrix.fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ 0 P.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks P, hP]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toBlocks₁₁_add (P Q : Matrix (m ⊕ n) (m ⊕ n) R) :
    (P + Q).toBlocks₁₁ = P.toBlocks₁₁ + Q.toBlocks₁₁ := Matrix.ext fun _ _ => rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toBlocks₂₁_add (P Q : Matrix (m ⊕ n) (m ⊕ n) R) :
    (P + Q).toBlocks₂₁ = P.toBlocks₂₁ + Q.toBlocks₂₁ := Matrix.ext fun _ _ => rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toBlocks₂₂_add (P Q : Matrix (m ⊕ n) (m ⊕ n) R) :
    (P + Q).toBlocks₂₂ = P.toBlocks₂₂ + Q.toBlocks₂₂ := Matrix.ext fun _ _ => rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toBlocks₁₁_smul (a : R) (P : Matrix (m ⊕ n) (m ⊕ n) R) :
    (a • P).toBlocks₁₁ = a • P.toBlocks₁₁ := Matrix.ext fun _ _ => rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toBlocks₂₁_smul (a : R) (P : Matrix (m ⊕ n) (m ⊕ n) R) :
    (a • P).toBlocks₂₁ = a • P.toBlocks₂₁ := Matrix.ext fun _ _ => rfl

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
theorem toBlocks₂₂_smul (a : R) (P : Matrix (m ⊕ n) (m ⊕ n) R) :
    (a • P).toBlocks₂₂ = a • P.toBlocks₂₂ := Matrix.ext fun _ _ => rfl

omit [DecidableEq m] [DecidableEq n] in
/-- A product of block upper triangular matrices is block upper triangular, and its diagonal
blocks are the products of the diagonal blocks. -/
theorem ut_mul {P Q : Matrix (m ⊕ n) (m ⊕ n) R} (hP : P.toBlocks₂₁ = 0)
    (hQ : Q.toBlocks₂₁ = 0) :
    (P * Q).toBlocks₂₁ = 0 ∧ (P * Q).toBlocks₁₁ = P.toBlocks₁₁ * Q.toBlocks₁₁ ∧
      (P * Q).toBlocks₂₂ = P.toBlocks₂₂ * Q.toBlocks₂₂ := by
  rw [eq_fromBlocks_of_toBlocks₂₁ hP, eq_fromBlocks_of_toBlocks₂₁ hQ, Matrix.fromBlocks_multiply]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁,
      Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

omit [Fintype m] [Fintype n] in
theorem ut_one :
    (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0 ∧
      (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₁₁ = 1 ∧
      (1 : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₂ = 1 := by
  rw [← Matrix.fromBlocks_one]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂, and_self]

/-- Every power `P^k` of a block upper triangular matrix `P` is block upper triangular, with
diagonal blocks the `k`-th powers of the diagonal blocks of `P`. -/
theorem ut_pow {P : Matrix (m ⊕ n) (m ⊕ n) R} (hP : P.toBlocks₂₁ = 0) (k : ℕ) :
    (P ^ k).toBlocks₂₁ = 0 ∧ (P ^ k).toBlocks₁₁ = P.toBlocks₁₁ ^ k ∧
      (P ^ k).toBlocks₂₂ = P.toBlocks₂₂ ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using ut_one
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ut_mul ih.1 hP
    rw [pow_succ, pow_succ, pow_succ]
    exact ⟨h1, h2.trans (by rw [ih.2.1]), h3.trans (by rw [ih.2.2])⟩

/-- For block upper triangular `P`, `Q` and a cell `b = (r, c)`, `m_b(P, Q) = P^c Q^r` is block
upper triangular, with diagonal blocks `m_b` of the diagonal blocks of `P` and `Q`. -/
theorem ut_cellMat {P Q : Matrix (m ⊕ n) (m ⊕ n) R} (hP : P.toBlocks₂₁ = 0)
    (hQ : Q.toBlocks₂₁ = 0) (b : ℕ × ℕ) :
    (cellMat P Q b).toBlocks₂₁ = 0 ∧
      (cellMat P Q b).toBlocks₁₁ = cellMat P.toBlocks₁₁ Q.toBlocks₁₁ b ∧
      (cellMat P Q b).toBlocks₂₂ = cellMat P.toBlocks₂₂ Q.toBlocks₂₂ b := by
  obtain ⟨a1, a2, a3⟩ := ut_pow hP b.2
  obtain ⟨b1, b2, b3⟩ := ut_pow hQ b.1
  obtain ⟨c1, c2, c3⟩ := ut_mul a1 b1
  refine ⟨c1, ?_, ?_⟩
  · rw [cellMat, c2, a2, b2]; rfl
  · rw [cellMat, c3, a3, b3]; rfl

/-- For block upper triangular `P`, `Q` and a polynomial `f` in two variables, `f(P, Q)` is block
upper triangular, with diagonal blocks `f` evaluated at the diagonal blocks of `P` and `Q`. -/
theorem ut_evalPair {P Q : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hP : P.toBlocks₂₁ = 0)
    (hQ : Q.toBlocks₂₁ = 0) (f : Plane) :
    (evalPair P Q f).toBlocks₂₁ = 0 ∧
      (evalPair P Q f).toBlocks₁₁ = evalPair P.toBlocks₁₁ Q.toBlocks₁₁ f ∧
      (evalPair P Q f).toBlocks₂₂ = evalPair P.toBlocks₂₂ Q.toBlocks₂₂ f := by
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    obtain ⟨a1, a2, a3⟩ := ut_pow hP (d 0)
    obtain ⟨b1, b2, b3⟩ := ut_pow hQ (d 1)
    obtain ⟨c1, c2, c3⟩ := ut_mul a1 b1
    simp only [ChartBasis.evalPair_monomial, toBlocks₁₁_smul, toBlocks₂₁_smul, toBlocks₂₂_smul,
      c1, c2, c3, a2, a3, b2, b3, smul_zero, and_self]
  | add p q hp hq =>
    simp only [ChartBasis.evalPair_add, toBlocks₁₁_add, toBlocks₂₁_add, toBlocks₂₂_add, hp.1,
      hp.2.1, hp.2.2, hq.1, hq.2.1, hq.2.2, add_zero, and_self]

omit [DecidableEq m] [DecidableEq n] in
theorem mulVec_elim_zero_inl (P : Matrix (m ⊕ n) (m ⊕ n) R) (u : m → R) (i : m) :
    (P *ᵥ Sum.elim u 0) (.inl i) = (P.toBlocks₁₁ *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.toBlocks₁₁, Matrix.of_apply]

omit [DecidableEq m] [DecidableEq n] in
theorem mulVec_elim_zero_inr (P : Matrix (m ⊕ n) (m ⊕ n) R) (u : m → R) (i : n) :
    (P *ᵥ Sum.elim u 0) (.inr i) = (P.toBlocks₂₁ *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.toBlocks₂₁, Matrix.of_apply]

omit [DecidableEq m] [DecidableEq n] in
/-- A block upper triangular matrix maps `ℂ^m ⊕ 0` into itself, by its first diagonal block. -/
theorem mulVec_elim_zero_of_ut {P : Matrix (m ⊕ n) (m ⊕ n) R} (hP : P.toBlocks₂₁ = 0)
    (u : m → R) : P *ᵥ Sum.elim u 0 = Sum.elim (P.toBlocks₁₁ *ᵥ u) 0 := by
  funext i
  rcases i with i | i
  · exact mulVec_elim_zero_inl P u i
  · rw [mulVec_elim_zero_inr, hP, Matrix.zero_mulVec]; rfl

omit [DecidableEq m] [DecidableEq n] in
theorem mulVec_inr_of_ut {P : Matrix (m ⊕ n) (m ⊕ n) R} (hP : P.toBlocks₂₁ = 0)
    (v : m ⊕ n → R) (i : n) : (P *ᵥ v) (.inr i) = (P.toBlocks₂₂ *ᵥ (v ∘ Sum.inr)) i := by
  have h0 : ∀ j, P (.inr i) (.inl j) = 0 := fun j => congrFun (congrFun hP i) j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, h0, zero_mul,
    Finset.sum_const_zero, zero_add, Matrix.toBlocks₂₂, Matrix.of_apply, Function.comp_apply]

end Blocks

/-! ## Monomials of matrices applied to `e_0` -/

/-- If `A` and `B` move the basis vector of a cell `c` of `ρ` to that of `xc` and `yc` whenever
these lie in `ρ`, then `m_b(A, B) e_{(0,0)} = e_b` for `b ∈ ρ`. -/
theorem cellMat_mulVec_single {n : Type*} [Fintype n] [DecidableEq n] (ρ : YoungDiagram)
    (ι : Cell ρ → n) (A B : Matrix n n R)
    (hA : ∀ (c : Cell ρ) (h : step .x c.1 ∈ ρ.cells),
      A *ᵥ Pi.single (ι c) 1 = Pi.single (ι ⟨step .x c.1, h⟩) 1)
    (hB : ∀ (c : Cell ρ) (h : step .y c.1 ∈ ρ.cells),
      B *ᵥ Pi.single (ι c) 1 = Pi.single (ι ⟨step .y c.1, h⟩) 1)
    (b : Cell ρ) (h0 : (0, 0) ∈ ρ.cells) :
    cellMat A B b.1 *ᵥ Pi.single (ι ⟨(0, 0), h0⟩) 1 = Pi.single (ι b) 1 := by
  obtain ⟨⟨i, j⟩, hb⟩ := b
  have hy : ∀ k (hk : (k, 0) ∈ ρ.cells),
      B ^ k *ᵥ Pi.single (ι ⟨(0, 0), h0⟩) 1 = Pi.single (ι ⟨(k, 0), hk⟩) 1 := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      intro hk
      have hk' : (k, 0) ∈ ρ.cells := ρ.up_left_mem (Nat.le_succ k) le_rfl hk
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih hk']
      exact hB ⟨(k, 0), hk'⟩ hk
  have hx : ∀ l (hl : (i, l) ∈ ρ.cells),
      A ^ l *ᵥ Pi.single (ι ⟨(i, 0), ρ.up_left_mem le_rfl (Nat.zero_le l) hl⟩) 1 =
        Pi.single (ι ⟨(i, l), hl⟩) 1 := by
    intro l
    induction l with
    | zero => intro _; rw [pow_zero, Matrix.one_mulVec]
    | succ l ih =>
      intro hl
      have hl' : (i, l) ∈ ρ.cells := ρ.up_left_mem le_rfl (Nat.le_succ l) hl
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih hl']
      exact hA ⟨(i, l), hl'⟩ hl
  show (A ^ j * B ^ i) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, hy i (ρ.up_left_mem le_rfl (Nat.zero_le j) hb)]
  exact hx j hb

/-- The column of `X_ρ(z)` or `Y_ρ(z)` of a cell `c` with `step d c ∈ ρ` is `e_{step d c}`. -/
theorem mulMat_mulVec_single' (ρ : YoungDiagram) (z : ChartVar ρ → R) (d : Dir) (c : Cell ρ)
    (h : step d c.1 ∈ ρ.cells) :
    mulMat ρ z d *ᵥ Pi.single c 1 = Pi.single ⟨step d c.1, h⟩ 1 := by
  rw [Matrix.mulVec_single]
  funext b
  simp [mulMat, h, Pi.single_apply, Subtype.ext_iff]

/-- For `(0, 0) ∈ μ`, `e_0` is the basis vector of `ℂ^{B_μ}` at the cell `(0, 0)`. -/
theorem eZeroC_eq (μ : YoungDiagram) (h0 : (0, 0) ∈ μ.cells) :
    (eZeroC μ : Cell μ → R) = Pi.single ⟨(0, 0), h0⟩ 1 := by
  funext c
  simp [eZeroC, Pi.single_apply, Subtype.ext_iff]

/-- `m_b(X_ρ(z), Y_ρ(z)) e_0 = e_b` for `b ∈ ρ`, for every point `z` of the chart space. -/
theorem piCol_mem (ρ : YoungDiagram) (z : ChartVar ρ → R) (b : Cell ρ) :
    piCol ρ z b.1 = Pi.single b 1 := by
  have h0 : (0, 0) ∈ ρ.cells := ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) b.2
  rw [piCol, eZeroC_eq ρ h0]
  exact cellMat_mulVec_single ρ id _ _ (fun c h => mulMat_mulVec_single' ρ z .x c h)
    (fun c h => mulMat_mulVec_single' ρ z .y c h) b h0

/-! ## `𝐗`, `𝐘`, `w_b` and `Ω` -/

section BigM

variable (μ ν lam : YoungDiagram)

theorem bigM_toBlocks₁₁ (y : AVar μ ν lam → R) (d : Dir) :
    (bigM μ ν lam y d).toBlocks₁₁ = xyM μ ν lam y d := Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

theorem bigM_toBlocks₁₂ (y : AVar μ ν lam → R) (d : Dir) :
    (bigM μ ν lam y d).toBlocks₁₂ = pqM μ ν lam y d := Matrix.toBlocks_fromBlocks₁₂ _ _ _ _

theorem bigM_toBlocks₂₁ (y : AVar μ ν lam → R) (d : Dir) :
    (bigM μ ν lam y d).toBlocks₂₁ = 0 := Matrix.toBlocks_fromBlocks₂₁ _ _ _ _

theorem bigM_toBlocks₂₂ (y : AVar μ ν lam → R) (d : Dir) :
    (bigM μ ν lam y d).toBlocks₂₂ = mulMat μ (zOne μ ν lam y) d :=
  Matrix.toBlocks_fromBlocks₂₂ _ _ _ _

/-- The column of `𝐗` (or `𝐘`) of a cell `c ∈ B_μ` with `xc ∈ B_μ` (or `yc ∈ B_μ`) is `e_{xc}`
(or `e_{yc}`): the column `c` of `P̃` (or `Q̃`) is `0`. -/
theorem bigM_mulVec_single (y : AVar μ ν lam → R) (d : Dir) (c : Cell μ)
    (h : step d c.1 ∈ μ.cells) :
    bigM μ ν lam y d *ᵥ Pi.single (.inr c) 1 = Pi.single (.inr ⟨step d c.1, h⟩) 1 := by
  rw [Matrix.mulVec_single]
  funext i
  rcases i with k | b
  · simp [bigM, pqM, h, Pi.single_apply]
  · simp [bigM, mulMat, h, Pi.single_apply, Subtype.ext_iff]

/-- For `(0, 0) ∈ μ`, `e_0 ∈ ℂ^S ⊕ ℂ^{B_μ}` is the basis vector at the cell `(0, 0)` of `B_μ`. -/
theorem eZero_eq (h0 : (0, 0) ∈ μ.cells) :
    (eZero μ lam : BIdx μ lam → R) = Pi.single (.inr ⟨(0, 0), h0⟩) 1 := by
  funext i
  rcases i with k | c
  · simp [eZero, Pi.single_apply]
  · simp [eZero, eZeroC, Pi.single_apply, Subtype.ext_iff]

/-- **`w_b = e_b` for `b ∈ B_μ`, as polynomials** (note line 208). -/
theorem wVec_mem (y : AVar μ ν lam → R) (b : Cell μ) :
    wVec μ ν lam y b.1 = Pi.single (.inr b) 1 := by
  have h0 : (0, 0) ∈ μ.cells := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) b.2
  rw [wVec, eZero_eq μ lam h0]
  exact cellMat_mulVec_single μ Sum.inr _ _ (fun c h => bigM_mulVec_single μ ν lam y .x c h)
    (fun c h => bigM_mulVec_single μ ν lam y .y c h) b h0

/-- For every point `y` of `𝔸` and every `b ∈ ℕ × ℕ`, `𝐗 w_b = w_{xb}`, where `xb` is the cell to
the right of `b`. -/
theorem wVec_step_x (y : AVar μ ν lam → R) (b : ℕ × ℕ) :
    bigM μ ν lam y .x *ᵥ wVec μ ν lam y b = wVec μ ν lam y (step .x b) := by
  simp only [wVec, cellMat, Matrix.mulVec_mulVec, step]
  rw [← Matrix.mul_assoc, ← pow_succ']

/-- `𝐘 w_b = w_{yb}` when `𝐗` and `𝐘` commute. -/
theorem wVec_step_y (y : AVar μ ν lam → R)
    (hc : bigM μ ν lam y .x * bigM μ ν lam y .y = bigM μ ν lam y .y * bigM μ ν lam y .x)
    (b : ℕ × ℕ) :
    bigM μ ν lam y .y *ᵥ wVec μ ν lam y b = wVec μ ν lam y (step .y b) := by
  have hcomm : Commute (bigM μ ν lam y .y) (bigM μ ν lam y .x ^ b.2) :=
    (Commute.symm hc).pow_right b.2
  simp only [wVec, cellMat, Matrix.mulVec_mulVec, step]
  rw [← Matrix.mul_assoc, hcomm.eq, Matrix.mul_assoc, ← pow_succ']

/-- The component in `ℂ^{B_μ}` of `w_b` is `π_b = m_b(X_μ(z_1), Y_μ(z_1)) e_0` (note line 211). -/
theorem wVec_inr (y : AVar μ ν lam → R) (b : ℕ × ℕ) (c : Cell μ) :
    wVec μ ν lam y b (.inr c) = piCol μ (zOne μ ν lam y) b c := by
  have h := ut_cellMat (bigM_toBlocks₂₁ μ ν lam y .x) (bigM_toBlocks₂₁ μ ν lam y .y) b
  rw [wVec, mulVec_inr_of_ut h.1, h.2.2, bigM_toBlocks₂₂, bigM_toBlocks₂₂]
  rfl

/-- **`Ω = [[G, 0], [π_S, 1]]`** (note (2.4)), as polynomials. -/
theorem omegaM_eq (y : AVar μ ν lam → R) :
    omegaM μ ν lam y = Matrix.fromBlocks (gM μ ν lam y) 0 (piS μ lam (zOne μ ν lam y)) 1 := by
  ext i j
  rcases i with k | b <;> rcases j with l | c
  · rfl
  · show wVec μ ν lam y c.1 (.inl k) = 0
    rw [wVec_mem]; simp [Pi.single_apply]
  · show wVec μ ν lam y l.1 (.inr b) = piCol μ (zOne μ ν lam y) l.1 b
    exact wVec_inr μ ν lam y l.1 b
  · show wVec μ ν lam y c.1 (.inr b) = (1 : Matrix (Cell μ) (Cell μ) R) b c
    rw [wVec_mem]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- At every point of `𝔸`, `det Ω = det G`, since `Ω = [[G, 0], [π_S, 1]]`. -/
theorem det_omegaM (y : AVar μ ν lam → R) : (omegaM μ ν lam y).det = (gM μ ν lam y).det := by
  rw [omegaM_eq, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- **Formula (2.3)** (note lines 188–190):
`𝐗𝐘 - 𝐘𝐗 = [[XY - YX, ℰ], [0, X_μ Y_μ - Y_μ X_μ]]`. -/
theorem bigM_comm_sub (y : AVar μ ν lam → R) :
    bigM μ ν lam y .x * bigM μ ν lam y .y - bigM μ ν lam y .y * bigM μ ν lam y .x =
      Matrix.fromBlocks (xyM μ ν lam y .x * xyM μ ν lam y .y - xyM μ ν lam y .y * xyM μ ν lam y .x)
        (calE μ ν lam y) 0
        (mulMat μ (zOne μ ν lam y) .x * mulMat μ (zOne μ ν lam y) .y -
          mulMat μ (zOne μ ν lam y) .y * mulMat μ (zOne μ ν lam y) .x) := by
  simp only [bigM, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.zero_apply,
      sub_self, calE]
  ring

/-- `𝐗` and `𝐘` commute exactly when `XY = YX`, `ℰ = 0` and `X_μ(z_1)`, `Y_μ(z_1)` commute
(by (2.3)). -/
theorem bigM_comm_iff (y : AVar μ ν lam → R) :
    bigM μ ν lam y .x * bigM μ ν lam y .y = bigM μ ν lam y .y * bigM μ ν lam y .x ↔
      xyM μ ν lam y .x * xyM μ ν lam y .y = xyM μ ν lam y .y * xyM μ ν lam y .x ∧
        calE μ ν lam y = 0 ∧
        mulMat μ (zOne μ ν lam y) .x * mulMat μ (zOne μ ν lam y) .y =
          mulMat μ (zOne μ ν lam y) .y * mulMat μ (zOne μ ν lam y) .x := by
  have h0 : (0 : Matrix (BIdx μ lam) (BIdx μ lam) R) = Matrix.fromBlocks 0 0 0 0 :=
    Matrix.fromBlocks_zero.symm
  rw [← sub_eq_zero, bigM_comm_sub, h0, Matrix.fromBlocks_inj, sub_eq_zero, sub_eq_zero]
  simp only [true_and]

/-- **The columns `c ∈ B°` of `ℰ` vanish** (Lemma 2.1), at every point of `𝔸` over every
commutative ring. -/
theorem calE_col_eq_zero (y : AVar μ ν lam → R) (k : Skew μ lam) (c : Cell μ)
    (h : step .x (step .y c.1) ∈ μ.cells) : calE μ ν lam y k c = 0 := by
  have hy : step .y c.1 ∈ μ.cells :=
    show (c.1.1 + 1, c.1.2) ∈ μ.cells from μ.up_left_mem le_rfl (Nat.le_succ _) h
  have hx : step .x c.1 ∈ μ.cells :=
    show (c.1.1, c.1.2 + 1) ∈ μ.cells from μ.up_left_mem (Nat.le_succ _) le_rfl h
  have hyx : step .y (step .x c.1) ∈ μ.cells := h
  have e1 : (xyM μ ν lam y .x * pqM μ ν lam y .y) k c = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : pqM μ ν lam y .y l c = 0 := by simp only [pqM]; rw [dif_neg (not_not.2 hy)]
    rw [this, mul_zero]
  have e2 : (pqM μ ν lam y .x * mulMat μ (zOne μ ν lam y) .y) k c = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.1 = step .y c.1
    · have : pqM μ ν lam y .x k b = 0 := by
        simp only [pqM]; rw [dif_neg]; rw [hb]; exact not_not.2 h
      rw [this, zero_mul]
    · have : mulMat μ (zOne μ ν lam y) .y b c = 0 := by simp [mulMat, hy, hb]
      rw [this, mul_zero]
  have e3 : (xyM μ ν lam y .y * pqM μ ν lam y .x) k c = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have : pqM μ ν lam y .x l c = 0 := by simp only [pqM]; rw [dif_neg (not_not.2 hx)]
    rw [this, mul_zero]
  have e4 : (pqM μ ν lam y .y * mulMat μ (zOne μ ν lam y) .x) k c = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.1 = step .x c.1
    · have : pqM μ ν lam y .y k b = 0 := by
        simp only [pqM]; rw [dif_neg]; rw [hb]; exact not_not.2 hyx
      rw [this, zero_mul]
    · have : mulMat μ (zOne μ ν lam y) .x b c = 0 := by simp [mulMat, hx, hb]
      rw [this, mul_zero]
  simp only [calE, Matrix.sub_apply, Matrix.add_apply, e1, e2, e3, e4, sub_zero, add_zero]

end BigM

/- Proof (source). Note, Lemma 2.1 (lines 196–205). In TeX:

For $c \in B^\circ$ ($xyc \in B_\mu$, so also $xc, yc \in B_\mu$): $\widetilde P e_c = \widetilde Q
e_c = 0$, $Y_\mu e_c = e_{yc}$ and $X_\mu e_c = e_{xc}$, so
$\mathcal E e_c = \widetilde P e_{yc} - \widetilde Q e_{xc}$, and $yc \notin E_x$,
$xc \notin E_y$ because $x(yc) = y(xc) = xyc \in B_\mu$. So $\mathcal E e_c = 0$. The count is
(2.1), `card_bdCells`.

The Lean proof computes the entry $(k, c)$ of each of the four products of
$\mathcal E = X\widetilde Q + \widetilde P Y_\mu - Y\widetilde P - \widetilde Q X_\mu$ as a sum
whose terms all vanish, at every point of $\mathbb A$ over every commutative ring
(`calE_col_eq_zero`), and applies it to the generic point. -/
/-- **Lemma 2.1** (`TrivialColumns`): the column `c` of `ℰ` vanishes as a polynomial for every
`c ∈ B°` (cells `c` with `xyc ∈ B_μ`), and for `(0, 0) ∈ μ` the number of cells of
`B^∂ = B_μ \ B°` is `ℓ + μ_0 - 1`, with `ℓ` the number of rows and `μ_0` the number of columns
of `μ`. -/
theorem trivialColumns : TrivialColumns :=
  ⟨fun μ ν lam k c h => calE_col_eq_zero μ ν lam _ k c h, fun μ h0 => card_bdCells μ h0⟩

end

end WGA

end UnionCorr
