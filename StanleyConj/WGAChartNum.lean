import StanleyConj.WGAChartBasic
import StanleyConj.WGAChartGen
import StanleyConj.WGAChartGraded

/-!
# The maps `Ψ` and `Ψ'` as polynomial maps with denominators

`window_germ_algebraic.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026, ours and
unpublished), §2, lines 234–249 and the proof of Proposition 2.4 (lines 312–334). The note says
that `Ψ` and `Ψ'` are regular, and that they are equivariant for `𝕋`. Here they are written with
numerators and denominators:
* `psiNum`, `psiDen`: `Ψ - p = psiNum / psiDen` in the coordinates of `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S`
  centred at `(0, 1)`, with `psiDen = det g`;
* `psiInvNum`, `psiInvDen`: `Ψ' = psiInvNum / psiInvDen` in the coordinates of `𝔸` centred at `p`,
  with `psiInvDen = det Ω = det G`.

This file proves the evaluations at points (`eval_psiNum`, `psiNumR_eq`, …), the values at the base
points (`Ψ(0, 1) = p` is `psiMap_zero`, `Ψ'(p) = (0, 1)` is `psiInv_aPt`, `Ω(p) = 1` is
`omegaM_aPt`), the constant coefficients, and the degrees for `𝕋` (`psiNum_isWeightedHomogeneous`,
`psiInvNum_isWeightedHomogeneous`).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## The numerators -/

section Num

variable (μ ν lam : YoungDiagram)

/-- The numerator of `Ψ - p` with the denominator `det g`, at a point `x` of
`𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S` over a commutative ring: `g⁻¹` is replaced by `adj g`. -/
def psiNumR (x : LVar μ ν lam → R) : AVar μ ν lam → R
  | .inl v => (gOf μ ν lam x).det * zOneL μ ν lam x v
  | .inr (.inl v) => (gOf μ ν lam x).det *
      ((gOf μ ν lam x * (lamBlk μ lam (zThreeL μ ν lam x) v.1.1).toBlocks₁₂) v.1.2.1 v.1.2.2 -
        (if v.1.2.1.1 = step v.1.1 v.1.2.2.1 then 1 else 0))
  | .inr (.inr (.inl v)) =>
      (gOf μ ν lam x * ((lamBlk μ lam (zThreeL μ ν lam x) v.1).toBlocks₁₁ -
          (lamBlk μ lam (zThreeL μ ν lam x) v.1).toBlocks₁₂ * piS μ lam (zOneL μ ν lam x)) *
        (gOf μ ν lam x).adjugate) v.2.1 v.2.2 -
      (gOf μ ν lam x).det * (if v.2.1.1 = step v.1 v.2.2.1 then 1 else 0)
  | .inr (.inr (.inr v)) => (gOf μ ν lam x).det * zTwoL μ ν lam x v

/-- The numerator of `Ψ'` with the denominator `det Ω`, at a point `y` of `𝔸` over a commutative
ring: `Ω⁻¹` is replaced by `adj Ω`. -/
def psiInvNumR (y : AVar μ ν lam → R) : LVar μ ν lam → R
  | .inl (.inl v) => (omegaM μ ν lam y).det * zOne μ ν lam y v
  | .inl (.inr (.inl v)) => (omegaM μ ν lam y).det * zTwo μ ν lam y v
  | .inl (.inr (.inr v)) => ((omegaM μ ν lam y).adjugate * bigM μ ν lam y v.1.1 *
      omegaM μ ν lam y) (toB μ lam v.1.2.1) (toB μ lam v.1.2.2)
  | .inr p => (omegaM μ ν lam y).det * (gM μ ν lam y p.1 p.2 - if p.1 = p.2 then 1 else 0)

/-- The coordinates of `𝔸` written in the coordinates centred at `p`: `y = y' + p`. -/
def aSub : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ := fun w => X w + C (aPt μ ν lam w)

/-- The numerators of `Ψ - p`, as polynomials in the coordinates `(z, g - 1)`. -/
def psiNum : AVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ :=
  psiNumR μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ)

/-- The denominator `det g` of `Ψ`. -/
def psiDen : MvPolynomial (LVar μ ν lam) ℂ :=
  (gOf μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ)).det

/-- The numerators of `Ψ'`, as polynomials in the coordinates of `𝔸` centred at `p`. -/
def psiInvNum : LVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ := psiInvNumR μ ν lam (aSub μ ν lam)

/-- The denominator `det Ω = det G` of `Ψ'`, in the coordinates of `𝔸` centred at `p`. -/
def psiInvDen : MvPolynomial (AVar μ ν lam) ℂ := (omegaM μ ν lam (aSub μ ν lam)).det

end Num

namespace ChartNum

/-! ## Maps of the coefficient ring -/

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S) (μ ν lam : YoungDiagram)

/-- A ring homomorphism `φ` applied entrywise to `X_ρ(z)` (or `Y_ρ(z)`) gives `X_ρ(φ ∘ z)` (or
`Y_ρ(φ ∘ z)`). -/
theorem map_mulMat (ρ : YoungDiagram) (z : ChartVar ρ → R) (d : Dir) :
    (mulMat ρ z d).map φ = mulMat ρ (φ ∘ z) d := by
  ext b c
  simp only [Matrix.map_apply, mulMat, Function.comp_apply]
  split_ifs <;> first | rfl | simp

/-- A ring homomorphism `φ` applied entrywise commutes with `m_b`:
`φ(m_b(A, B)) = m_b(φ(A), φ(B))`. -/
theorem map_cellMat {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n R) (b : ℕ × ℕ) :
    (cellMat A B b).map φ = cellMat (A.map φ) (B.map φ) b := by
  simp only [cellMat, ← RingHom.mapMatrix_apply, map_mul, map_pow]

/-- A ring homomorphism `φ` applied entrywise commutes with the product of a matrix and a vector:
`φ(M v) = φ(M) φ(v)`. -/
theorem comp_mulVec {m n : Type*} [Fintype n] (M : Matrix m n R) (v : n → R) :
    φ ∘ (M *ᵥ v) = M.map φ *ᵥ (φ ∘ v) := funext fun i => RingHom.map_mulVec φ M v i

theorem comp_eZeroC (ρ : YoungDiagram) : φ ∘ (eZeroC ρ : Cell ρ → R) = eZeroC ρ := by
  funext c
  simp only [Function.comp_apply, eZeroC]
  split_ifs <;> simp

theorem comp_eZero : φ ∘ (eZero μ lam : BIdx μ lam → R) = eZero μ lam := by
  funext i
  rcases i with k | c
  · simp [eZero]
  · exact congrFun (comp_eZeroC φ μ) c

theorem comp_piCol (z : ChartVar μ → R) (b : ℕ × ℕ) : φ ∘ piCol μ z b = piCol μ (φ ∘ z) b := by
  rw [piCol, comp_mulVec, map_cellMat, map_mulMat, map_mulMat, comp_eZeroC]
  rfl

theorem map_piS (z : ChartVar μ → R) : (piS μ lam z).map φ = piS μ lam (φ ∘ z) := by
  ext b k
  exact congrFun (comp_piCol φ μ z k.1) b

/-- A ring homomorphism `φ` applied entrywise to the matrix `g` of the point `x` gives the matrix
`g` of `φ ∘ x`. -/
theorem map_gOf (x : LVar μ ν lam → R) : (gOf μ ν lam x).map φ = gOf μ ν lam (φ ∘ x) := by
  ext k l
  simp only [Matrix.map_apply, gOf, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Function.comp_apply]
  split_ifs <;> simp

theorem map_lamBlk (z : ChartVar lam → R) (d : Dir) :
    (lamBlk μ lam z d).map φ = lamBlk μ lam (φ ∘ z) d := by
  ext i j
  simp only [Matrix.map_apply, lamBlk, Matrix.of_apply, lamEntry]
  split_ifs with h1 h2
  · exact congrFun (congrFun (map_mulMat φ lam z d) _) _
  · exact map_zero φ
  · exact map_zero φ

theorem map_toBlocks₁₁ {m n : Type*} (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    M.toBlocks₁₁.map φ = (M.map φ).toBlocks₁₁ := rfl

theorem map_toBlocks₁₂ {m n : Type*} (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    M.toBlocks₁₂.map φ = (M.map φ).toBlocks₁₂ := rfl

/-- A ring homomorphism `φ` applied entrywise to the matrix `X` (or `Y`) of the point `y` of `𝔸`
gives the matrix `X` (or `Y`) of `φ ∘ y`. -/
theorem map_xyM (y : AVar μ ν lam → R) (d : Dir) :
    (xyM μ ν lam y d).map φ = xyM μ ν lam (φ ∘ y) d := by
  ext k l
  simp only [Matrix.map_apply, xyM, map_add, Function.comp_apply]
  split_ifs <;> simp

/-- A ring homomorphism `φ` applied entrywise to the matrix `P̃` (or `Q̃`) of the point `y` of `𝔸`
gives the matrix `P̃` (or `Q̃`) of `φ ∘ y`. -/
theorem map_pqM (y : AVar μ ν lam → R) (d : Dir) :
    (pqM μ ν lam y d).map φ = pqM μ ν lam (φ ∘ y) d := by
  ext k c
  simp only [Matrix.map_apply, pqM, Function.comp_apply]
  split_ifs <;> simp

theorem map_bigM (y : AVar μ ν lam → R) (d : Dir) :
    (bigM μ ν lam y d).map φ = bigM μ ν lam (φ ∘ y) d := by
  rw [bigM, Matrix.fromBlocks_map, map_xyM, map_pqM, map_mulMat, Matrix.map_zero _ (map_zero φ)]
  rfl

theorem comp_wVec (y : AVar μ ν lam → R) (b : ℕ × ℕ) :
    φ ∘ wVec μ ν lam y b = wVec μ ν lam (φ ∘ y) b := by
  rw [wVec, comp_mulVec, map_cellMat, map_bigM, map_bigM, comp_eZero]
  rfl

theorem map_omegaM (y : AVar μ ν lam → R) :
    (omegaM μ ν lam y).map φ = omegaM μ ν lam (φ ∘ y) := by
  ext i j
  exact congrFun (comp_wVec φ μ ν lam y (bcell j)) i

/-- A ring homomorphism `φ` applied entrywise to the matrix `G` of the point `y` of `𝔸` gives the
matrix `G` of `φ ∘ y`. -/
theorem map_gM (y : AVar μ ν lam → R) : (gM μ ν lam y).map φ = gM μ ν lam (φ ∘ y) := by
  ext k l
  exact congrFun (comp_wVec φ μ ν lam y l.1) (.inl k)

/-- A ring homomorphism `φ` sends `det M` to the determinant of `φ` applied entrywise to `M`. -/
theorem map_det' {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    φ M.det = (M.map φ).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]

/-- A ring homomorphism `φ` applied entrywise commutes with the adjugate: `φ(adj M) = adj(φ(M))`. -/
theorem map_adjugate' {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) :
    M.adjugate.map φ = (M.map φ).adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]

/-- `φ` of the entry `(i, j)` of `M` is the entry `(i, j)` of `φ` applied entrywise to `M`. -/
theorem map_entry {m n : Type*} (M : Matrix m n R) (i : m) (j : n) : φ (M i j) = M.map φ i j :=
  rfl

theorem map_psiNumR (x : LVar μ ν lam → R) (w : AVar μ ν lam) :
    φ (psiNumR μ ν lam x w) = psiNumR μ ν lam (φ ∘ x) w := by
  have hdet : φ (gOf μ ν lam x).det = (gOf μ ν lam (φ ∘ x)).det := by
    rw [map_det', map_gOf]
  rcases w with v | v | v | v
  · simp only [psiNumR, map_mul, hdet]
    rfl
  · simp only [psiNumR, map_mul, map_sub, hdet, apply_ite φ, map_one, map_zero]
    rw [map_entry φ, Matrix.map_mul, map_gOf, map_toBlocks₁₂, map_lamBlk]
    rfl
  · simp only [psiNumR, map_mul, map_sub, hdet, apply_ite φ, map_one, map_zero]
    rw [map_entry φ, Matrix.map_mul, Matrix.map_mul, map_gOf, map_adjugate', map_gOf,
      Matrix.map_sub _ (fun a b => map_sub φ a b), Matrix.map_mul, map_toBlocks₁₁,
      map_toBlocks₁₂, map_lamBlk, map_piS]
    rfl
  · simp only [psiNumR, map_mul, hdet]
    rfl

/-- A ring homomorphism `φ` sends each numerator of `Ψ'` at the point `y` (`psiInvNumR`) to the
same numerator at `φ ∘ y`. -/
theorem map_psiInvNumR (y : AVar μ ν lam → R) (v : LVar μ ν lam) :
    φ (psiInvNumR μ ν lam y v) = psiInvNumR μ ν lam (φ ∘ y) v := by
  have hdet : φ (omegaM μ ν lam y).det = (omegaM μ ν lam (φ ∘ y)).det := by
    rw [map_det', map_omegaM]
  rcases v with (v | v | v) | p
  · simp only [psiInvNumR, map_mul, hdet]
    rfl
  · simp only [psiInvNumR, map_mul, hdet]
    rfl
  · simp only [psiInvNumR]
    rw [map_entry φ, Matrix.map_mul, Matrix.map_mul, map_adjugate', map_omegaM, map_bigM]
  · simp only [psiInvNumR, map_mul, map_sub, hdet, apply_ite φ, map_one, map_zero]
    rw [map_entry φ, map_gM]

end Map

/-! ## Evaluations -/

section Eval

variable (μ ν lam : YoungDiagram)

/-- Evaluating the coordinate functions at `x` gives `x`. -/
theorem eval_comp_X {σ : Type*} (x : σ → ℂ) :
    (eval x : MvPolynomial σ ℂ →+* ℂ) ∘ (X : σ → MvPolynomial σ ℂ) = x :=
  funext fun v => by simp

theorem eval_comp_aSub (y : AVar μ ν lam → ℂ) :
    (eval y : MvPolynomial (AVar μ ν lam) ℂ →+* ℂ) ∘ aSub μ ν lam = fun w => y w + aPt μ ν lam w :=
  funext fun w => by simp [aSub]

/-- The value at `x` of the polynomial numerator `psiNum w` of `Ψ - p` is `psiNumR x w`. -/
theorem eval_psiNum (x : LVar μ ν lam → ℂ) (w : AVar μ ν lam) :
    eval x (psiNum μ ν lam w) = psiNumR μ ν lam x w := by
  rw [psiNum, map_psiNumR, eval_comp_X]

/-- The value at `x` of the denominator `psiDen` of `Ψ` is `det g(x)`. -/
theorem eval_psiDen (x : LVar μ ν lam → ℂ) : eval x (psiDen μ ν lam) = (gOf μ ν lam x).det := by
  rw [psiDen, map_det', map_gOf, eval_comp_X]

/-- The value at `y` (in the coordinates centred at `p`) of the numerator `psiInvNum v` of `Ψ'` is
`psiInvNumR` at the point `y + p`. -/
theorem eval_psiInvNum (y : AVar μ ν lam → ℂ) (v : LVar μ ν lam) :
    eval y (psiInvNum μ ν lam v) = psiInvNumR μ ν lam (fun w => y w + aPt μ ν lam w) v := by
  rw [psiInvNum, map_psiInvNumR, eval_comp_aSub]

/-- The value at `y` (in the coordinates centred at `p`) of the denominator `psiInvDen` of `Ψ'` is
`det G(y + p)`. -/
theorem eval_psiInvDen (y : AVar μ ν lam → ℂ) :
    eval y (psiInvDen μ ν lam) = (gM μ ν lam (fun w => y w + aPt μ ν lam w)).det := by
  rw [psiInvDen, map_det', map_omegaM, eval_comp_aSub, det_omegaM]

/-- Where `det g ≠ 0`: `psiNumR x = det g · (Ψ(x) - p)`. -/
theorem psiNumR_eq (x : LVar μ ν lam → ℂ) (hx : (gOf μ ν lam x).det ≠ 0) (w : AVar μ ν lam) :
    psiNumR μ ν lam x w = (gOf μ ν lam x).det * (psiMap μ ν lam x w - aPt μ ν lam w) := by
  rcases w with v | v | v | v
  · simp [psiNumR, psiMap, aPt]
  · simp [psiNumR, psiMap, aPt, ptMat]
  · simp only [psiNumR, psiMap, aPt, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, sub_zero]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    field_simp
  · simp [psiNumR, psiMap, aPt]

/-- Where `det G ≠ 0`: `psiInvNumR y = det G · Ψ'(y)`. -/
theorem psiInvNumR_eq (y : AVar μ ν lam → ℂ) (hy : (gM μ ν lam y).det ≠ 0) (v : LVar μ ν lam) :
    psiInvNumR μ ν lam y v = (gM μ ν lam y).det * psiInv μ ν lam y v := by
  have hd := det_omegaM μ ν lam y
  rcases v with (v | v | v) | p
  · simp [psiInvNumR, psiInv, hd]
  · simp [psiInvNumR, psiInv, hd]
  · simp only [psiInvNumR, psiInv]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, hd]
    field_simp
  · simp [psiInvNumR, psiInv, hd]

/-- `gOf (Ψ'(y)) = G(y)`: the last coordinates of `Ψ'(y)` are the entries of `G - 1`. -/
theorem gOf_psiInv (y : AVar μ ν lam → ℂ) : gOf μ ν lam (psiInv μ ν lam y) = gM μ ν lam y := by
  ext k l
  simp only [gOf, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, psiInv]
  ring

end Eval

/-! ## The base points `(0, 1)` and `p` -/

section BasePt

variable (μ ν lam : YoungDiagram)

/-- The cell of the index `toB μ lam b` in `S ⊕ B_μ` is the cell `b` of `λ`. -/
theorem bcell_toB (b : Cell lam) : bcell (toB μ lam b) = b.1 := by
  unfold toB
  split_ifs <;> rfl

/-- For `μ ⊆ λ`, the cell of every index in `S ⊕ B_μ` is a cell of `λ`. -/
theorem bcell_mem (h : μ ≤ lam) (i : BIdx μ lam) : bcell i ∈ lam.cells := by
  rcases i with k | c
  · exact (Finset.mem_sdiff.1 k.2).1
  · exact YoungDiagram.cells_subset_iff.2 h c.2

/-- An index `i` of `S ⊕ B_μ` whose cell lies in `λ` is `toB` of its cell. -/
theorem toB_bcell (i : BIdx μ lam) (hi : bcell i ∈ lam.cells) : toB μ lam ⟨bcell i, hi⟩ = i := by
  rcases i with k | c
  · have hk : k.1 ∉ μ.cells := (Finset.mem_sdiff.1 k.2).2
    simp [toB, bcell, hk]
  · simp [toB, bcell, c.2]

/-- For an index `i` of `S ⊕ B_μ` whose cell lies in `λ` and a cell `b` of `λ`, `i = toB μ lam b`
exactly when the cell of `i` is `b`. -/
theorem eq_toB_iff (i : BIdx μ lam) (b : Cell lam) (hi : bcell i ∈ lam.cells) :
    i = toB μ lam b ↔ bcell i = b.1 := by
  constructor
  · rintro rfl
    exact bcell_toB μ lam b
  · intro hb
    rw [← toB_bcell μ lam i hi]
    congr 1
    exact Subtype.ext hb

/-- The column of `X_λ(z)` or `Y_λ(z)`, in the order `S`, `B_μ`, of a cell `c` with
`step d c ∈ λ` is `e_{step d c}`. -/
theorem lamBlk_mulVec_single (h : μ ≤ lam) (z : ChartVar lam → R) (d : Dir) (c : Cell lam)
    (hc : step d c.1 ∈ lam.cells) :
    lamBlk μ lam z d *ᵥ Pi.single (toB μ lam c) 1 = Pi.single (toB μ lam ⟨step d c.1, hc⟩) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  have hi := bcell_mem μ lam h i
  have e1 : lamBlk μ lam z d i (toB μ lam c) = if bcell i = step d c.1 then 1 else 0 := by
    simp only [lamBlk, Matrix.of_apply, lamEntry, bcell_toB, dif_pos hi, dif_pos c.2, mulMat,
      dif_neg (not_not.2 hc)]
  rw [Matrix.col_apply, e1, Pi.single_apply]
  by_cases hb : bcell i = step d c.1
  · rw [if_pos hb, if_pos ((eq_toB_iff μ lam i _ hi).2 hb)]
  · rw [if_neg hb, if_neg (fun e => hb ((eq_toB_iff μ lam i _ hi).1 e))]

/-- `m_b(X_λ(z), Y_λ(z)) e_0 = e_b` in the order `S`, `B_μ`, for `b ∈ λ`. -/
theorem cellMat_lamBlk (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (z : ChartVar lam → R)
    (b : ℕ × ℕ) (hb : b ∈ lam.cells) :
    cellMat (lamBlk μ lam z .x) (lamBlk μ lam z .y) b *ᵥ eZero μ lam =
      Pi.single (toB μ lam ⟨b, hb⟩) 1 := by
  have h0' : (0, 0) ∈ lam.cells := YoungDiagram.cells_subset_iff.2 h h0
  have he : (eZero μ lam : BIdx μ lam → R) = Pi.single (toB μ lam ⟨(0, 0), h0'⟩) 1 := by
    rw [eZero_eq μ lam h0]
    simp only [toB, dif_pos h0]
  rw [he]
  exact cellMat_mulVec_single lam (toB μ lam) _ _
    (fun c hc => lamBlk_mulVec_single μ lam h z .x c hc)
    (fun c hc => lamBlk_mulVec_single μ lam h z .y c hc) ⟨b, hb⟩ h0'

/-- **At `p`, `𝐗` and `𝐘` are `X_λ(0)` and `Y_λ(0)` in the order `S`, `B_μ`** (note
lines 230–231). -/
theorem bigM_aPt (h : μ ≤ lam) (d : Dir) :
    bigM μ ν lam (aPt μ ν lam) d = lamBlk μ lam (0 : ChartVar lam → ℂ) d := by
  have hsub := YoungDiagram.cells_subset_iff.2 h
  have mc : ∀ {ρ : YoungDiagram} {x : ℕ × ℕ}, x ∈ ρ.cells → x ∈ ρ := fun hx => hx
  have mc' : ∀ {ρ : YoungDiagram} {x : ℕ × ℕ}, x ∉ ρ.cells → x ∉ ρ := fun hx => hx
  ext i j
  rcases i with k | b <;> rcases j with l | c
  · have hk := (Finset.mem_sdiff.1 k.2).1
    have hl := (Finset.mem_sdiff.1 l.2).1
    by_cases hs : step d l.1 ∈ lam.cells
    · simp [bigM, xyM, aPt, lamBlk, lamEntry, bcell, mc hk, mc hl, mulMat, mc hs]
      rfl
    · have hne : k.1 ≠ step d l.1 := fun heq => hs (heq ▸ hk)
      simp [bigM, xyM, aPt, lamBlk, lamEntry, bcell, mc hk, mc hl, mulMat, mc' hs, hne]
      rfl
  · have hk := (Finset.mem_sdiff.1 k.2).1
    have hk' := (Finset.mem_sdiff.1 k.2).2
    have hc := hsub c.2
    by_cases hs : step d c.1 ∈ μ.cells
    · have hne : k.1 ≠ step d c.1 := fun heq => hk' (heq ▸ hs)
      simp [bigM, pqM, aPt, lamBlk, lamEntry, bcell, mc hk, mc hc, mulMat, mc hs, mc (hsub hs),
        hne]
    · by_cases hs' : step d c.1 ∈ lam.cells
      · simp [bigM, pqM, aPt, ptMat, lamBlk, lamEntry, bcell, mc hk, mc hc, mulMat, mc' hs,
          mc hs']
        rfl
      · have hne : k.1 ≠ step d c.1 := fun heq => hs' (heq ▸ hk)
        simp [bigM, pqM, aPt, ptMat, lamBlk, lamEntry, bcell, mc hk, mc hc, mulMat, mc' hs,
          mc' hs', hne]
        exact if_neg hne
  · have hb := hsub b.2
    have hl := (Finset.mem_sdiff.1 l.2).1
    have hl' := (Finset.mem_sdiff.1 l.2).2
    have hne : b.1 ≠ step d l.1 := fun heq => hl' (Onto.mem_of_step μ d (heq ▸ b.2))
    simp [bigM, lamBlk, lamEntry, bcell, mc hb, mc hl, mulMat, hne]
    exact fun _ => rfl
  · have hb := hsub b.2
    have hc := hsub c.2
    by_cases hs : step d c.1 ∈ μ.cells
    · simp [bigM, zOne, aPt, lamBlk, lamEntry, bcell, mc hb, mc hc, mulMat, mc hs,
        mc (hsub hs)]
      rfl
    · have hne : b.1 ≠ step d c.1 := fun heq => hs (heq ▸ b.2)
      simp [bigM, zOne, aPt, lamBlk, lamEntry, bcell, mc hb, mc hc, mulMat, mc' hs, hne]
      split_ifs <;> rfl

/-- **`Ω(p) = 1`** (note line 231: `w_b = e_b` for all `b ∈ B_λ`). -/
theorem omegaM_aPt (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) : omegaM μ ν lam (aPt μ ν lam) = 1 := by
  ext i j
  have hj := bcell_mem μ lam h j
  show wVec μ ν lam (aPt μ ν lam) (bcell j) i = _
  rw [wVec, bigM_aPt μ ν lam h, bigM_aPt μ ν lam h, cellMat_lamBlk μ lam h h0 _ (bcell j) hj,
    toB_bcell μ lam j hj, Pi.single_apply, Matrix.one_apply]

/-- **`G(p) = 1`**: for `μ ⊆ λ` and `(0, 0) ∈ μ`, the matrix `G` at the point `p` is the
identity. -/
theorem gM_aPt (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) : gM μ ν lam (aPt μ ν lam) = 1 := by
  ext k l
  rw [show gM μ ν lam (aPt μ ν lam) k l = omegaM μ ν lam (aPt μ ν lam) (.inl k) (.inl l) from rfl,
    omegaM_aPt μ ν lam h h0]
  simp [Matrix.one_apply]

/-- For `μ ⊆ λ` and `(0, 0) ∈ μ`, `Ψ'(p) = (0, 1)`, that is, every coordinate `(z, g - 1)` of
`Ψ'(p)` is `0`. -/
theorem psiInv_aPt (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) : psiInv μ ν lam (aPt μ ν lam) = 0 := by
  funext v
  rcases v with (v | v | v) | p
  · simp [psiInv, zOne, aPt]
  · simp [psiInv, zTwo, aPt]
  · obtain ⟨⟨d, b, c⟩, hv⟩ := v
    have hv' : step d c.1 ∉ lam.cells := hv
    simp only [psiInv, omegaM_aPt μ ν lam h h0, inv_one, Matrix.one_mul, Matrix.mul_one,
      bigM_aPt μ ν lam h, Pi.zero_apply]
    simp only [lamBlk, Matrix.of_apply, lamEntry, bcell_toB, dif_pos b.2, dif_pos c.2, mulMat,
      dif_pos hv', Pi.zero_apply]
    rfl
  · simp [psiInv, gM_aPt μ ν lam h h0, Matrix.one_apply]

/-- The vector `e_b` of `ℂ^{B_ρ}`, and `0` if `b ∉ ρ`. -/
def eAt (ρ : YoungDiagram) (b : ℕ × ℕ) : Cell ρ → R := fun c => if c.1 = b then 1 else 0

theorem mulMat_zero_mulVec_eAt (ρ : YoungDiagram) (d : Dir) (b : ℕ × ℕ) :
    mulMat ρ (0 : ChartVar ρ → R) d *ᵥ eAt ρ b = eAt ρ (step d b) := by
  by_cases hb : b ∈ ρ.cells
  · have he : (eAt ρ b : Cell ρ → R) = Pi.single ⟨b, hb⟩ 1 := by
      funext c
      simp [eAt, Pi.single_apply, Subtype.ext_iff]
    rw [he, Matrix.mulVec_single]
    funext c
    by_cases hs : step d b ∈ ρ.cells
    · simp [mulMat, hs, eAt]
    · have hne : c.1 ≠ step d b := fun heq => hs (heq ▸ c.2)
      simp [mulMat, hs, eAt, hne]
      rfl
  · have h1 : (eAt ρ b : Cell ρ → R) = 0 := by
      funext c
      have : c.1 ≠ b := fun heq => hb (heq ▸ c.2)
      simp [eAt, this]
    have h2 : (eAt ρ (step d b) : Cell ρ → R) = 0 := by
      funext c
      have : c.1 ≠ step d b := fun heq => hb (Onto.mem_of_step ρ d (heq ▸ c.2))
      simp [eAt, this]
    rw [h1, h2, Matrix.mulVec_zero]

/-- `m_b(X_ρ(0), Y_ρ(0)) e_0 = e_b`, and `0` for `b ∉ ρ`. -/
theorem piCol_zero (ρ : YoungDiagram) (b : ℕ × ℕ) :
    piCol ρ (0 : ChartVar ρ → R) b = eAt ρ b := by
  obtain ⟨r, c⟩ := b
  have hy : ∀ k, mulMat ρ (0 : ChartVar ρ → R) .y ^ k *ᵥ eAt ρ (0, 0) = eAt ρ (k, 0) := by
    intro k
    induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulMat_zero_mulVec_eAt]
      rfl
  have hx : ∀ l, mulMat ρ (0 : ChartVar ρ → R) .x ^ l *ᵥ eAt ρ (r, 0) = eAt ρ (r, l) := by
    intro l
    induction l with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ l ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, mulMat_zero_mulVec_eAt]
      rfl
  show (mulMat ρ 0 .x ^ c * mulMat ρ 0 .y ^ r) *ᵥ eAt ρ (0, 0) = _
  rw [← Matrix.mulVec_mulVec, hy, hx]

/-- `π_S(0) = 0` (note line 327). -/
theorem piS_zero : piS μ lam (0 : ChartVar μ → R) = 0 := by
  ext b k
  have hk : k.1 ∉ μ.cells := (Finset.mem_sdiff.1 k.2).2
  have hne : b.1 ≠ k.1 := fun heq => hk (heq ▸ b.2)
  show piCol μ 0 k.1 b = 0
  rw [piCol_zero]
  simp [eAt, hne]

/-- At the point `0` of the coordinates `(z, g - 1)`, the matrix `g` is `1`. -/
theorem gOf_zero : gOf μ ν lam (0 : LVar μ ν lam → R) = 1 := by
  ext k l
  simp [gOf]

/-- **`Ψ(0, 1) = p`** (Proposition 2.4, note lines 326–327). -/
theorem psiMap_zero (h : μ ≤ lam) : psiMap μ ν lam 0 = aPt μ ν lam := by
  funext w
  rcases w with v | v | v | v
  · simp [psiMap, zOneL, aPt]
  · obtain ⟨⟨d, k, c⟩, hv⟩ := v
    have e := congrFun (congrFun (bigM_aPt μ ν lam h d) (.inl k)) (.inr c)
    simp only [psiMap, gOf_zero, Matrix.one_mul]
    show lamBlk μ lam 0 d (.inl k) (.inr c) = _
    rw [← e]
    simp [bigM, pqM, hv, aPt]
  · obtain ⟨d, k, l⟩ := v
    simp only [psiMap, gOf_zero, Matrix.one_mul, inv_one, Matrix.mul_one]
    rw [show zOneL μ ν lam (0 : LVar μ ν lam → ℂ) = 0 from rfl, piS_zero, Matrix.mul_zero,
      sub_zero]
    show lamBlk μ lam 0 d (.inl k) (.inl l) - _ = _
    rw [← congrFun (congrFun (bigM_aPt μ ν lam h d) (.inl k)) (.inl l)]
    simp [bigM, xyM, aPt]
  · simp [psiMap, zTwoL, aPt]

/-- The constant coefficient of a polynomial is its value at `0`. -/
theorem constantCoeff_eq_eval {σ : Type*} (f : MvPolynomial σ ℂ) : constantCoeff f = eval 0 f := by
  rw [MvPolynomial.eval_zero]

/-- The denominator `det g` of `Ψ` has constant coefficient `1`. -/
theorem constantCoeff_psiDen : constantCoeff (psiDen μ ν lam) = 1 := by
  rw [constantCoeff_eq_eval, eval_psiDen, gOf_zero, Matrix.det_one]

/-- For `μ ⊆ λ`, every numerator of `Ψ - p` has constant coefficient `0`. -/
theorem constantCoeff_psiNum (h : μ ≤ lam) (w : AVar μ ν lam) :
    constantCoeff (psiNum μ ν lam w) = 0 := by
  rw [constantCoeff_eq_eval, eval_psiNum,
    psiNumR_eq μ ν lam 0 (by rw [gOf_zero, Matrix.det_one]; exact one_ne_zero),
    psiMap_zero μ ν lam h, sub_self, mul_zero]

theorem aPt_add_zero : (fun w => (0 : AVar μ ν lam → ℂ) w + aPt μ ν lam w) = aPt μ ν lam :=
  funext fun _ => zero_add _

/-- For `μ ⊆ λ` and `(0, 0) ∈ μ`, the denominator `det G` of `Ψ'`, in the coordinates centred at
`p`, has constant coefficient `1`. -/
theorem constantCoeff_psiInvDen (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) :
    constantCoeff (psiInvDen μ ν lam) = 1 := by
  rw [constantCoeff_eq_eval, eval_psiInvDen, aPt_add_zero, gM_aPt μ ν lam h h0, Matrix.det_one]

/-- For `μ ⊆ λ` and `(0, 0) ∈ μ`, every numerator of `Ψ'`, in the coordinates centred at `p`, has
constant coefficient `0`. -/
theorem constantCoeff_psiInvNum (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) (v : LVar μ ν lam) :
    constantCoeff (psiInvNum μ ν lam v) = 0 := by
  rw [constantCoeff_eq_eval, eval_psiInvNum, aPt_add_zero,
    psiInvNumR_eq μ ν lam _ (by rw [gM_aPt μ ν lam h h0, Matrix.det_one]; exact one_ne_zero),
    psiInv_aPt μ ν lam h h0]
  simp

end BasePt

/-! ## Degrees for the torus -/

section Weights

variable (μ ν lam : YoungDiagram)

theorem cellWt_eq_smul (b : ℕ × ℕ) : b.2 • dirWt .x + b.1 • dirWt .y = cellWt b := by
  simp [cellWt, dirWt, Finsupp.smul_single]

theorem grMat_mulMat {σ : Type*} (w : σ → TBasis →₀ ℤ) (ρ : YoungDiagram)
    (z : ChartVar ρ → MvPolynomial σ ℂ) (hz : ∀ v, IsWeightedHomogeneous w (z v) (chartWt ρ v))
    (d : Dir) :
    GrMat w (fun c : Cell ρ => cellWt c.1) (fun c : Cell ρ => cellWt c.1) (dirWt d)
      (mulMat ρ z d) := by
  intro b c
  by_cases h1 : step d c.1 ∈ ρ.cells
  · have e : mulMat ρ z d b c = if b.1 = step d c.1 then 1 else 0 := by
      show (if h : step d c.1 ∉ ρ.cells then _ else _) = _
      rw [dif_neg (not_not.2 h1)]
    rw [e]
    split_ifs with h2
    · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ w)
        (by show (0 : TBasis →₀ ℤ) = dirWt d + cellWt c.1 - cellWt b.1
            rw [h2, Onto.cellWt_step]; abel)
    · exact isWeightedHomogeneous_zero ℂ w _
  · have e : mulMat ρ z d b c = z ⟨(d, b, c), h1⟩ := by
      show (if h : step d c.1 ∉ ρ.cells then _ else _) = _
      rw [dif_pos h1]
    rw [e]
    exact isWeightedHomogeneous_of_eq (hz _) (by simp only [chartWt])

theorem grMat_lamBlk {σ : Type*} (w : σ → TBasis →₀ ℤ) (z : ChartVar lam → MvPolynomial σ ℂ)
    (hz : ∀ v, IsWeightedHomogeneous w (z v) (chartWt lam v)) (d : Dir) :
    GrMat w (fun i : BIdx μ lam => cellWt (bcell i)) (fun i : BIdx μ lam => cellWt (bcell i))
      (dirWt d) (lamBlk μ lam z d) := by
  intro i j
  simp only [lamBlk, Matrix.of_apply, lamEntry]
  split_ifs with hi hj
  · exact grMat_mulMat w lam z hz d ⟨_, hi⟩ ⟨_, hj⟩
  · exact isWeightedHomogeneous_zero ℂ w _
  · exact isWeightedHomogeneous_zero ℂ w _

theorem grVec_eZeroC {σ : Type*} (w : σ → TBasis →₀ ℤ) (ρ : YoungDiagram) :
    GrVec w (fun c : Cell ρ => cellWt c.1) 0 (eZeroC ρ : Cell ρ → MvPolynomial σ ℂ) := by
  intro c
  simp only [eZeroC]
  split_ifs with hc
  · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ w) (by rw [hc]; simp [cellWt])
  · exact isWeightedHomogeneous_zero ℂ w _

theorem grVec_eZero {σ : Type*} (w : σ → TBasis →₀ ℤ) :
    GrVec w (fun i : BIdx μ lam => cellWt (bcell i)) 0
      (eZero μ lam : BIdx μ lam → MvPolynomial σ ℂ) := by
  intro i
  rcases i with k | c
  · exact isWeightedHomogeneous_zero ℂ w _
  · exact grVec_eZeroC w μ c

/-- If the square matrices `A`, `B` are graded, for the same row and column degrees `r`, of the
degrees `dirWt .x`, `dirWt .y` of `x` and `y`, then `m_b(A, B)` is graded of the degree
`cellWt b` of the cell `b`. -/
theorem grMat_cellMat {σ n : Type*} [Fintype n] [DecidableEq n] (w : σ → TBasis →₀ ℤ)
    (r : n → TBasis →₀ ℤ) (A B : Matrix n n (MvPolynomial σ ℂ))
    (hA : GrMat w r r (dirWt .x) A) (hB : GrMat w r r (dirWt .y) B) (b : ℕ × ℕ) :
    GrMat w r r (cellWt b) (cellMat A B b) := by
  have h := (GrMat.pow hA b.2).mul (GrMat.pow hB b.1)
  intro i j
  exact isWeightedHomogeneous_of_eq (h i j) (by rw [cellWt_eq_smul])

theorem grVec_piCol {σ : Type*} (w : σ → TBasis →₀ ℤ) (ρ : YoungDiagram)
    (z : ChartVar ρ → MvPolynomial σ ℂ) (hz : ∀ v, IsWeightedHomogeneous w (z v) (chartWt ρ v))
    (b : ℕ × ℕ) : GrVec w (fun c : Cell ρ => cellWt c.1) (cellWt b) (piCol ρ z b) := by
  have h := (grMat_cellMat w _ _ _ (grMat_mulMat w ρ z hz .x) (grMat_mulMat w ρ z hz .y) b).mulVec
    (grVec_eZeroC w ρ)
  intro c
  exact isWeightedHomogeneous_of_eq (h c) (by rw [add_zero])

theorem grMat_piS {σ : Type*} (w : σ → TBasis →₀ ℤ) (z : ChartVar μ → MvPolynomial σ ℂ)
    (hz : ∀ v, IsWeightedHomogeneous w (z v) (chartWt μ v)) :
    GrMat w (fun c : Cell μ => cellWt c.1) (fun k : Skew μ lam => cellWt k.1) 0 (piS μ lam z) := by
  intro b k
  exact isWeightedHomogeneous_of_eq (grVec_piCol w μ z hz k.1 b) (by rw [zero_add])

/-- The generic matrix `g` is graded of degree `0` for the row and column degrees `cellWt k`,
`k ∈ S`, and the degrees `lWt` of the coordinates. -/
theorem grMat_gOf :
    GrMat (lWt μ ν lam) (fun k : Skew μ lam => cellWt k.1) (fun k : Skew μ lam => cellWt k.1) 0
      (gOf μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ)) := by
  intro k l
  simp only [gOf, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  refine isWeightedHomogeneous_add ?_ ?_
  · split_ifs with hkl
    · subst hkl
      exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _) (by abel)
    · exact isWeightedHomogeneous_zero ℂ _ _
  · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ _ _)
      (by simp only [lWt, Sum.elim_inr, glWt, zero_add])

/-- **The numerators of `Ψ - p` have the degrees of the coordinates of `𝔸`** (proof of
Proposition 2.4, note lines 328–333). -/
theorem psiNum_isWeightedHomogeneous (w : AVar μ ν lam) :
    IsWeightedHomogeneous (lWt μ ν lam) (psiNum μ ν lam w) (aWt μ ν lam w) := by
  have hX : ∀ v, IsWeightedHomogeneous (lWt μ ν lam)
      (X v : MvPolynomial (LVar μ ν lam) ℂ) (lWt μ ν lam v) :=
    fun v => isWeightedHomogeneous_X ℂ _ v
  have hg := grMat_gOf μ ν lam
  have hdet := GrMat.det hg
  have hadj := GrMat.adjugate hg
  have hz1 : ∀ v, IsWeightedHomogeneous (lWt μ ν lam)
      (zOneL μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ) v) (chartWt μ v) :=
    fun v => hX (.inl (.inl v))
  have hz3 : ∀ v, IsWeightedHomogeneous (lWt μ ν lam)
      (zThreeL μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ) v) (chartWt lam v) :=
    fun v => hX (.inl (.inr (.inr v)))
  have hL := grMat_lamBlk μ lam (lWt μ ν lam) _ hz3
  have hpi := grMat_piS μ lam (lWt μ ν lam) _ hz1
  unfold psiNum
  rcases w with v | v | v | v
  · simp only [psiNumR]
    exact isWeightedHomogeneous_of_eq (hdet.mul (hz1 v)) (zero_add _)
  · obtain ⟨⟨d, k, c⟩, hv⟩ := v
    simp only [psiNumR]
    have hB : GrMat (lWt μ ν lam) (fun k : Skew μ lam => cellWt k.1)
        (fun c : Cell μ => cellWt c.1) (dirWt d)
        (lamBlk μ lam (zThreeL μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ))
          d).toBlocks₁₂ := fun k c => hL d (.inl k) (.inr c)
    have h1 := (hg.mul hB) k c
    have h2 : IsWeightedHomogeneous (lWt μ ν lam)
        (if k.1 = step d c.1 then (1 : MvPolynomial (LVar μ ν lam) ℂ) else 0)
        ((0 + dirWt d) + cellWt c.1 - cellWt k.1) := by
      split_ifs with hkc
      · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _)
          (by rw [hkc, Onto.cellWt_step]; abel)
      · exact isWeightedHomogeneous_zero ℂ _ _
    exact isWeightedHomogeneous_of_eq (hdet.mul (isWeightedHomogeneous_sub h1 h2))
      (by simp only [zero_add, aWt, Sum.elim_inr, Sum.elim_inl, pqWt]; rfl)
  · obtain ⟨d, k, l⟩ := v
    simp only [psiNumR]
    have hA : GrMat (lWt μ ν lam) (fun k : Skew μ lam => cellWt k.1)
        (fun k : Skew μ lam => cellWt k.1) (dirWt d)
        (lamBlk μ lam (zThreeL μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ))
          d).toBlocks₁₁ := fun k l => hL d (.inl k) (.inl l)
    have hB : GrMat (lWt μ ν lam) (fun k : Skew μ lam => cellWt k.1)
        (fun c : Cell μ => cellWt c.1) (dirWt d)
        (lamBlk μ lam (zThreeL μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ))
          d).toBlocks₁₂ := fun k c => hL d (.inl k) (.inr c)
    have hBpi := hB.mul hpi
    have hdiff : GrMat (lWt μ ν lam) (fun k : Skew μ lam => cellWt k.1)
        (fun k : Skew μ lam => cellWt k.1) (dirWt d) _ :=
      GrMat.sub hA (fun k l => isWeightedHomogeneous_of_eq (hBpi k l) (by rw [add_zero]))
    have h1 := ((hg.mul hdiff).mul hadj) k l
    have h2 : IsWeightedHomogeneous (lWt μ ν lam)
        ((gOf μ ν lam (X : LVar μ ν lam → MvPolynomial (LVar μ ν lam) ℂ)).det *
          (if k.1 = step d l.1 then (1 : MvPolynomial (LVar μ ν lam) ℂ) else 0))
        ((0 + dirWt d + 0) + cellWt l.1 - cellWt k.1) := by
      refine isWeightedHomogeneous_of_eq (hdet.mul (m := 0)
        (n := (0 + dirWt d + 0) + cellWt l.1 - cellWt k.1) ?_) (zero_add _)
      split_ifs with hkc
      · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _)
          (by rw [hkc, Onto.cellWt_step]; abel)
      · exact isWeightedHomogeneous_zero ℂ _ _
    exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_sub h1 h2)
      (by simp only [zero_add, add_zero, aWt, wA, Sum.elim_inr, Sum.elim_inl])
  · simp only [psiNumR]
    exact isWeightedHomogeneous_of_eq (hdet.mul (hX (.inl (.inr (.inl v))))) (zero_add _)

/-- `p` is `0` at the coordinates of nonzero degree. -/
theorem aWt_eq_zero_of_aPt_ne_zero (w : AVar μ ν lam) (hw : aPt μ ν lam w ≠ 0) :
    aWt μ ν lam w = 0 := by
  rcases w with v | v | v
  · exact (hw rfl).elim
  · obtain ⟨⟨d, k, c⟩, hv⟩ := v
    have hkc : k.1 = step d c.1 := by
      by_contra hne
      exact hw (if_neg hne)
    show dirWt d + cellWt c.1 - cellWt k.1 = 0
    rw [hkc, Onto.cellWt_step]
    abel
  · exact (hw rfl).elim

theorem aSub_isWeightedHomogeneous (w : AVar μ ν lam) :
    IsWeightedHomogeneous (aWt μ ν lam) (aSub μ ν lam w) (aWt μ ν lam w) := by
  refine isWeightedHomogeneous_add (isWeightedHomogeneous_X ℂ _ w) ?_
  by_cases hp : aPt μ ν lam w = 0
  · rw [hp, C_0]
    exact isWeightedHomogeneous_zero ℂ _ _
  · rw [aWt_eq_zero_of_aPt_ne_zero μ ν lam w hp]
    exact isWeightedHomogeneous_C _ _

theorem grMat_bigM_aSub (d : Dir) :
    GrMat (aWt μ ν lam) (fun i : BIdx μ lam => cellWt (bcell i))
      (fun i : BIdx μ lam => cellWt (bcell i)) (dirWt d) (bigM μ ν lam (aSub μ ν lam) d) := by
  have hs := aSub_isWeightedHomogeneous μ ν lam
  intro i j
  rcases i with k | b <;> rcases j with l | c
  · simp only [bigM, Matrix.fromBlocks_apply₁₁, xyM]
    refine isWeightedHomogeneous_add ?_
      (isWeightedHomogeneous_of_eq (hs _) (by simp only [aWt, wA, Sum.elim_inr, Sum.elim_inl, bcell]))
    split_ifs with hkl
    · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _)
        (by show (0 : TBasis →₀ ℤ) = dirWt d + cellWt l.1 - cellWt k.1
            rw [hkl, Onto.cellWt_step]; abel)
    · exact isWeightedHomogeneous_zero ℂ _ _
  · simp only [bigM, Matrix.fromBlocks_apply₁₂]
    by_cases hc : step d c.1 ∈ μ.cells
    · have e : pqM μ ν lam (aSub μ ν lam) d k c = 0 := by
        show (if h : step d c.1 ∉ μ.cells then _ else _) = _
        rw [dif_neg (not_not.2 hc)]
      rw [e]
      exact isWeightedHomogeneous_zero ℂ _ _
    · have e : pqM μ ν lam (aSub μ ν lam) d k c = aSub μ ν lam (.inr (.inl ⟨(d, k, c), hc⟩)) := by
        show (if h : step d c.1 ∉ μ.cells then _ else _) = _
        rw [dif_pos hc]
      rw [e]
      exact isWeightedHomogeneous_of_eq (hs _)
        (by simp only [aWt, Sum.elim_inr, Sum.elim_inl, pqWt, bcell]; rfl)
  · simp only [bigM, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact isWeightedHomogeneous_zero ℂ _ _
  · simp only [bigM, Matrix.fromBlocks_apply₂₂]
    exact grMat_mulMat (aWt μ ν lam) μ _ (fun v => hs (.inl v)) d b c

theorem grMat_omegaM_aSub :
    GrMat (aWt μ ν lam) (fun i : BIdx μ lam => cellWt (bcell i))
      (fun i : BIdx μ lam => cellWt (bcell i)) 0 (omegaM μ ν lam (aSub μ ν lam)) := by
  have h := fun b => (grMat_cellMat (aWt μ ν lam) _ _ _ (grMat_bigM_aSub μ ν lam .x)
    (grMat_bigM_aSub μ ν lam .y) b).mulVec (grVec_eZero μ lam (aWt μ ν lam))
  intro i j
  exact isWeightedHomogeneous_of_eq (h (bcell j) i) (by rw [add_zero, zero_add])

/-- **The numerators of `Ψ'` have the degrees of the coordinates of `𝔸_μ × 𝔸_ν × 𝔸_λ × GL_S`**
(proof of Proposition 2.4, note line 331: "`G` and `Ω` are homogeneous of degree `0`"). -/
theorem psiInvNum_isWeightedHomogeneous (v : LVar μ ν lam) :
    IsWeightedHomogeneous (aWt μ ν lam) (psiInvNum μ ν lam v) (lWt μ ν lam v) := by
  have hs := aSub_isWeightedHomogeneous μ ν lam
  have hO := grMat_omegaM_aSub μ ν lam
  have hdet := GrMat.det hO
  have hadj := GrMat.adjugate hO
  unfold psiInvNum
  rcases v with (v | v | v) | p
  · simp only [psiInvNumR]
    exact isWeightedHomogeneous_of_eq (hdet.mul (hs (.inl v))) (zero_add _)
  · simp only [psiInvNumR]
    exact isWeightedHomogeneous_of_eq (hdet.mul (hs (.inr (.inr (.inr v))))) (zero_add _)
  · obtain ⟨⟨d, b, c⟩, hv⟩ := v
    simp only [psiInvNumR]
    have hP := (hadj.mul (grMat_bigM_aSub μ ν lam d)).mul hO
    exact isWeightedHomogeneous_of_eq (hP (toB μ lam b) (toB μ lam c))
      (by simp only [bcell_toB, zero_add, add_zero, lWt, wT, Sum.elim_inl, Sum.elim_inr,
        chartWt]; rfl)
  · obtain ⟨k, l⟩ := p
    simp only [psiInvNumR]
    have hG : IsWeightedHomogeneous (aWt μ ν lam) (gM μ ν lam (aSub μ ν lam) k l)
        (cellWt l.1 - cellWt k.1) :=
      isWeightedHomogeneous_of_eq (hO (.inl k) (.inl l)) (by simp only [zero_add, bcell])
    have hI : IsWeightedHomogeneous (aWt μ ν lam)
        (if k = l then (1 : MvPolynomial (AVar μ ν lam) ℂ) else 0) (cellWt l.1 - cellWt k.1) := by
      split_ifs with hkl
      · subst hkl
        exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _) (by rw [sub_self])
      · exact isWeightedHomogeneous_zero ℂ _ _
    exact isWeightedHomogeneous_of_eq (hdet.mul (isWeightedHomogeneous_sub hG hI))
      (by simp only [zero_add, lWt, Sum.elim_inr, glWt])

/-- The degree-1 part of a polynomial of degree `m` for `w` has the degree
`m + (total degree 1)` for `w` refined by the total degree. -/
theorem homogeneousComponent_one_refine {σ : Type*} (w : σ → TBasis →₀ ℤ)
    {f : MvPolynomial σ ℂ} {m : TBasis →₀ ℤ} (hf : IsWeightedHomogeneous w f m) :
    IsWeightedHomogeneous (refineW TBasis.deg w) (homogeneousComponent 1 f)
      (m + Finsupp.single TBasis.deg 1) := by
  intro d hd
  rw [coeff_homogeneousComponent] at hd
  split_ifs at hd with hdeg
  · rw [StairTC.weight_refineW, hf hd, hdeg]
    simp
  · exact absurd rfl hd

end Weights

end ChartNum

end

end WGA

end UnionCorr
