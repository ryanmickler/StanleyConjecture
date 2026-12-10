import StanleyConj.WGAEmptyDefs

/-!
# The window germ theorem for `μ = ∅`: `Ψ` and `Ψ'` are inverse bijections

Proves that `Ψ` and `Ψ'` are inverse bijections between `𝔏°_T × GL_S` and the set of the points
with `det G ≠ 0` and `(X, Y, z_2) ∈ 𝒜°_T`, in the case `μ = ∅`. It is the statement made in §7 of
`window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called the note below,
lines 805–822) "as in Proposition 2.3". The definitions are in `WGAEmptyDefs.lean`. Here `S = B_λ`,
`𝔏°_T = unionSet ⊥ ν lam` is the set of the chart points of the triples `(I_1, I_2, I_1 ∩ I_2)`
with `I_1 + I_2 = ℂ[x, y]`, `𝒜°_T = Window.Aset ⊥ ν lam` is the set of the points `(X, Y, z_2)`
with `XY = YX`, `(X, Y)` cyclic, `z_2` in the chart `U_ν` and `I(z_2)` the annihilator of `ℂ^S`,
and `G` is the matrix with the columns `m_b(X, Y) v`, `b ∈ S`. This file proves the statement at
the points:
* `psiE_mem_Aset`, `gE_psiE`, `psiEInv_psiE`: for `(z_2, z_3) ∈ 𝔏°_T` and `det g ≠ 0`, the point
  `Ψ(z_2, z_3, g)` has `(X, Y, z_2) ∈ 𝒜°_T`, its matrix `G` is `g`, and `Ψ' ∘ Ψ` is the identity;
* `psiEInv_mem_unionSet`, `gOf_psiEInv`, `psiE_psiEInv`: for `(X, Y, z_2) ∈ 𝒜°_T` and
  `det G ≠ 0`, the point `Ψ'(v, X, Y, z_2)` lies in `𝔏°_T × GL_S` and `Ψ ∘ Ψ'` is the identity.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace Empty

open Window

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## Matrix identities -/

section MatrixLemmas

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `m_{xb}(A, B) = A m_b(A, B)`. -/
theorem cellMat_step_x (A B : Matrix n n R) (b : ℕ × ℕ) :
    cellMat A B (step .x b) = A * cellMat A B b := by
  simp only [cellMat, step, pow_succ', Matrix.mul_assoc]

/-- `m_{yb}(A, B) = B m_b(A, B)` for commuting `A`, `B`. -/
theorem cellMat_step_y (A B : Matrix n n R) (h : A * B = B * A) (b : ℕ × ℕ) :
    cellMat A B (step .y b) = B * cellMat A B b := by
  have hc : B * A ^ b.2 = A ^ b.2 * B := (Commute.pow_right (show Commute B A from h.symm) b.2).eq
  simp only [cellMat, step]
  rw [pow_succ', ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc]

/-- `Q (P A Q) P = A` when `Q P = 1`. -/
theorem conj_conj_cancel {P Q A : Matrix n n R} (hQP : Q * P = 1) : Q * (P * A * Q) * P = A := by
  rw [show Q * (P * A * Q) * P = (Q * P) * A * (Q * P) by simp only [Matrix.mul_assoc], hQP,
    Matrix.one_mul, Matrix.mul_one]

/-- `(P A Q)(P B Q) = P (A B) Q` when `Q P = 1`. -/
theorem conj_mul_conj {P Q A B : Matrix n n R} (hQP : Q * P = 1) :
    (P * A * Q) * (P * B * Q) = P * (A * B) * Q := by
  rw [show (P * A * Q) * (P * B * Q) = P * A * (Q * P) * B * Q by simp only [Matrix.mul_assoc],
    hQP, Matrix.mul_one, Matrix.mul_assoc P A B]

/-- For matrices with `Q P = 1` and commuting matrices `A`, `B`, the matrices `P A Q` and `P B Q`
commute. -/
theorem conj_comm {P Q A B : Matrix n n R} (hQP : Q * P = 1) (h : A * B = B * A) :
    (P * A * Q) * (P * B * Q) = (P * B * Q) * (P * A * Q) := by
  rw [conj_mul_conj hQP, conj_mul_conj hQP, h]

/-- `f` vanishes at `(P A Q, P B Q)` exactly when it vanishes at `(A, B)`, for `P Q = Q P = 1`. -/
theorem evalPair_conj_eq_zero_iff {P Q A B : Matrix n n ℂ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (f : Plane) : evalPair (P * A * Q) (P * B * Q) f = 0 ↔ evalPair A B f = 0 := by
  have hA : P * A = (P * A * Q) * P := by rw [Matrix.mul_assoc _ Q P, hQP, Matrix.mul_one]
  have hB : P * B = (P * B * Q) * P := by rw [Matrix.mul_assoc _ Q P, hQP, Matrix.mul_one]
  have hi := ChartNest.intertwine_evalPair hA hB f
  constructor
  · intro h
    rw [h, Matrix.zero_mul] at hi
    calc evalPair A B f = Q * (P * evalPair A B f) := by
          rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = 0 := by rw [hi, Matrix.mul_zero]
  · intro h
    rw [h, Matrix.mul_zero] at hi
    calc evalPair (P * A * Q) (P * B * Q) f = evalPair (P * A * Q) (P * B * Q) f * P * Q := by
          rw [Matrix.mul_assoc _ P Q, hPQ, Matrix.mul_one]
      _ = 0 := by rw [← hi, Matrix.zero_mul]

/-- `f(φ A, φ B) = φ(f(A, B))` for an isomorphism of algebras `φ`. -/
theorem evalPair_algEquiv' {m' : Type*} [Fintype m'] [DecidableEq m']
    (φ : Matrix n n ℂ ≃ₐ[ℂ] Matrix m' m' ℂ) (A B : Matrix n n ℂ) (f : Plane) :
    evalPair (φ A) (φ B) f = φ (evalPair A B f) := by
  refine MvPolynomial.induction_on' f (fun d a => ?_) (fun p q hp hq => ?_)
  · rw [ChartBasis.evalPair_monomial, ChartBasis.evalPair_monomial, map_smul, map_mul, map_pow,
      map_pow]
  · rw [ChartBasis.evalPair_add, ChartBasis.evalPair_add, hp, hq, map_add]

end MatrixLemmas

/-! ## The empty diagram -/

theorem isChartPoint_bot (z : ChartVar ⊥ → ℂ) : IsChartPoint ⊥ z := by
  ext i j
  exact isEmptyElim i

/-- `I(z) = ℂ[x, y]` for the empty diagram: the matrices are `0 × 0`. -/
theorem pointIdeal_bot (z : ChartVar ⊥ → ℂ) : pointIdeal ⊥ z = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  apply Ideal.subset_span
  show evalPair _ _ (1 : Plane) = 0
  ext i j
  exact isEmptyElim i

/-! ## The boxes of `λ/∅` -/

section Boxes

variable (lam : YoungDiagram)

@[simp] theorem cellOf_skewOf (b : Cell lam) : cellOf lam (skewOf lam b) = b := rfl

@[simp] theorem skewOf_cellOf (k : Skew ⊥ lam) : skewOf lam (cellOf lam k) = k := rfl

theorem lamS_apply (z : ChartVar lam → R) (d : Dir) (k l : Skew ⊥ lam) :
    lamS lam z d k l = mulMat lam z d (cellOf lam k) (cellOf lam l) := rfl

theorem zero_mem_of_skew (k : Skew ⊥ lam) : (0, 0) ∈ lam.cells :=
  lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) (Finset.mem_sdiff.1 k.2).1

theorem eZ_eq (h0 : (0, 0) ∈ lam.cells) :
    (eZ lam : Skew ⊥ lam → R) = Pi.single (skewOf lam ⟨(0, 0), h0⟩) 1 := by
  funext k
  simp only [eZ, Pi.single_apply, Subtype.ext_iff, skewOf]

/-- The column of `X_λ(z)` or `Y_λ(z)` of a cell `c` with `step d c ∈ λ` is `e_{step d c}`. -/
theorem lamS_mulVec_single (z : ChartVar lam → R) (d : Dir) (c : Cell lam)
    (h : step d c.1 ∈ lam.cells) :
    lamS lam z d *ᵥ Pi.single (skewOf lam c) 1 = Pi.single (skewOf lam ⟨step d c.1, h⟩) 1 := by
  rw [Matrix.mulVec_single_one]
  funext i
  simp only [Matrix.col_apply, lamS_apply, cellOf_skewOf, mulMat, Pi.single_apply, Subtype.ext_iff,
    skewOf, cellOf]
  exact dif_neg (not_not.2 h)

/-- `m_b(X_λ(z), Y_λ(z)) e_0 = e_b` for every `b ∈ S = B_λ` and every point `z`. -/
theorem cellMat_lamS_eZ (z : ChartVar lam → R) (l : Skew ⊥ lam) :
    cellMat (lamS lam z .x) (lamS lam z .y) l.1 *ᵥ eZ lam = Pi.single l 1 := by
  have h0 := zero_mem_of_skew lam l
  rw [eZ_eq lam h0]
  exact cellMat_mulVec_single lam (skewOf lam) _ _ (fun c h => lamS_mulVec_single lam z .x c h)
    (fun c h => lamS_mulVec_single lam z .y c h) (cellOf lam l) h0

/-- At the point `z = 0` of the chart of `λ`, the matrix `X_λ(0)` (for `.x`) or `Y_λ(0)` (for
`.y`), with rows and columns indexed by `S = B_λ`, has the entry `1` at `(k, l)` when
`k = step d l` and `0` otherwise. -/
theorem lamS_zero (d : Dir) (k l : Skew ⊥ lam) :
    lamS lam (0 : ChartVar lam → R) d k l = if k.1 = step d l.1 then 1 else 0 := by
  rw [lamS_apply]
  by_cases hs : step d l.1 ∈ lam.cells
  · simp only [mulMat, cellOf]
    exact dif_neg (not_not.2 hs)
  · have hne : k.1 ≠ step d l.1 := fun h => hs (h ▸ (Finset.mem_sdiff.1 k.2).1)
    simp only [mulMat, cellOf, hs, not_false_eq_true, dite_true, Pi.zero_apply, hne, if_false]
    rfl

/-- For `z ∈ U_λ`, the matrices `X_λ(z)` and `Y_λ(z)` with rows and columns indexed by `S` commute. -/
theorem lamS_comm {z : ChartVar lam → ℂ} (hz : IsChartPoint lam z) :
    lamS lam z .x * lamS lam z .y = lamS lam z .y * lamS lam z .x := by
  have hz' : mulMat lam z .x * mulMat lam z .y = mulMat lam z .y * mulMat lam z .x := hz
  rw [lamS, lamS, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hz']

theorem lamS_eq_reindex (z : ChartVar lam → ℂ) (d : Dir) :
    lamS lam z d = Matrix.reindexAlgEquiv ℂ ℂ (eS lam).symm (mulMat lam z d) := by
  rw [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Equiv.symm_symm]
  rfl

theorem evalPair_lamS_eq_zero_iff (z : ChartVar lam → ℂ) (f : Plane) :
    evalPair (lamS lam z .x) (lamS lam z .y) f = 0 ↔
      evalPair (mulMat lam z .x) (mulMat lam z .y) f = 0 := by
  rw [lamS_eq_reindex, lamS_eq_reindex, evalPair_algEquiv']
  exact map_eq_zero_iff _ (AlgEquiv.injective _)

end Boxes

/-! ## The base points -/

section Base

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

/-- At the base point (all coordinates `0`), the matrices `X`, `Y` are `X_T = X_λ(0)` and
`Y_T = Y_λ(0)`, with rows and columns indexed by `S`. -/
theorem xyE_zero (d : Dir) : xyE (0 : EVar ν lam F → R) d = lamS lam 0 d := by
  ext k l
  rw [lamS_zero]
  simp [xyE]

theorem vE_zero : vE ι (0 : EVar ν lam F → R) = eZ lam := by
  funext k
  simp [vE]

/-- **`G(e_0, X_T, Y_T, 0) = 1`**. -/
theorem gE_zero : gE ι (0 : EVar ν lam F → R) = 1 := by
  ext k l
  have h := congrFun (cellMat_lamS_eZ lam (0 : ChartVar lam → R) l) k
  simp only [gE, Matrix.of_apply, xyE_zero, vE_zero]
  rw [h, Pi.single_apply, Matrix.one_apply]

end Base

/-! ## From `𝔏°_T × GL_S` to `𝒜°_T × ℂ^S` -/

section Forward

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

theorem xyE_psiE (x : LVar ⊥ ν lam → ℂ) (d : Dir) :
    xyE (psiE ι x) d = gOf ⊥ ν lam x * lamS lam (zThreeL ⊥ ν lam x) d * (gOf ⊥ ν lam x)⁻¹ := by
  ext k l
  simp only [xyE, psiE]
  ring

theorem vE_psiE (x : LVar ⊥ ν lam → ℂ) : vE ι (psiE ι x) = gOf ⊥ ν lam x *ᵥ eZ lam := by
  funext k
  simp only [vE, psiE, Equiv.apply_symm_apply]
  ring

/-- For `det g ≠ 0`: `m_b(g A g⁻¹, g B g⁻¹) (g e_0) = g e_b`, with `A`, `B` the matrices of `z_3`. -/
theorem cellMat_psiE (x : LVar ⊥ ν lam → ℂ) (hx : (gOf ⊥ ν lam x).det ≠ 0) (l : Skew ⊥ lam) :
    cellMat (xyE (psiE ι x) .x) (xyE (psiE ι x) .y) l.1 *ᵥ vE ι (psiE ι x) =
      gOf ⊥ ν lam x *ᵥ Pi.single l 1 := by
  have hu : IsUnit (gOf ⊥ ν lam x).det := isUnit_iff_ne_zero.2 hx
  have h1 := Matrix.mul_nonsing_inv _ hu
  have h2 := Matrix.nonsing_inv_mul _ hu
  rw [xyE_psiE, xyE_psiE, vE_psiE, ChartNest.cellMat_conj h1 h2, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one, ← Matrix.mulVec_mulVec,
    cellMat_lamS_eZ]

/-- **`G ∘ Ψ = g`**: the columns of `G` at `Ψ(z_2, z_3, g)` are `g e_b`. -/
theorem gE_psiE (x : LVar ⊥ ν lam → ℂ) (hx : (gOf ⊥ ν lam x).det ≠ 0) :
    gE ι (psiE ι x) = gOf ⊥ ν lam x := by
  ext k l
  have h := congrFun (cellMat_psiE ι x hx l) k
  simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
  exact h

/- Proof (source). Note §7, lines 813–816 ("As in Proposition 2.3, `Ψ` and `Ψ'` are inverse
bijections"). In TeX: let $A = X_\lambda(z_3)$, $B = Y_\lambda(z_3)$ and $\det g \ne 0$. The point
$\Psi(z_2, z_3, g)$ has $X = gAg^{-1}$, $Y = gBg^{-1}$, $v = g e_0$, so the column $b$ of $G$ is
$m_b(X, Y) v = g\, m_b(A, B)\, e_0 = g e_b$, because $m_b(A, B) e_0 = e_b$ for every $b \in B_\lambda$
and every point $z_3$ of the chart space. Hence $G = g$, $G^{-1} X G = A$ and $G^{-1} Y G = B$, whose
entries in the places of the coordinates of $\mathbb A_\lambda$ are those coordinates of $z_3$,
and the last coordinates of $\Psi'(\Psi(z_2, z_3, g))$ are the entries of $g - 1$. Not a separate
step of the note, which refers to the proof of Proposition 2.3. -/
/-- **`Ψ' ∘ Ψ = id`** where `det g ≠ 0`. -/
theorem psiEInv_psiE (x : LVar ⊥ ν lam → ℂ) (hx : (gOf ⊥ ν lam x).det ≠ 0) :
    psiEInv ι (psiE ι x) = x := by
  have hG := gE_psiE ι x hx
  have h2 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hx)
  funext v
  rcases v with ((v | v | v) | p)
  · exact isEmptyElim v
  · rfl
  · obtain ⟨⟨d, b, c⟩, hv⟩ := v
    simp only [psiEInv, hG, xyE_psiE, conj_conj_cancel h2, lamS_apply, cellOf_skewOf]
    simp only [mulMat, hv, not_false_eq_true, dite_true]
    rfl
  · obtain ⟨k, l⟩ := p
    simp only [psiEInv, hG, gOf, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    ring

/-- The columns of an invertible matrix span `ℂ^S`. -/
theorem mem_span_cols (g : Matrix (Skew ⊥ lam) (Skew ⊥ lam) ℂ) (hg : g.det ≠ 0)
    (M : Submodule ℂ (Skew ⊥ lam → ℂ)) (hM : ∀ l, g *ᵥ Pi.single l 1 ∈ M) : M = ⊤ := by
  have h1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg)
  have key : ∀ w : Skew ⊥ lam → ℂ, g *ᵥ w = ∑ l, w l • (g *ᵥ Pi.single l 1) := by
    intro w
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [eq_top_iff]
  intro u _
  have hu : u = g *ᵥ (g⁻¹ *ᵥ u) := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  rw [hu, key]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hM l)

theorem matAt_eq_xyE (y : EVar ν lam F → ℂ) (d : Dir) :
    matAt (fun a => y (.inl a)) d = xyE y d := rfl

/-- The polynomials vanishing at `(X, Y) = (g A g⁻¹, g B g⁻¹)` are those vanishing at `X_λ(z_3)`,
`Y_λ(z_3)`. -/
theorem evalPair_conj_lamS (g : Matrix (Skew ⊥ lam) (Skew ⊥ lam) ℂ) (hg : g.det ≠ 0)
    (z : ChartVar lam → ℂ) :
    {f | evalPair (g * lamS lam z .x * g⁻¹) (g * lamS lam z .y * g⁻¹) f = 0} =
      {f | evalPair (mulMat lam z .x) (mulMat lam z .y) f = 0} := by
  have hu := isUnit_iff_ne_zero.2 hg
  ext f
  simp only [Set.mem_setOf_eq]
  rw [evalPair_conj_eq_zero_iff (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    evalPair_lamS_eq_zero_iff]

/- Proof (source). Note §7, lines 813–816. In TeX: let $(z_2, z_3) \in \mathfrak L^\circ_T$, that is
$z_2 \in U_\nu$, $z_3 \in U_\lambda$ and $I(z_3) = I(z_2)$ (for $\mu = \varnothing$ the conditions
$I(z_1) + I(z_2) = R$ and $I(z_3) = I(z_1) \cap I(z_2)$ reduce to this, since $I(z_1) = R$), and
let $\det g \ne 0$, $A = X_\lambda(z_3)$, $B = Y_\lambda(z_3)$. Then $X = gAg^{-1}$ and
$Y = gBg^{-1}$ commute because $A$ and $B$ do. The vector $v = g e_0$ is cyclic: the vectors
$X^c Y^r v = g e_{(r,c)}$, $(r, c) \in B_\lambda$, are the columns of $g$. A polynomial $f$ has
$f(X, Y) = 0$ exactly when $f(A, B) = 0$, so the set of these $f$ spans $I(z_3) = I(z_2)$. Hence
$(X, Y, z_2) \in \mathcal A^\circ_T$. Not a separate step of the note. -/
/-- **`Ψ` maps `𝔏°_T × GL_S` into `𝒜°_T × ℂ^S`.** -/
theorem psiE_mem_Aset (x : LVar ⊥ ν lam → ℂ) (hU : (fun v => x (.inl v)) ∈ unionSet ⊥ ν lam)
    (hx : (gOf ⊥ ν lam x).det ≠ 0) : (fun a => psiE ι x (.inl a)) ∈ Aset ⊥ ν lam := by
  obtain ⟨-, hz2, hz3, -, hI⟩ := hU
  have hu : IsUnit (gOf ⊥ ν lam x).det := isUnit_iff_ne_zero.2 hx
  have h2 := Matrix.nonsing_inv_mul _ hu
  refine ⟨?_, ?_, hz2, ?_⟩
  · rw [matAt_eq_xyE, matAt_eq_xyE, xyE_psiE, xyE_psiE]
    exact conj_comm h2 (lamS_comm lam hz3)
  · rw [matAt_eq_xyE, matAt_eq_xyE]
    refine ⟨gOf ⊥ ν lam x *ᵥ eZ lam, mem_span_cols _ hx _ fun l => ?_⟩
    apply Submodule.subset_span
    refine ⟨(l.1.2, l.1.1), ?_⟩
    rw [← vE_psiE ι x, ← cellMat_psiE ι x hx l]
    rfl
  · have hI' : pointIdeal lam (zThreeL ⊥ ν lam x) =
        pointIdeal ν (zTwoL ⊥ ν lam x) := by
      rw [show zThreeL ⊥ ν lam x = comp3 (fun v => x (.inl v)) from rfl, hI, pointIdeal_bot,
        top_inf_eq]
      rfl
    show pointIdeal ν (zTwoL ⊥ ν lam x) = _
    rw [← hI', matAt_eq_xyE, matAt_eq_xyE, xyE_psiE, xyE_psiE, evalPair_conj_lamS _ hx]
    rfl

end Forward

/-! ## From `𝒜°_T × ℂ^S` with `det G ≠ 0` to `𝔏°_T × GL_S` -/

section Backward

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

/-- **`g ∘ Ψ' = G`**: the last coordinates of `Ψ'(y)` are the entries of `G - 1`. -/
theorem gOf_psiEInv (y : EVar ν lam F → ℂ) : gOf ⊥ ν lam (psiEInv ι y) = gE ι y := by
  ext k l
  simp only [gOf, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, psiEInv]
  ring

/-- The column `l` of `G` is `m_l(X, Y) v`. -/
theorem gE_mulVec_single (y : EVar ν lam F → R) (l : Skew ⊥ lam) :
    gE ι y *ᵥ Pi.single l 1 = cellMat (xyE y .x) (xyE y .y) l.1 *ᵥ vE ι y := by
  funext k
  simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  rfl

/-- The column `(0, 0)` of `G` is `v`. -/
theorem gE_mulVec_eZ (y : EVar ν lam F → R) (h0 : (0, 0) ∈ lam.cells) :
    gE ι y *ᵥ eZ lam = vE ι y := by
  rw [eZ_eq lam h0, gE_mulVec_single]
  show cellMat _ _ (0, 0) *ᵥ _ = _
  simp [cellMat]

theorem xyE_mul_cellMat (y : EVar ν lam F → R) (hc : xyE y .x * xyE y .y = xyE y .y * xyE y .x)
    (d : Dir) (b : ℕ × ℕ) :
    xyE y d * cellMat (xyE y .x) (xyE y .y) b = cellMat (xyE y .x) (xyE y .y) (step d b) := by
  cases d
  · rw [cellMat_step_x]
  · rw [cellMat_step_y _ _ hc]

/- Proof (source). Note §7, line 812 ("with `z_3` the coordinates of `G⁻¹ X G` and `G⁻¹ Y G`"). In
TeX: let $XY = YX$ and $\det G \ne 0$. The column $c$ of $G$ is $m_c(X, Y) v$. If $xc \in B_\lambda$,
then $X m_c(X, Y) v = m_{xc}(X, Y) v$ is the column $xc$ of $G$, so the column $c$ of $G^{-1} X G$ is
$e_{xc}$, which is the column $c$ of $X_\lambda(z_3)$. If $yc \in B_\lambda$, the same holds for $Y$,
using $Y X^c = X^c Y$. The other columns of $X_\lambda(z_3)$ and $Y_\lambda(z_3)$ are the
coordinates $z_3$, which are the entries of $G^{-1} X G$ and $G^{-1} Y G$ by definition. Not a
separate step of the note. -/
/-- **`X_λ(z_3) = G⁻¹ X G`** at `Ψ'(y)`, for commuting `X`, `Y` and `det G ≠ 0`: the columns `c`
with `step d c ∈ λ` are `e_{step d c}` because `X m_c(X, Y) v = m_{xc}(X, Y) v` and
`Y m_c(X, Y) v = m_{yc}(X, Y) v`; the others are the coordinates `z_3` by definition. -/
theorem lamS_psiEInv (y : EVar ν lam F → ℂ) (hc : xyE y .x * xyE y .y = xyE y .y * xyE y .x)
    (hG : (gE ι y).det ≠ 0) (d : Dir) :
    lamS lam (zThreeL ⊥ ν lam (psiEInv ι y)) d = (gE ι y)⁻¹ * xyE y d * gE ι y := by
  have h2 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG)
  ext k l
  by_cases hs : step d l.1 ∈ lam.cells
  · have hcol : gE ι y *ᵥ Pi.single (skewOf lam ⟨step d l.1, hs⟩) 1 =
        cellMat (xyE y .x) (xyE y .y) (step d l.1) *ᵥ vE ι y := gE_mulVec_single ι y _
    have hv : ((gE ι y)⁻¹ * xyE y d * gE ι y) *ᵥ Pi.single l 1 =
        Pi.single (skewOf lam ⟨step d l.1, hs⟩) 1 := by
      rw [← Matrix.mulVec_mulVec, gE_mulVec_single, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (M := xyE y d), xyE_mul_cellMat y hc, ← hcol, Matrix.mulVec_mulVec,
        h2, Matrix.one_mulVec]
    have e := congrFun hv k
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at e
    refine (lamS_apply lam _ d k l).trans (Eq.trans ?_ e.symm)
    simp only [mulMat, cellOf, Pi.single_apply, Subtype.ext_iff, skewOf]
    exact dif_neg (not_not.2 hs)
  · rw [lamS_apply]
    exact dif_pos hs

/- Proof (source). Note §7, lines 813–816. In TeX: let $(X, Y, z_2) \in \mathcal A^\circ_T$ and
$\det G \ne 0$, and let $z_3$ be the coordinates of $G^{-1} X G$, $G^{-1} Y G$. By the previous
statement $X_\lambda(z_3) = G^{-1} X G$ and $Y_\lambda(z_3) = G^{-1} Y G$; they commute, so
$z_3 \in U_\lambda$. A polynomial $f$ has $f(X_\lambda(z_3), Y_\lambda(z_3)) = 0$ exactly when
$f(X, Y) = 0$, so $I(z_3)$ is the ideal spanned by the $f$ with $f(X, Y) = 0$, which is $I(z_2)$
because $(X, Y, z_2) \in \mathcal A^\circ_T$. With $I(z_1) = R$ for $\mu = \varnothing$, this is
$(z_1, z_2, z_3) \in \mathfrak L^\circ_T$. The cyclicity of $(X, Y)$ is not used: it follows from
$\det G \ne 0$. Not a separate step of the note. -/
/-- **`Ψ'` maps the points of `𝒜°_T × ℂ^S` with `det G ≠ 0` into `𝔏°_T`.** -/
theorem psiEInv_mem_unionSet (y : EVar ν lam F → ℂ) (hA : (fun a => y (.inl a)) ∈ Aset ⊥ ν lam)
    (hG : (gE ι y).det ≠ 0) : (fun v => psiEInv ι y (.inl v)) ∈ unionSet ⊥ ν lam := by
  obtain ⟨hc, -, hz2, hI⟩ := hA
  rw [matAt_eq_xyE, matAt_eq_xyE] at hc
  have hu := isUnit_iff_ne_zero.2 hG
  have h1 := Matrix.mul_nonsing_inv _ hu
  have h2 := Matrix.nonsing_inv_mul _ hu
  have hL := lamS_psiEInv ι y hc hG
  have hz3 : IsChartPoint lam (zThreeL ⊥ ν lam (psiEInv ι y)) := by
    show mulMat lam (zThreeL ⊥ ν lam (psiEInv ι y)) .x * mulMat lam (zThreeL ⊥ ν lam (psiEInv ι y)) .y =
      mulMat lam (zThreeL ⊥ ν lam (psiEInv ι y)) .y * mulMat lam (zThreeL ⊥ ν lam (psiEInv ι y)) .x
    apply ChartNest.submatrix_inj (eS lam) (eS lam)
    rw [← Matrix.submatrix_mul_equiv _ _ _ (eS lam) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (eS lam) _]
    show lamS lam _ .x * lamS lam _ .y = lamS lam _ .y * lamS lam _ .x
    rw [hL, hL]
    exact conj_comm h1 hc
  refine ⟨isChartPoint_bot _, hz2, hz3, by rw [pointIdeal_bot, top_sup_eq], ?_⟩
  rw [pointIdeal_bot, top_inf_eq]
  show pointIdeal lam (zThreeL ⊥ ν lam (psiEInv ι y)) = pointIdeal ν (fun v => y (.inl (.inr v)))
  have hI' : pointIdeal ν (fun v => y (.inl (.inr v))) =
      Ideal.span {f | evalPair (xyE y .x) (xyE y .y) f = 0} := hI
  rw [hI', pointIdeal]
  congr 1
  ext f
  simp only [Set.mem_setOf_eq]
  rw [← evalPair_lamS_eq_zero_iff, hL, hL,
    evalPair_conj_eq_zero_iff h2 h1]

/- Proof (source). Note §7, lines 813–816. In TeX: at $\Psi'(v, X, Y, z_2) = (z_2, z_3, G)$ with
$XY = YX$ and $\det G \ne 0$: $G X_\lambda(z_3) G^{-1} = X$ and $G Y_\lambda(z_3) G^{-1} = Y$ by the
statement on $X_\lambda(z_3)$, and $G e_0$ is the column $(0, 0)$ of $G$, which is
$m_{(0,0)}(X, Y) v = v$. Not a separate step of the note. -/
/-- **`Ψ ∘ Ψ' = id`** on the points of `𝒜°_T × ℂ^S` with `det G ≠ 0`. -/
theorem psiE_psiEInv (y : EVar ν lam F → ℂ) (hc : xyE y .x * xyE y .y = xyE y .y * xyE y .x)
    (hG : (gE ι y).det ≠ 0) : psiE ι (psiEInv ι y) = y := by
  have hu := isUnit_iff_ne_zero.2 hG
  have h1 := Matrix.mul_nonsing_inv _ hu
  funext w
  rcases w with ((v | v) | j)
  · obtain ⟨d, k, l⟩ := v
    simp only [psiE, gOf_psiEInv, lamS_psiEInv ι y hc hG, conj_conj_cancel h1]
    simp only [xyE]
    ring
  · rfl
  · simp only [psiE, gOf_psiEInv, gE_mulVec_eZ ι y (zero_mem_of_skew lam (ι j)), vE,
      Equiv.symm_apply_apply]
    ring

end Backward

end

end Empty

end WGA

end UnionCorr
