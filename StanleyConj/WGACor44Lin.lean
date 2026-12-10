import StanleyConj.WGACor44Defs
import StanleyConj.WindowVertex

/-!
# Corollary 4.5: the linear parts of the entries of `ℰ` at `p`

`stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026, numbering of
the build of 8 December 2026, ours and unpublished, called the note), proof of Corollary 4.5
(`cor:low`, lines 674–679): "The linear part of an entry `ℰ_{k,c}`, `c ∈ B^∂`, is the linear form
`Λ(·)_{k,c}` on `T ⊕ Nm_PQ` plus a linear form in the coordinates of `gl_S²`". Here this is
computed in the coordinates `AVar μ ν lam` centred at `p` (`aPt`), for every entry `(k, c)`.

Notation as in `WGAChartDefs.lean` (the space `𝔸 = 𝔸_μ × 𝔸_PQ × gl_S² × 𝔸_ν`, its coordinates
`AVar`, the point `p = aPt`, the matrix `ℰ = calE`, `B^∂ = bdCells μ`) and in `WGADefs.lean`
(`Nm ⊕ Nm_PQ`, the tangent space of `𝔸_μ × 𝔸_PQ` at `(0, P_T, Q_T)`; `T ⊕ Nm_PQ = tanPQ`; the
linear map `Λ = Lam`).

* `dP p z G`: the derivative at `p` of the polynomial `G` in the direction `z`, which is the value
  at `z` of the linear part of the translate `G(· + p)`. `dMat` is the same for a matrix of
  polynomials, and `dMat_mul` is the product rule.
* `tpqL`, `acL`: the components of a vector of `𝔸` in `Nm ⊕ Nm_PQ` and in `gl_S² × 𝔸_ν`.
* `betaL`: the linear form `(x, y) ↦ x Q̃_T - y P̃_T` on `gl_S² × 𝔸_ν` (the coordinates of `X - X_T`
  and `Y - Y_T` are `x` and `y`).
* `linE`: the derivative of `ℰ` at `p`, `Λ` on the component in `Nm ⊕ Nm_PQ` plus `betaL` on the
  component in `gl_S² × 𝔸_ν`.
* `dP_calE`: the derivative at `p` of the entry `ℰ_{k,c}` is `linE (·) (k, c)`.
* `eval_calE_aPt`: `ℰ(p) = 0`.

The helper declarations are in the namespace `UnionCorr.WGA.Cor44`.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace Cor44

open Window

noncomputable section

/-! ## Derivatives at a point -/

section Deriv

variable {σ : Type*}

/-- The derivative at `p` of `G` in the direction `z`: the value at `z` of the linear part of the
translate `G(· + p)`. -/
def dP (p z : σ → ℂ) (G : MvPolynomial σ ℂ) : ℂ := lin1 z (transl p G)

variable (p z : σ → ℂ)

theorem dP_add (G H : MvPolynomial σ ℂ) : dP p z (G + H) = dP p z G + dP p z H := by
  simp only [dP, map_add, lin1_add]

theorem dP_sub (G H : MvPolynomial σ ℂ) : dP p z (G - H) = dP p z G - dP p z H := by
  simp only [dP, map_sub, lin1_sub]

theorem dP_mul (G H : MvPolynomial σ ℂ) :
    dP p z (G * H) = eval p G * dP p z H + dP p z G * eval p H := by
  simp only [dP, map_mul, lin1_mul, constantCoeff_transl]

theorem dP_C (a : ℂ) : dP p z (C a) = 0 := by
  simp only [dP, transl, aeval_C, algebraMap_eq, lin1_C]

theorem dP_zero : dP p z (0 : MvPolynomial σ ℂ) = 0 := by
  rw [← C_0, dP_C]

theorem dP_one : dP p z (1 : MvPolynomial σ ℂ) = 0 := by
  rw [← C_1, dP_C]

theorem dP_X (v : σ) : dP p z (X v) = z v := by
  simp only [dP, transl, aeval_X, lin1_add, lin1_X, lin1_C, add_zero]

theorem dP_sum {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial σ ℂ) :
    dP p z (∑ i ∈ s, G i) = ∑ i ∈ s, dP p z (G i) := by
  simp only [dP, map_sum, lin1_sum]

/-- The derivatives at `p` of the entries of a matrix of polynomials. -/
def dMat {m n : Type*} (M : Matrix m n (MvPolynomial σ ℂ)) : Matrix m n ℂ := M.map (dP p z)

/-- The derivative at `p` in the direction `z` of a sum of matrices is the sum of the
derivatives. -/
theorem dMat_add {m n : Type*} (M N : Matrix m n (MvPolynomial σ ℂ)) :
    dMat p z (M + N) = dMat p z M + dMat p z N := by
  ext i j
  simp only [dMat, Matrix.map_apply, Matrix.add_apply, dP_add]

/-- The derivative at `p` in the direction `z` of a difference of matrices is the difference of
the derivatives. -/
theorem dMat_sub {m n : Type*} (M N : Matrix m n (MvPolynomial σ ℂ)) :
    dMat p z (M - N) = dMat p z M - dMat p z N := by
  ext i j
  simp only [dMat, Matrix.map_apply, Matrix.sub_apply, dP_sub]

/-- The product rule for matrices: `D(M N) = M(p) D(N) + D(M) N(p)`. -/
theorem dMat_mul {l m n : Type*} [Fintype m] (M : Matrix l m (MvPolynomial σ ℂ))
    (N : Matrix m n (MvPolynomial σ ℂ)) :
    dMat p z (M * N) = M.map (eval p) * dMat p z N + dMat p z M * N.map (eval p) := by
  ext i j
  simp only [dMat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, dP_sum, dP_mul,
    Finset.sum_add_distrib]

end Deriv

/-! ## The factors of `ℰ` at `p` -/

variable (μ ν lam : YoungDiagram)

/-- The generic point of `𝔸`: the coordinate functions. -/
abbrev XA : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ := X

/-- The coordinates `z_1` of `p` are `0`. -/
theorem aPt_inl (v : ChartVar μ) : aPt μ ν lam (Sum.inl v) = 0 := rfl

theorem aPt_inr_inl (v : PQVar μ lam) :
    aPt μ ν lam (Sum.inr (Sum.inl v)) = ptMat μ lam v.1.1 v.1.2.1 v.1.2.2 := rfl

/-- The coordinates of `p` in `gl_S² × 𝔸_ν` (those of `X - X_T`, `Y - Y_T` and `z_2`) are `0`. -/
theorem aPt_inr_inr (v : ACoord μ ν lam) : aPt μ ν lam (Sum.inr (Sum.inr v)) = 0 := rfl

theorem ptMat_eq_zero (d : Dir) (k : Skew μ lam) (c : Cell μ) (h : step d c.1 ∈ μ.cells) :
    ptMat μ lam d k c = 0 := by
  have hk := (Finset.mem_sdiff.1 k.2).2
  rw [ptMat, if_neg]
  intro hkc
  exact hk (hkc ▸ h)

/-- At `p`, the matrix `X` (for `.x`) or `Y` (for `.y`) of the generic point of `𝔸` is `X_T`
or `Y_T` (`skewMat μ lam d`). -/
theorem map_xyM (d : Dir) :
    (xyM μ ν lam (XA μ ν lam) d).map (eval (aPt μ ν lam)) = skewMat μ lam d := by
  ext k l
  simp only [Matrix.map_apply, xyM, map_add, eval_X, aPt_inr_inr, add_zero, skewMat]
  split_ifs <;> simp

/-- At `p`, the matrix `P̃` (for `.x`) or `Q̃` (for `.y`) of the generic point of `𝔸` is `P̃_T`
or `Q̃_T` (`ptMat μ lam d`). -/
theorem map_pqM (d : Dir) :
    (pqM μ ν lam (XA μ ν lam) d).map (eval (aPt μ ν lam)) = ptMat μ lam d := by
  ext k c
  simp only [Matrix.map_apply, pqM]
  split_ifs with h
  · rw [map_zero, ptMat_eq_zero μ lam d k c h]
  · simp only [XA, eval_X]
    exact aPt_inr_inl μ ν lam _

/-- At `p`, the matrix `X_μ(z_1)` (for `.x`) or `Y_μ(z_1)` (for `.y`) of the generic point of `𝔸`
is `X_1` or `Y_1` (`mat0 μ d`). -/
theorem map_mulMat (d : Dir) :
    (mulMat μ (zOne μ ν lam (XA μ ν lam)) d).map (eval (aPt μ ν lam)) = mat0 μ d := by
  ext b c
  simp only [Matrix.map_apply, mulMat, mat0, zOne]
  split_ifs <;> simp <;> exact aPt_inl μ ν lam _

/-- The matrix of the coordinates of `X - X_T` (for `.x`) or `Y - Y_T` (for `.y`) at a point of
`gl_S² × 𝔸_ν`. -/
def glM (z : ACoord μ ν lam → ℂ) (d : Dir) : Matrix (Skew μ lam) (Skew μ lam) ℂ :=
  fun k l => z (Sum.inl (d, k, l))

theorem dMat_xyM (z : AVar μ ν lam → ℂ) (d : Dir) :
    dMat (aPt μ ν lam) z (xyM μ ν lam (XA μ ν lam) d) =
      glM μ ν lam (fun a => z (Sum.inr (Sum.inr a))) d := by
  ext k l
  simp only [dMat, Matrix.map_apply, xyM, dP_add, dP_X, glM]
  split_ifs <;> simp [dP_one, dP_zero]

theorem dMat_pqM (z : AVar μ ν lam → ℂ) (d : Dir) :
    dMat (aPt μ ν lam) z (pqM μ ν lam (XA μ ν lam) d) =
      pqMat μ lam d (fun q => z (Sum.inr (Sum.inl q))) := by
  ext k c
  show _ = if h : step d c.1 ∉ μ.cells then z (Sum.inr (Sum.inl ⟨(d, k, c), h⟩)) else 0
  simp only [dMat, Matrix.map_apply, pqM]
  split_ifs <;> simp [dP_X, dP_zero]

theorem dMat_mulMat (z : AVar μ ν lam → ℂ) (d : Dir) :
    dMat (aPt μ ν lam) z (mulMat μ (zOne μ ν lam (XA μ ν lam)) d) =
      tanMat μ d (fun c => z (Sum.inl c)) := by
  ext b c
  show _ = if h : step d c.1 ∉ μ.cells then z (Sum.inl ⟨(d, b, c), h⟩) else 0
  simp only [dMat, Matrix.map_apply, mulMat, zOne]
  split_ifs <;> simp [dP_X, dP_zero, dP_one]

/-! ## The linear maps -/

/-- The coordinates of `Nm ⊕ Nm_PQ` inside the coordinates of `𝔸`. -/
def tv : TPQVar μ lam → AVar μ ν lam := Sum.elim Sum.inl (fun q => Sum.inr (Sum.inl q))

/-- The coordinates of `gl_S² × 𝔸_ν` inside the coordinates of `𝔸`. -/
def ac : ACoord μ ν lam → AVar μ ν lam := fun a => Sum.inr (Sum.inr a)

/-- The component in `Nm ⊕ Nm_PQ` of a vector of `𝔸`. -/
def tpqL : (AVar μ ν lam → ℂ) →ₗ[ℂ] (TPQVar μ lam → ℂ) := LinearMap.funLeft ℂ ℂ (tv μ ν lam)

/-- The component in `gl_S² × 𝔸_ν` of a vector of `𝔸`. -/
def acL : (AVar μ ν lam → ℂ) →ₗ[ℂ] (ACoord μ ν lam → ℂ) := LinearMap.funLeft ℂ ℂ (ac μ ν lam)

/-- **The linear form `x Q̃_T - y P̃_T`** on `gl_S² × 𝔸_ν`, with values in the matrices from
`ℂ^{B_μ}` to `ℂ^S`, written as functions of the pairs `(k, c)`. Here `x` and `y` are the
matrices of the coordinates of `X - X_T` and `Y - Y_T`. -/
def betaL : (ACoord μ ν lam → ℂ) →ₗ[ℂ] (Skew μ lam × Cell μ → ℂ) where
  toFun z := fun v =>
    (glM μ ν lam z .x * ptMat μ lam .y - glM μ ν lam z .y * ptMat μ lam .x) v.1 v.2
  map_add' z z' := by
    funext v
    simp only [glM, Matrix.sub_apply, Matrix.mul_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring
  map_smul' a z := by
    funext v
    simp only [glM, Matrix.sub_apply, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_assoc, mul_sub]

/-- **The derivative of `ℰ` at `p`**: `Λ` on the component in `Nm ⊕ Nm_PQ` plus `x Q̃_T - y P̃_T`
on the component in `gl_S² × 𝔸_ν`. -/
def linE : (AVar μ ν lam → ℂ) →ₗ[ℂ] (Skew μ lam × Cell μ → ℂ) :=
  Lam μ lam ∘ₗ tpqL μ ν lam + betaL μ ν lam ∘ₗ acL μ ν lam

/-- The coordinate `v` of the component of `z` in `Nm ⊕ Nm_PQ` is the coordinate `tv v` of `z`. -/
theorem tpqL_apply (z : AVar μ ν lam → ℂ) (v : TPQVar μ lam) :
    tpqL μ ν lam z v = z (tv μ ν lam v) := rfl

/-- The coordinate `a` of the component of `z` in `gl_S² × 𝔸_ν` is the coordinate `ac a` of
`z`. -/
theorem acL_apply (z : AVar μ ν lam → ℂ) (a : ACoord μ ν lam) :
    acL μ ν lam z a = z (ac μ ν lam a) := rfl

/-! ## The derivative of `ℰ` at `p` -/

/- Proof (source). `window_germ_algebraic.tex`, proof of Corollary 4.5, lines 674–676: "The
linear part of an entry $\cE_{k,c}$, $c\in B^\partial$, is the linear form
$\Lambda(\cdot)_{k,c}$ on $T\oplus\mathrm{Nm}_{PQ}$ plus a linear form in the coordinates of
$\gl_S^2$". The note gives no computation. The Lean proof: write $X = X_T + x$, $Y = Y_T + y$,
$\tilde P = \tilde P_T + p$, $\tilde Q = \tilde Q_T + q$, $X_\mu(z_1) = X_1 + a$,
$Y_\mu(z_1) = Y_1 + b$, where $x, y, p, q, a, b$ are linear in the coordinates centred at $p$.
The product rule (`dMat_mul`) applied to the four products of
$\cE = X\tilde Q + \tilde P Y_\mu(z_1) - Y\tilde P - \tilde Q X_\mu(z_1)$ gives the linear part
$X_T q + x\tilde Q_T + \tilde P_T b + p Y_1 - Y_T p - y \tilde P_T - \tilde Q_T a - q X_1
= \Lambda(a, b, p, q) + (x\tilde Q_T - y\tilde P_T)$, for every entry $(k, c)$. -/
/-- **The linear part of `ℰ` at `p`** (proof of Corollary 4.5, lines 674–676): the derivative at
`p` of the entry `ℰ_{k,c}` in the direction `z` is `linE z (k, c)`. -/
theorem dP_calE (z : AVar μ ν lam → ℂ) (k : Skew μ lam) (c : Cell μ) :
    dP (aPt μ ν lam) z (calE μ ν lam (XA μ ν lam) k c) = linE μ ν lam z (k, c) := by
  have h1 : dP (aPt μ ν lam) z (calE μ ν lam (XA μ ν lam) k c) =
      dMat (aPt μ ν lam) z (calE μ ν lam (XA μ ν lam)) k c := rfl
  have hs : tpqSnd μ lam (tpqL μ ν lam z) = fun q => z (Sum.inr (Sum.inl q)) := rfl
  have hf : tpqFst μ lam (tpqL μ ν lam z) = fun c => z (Sum.inl c) := rfl
  rw [h1, calE, dMat_sub, dMat_sub, dMat_add, dMat_mul, dMat_mul, dMat_mul, dMat_mul, map_xyM,
    map_xyM, map_pqM, map_pqM, map_mulMat, map_mulMat, dMat_xyM, dMat_xyM, dMat_pqM, dMat_pqM,
    dMat_mulMat, dMat_mulMat]
  have ha : acL μ ν lam z = fun a => z (Sum.inr (Sum.inr a)) := rfl
  simp only [linE, LinearMap.add_apply, LinearMap.comp_apply, Lam, betaL, LinearMap.coe_mk,
    AddHom.coe_mk, hs, hf, ha, Matrix.add_apply, Matrix.sub_apply, Pi.add_apply]
  ring

/-- **`ℰ(p) = 0`**: the matrix `ℰ` vanishes at the point `p` (the identity `ptRel`). -/
theorem map_calE_aPt :
    (calE μ ν lam (XA μ ν lam)).map (eval (aPt μ ν lam)) = 0 := by
  rw [calE, Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
    Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    map_xyM, map_xyM, map_pqM, map_pqM, map_mulMat, map_mulMat, Onto.ptRel]
  abel

/-- Every entry `ℰ_{k,c}` of `ℰ` vanishes at `p`. -/
theorem eval_calE_aPt (k : Skew μ lam) (c : Cell μ) :
    eval (aPt μ ν lam) (calE μ ν lam (XA μ ν lam) k c) = 0 := by
  have h := congrFun (congrFun (map_calE_aPt μ ν lam) k) c
  rwa [Matrix.map_apply] at h

end

end Cor44

end WGA

end UnionCorr
