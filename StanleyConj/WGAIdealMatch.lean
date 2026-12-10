import StanleyConj.WGAIdealDefs
import StanleyConj.WGAFlatCotangent
import StanleyConj.WGAChartNum

/-!
# Proposition 6.1: the data of Lemma 4.2 for the ideal `𝔞`

Matches the ideal `𝔞` with the data of Lemma 4.2 in the second paragraph of the proof of
Proposition 6.1 (`prop:ideal`) of `window_germ_algebraic.tex` (version of 8 December 2026, ours,
unpublished, called the note below). With `R_0` the local ring of `ℂ[𝔸_μ × 𝔸_PQ]/𝔠_μ` at
`(0, P_T, Q_T)`, the ring `ℂ[𝔸]_p/(𝔠_μ + 𝔧)` is the ring `C` of Lemma 4.2 for `A` and `R_0`, and
`B = C/(f_1, …, f_r)` for the entries `f_i` of the columns `c ∈ B^∂` of `ℰ` (Lemma 2.1),
`r = n(ℓ + μ_0 - 1)`. Their images in `R_0` are the entries of `ℰ` at `X = X_T`, `Y = Y_T`, and
the classes of these in `𝔪_{R_0}/𝔪_{R_0}^2` are the linear forms `(a, b, p, q) ↦
Λ(a, b, p, q)_{k,c}`, which are linearly independent by Proposition 3.2. Here `n = |S|`, `ℓ` is
the number of rows of `μ` and `μ_0` the number of its columns (note (2.1)).

This file matches `aIdeal` (`WGAChartDefs.lean`) with the ideal `sumIdeal 𝔧 𝔠 f` of the
statements `NzdTransfer` and `ReducedTransfer` (`WGAFlatDefs.lean`), and proves the hypothesis
`LinIndepMod` of these statements from Proposition 3.2 (`derivativeOnto`). All statements are
proved.

## The splitting of the variables

`NzdTransfer` has the variables `α ⊕ β`, with `α` the variables of `A` and `β` those of `R_0`. Here
`α = ACoord μ ν lam` (the entries of `X - X_T`, `Y - Y_T` and the coordinates `z_2`) and
`β = TPQVar μ lam = ChartVar μ ⊕ PQVar μ lam` (the coordinates `z_1`, `P`, `Q`), while
`AVar μ ν lam = ChartVar μ ⊕ PQVar μ lam ⊕ ACoord μ ν lam`. The bijection `avarEquiv` moves the
variables, and `locMem_rename_equiv` says that local membership does not change under such a
bijection.

* `aPt_comp_symm`: the point `p` is `(a, b)` with `a = 0` (the point `a_T`) and
  `b = (0, P_T, Q_T)`, the point `Sum.elim 0 (pqPt μ lam)`.
* `aIdeal_map_eq`: `𝔞 = 𝔧 + 𝔠 + (f_1, …, f_r)` after the bijection, with `𝔧 = Aideal`,
  `𝔠 = cPQ` (the ideal `𝔠_μ` in the variables `β`), and `f_i` the entries `ℰ_{k,c}`,
  `c ∈ B^∂`, numbered by `bdEnum`. The other entries of `ℰ` are `0` (Lemma 2.1,
  `calE_col_eq_zero`).
* `linIndepMod_fEnt`: the hypothesis `LinIndepMod` for these data.

## The derivative of `ℰ` at `p`

For a matrix `M` of polynomials in the variables `β`, `dMat b v M` is the matrix of the derivatives
at `b` in the direction `v` of its entries. It satisfies the product rule (`dMat_mul`). The entries
of `ℰ` at `X = X_T`, `Y = Y_T` (`calE μ ν lam yT`) have the derivative `Λ(v)` (`dMat_calE`).
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

open Window

noncomputable section

namespace IdealMatch

/-! ## Local membership under a bijection of the variables -/

/-- **Local membership does not depend on the names of the variables.** For a bijection
`e : σ ≃ τ`, `g` lies in `J ℂ[σ]_p` exactly when `rename e g` lies in `(rename e J) ℂ[τ]_{p ∘ e⁻¹}`. -/
theorem locMem_rename_equiv {σ τ : Type*} (e : σ ≃ τ) (J : Ideal (MvPolynomial σ ℂ))
    (p : σ → ℂ) (g : MvPolynomial σ ℂ) :
    LocMem (J.map (rename e)) (p ∘ e.symm) (rename e g) ↔ LocMem J p g := by
  have hcomp : (p ∘ e.symm) ∘ e = p := funext fun i => by simp
  have hback : ∀ x ∈ J.map (rename e), rename e.symm x ∈ J := by
    intro x hx
    have hle : J.map (rename e) ≤ J.comap (rename e.symm) := by
      rw [Ideal.map_le_iff_le_comap]
      intro y hy
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename, Equiv.symm_comp_self, rename_id]
      exact hy
    exact hle hx
  constructor
  · rintro ⟨h, hh, hm⟩
    refine ⟨rename e.symm h, ?_, ?_⟩
    · rwa [eval_rename]
    · have := hback _ hm
      rwa [map_mul, rename_rename, Equiv.symm_comp_self, rename_id] at this
  · rintro ⟨h, hh, hm⟩
    refine ⟨rename e h, ?_, ?_⟩
    · rwa [eval_rename, hcomp]
    · rw [← map_mul]
      exact Ideal.mem_map_of_mem _ hm

/-! ## The splitting of the variables of `𝔸` -/

variable (μ ν lam : YoungDiagram)

/-- The bijection of the coordinates `AVar μ ν lam = ChartVar μ ⊕ PQVar μ lam ⊕ ACoord μ ν lam`
of `𝔸` with `ACoord μ ν lam ⊕ (ChartVar μ ⊕ PQVar μ lam)`: the variables `α` of `A` first, then
the variables `β` of `R_0`. -/
def avarEquiv : AVar μ ν lam ≃ ACoord μ ν lam ⊕ TPQVar μ lam where
  toFun := Sum.elim (fun v => Sum.inr (Sum.inl v))
    (Sum.elim (fun v => Sum.inr (Sum.inr v)) Sum.inl)
  invFun := Sum.elim (fun w => Sum.inr (Sum.inr w))
    (Sum.elim Sum.inl (fun v => Sum.inr (Sum.inl v)))
  left_inv := by rintro (v | v | v) <;> rfl
  right_inv := by rintro (v | v | v) <;> rfl

/-- The coordinates of `(P_T, Q_T)`: the entries of `P̃_T` and `Q̃_T` (`ptMat`) at the coordinates
`PQVar μ lam` of `𝔸_PQ`. -/
def pqPt : PQVar μ lam → ℂ := fun v => ptMat μ lam v.1.1 v.1.2.1 v.1.2.2

/-- The point `p` after the bijection: `(a, b)` with `a = 0` (the point `a_T`, in the coordinates
of `X - X_T`, `Y - Y_T` and `z_2`) and `b = (0, P_T, Q_T)`. -/
theorem aPt_comp_symm :
    aPt μ ν lam ∘ (avarEquiv μ ν lam).symm =
      Sum.elim (0 : ACoord μ ν lam → ℂ) (Sum.elim (0 : ChartVar μ → ℂ) (pqPt μ lam)) := by
  funext w
  rcases w with w | v | v <;> rfl

/-- `𝔠 = 𝔠_μ ℂ[β]`: the ideal `chartIdeal μ` in the variables `β = ChartVar μ ⊕ PQVar μ lam`. -/
abbrev cPQ : Ideal (MvPolynomial (TPQVar μ lam) ℂ) :=
  (chartIdeal μ).map (rename (Sum.inl : ChartVar μ → TPQVar μ lam))

/-- The pairs `(k, c)` with `k ∈ S` and `c ∈ B^∂` (`xyc ∉ B_μ`): the places of the entries of `ℰ`
that are not `0` as polynomials (Lemma 2.1). -/
def BdIdx : Type := {q : Skew μ lam × Cell μ // step .x (step .y q.2.1) ∉ μ.cells}

instance : Fintype (BdIdx μ lam) := by unfold BdIdx; infer_instance

instance : DecidableEq (BdIdx μ lam) := by unfold BdIdx; infer_instance

/-- The number `r = |S| · |B^∂|` of the equations `f_i`; by (2.1) (`trivialColumns`) it is
`n(ℓ + μ_0 - 1)` for `μ ≠ ∅`, where `n = |S|`, `ℓ = μ.colLen 0` is the number of rows of `μ` and
`μ_0 = μ.rowLen 0` the number of columns. -/
abbrev bdNum : ℕ := Fintype.card (BdIdx μ lam)

/-- A numbering `i ↦ (k_i, c_i)` of the places `(k, c)`, `c ∈ B^∂`. -/
def bdEnum : Fin (bdNum μ lam) ≃ BdIdx μ lam := (Fintype.equivFin (BdIdx μ lam)).symm

/-- **The polynomials `f_1, …, f_r`** of the proof of Proposition 6.1: the entries `ℰ_{k_i,c_i}`,
`c_i ∈ B^∂`, of the generic matrix `ℰ`, in the variables `α ⊕ β`. -/
def fEnt (i : Fin (bdNum μ lam)) : MvPolynomial (ACoord μ ν lam ⊕ TPQVar μ lam) ℂ :=
  rename (avarEquiv μ ν lam)
    (calE μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) (bdEnum μ lam i).1.1
      (bdEnum μ lam i).1.2)

/-! ## `𝔞 = 𝔧 + 𝔠 + (f_1, …, f_r)` -/

theorem avarEquiv_comp_inl :
    (avarEquiv μ ν lam : AVar μ ν lam → ACoord μ ν lam ⊕ TPQVar μ lam) ∘ Sum.inl =
      Sum.inr ∘ (Sum.inl : ChartVar μ → TPQVar μ lam) := rfl

/-- The bijection `avarEquiv` sends the coordinates `ACoord μ ν lam` of `𝔸` (the entries of
`X - X_T`, `Y - Y_T` and `z_2`) to the variables `α` of `A`. -/
theorem avarEquiv_comp_inr_inr :
    (avarEquiv μ ν lam : AVar μ ν lam → ACoord μ ν lam ⊕ TPQVar μ lam) ∘ (Sum.inr ∘ Sum.inr) =
      Sum.inl := rfl

/- Proof (source). The note, proof of Proposition 6.1: "$B=C/(f_1,\dots,f_r)$ for the entries
$f_i$ of the columns $c\in B^\partial$ of $\mathcal E$ (Lemma~2.1)". In TeX: after the bijection of
the variables, the generators $\mathfrak c_\mu$ and $\mathfrak j$ of $\mathfrak a$ (Definition 2.2)
are the ideals $\mathfrak c\,\mathbb C[\alpha\sqcup\beta]$ and
$\mathfrak j\,\mathbb C[\alpha\sqcup\beta]$. The entries $\mathcal E_{k,c}$ with $c\in B^\circ$ are
$0$ by Lemma~2.1, and the others are the $f_i$. So the generators of the two ideals agree, apart
from generators equal to $0$. -/
/-- **`𝔞 = 𝔧 + 𝔠 + (f_1, …, f_r)`** after the bijection `avarEquiv` of the variables. -/
theorem aIdeal_map_eq :
    (aIdeal μ ν lam).map (rename (avarEquiv μ ν lam)) =
      sumIdeal (Aideal μ ν lam) (cPQ μ lam) (fEnt μ ν lam) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename, avarEquiv_comp_inl, ← rename_rename]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hg)))
    · rw [Ideal.span_le]
      rintro _ ⟨⟨k, c⟩, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      dsimp only
      by_cases hc : step .x (step .y c.1) ∈ μ.cells
      · rw [calE_col_eq_zero μ ν lam _ k c hc, map_zero]
        exact Ideal.zero_mem _
      · refine Ideal.mem_sup_right (Ideal.subset_span ⟨(bdEnum μ lam).symm ⟨(k, c), hc⟩, ?_⟩)
        have e := congrArg (fun q : BdIdx μ lam => rename (avarEquiv μ ν lam)
          (calE μ ν lam (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ) q.1.1 q.1.2))
          ((bdEnum μ lam).apply_symm_apply ⟨(k, c), hc⟩)
        exact e
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename, avarEquiv_comp_inr_inr]
      exact Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hg))
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, ← avarEquiv_comp_inr_inr, ← rename_rename]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hg))
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro g hg
      rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename, ← avarEquiv_comp_inl, ← rename_rename]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_left
        (Ideal.mem_map_of_mem _ hg)))
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_sup_right
        (Ideal.subset_span ⟨_, rfl⟩)))

/-! ## The derivative at `b` of a matrix of polynomials -/

section DMat

variable {β : Type*} [Fintype β] {l m n : Type*} [Fintype m]

/-- The matrix of the derivatives at `b` in the direction `v` of the entries of `M`. -/
def dMat (b v : β → ℂ) (M : Matrix l n (MvPolynomial β ℂ)) : Matrix l n ℂ :=
  M.map fun g => derivAt b g v

/-- The derivative of a sum of matrices of polynomials is the sum of the derivatives. -/
theorem dMat_add (b v : β → ℂ) (A B : Matrix l n (MvPolynomial β ℂ)) :
    dMat b v (A + B) = dMat b v A + dMat b v B := by
  ext i j
  simp [dMat]

/-- The derivative of a difference of matrices of polynomials is the difference of the
derivatives. -/
theorem dMat_sub (b v : β → ℂ) (A B : Matrix l n (MvPolynomial β ℂ)) :
    dMat b v (A - B) = dMat b v A - dMat b v B := by
  ext i j
  simp [dMat]

/-- **The product rule** for matrices: `d(AB) = A(b) dB + dA B(b)`. -/
theorem dMat_mul (b v : β → ℂ) (A : Matrix l m (MvPolynomial β ℂ))
    (B : Matrix m n (MvPolynomial β ℂ)) :
    dMat b v (A * B) = A.map (eval b) * dMat b v B + dMat b v A * B.map (eval b) := by
  ext i j
  simp only [dMat, Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    LinearMap.coe_sum, Finset.sum_apply, derivAt_mul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The derivative of a constant polynomial is `0`. -/
theorem derivAt_C (b v : β → ℂ) (a : ℂ) : derivAt b (C a) v = 0 := by
  simp [derivAt_apply]

/-- The derivative at `b` in the direction `v` of the variable `x_j` is `v_j`. -/
theorem derivAt_X (b v : β → ℂ) (j : β) : derivAt b (X j) v = v j := by
  have h := derivAt_X_sub_C b j v
  rwa [map_sub, LinearMap.sub_apply, derivAt_C, sub_zero] at h

theorem dMat_map_C (b v : β → ℂ) (M : Matrix l n ℂ) : dMat b v (M.map C) = 0 := by
  ext i j
  simp [dMat, derivAt_C]

omit [Fintype β] in
theorem map_C_map_eval (b : β → ℂ) (M : Matrix l n ℂ) : (M.map C).map (eval b) = M := by
  ext i j
  simp

end DMat

/-! ## The entries of `ℰ` at `X = X_T`, `Y = Y_T` and their derivatives at `b` -/

/-- The substitution `(α ⊕ β) ← AVar`, then `α = 0`: the map `C → C/𝔪_A C = R_0` of the note on
the polynomials on `𝔸`, which puts `X = X_T`, `Y = Y_T`, `z_2 = 0`. -/
def substT : MvPolynomial (AVar μ ν lam) ℂ →+* MvPolynomial (TPQVar μ lam) ℂ :=
  (substPt (0 : ACoord μ ν lam → ℂ) : MvPolynomial (ACoord μ ν lam ⊕ TPQVar μ lam) ℂ →ₐ[ℂ] _).toRingHom.comp
    (rename (avarEquiv μ ν lam)).toRingHom

/-- The point of `𝔸` over `ℂ[β]` with `z_1`, `P`, `Q` the variables, `X = X_T`, `Y = Y_T` and
`z_2 = 0`. -/
def yT : AVar μ ν lam → MvPolynomial (TPQVar μ lam) ℂ :=
  substT μ ν lam ∘ (X : AVar μ ν lam → MvPolynomial (AVar μ ν lam) ℂ)

theorem yT_inl (v : ChartVar μ) : yT μ ν lam (.inl v) = X (.inl v) := by
  simp [yT, substT, avarEquiv, substPt_X_inr]

theorem yT_pq (v : PQVar μ lam) : yT μ ν lam (.inr (.inl v)) = X (.inr v) := by
  simp [yT, substT, avarEquiv, substPt_X_inr]

theorem yT_acoord (w : ACoord μ ν lam) : yT μ ν lam (.inr (.inr w)) = 0 := by
  simp [yT, substT, avarEquiv, substPt_X_inl]

/-- `φ(ℰ(y)) = ℰ(φ ∘ y)` for a ring homomorphism `φ`, applied entrywise. -/
theorem map_calE {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (y : AVar μ ν lam → R) : (calE μ ν lam y).map φ = calE μ ν lam (φ ∘ y) := by
  simp only [calE, Matrix.map_sub _ (map_sub φ), Matrix.map_add _ (map_add φ), Matrix.map_mul,
    ChartNum.map_xyM, ChartNum.map_pqM, ChartNum.map_mulMat]
  rfl

/-- The images `f_i(a, ·)` of the `f_i` in `R_0`: the entries of `ℰ` at `X = X_T`, `Y = Y_T`. -/
theorem substPt_fEnt (i : Fin (bdNum μ lam)) :
    substPt (0 : ACoord μ ν lam → ℂ) (fEnt μ ν lam i) =
      calE μ ν lam (yT μ ν lam) (bdEnum μ lam i).1.1 (bdEnum μ lam i).1.2 := by
  rw [yT, ← map_calE]
  rfl

theorem xyM_yT (d : Dir) : xyM μ ν lam (yT μ ν lam) d = (skewMat μ lam d).map C := by
  ext k l
  simp only [xyM, yT_acoord, add_zero, Matrix.map_apply, skewMat]
  split_ifs <;> simp

/-- The value of `P̃` or `Q̃` at `b = (0, P_T, Q_T)` is `P̃_T` or `Q̃_T`. -/
theorem pqM_yT_eval (d : Dir) :
    (pqM μ ν lam (yT μ ν lam) d).map (eval (Sum.elim 0 (pqPt μ lam))) = ptMat μ lam d := by
  ext k c
  rw [Matrix.map_apply]
  by_cases h : step d c.1 ∈ μ.cells
  · rw [pqM, dif_neg (not_not.2 h), map_zero]
    have hk : k.1 ∉ μ.cells := (Finset.mem_sdiff.1 k.2).2
    have hne : k.1 ≠ step d c.1 := fun he => hk (he ▸ h)
    simp [ptMat, hne]
  · rw [pqM, dif_pos h]
    exact (congrArg (eval (Sum.elim (0 : ChartVar μ → ℂ) (pqPt μ lam)))
      (yT_pq μ ν lam ⟨(d, k, c), h⟩)).trans (eval_X _)

/-- The derivative of `P̃` or `Q̃` in the direction `v` is the matrix `p` or `q` of `v`. -/
theorem pqM_yT_d (b v : TPQVar μ lam → ℂ) (d : Dir) :
    dMat b v (pqM μ ν lam (yT μ ν lam) d) = pqMat μ lam d (tpqSnd μ lam v) := by
  ext k c
  rw [dMat, Matrix.map_apply]
  by_cases h : step d c.1 ∈ μ.cells
  · rw [pqM, dif_neg (not_not.2 h), map_zero, LinearMap.zero_apply]
    show (0 : ℂ) = if h' : step d c.1 ∉ μ.cells then _ else 0
    rw [dif_neg (not_not.2 h)]
  · rw [pqM, dif_pos h]
    show derivAt b (yT μ ν lam (.inr (.inl _))) v = if h' : step d c.1 ∉ μ.cells then _ else 0
    rw [dif_pos h]
    exact (congrArg (fun g => derivAt b g v) (yT_pq μ ν lam ⟨(d, k, c), h⟩)).trans
      (derivAt_X b v _)

/-- The value of `X_μ(z_1)` or `Y_μ(z_1)` at `b` is `X_1` or `Y_1`. -/
theorem mulMat_yT_eval (d : Dir) :
    (mulMat μ (zOne μ ν lam (yT μ ν lam)) d).map (eval (Sum.elim 0 (pqPt μ lam))) = mat0 μ d := by
  rw [ChartNum.map_mulMat, mat0]
  have e : (eval (Sum.elim 0 (pqPt μ lam)) : MvPolynomial (TPQVar μ lam) ℂ →+* ℂ) ∘
      zOne μ ν lam (yT μ ν lam) = fun _ => 0 := by
    funext v
    rw [Function.comp_apply, zOne, yT_inl, eval_X]
    rfl
  rw [e]

/-- The derivative of `X_μ(z_1)` or `Y_μ(z_1)` in the direction `v` is the matrix `a` or `b` of
`v`. -/
theorem mulMat_yT_d (b v : TPQVar μ lam → ℂ) (d : Dir) :
    dMat b v (mulMat μ (zOne μ ν lam (yT μ ν lam)) d) = tanMat μ d (tpqFst μ lam v) := by
  ext i c
  rw [dMat, Matrix.map_apply]
  by_cases h : step d c.1 ∈ μ.cells
  · rw [mulMat, dif_neg (not_not.2 h)]
    show _ = if h' : step d c.1 ∉ μ.cells then _ else 0
    rw [dif_neg (not_not.2 h)]
    split_ifs
    · rw [← C_1, derivAt_C]
    · rw [← C_0, derivAt_C]
  · rw [mulMat, dif_pos h]
    show derivAt b (yT μ ν lam (.inl _)) v = if h' : step d c.1 ∉ μ.cells then _ else 0
    rw [dif_pos h]
    exact (congrArg (fun g => derivAt b g v) (yT_inl μ ν lam ⟨(d, i, c), h⟩)).trans
      (derivAt_X b v _)

/- Proof (source). The note, Proposition 3.2 (equation (3.2)): "The derivative of $\mathcal E$ at
$p$ in the directions in which $X$ and $Y$ do not change is
$\Lambda(a,b,p,q):=X_Tq+pY_1-Y_Tp-qX_1+\tilde P_Tb-\tilde Q_Ta$." In TeX: at $X=X_T$, $Y=Y_T$,
$\mathcal E=X_T\tilde Q+\tilde P\,Y_\mu(z_1)-Y_T\tilde P-\tilde Q\,X_\mu(z_1)$. By the product rule,
with the values $\tilde P_T,\tilde Q_T,X_1,Y_1$ at $b$ and the derivatives $p,q,a,b$ in the
direction $v$, its derivative is $X_Tq+\tilde P_Tb+pY_1-Y_Tp-\tilde Q_Ta-qX_1=\Lambda(v)$. -/
/-- **The derivative of `ℰ` at `p` in the directions of `β`** (note (3.2)): at `X = X_T`,
`Y = Y_T`, the derivative at `b = (0, P_T, Q_T)` of `ℰ` in the direction `v` is `Λ(v)`. -/
theorem dMat_calE (v : TPQVar μ lam → ℂ) :
    dMat (Sum.elim 0 (pqPt μ lam)) v (calE μ ν lam (yT μ ν lam)) =
      skewMat μ lam .x * pqMat μ lam .y (tpqSnd μ lam v) +
        pqMat μ lam .x (tpqSnd μ lam v) * mat0 μ .y -
        skewMat μ lam .y * pqMat μ lam .x (tpqSnd μ lam v) -
        pqMat μ lam .y (tpqSnd μ lam v) * mat0 μ .x +
        ptMat μ lam .x * tanMat μ .y (tpqFst μ lam v) -
        ptMat μ lam .y * tanMat μ .x (tpqFst μ lam v) := by
  rw [calE, dMat_sub, dMat_sub, dMat_add, dMat_mul, dMat_mul, dMat_mul, dMat_mul, xyM_yT, xyM_yT,
    dMat_map_C, dMat_map_C, map_C_map_eval, map_C_map_eval, pqM_yT_eval, pqM_yT_eval, pqM_yT_d,
    pqM_yT_d, mulMat_yT_eval, mulMat_yT_eval, mulMat_yT_d, mulMat_yT_d]
  simp only [Matrix.zero_mul, add_zero]
  abel

/-- The derivative at `b` of `f_i(a, ·)` in the direction `v` is the entry `(k_i, c_i)` of `Λ(v)`. -/
theorem derivAt_substPt_fEnt (v : TPQVar μ lam → ℂ) (i : Fin (bdNum μ lam)) :
    derivAt (Sum.elim 0 (pqPt μ lam)) (substPt (0 : ACoord μ ν lam → ℂ) (fEnt μ ν lam i)) v =
      Lam μ lam v (bdEnum μ lam i).1 := by
  rw [substPt_fEnt]
  have h := congrFun (congrFun (dMat_calE μ ν lam v) (bdEnum μ lam i).1.1) (bdEnum μ lam i).1.2
  exact h

/-! ## The linear parts of the `f_i(a, ·)` are independent -/

/- Proof (source). The note, proof of Proposition 6.1: "the classes of these in
$\mathfrak m_{R_0}/\mathfrak m_{R_0}^2$ are the linear forms
$(a,b,p,q)\mapsto\Lambda(a,b,p,q)_{k,c}$, which are linearly independent by
Proposition~3.2." In TeX: let $\sum_ic_if_i(a,\cdot)=h+q$ with $h\in\mathfrak c$ and
$q\in\mathfrak m_b^2$, and let $D_b$ be the derivative at $b$. Then $D_bq=0$, and $D_bh$ vanishes on
the tangent space of $\mathfrak c$ at $b$, which is $T\oplus\mathrm{Nm}_{PQ}$
(`mem_tanAt_chart`). By `derivAt_substPt_fEnt`, $\sum_ic_i\Lambda(v)_{k_i,c_i}=0$ for every
$v\in T\oplus\mathrm{Nm}_{PQ}$. The matrix $\rho_j$ with the entry $1$ at $(k_j,c_j)$ and $0$
elsewhere lies in $\mathfrak E$, because $c_j\in B^\partial$, so by Proposition~3.2 there is
$v\in T\oplus\mathrm{Nm}_{PQ}$ with $\Lambda(v)=\rho_j$, and then $c_j=0$. -/
/-- **The hypothesis `LinIndepMod` of Lemma 4.2 for Proposition 6.1**: for `μ ⊆ λ` and
`(0, 0) ∈ μ`, the classes of the `f_i(a, ·)` in `𝔪_b/(𝔪_b^2 + 𝔠)` are linearly independent. -/
theorem linIndepMod_fEnt (h : μ ≤ lam) (h0 : (0, 0) ∈ μ.cells) :
    LinIndepMod (cPQ μ lam) (Sum.elim 0 (pqPt μ lam))
      (fun i => substPt (0 : ACoord μ ν lam → ℂ) (fEnt μ ν lam i)) := by
  intro c hc
  obtain ⟨g1, hg1, g2, hg2, hsum⟩ := Submodule.mem_sup.mp hc
  have hkey : ∀ v : TPQVar μ lam → ℂ, v ∈ tanPQ μ lam →
      ∑ i, c i * Lam μ lam v (bdEnum μ lam i).1 = 0 := by
    intro v hv
    have hvt : v ∈ tanAt (cPQ μ lam) (Sum.elim 0 (pqPt μ lam)) :=
      (mem_tanAt_chart μ (PQVar μ lam) (pqPt μ lam) v).mpr hv
    have h1 : derivAt (Sum.elim 0 (pqPt μ lam))
        (∑ i, c i • substPt (0 : ACoord μ ν lam → ℂ) (fEnt μ ν lam i)) v = 0 := by
      rw [← hsum, map_add, LinearMap.add_apply, derivAt_eq_zero_of_mem_sq hg2,
        mem_tanAt.mp hvt g1 hg1, LinearMap.zero_apply, add_zero]
    rw [map_sum, LinearMap.coe_sum, Finset.sum_apply] at h1
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, derivAt_substPt_fEnt] using h1
  funext j
  have hρ : (Pi.single (bdEnum μ lam j).1 (1 : ℂ) : Skew μ lam × Cell μ → ℂ) ∈ eSpace μ lam := by
    intro k c' hc'
    rw [Pi.single_apply, if_neg]
    rintro he
    exact (bdEnum μ lam j).2 (he ▸ hc')
  rw [← (derivativeOnto μ lam h h0).1, Submodule.mem_map] at hρ
  obtain ⟨v, hv, hvj⟩ := hρ
  have := hkey v hv
  rw [hvj, Finset.sum_eq_single j] at this
  · simpa using this
  · intro i _ hij
    rw [Pi.single_apply, if_neg, mul_zero]
    intro he
    exact hij ((bdEnum μ lam).injective (Subtype.ext he))
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end IdealMatch

end

end WGA

end UnionCorr
