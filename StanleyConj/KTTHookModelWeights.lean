import StanleyConj.KTTHookModelBase
import StanleyConj.KTTHookModelWt

/-!
# `KTT.HookModel`: the weights of the coordinates of `Ξ` (Step 21)

Proves that the torus `𝕋` acts on the coordinates of the map `Ξ` with the weights that make every
coordinate of `Ξ` weighted homogeneous of the weight of that coordinate, for `s = k + 2`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Lemma 2.5 (label `lem:weights`, its proof is Step 8) and Step 21.

The torus `𝕋` acts on the coordinates of `𝔸_Y = V'_s ⊕ ℂ ⊕ ℂ^{s-1}` with the weights
`wYL (hookHom μ lam ι) (stairL (k + 2))` and on the coordinates of `𝔸_A`, centred at `a_T`, with
the weights `Window.wA μ (hook21 k) lam`. The degree of the box `ι⁻¹ i` of `λ/μ` is `boxDeg ι i`,
and the degree of the cell of `ν = (2, 1^k)` with the index `j` is `cellDeg k j`: `j ε₂` for
`j ≤ k` and `ε₁` for `j = k + 1`.

* `wPV k`: the weights of the coordinates `(e, p, a, b, t, ψ)` of `𝔸_P` in Lemma 2.5:
  `ε₂`, `ε₁ - j ε₂`, `2 ε₁ - k ε₂`, `-ε₁ + (k + 1) ε₂`, `ε₁`, `(k + 1 - i) ε₂`.
* `matDeg_Ym`, `matDeg_Qm`, `matDeg_Um`, `matDeg_Uinv`, `matDeg_Xmod`, `matDeg_Ymod`
  (Lemma 2.5): for a tuple `u` whose coordinates are weighted homogeneous of the weights `wPV k`,
  the matrices `𝖸`, `𝖰`, `𝖴`, `𝖴⁻¹`, `𝖴⁻¹ (𝖰 + p(𝖸)) 𝖴`, `𝖴⁻¹ 𝖸 𝖴` are of the degrees `ε₂`,
  `ε₁`, `0`, `0`, `ε₁`, `ε₂` for the cell degrees.
* `isWH_uY`: the coordinates of the tuple `u(y)` are weighted homogeneous of the weights `wPV k`.
* `XiS_isWeightedHomogeneous` (Step 21 for `Ξ`, in the coordinates centred at `a_T` and `y_T`):
  every coordinate of `Ξ` is weighted homogeneous of the weight of that coordinate.
* `wYL_eq_zero_of_yPt_ne_zero`: a coordinate of `y_T` is `0` unless its weight is `0`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

open MvPolynomial (IsWeightedHomogeneous)

/-- Equalities in `TBasis →₀ ℤ` between combinations of `wt2`, `cellWt` and `dirWt`, checked on
the three coordinates. -/
local macro "wt_ext" : tactic =>
  `(tactic| (ext t; cases t <;>
    simp [wt2, cellWt, dirWt, step, Finsupp.single_apply, nsmul_eq_mul] <;> omega))

/-- The weight of `x` is `ε₁`. -/
theorem dirWt_x : dirWt .x = wt2 1 0 := by wt_ext

/-- The weight of `y` is `ε₂`. -/
theorem dirWt_y : dirWt .y = wt2 0 1 := by wt_ext

/-- `deg(x · m) = deg m + deg x`, `deg(y · m) = deg m + deg y`. -/
theorem cellWt_step_eq (d : Dir) (c : ℕ × ℕ) : cellWt (step d c) = dirWt d + cellWt c := by
  cases d <;> wt_ext

/-! ## The degrees of the cells of `ν` and of the boxes of `λ/μ` -/

/-- The degree of the cell of `ν = (2, 1^k)` with the index `j`. -/
def cellDeg (k : ℕ) (j : Fin (k + 2)) : TBasis →₀ ℤ := cellWt ((cellEquiv k).symm j).1

/-- The cell `(j, 0)`, of index `j ≤ k`, has the degree `j ε₂`. -/
theorem cellDeg_of_lt {k : ℕ} {j : Fin (k + 2)} (h : (j : ℕ) < k + 1) :
    cellDeg k j = wt2 0 (j : ℕ) := by
  rw [cellDeg, cellEquiv_symm_val, if_pos h]
  wt_ext

/-- The cell `(0, 1)`, of index `k + 1`, has the degree `ε₁`. -/
theorem cellDeg_of_not_lt {k : ℕ} {j : Fin (k + 2)} (h : ¬ (j : ℕ) < k + 1) :
    cellDeg k j = wt2 1 0 := by
  rw [cellDeg, cellEquiv_symm_val, if_neg h]
  wt_ext

/-- The degree of the index of a cell `c` is the degree of `c`. -/
theorem cellDeg_cellEquiv (k : ℕ) (c : Cell (hook21 k)) : cellDeg k (cellEquiv k c) = cellWt c.1 :=
  by rw [cellDeg, Equiv.symm_apply_apply]

/-- The degree of the box `ι⁻¹ i` of `λ/μ`. -/
def boxDeg {μ lam : YoungDiagram} {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s) (i : Fin s) :
    TBasis →₀ ℤ :=
  cellWt (ι.symm i).1

/-- The degree of the index of a box `b` is the degree of `b`. -/
theorem boxDeg_apply {μ lam : YoungDiagram} {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s)
    (b : Window.Skew μ lam) : boxDeg ι (ι b) = cellWt b.1 := by
  rw [boxDeg, Equiv.symm_apply_apply]

/-! ## Lemma 2.5: the degrees of the model matrices -/

section Model

variable {σ : Type*} {M : Type*} [AddCommGroup M] {k : ℕ}

/-- If `φ` is of total weight `W` and `e` of weight `γ`, then `φ^1 = (φ - φ(e))/(y - e)` is of
total weight `W - γ`. -/
theorem PolyWt.divDiff {w : σ → M} {γ W : M} {φ : Polynomial (MvPolynomial σ ℂ)}
    {e : MvPolynomial σ ℂ} (hφ : PolyWt w γ φ W) (he : IsWeightedHomogeneous w e γ) :
    PolyWt w γ (dd e φ) (W - γ) :=
  ((hφ.comp (polyWt_X.add (polyWt_C he))).divX).comp (polyWt_X.sub (polyWt_C he))

/-- The weights of the coordinates `(e, p, a, b, t, ψ)` of `𝔸_P` (Lemma 2.5 of the note, for
`s = k + 2`). -/
def wPV (k : ℕ) : PVar k → TBasis →₀ ℤ
  | .e => wt2 0 1
  | .p j => wt2 1 (-(j : ℤ))
  | .a => wt2 2 (-(k : ℤ))
  | .b => wt2 (-1) ((k : ℤ) + 1)
  | .t => wt2 1 0
  | .ψ i => wt2 0 ((k : ℤ) + 1 - (i : ℤ))

variable {w : σ → TBasis →₀ ℤ} {u : PVar k → MvPolynomial σ ℂ}

/-- `p(y)` is of total weight `ε₁` when `y` has the weight `ε₂`. -/
theorem polyWt_pP (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    PolyWt w (wt2 0 1) (pP u) (wt2 1 0) :=
  polyWt_sum_C_mul_X_pow fun j => isWH_congr (hu (.p j)) (by simp only [wPV]; wt_ext)

/-- `ψ(y)` is of total weight `(k + 1) ε₂`. -/
theorem polyWt_ψP (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    PolyWt w (wt2 0 1) (ψP u) (wt2 0 ((k : ℤ) + 1)) :=
  ((polyWt_X.pow (k + 1)).congr_wt (by wt_ext)).add
    (polyWt_sum_C_mul_X_pow fun i => isWH_congr (hu (.ψ i)) (by simp only [wPV]; wt_ext))

/-- The matrix `mkM f g f₀ g₀`, whose column of index `j ≤ k` is `[f(y^j)] + g(y^j) e_x` and whose
last column is `[f₀] + g₀ e_x`, is of degree `Γ` for the cell degrees if `f(y^j)` is of total
weight `Γ + j ε₂`, `g(y^j)` has the weight `Γ + j ε₂ - ε₁`, `f₀` is of total weight `Γ + ε₁` and
`g₀` has the weight `Γ`. -/
theorem matDeg_mkM {Γ : TBasis →₀ ℤ} (f : (MvPolynomial σ ℂ)[X] →ₗ[MvPolynomial σ ℂ]
      (MvPolynomial σ ℂ)[X]) (g : (MvPolynomial σ ℂ)[X] →ₗ[MvPolynomial σ ℂ] MvPolynomial σ ℂ)
    (f₀ : (MvPolynomial σ ℂ)[X]) (g₀ : MvPolynomial σ ℂ)
    (hf : ∀ j : ℕ, j < k + 1 → PolyWt w (wt2 0 1) (f (X ^ j)) (Γ + wt2 0 j))
    (hg : ∀ j : ℕ, j < k + 1 → IsWeightedHomogeneous w (g (X ^ j)) (Γ + wt2 (-1) j))
    (hf₀ : PolyWt w (wt2 0 1) f₀ (Γ + wt2 1 0)) (hg₀ : IsWeightedHomogeneous w g₀ Γ) :
    MatDeg w (cellDeg k) Γ (mkM f g f₀ g₀) := by
  intro r j
  rw [mkM_apply]
  simp only [toV_apply]
  by_cases hj : (j : ℕ) < k + 1 <;> by_cases hr : (r : ℕ) < k + 1 <;>
    simp only [hj, hr, if_true, if_false]
  · exact isWH_congr (hf j hj r) (by rw [cellDeg_of_lt hj, cellDeg_of_lt hr]; wt_ext)
  · exact isWH_congr (hg j hj) (by rw [cellDeg_of_lt hj, cellDeg_of_not_lt hr]; wt_ext)
  · exact isWH_congr (hf₀ r) (by rw [cellDeg_of_not_lt hj, cellDeg_of_lt hr]; wt_ext)
  · exact isWH_congr hg₀ (by rw [cellDeg_of_not_lt hj, cellDeg_of_not_lt hr]; wt_ext)

/-- **Lemma 2.5**: `𝖸` is of degree `ε₂`. -/
theorem matDeg_Ym (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    MatDeg w (cellDeg k) (wt2 0 1) (Ym u) := by
  refine matDeg_mkM _ _ _ _ (fun j _ => ?_) (fun j _ => ?_) ?_ ?_
  · simp only [fY, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smulRight_apply,
      lcoeff_apply, coeff_X_pow]
    by_cases h : k = j
    · subst h
      rw [if_pos rfl, one_smul]
      exact ((polyWt_X.mul (polyWt_X.pow k)).congr_wt (by wt_ext)).sub
        ((polyWt_ψP hu).congr_wt (by wt_ext))
    · rw [if_neg h, zero_smul, sub_zero]
      exact (polyWt_X.mul (polyWt_X.pow j)).congr_wt (by wt_ext)
  · simp only [gY, LinearMap.smul_apply, lcoeff_apply, coeff_X_pow, smul_eq_mul]
    by_cases h : k = j
    · subst h
      rw [if_pos rfl, mul_one]
      exact isWH_congr (hu .b) (by simp only [wPV]; wt_ext)
    · rw [if_neg h, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _
  · exact polyWt_C (isWH_congr ((hu .a).mul (hu .b)) (by simp only [wPV]; wt_ext))
  · exact isWH_congr (hu .e) (by simp only [wPV])

/-- **Lemma 2.5**: `𝖰` is of degree `ε₁`. -/
theorem matDeg_Qm (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    MatDeg w (cellDeg k) (wt2 1 0) (Qm u) := by
  refine matDeg_mkM _ _ _ _ (fun j _ => ?_) (fun j _ => ?_) ?_ ?_
  · rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact ((polyWt_C ((hu .a).mul (hu .b))).mul ((polyWt_X.pow j).divDiff (hu .e))).congr_wt
      (by simp only [wPV]; wt_ext)
  · rw [leval_apply, eval_pow, eval_X]
    exact isWH_congr ((hu .e).pow j) (by simp only [wPV]; wt_ext)
  · exact ((polyWt_C (hu .a)).mul ((polyWt_ψP hu).divDiff (hu .e))).congr_wt
      (by simp only [wPV]; wt_ext)
  · exact isWH_congr (hu .t) (by simp only [wPV])

/-- **Lemma 2.5**: `𝖴` is of degree `0`. -/
theorem matDeg_Um (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    MatDeg w (cellDeg k) 0 (Um u) := by
  refine matDeg_mkM _ _ _ _ (fun j _ => ?_) (fun j _ => ?_) ?_ ?_
  · rw [LinearMap.id_apply]
    exact (polyWt_X.pow j).congr_wt (by wt_ext)
  · rw [LinearMap.zero_apply]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _
  · exact (polyWt_pP hu).congr_wt (zero_add _).symm
  · exact MvPolynomial.isWeightedHomogeneous_one ℂ w

/-- **Lemma 2.5**: `𝖴⁻¹` is of degree `0`. -/
theorem matDeg_Uinv (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    MatDeg w (cellDeg k) 0 (Uinv u) := by
  refine matDeg_mkM _ _ _ _ (fun j _ => ?_) (fun j _ => ?_) ?_ ?_
  · rw [LinearMap.id_apply]
    exact (polyWt_X.pow j).congr_wt (by wt_ext)
  · rw [LinearMap.zero_apply]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _
  · exact (polyWt_pP hu).neg.congr_wt (zero_add _).symm
  · exact MvPolynomial.isWeightedHomogeneous_one ℂ w

/-- **Lemma 2.5**: `X_ν(ζ(u)) = 𝖴⁻¹ (𝖰 + p(𝖸)) 𝖴` is of degree `ε₁`. -/
theorem matDeg_Xmod (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    MatDeg w (cellDeg k) (wt2 1 0) (Xmod u) :=
  (((matDeg_Uinv hu).mul ((matDeg_Qm hu).add ((matDeg_Ym hu).aeval (polyWt_pP hu)))).mul
    (matDeg_Um hu)).congr_deg (by rw [zero_add, add_zero])

/-- **Lemma 2.5**: `Y_ν(ζ(u)) = 𝖴⁻¹ 𝖸 𝖴` is of degree `ε₂`. -/
theorem matDeg_Ymod (hu : ∀ v, IsWeightedHomogeneous w (u v) (wPV k v)) :
    MatDeg w (cellDeg k) (wt2 0 1) (Ymod u) :=
  (((matDeg_Uinv hu).mul (matDeg_Ym hu)).mul (matDeg_Um hu)).congr_deg
    (by rw [zero_add, add_zero])

end Model

/-! ## The weights of the coordinates of `𝔸_Y` -/

section Weights

variable {μ lam : YoungDiagram} {s : ℕ} (κ : Window.Skew μ lam ≃ Fin s)

/-- `hookHom(t_ij) = ε₁ + d_j - d_i`, with `t_ij` the character `row_i + col_j` of `Wt s`
(`Geo.tt`) and `d_i = boxDeg κ i` the degree of the box `κ⁻¹ i`. -/
theorem hookHom_tt_eq (i j : Fin s) :
    hookHom μ lam κ (Geo.tt i j) = wt2 1 0 + boxDeg κ j - boxDeg κ i := by
  simp only [hookHom, gHom, Geo.tt, Geo.row, Geo.col, boxDeg, map_add,
    LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination_single, one_smul]
  abel

/-- The weights `hookHom` of `Y_s` at `y_T` send the character `β` of `Wt s` to `ε₁ + ε₂`. -/
theorem hookHom_bet_eq : hookHom μ lam κ (Geo.bet : Geo.Wt s) = wt2 1 1 := by
  simp only [hookHom, gHom, Geo.bet, LinearMap.toAddMonoidHom_coe,
    Finsupp.linearCombination_single, one_smul]

/-- `hookHom(Σ_i t_ii - (s - 1) β) = ε₁ + (1 - s) ε₂`. -/
theorem hookHom_hookLp_eq : hookHom μ lam κ (Geo.hookLp s) = wt2 1 (1 - (s : ℤ)) := by
  have h1 : ∀ i : Fin s, hookHom μ lam κ (Geo.tt i i) = wt2 1 0 := fun i => by
    rw [hookHom_tt_eq, add_sub_cancel_right]
  rw [Geo.hookLp, _root_.map_sub, map_sum, map_zsmul, hookHom_bet_eq,
    Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  wt_ext

/-- The weight of the coordinate `A i j`: `ε₁ + d_j - d_i`, with `d_i = boxDeg κ i`. -/
theorem wYL_A (L : Fin (s - 1) → TBasis →₀ ℤ) (i j : Fin s) :
    wYL (hookHom μ lam κ) L (.inl (.c (.A i j))) = wt2 1 0 + boxDeg κ j - boxDeg κ i :=
  hookHom_tt_eq κ i j

/-- The weight of the coordinate `B j i`: `ε₂ + d_i - d_j`, with `d_i = boxDeg κ i`. -/
theorem wYL_B (L : Fin (s - 1) → TBasis →₀ ℤ) (j i : Fin s) :
    wYL (hookHom μ lam κ) L (.inl (.c (.B j i))) = wt2 0 1 + boxDeg κ i - boxDeg κ j := by
  show hookHom μ lam κ (Geo.bet - Geo.tt i j) = _
  rw [_root_.map_sub, hookHom_bet_eq, hookHom_tt_eq]
  have h : wt2 1 1 = wt2 1 0 + wt2 0 1 := by wt_ext
  rw [h]
  abel

end Weights

/-! ## Step 21 for `Ξ` -/

section Xi

variable {k : ℕ} {μ lam : YoungDiagram} (ι : Window.Skew μ lam ≃ Fin (k + 2))

/-- The matrix `A` of coordinates of `𝔸_Y` is of degree `ε₁` for the box degrees. -/
theorem matDeg_AgY :
    MatDeg (wYL (hookHom μ lam ι) (stairL (k + 2))) (boxDeg ι) (wt2 1 0) (AgY k) := by
  intro i j
  have h := MvPolynomial.isWeightedHomogeneous_X ℂ (wYL (hookHom μ lam ι) (stairL (k + 2)))
    (Sum.inl (YCoord.c (Geo.Coord.A i j)) : YC k)
  rw [wYL_A] at h
  exact h

/-- The matrix `B` of coordinates of `𝔸_Y` is of degree `ε₂` for the box degrees. -/
theorem matDeg_BgY :
    MatDeg (wYL (hookHom μ lam ι) (stairL (k + 2))) (boxDeg ι) (wt2 0 1) (BgY k) := by
  intro j i
  have h := MvPolynomial.isWeightedHomogeneous_X ℂ (wYL (hookHom μ lam ι) (stairL (k + 2)))
    (Sum.inl (YCoord.c (Geo.Coord.B j i)) : YC k)
  rw [wYL_B] at h
  exact h

/-- `(-1)^n` is weighted homogeneous of weight `0`. -/
theorem isWH_neg_one_pow {σ : Type*} (w : σ → TBasis →₀ ℤ) (n : ℕ) :
    IsWeightedHomogeneous w ((-1 : MvPolynomial σ ℂ) ^ n) 0 :=
  isWH_congr ((isWH_neg (MvPolynomial.isWeightedHomogeneous_one ℂ w)).pow n) (smul_zero n)

/-- The coordinate `e` has the weight `ε₂`. -/
theorem isWH_uY_e : IsWeightedHomogeneous (wYL (hookHom μ lam ι) (stairL (k + 2)))
    (MvPolynomial.X (.inr (eIdx k)) : MvPolynomial (YC k) ℂ) (wt2 0 1) := by
  have h := MvPolynomial.isWeightedHomogeneous_X ℂ (wYL (hookHom μ lam ι) (stairL (k + 2)))
    (Sum.inr (eIdx k) : YC k)
  have hw : wYL (hookHom μ lam ι) (stairL (k + 2)) (Sum.inr (eIdx k)) = wt2 0 1 := by
    simp only [wYL, Sum.elim_inr, stairL, eIdx, if_true]
  rw [hw] at h
  exact h

/-- **Step 21**: the coordinates of the tuple `u(y)` are weighted homogeneous of the weights of
Lemma 2.5. -/
theorem isWH_uY (v : PVar k) :
    IsWeightedHomogeneous (wYL (hookHom μ lam ι) (stairL (k + 2))) (uY k v) (wPV k v) := by
  set w := wYL (hookHom μ lam ι) (stairL (k + 2)) with hw
  rcases v with _ | j | _ | _ | _ | i
  · exact isWH_uY_e ι
  · have h := MvPolynomial.isWeightedHomogeneous_X ℂ w (Sum.inr (pIdx j) : YC k)
    have hwp : w (Sum.inr (pIdx j)) = wPV k (.p j) := by
      simp only [hw, wYL, Sum.elim_inr, stairL, pIdx, wPV, Nat.add_one_ne_zero, if_false]
      wt_ext
    rw [hwp] at h
    exact h
  · have h := (isWH_neg_one_pow w (k + 2)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ w (Sum.inl YCoord.ap : YC k))
    have hwa : 0 + w (Sum.inl YCoord.ap) = wPV k .a := by
      show 0 + hookHom μ lam ι (Geo.hookLp (k + 2) + Geo.bet) = wt2 2 (-(k : ℤ))
      rw [map_add, hookHom_hookLp_eq, hookHom_bet_eq]
      wt_ext
    rw [hwa] at h
    exact h
  · have h := (isWH_neg_one_pow w (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℂ w (Sum.inl (YCoord.c Geo.Coord.Bp) : YC k))
    have hwb : 0 + w (Sum.inl (YCoord.c Geo.Coord.Bp)) = wPV k .b := by
      show 0 + hookHom μ lam ι (-Geo.hookLp (k + 2)) = wt2 (-1) ((k : ℤ) + 1)
      rw [map_neg, hookHom_hookLp_eq]
      wt_ext
    rw [hwb] at h
    exact h
  · exact (matDeg_AgY ι).trace
  · have h := ((polyWt_charpoly (matDeg_BgY ι)).divX).comp
      (polyWt_X.sub (polyWt_C (isWH_uY_e ι)))
    exact isWH_congr (h i) (by simp only [wPV, Fintype.card_fin]; wt_ext)

/-- `B + e` is of degree `ε₂`. -/
theorem matDeg_BgY_add :
    MatDeg (wYL (hookHom μ lam ι) (stairL (k + 2))) (boxDeg ι) (wt2 0 1)
      (BgY k + uY k .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ))) :=
  (matDeg_BgY ι).add ((MatDeg.smul (isWH_uY ι .e) matDeg_one).congr_deg (add_zero _))

/-- `A + p(B + e)` is of degree `ε₁`. -/
theorem matDeg_AgY_add :
    MatDeg (wYL (hookHom μ lam ι) (stairL (k + 2))) (boxDeg ι) (wt2 1 0)
      (AgY k + aeval (BgY k + uY k .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ)))
        (pP (uY k))) :=
  (matDeg_AgY ι).add ((matDeg_BgY_add ι).aeval (polyWt_pP (isWH_uY ι)))

/-- The entry `(a, b)` of `X_T` (for `d = x`) or of `Y_T` (for `d = y`), as a constant
polynomial, is weighted homogeneous of the weight `deg d + cellWt b - cellWt a`, where
`deg x = ε₁`, `deg y = ε₂` and `cellWt` is the degree of a box: the entry is `0` unless this weight
is `0`. -/
theorem isWH_algebraMap_skewMat {σ : Type*} (w : σ → TBasis →₀ ℤ) (d : Dir)
    (a b : Window.Skew μ lam) :
    IsWeightedHomogeneous w (algebraMap ℂ (MvPolynomial σ ℂ) (Window.skewMat μ lam d a b))
      (dirWt d + cellWt b.1 - cellWt a.1) := by
  show IsWeightedHomogeneous w
    (algebraMap ℂ (MvPolynomial σ ℂ) (if a.1 = step d b.1 then 1 else 0)) _
  by_cases h : a.1 = step d b.1
  · rw [if_pos h, map_one]
    exact isWH_congr (MvPolynomial.isWeightedHomogeneous_one ℂ w)
      (by rw [h, cellWt_step_eq]; abel)
  · rw [if_neg h, map_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _

/- Proof (source).
`hook_model_algebraic.tex`, Step 21, proof for $\Xi$: ``$B+e$ is of degree $\et$ and $A+p(B+e)$
of degree $\eo$; $\tr A$ has the weight $\eo$; [...] the coefficient of $y^i$ in
$\psi_B(y)=\chi^{(1)}(y-e)$ the weight $(s-1-i)\et$; so the coordinates of $u(y)$ have the weights
of Lemma~\ref{lem:weights}, and the coordinates of $\zeta(u(y))$ the weights \eqref{eq:wA}, by that
lemma.'' Lemma~\ref{lem:weights} (Lemma 2.5) is proved in Step 8.
In the present notation: $s=k+2$, $\varepsilon_1,\varepsilon_2$ are the weights of $x,y$, $d(i)$ is
the degree of the box $\iota^{-1}(i)$ of $\lambda/\mu$, and $d'(j)$ is the degree of the cell of
$\nu$ with the index $j$, so $d'(j)=j\varepsilon_2$ for $j\le k$ and $d'(k+1)=\varepsilon_1$. A
matrix $M$ is of degree $\gamma$ for $d$ if $M_{ij}$ is homogeneous of weight $\gamma+d(j)-d(i)$.
(1) The weights of $u(y)$ (`isWH_uY`). Under $\varphi=$ `hookHom`, $A_{ij}$ has the weight
$\varphi(t_{ij})=\varepsilon_1+d(j)-d(i)$ and $B_{ji}$ the weight
$\varphi(\beta-t_{ij})=\varepsilon_2+d(i)-d(j)$, so $A$ is of degree $\varepsilon_1$ and $B$ of
degree $\varepsilon_2$ for $d$. The coordinates $e$, $p_j$ have the weights $\varepsilon_2$,
$\varepsilon_1-j\varepsilon_2$. Since $\varphi(\mathrm{hookLp})=\varepsilon_1+(1-s)\varepsilon_2$
and $\varphi(\beta)=\varepsilon_1+\varepsilon_2$, the coordinate $a=(-1)^s a_p$ has the weight
$2\varepsilon_1-k\varepsilon_2$ and $b=(-1)^{s-1}b_p$ the weight
$-\varepsilon_1+(k+1)\varepsilon_2$. The trace $t=\tr A$ has the weight $\varepsilon_1$. Give $y$
the weight $\varepsilon_2$. Then $\det(y-B)$ is of total weight $s\varepsilon_2$
(`polyWt_charpoly`), $\chi^{(1)}=(\det(y-B)-\det(-B))/y$ is of total weight
$(s-1)\varepsilon_2$, and so is $\psi_B=\chi^{(1)}(y-e)$, since $y-e$ is of total weight
$\varepsilon_2$. Its coefficient $\psi_i$ of $y^i$ has the weight $(k+1-i)\varepsilon_2$. These
are the weights of Lemma 2.5.
(2) Lemma 2.5 for $\zeta$ (`matDeg_Ym`, `matDeg_Qm`, `matDeg_Um`, `matDeg_Uinv`). If $\phi$ is of
total weight $W$ and $e$ has the weight $\varepsilon_2$, then
$\phi^1=\bigl((\phi(y+e)-\phi(e))/y\bigr)(y-e)$ is of total weight $W-\varepsilon_2$. A matrix whose
column of index $j\le k$ is $[f_j]+g_j\be_x$ and whose last column is $[f_0]+g_0\be_x$ is of
degree $\gamma$ for $d'$ when $f_j$ is of total weight $\gamma+j\varepsilon_2$, $g_j$ has the
weight $\gamma+j\varepsilon_2-\varepsilon_1$, $f_0$ is of total weight $\gamma+\varepsilon_1$ and
$g_0$ has the weight $\gamma$ (`matDeg_mkM`). For $\sY$, with $\gamma=\varepsilon_2$: $f_j=y^{j+1}$
for $j<k$, $f_k=y^{k+1}-\psi$, of total weight $(j+1)\varepsilon_2$, $g_j=0$ for $j<k$, $g_k=b$,
$f_0=ab$, of weight $\varepsilon_1+\varepsilon_2$, and $g_0=e$. For $\sQ$, with
$\gamma=\varepsilon_1$: $f_j=ab\,(y^j)^1$, of total weight
$(\varepsilon_1+\varepsilon_2)+(j-1)\varepsilon_2$, $g_j=e^j$, $f_0=a\,\psi^1$, of total weight
$(2\varepsilon_1-k\varepsilon_2)+k\varepsilon_2$, and $g_0=t$. For $\sU^{\pm1}$, with $\gamma=0$:
$f_j=y^j$, $g_j=0$, $f_0=\pm p$, of total weight $\varepsilon_1$, and $g_0=1$. Then $p(\sY)$ is of
degree $\varepsilon_1$, so $X_\nu=\sU^{-1}(\sQ+p(\sY))\sU$ and $Y_\nu=\sU^{-1}\sY\sU$ are of the
degrees $\varepsilon_1$ and $\varepsilon_2$ for $d'$ (`matDeg_Xmod`, `matDeg_Ymod`).
(3) The coordinates of $\Xi$. The chart coordinate of direction $x$ (or $y$) in the row of the cell
$c'$ and the column of the cell $c$ is the entry $(c',c)$ of $X_\nu(\zeta(u(y)))$ (or of
$Y_\nu(\zeta(u(y)))$), of weight $\varepsilon_1+d'(c)-d'(c')$ (or $\varepsilon_2+d'(c)-d'(c')$),
which is its weight \eqref{eq:wA}. The coordinate $x_{k'l'}$ is
$(A+p(B+e))_{\iota k',\iota l'}-(X_T)_{k'l'}$. The matrix $B+e$ is of degree $\varepsilon_2$ and
$p$ is of total weight $\varepsilon_1$, so $A+p(B+e)$ is of degree $\varepsilon_1$, and its entry
has the weight $\varepsilon_1+d(l')-d(k')$. The constant $(X_T)_{k'l'}$ is nonzero only if $k'$ is
the box to the right of the box $l'$, and then $\varepsilon_1+d(l')-d(k')=0$. The
coordinate $y_{k'l'}=(B+e)_{\iota k',\iota l'}-(Y_T)_{k'l'}$ is treated in the same way with
$\varepsilon_2$.
Departures from the note. Only $\Xi$ is treated, not $\Theta$, and the part of Lemma 2.5 on
$\kappa$ is not used. The map `XiS` is written in the coordinates of $\AAA_A$ centred at $a_T$
and in the coordinates $(a_p,A,B,b_p;e,p)$ of $\AAA_Y$, which are not centred at $y_T$. The theorem
`wYL_eq_zero_of_yPt_ne_zero` below is the fact the note uses to pass to the coordinates centred
at $y_T$. Lemma 2.5 is proved from the columns of the model matrices (`matDeg_mkM`) instead of the
list of their entries in Step 8.
-/
/-- **Step 21** for `Ξ`: every coordinate of `Ξ` is weighted homogeneous of the weight of the
coordinate. -/
theorem XiS_isWeightedHomogeneous (v : AC μ lam k) :
    MvPolynomial.IsWeightedHomogeneous (wYL (hookHom μ lam ι) (stairL (k + 2)))
      (XiS ι (MvPolynomial.X v)) (Window.wA μ (hook21 k) lam v) := by
  rw [XiS, MvPolynomial.aeval_X]
  rcases v with ⟨d, k', l'⟩ | ⟨⟨d, b, c⟩, hv⟩
  · cases d
    · show IsWeightedHomogeneous _
        ((AgY k + aeval (BgY k + uY k .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ)))
          (pP (uY k))) (ι k') (ι l') -
          algebraMap ℂ _ (Window.skewMat μ lam .x k' l')) (dirWt .x + cellWt l'.1 - cellWt k'.1)
      refine isWH_sub (isWH_congr (matDeg_AgY_add ι (ι k') (ι l')) ?_)
        (isWH_algebraMap_skewMat _ _ _ _)
      rw [boxDeg_apply, boxDeg_apply, dirWt_x]
    · show IsWeightedHomogeneous _
        ((BgY k + uY k .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (YC k) ℂ))) (ι k') (ι l') -
          algebraMap ℂ _ (Window.skewMat μ lam .y k' l')) (dirWt .y + cellWt l'.1 - cellWt k'.1)
      refine isWH_sub (isWH_congr (matDeg_BgY_add ι (ι k') (ι l')) ?_)
        (isWH_algebraMap_skewMat _ _ _ _)
      rw [boxDeg_apply, boxDeg_apply, dirWt_y]
  · cases d
    · show IsWeightedHomogeneous _ (Xmod (uY k) (cellEquiv k b) (cellEquiv k c))
        (dirWt .x + cellWt c.1 - cellWt b.1)
      refine isWH_congr (matDeg_Xmod (isWH_uY ι) _ _) ?_
      rw [cellDeg_cellEquiv, cellDeg_cellEquiv, dirWt_x]
    · show IsWeightedHomogeneous _ (Ymod (uY k) (cellEquiv k b) (cellEquiv k c))
        (dirWt .y + cellWt c.1 - cellWt b.1)
      refine isWH_congr (matDeg_Ymod (isWH_uY ι) _ _) ?_
      rw [cellDeg_cellEquiv, cellDeg_cellEquiv, dirWt_y]

/-- The point `y_T` has nonzero coordinates only where the weight is `0`. -/
theorem wYL_eq_zero_of_yPt_ne_zero (v : YC k) (h : yPt μ lam ι v ≠ 0) :
    wYL (hookHom μ lam ι) (stairL (k + 2)) v = 0 := by
  rcases v with (_ | (⟨i, j⟩ | ⟨j, i⟩ | _)) | j
  · exact (h rfl).elim
  · have hs : (ι.symm i).1 = step .x (ι.symm j).1 := by
      by_contra hc
      exact h (if_neg hc)
    rw [wYL_A, boxDeg, boxDeg, hs, cellWt_step_eq, dirWt_x]
    abel
  · have hs : (ι.symm j).1 = step .y (ι.symm i).1 := by
      by_contra hc
      exact h (if_neg hc)
    rw [wYL_B, boxDeg, boxDeg, hs, cellWt_step_eq, dirWt_y]
    abel
  · exact (h rfl).elim
  · exact (h rfl).elim

end Xi

end

end Hook

end KTT

end UnionCorr
