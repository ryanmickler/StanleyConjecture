import StanleyConj.WGAEmptyChart

/-!
# The window germ theorem for `μ = ∅`: `Ψ` and `Ψ'` as maps with denominators

Writes the maps `Ψ` and `Ψ'` of §7 of `window_germ_algebraic.tex` (version of 8 December 2026,
ours, unpublished, lines 805–822) with numerators and denominators as in `WGAChartNum.lean` for
`μ ≠ ∅`:
* `psiENum`, `psiDen ⊥ ν lam`: `Ψ = psiENum / det g` in the coordinates centred at `(0, 1)` and
  `(e_0, a_T)`;
* `psiEInvNum`, `psiEInvDen`: `Ψ' = psiEInvNum / det G`.

This file proves the evaluations at points (`eval_psiENum`, `psiENumR_eq`, …), the values at the
base points (`Ψ(0, 1) = (e_0, a_T)` is `psiE_zero`, `Ψ'(e_0, a_T) = (0, 1)` is `psiEInv_zero`), the
constant coefficients, and the degrees for `𝕋` of the numerators of `Ψ'`
(`psiEInvNum_isWeightedHomogeneous`): the entry `(k, l)` of `X` or `Y` has the degree
`ε_d + d(l) - d(k)` (with `ε_x = ε₁`, `ε_y = ε₂`), the entry `k` of `v` has the degree `-d(k)`, and
the entry `(k, l)` of `G` has the degree `d(l) - d(k)`. Here `d(k) = cellWt k` and `𝕋` is the
torus with the characters `ε₁`, `ε₂`.
-/

open MvPolynomial
open scoped Matrix

namespace UnionCorr

namespace WGA

namespace Empty

open Window

noncomputable section

variable {R : Type*} [CommRing R]

/-! ## Maps of the coefficient ring -/

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S) {ν lam : YoungDiagram} {F : Type}
  (ι : F ≃ Skew ⊥ lam)

theorem map_lamS (z : ChartVar lam → R) (d : Dir) :
    (lamS lam z d).map φ = lamS lam (φ ∘ z) d := by
  rw [lamS, lamS, ← Matrix.submatrix_map, ChartNum.map_mulMat]

theorem map_xyE (y : EVar ν lam F → R) (d : Dir) : (xyE y d).map φ = xyE (φ ∘ y) d := by
  ext k l
  simp only [Matrix.map_apply, xyE, map_add, Function.comp_apply]
  split_ifs <;> simp

theorem comp_eZ (lam : YoungDiagram) : φ ∘ (eZ lam : Skew ⊥ lam → R) = eZ lam := by
  funext k
  simp only [Function.comp_apply, eZ]
  split_ifs <;> simp

theorem comp_vE (y : EVar ν lam F → R) : φ ∘ vE ι y = vE ι (φ ∘ y) := by
  funext k
  simp only [Function.comp_apply, vE, map_add, eZ]
  split_ifs <;> simp

theorem map_gE (y : EVar ν lam F → R) : (gE ι y).map φ = gE ι (φ ∘ y) := by
  ext k l
  have h := congrFun (ChartNum.comp_mulVec φ (cellMat (xyE y .x) (xyE y .y) l.1) (vE ι y)) k
  rw [ChartNum.map_cellMat, map_xyE, map_xyE, comp_vE] at h
  exact h

theorem map_psiENumR (x : LVar ⊥ ν lam → R) (w : EVar ν lam F) :
    φ (psiENumR ι x w) = psiENumR ι (φ ∘ x) w := by
  have hdet : φ (gOf ⊥ ν lam x).det = (gOf ⊥ ν lam (φ ∘ x)).det := by
    rw [ChartNum.map_det', ChartNum.map_gOf]
  rcases w with ((v | v) | j)
  · simp only [psiENumR, map_sub, map_mul, hdet, apply_ite φ, map_one, map_zero]
    rw [ChartNum.map_entry φ, Matrix.map_mul, Matrix.map_mul, ChartNum.map_gOf,
      ChartNum.map_adjugate', ChartNum.map_gOf, map_lamS]
    rfl
  · simp only [psiENumR, map_mul, hdet]
    rfl
  · simp only [psiENumR, map_mul, map_sub, hdet]
    have h1 := congrFun (ChartNum.comp_mulVec φ (gOf ⊥ ν lam x) (eZ lam)) (ι j)
    have h2 := congrFun (comp_eZ φ lam) (ι j)
    rw [ChartNum.map_gOf, comp_eZ] at h1
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]

theorem map_psiEInvNumR (y : EVar ν lam F → R) (v : LVar ⊥ ν lam) :
    φ (psiEInvNumR ι y v) = psiEInvNumR ι (φ ∘ y) v := by
  have hdet : φ (gE ι y).det = (gE ι (φ ∘ y)).det := by
    rw [ChartNum.map_det', map_gE]
  rcases v with ((v | v | v) | p)
  · simp [psiEInvNumR]
  · simp only [psiEInvNumR, map_mul, hdet]
    rfl
  · simp only [psiEInvNumR]
    rw [ChartNum.map_entry φ, Matrix.map_mul, Matrix.map_mul, ChartNum.map_adjugate', map_gE,
      map_xyE]
  · simp only [psiEInvNumR, map_mul, map_sub, hdet, apply_ite φ, map_one, map_zero]
    rw [ChartNum.map_entry φ, map_gE]

end Map

/-! ## Evaluations -/

section Eval

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

/-- The value at a point `x` of the polynomial numerator `psiENum ι w` of `Ψ` is `psiENumR ι x w`,
the numerator computed at `x`. -/
theorem eval_psiENum (x : LVar ⊥ ν lam → ℂ) (w : EVar ν lam F) :
    eval x (psiENum ι w) = psiENumR ι x w := by
  rw [psiENum, map_psiENumR, ChartNum.eval_comp_X]

/-- The value at a point `y` of the polynomial numerator `psiEInvNum ι v` of `Ψ'` is
`psiEInvNumR ι y v`, the numerator computed at `y`. -/
theorem eval_psiEInvNum (y : EVar ν lam F → ℂ) (v : LVar ⊥ ν lam) :
    eval y (psiEInvNum ι v) = psiEInvNumR ι y v := by
  rw [psiEInvNum, map_psiEInvNumR, ChartNum.eval_comp_X]

/-- The value at a point `y` of `𝔸` of the denominator `psiEInvDen` of `Ψ'` is `det G(y)`. -/
theorem eval_psiEInvDen (y : EVar ν lam F → ℂ) : eval y (psiEInvDen ι) = (gE ι y).det := by
  rw [psiEInvDen, ChartNum.map_det', map_gE, ChartNum.eval_comp_X]

/-- Where `det g ≠ 0`: `psiENumR x = det g · Ψ(x)`. -/
theorem psiENumR_eq (x : LVar ⊥ ν lam → ℂ) (hx : (gOf ⊥ ν lam x).det ≠ 0) (w : EVar ν lam F) :
    psiENumR ι x w = (gOf ⊥ ν lam x).det * psiE ι x w := by
  rcases w with ((v | v) | j)
  · simp only [psiENumR, psiE]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    field_simp
  · rfl
  · rfl

/-- Where `det G ≠ 0`: `psiEInvNumR y = det G · Ψ'(y)`. -/
theorem psiEInvNumR_eq (y : EVar ν lam F → ℂ) (hy : (gE ι y).det ≠ 0) (v : LVar ⊥ ν lam) :
    psiEInvNumR ι y v = (gE ι y).det * psiEInv ι y v := by
  rcases v with ((v | v | v) | p)
  · simp [psiEInvNumR, psiEInv]
  · rfl
  · simp only [psiEInvNumR, psiEInv]
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]
    field_simp
  · rfl

end Eval

/-! ## The base points `(0, 1)` and `(e_0, a_T)` -/

section BasePt

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

/-- **`Ψ(0, 1) = (e_0, a_T)`**: `Ψ` sends the point with all coordinates `0` (the point `(0, 1)`
of `𝔏_T × GL_S`) to the point with all coordinates `0` (the point `(e_0, a_T)` of `𝔸`, in the
coordinates centred there). -/
theorem psiE_zero : psiE ι (0 : LVar ⊥ ν lam → ℂ) = 0 := by
  funext w
  rcases w with ((v | v) | j)
  · obtain ⟨d, k, l⟩ := v
    simp only [psiE, ChartNum.gOf_zero, Matrix.one_mul, inv_one, Matrix.mul_one, Pi.zero_apply]
    rw [show zThreeL ⊥ ν lam (0 : LVar ⊥ ν lam → ℂ) = 0 from rfl, lamS_zero, sub_self]
  · rfl
  · simp [psiE, ChartNum.gOf_zero]

/-- **`Ψ'(e_0, a_T) = (0, 1)`**: `Ψ'` sends the point with all coordinates `0` (the point
`(e_0, a_T)` of `𝔸`) to the point with all coordinates `0` (the point `(0, 1)` of
`𝔸_∅ × 𝔸_ν × 𝔸_λ × GL_S`). -/
theorem psiEInv_zero : psiEInv ι (0 : EVar ν lam F → ℂ) = 0 := by
  funext v
  rcases v with ((v | v | v) | p)
  · rfl
  · rfl
  · obtain ⟨⟨d, b, c⟩, hv⟩ := v
    have hv' : step d c.1 ∉ lam.cells := hv
    simp only [psiEInv, gE_zero, inv_one, Matrix.one_mul, Matrix.mul_one, xyE_zero, Pi.zero_apply]
    rw [lamS_zero]
    have hne : b.1 ≠ step d c.1 := fun h => hv' (h ▸ b.2)
    simp [skewOf, hne]
  · simp [psiEInv, gE_zero, Matrix.one_apply]

/-- Every numerator `psiENum ι w` of `Ψ` has constant coefficient `0`. -/
theorem constantCoeff_psiENum (w : EVar ν lam F) : constantCoeff (psiENum ι w) = 0 := by
  rw [ChartNum.constantCoeff_eq_eval, eval_psiENum,
    psiENumR_eq ι (0 : LVar ⊥ ν lam → ℂ)
      (by rw [ChartNum.gOf_zero, Matrix.det_one]; exact one_ne_zero),
    psiE_zero, Pi.zero_apply, mul_zero]

/-- The denominator `det G` of `Ψ'` has constant coefficient `1`. -/
theorem constantCoeff_psiEInvDen : constantCoeff (psiEInvDen (ν := ν) ι) = 1 := by
  rw [ChartNum.constantCoeff_eq_eval, eval_psiEInvDen, gE_zero, Matrix.det_one]

/-- Every numerator `psiEInvNum ι v` of `Ψ'` has constant coefficient `0`. -/
theorem constantCoeff_psiEInvNum (v : LVar ⊥ ν lam) : constantCoeff (psiEInvNum ι v) = 0 := by
  rw [ChartNum.constantCoeff_eq_eval, eval_psiEInvNum,
    psiEInvNumR_eq ι (0 : EVar ν lam F → ℂ) (by rw [gE_zero, Matrix.det_one]; exact one_ne_zero),
    psiEInv_zero, Pi.zero_apply, mul_zero]

end BasePt

/-! ## Degrees for the torus -/

section Weights

variable {ν lam : YoungDiagram} {F : Type} (ι : F ≃ Skew ⊥ lam)

theorem grMat_xyE (d : Dir) :
    GrMat (wE (ν := ν) ι) (fun k : Skew ⊥ lam => cellWt k.1) (fun k : Skew ⊥ lam => cellWt k.1)
      (dirWt d) (xyE (X : EVar ν lam F → MvPolynomial (EVar ν lam F) ℂ) d) := by
  intro k l
  simp only [xyE]
  refine isWeightedHomogeneous_add ?_
    (isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ _ _) ?_)
  · split_ifs with hkl
    · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _)
        (by show (0 : TBasis →₀ ℤ) = dirWt d + cellWt l.1 - cellWt k.1
            rw [hkl, Onto.cellWt_step]; abel)
    · exact isWeightedHomogeneous_zero ℂ _ _
  · simp only [wE, wA, Sum.elim_inl]

theorem grVec_vE :
    GrVec (wE (ν := ν) ι) (fun k : Skew ⊥ lam => cellWt k.1) 0
      (vE ι (X : EVar ν lam F → MvPolynomial (EVar ν lam F) ℂ)) := by
  intro k
  simp only [vE, eZ]
  refine isWeightedHomogeneous_add ?_
    (isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ _ _) ?_)
  · split_ifs with hk
    · exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _)
        (by rw [hk]; simp [cellWt])
    · exact isWeightedHomogeneous_zero ℂ _ _
  · simp only [wE, lE, Sum.elim_inr, Equiv.apply_symm_apply, zero_sub]

/-- **`G` is homogeneous of degree `0`** for the grading of `ℂ^S` by the `d(k)`. -/
theorem grMat_gE :
    GrMat (wE (ν := ν) ι) (fun k : Skew ⊥ lam => cellWt k.1) (fun k : Skew ⊥ lam => cellWt k.1) 0
      (gE ι (X : EVar ν lam F → MvPolynomial (EVar ν lam F) ℂ)) := by
  intro k l
  have h := (ChartNum.grMat_cellMat (wE (ν := ν) ι) _ _ _ (grMat_xyE (F := F) ι .x)
    (grMat_xyE (F := F) ι .y) l.1).mulVec (grVec_vE (ν := ν) (F := F) ι)
  exact isWeightedHomogeneous_of_eq (h k) (by rw [add_zero, zero_add])

/- Proof (source). Note §7, last sentence ("the free factor `ℂ^S`, whose coordinates have the
degrees `-d(k)`"), and the proof of Proposition 2.4 (lines 328–333) for `μ ≠ ∅`. In TeX: grade
$\mathbb C^S$ by the $d(k)$. The entries $X_{kl}$, $Y_{kl}$ have the degrees
$\varepsilon_1 + d(l) - d(k)$, $\varepsilon_2 + d(l) - d(k)$ (also at the entries $1$ of $X_T$,
$Y_T$, where the degree is $0$), and the entry $k$ of $v = e_0 + (v - e_0)$ has the degree $-d(k)$
(also at $k = (0, 0)$, where it is $0$). So $m_l(X, Y)$ is homogeneous of degree $d(l)$ and the
column $l$ of $G$ has the entries of degrees $d(l) - d(k)$: $G$ is homogeneous of degree $0$, hence
$\det G$ has the degree $0$ and $\operatorname{adj} G$ is homogeneous of degree $0$. The numerator
of a coordinate $z^d_{b,c}$ of $z_3$ is the entry $(b, c)$ of $\operatorname{adj}(G) X G$ or
$\operatorname{adj}(G) Y G$, of degree $\varepsilon_d + d(c) - d(b)$; the numerator of the entry
$(k, l)$ of $g - 1$ is $\det G \cdot (G_{kl} - \delta_{kl})$, of degree $d(l) - d(k)$; the numerator
of a coordinate of $z_2$ is $\det G$ times that coordinate. -/
/-- **The numerators of `Ψ'` have the degrees of the coordinates of `𝔸_∅ × 𝔸_ν × 𝔸_λ × GL_S`.** -/
theorem psiEInvNum_isWeightedHomogeneous (v : LVar ⊥ ν lam) :
    IsWeightedHomogeneous (wE ι) (psiEInvNum ι v) (lWt ⊥ ν lam v) := by
  have hX : ∀ w, IsWeightedHomogeneous (wE (ν := ν) ι) (X w : MvPolynomial (EVar ν lam F) ℂ)
      (wE ι w) := fun w => isWeightedHomogeneous_X ℂ _ w
  have hG := grMat_gE (ν := ν) (F := F) ι
  have hdet := GrMat.det hG
  have hadj := GrMat.adjugate hG
  unfold psiEInvNum
  rcases v with ((v | v | v) | p)
  · exact isWeightedHomogeneous_zero ℂ _ _
  · simp only [psiEInvNumR]
    exact isWeightedHomogeneous_of_eq (hdet.mul (hX (.inl (.inr v)))) (zero_add _)
  · obtain ⟨⟨d, b, c⟩, hv⟩ := v
    simp only [psiEInvNumR]
    have hP := (hadj.mul (grMat_xyE ι d)).mul hG
    exact isWeightedHomogeneous_of_eq (hP (skewOf lam b) (skewOf lam c))
      (by simp only [zero_add, add_zero, lWt, wT, Sum.elim_inl, Sum.elim_inr, chartWt]; rfl)
  · obtain ⟨k, l⟩ := p
    simp only [psiEInvNumR]
    have hGkl : IsWeightedHomogeneous (wE ι)
        (gE ι (X : EVar ν lam F → MvPolynomial (EVar ν lam F) ℂ) k l)
        (cellWt l.1 - cellWt k.1) :=
      isWeightedHomogeneous_of_eq (hG k l) (by rw [zero_add])
    have hI : IsWeightedHomogeneous (wE (ν := ν) ι)
        (if k = l then (1 : MvPolynomial (EVar ν lam F) ℂ) else 0) (cellWt l.1 - cellWt k.1) := by
      split_ifs with hkl
      · subst hkl
        exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_one ℂ _) (by rw [sub_self])
      · exact isWeightedHomogeneous_zero ℂ _ _
    exact isWeightedHomogeneous_of_eq (hdet.mul (isWeightedHomogeneous_sub hGkl hI))
      (by simp only [zero_add, lWt, Sum.elim_inr, glWt])

end Weights

end

end Empty

end WGA

end UnionCorr
