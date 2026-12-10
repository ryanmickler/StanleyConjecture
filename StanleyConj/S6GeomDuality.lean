import StanleyConj.S6GeomBinet

/-!
# The duality normalizes `GL_6`: `DualityNormalizes`

Proof of the statement `DualityNormalizes` of `S6GeomDefs.lean`: the signed permutation of the
complement of 3-subsets normalizes the action of `GL_6` on `Λ³ℂ⁶`. The statement is
`positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026), §57,
Prop. 57.1 (d), ours and unpublished. The Laplace expansion is routine and not cited.

* `mat6 v w`: the `6 × 6` matrix with the columns `v₀, v₁, v₂, w₀, w₁, w₂`.
* `lap6`: the Laplace expansion of `det (mat6 v w)` along the first three columns, in the
  coordinates `z`: `Σ_m complC m · wPt v m · wPt w (complE m) = det (mat6 v w)`. This says that the
  signed permutation `sT complE complC` is the matrix of the pairing
  `ω ∧ η = ⟨ω, η⟩ e_0 ∧ ⋯ ∧ e_5`.
* `lap_minorG`: the entries of `Λ³gᵀ ∘ D ∘ Λ³g`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## Tables for the expansion of a `6 × 6` determinant -/

theorem sa6_0 : ∀ b : Fin 5, (0 : Fin 6).succAbove b = ![1, 2, 3, 4, 5] b := by
  decide

theorem sa6_1 : ∀ b : Fin 5, (1 : Fin 6).succAbove b = ![0, 2, 3, 4, 5] b := by
  decide

theorem sa6_2 : ∀ b : Fin 5, (2 : Fin 6).succAbove b = ![0, 1, 3, 4, 5] b := by
  decide

theorem sa6_3 : ∀ b : Fin 5, (3 : Fin 6).succAbove b = ![0, 1, 2, 4, 5] b := by
  decide

theorem sa6_4 : ∀ b : Fin 5, (4 : Fin 6).succAbove b = ![0, 1, 2, 3, 5] b := by
  decide

theorem sa6_5 : ∀ b : Fin 5, (5 : Fin 6).succAbove b = ![0, 1, 2, 3, 4] b := by
  decide

theorem sa5_0 : ∀ b : Fin 4, (0 : Fin 5).succAbove b = ![1, 2, 3, 4] b := by
  decide

theorem sa5_1 : ∀ b : Fin 4, (1 : Fin 5).succAbove b = ![0, 2, 3, 4] b := by
  decide

theorem sa5_2 : ∀ b : Fin 4, (2 : Fin 5).succAbove b = ![0, 1, 3, 4] b := by
  decide

theorem sa5_3 : ∀ b : Fin 4, (3 : Fin 5).succAbove b = ![0, 1, 2, 4] b := by
  decide

theorem sa5_4 : ∀ b : Fin 4, (4 : Fin 5).succAbove b = ![0, 1, 2, 3] b := by
  decide

theorem sa4_0 : ∀ b : Fin 3, (0 : Fin 4).succAbove b = ![1, 2, 3] b := by
  decide

theorem sa4_1 : ∀ b : Fin 3, (1 : Fin 4).succAbove b = ![0, 2, 3] b := by
  decide

theorem sa4_2 : ∀ b : Fin 3, (2 : Fin 4).succAbove b = ![0, 1, 3] b := by
  decide

theorem sa4_3 : ∀ b : Fin 3, (3 : Fin 4).succAbove b = ![0, 1, 2] b := by
  decide

theorem val6_3 : ((3 : Fin 6) : ℕ) = 3 := rfl

theorem val6_4 : ((4 : Fin 6) : ℕ) = 4 := rfl

theorem val6_5 : ((5 : Fin 6) : ℕ) = 5 := rfl

theorem val5_3 : ((3 : Fin 5) : ℕ) = 3 := rfl

theorem val5_4 : ((4 : Fin 5) : ℕ) = 4 := rfl

theorem val4_3 : ((3 : Fin 4) : ℕ) = 3 := rfl

/-! ## The Laplace expansion -/

/-- The `6 × 6` matrix with the columns `v₀, v₁, v₂, w₀, w₁, w₂`. -/
def mat6 (v w : Fin 3 → Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun k c => ![v 0 k, v 1 k, v 2 k, w 0 k, w 1 k, w 2 k] c

theorem mat6_mul (g : Matrix (Fin 6) (Fin 6) ℂ) (v w : Fin 3 → Fin 6 → ℂ) :
    g * mat6 v w = mat6 (fun b => g.mulVec (v b)) (fun b => g.mulVec (w b)) := by
  ext k c
  fin_cases c <;> simp [mat6, Matrix.mul_apply, Matrix.mulVec, cons6_five] <;> rfl

/-- The minor of the last three columns of `mat6 v w` in the rows `r`. -/
theorem det_w (v w : Fin 3 → Fin 6 → ℂ) (r : Fin 3 → Fin 6) :
    Matrix.det (fun a b : Fin 3 => mat6 v w (r a) (Fin.succ (Fin.succ (Fin.succ b)))) =
      minor3 w (r 0) (r 1) (r 2) := by
  show Matrix.det (Matrix.of fun a b : Fin 3 => mat6 v w (r a) (Fin.succ (Fin.succ (Fin.succ b)))) =
    minor3 w (r 0) (r 1) (r 2)
  rw [Matrix.det_fin_three, minor3]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The Laplace expansion** of `det (v₀ v₁ v₂ w₀ w₁ w₂)` along the first three columns, in the
coordinates `z`. -/
theorem lap6 (v w : Fin 3 → Fin 6 → ℂ) :
    ∑ m : YCoord 3, complC m * wPt v m * wPt w (complE m) = (mat6 v w).det := by
  have hsub : ∀ (i0 : Fin 6) (i1 : Fin 5) (i2 : Fin 4),
      ((((mat6 v w).submatrix i0.succAbove Fin.succ).submatrix i1.succAbove Fin.succ).submatrix
        i2.succAbove Fin.succ).det =
        minor3 w (i0.succAbove (i1.succAbove (i2.succAbove 0)))
          (i0.succAbove (i1.succAbove (i2.succAbove 1)))
          (i0.succAbove (i1.succAbove (i2.succAbove 2))) := fun i0 i1 i2 =>
    det_w v w fun a => i0.succAbove (i1.succAbove (i2.succAbove a))
  have hv : ∀ m, wedge3 v (plSet m) = Matrix.det (Matrix.of fun (a b : Fin 3) => v b (plT m a)) :=
    wedge3_plSet v
  have hw : ∀ m, wedge3 w (plSet m) = minor3 w (plT m 0) (plT m 1) (plT m 2) := wedge3_plSet' w
  rw [sum_YCoord3]
  simp only [Matrix.det_succ_column_zero (n := 5), Matrix.det_succ_column_zero (n := 4),
    Matrix.det_succ_column_zero (n := 3), hsub, Fin.sum_univ_six, Fin.sum_univ_five,
    Fin.sum_univ_four, Matrix.submatrix_apply, sa6_0, sa6_1, sa6_2, sa6_3, sa6_4, sa6_5, sa5_0,
    sa5_1, sa5_2, sa5_3, sa5_4, sa4_0, sa4_1, sa4_2, sa4_3,
    wPt, hv, hw, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three, plT, complE,
    Equiv.coe_fn_mk, complC, eps]
  simp [cons6_five, mat6, val6_3, val6_4, val6_5, val5_3, val5_4, val4_3]
  ring

/-! ## The entries of `Λ³gᵀ ∘ D ∘ Λ³g` -/

theorem wPt_eT (m' m : YCoord 3) : wPt (eT m') m = if m = m' then eps m else 0 := by
  rw [wPt, wedge3_eT]
  by_cases h : m = m'
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

theorem gT_wPt_eT (g : Matrix (Fin 6) (Fin 6) ℂ) (m' m : YCoord 3) :
    gT g (wPt (eT m')) m = eps m * minorG g (plSet m) (plSet m') := by
  simp only [gT, wPt_eT]
  rw [Finset.sum_eq_single m' (fun x _ h => by rw [if_neg h, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  linear_combination (eps m * minorG g (plSet m) (plSet m')) * eps_sq m'

/-- The entry `(m, m₂)` of `Λ³gᵀ ∘ D ∘ Λ³g`, with `D = sT complE complC`: for every `6 × 6` matrix
`g`, `Σ_{m₁} c_{m₁} ε_{m₁} minor_g(J_{m₁}, J_m) · ε_{m₁^c} minor_g(J_{m₁^c}, J_{m₂})` is
`det g · c_m ε_m ε_{m^c}` if `m₂ = m^c` and `0` otherwise. Here `J_m = plSet m`,
`m^c = complE m`, `c = complC` and `ε = eps`. -/
theorem lap_minorG (g : Matrix (Fin 6) (Fin 6) ℂ) (m m₂ : YCoord 3) :
    ∑ m₁ : YCoord 3, complC m₁ * (eps m₁ * minorG g (plSet m₁) (plSet m)) *
        (eps (complE m₁) * minorG g (plSet (complE m₁)) (plSet m₂)) =
      if complE m = m₂ then g.det * (complC m * eps m * eps (complE m)) else 0 := by
  have h1 : (mat6 (fun b => g.mulVec (eT m b)) (fun b => g.mulVec (eT m₂ b))).det =
      g.det * (mat6 (eT m) (eT m₂)).det := by
    rw [← mat6_mul g (eT m) (eT m₂), Matrix.det_mul]
  have e1 : wPt (fun b => g.mulVec (eT m b)) = gT g (wPt (eT m)) := (gTwPt g (eT m)).symm
  have e2 : wPt (fun b => g.mulVec (eT m₂ b)) = gT g (wPt (eT m₂)) := (gTwPt g (eT m₂)).symm
  have h := lap6 (fun b => g.mulVec (eT m b)) (fun b => g.mulVec (eT m₂ b))
  rw [h1, ← lap6 (eT m) (eT m₂), e1, e2] at h
  simp only [gT_wPt_eT] at h
  rw [h, Finset.sum_eq_single m (fun x _ hx => by rw [wPt_eT, if_neg hx, mul_zero, zero_mul])
    (fun h' => absurd (Finset.mem_univ _) h'), wPt_eT, if_pos rfl, wPt_eT]
  by_cases hc : complE m = m₂
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §57, proof of Prop. 57.1,
ll. 7379--7382:

(d) For ω, η ∈ Λ³ℂ⁶ put ω ∧ η = ⟨ω, η⟩ e_0 ∧ … ∧ e_5. The form ⟨ , ⟩ is nondegenerate and
antisymmetric, its matrix is S, and Λ³g ω ∧ Λ³g η = det(g) ω ∧ η. This is the identity, and
S² = −1 because S is antisymmetric with entries ±1, one in each row.

The Lean proof, in TeX. Let $D$ be the signed permutation $(Dz)_m = c_m z_{m^c}$ of
`sT complE complC`. For $v, w \in (\mathbb{C}^6)^3$,
$\sum_m c_m (\epsilon \cdot v_0 \wedge v_1 \wedge v_2)_m (\epsilon \cdot w_0 \wedge w_1 \wedge
w_2)_{m^c} = \det(v_0\, v_1\, v_2\, w_0\, w_1\, w_2)$ (`lap6`): the Laplace expansion along the
first three columns, with the signs of `eps` and `complC`. It is proved as an identity of
polynomials, by expanding the determinant along its first three columns, the 20 minors of $w$ kept
as symbols. Applied to $g v$, $g w$ with $v$, $w$ triples of basis vectors, and with `gTwPt` and
$\det(g M) = \det g \det M$, it gives the entry $(m, m_2)$ of
$(\Lambda^3 g)^T D\, \Lambda^3 g$ in the coordinates $z$ (`lap_minorG`): $\det g \cdot c_m$ for
$m_2 = m^c$ and $0$ otherwise. The matrix of $\Lambda^3 g^T$ is the transpose of that of
$\Lambda^3 g$ (`minorG_transpose`). This departs from the notes in that the identity
$\Lambda^3 g\, \omega \wedge \Lambda^3 g\, \eta = \det(g)\, \omega \wedge \eta$ is used on triples
of basis vectors only. $D \circ D = -1$ is checked on the four kinds of coordinates. -/
/-- `DualityNormalizes` holds: with `D = sT complE complC`, `Λ³gᵀ ∘ D ∘ Λ³g = det g · D` for
every `6 × 6` matrix `g`, and `D ∘ D = -1`. -/
theorem dualityNormalizes : DualityNormalizes := by
  refine ⟨fun g z => ?_, fun z => ?_⟩
  · funext m
    simp only [gT, sT, minorG_transpose, Pi.smul_apply, smul_eq_mul]
    have hL : eps m * ∑ x, minorG g (plSet x) (plSet m) * eps x *
        (complC x * (eps (complE x) *
          ∑ x_1, minorG g (plSet (complE x)) (plSet x_1) * eps x_1 * z x_1)) =
        ∑ m₂, (eps m * eps m₂ * z m₂) *
          ∑ m₁, complC m₁ * (eps m₁ * minorG g (plSet m₁) (plSet m)) *
            (eps (complE m₁) * minorG g (plSet (complE m₁)) (plSet m₂)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₁ _ => ?_
      ring
    rw [hL]
    simp only [lap_minorG]
    rw [Finset.sum_eq_single (complE m) (fun x _ hx => by rw [if_neg (Ne.symm hx), mul_zero])
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
    linear_combination (g.det * complC m * z (complE m) * (eps (complE m) * eps (complE m))) *
      eps_sq m + (g.det * complC m * z (complE m)) * eps_sq (complE m)
  · funext m
    rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> simp [sT, complC, complE]

end

end S6

end UnionCorr
