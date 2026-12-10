import StanleyConj.S6Plucker
import StanleyConj.S6Hilbert

/-!
# The `S_6 × ℤ_2` symmetry of the class of `Y_3`: `S6Invariance`, `ComplementInvariance`

This file proves `S6Invariance` and `ComplementInvariance` of `S6Defs.lean`: the class of `Y_3` in
the weights of the maximal torus of `GL_6` is invariant under the permutations of the six variables
and under the complement substitution. A signed permutation of the coordinates that preserves
`Yideal 3` (`YPlucker`, `S6Plucker.lean`) gives the equality of Hilbert functions, and
`S6Hilbert.lean` turns it into the equality of classes.

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026),
ours and unpublished, §14, Proposition 14.2, for the statements.

* `hilb_sHom`: a signed permutation `e` of the coordinates that preserves `Yideal 3`, with its
  inverse, gives `hilb (w ∘ e) (Yideal 3) = hilb w (Yideal 3)` for every grading `w`.
* `s6Invariance`: the theorem for the permutations of `Fin 6`.
* `complT_wedge`: the signed permutation `(a_p, A, B, b_p) ↦ (-b_p, -Bᵀ, Aᵀ, a_p)` of the
  complement of 3-subsets sends `Yset 3` into the decomposable vectors.
* `complementInvariance`: the theorem for the complement.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## The Hilbert function under a signed permutation -/

theorem sHom_sHom_symm (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) (hc : ∀ m, c m * c m = 1)
    (f : MvPolynomial (YCoord 3) ℂ) :
    sHom e.symm (fun m => c (e.symm m)) (sHom e c f) = f := by
  have h : (sHom e.symm (fun m => c (e.symm m))).comp (sHom e c) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro m
    rw [AlgHom.comp_apply, sHom_X, map_mul, sHom_X, algHom_C, algebraMap_eq,
      Equiv.symm_apply_apply, ← mul_assoc, ← C_mul, hc, C_1, one_mul]
    rfl
  exact AlgHom.congr_fun h f

theorem sHom_symm_sHom (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) (hc : ∀ m, c m * c m = 1)
    (f : MvPolynomial (YCoord 3) ℂ) :
    sHom e c (sHom e.symm (fun m => c (e.symm m)) f) = f := by
  have h : (sHom e c).comp (sHom e.symm (fun m => c (e.symm m))) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro m
    rw [AlgHom.comp_apply, sHom_X, map_mul, sHom_X, algHom_C, algebraMap_eq,
      Equiv.apply_symm_apply, ← mul_assoc, ← C_mul, hc, C_1, one_mul]
    rfl
  exact AlgHom.congr_fun h f

/-- A signed permutation `e` of the coordinates that preserves `Yideal 3`, with its inverse, gives
equal Hilbert functions for `w ∘ e` and `w`. -/
theorem hilb_sHom {G : Type*} (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ)
    (hc : ∀ m, c m * c m = 1) (h1 : ∀ f ∈ Yideal 3, sHom e c f ∈ Yideal 3)
    (h2 : ∀ f ∈ Yideal 3, sHom e.symm (fun m => c (e.symm m)) f ∈ Yideal 3)
    (w : YCoord 3 → G →₀ ℤ) :
    hilb (fun m => w (e m)) (Yideal 3) = hilb w (Yideal 3) := by
  refine hilb_eq_of_maps _ _ _ (sHom e c) (sHom e.symm (fun m => c (e.symm m))) (fun v => ?_)
    (fun v => ?_) h1 h2 (sHom_sHom_symm e c hc) (sHom_symm_sHom e c hc)
  · rw [sHom_X]
    have h := (isWeightedHomogeneous_C w (c v)).mul (isWeightedHomogeneous_X ℂ w (e v))
    rwa [zero_add] at h
  · rw [sHom_X]
    have h := (isWeightedHomogeneous_C (fun m => w (e m)) (c (e.symm v))).mul
      (isWeightedHomogeneous_X ℂ (fun m => w (e m)) (e.symm v))
    rwa [zero_add, Equiv.apply_symm_apply] at h

/-! ## The permutations of `Fin 6` -/

/-- The weight of the coordinate `permE σ m` is the weight of `m` with its six entries permuted by
`σ`: `w_{σ J} = σ(w_J)`. -/
theorem plWt_permE (σ : Equiv.Perm (Fin 6)) (m : YCoord 3) :
    plWt (permE σ m) = Finsupp.domCongr σ (plWt m) := by
  unfold plWt
  rw [plSet_permE, Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

/-- Renaming the variables `x̂_k ↦ x̂_{σ k}` sends the linear form of `γ` to the linear form of `γ`
with its entries permuted by `σ`. -/
theorem rename_lin (σ : Equiv.Perm (Fin 6)) (γ : Fin 6 →₀ ℤ) :
    rename σ (lin γ) = lin (Finsupp.domCongr σ γ) := by
  have := DFunLike.congr_fun (Finsupp.addHom_ext'
    (f := (rename σ : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] _).toLinearMap.toAddMonoidHom.comp
      Moments.linHom)
    (g := Moments.linHom.comp (Finsupp.domCongr σ : (Fin 6 →₀ ℤ) ≃+ _).toAddMonoidHom)
    fun b => AddMonoidHom.ext_int ?_) γ
  · exact this
  · simp [Moments.linHom, JackPoly.lin_single_one, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_single]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §14, Proposition 14.2,
ll. 1843--1848:

*Reason.* The class of the cone over Gr(3,6) is the fixed-point sum
Σ_I ∏_{J ≠ I} w_J / ∏_{i ∈ I, j ∉ I} (x̂_j − x̂_i) over the 3-subsets I, with w_J the sum of the x̂_k,
k ∈ J [...]. A permutation of the x̂_k permutes its terms, and the complement map sends the
term of I to the term of its complement. S_6 is the Weyl group of GL_6, and the complement map is
the duality Λ³ℂ⁶ ≅ (Λ³ℂ⁶)* ⊗ det, which preserves the cone.

The Lean proof does not use the fixed-point sum. In TeX: for $\sigma \in S_6$ let $T_\sigma$ be the
signed permutation $z_m \mapsto \pm z_{\sigma m}$ of the 20 coordinates with
$T_\sigma(\epsilon \cdot v_0 \wedge v_1 \wedge v_2) = \epsilon \cdot (v_0 \circ \sigma) \wedge
(v_1 \circ \sigma) \wedge (v_2 \circ \sigma)$ (`sT_perm_wPt`). By `S6Plucker.lean`, $T_\sigma$ and
its inverse preserve the decomposable vectors, so their substitutions $\Phi_\sigma$,
$\Phi_\sigma^{-1}$ preserve $I(Y_3)$. $\Phi_\sigma$ sends $z_m$ to $\pm z_{\sigma m}$, of weight
$w_{\sigma J(m)} = \rho_\sigma(w_{J(m)})$, where $\rho_\sigma$ permutes the basis of $\mathbb{Z}^6$.
So $\Phi_\sigma$ is an isomorphism of the piece of degree $\gamma$ of $\mathbb{C}[z]/I$ onto the
piece of degree $\rho_\sigma\gamma$: the Hilbert function $h$ satisfies
$h(\rho_\sigma\gamma) = h(\gamma)$. Then
$\mathcal{K}_{\rho_\sigma\gamma} = \sum_T (-1)^{|T|} h(\rho_\sigma\gamma - \sum_{m \in T} w_m)
= \sum_T (-1)^{|T|} h(\rho_\sigma(\gamma - \sum_{m \in \sigma^{-1}T} w_m)) = \mathcal{K}_\gamma$,
and the moments $\sum_\gamma \mathcal{K}_\gamma \gamma^k$, hence the multidegree, are fixed by the
substitution $\hat x_k \mapsto \hat x_{\sigma k}$ (`mdeg_twist`). -/
/-- `S6Invariance` holds: every permutation of the six variables `x̂_0, …, x̂_5` fixes `classG`,
the class of `Y_3` in the weights of the torus of `GL_6`. -/
theorem s6Invariance : S6Invariance := by
  intro σ
  refine mdeg_twist plWt (permE σ) (Yideal 3)
    (hilb_sHom (permE σ) (permC σ) (permC_sq σ) (fun f hf => sHom_perm_mem σ hf)
      (fun f hf => sHom_perm_symm_mem σ hf) plWt)
    ⊤ (fun _ => AddSubgroup.mem_top _) (Finsupp.domCongr σ) (Finsupp.domCongr σ).bijective
    (fun γ => by simp) (map_zero _) (fun γ _ m => ?_)
    (rename σ) (rename_injective σ σ.injective) (fun γ _ => rename_lin σ γ)
  rw [map_sub, plWt_permE]

/-! ## The complement: the signed permutation -/

/-- The signs of the complement: `(a_p, A, B, b_p) ↦ (-b_p, -Bᵀ, Aᵀ, a_p)`. -/
def complC : YCoord 3 → ℂ
  | .ap => -1
  | .c (.A _ _) => -1
  | .c (.B _ _) => 1
  | .c .Bp => 1

/-- Each sign `complC m` has square `1`. -/
theorem complC_sq (m : YCoord 3) : complC m * complC m = 1 := by
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> simp [complC]

/-- The three vectors of the image of a point of `Yset 3`: the columns of `(1 ; -B / b_p)`, the
first one multiplied by `b_p`. They span the orthogonal complement of the span of `vY z`. -/
def vC (z : YCoord 3 → ℂ) : Fin 3 → Fin 6 → ℂ :=
  ![![z (.c .Bp), 0, 0, -z (.c (.B 0 0)), -z (.c (.B 1 0)), -z (.c (.B 2 0))],
    ![0, 1, 0, -z (.c (.B 0 1)) / z (.c .Bp), -z (.c (.B 1 1)) / z (.c .Bp),
      -z (.c (.B 2 1)) / z (.c .Bp)],
    ![0, 0, 1, -z (.c (.B 0 2)) / z (.c .Bp), -z (.c (.B 1 2)) / z (.c .Bp),
      -z (.c (.B 2 2)) / z (.c .Bp)]]

set_option maxHeartbeats 4000000 in
/-- The signed permutation of the complement sends a point `z` of `Yset 3` to `wPt (vC z)`. -/
theorem complT_wedge {z : YCoord 3 → ℂ} (hz : z ∈ Yset 3) (m : YCoord 3) :
    eps m * sT complE complC z m = wedge3 (vC z) (plSet m) := by
  obtain ⟨hb, hA, hap⟩ := hz
  rw [wedge3_plSet']
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · simp only [plT, minor3, vC, eps, sT, complC, complE, Equiv.coe_fn_mk]
    simp [cons6_five]
  · fin_cases i <;> fin_cases j <;>
    · simp only [plT, minor3, vC, eps, sT, complC, complE, Equiv.coe_fn_mk]
      simp [cons6_five]
      try field_simp
      try ring
  · simp only [sT, complC, complE, Equiv.coe_fn_mk]
    rw [hA, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;>
    · simp only [plT, minor3, vC, eps, matBY]
      simp [cons6_five]
      field_simp
      try ring
  · simp only [sT, complC, complE, Equiv.coe_fn_mk]
    rw [hap, Matrix.det_fin_three]
    simp only [plT, minor3, vC, eps, matBY]
    simp [cons6_five]
    simp only [div_eq_mul_inv, inv_pow]
    ring

/-- The decomposable vectors are stable under `z ↦ -z`. -/
theorem neg_mem_Dset {z : YCoord 3 → ℂ} (hz : z ∈ Dset) : (fun m => -z m) ∈ Dset := by
  obtain ⟨v, hv⟩ := hz
  refine ⟨fun b k => if b = 0 then -v b k else v b k, fun m => ?_⟩
  have h := hv m
  rw [wedge3_plSet'] at h ⊢
  rw [mul_neg, h]
  simp only [minor3]
  simp
  ring

/-- The signed permutation `sT complE complC` of the complement sends every point of `Yset 3` to a
decomposable vector. -/
theorem sT_compl_mem_Dset {z : YCoord 3 → ℂ} (hz : z ∈ Yset 3) : sT complE complC z ∈ Dset :=
  ⟨vC z, complT_wedge hz⟩

theorem sT_compl_symm_mem_Dset {z : YCoord 3 → ℂ} (hz : z ∈ Yset 3) :
    sT complE.symm (fun m => complC (complE.symm m)) z ∈ Dset := by
  have h : sT complE.symm (fun m => complC (complE.symm m)) z =
      fun m => -sT complE complC z m := by
    funext m
    rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> simp [sT, complC, complE]
  rw [h]
  exact neg_mem_Dset (sT_compl_mem_Dset hz)

/-! ## The complement: the weights -/

/-- The sum of the six basis vectors of `ℤ^6`. -/
def one6 : Fin 6 →₀ ℤ := ∑ k : Fin 6, Finsupp.single k 1

/-- The sum of the coordinates of an element of `ℤ^6`. -/
def sumHom : (Fin 6 →₀ ℤ) →+ ℤ where
  toFun γ := ∑ k, γ k
  map_zero' := by simp
  map_add' := by
    intro a b
    simp [Finset.sum_add_distrib]

theorem sumHom_single (k : Fin 6) : sumHom (Finsupp.single k 1) = 1 := by
  simp [sumHom, Finsupp.single_apply]

theorem sumHom_one6 : sumHom one6 = 6 := by
  rw [one6, map_sum]
  simp [sumHom_single]

theorem sumHom_plWt (m : YCoord 3) : sumHom (plWt m) = 3 := by
  rw [plWt, map_sum]
  simp [sumHom_single, plSet_card]

theorem plWt_complE (m : YCoord 3) : plWt (complE m) = one6 - plWt m := by
  unfold plWt one6
  rw [plSet_complE, eq_sub_iff_add_eq, Finset.sum_compl_add_sum]

/-- The degrees with sum of coordinates divisible by `3`. -/
def L3 : AddSubgroup (Fin 6 →₀ ℤ) := (AddSubgroup.zmultiples (3 : ℤ)).comap sumHom

theorem mem_L3 (γ : Fin 6 →₀ ℤ) : γ ∈ L3 ↔ (3 : ℤ) ∣ sumHom γ := by
  rw [L3, AddSubgroup.mem_comap, Int.mem_zmultiples_iff]

/-- The complement on the degrees: `γ ↦ (Σγ/3) · (1, …, 1) - γ` when `3` divides the sum `Σγ` of
the coordinates, and the identity otherwise. -/
def complD (γ : Fin 6 →₀ ℤ) : Fin 6 →₀ ℤ :=
  if (3 : ℤ) ∣ sumHom γ then (sumHom γ / 3) • one6 - γ else γ

theorem complD_of_mem {γ : Fin 6 →₀ ℤ} {q : ℤ} (h : sumHom γ = 3 * q) :
    complD γ = q • one6 - γ := by
  rw [complD, if_pos ⟨q, h⟩, h, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem sumHom_complD (γ : Fin 6 →₀ ℤ) : sumHom (complD γ) = sumHom γ := by
  by_cases h : (3 : ℤ) ∣ sumHom γ
  · obtain ⟨q, hq⟩ := h
    rw [complD_of_mem hq, map_sub, map_zsmul, sumHom_one6, hq, smul_eq_mul]
    ring
  · rw [complD, if_neg h]

theorem complD_involutive : Function.Involutive complD := by
  intro γ
  by_cases h : (3 : ℤ) ∣ sumHom γ
  · obtain ⟨q, hq⟩ := h
    have h2 : sumHom (complD γ) = 3 * q := by rw [sumHom_complD, hq]
    rw [complD_of_mem h2, complD_of_mem hq, sub_sub_cancel]
  · have h1 : complD γ = γ := by rw [complD, if_neg h]
    rw [h1, h1]

theorem complD_sub (γ : Fin 6 →₀ ℤ) (hγ : γ ∈ L3) (m : YCoord 3) :
    complD (γ - plWt m) = complD γ - plWt (complE m) := by
  obtain ⟨q, hq⟩ := (mem_L3 γ).1 hγ
  have h2 : sumHom (γ - plWt m) = 3 * (q - 1) := by
    rw [map_sub, sumHom_plWt, hq]
    ring
  rw [complD_of_mem h2, complD_of_mem hq, plWt_complE, sub_smul, one_smul]
  abel

/-! ## The complement: the substitution -/

/-- The substitution `x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k`. -/
def complF : MvPolynomial (Fin 6) ℚ →ₐ[ℚ] MvPolynomial (Fin 6) ℚ :=
  aeval fun k : Fin 6 => C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k

theorem third_mul : (3 : MvPolynomial (Fin 6) ℚ) * C (1 / 3 : ℚ) = 1 := by
  have : (3 : MvPolynomial (Fin 6) ℚ) = C (3 : ℚ) := (map_ofNat C 3).symm
  rw [this, ← C_mul]
  norm_num

theorem complF_sum : complF (∑ l : Fin 6, X l) = ∑ l : Fin 6, X l := by
  have h := third_mul
  simp only [complF, map_sum, aeval_X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linear_combination (2 * ∑ l : Fin 6, (X l : MvPolynomial (Fin 6) ℚ)) * h

theorem complF_complF (p : MvPolynomial (Fin 6) ℚ) : complF (complF p) = p := by
  have h : complF.comp complF = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [AlgHom.comp_apply]
    have h1 : complF (X k) = C (1 / 3 : ℚ) * (∑ l : Fin 6, X l) - X k := by simp [complF]
    rw [h1, map_sub, map_mul, complF_sum, h1, algHom_C]
    simp
  exact AlgHom.congr_fun h p

theorem complF_injective : Function.Injective complF :=
  Function.LeftInverse.injective complF_complF

theorem lin_one6 : lin one6 = ∑ l : Fin 6, (X l : MvPolynomial (Fin 6) ℚ) := by
  rw [one6]
  show Moments.linHom _ = _
  rw [map_sum]
  simp [Moments.linHom, JackPoly.lin_single_one]

theorem lin_eq_sum (γ : Fin 6 →₀ ℤ) :
    lin γ = ∑ k : Fin 6, C (γ k : ℚ) * (X k : MvPolynomial (Fin 6) ℚ) := by
  rw [lin, Finsupp.sum_fintype]
  intro k
  simp

theorem complF_lin (γ : Fin 6 →₀ ℤ) (hγ : γ ∈ L3) : complF (lin γ) = lin (complD γ) := by
  obtain ⟨q, hq⟩ := (mem_L3 γ).1 hγ
  have h3 := third_mul
  have hs : ∑ k : Fin 6, (C (γ k : ℚ) : MvPolynomial (Fin 6) ℚ) = 3 * C (q : ℚ) := by
    rw [← map_sum, ← Int.cast_sum]
    have : ∑ k : Fin 6, γ k = 3 * q := hq
    rw [this, Int.cast_mul, C_mul, Int.cast_ofNat, map_ofNat C 3]
  have hl : lin (complD γ) = C (q : ℚ) * (∑ l : Fin 6, X l) - lin γ := by
    rw [complD_of_mem hq]
    show Moments.linHom _ = _
    rw [map_sub, map_zsmul]
    show q • lin one6 - lin γ = _
    rw [lin_one6, zsmul_eq_mul]
    simp
  rw [hl, lin_eq_sum γ, map_sum]
  have h1 : ∀ k : Fin 6, complF (C (γ k : ℚ) * X k) =
      C (γ k : ℚ) * (C (1 / 3 : ℚ) * (∑ l : Fin 6, X l)) - C (γ k : ℚ) * X k := by
    intro k
    simp [complF, mul_sub]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
  linear_combination (C (q : ℚ) * ∑ l : Fin 6, (X l : MvPolynomial (Fin 6) ℚ)) * h3

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §14, Proposition 14.2,
ll. 1843--1848; the text is quoted above `s6Invariance`.

The Lean proof does not use the fixed-point sum. In TeX: let
$T(a_p, A, B, b_p) := (-b_p, -B^T, A^T, a_p)$, which sends the coordinate of $J$ to $\pm$ the
coordinate of $J^c$. For $z$ with $b_p \ne 0$, $A = \operatorname{adj}(B)/b_p$,
$a_p = -\det(B)/b_p^2$, the point $Tz$ is $\epsilon \cdot v'_0 \wedge v'_1 \wedge v'_2$ for the
columns $v'$ of $(1 ; -B/b_p)$, the first one multiplied by $b_p$ (`complT_wedge`, 20
identities); they span the orthogonal complement of the three vectors of $z$. The inverse of $T$ is
$-T$. So $T$ and $T^{-1}$ send the dense subset of $Y_3$ into the cone, and by `S6Plucker.lean`
their substitutions preserve $I(Y_3)$. The substitution of $T$ sends $z_m$ to $\pm z_{m^c}$, of
weight $w_{J(m)^c} = \mathbf{1} - w_{J(m)}$, $\mathbf{1} := (1, \dots, 1)$. A monomial of degree
$\gamma$ in the weights $w$ has $\sum_k \gamma_k = 3 \deg$, and its degree in the weights
$\mathbf{1} - w$ is $c(\gamma) := (\sum_k \gamma_k / 3) \mathbf{1} - \gamma$. So the Hilbert
function $h$ vanishes unless $3 \mid \sum_k \gamma_k$, and $h(c\gamma) = h(\gamma)$. Then
$\mathcal{K}_{c\gamma} = \mathcal{K}_\gamma$ as for $S_6$, with
$c(\gamma - w_m) = c(\gamma) - w_{m^c}$, and the moments $\sum_\gamma \mathcal{K}_\gamma \gamma^k$
are fixed by the substitution $\hat x_k \mapsto \frac13 \sum_l \hat x_l - \hat x_k$, which sends the
linear form of $\gamma$ to the linear form of $c(\gamma)$ (`mdeg_twist`). -/
/-- `ComplementInvariance` holds: the substitution `x̂_k ↦ (1/3) Σ_l x̂_l - x̂_k`, which sends every
weight `w_J` to `w_{J^c}`, fixes `classG`. -/
theorem complementInvariance : ComplementInvariance := by
  have h := mdeg_twist plWt complE (Yideal 3)
    (hilb_sHom complE complC complC_sq
      (fun f hf => sHom_mem _ _ (fun _ hz => sT_compl_mem_Dset hz) hf)
      (fun f hf => sHom_mem _ _ (fun _ hz => sT_compl_symm_mem_Dset hz) hf) plWt)
    L3 (fun m => (mem_L3 _).2 ⟨1, by rw [sumHom_plWt]; rfl⟩) complD complD_involutive.bijective
    (fun γ => by rw [mem_L3, mem_L3, sumHom_complD])
    (by rw [complD_of_mem (q := 0) (by simp)]; simp) complD_sub
    complF complF_injective complF_lin
  exact h

end

end S6

end UnionCorr
