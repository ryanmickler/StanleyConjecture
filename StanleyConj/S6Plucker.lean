import StanleyConj.S6Wedge
import StanleyConj.UnionYnFacts

/-!
# `Y_3` is the cone over `Gr(3,6)`: `YPlucker`

This file proves `YPlucker` (`S6Defs.lean`): with the signs `eps`, the zero set of `Yideal 3` is
the set of decomposable vectors `v₀ ∧ v₁ ∧ v₂` of `Λ³ℂ⁶`. It is used by `S6Symmetry.lean`. The
tools are in `S6Wedge.lean`.

**Sources.** `ktt_tangent_cones_note.tex` (`stanley/hidden_structure_2/`, version of 8 December
2026), equation (2.1), for the zeros with `b_p ≠ 0` (`zeroLocus_bp_subset`). That the Plücker
relations cut out the decomposable vectors is classical and is not cited.

* `Yset_subset_Dset`, `Dset_bp_subset`: the points of `Yset 3` are the decomposable vectors with
  `b_p ≠ 0`.
* `Dset_subset_zeroLocus`: every decomposable vector is a zero of `Yideal 3`.
* `sT e c`, `sHom e c`: a signed permutation of the coordinates, on points and on polynomials, and
  `sHom_mem`: it preserves `Yideal 3` when it sends `Yset 3` into the decomposable vectors.
* `permC σ`, `sT_perm_wPt`: the signed permutation of a permutation `σ` of `Fin 6`.
* `yPlucker`: the theorem.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace S6

noncomputable section

open Classical

/-! ## Explicit minors -/

/-- The entry at index `5` of the vector `![a, b, c, d, e, f]` is `f`. -/
theorem cons6_five {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 5 = f := rfl

/-- The `3 × 3` minor of `(v₀ v₁ v₂)` in the rows `a, b, c`. -/
def minor3 (v : Fin 3 → Fin 6 → ℂ) (a b c : Fin 6) : ℂ :=
  v 0 a * v 1 b * v 2 c - v 0 a * v 2 b * v 1 c - v 1 a * v 0 b * v 2 c + v 1 a * v 2 b * v 0 c +
    v 2 a * v 0 b * v 1 c - v 2 a * v 1 b * v 0 c

/-- The coordinate of `v₀ ∧ v₁ ∧ v₂` at `plSet m` is the minor of `(v₀ v₁ v₂)` in the rows
`plT m 0 < plT m 1 < plT m 2`, written out as six products. -/
theorem wedge3_plSet' (v : Fin 3 → Fin 6 → ℂ) (m : YCoord 3) :
    wedge3 v (plSet m) = minor3 v (plT m 0) (plT m 1) (plT m 2) := by
  rw [wedge3_plSet]
  exact Matrix.det_fin_three _

/-! ## `Yset 3` and the decomposable vectors with `b_p ≠ 0` -/

/-- The three vectors of `ℂ⁶` of a point with `b_p ≠ 0`: the columns of `(Bᵀ / b_p ; 1)`, the
first one multiplied by `b_p`. -/
def vY (z : YCoord 3 → ℂ) : Fin 3 → Fin 6 → ℂ :=
  ![![z (.c (.B 0 0)), z (.c (.B 0 1)), z (.c (.B 0 2)), z (.c .Bp), 0, 0],
    ![z (.c (.B 1 0)) / z (.c .Bp), z (.c (.B 1 1)) / z (.c .Bp), z (.c (.B 1 2)) / z (.c .Bp),
      0, 1, 0],
    ![z (.c (.B 2 0)) / z (.c .Bp), z (.c (.B 2 1)) / z (.c .Bp), z (.c (.B 2 2)) / z (.c .Bp),
      0, 0, 1]]

set_option maxHeartbeats 4000000 in
/-- A point of `Yset 3` is `wPt (vY z)`. -/
theorem Yset_wedge {z : YCoord 3 → ℂ} (hz : z ∈ Yset 3) (m : YCoord 3) :
    eps m * z m = wedge3 (vY z) (plSet m) := by
  obtain ⟨hb, hA, hap⟩ := hz
  rw [wedge3_plSet']
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  · rw [hap, Matrix.det_fin_three]
    simp only [plT, minor3, vY, eps, matBY]
    simp [cons6_five]
    field_simp
    ring
  · rw [hA, Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;>
    · simp only [plT, minor3, vY, eps, matBY]
      simp [cons6_five]
      field_simp
      try ring
  · fin_cases i <;> fin_cases j <;>
    · simp only [plT, minor3, vY, eps]
      simp [cons6_five]
      try field_simp
  · simp only [plT, minor3, vY, eps]
    simp [cons6_five]

/-- Every point of `Yset 3` (the points with `b_p ≠ 0`, `A = adj(B)/b_p`, `a_p = -det(B)/b_p²`) is
a decomposable vector in the coordinates `eps m · z m`. -/
theorem Yset_subset_Dset : Yset 3 ⊆ Dset := fun z hz => ⟨vY z, Yset_wedge hz⟩

set_option maxHeartbeats 4000000 in
/-- `b_p A = adj(B)` at a decomposable vector. -/
theorem wPt_adj (v : Fin 3 → Fin 6 → ℂ) (i j : Fin 3) :
    wPt v (.c .Bp) * wPt v (.c (.A i j)) = (matBY (wPt v)).adjugate i j := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;>
  · simp only [wPt, wedge3_plSet', plT, minor3, eps, matBY]
    simp
    ring

set_option maxHeartbeats 4000000 in
/-- The entry `(0, 0)` of `AB = -a_p b_p` at a decomposable vector. -/
theorem wPt_AB (v : Fin 3 → Fin 6 → ℂ) :
    ∑ k, wPt v (.c (.A 0 k)) * wPt v (.c (.B k 0)) = -wPt v .ap * wPt v (.c .Bp) := by
  rw [Fin.sum_univ_three]
  simp only [wPt, wedge3_plSet', plT, minor3, eps, matBY]
  simp
  ring

/-- A decomposable vector with `b_p ≠ 0` is a point of `Yset 3`. -/
theorem Dset_bp_subset {z : YCoord 3 → ℂ} (hz : z ∈ Dset) (hb : z (.c .Bp) ≠ 0) : z ∈ Yset 3 := by
  obtain ⟨v, rfl⟩ := (mem_Dset_iff z).1 hz
  refine ⟨hb, fun i j => ?_, ?_⟩
  · rw [eq_div_iff hb, mul_comm]
    exact wPt_adj v i j
  · have h := congrFun (congrFun (Matrix.adjugate_mul (matBY (wPt v))) 0) 0
    rw [Matrix.mul_apply] at h
    simp only [Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul, mul_one] at h
    have h2 : ∑ k, (matBY (wPt v)).adjugate 0 k * matBY (wPt v) k 0 =
        wPt v (.c .Bp) * ∑ k, wPt v (.c (.A 0 k)) * wPt v (.c (.B k 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← wPt_adj v 0 k]
      simp only [matBY]
      ring
    rw [h2, wPt_AB] at h
    rw [← h]
    field_simp

/-! ## Every decomposable vector is a zero of `Yideal 3` -/

/-- The coordinate `m` of `wPt v` as a polynomial in the entries of `v`. -/
def wGen (m : YCoord 3) : MvPolynomial (Fin 3 × Fin 6) ℂ :=
  C (eps m) * Matrix.det (fun (a b : Fin 3) => (X (b, plT m a) : MvPolynomial (Fin 3 × Fin 6) ℂ))

theorem eval_wGen (x : Fin 3 × Fin 6 → ℂ) (m : YCoord 3) :
    eval x (wGen m) = wPt (fun b k => x (b, k)) m := by
  rw [wGen, wPt, wedge3_plSet, map_mul, eval_C]
  congr 1
  refine (RingHom.map_det _ _).trans ?_
  congr 1
  ext a b
  show eval x (X (b, plT m a)) = x (b, plT m a)
  simp

theorem eval_aeval_wGen (x : Fin 3 × Fin 6 → ℂ) (f : MvPolynomial (YCoord 3) ℂ) :
    eval x (aeval wGen f) = eval (wPt (fun b k => x (b, k))) f := by
  have h : (eval x).comp (aeval wGen : MvPolynomial (YCoord 3) ℂ →ₐ[ℂ] _).toRingHom =
      eval (wPt (fun b k => x (b, k))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro m
      simp [eval_wGen]
  exact RingHom.congr_fun h f

theorem wGen_bp_ne_zero : wGen (.c .Bp) ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := (mem_Dset_iff _).1 (Yset_subset_Dset (StairTC.YnFacts.yOne_mem (n := 3)))
  have h1 := eval_wGen (fun p => v p.1 p.2) (.c .Bp)
  rw [h, map_zero] at h1
  have h2 : StairTC.YnFacts.yOne 3 (.c .Bp) = 0 := by
    rw [hv]
    exact h1.symm
  exact (StairTC.YnFacts.yOne_mem (n := 3)).1 h2

/-- A polynomial that vanishes on `Yset 3` vanishes at every decomposable vector: its composition
`F` with `v ↦ wPt v` satisfies `F · b_p = 0` at every `v`, so `F · b_p = 0` and `F = 0`. -/
theorem Dset_subset_zeroLocus : Dset ⊆ zeroLocus ℂ (Yideal 3) := by
  intro z hz
  obtain ⟨v, rfl⟩ := (mem_Dset_iff z).1 hz
  rw [mem_zeroLocus_iff]
  intro f hf
  have hF : aeval wGen f * wGen (.c .Bp) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero, eval_aeval_wGen, eval_wGen]
    by_cases hb : wPt (fun b k => x (b, k)) (.c .Bp) = 0
    · rw [hb, mul_zero]
    · rw [(KTT.mem_Yideal_iff f).1 hf _
        (Dset_bp_subset ((mem_Dset_iff _).2 ⟨_, rfl⟩) hb), zero_mul]
  have hF0 : aeval wGen f = 0 := (mul_eq_zero.1 hF).resolve_right wGen_bp_ne_zero
  have h := eval_aeval_wGen (fun p => v p.1 p.2) f
  rw [hF0, map_zero] at h
  exact h.symm

/-! ## Signed permutations of the coordinates -/

/-- The permutation `e` of the coordinates with the scalars `c`, on points:
`(sT e c z)_m = c_m z_{e m}`. -/
def sT (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) (z : YCoord 3 → ℂ) : YCoord 3 → ℂ :=
  fun m => c m * z (e m)

/-- The permutation `e` of the coordinates with the scalars `c`, on polynomials: the substitution
`X m ↦ c_m X (e m)`. -/
def sHom (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) :
    MvPolynomial (YCoord 3) ℂ →ₐ[ℂ] MvPolynomial (YCoord 3) ℂ :=
  aeval fun m => C (c m) * X (e m)

/-- `sHom e c` sends the variable `X m` to `c_m X (e m)`. -/
theorem sHom_X (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) (m : YCoord 3) :
    sHom e c (X m) = C (c m) * X (e m) := by
  simp [sHom]

theorem eval_sHom (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) (z : YCoord 3 → ℂ)
    (f : MvPolynomial (YCoord 3) ℂ) : eval z (sHom e c f) = eval (sT e c z) f := by
  have h : (eval z).comp (sHom e c).toRingHom = eval (sT e c z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro m
      simp [sHom_X, sT]
  exact RingHom.congr_fun h f

/-- A signed permutation that sends `Yset 3` into the decomposable vectors preserves `Yideal 3`. -/
theorem sHom_mem (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ)
    (h : ∀ z ∈ Yset 3, sT e c z ∈ Dset) {f : MvPolynomial (YCoord 3) ℂ} (hf : f ∈ Yideal 3) :
    sHom e c f ∈ Yideal 3 := by
  rw [KTT.mem_Yideal_iff]
  intro z hz
  rw [eval_sHom]
  exact mem_zeroLocus_iff.1 (Dset_subset_zeroLocus (h z hz)) f hf

/-- A signed permutation that preserves `Yideal 3` preserves its zero set. -/
theorem sT_mem_zeroLocus (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ)
    (h : ∀ f ∈ Yideal 3, sHom e c f ∈ Yideal 3) {z : YCoord 3 → ℂ}
    (hz : z ∈ zeroLocus ℂ (Yideal 3)) : sT e c z ∈ zeroLocus ℂ (Yideal 3) := by
  rw [mem_zeroLocus_iff]
  intro f hf
  rw [aeval_eq_eval, ← eval_sHom]
  exact mem_zeroLocus_iff.1 hz _ (h f hf)

/-- The inverse signed permutation, for signs of square `1`. -/
theorem sT_symm (e : YCoord 3 ≃ YCoord 3) (c : YCoord 3 → ℂ) (hc : ∀ m, c m * c m = 1)
    (z : YCoord 3 → ℂ) : sT e c (sT e.symm (fun m => c (e.symm m)) z) = z := by
  funext m
  simp only [sT, Equiv.symm_apply_apply]
  rw [← mul_assoc, hc, one_mul]

/-! ## The signed permutation of a permutation of `Fin 6` -/

/-- The signs of the permutation `σ` in the coordinates `z_m`. -/
def permC (σ : Equiv.Perm (Fin 6)) (m : YCoord 3) : ℂ :=
  eps m * permSign σ (plSet m) * eps (permE σ m)

/-- Each sign `permC σ m` has square `1`. -/
theorem permC_sq (σ : Equiv.Perm (Fin 6)) (m : YCoord 3) : permC σ m * permC σ m = 1 := by
  have h1 := eps_sq m
  have h2 := eps_sq (permE σ m)
  have h3 := permSign_sq σ (plSet m)
  rw [permC]
  linear_combination (eps (permE σ m) * eps (permE σ m) * (permSign σ (plSet m) *
    permSign σ (plSet m))) * h1 + (permSign σ (plSet m) * permSign σ (plSet m)) * h2 + h3

/-- The signed permutation of `σ` sends the vector of `v` to the vector of `v ∘ σ`. -/
theorem sT_perm_wPt (σ : Equiv.Perm (Fin 6)) (v : Fin 3 → Fin 6 → ℂ) :
    sT (permE σ) (permC σ) (wPt v) = wPt fun b k => v b (σ k) := by
  funext m
  have h2 := eps_sq (permE σ m)
  simp only [sT, wPt, permC, wedge3_comp_perm, plSet_permE]
  linear_combination (eps m * permSign σ (plSet m) *
    wedge3 v (Finset.map (Equiv.toEmbedding σ) (plSet m))) * h2

/-- The inverse signed permutation sends the vector of `v` to the vector of `v ∘ σ⁻¹`. -/
theorem sT_perm_symm_wPt (σ : Equiv.Perm (Fin 6)) (v : Fin 3 → Fin 6 → ℂ) :
    sT (permE σ).symm (fun m => permC σ ((permE σ).symm m)) (wPt v) =
      wPt fun b k => v b (σ.symm k) := by
  funext m'
  obtain ⟨m, rfl⟩ := (permE σ).surjective m'
  have h1 := eps_sq m
  have h3 := permSign_sq σ (plSet m)
  have hw := wedge3_comp_perm σ (plSet m) (fun b k => v b (σ.symm k))
  simp only [Equiv.symm_apply_apply] at hw
  simp only [sT, wPt, permC, Equiv.symm_apply_apply, plSet_permE]
  rw [hw]
  linear_combination (permSign σ (plSet m) * permSign σ (plSet m) * eps (permE σ m) *
    wedge3 (fun b k => v b (σ.symm k)) (Finset.map (Equiv.toEmbedding σ) (plSet m))) * h1 +
    (eps (permE σ m) *
    wedge3 (fun b k => v b (σ.symm k)) (Finset.map (Equiv.toEmbedding σ) (plSet m))) * h3

theorem sT_perm_mem_Dset (σ : Equiv.Perm (Fin 6)) {z : YCoord 3 → ℂ} (hz : z ∈ Dset) :
    sT (permE σ) (permC σ) z ∈ Dset := by
  obtain ⟨v, rfl⟩ := (mem_Dset_iff z).1 hz
  exact (mem_Dset_iff _).2 ⟨_, sT_perm_wPt σ v⟩

theorem sT_perm_symm_mem_Dset (σ : Equiv.Perm (Fin 6)) {z : YCoord 3 → ℂ} (hz : z ∈ Dset) :
    sT (permE σ).symm (fun m => permC σ ((permE σ).symm m)) z ∈ Dset := by
  obtain ⟨v, rfl⟩ := (mem_Dset_iff z).1 hz
  exact (mem_Dset_iff _).2 ⟨_, sT_perm_symm_wPt σ v⟩

/-- The signed permutation of `σ` preserves `Yideal 3`. -/
theorem sHom_perm_mem (σ : Equiv.Perm (Fin 6)) {f : MvPolynomial (YCoord 3) ℂ}
    (hf : f ∈ Yideal 3) : sHom (permE σ) (permC σ) f ∈ Yideal 3 :=
  sHom_mem _ _ (fun _ hz => sT_perm_mem_Dset σ (Yset_subset_Dset hz)) hf

/-- The inverse of the signed permutation of `σ` preserves `Yideal 3`. -/
theorem sHom_perm_symm_mem (σ : Equiv.Perm (Fin 6)) {f : MvPolynomial (YCoord 3) ℂ}
    (hf : f ∈ Yideal 3) :
    sHom (permE σ).symm (fun m => permC σ ((permE σ).symm m)) f ∈ Yideal 3 :=
  sHom_mem _ _ (fun _ hz => sT_perm_symm_mem_Dset σ (Yset_subset_Dset hz)) hf

/-! ## The zero set is contained in the decomposable vectors -/

/-- Two subsets of `Fin 6` with the same number of elements differ by a permutation. -/
theorem exists_perm_map (J K : Finset (Fin 6)) (h : J.card = K.card) :
    ∃ σ : Equiv.Perm (Fin 6), J.map σ.toEmbedding = K := by
  let e : {x // x ∈ J} ≃ {x // x ∈ K} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  ext k
  rw [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact e.extendSubtype_mem a ha
  · intro hk
    refine ⟨e.extendSubtype.symm k, ?_, by simp⟩
    by_contra ha
    have := e.extendSubtype_not_mem _ ha
    rw [Equiv.apply_symm_apply] at this
    exact this hk

/-- A zero of `Yideal 3` with `b_p ≠ 0` is a point of `Yset 3`, by the equations (2.1) of
`ktt_tangent_cones_note.tex` (version of 8 December 2026), formalized as `KTT.yMem21`. -/
theorem zeroLocus_bp_subset {z : YCoord 3 → ℂ} (hz : z ∈ zeroLocus ℂ (Yideal 3))
    (hb : z (.c .Bp) ≠ 0) : z ∈ Yset 3 := by
  obtain ⟨h1, -, -, h4⟩ := KTT.yMem21 3
  rw [mem_zeroLocus_iff] at hz
  refine ⟨hb, fun i j => ?_, ?_⟩
  · have h := hz _ (h1 i j)
    rw [aeval_eq_eval, map_sub, map_mul, KTT.eval_bpV, KTT.eval_Ab, KTT.eval_adj_Bb,
      sub_eq_zero] at h
    rw [eq_div_iff hb, mul_comm]
    exact h
  · have h := hz _ h4
    rw [aeval_eq_eval, map_add, map_mul, map_pow, KTT.eval_det_Bb, KTT.eval_apV,
      KTT.eval_bpV] at h
    field_simp
    linear_combination h

theorem zero_mem_Dset : (fun _ => 0 : YCoord 3 → ℂ) ∈ Dset := by
  refine ⟨fun _ _ => 0, fun m => ?_⟩
  rw [wedge3_plSet', minor3]
  simp

theorem zeroLocus_subset_Dset : zeroLocus ℂ (Yideal 3) ⊆ Dset := by
  intro z hz
  by_cases h0 : ∀ m, z m = 0
  · have : z = fun _ => 0 := funext h0
    rw [this]
    exact zero_mem_Dset
  · push_neg at h0
    obtain ⟨m₀, hm₀⟩ := h0
    obtain ⟨σ, hσ⟩ := exists_perm_map (plSet m₀) (plSet (.c .Bp))
      (by rw [plSet_card, plSet_card])
    have he : permE σ m₀ = .c .Bp := by
      apply plSet_injective
      rw [plSet_permE, hσ]
    have hc : permC σ m₀ ≠ 0 := by
      intro h
      have := permC_sq σ m₀
      rw [h, mul_zero] at this
      exact zero_ne_one this
    have hz' := sT_mem_zeroLocus _ _ (fun f hf => sHom_perm_symm_mem σ hf) hz
    have hb : sT (permE σ).symm (fun m => permC σ ((permE σ).symm m)) z (.c .Bp) ≠ 0 := by
      have : (permE σ).symm (.c .Bp) = m₀ := by rw [← he, Equiv.symm_apply_apply]
      simp only [sT, this]
      exact mul_ne_zero hc hm₀
    have hD := sT_perm_mem_Dset σ (Yset_subset_Dset (zeroLocus_bp_subset hz' hb))
    rwa [sT_symm _ _ (permC_sq σ)] at hD

/-! ## The theorem -/

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §10.7, ll. 1241--1249, states
the fact with the one-line reason and no proof:

Y is the affine cone over the Grassmannian Gr(3,6) in its Plücker embedding in Λ³ℂ⁶: for
ℂ⁶ = ℂ³ ⊕ ℂ³, the 20 Plücker coordinates of the graph of a 3 × 3 matrix Φ are 1, the entries of Φ,
the 2 × 2 minors of Φ and det Φ, and (p, A, B, q) = λ (1, Φ, adj Φ, det Φ) satisfies the equations
of Y.

The Lean proof, in TeX. Let $\epsilon(a_p) = -1$, $\epsilon(A_{ij}) = (-1)^i$,
$\epsilon(B_{ji}) = (-1)^j$, $\epsilon(b_p) = 1$, let $D$ be the set of the $z$ with
$\epsilon_m z_m = (v_0 \wedge v_1 \wedge v_2)_{J(m)}$ for some $v_0, v_1, v_2 \in \mathbb{C}^6$,
and let $Y^\circ$ be the set of the points with $b_p \ne 0$, $A = \operatorname{adj}(B)/b_p$,
$a_p = -\det(B)/b_p^2$, so that $I(Y_3)$ is the ideal of $Y^\circ$ and $Z$ its zero set.

(1) $Y^\circ = D \cap \{b_p \ne 0\}$. For $z \in Y^\circ$ the vectors are the columns of
$(B^T/b_p ; 1)$, the first one multiplied by $b_p$ (`Yset_wedge`, 20 identities). Conversely, at
every decomposable vector $b_p A = \operatorname{adj}(B)$ and $\sum_k A_{0k} B_{k0} = -a_p b_p$,
identities of polynomials in the 18 entries of $v$ (`wPt_adj`, `wPt_AB`), and with
$\operatorname{adj}(B) B = \det B$ these give $a_p b_p^2 = -\det B$.

(2) $D \subseteq Z$. For $f \in I(Y_3)$ let $F(v) := f(\epsilon \cdot v_0 \wedge v_1 \wedge v_2)$, a
polynomial in the 18 entries of $v$. By (1), $F \cdot b_p$ vanishes at every $v$, so $F \cdot b_p = 0$
as a polynomial, and $b_p \ne 0$, so $F = 0$.

(3) For $\sigma \in S_6$, $(v_0 \circ \sigma) \wedge (v_1 \circ \sigma) \wedge (v_2 \circ \sigma)$
has the coordinate $\pm (v_0 \wedge v_1 \wedge v_2)_{\sigma J}$ at $J$, with a sign that depends on
$\sigma$ and $J$ only (`wedge3_perm`). So a signed permutation $T_\sigma$ of the 20 coordinates and
its inverse preserve $D$. By (1) and (2) they send $Y^\circ$ into $Z$, so their substitutions
preserve $I(Y_3)$, and $T_\sigma$, $T_\sigma^{-1}$ preserve $Z$.

(4) $Z \subseteq D$. Let $z \in Z$. If $z = 0$ then $z \in D$. Otherwise $z_m \ne 0$ for some $m$;
choose $\sigma$ with $\sigma J(m) = \{3,4,5\}$. Then $z' := T_\sigma^{-1} z \in Z$ has $b_p \ne 0$.
By (2.1) of the KTT note (`KTT.yMem21`), $z' \in Y^\circ \subseteq D$, and $z = T_\sigma z' \in D$.

This departs from the notes in that it uses neither the irreducibility nor the dimension of the two
cones, and not that $D$ is closed: step (4) replaces the closedness by the transitivity of $S_6$ on
the 20 coordinates. -/
/-- `YPlucker` holds: with the signs `eps`, a point `z` of `V'_3 ⊕ ℂ` is a zero of `Yideal 3` if
and only if `(eps m · z m)` is a decomposable vector `v₀ ∧ v₁ ∧ v₂` at the 3-subsets `plSet m`. -/
theorem yPlucker : YPlucker :=
  ⟨eps, eps_or, fun _ => ⟨fun hz => zeroLocus_subset_Dset hz, fun hz => Dset_subset_zeroLocus hz⟩⟩

end

end S6

end UnionCorr
