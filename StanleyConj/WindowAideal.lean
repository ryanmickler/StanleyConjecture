import StanleyConj.WindowDefs

/-!
# The ideal of 𝒜_n near a_T: reindexing, and stability under the torus.

This file proves `AidealReindex` and `AidealHomogeneous` (`WindowDefs.lean`): the ideal of the
variety `𝒜_n` of commuting matrices near the point `a_T` depends on `T` only through the matrices
`X_T`, `Y_T` and `ν`, and it is homogeneous for the torus `𝕋` and the one-parameter groups `ρ` of
diagonal matrices that commute with `X_T`, `Y_T`. `WindowCor.lean` uses both.

**Sources.** `stanley/hidden_structure_2/window_germ_note.tex` (ours, note of 8 December 2026),
§1, Cor. 1.5 (iv) and Remark 1.7.

The proofs:

* `aidealReindex`. The matrices of the reindexed point are `P (matAt z d) Q` with the permutation
  matrices `P`, `Q` of `e`, and `P Q = 1`, `Q P = 1`. Commuting, cyclicity and the ideal of the pair
  are unchanged, and the chart part of the point is unchanged, so reindexing maps `Aset` into
  `Aset`; the same holds for `e.symm`, and `eval_rename` gives the equality of the ideals.
* `aidealHomogeneous`. For `τ` in the torus `Option TBasis → ℂˣ`, scaling each coordinate by the
  character of its weight `wAg g` maps `Aset` into `Aset`: the matrices at the scaled point are
  `t_d D⁻¹ (matAt z d) D` and `t_d E⁻¹ (mulMat z d) E` for diagonal matrices `D`, `E`, by
  `IsZChar` and `cellWt (step d c) = dirWt d + cellWt c`, and the ideal of such a pair is the
  ideal of the original pair under `x ↦ t_x x`, `y ↦ t_y y`. Then `f(τ · z) = Σ_γ f_γ(z) χ_γ(τ)`,
  and the linear independence of the characters `χ_γ` (Dedekind) gives `f_γ(z) = 0`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace Window

namespace AidealAux

section Characters

variable {G : Type*}

/-- The character of the torus `G → ℂˣ` with the weight `γ`, the product of the `τ o ^ γ o`. -/
def chiU (γ : G →₀ ℤ) (τ : G → ℂˣ) : ℂˣ := γ.prod fun o k => τ o ^ k

/-- The character of the weight zero is trivial. -/
theorem chiU_zero (τ : G → ℂˣ) : chiU 0 τ = 1 := Finsupp.prod_zero_index

/-- The character of a sum of weights is the product of the characters. -/
theorem chiU_add (γ γ' : G →₀ ℤ) (τ : G → ℂˣ) : chiU (γ + γ') τ = chiU γ τ * chiU γ' τ := by
  classical
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

/-- The character of a difference of weights is the quotient of the characters. -/
theorem chiU_sub (γ γ' : G →₀ ℤ) (τ : G → ℂˣ) :
    chiU (γ - γ') τ = chiU γ τ * (chiU γ' τ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← chiU_add, sub_add_cancel]

/-- A character is multiplicative on the torus. -/
theorem chiU_mul (γ : G →₀ ℤ) (τ τ' : G → ℂˣ) : chiU γ (τ * τ') = chiU γ τ * chiU γ τ' := by
  unfold chiU
  simp only [Pi.mul_apply, mul_zpow]
  exact Finsupp.prod_mul

/-- A character is one at the identity of the torus. -/
theorem chiU_one (γ : G →₀ ℤ) : chiU γ (1 : G → ℂˣ) = 1 := by
  unfold chiU
  simp only [Pi.one_apply, one_zpow]
  exact Finset.prod_const_one

/-- At the point with coordinate `u` at `o` and one elsewhere, the character is `u ^ γ o`. -/
theorem chiU_mulSingle [DecidableEq G] (γ : G →₀ ℤ) (o : G) (u : ℂˣ) :
    chiU γ (Pi.mulSingle o u) = u ^ γ o := by
  unfold chiU
  rw [Finsupp.prod_eq_single o]
  · simp
  · intro b _ hb
    simp [Pi.mulSingle_eq_of_ne hb]
  · intro _
    simp

/-- The character of the weight `γ`, as a monoid map from the torus to `ℂ`. -/
def chiHom (γ : G →₀ ℤ) : (G → ℂˣ) →* ℂ where
  toFun τ := chiU γ τ
  map_one' := by
    show (chiU γ 1 : ℂ) = 1
    rw [chiU_one, Units.val_one]
  map_mul' τ τ' := by
    show (chiU γ (τ * τ') : ℂ) = chiU γ τ * chiU γ τ'
    rw [chiU_mul, Units.val_mul]

/-- Distinct weights `γ ≠ γ'` in `G →₀ ℤ` give distinct characters `chiHom γ ≠ chiHom γ'` of the
torus `G → ℂˣ`. -/
theorem chiHom_injective : Function.Injective (chiHom : (G →₀ ℤ) → (G → ℂˣ) →* ℂ) := by
  classical
  intro γ γ' h
  ext o
  have h2 := congrArg
    (fun φ : (G → ℂˣ) →* ℂ => ‖φ (Pi.mulSingle o (Units.mk0 2 two_ne_zero))‖) h
  simp only [chiHom, MonoidHom.coe_mk, OneHom.coe_mk, chiU_mulSingle, Units.val_zpow_eq_zpow_val,
    Units.val_mk0, norm_zpow] at h2
  have h22 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h22] at h2
  exact zpow_right_injective₀ two_pos (by norm_num) h2

/-- The values of the characters at a fixed point `τ` of the torus, as a monoid map on the
weights (written multiplicatively). -/
def chiMul (τ : G → ℂˣ) : Multiplicative (G →₀ ℤ) →* ℂ where
  toFun γ := chiU (Multiplicative.toAdd γ) τ
  map_one' := by
    show (chiU 0 τ : ℂ) = 1
    rw [chiU_zero, Units.val_one]
  map_mul' a b := by
    show (chiU (Multiplicative.toAdd a + Multiplicative.toAdd b) τ : ℂ) = _
    rw [chiU_add, Units.val_mul]

end Characters

section Vanishing

variable {σ G : Type*}

/-- The point `τ · z`: each coordinate of `z` times the character of its weight at `τ`. -/
def torusAct (w : σ → G →₀ ℤ) (τ : G → ℂˣ) (z : σ → ℂ) : σ → ℂ :=
  fun v => (chiU (w v) τ : ℂ) * z v

/-- `f(τ · z)` is the sum over `γ` of `f_γ(z)` times the character of `γ` at `τ`. -/
theorem eval_torusAct (w : σ → G →₀ ℤ) (τ : G → ℂˣ) (z : σ → ℂ) (f : MvPolynomial σ ℂ) :
    eval (torusAct w τ z) f =
      Finsupp.sum (PLem.coact (aeval z) w f).coeff fun γ c => c * (chiU γ τ : ℂ) := by
  have h : (eval (torusAct w τ z)) =
      (AddMonoidAlgebra.lift ℂ ℂ (G →₀ ℤ) (chiMul τ)).toRingHom.comp
        (PLem.coact (aeval z) w) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [PLem.coact, chiMul, chiU_zero]
    · intro v
      simp [PLem.coact, chiMul, torusAct, mul_comm]
  rw [h, RingHom.comp_apply]
  erw [AddMonoidAlgebra.lift_apply]
  rfl

/-- The vanishing ideal of a set stable under the torus with the weights `w` is homogeneous. -/
theorem vanishingIdeal_isHomogeneous [DecidableEq G] (w : σ → G →₀ ℤ) (S : Set (σ → ℂ))
    (hS : ∀ τ : G → ℂˣ, ∀ z ∈ S, torusAct w τ z ∈ S) :
    IsHomogeneousIdeal w (vanishingIdeal ℂ S) := by
  intro f hf γ
  rw [mem_vanishingIdeal_iff] at hf ⊢
  intro z hz
  have hli : LinearIndependent ℂ
      (fun γ : G →₀ ℤ => ((chiHom γ : (G → ℂˣ) →* ℂ) : (G → ℂˣ) → ℂ)) :=
    (linearIndependent_monoidHom (G → ℂˣ) ℂ).comp chiHom chiHom_injective
  have h0 : Finsupp.linearCombination ℂ
      (fun γ : G →₀ ℤ => ((chiHom γ : (G → ℂˣ) →* ℂ) : (G → ℂˣ) → ℂ))
      (PLem.coact (aeval z) w f).coeff = 0 := by
    funext τ
    rw [Finsupp.linearCombination_apply, Pi.zero_apply, ← hf _ (hS τ z hz), aeval_eq_eval,
      eval_torusAct]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hF := linearIndependent_iff.mp hli _ h0
  have := congrArg (fun F : (G →₀ ℤ) →₀ ℂ => F γ) hF
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  rw [PLem.coact_apply] at this
  exact this

end Vanishing

section Plane

/-- The substitution `x ↦ u₀ x`, `y ↦ u₁ y` of the plane ring. -/
def scaleP (u : Fin 2 → ℂ) : Plane →ₐ[ℂ] Plane := aeval fun i => C (u i) * X i

/-- The substitution multiplies the coefficient of `x^a y^b` by `u₀^a u₁^b`. -/
theorem scaleP_monomial (u : Fin 2 → ℂ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    scaleP u (monomial d c) = monomial d (c * u 0 ^ d 0 * u 1 ^ d 1) := by
  rw [scaleP, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [mul_pow, map_mul, map_pow, algebraMap_eq]
  ring

/-- The substitutions by `u` and by `v` are inverse to each other when each `u i v i` is one. -/
theorem scaleP_scaleP (u v : Fin 2 → ℂ) (h : ∀ i, u i * v i = 1) (f : Plane) :
    scaleP u (scaleP v f) = f := by
  have : (scaleP u).comp (scaleP v) = AlgHom.id ℂ Plane := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [scaleP, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc, ← map_mul, mul_comm (v i), h i, map_one, one_mul]
  exact congrArg (fun φ : Plane →ₐ[ℂ] Plane => φ f) this

/-- The substitution by `u` with every `u i` equal to one is the identity. -/
theorem scaleP_eq_self (u : Fin 2 → ℂ) (h : ∀ i, u i = 1) (f : Plane) : scaleP u f = f := by
  have : scaleP u = AlgHom.id ℂ Plane := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [scaleP, h i]
  rw [this, AlgHom.id_apply]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `evalPair` is additive in the polynomial. -/
theorem evalPair_add (A B : Matrix n n ℂ) (f g : Plane) :
    evalPair A B (f + g) = evalPair A B f + evalPair A B g := by
  unfold evalPair
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

/-- The value of `evalPair` at a monomial. -/
theorem evalPair_monomial (A B : Matrix n n ℂ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    evalPair A B (monomial d c) = c • (A ^ d 0 * B ^ d 1) := by
  unfold evalPair
  exact sum_monomial_eq (zero_smul _ _)

/-- The value of `evalPair` after the substitution `x ↦ u₀ x`, `y ↦ u₁ y`, term by term. -/
theorem evalPair_scaleP (A B : Matrix n n ℂ) (u : Fin 2 → ℂ) (f : Plane) :
    evalPair A B (scaleP u f) =
      (AddMonoidAlgebra.coeff f).sum fun d a =>
        (a * u 0 ^ d 0 * u 1 ^ d 1) • (A ^ d 0 * B ^ d 1) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [scaleP_monomial, evalPair_monomial, sum_monomial_eq]
    simp
  | add p q hp hq =>
    rw [map_add, evalPair_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro d; simp
    · intro d a b; simp [add_mul, add_smul]

end Plane

section Conj

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {P : Matrix m n ℂ} {Q : Matrix n m ℂ}

omit [DecidableEq m] in
/-- The product of the conjugates of `A` and `B` is the conjugate of `A B` when `Q P = 1`. -/
theorem conj_mul (hQP : Q * P = 1) (A B : Matrix n n ℂ) :
    (P * A * Q) * (P * B * Q) = P * (A * B) * Q := by
  calc P * A * Q * (P * B * Q) = P * A * (Q * P) * B * Q := by simp only [Matrix.mul_assoc]
  _ = P * (A * B) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The `k`-th power of `t P A Q` is `t^k P A^k Q`. -/
theorem conj_pow (hPQ : P * Q = 1) (hQP : Q * P = 1) (t : ℂ) (A : Matrix n n ℂ) (k : ℕ) :
    (t • (P * A * Q)) ^ k = t ^ k • (P * A ^ k * Q) := by
  induction k with
  | zero => simp [hPQ]
  | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, conj_mul hQP, ← pow_succ, ← pow_succ]

/-- The monomial `X^a Y^b` in the conjugated pair is `t₁^a t₂^b P A^a B^b Q`. -/
theorem conj_mono (hPQ : P * Q = 1) (hQP : Q * P = 1) (t1 t2 : ℂ) (A B : Matrix n n ℂ)
    (a b : ℕ) : (t1 • (P * A * Q)) ^ a * (t2 • (P * B * Q)) ^ b =
      (t1 ^ a * t2 ^ b) • (P * (A ^ a * B ^ b) * Q) := by
  rw [conj_pow hPQ hQP, conj_pow hPQ hQP, smul_mul_smul_comm, conj_mul hQP]

omit [DecidableEq m] in
/-- The scaled conjugates of two commuting matrices commute. -/
theorem conj_comm (hQP : Q * P = 1) (t1 t2 : ℂ) {A B : Matrix n n ℂ} (h : A * B = B * A) :
    (t1 • (P * A * Q)) * (t2 • (P * B * Q)) = (t2 • (P * B * Q)) * (t1 • (P * A * Q)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, conj_mul hQP, conj_mul hQP, h, mul_comm t1]

/-- The scaled conjugate of a cyclic pair, with nonzero scalars, is a cyclic pair. -/
theorem conj_cyclic (hPQ : P * Q = 1) (hQP : Q * P = 1) {t1 t2 : ℂ} (ht1 : t1 ≠ 0)
    (ht2 : t2 ≠ 0) {A B : Matrix n n ℂ} (h : IsCyclicPair A B) :
    IsCyclicPair (t1 • (P * A * Q)) (t2 • (P * B * Q)) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨P.mulVec v, ?_⟩
  have hgen : ∀ p : ℕ × ℕ, P.mulVec ((A ^ p.1 * B ^ p.2).mulVec v) =
      (t1 ^ p.1 * t2 ^ p.2)⁻¹ •
        ((t1 • (P * A * Q)) ^ p.1 * (t2 • (P * B * Q)) ^ p.2).mulVec (P.mulVec v) := by
    intro p
    rw [conj_mono hPQ hQP, Matrix.smul_mulVec, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ ht1) (pow_ne_zero _ ht2)), one_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ Q P, hQP, Matrix.mul_one]
  rw [eq_top_iff]
  intro w _
  have hw : w = P.mulVec (Q.mulVec w) := by
    rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  have hQw : Q.mulVec w ∈
      Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (A ^ p.1 * B ^ p.2).mulVec v) := by
    rw [hv]; exact Submodule.mem_top
  have hmap : Submodule.map (Matrix.mulVecLin P)
      (Submodule.span ℂ (Set.range fun p : ℕ × ℕ => (A ^ p.1 * B ^ p.2).mulVec v)) ≤
      Submodule.span ℂ (Set.range fun p : ℕ × ℕ =>
        ((t1 • (P * A * Q)) ^ p.1 * (t2 • (P * B * Q)) ^ p.2).mulVec (P.mulVec v)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [Matrix.mulVecLin_apply, hgen p]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [hw]
  exact hmap ⟨_, hQw, rfl⟩

/-- The value of `f` at the scaled conjugate pair is `P` times `(scaleP f)(A, B)` times `Q`. -/
theorem conj_evalPair (hPQ : P * Q = 1) (hQP : Q * P = 1) (t1 t2 : ℂ) (A B : Matrix n n ℂ)
    (f : Plane) : evalPair (t1 • (P * A * Q)) (t2 • (P * B * Q)) f =
      P * evalPair A B (scaleP ![t1, t2] f) * Q := by
  rw [evalPair_scaleP]
  unfold evalPair
  simp only [Finsupp.sum, Matrix.sum_mul, Matrix.mul_sum, conj_mono hPQ hQP]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc]

/-- `f` vanishes at the scaled conjugate pair if and only if `scaleP f` vanishes at `A, B`. -/
theorem conj_evalPair_eq_zero (hPQ : P * Q = 1) (hQP : Q * P = 1) (t1 t2 : ℂ)
    (A B : Matrix n n ℂ) (f : Plane) :
    evalPair (t1 • (P * A * Q)) (t2 • (P * B * Q)) f = 0 ↔
      evalPair A B (scaleP ![t1, t2] f) = 0 := by
  rw [conj_evalPair hPQ hQP]
  constructor
  · intro h
    have := congrArg (fun M => Q * M * P) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul, Matrix.mul_assoc,
      hQP, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- The polynomials vanishing at the scaled conjugate pair form a preimage under `scaleP`. -/
theorem conj_evalPair_set (hPQ : P * Q = 1) (hQP : Q * P = 1) (t1 t2 : ℂ)
    (A B : Matrix n n ℂ) :
    {f | evalPair (t1 • (P * A * Q)) (t2 • (P * B * Q)) f = 0} =
      scaleP ![t1, t2] ⁻¹' {f | evalPair A B f = 0} :=
  Set.ext fun f => conj_evalPair_eq_zero hPQ hQP t1 t2 A B f

end Conj

section Torus

variable {μ ν lam : YoungDiagram}

/-- The value `t_d` at `τ` of the character of the weight of `x` or `y`. -/
def tD (τ : Option TBasis → ℂˣ) (d : Dir) : ℂˣ := chiU (embT (dirWt d)) τ

/-- The value `t₁^c t₂^r s^{g b}` at `τ` for the box `b = (r, c)` of `λ/μ`. -/
def deltaB (g : Skew μ lam → ℤ) (τ : Option TBasis → ℂˣ) (b : Skew μ lam) : ℂˣ :=
  chiU (embT (cellWt b.1) + g b • thetaVec) τ

/-- The value `t₁^j t₂^i` at `τ` for the cell `(i, j)` of `ν`. -/
def epsC (τ : Option TBasis → ℂˣ) (c : Cell ν) : ℂˣ := chiU (embT (cellWt c.1)) τ

/-- The character of the weight of the coordinate `(d, k, l)` is `t_d δ(k)⁻¹ δ(l)`. -/
theorem chiU_wAg_inl (g : Skew μ lam → ℤ) (τ : Option TBasis → ℂˣ) (d : Dir)
    (k l : Skew μ lam) :
    chiU (wAg μ ν lam g (.inl (d, k, l))) τ = tD τ d * (deltaB g τ k)⁻¹ * deltaB g τ l := by
  have h : wAg μ ν lam g (.inl (d, k, l)) = embT (dirWt d) +
      (embT (cellWt l.1) + g l • thetaVec) - (embT (cellWt k.1) + g k • thetaVec) := by
    simp only [wAg, map_add, map_sub, sub_smul]
    abel
  rw [h, chiU_sub, chiU_add]
  exact mul_right_comm _ _ _

/-- The coordinate `(d, k, l)` at a nonzero entry of `X_T` or `Y_T` has the weight zero. -/
theorem wAg_inl_eq_zero {g : Skew μ lam → ℤ} (hg : IsZChar μ lam g) {d : Dir}
    {k l : Skew μ lam} (h : skewMat μ lam d k l ≠ 0) : wAg μ ν lam g (.inl (d, k, l)) = 0 := by
  have hk : k.1 = step d l.1 := by
    by_contra hne
    exact h (by simp [skewMat, hne])
  simp only [wAg, hk, cellWt_step, hg d k l h, sub_self, zero_smul, add_zero,
    map_zero]

/-- At `τ · z` the matrix of `d` is `t_d D⁻¹ (matAt z d) D`, with `D` the diagonal of the `δ`. -/
theorem matAt_torusAct {g : Skew μ lam → ℤ} (hg : IsZChar μ lam g) (τ : Option TBasis → ℂˣ)
    (z : ACoord μ ν lam → ℂ) (d : Dir) :
    matAt (torusAct (wAg μ ν lam g) τ z) d = (tD τ d : ℂ) •
      (Matrix.diagonal (fun k => (deltaB g τ k : ℂ)⁻¹) * matAt z d *
        Matrix.diagonal (fun l => (deltaB g τ l : ℂ))) := by
  ext k l
  have hc := chiU_wAg_inl (ν := ν) g τ d k l
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, matAt, torusAct,
    smul_eq_mul]
  by_cases h : skewMat μ lam d k l = 0
  · rw [h, hc]
    push_cast
    ring
  · have h1 : (tD τ d : ℂ) * (deltaB g τ k : ℂ)⁻¹ * deltaB g τ l = 1 := by
      rw [wAg_inl_eq_zero hg h, chiU_zero] at hc
      have := congrArg (fun u : ℂˣ => (u : ℂ)) hc
      push_cast at this
      exact this.symm
    rw [wAg_inl_eq_zero hg h, chiU_zero, Units.val_one]
    linear_combination (-(skewMat μ lam d k l + z (.inl (d, k, l)))) * h1

/-- At `τ · z` the chart matrix of `ν` for `d` is `t_d E⁻¹ (mulMat z d) E` with `E` diagonal. -/
theorem mulMat_torusAct (g : Skew μ lam → ℤ) (τ : Option TBasis → ℂˣ) (z : ACoord μ ν lam → ℂ)
    (d : Dir) :
    mulMat ν (torusAct (wAg μ ν lam g) τ z ∘ Sum.inr) d = (tD τ d : ℂ) •
      (Matrix.diagonal (fun b => (epsC τ b : ℂ)⁻¹) * mulMat ν (z ∘ Sum.inr) d *
        Matrix.diagonal (fun c => (epsC τ c : ℂ))) := by
  ext b c
  have hb := Units.ne_zero (epsC τ b)
  have hc := Units.ne_zero (epsC τ c)
  have ht := Units.ne_zero (tD τ d)
  simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
  unfold mulMat
  by_cases h1 : step d c.1 ∉ ν.cells
  · rw [dif_pos h1, dif_pos h1]
    have hw : chiU (wAg μ ν lam g (.inr ⟨(d, b, c), h1⟩)) τ =
        tD τ d * epsC τ c * (epsC τ b)⁻¹ := by
      simp only [wAg, chartWt, map_add, map_sub, chiU_sub, chiU_add, tD, epsC]
    show (chiU (wAg μ ν lam g (.inr ⟨(d, b, c), h1⟩)) τ : ℂ) * z (.inr ⟨(d, b, c), h1⟩) = _
    rw [hw]
    push_cast
    field_simp
    rfl
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : b.1 = step d c.1
    · have he : (epsC τ b : ℂ) = epsC τ c * tD τ d := by
        unfold epsC tD
        rw [h2, cellWt_step, map_add, chiU_add, Units.val_mul, mul_comm]
      rw [if_pos h2, he]
      field_simp
    · rw [if_neg h2]
      simp

/-- The inverse of an invertible diagonal matrix times the matrix is the identity. -/
theorem diag_inv_mul {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℂˣ) :
    Matrix.diagonal (fun k => (a k : ℂ)⁻¹) * Matrix.diagonal (fun k => (a k : ℂ)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun k => inv_mul_cancel₀ (Units.ne_zero (a k)))

/-- An invertible diagonal matrix times its inverse is the identity. -/
theorem diag_mul_inv {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℂˣ) :
    Matrix.diagonal (fun k => (a k : ℂ)) * Matrix.diagonal (fun k => (a k : ℂ)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun k => mul_inv_cancel₀ (Units.ne_zero (a k)))

/-- The torus acting with the weights `wAg g` maps `Aset` into itself. -/
theorem aset_torusAct {g : Skew μ lam → ℤ} (hg : IsZChar μ lam g) (τ : Option TBasis → ℂˣ)
    {z : ACoord μ ν lam → ℂ} (hz : z ∈ Aset μ ν lam) :
    torusAct (wAg μ ν lam g) τ z ∈ Aset μ ν lam := by
  obtain ⟨hcomm, hcyc, hchart, hpt⟩ := hz
  have hPQ := diag_inv_mul (deltaB g τ)
  have hQP := diag_mul_inv (deltaB g τ)
  have hPQν := diag_inv_mul (epsC (ν := ν) τ)
  have hQPν := diag_mul_inv (epsC (ν := ν) τ)
  have ht1 : (tD τ .x : ℂ) ≠ 0 := Units.ne_zero _
  have ht2 : (tD τ .y : ℂ) ≠ 0 := Units.ne_zero _
  have hX := matAt_torusAct (ν := ν) hg τ z .x
  have hY := matAt_torusAct (ν := ν) hg τ z .y
  have hνX := mulMat_torusAct g τ z .x
  have hνY := mulMat_torusAct g τ z .y
  have hinv1 : Function.LeftInverse (scaleP ![(tD τ .x : ℂ), tD τ .y])
      (scaleP ![(tD τ .x : ℂ)⁻¹, (tD τ .y : ℂ)⁻¹]) :=
    scaleP_scaleP _ _ (by intro i; fin_cases i <;> simp [ht1, ht2])
  have hinv2 : Function.RightInverse (scaleP ![(tD τ .x : ℂ), tD τ .y])
      (scaleP ![(tD τ .x : ℂ)⁻¹, (tD τ .y : ℂ)⁻¹]) :=
    scaleP_scaleP _ _ (by intro i; fin_cases i <;> simp [ht1, ht2])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX, hY]
    exact conj_comm hQP _ _ hcomm
  · rw [hX, hY]
    exact conj_cyclic hPQ hQP ht1 ht2 hcyc
  · unfold IsChartPoint at hchart ⊢
    rw [hνX, hνY]
    exact conj_comm hQPν _ _ hchart
  · unfold pointIdeal
    rw [hνX, hνY, hX, hY, conj_evalPair_set hPQν hQPν, conj_evalPair_set hPQ hQP,
      ← Set.image_eq_preimage_of_inverse hinv1 hinv2, ← Ideal.map_span, ← Ideal.map_span]
    exact congrArg (Ideal.map _) hpt

end Torus

section Reindex

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq m] in
/-- Reindexing a square matrix by `e` is conjugating it by the permutation matrices of `e`. -/
theorem submatrix_eq_conj (e : m ≃ n) (M : Matrix n n ℂ) :
    M.submatrix e e = (1 : ℂ) • ((1 : Matrix n n ℂ).submatrix e id * M *
      (1 : Matrix n n ℂ).submatrix id e) := by
  ext k l
  simp [Matrix.mul_apply, Matrix.one_apply]

omit [Fintype m] in
/-- The first permutation matrix of `e` times the second is the identity. -/
theorem perm_PQ (e : m ≃ n) :
    (1 : Matrix n n ℂ).submatrix e id * (1 : Matrix n n ℂ).submatrix id e = 1 := by
  ext k l
  simp [Matrix.mul_apply, Matrix.one_apply]

omit [DecidableEq m] in
/-- The second permutation matrix of `e` times the first is the identity. -/
theorem perm_QP (e : m ≃ n) :
    (1 : Matrix n n ℂ).submatrix id e * (1 : Matrix n n ℂ).submatrix e id = 1 := by
  rw [show (1 : Matrix n n ℂ).submatrix id e * (1 : Matrix n n ℂ).submatrix e id =
    ((1 : Matrix n n ℂ) * 1).submatrix id id from Matrix.submatrix_mul_equiv _ _ _ e _,
    Matrix.mul_one, Matrix.submatrix_id_id]

variable {μ ν lam μ' lam' : YoungDiagram}

/-- The matrices at the reindexed point are the reindexed matrices. -/
theorem matAt_reindex (e : Skew μ lam ≃ Skew μ' lam')
    (he : ∀ d, (skewMat μ' lam' d).submatrix e e = skewMat μ lam d) (z : ACoord μ' ν lam' → ℂ)
    (d : Dir) : matAt (z ∘ acoordEquiv e) d = (matAt z d).submatrix e e := by
  ext k l
  show skewMat μ lam d k l + z (acoordEquiv e (.inl (d, k, l))) =
    skewMat μ' lam' d (e k) (e l) + z (.inl (d, e k, e l))
  rw [← he d]
  rfl

/-- Reindexing by a bijection of boxes preserving `X_T` and `Y_T` maps `Aset` into `Aset`. -/
theorem aset_reindex (e : Skew μ lam ≃ Skew μ' lam')
    (he : ∀ d, (skewMat μ' lam' d).submatrix e e = skewMat μ lam d) {z : ACoord μ' ν lam' → ℂ}
    (hz : z ∈ Aset μ' ν lam') : z ∘ acoordEquiv e ∈ Aset μ ν lam := by
  obtain ⟨hcomm, hcyc, hchart, hpt⟩ := hz
  have hX : matAt (z ∘ acoordEquiv e) .x =
      (1 : ℂ) • ((1 : Matrix (Skew μ' lam') (Skew μ' lam') ℂ).submatrix e id * matAt z .x *
        (1 : Matrix (Skew μ' lam') (Skew μ' lam') ℂ).submatrix id e) := by
    rw [matAt_reindex e he, submatrix_eq_conj]
  have hY : matAt (z ∘ acoordEquiv e) .y =
      (1 : ℂ) • ((1 : Matrix (Skew μ' lam') (Skew μ' lam') ℂ).submatrix e id * matAt z .y *
        (1 : Matrix (Skew μ' lam') (Skew μ' lam') ℂ).submatrix id e) := by
    rw [matAt_reindex e he, submatrix_eq_conj]
  have hinr : (z ∘ acoordEquiv e) ∘ Sum.inr = z ∘ Sum.inr := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX, hY]
    exact conj_comm (perm_QP e) _ _ hcomm
  · rw [hX, hY]
    exact conj_cyclic (perm_PQ e) (perm_QP e) one_ne_zero one_ne_zero hcyc
  · rw [hinr]
    exact hchart
  · rw [hinr, hpt, hX, hY, conj_evalPair_set (perm_PQ e) (perm_QP e)]
    congr 1
    ext f
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    rw [scaleP_eq_self _ (by intro i; fin_cases i <;> rfl)]

/-- Reindexing by `e.symm` and then by `e` gives back the point. -/
theorem acoordEquiv_symm_comp (e : Skew μ lam ≃ Skew μ' lam') (z : ACoord μ ν lam → ℂ) :
    (z ∘ acoordEquiv (ν := ν) e.symm) ∘ acoordEquiv e = z := by
  funext x
  rcases x with ⟨d, k, l⟩ | v
  · simp [acoordEquiv]
  · rfl

end Reindex

end AidealAux

/-- Proof of `AidealReindex` (`window_germ_note.tex`, Remark 1.7), from `aset_reindex` applied to
`e` and to `e.symm`. -/
theorem aidealReindex : AidealReindex := by
  intro μ ν lam μ' lam' e he
  ext f
  rw [Ideal.mem_comap]
  simp only [Aideal, mem_vanishingIdeal_iff]
  have he' : ∀ d, (skewMat μ lam d).submatrix e.symm e.symm = skewMat μ' lam' d := fun d => by
    rw [← he d, Matrix.submatrix_submatrix]
    simp
  constructor
  · intro hf z' hz'
    rw [aeval_rename]
    exact hf _ (AidealAux.aset_reindex e he hz')
  · intro hf z hz
    have h2 := hf _ (AidealAux.aset_reindex e.symm he' hz)
    rw [aeval_rename, AidealAux.acoordEquiv_symm_comp] at h2
    exact h2

/-- Proof of `AidealHomogeneous` (`window_germ_note.tex`, §1 and Cor. 1.5 (iv)), from
`aset_torusAct` and `vanishingIdeal_isHomogeneous`. -/
theorem aidealHomogeneous : AidealHomogeneous := by
  intro μ ν lam g hg
  exact AidealAux.vanishingIdeal_isHomogeneous _ _ fun τ _ hz => AidealAux.aset_torusAct hg τ hz

end Window

end

end UnionCorr
