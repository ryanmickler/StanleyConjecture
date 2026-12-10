import StanleyConj.ZetaReversal
import StanleyConj.UnionGerm

/-!
# The group whose diagonal torus grades `𝒫` and `Y_n`

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` (version of 10 December 2026) §54.1
item 1, which reports Claim 1 of `zeta_symmetry_report.md` in the same directory (report of
8 December 2026, refereed, §54.5), ours and unpublished.

This file shows that the
grading of `𝒫 ⊂ 𝕍'` (`Geo.Pideal n`, weights `Geo.wP`) and of `Y_n ⊂ V'_n ⊕ ℂ`
(`UnionCorr.Yideal n`, weights `UnionCorr.wY`) by the lattice `Wt n`, free on `row i`, `col j` and
`bet`, is the weight grading of the diagonal torus of a group.

The group of §54.1 item 1 is `𝒢_n = ((GL_n × GL_n × ℂ^×)/ℂ^×) ⋊ ℤ_2`. This file writes its action
through `GL_n × GL_n × ℂ^×` and the generator of `ℤ_2`. The element `(g, h, s)` sends the point
`(A, B, B_p)` of `𝕍'` to `(s h⁻¹ A g⁻¹, g B h, s⁻¹ det(gh) B_p)` (`actP`). It sends the point
`(a_p, A, B, b_p)` of `V'_n ⊕ ℂ` to `(s² det(gh)⁻¹ a_p, s h⁻¹ A g⁻¹, g B h, s⁻¹ det(gh) b_p)`
(`actY`). The generator of `ℤ_2` is the transposition `(A, B) ↦ (Aᵀ, Bᵀ)`, which fixes `B_p` and
`a_p` (`trP`, `trY`). The maps of coordinate rings are the substitutions `actHomP`, `trHomP`,
`actHomY` and `trHomY`. Evaluating `actHomP g h s f` at a point `z` gives the value of `f` at
`actP g h s z` (`eval_actHomP`), and likewise for the other three.

* `actP_actP`, `actY_actY`, `actP_one`, `trP_trP`, `trY_trY` and `trP_actP` are the composition
  laws. The second factor composes in the opposite order,
  `(g', h', s') · (g, h, s) = (g' g, h h', s' s)`. After the substitution `h ↦ h⁻¹` it is a left
  action of `GL_n × GL_n × ℂ^×`. By `actP_scalar` the elements `(t, t⁻¹, 1)` act
  trivially, so the action factors through the quotient `𝒢_n` of §54.1.
* `Pideal_map_actHomP`, `Pideal_map_trHomP`, `Yideal_map_actHomY` and `Yideal_map_trHomY` say that
  the group preserves `𝒫` and `Y_n`. The proof uses `adj(gBh) = det(g) det(h) h⁻¹ adj(B) g⁻¹` for
  invertible `g` and `h` (`adjugate_mul_mul`) and `det(gBh) = det(g) det(B) det(h)`.
* `actP_diagonal` and `actY_diagonal` say that the diagonal element `(diag x, diag y, s)`
  multiplies the coordinate `m` by `torusChar x y s (wP m)`, respectively
  `torusChar x y s (wY m)`. Here `torusChar x y s` is the character of `Wt n` that sends
  `row i` to `s / y i`, `col j` to `1 / x j` and `bet` to `s`. This homomorphism from `Wt n` to the
  character group of the diagonal torus `(ℂ^×)ⁿ × (ℂ^×)ⁿ × ℂ^×` is an isomorphism, with inverse
  `x_j ↦ -col j`, `y_i ↦ bet - row i`, `s ↦ bet` (this last fact is not stated in Lean).
* `revE_eq_trP_actP` and `rename_revE_eq` say that the renaming `Reversal.revE` of
  `ZetaReversal.lean`, used by `classPReversal`, is the action of `(J, J, 1)` followed by the
  transposition, where `J` is the reversal permutation matrix (`revMat`).

This file shows that the grading used in the proof is the weight grading of the diagonal torus of
this group. It is not an input of the proof.
-/

open MvPolynomial Geo
open scoped Matrix

namespace UnionCorr

namespace Zeta

namespace Group

noncomputable section

variable {n : ℕ}

/-! ## The action on `𝕍'` -/

/-- The action of `(g, h, s)` on `𝕍'` (§54.1 item 1). It sends the point `(A, B, B_p)` to
`(s h⁻¹ A g⁻¹, g B h, s⁻¹ det(gh) B_p)`, where `A = matAP z` and `B = matBP z` (entry `B_ji` in
row `j`, column `i`). -/
def actP (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ) : Coord n → ℂ
  | .A i j => (s • (h⁻¹ * matAP z * g⁻¹)) i j
  | .B j i => (g * matBP z * h) j i
  | .Bp => s⁻¹ * (g * h).det * z .Bp

theorem matAP_actP (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ) :
    matAP (actP g h s z) = s • (h⁻¹ * matAP z * g⁻¹) := rfl

theorem matBP_actP (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ) :
    matBP (actP g h s z) = g * matBP z * h := rfl

theorem actP_Bp (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ) :
    actP g h s z .Bp = s⁻¹ * (g * h).det * z .Bp := rfl

/-- The renaming `A_ij ↦ A_ji`, `B_ji ↦ B_ij`, `B_p ↦ B_p`. -/
def trFun : Coord n → Coord n
  | .A i j => .A j i
  | .B j i => .B i j
  | .Bp => .Bp

/-- The transposition `(A, B, B_p) ↦ (Aᵀ, Bᵀ, B_p)` on `𝕍'` (§54.1 item 1): the coordinate `A_ij`
of `trP z` is `z (A_ji)`, the coordinate `B_ji` is `z (B_ij)`, and `B_p` is `z (B_p)`. -/
def trP (z : Coord n → ℂ) : Coord n → ℂ := fun m => z (trFun m)

theorem matAP_trP (z : Coord n → ℂ) : matAP (trP z) = (matAP z)ᵀ := rfl

theorem matBP_trP (z : Coord n → ℂ) : matBP (trP z) = (matBP z)ᵀ := rfl

theorem trP_Bp (z : Coord n → ℂ) : trP z .Bp = z .Bp := rfl

/-! ## Composition laws -/

/-- **Composition** (§54.1 item 1). Acting by `(g, h, s)` and then by `(g', h', s')` is acting by
`(g' g, h h', s' s)`. No invertibility is needed for this identity of point maps. -/
theorem actP_actP (g h g' h' : Matrix (Fin n) (Fin n) ℂ) (s s' : ℂ) (z : Coord n → ℂ) :
    actP g' h' s' (actP g h s z) = actP (g' * g) (h * h') (s' * s) z := by
  funext m
  cases m with
  | A i j =>
    show (s' • (h'⁻¹ * matAP (actP g h s z) * g'⁻¹)) i j =
      ((s' * s) • ((h * h')⁻¹ * matAP z * (g' * g)⁻¹)) i j
    rw [matAP_actP, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  | B j i =>
    show (g' * matBP (actP g h s z) * h') j i = (g' * g * matBP z * (h * h')) j i
    rw [matBP_actP]
    simp only [Matrix.mul_assoc]
  | Bp =>
    show s'⁻¹ * (g' * h').det * actP g h s z .Bp =
      (s' * s)⁻¹ * (g' * g * (h * h')).det * z .Bp
    rw [actP_Bp]
    simp only [Matrix.det_mul, mul_inv]
    ring

/-- The identity element `(1, 1, 1)` acts as the identity. -/
theorem actP_one (z : Coord n → ℂ) : actP 1 1 1 z = z := by
  funext m
  cases m with
  | A i j =>
    show ((1 : ℂ) • ((1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ * matAP z *
      (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹) : Matrix (Fin n) (Fin n) ℂ) i j = z (.A i j)
    simp [matAP]
  | B j i =>
    show ((1 : Matrix (Fin n) (Fin n) ℂ) * matBP z * (1 : Matrix (Fin n) (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) j i = z (.B j i)
    simp [matBP]
  | Bp =>
    show (1 : ℂ)⁻¹ * ((1 : Matrix (Fin n) (Fin n) ℂ) * 1).det * z .Bp = z .Bp
    simp

/-- The elements `(t, t⁻¹, 1)` with `t ≠ 0` act as the identity, so the action of
`GL_n × GL_n × ℂ^×` factors through its quotient by this copy of `ℂ^×` (the group `𝒢_n` of
§54.1 item 1). -/
theorem actP_scalar (t : ℂ) (ht : t ≠ 0) (z : Coord n → ℂ) :
    actP (t • (1 : Matrix (Fin n) (Fin n) ℂ)) (t⁻¹ • 1) 1 z = z := by
  have hmul : ∀ a b : ℂ, a * b = 1 →
      (a • (1 : Matrix (Fin n) (Fin n) ℂ)) * (b • 1) = 1 := by
    intro a b hab
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, hab, one_smul]
  have h1 : (t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = t⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (hmul _ _ (inv_mul_cancel₀ ht))
  have h2 : (t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = t • 1 :=
    Matrix.inv_eq_left_inv (hmul _ _ (mul_inv_cancel₀ ht))
  funext m
  cases m with
  | A i j =>
    show ((1 : ℂ) • ((t⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * matAP z *
      (t • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) i j = z (.A i j)
    rw [h1, h2, one_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rfl
  | B j i =>
    show (t • (1 : Matrix (Fin n) (Fin n) ℂ) * matBP z * (t⁻¹ • 1)) j i = z (.B j i)
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, mul_inv_cancel₀ ht, one_smul]
    rfl
  | Bp =>
    show (1 : ℂ)⁻¹ * (t • (1 : Matrix (Fin n) (Fin n) ℂ) * (t⁻¹ • 1)).det * z .Bp = z .Bp
    rw [hmul _ _ (mul_inv_cancel₀ ht), Matrix.det_one, inv_one, one_mul, one_mul]

/-- **The transposition is an involution** (§54.1 item 1). -/
theorem trP_trP (z : Coord n → ℂ) : trP (trP z) = z := by
  funext m
  cases m <;> rfl

/-- **The transposition normalizes the action** (§54.1 item 1): transposing after acting by
`(g, h, s)` is acting by `(hᵀ, gᵀ, s)` after transposing. -/
theorem trP_actP (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ) :
    trP (actP g h s z) = actP hᵀ gᵀ s (trP z) := by
  funext m
  cases m with
  | A i j =>
    have key : (s • (h⁻¹ * matAP z * g⁻¹))ᵀ = s • (gᵀ⁻¹ * (matAP z)ᵀ * hᵀ⁻¹) := by
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_nonsing_inv, Matrix.transpose_nonsing_inv]
      simp only [Matrix.mul_assoc]
    exact congrFun (congrFun key i) j
  | B j i =>
    have key : (g * matBP z * h)ᵀ = hᵀ * (matBP z)ᵀ * gᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    exact congrFun (congrFun key j) i
  | Bp =>
    show s⁻¹ * (g * h).det * z .Bp = s⁻¹ * (hᵀ * gᵀ).det * z .Bp
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
      mul_comm h.det]

/-! ## The substitutions -/

/-- Evaluation after a substitution `aeval F`. -/
theorem eval_aeval_eq {σ τ : Type*} (F : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (f : MvPolynomial σ ℂ) : eval z (aeval F f) = eval (fun m => eval z (F m)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p m hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

/-- The matrix of the coordinate polynomials `A_ij`. -/
def matAX (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ) := fun i j => X (.A i j)

/-- The matrix of the coordinate polynomials `B_ji` (row `j`, column `i`). -/
def matBX (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ) := fun j i => X (.B j i)

/-- The coordinate polynomials of `actP g h s`. -/
def actPoly (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) : Coord n → MvPolynomial (Coord n) ℂ
  | .A i j => C s * ((h⁻¹).map C * matAX n * (g⁻¹).map C :
      Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ)) i j
  | .B j i => (g.map C * matBX n * h.map C : Matrix (Fin n) (Fin n) (MvPolynomial (Coord n) ℂ)) j i
  | .Bp => C (s⁻¹ * (g * h).det) * X .Bp

theorem eval_actPoly (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ) (m : Coord n) :
    eval z (actPoly g h s m) = actP g h s z m := by
  cases m with
  | A i j =>
    simp [actPoly, actP, matAX, matAP, Matrix.mul_apply, Matrix.smul_apply]
  | B j i =>
    simp [actPoly, actP, matBX, matBP, Matrix.mul_apply]
  | Bp =>
    simp [actPoly, actP, mul_assoc]

/-- The substitution of the coordinate polynomials of `actP g h s`, the map of coordinate rings
of the action of `(g, h, s)` on `𝕍'`. -/
def actHomP (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    MvPolynomial (Coord n) ℂ →ₐ[ℂ] MvPolynomial (Coord n) ℂ :=
  aeval (actPoly g h s)

/-- The value of `actHomP g h s f` at `z` is the value of `f` at `actP g h s z`. -/
theorem eval_actHomP (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : Coord n → ℂ)
    (f : MvPolynomial (Coord n) ℂ) : eval z (actHomP g h s f) = eval (actP g h s z) f := by
  have key : (fun m => eval z (actPoly g h s m)) = actP g h s z :=
    funext fun m => eval_actPoly g h s z m
  rw [actHomP, eval_aeval_eq, key]

/-- The renaming `trFun`, the map of coordinate rings of the transposition on `𝕍'`. -/
def trHomP : MvPolynomial (Coord n) ℂ →ₐ[ℂ] MvPolynomial (Coord n) ℂ := rename trFun

/-- The value of `trHomP f` at `z` is the value of `f` at `trP z`. -/
theorem eval_trHomP (z : Coord n → ℂ) (f : MvPolynomial (Coord n) ℂ) :
    eval z (trHomP f) = eval (trP z) f :=
  eval_rename _ z f

/-! ## The action on `V'_n ⊕ ℂ` -/

/-- The action of `(g, h, s)` on `V'_n ⊕ ℂ` (§54.1 item 1): `actP g h s` on the coordinates of
`𝕍'`, and `a_p ↦ s² det(gh)⁻¹ a_p`. -/
def actY (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : YCoord n → ℂ) : YCoord n → ℂ
  | .ap => s ^ 2 * ((g * h).det)⁻¹ * z .ap
  | .c m => actP g h s (fun m' => z (.c m')) m

/-- The renaming `trFun` on the coordinates of `𝕍'`, with `a_p ↦ a_p`. -/
def trFunY : YCoord n → YCoord n
  | .ap => .ap
  | .c m => .c (trFun m)

/-- The transposition on `V'_n ⊕ ℂ` (§54.1 item 1): `trP` on the coordinates of `𝕍'`, and `a_p`
fixed. -/
def trY (z : YCoord n → ℂ) : YCoord n → ℂ := fun m => z (trFunY m)

/-- **Composition on `V'_n ⊕ ℂ`** (§54.1 item 1). Acting by `(g, h, s)` and then by
`(g', h', s')` is acting by `(g' g, h h', s' s)`. -/
theorem actY_actY (g h g' h' : Matrix (Fin n) (Fin n) ℂ) (s s' : ℂ) (z : YCoord n → ℂ) :
    actY g' h' s' (actY g h s z) = actY (g' * g) (h * h') (s' * s) z := by
  funext m
  cases m with
  | ap =>
    show s' ^ 2 * ((g' * h').det)⁻¹ * (s ^ 2 * ((g * h).det)⁻¹ * z .ap) =
      (s' * s) ^ 2 * ((g' * g * (h * h')).det)⁻¹ * z .ap
    simp only [Matrix.det_mul, mul_inv]
    ring
  | c m => exact congrFun (actP_actP g h g' h' s s' (fun m' => z (.c m'))) m

/-- **The transposition on `V'_n ⊕ ℂ` is an involution** (§54.1 item 1). -/
theorem trY_trY (z : YCoord n → ℂ) : trY (trY z) = z := by
  funext m
  cases m with
  | ap => rfl
  | c m => cases m <;> rfl

/-- The coordinate polynomials of `actY g h s`. -/
def actPolyY (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) : YCoord n → MvPolynomial (YCoord n) ℂ
  | .ap => C (s ^ 2 * ((g * h).det)⁻¹) * X .ap
  | .c m => rename YCoord.c (actPoly g h s m)

/-- The substitution of the coordinate polynomials of `actY g h s`. -/
def actHomY (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    MvPolynomial (YCoord n) ℂ →ₐ[ℂ] MvPolynomial (YCoord n) ℂ :=
  aeval (actPolyY g h s)

/-- The value of `actHomY g h s f` at `z` is the value of `f` at `actY g h s z`. -/
theorem eval_actHomY (g h : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) (z : YCoord n → ℂ)
    (f : MvPolynomial (YCoord n) ℂ) : eval z (actHomY g h s f) = eval (actY g h s z) f := by
  have key : (fun m => eval z (actPolyY g h s m)) = actY g h s z := by
    funext m
    cases m with
    | ap => simp [actPolyY, actY, mul_assoc]
    | c m =>
      show eval z (rename YCoord.c (actPoly g h s m)) = actP g h s (fun m' => z (.c m')) m
      rw [eval_rename]
      exact eval_actPoly g h s _ m
  rw [actHomY, eval_aeval_eq, key]

/-- The renaming `trFunY`, the map of coordinate rings of the transposition on `V'_n ⊕ ℂ`. -/
def trHomY : MvPolynomial (YCoord n) ℂ →ₐ[ℂ] MvPolynomial (YCoord n) ℂ := rename trFunY

/-- The value of `trHomY f` at `z` is the value of `f` at `trY z`. -/
theorem eval_trHomY (z : YCoord n → ℂ) (f : MvPolynomial (YCoord n) ℂ) :
    eval z (trHomY f) = eval (trY z) f :=
  eval_rename _ z f

/-! ## The adjugate identity and the invariance of `𝒫` and `Y_n` -/

theorem adjugate_eq_det_smul_inv (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    M.adjugate = M.det • M⁻¹ := by
  rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hM, one_smul]

/-- `adj(gBh) = det(g) det(h) h⁻¹ adj(B) g⁻¹` for invertible `g` and `h`. -/
theorem adjugate_mul_mul (g h B : Matrix (Fin n) (Fin n) ℂ) (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    (g * B * h).adjugate = (g.det * h.det) • (h⁻¹ * B.adjugate * g⁻¹) := by
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, adjugate_eq_det_smul_inv h hh,
    adjugate_eq_det_smul_inv g hg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- The points `(A, B, B_p)` with `B_p ≠ 0` and `B_p A = adj(B)`. -/
def AdjPt (w : Coord n → ℂ) : Prop := w .Bp ≠ 0 ∧ w .Bp • matAP w = (matBP w).adjugate

theorem actP_adjPt {g h : Matrix (Fin n) (Fin n) ℂ} {s : ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (hs : s ≠ 0) {w : Coord n → ℂ} (hw : AdjPt w) : AdjPt (actP g h s w) := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨?_, ?_⟩
  · rw [actP_Bp, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs) (mul_ne_zero hg hh)) h1
  · rw [matAP_actP, matBP_actP, adjugate_mul_mul g h _ hg hh, ← h2, actP_Bp, Matrix.det_mul,
      smul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 1
    field_simp

theorem trP_adjPt {w : Coord n → ℂ} (hw : AdjPt w) : AdjPt (trP w) := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨h1, ?_⟩
  rw [matAP_trP, matBP_trP, trP_Bp, ← Matrix.transpose_smul, h2, Matrix.adjugate_transpose]

theorem actP_mem_D0 {g h : Matrix (Fin n) (Fin n) ℂ} {s : ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (hs : s ≠ 0) {y : Coord n → ℂ} (hy : y ∈ KWReverse.D0 n) :
    actP g h s y ∈ KWReverse.D0 n := by
  obtain ⟨h0, h1, h2⟩ := hy
  obtain ⟨h1', h2'⟩ := actP_adjPt hg hh hs ⟨h1, h2⟩
  refine ⟨?_, h1', h2'⟩
  rw [matBP_actP, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]

theorem trP_mem_D0 {y : Coord n → ℂ} (hy : y ∈ KWReverse.D0 n) : trP y ∈ KWReverse.D0 n := by
  obtain ⟨h0, h1, h2⟩ := hy
  obtain ⟨h1', h2'⟩ := trP_adjPt ⟨h1, h2⟩
  refine ⟨?_, h1', h2'⟩
  rw [matBP_trP, Matrix.det_transpose, h0]

/-- For `n = 0` the ring `ℂ[B]/(det B)` is zero, since `det B = 1`, so `𝒫` is empty. -/
theorem Pideal_zero : Pideal 0 = ⊤ := by
  have h1 : (1 : BdetRing 0) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(Bgen 0).det})),
      Ideal.Quotient.eq_zero_iff_mem, Matrix.det_isEmpty]
    exact Ideal.mem_span_singleton_self 1
  have h2 : (1 : LaurentPolynomial (BdetRing 0)) = 0 := by
    rw [← map_one (LaurentPolynomial.C (R := BdetRing 0)), h1, map_zero]
  rw [Ideal.eq_top_iff_one, Pideal, RingHom.mem_ker, map_one, h2]

/-- **The group preserves `𝒫`** (§54.1 item 1, for `𝒫 = Y_n ∩ {a_p = 0}`). For `g`, `h`
invertible and `s ≠ 0`, the substitution `actHomP g h s` maps the ideal of `𝒫` into itself. The
proof: `actP g h s` maps the dense subset `D₀` of `𝒫` (`KWReverse.D0`) into itself, by
`adjugate_mul_mul` and `det(gBh) = det(g) det(B) det(h)`. -/
theorem Pideal_map_actHomP {g h : Matrix (Fin n) (Fin n) ℂ} {s : ℂ} (hg : IsUnit g.det)
    (hh : IsUnit h.det) (hs : s ≠ 0) : (Pideal n).map (actHomP g h s) ≤ Pideal n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Pideal_zero]
    exact le_top
  rw [Ideal.map_le_iff_le_comap, KWReverse.Pideal_eq_vanishing hn]
  intro f hf
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  intro y hy
  rw [aeval_eq_eval, eval_actHomP, ← aeval_eq_eval]
  exact mem_vanishingIdeal_iff.mp hf _ (actP_mem_D0 hg.ne_zero hh.ne_zero hs hy)

/-- **The transposition preserves `𝒫`** (§54.1 item 1): the substitution `trHomP` maps the ideal of
`𝒫` into itself. -/
theorem Pideal_map_trHomP : (Pideal n).map (trHomP (n := n)) ≤ Pideal n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Pideal_zero]
    exact le_top
  rw [Ideal.map_le_iff_le_comap, KWReverse.Pideal_eq_vanishing hn]
  intro f hf
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  intro y hy
  rw [aeval_eq_eval, eval_trHomP, ← aeval_eq_eval]
  exact mem_vanishingIdeal_iff.mp hf _ (trP_mem_D0 hy)

theorem adj_iff (w : Coord n → ℂ) (hb : w .Bp ≠ 0) :
    (∀ i j, w (.A i j) = (matBP w).adjugate i j / w .Bp) ↔
      w .Bp • matAP w = (matBP w).adjugate := by
  constructor
  · intro h
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    show w .Bp * w (.A i j) = _
    rw [h i j]
    field_simp
  · intro h i j
    have := congrFun (congrFun h i) j
    rw [Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]
    show w (.A i j) = w .Bp * w (.A i j) / w .Bp
    field_simp

theorem actY_mem_Yset {g h : Matrix (Fin n) (Fin n) ℂ} {s : ℂ} (hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (hs : s ≠ 0) {z : YCoord n → ℂ} (hz : z ∈ Yset n) : actY g h s z ∈ Yset n := by
  obtain ⟨hb, hA, hap⟩ := hz
  have hadj : AdjPt (fun m => z (.c m)) := ⟨hb, (adj_iff (fun m => z (.c m)) hb).mp hA⟩
  obtain ⟨hb', hA'⟩ := actP_adjPt hg hh hs hadj
  refine ⟨hb', (adj_iff (actP g h s fun m => z (.c m)) hb').mpr hA', ?_⟩
  show s ^ 2 * ((g * h).det)⁻¹ * z .ap =
    -(g * matBY z * h).det / (s⁻¹ * (g * h).det * z (.c .Bp)) ^ 2
  rw [hap]
  simp only [Matrix.det_mul]
  field_simp

theorem trY_mem_Yset {z : YCoord n → ℂ} (hz : z ∈ Yset n) : trY z ∈ Yset n := by
  obtain ⟨hb, hA, hap⟩ := hz
  have hadj : AdjPt (fun m => z (.c m)) := ⟨hb, (adj_iff (fun m => z (.c m)) hb).mp hA⟩
  obtain ⟨hb', hA'⟩ := trP_adjPt hadj
  refine ⟨hb', (adj_iff (trP fun m => z (.c m)) hb').mpr hA', ?_⟩
  show z .ap = -Matrix.det (matBY z)ᵀ / z (.c .Bp) ^ 2
  rw [Matrix.det_transpose]
  exact hap

/-- **The group preserves `Y_n`** (§54.1 item 1). For `g`, `h` invertible and `s ≠ 0`, the
substitution `actHomY g h s` maps the ideal of `Y_n` into itself. The proof: `actY g h s` maps
`Yset n` into itself, by `adjugate_mul_mul` and
`-det(gBh)/(s⁻¹ det(gh) b_p)² = s² det(gh)⁻¹ (-det(B)/b_p²)`. -/
theorem Yideal_map_actHomY {g h : Matrix (Fin n) (Fin n) ℂ} {s : ℂ} (hg : IsUnit g.det)
    (hh : IsUnit h.det) (hs : s ≠ 0) : (Yideal n).map (actHomY g h s) ≤ Yideal n := by
  rw [Ideal.map_le_iff_le_comap, Yideal]
  intro f hf
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_eq_eval, eval_actHomY, ← aeval_eq_eval]
  exact mem_vanishingIdeal_iff.mp hf _ (actY_mem_Yset hg.ne_zero hh.ne_zero hs hz)

/-- **The transposition preserves `Y_n`** (§54.1 item 1): the substitution `trHomY` maps the ideal
of `Y_n` into itself. -/
theorem Yideal_map_trHomY : (Yideal n).map (trHomY (n := n)) ≤ Yideal n := by
  rw [Ideal.map_le_iff_le_comap, Yideal]
  intro f hf
  rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_eq_eval, eval_trHomY, ← aeval_eq_eval]
  exact mem_vanishingIdeal_iff.mp hf _ (trY_mem_Yset hz)

/-! ## The diagonal torus and the weights -/

/-- The values of the character `torusChar x y s` on the basis of `Wt n`: `row i ↦ s / y i`,
`col j ↦ 1 / x j`, `bet ↦ s`. -/
def charVal (x y : Fin n → ℂ) (s : ℂ) : GBasis n → ℂ
  | .row i => s / y i
  | .col j => 1 / x j
  | .beta => s

/-- The character of `Wt n` at the point `(diag x, diag y, s)` of the diagonal torus:
`γ ↦ ∏_b (charVal x y s b) ^ (γ b)`. It sends `row i` to `s / y i`, `col j` to `1 / x j` and `bet`
to `s`. -/
def torusChar (x y : Fin n → ℂ) (s : ℂ) (γ : Wt n) : ℂ := ∏ b, charVal x y s b ^ γ b

section Torus

variable {x y : Fin n → ℂ} {s : ℂ}

theorem charVal_ne_zero (hx : ∀ j, x j ≠ 0) (hy : ∀ i, y i ≠ 0) (hs : s ≠ 0) (b : GBasis n) :
    charVal x y s b ≠ 0 := by
  cases b with
  | row i => exact div_ne_zero hs (hy i)
  | col j => exact one_div_ne_zero (hx j)
  | beta => exact hs

theorem torusChar_add (hv : ∀ b, charVal x y s b ≠ 0) (γ δ : Wt n) :
    torusChar x y s (γ + δ) = torusChar x y s γ * torusChar x y s δ := by
  rw [torusChar, torusChar, torusChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finsupp.add_apply, zpow_add₀ (hv b)]

theorem torusChar_neg (γ : Wt n) : torusChar x y s (-γ) = (torusChar x y s γ)⁻¹ := by
  rw [torusChar, torusChar, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finsupp.neg_apply, zpow_neg]

theorem torusChar_sub (hv : ∀ b, charVal x y s b ≠ 0) (γ δ : Wt n) :
    torusChar x y s (γ - δ) = torusChar x y s γ / torusChar x y s δ := by
  rw [sub_eq_add_neg γ δ, torusChar_add hv, torusChar_neg, div_eq_mul_inv]

theorem torusChar_zsmul (k : ℤ) (γ : Wt n) :
    torusChar x y s (k • γ) = torusChar x y s γ ^ k := by
  rw [torusChar, torusChar, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem torusChar_zero : torusChar x y s (0 : Wt n) = 1 := by
  simp [torusChar]

theorem torusChar_sum (hv : ∀ b, charVal x y s b ≠ 0) {ι : Type*} (t : Finset ι)
    (f : ι → Wt n) : torusChar x y s (∑ i ∈ t, f i) = ∏ i ∈ t, torusChar x y s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, torusChar_zero]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, torusChar_add hv, ih]

theorem torusChar_single (b : GBasis n) :
    torusChar x y s (Finsupp.single b 1) = charVal x y s b := by
  rw [torusChar, Finset.prod_eq_single b]
  · rw [Finsupp.single_eq_same, zpow_one]
  · intro c _ hc
    rw [Finsupp.single_eq_of_ne hc, zpow_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem torusChar_tt (hv : ∀ b, charVal x y s b ≠ 0) (i j : Fin n) :
    torusChar x y s (tt i j) = s / y i * (1 / x j) := by
  rw [tt, torusChar_add hv, row, col, torusChar_single, torusChar_single]
  rfl

theorem torusChar_bet : torusChar x y s (bet : Wt n) = s := by
  rw [bet, torusChar_single]
  rfl

theorem torusChar_hookLp (hx : ∀ j, x j ≠ 0) (hy : ∀ i, y i ≠ 0) (hs : s ≠ 0) :
    torusChar x y s (hookLp n) = s * ((∏ i, x i) * ∏ i, y i)⁻¹ := by
  have hv := charVal_ne_zero hx hy hs
  have hX : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  have hY : ∏ i, y i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hy i
  rw [hookLp, torusChar_sub hv, torusChar_zsmul, torusChar_bet, torusChar_sum hv]
  simp only [torusChar_tt hv]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow]
  rw [zpow_sub_one₀ hs, zpow_natCast]
  field_simp

theorem inv_diagonal_of_ne_zero (x : Fin n → ℂ) (hx : ∀ j, x j ≠ 0) :
    (Matrix.diagonal x)⁻¹ = Matrix.diagonal fun j => (x j)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  simp [hx]

/-- **The weights of `𝕍'` are the weights of the diagonal torus** (§54.1 item 1). For `x`, `y`
without zero entries and `s ≠ 0`, the element `(diag x, diag y, s)` multiplies the coordinate `m`
of `𝕍'` by the character `torusChar x y s` at its weight `wP m`. By hand: `A_ij` is multiplied by
`s y_i⁻¹ x_j⁻¹`, `B_ji` by `x_j y_i` and `B_p` by `s⁻¹ ∏x ∏y`. -/
theorem actP_diagonal (hx : ∀ j, x j ≠ 0) (hy : ∀ i, y i ≠ 0) (hs : s ≠ 0) (z : Coord n → ℂ)
    (m : Coord n) :
    actP (Matrix.diagonal x) (Matrix.diagonal y) s z m = torusChar x y s (wP m) * z m := by
  have hv := charVal_ne_zero hx hy hs
  cases m with
  | A i j =>
    show (s • ((Matrix.diagonal y)⁻¹ * matAP z * (Matrix.diagonal x)⁻¹)) i j =
      torusChar x y s (tt i j) * z (.A i j)
    rw [inv_diagonal_of_ne_zero y hy, inv_diagonal_of_ne_zero x hx, torusChar_tt hv,
      Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    show s * ((y i)⁻¹ * z (.A i j) * (x j)⁻¹) = s / y i * (1 / x j) * z (.A i j)
    ring
  | B j i =>
    show (Matrix.diagonal x * matBP z * Matrix.diagonal y) j i =
      torusChar x y s (bet - tt i j) * z (.B j i)
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, torusChar_sub hv, torusChar_bet,
      torusChar_tt hv]
    show x j * z (.B j i) * y i = s / (s / y i * (1 / x j)) * z (.B j i)
    have := hx j
    have := hy i
    field_simp
  | Bp =>
    show s⁻¹ * (Matrix.diagonal x * Matrix.diagonal y).det * z .Bp =
      torusChar x y s (-hookLp n) * z .Bp
    rw [torusChar_neg, torusChar_hookLp hx hy hs, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal]
    simp only [mul_inv, inv_inv]

/-- **The weights of `V'_n ⊕ ℂ` are the weights of the diagonal torus** (§54.1 item 1). For `x`,
`y` without zero entries and `s ≠ 0`, the element `(diag x, diag y, s)` multiplies the coordinate
`m` of `V'_n ⊕ ℂ` by the character `torusChar x y s` at its weight `wY m`. By hand, `a_p` is
multiplied by `s² (∏x ∏y)⁻¹`, the value of the character at `hookLp n + bet`. -/
theorem actY_diagonal (hx : ∀ j, x j ≠ 0) (hy : ∀ i, y i ≠ 0) (hs : s ≠ 0) (z : YCoord n → ℂ)
    (m : YCoord n) :
    actY (Matrix.diagonal x) (Matrix.diagonal y) s z m = torusChar x y s (wY m) * z m := by
  have hv := charVal_ne_zero hx hy hs
  cases m with
  | ap =>
    show s ^ 2 * ((Matrix.diagonal x * Matrix.diagonal y).det)⁻¹ * z .ap =
      torusChar x y s (hookLp n + bet) * z .ap
    rw [torusChar_add hv, torusChar_hookLp hx hy hs, torusChar_bet, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal]
    ring
  | c m => exact actP_diagonal hx hy hs (fun m' => z (.c m')) m

end Torus

/-! ## The reversal of `ZetaReversal.lean` -/

/-- The reversal permutation matrix `J`: `J i j = 1` if `j = i.rev`, and `0` otherwise. -/
def revMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun i j => if j = i.rev then 1 else 0

theorem revMat_mul_apply (M : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) :
    (revMat n * M) i k = M i.rev k := by
  simp [revMat, Matrix.mul_apply, ite_mul]

theorem mul_revMat_apply (M : Matrix (Fin n) (Fin n) ℂ) (i k : Fin n) :
    (M * revMat n) i k = M i k.rev := by
  simp only [revMat, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k.rev]
  · rw [if_pos (Fin.rev_rev k).symm]
  · intro b _ hb
    rw [if_neg]
    rintro rfl
    exact hb (Fin.rev_rev b).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem revMat_mul_self : revMat n * revMat n = 1 := by
  ext i k
  rw [revMat_mul_apply]
  simp only [revMat, Fin.rev_rev, Matrix.one_apply]
  by_cases hik : i = k
  · subst hik
    simp
  · rw [if_neg (Ne.symm hik), if_neg hik]

theorem revMat_inv : (revMat n)⁻¹ = revMat n := Matrix.inv_eq_left_inv revMat_mul_self

/-- The reversal permutation matrix `J = revMat n` (with `J² = 1`) has `det(J)² = 1`. -/
theorem revMat_det_sq : (revMat n).det ^ 2 = 1 := by
  rw [sq, ← Matrix.det_mul, revMat_mul_self, Matrix.det_one]

/-- **The reversal is a group element** (§54.1 item 1). The renaming `Reversal.revE` of
`ZetaReversal.lean` (`A_ij ↦ A_{j.rev, i.rev}`, `B_ji ↦ B_{i.rev, j.rev}`, `B_p ↦ B_p`), used by
`classPReversal`, acts on points as the element `(J, J, 1)` followed by the transposition, where
`J = revMat n` is the reversal permutation matrix. -/
theorem revE_eq_trP_actP (y : Coord n → ℂ) :
    (fun m => y (Reversal.revE m)) = trP (actP (revMat n) (revMat n) 1 y) := by
  funext m
  cases m with
  | A i j =>
    show y (.A j.rev i.rev) = ((1 : ℂ) • ((revMat n)⁻¹ * matAP y * (revMat n)⁻¹)) j i
    rw [revMat_inv, one_smul, mul_revMat_apply, revMat_mul_apply]
    rfl
  | B j i =>
    show y (.B i.rev j.rev) = (revMat n * matBP y * revMat n) i j
    rw [mul_revMat_apply, revMat_mul_apply]
    rfl
  | Bp =>
    show y .Bp = (1 : ℂ)⁻¹ * (revMat n * revMat n).det * y .Bp
    rw [revMat_mul_self, Matrix.det_one, inv_one, one_mul, one_mul]

/-- **The reversal is a group element, on coordinate rings** (§54.1 item 1). The renaming
`rename Reversal.revE` used by `classPReversal` is the substitution `trHomP` followed by
`actHomP J J 1`, where `J = revMat n`. -/
theorem rename_revE_eq :
    (rename (Reversal.revE (n := n)) : MvPolynomial (Coord n) ℂ →ₐ[ℂ] MvPolynomial (Coord n) ℂ) =
      (actHomP (revMat n) (revMat n) 1).comp trHomP := by
  apply AlgHom.ext
  intro f
  apply MvPolynomial.funext
  intro y
  rw [AlgHom.comp_apply, eval_actHomP, eval_trHomP, ← revE_eq_trP_actP]
  exact eval_rename _ _ _

end

end Group

end Zeta

end UnionCorr
