import StanleyConj.JackLimitInt

/-!
# Elements of `ℚ(q, t)` regular at `q = t = 0`

An element `x ∈ ℚ(q, t)` is *regular at `q = t = 0` with value `c ∈ ℚ`* (`MacZero.HasRes x c`)
if `x r = p` for polynomials `p, r ∈ ℚ[q, t]` with `r(0, 0) ≠ 0` and `p(0, 0) = c r(0, 0)`. The
value is unique (`MacZero.HasRes.unique`). The regular elements form the subring
`MacZero.regSub` of `ℚ(q, t)` (the image of the localization of `ℚ[q, t]` at the maximal ideal
`(q, t)`), and the value is a ring homomorphism `MacZero.resHom : regSub →+* ℚ`.

* `MacZero.hasRes_one_sub`: `1 - q^a t^b` has value `1` for `(a, b) ≠ (0, 0)`.
* `MacZero.hasRes_macWeight`: the weight `z_ρ Π_k ((1 - q^k)/(1 - t^k))^{m_k(ρ)}` of the
  Macdonald scalar product (Macdonald VI (1.5)) has value `z_ρ`, the weight of the Hall scalar
  product (Macdonald I (4.7)).
* `MacZero.hasRes_macC`: `c_λ(q, t) = Π_{c ∈ λ} (1 - q^{a(c)} t^{l(c)+1})` (Macdonald VI (8.1))
  has value `1`.
* `MacZero.isReg_of_mulVec_eq`: Cramer's rule over the regular elements. If `A w = c` with `A`
  and `c` regular and the value of `det A` nonzero, then `w` is regular.
* `MacZero.resSym f`: the coefficientwise value of a symmetric function `f` over `ℚ(q, t)` whose
  `p_ρ`-coefficients are regular (`MacZero.RegSym f`). On such functions it is a ring
  homomorphism (`MacZero.resSym_mul`).

This file and `MacAtZero.lean` repeat the argument of the Jack limit (`JackLimitDefs.lean`,
`JackLimitInt.lean`) at the point `q = t = 0` in place of `q = 1 + α ε`, `t = 1 + ε`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (1.5),
p. 306, VI (8.1), p. 352, I (4.7), p. 64. The lemmas are elementary and proved here.
-/

open MvPolynomial

noncomputable section

namespace MacZero

/-- `ℚ[q, t]`. -/
abbrev Pol := MvPolynomial (Fin 2) ℚ

/-- `x ∈ ℚ(q, t)` is regular at `q = t = 0` with value `c`: there are `p, r ∈ ℚ[q, t]` with
`r(0, 0) ≠ 0`, `x r = p` and `p(0, 0) = c r(0, 0)`. -/
def HasRes (x : QQt) (c : ℚ) : Prop :=
  ∃ p r : Pol, constantCoeff r ≠ 0 ∧ x * algebraMap Pol QQt r = algebraMap Pol QQt p ∧
    constantCoeff p = c * constantCoeff r

/-- `x ∈ ℚ(q, t)` is regular at `q = t = 0`. -/
def IsReg (x : QQt) : Prop := ∃ c, HasRes x c

/-- An element that is regular at `q = t = 0` with some value is regular at `q = t = 0`. -/
theorem HasRes.isReg {x : QQt} {c : ℚ} (h : HasRes x c) : IsReg x := ⟨c, h⟩

theorem algebraMap_pol_injective : Function.Injective (algebraMap Pol QQt) :=
  IsFractionRing.injective Pol QQt

/-- The value at `q = t = 0` is unique: from `x r = p` and `x r' = p'` follows `p r' = p' r` in
`ℚ[q, t]`, and the constant terms give `c r(0,0) r'(0,0) = d r'(0,0) r(0,0)`. -/
theorem HasRes.unique {x : QQt} {c d : ℚ} (h : HasRes x c) (h' : HasRes x d) : c = d := by
  obtain ⟨p, r, hr, e, hc⟩ := h
  obtain ⟨p', r', hr', e', hd⟩ := h'
  have hpol : p * r' = p' * r := by
    apply algebraMap_pol_injective
    rw [map_mul, map_mul, ← e, ← e']
    ring
  have h2 := congrArg constantCoeff hpol
  rw [map_mul, map_mul, hc, hd] at h2
  have h3 : (c - d) * (constantCoeff r * constantCoeff r') = 0 := by linear_combination h2
  exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero hr hr'))

open Classical in
/-- The value at `q = t = 0` of a regular element, and `0` for any other element. -/
def res (x : QQt) : ℚ := if h : IsReg x then h.choose else 0

/-- A regular element `x` has value `res x` at `q = t = 0`. -/
theorem hasRes_res {x : QQt} (h : IsReg x) : HasRes x (res x) := by
  rw [res, dif_pos h]
  exact h.choose_spec

/-- If `x` is regular at `q = t = 0` with value `c`, then `res x = c`. -/
theorem HasRes.res_eq {x : QQt} {c : ℚ} (h : HasRes x c) : res x = c :=
  (hasRes_res h.isReg).unique h

/-! ### Polynomials, constants, ring operations -/

/-- A polynomial `p` has value `p(0, 0)`. -/
theorem hasRes_algebraMap (p : Pol) : HasRes (algebraMap Pol QQt p) (constantCoeff p) :=
  ⟨p, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one], by rw [map_one, mul_one]⟩

/-- The constant polynomial `c ∈ ℚ[q, t]` and the rational number `c` have the same image in
`ℚ(q, t)`. -/
theorem algebraMap_C (c : ℚ) : algebraMap Pol QQt (C c) = algebraMap ℚ QQt c :=
  RingHom.congr_fun (RingHom.ext_rat ((algebraMap Pol QQt).comp C) (algebraMap ℚ QQt)) c

/-- A rational number `c ∈ ℚ(q, t)` is regular at `q = t = 0` with value `c`. -/
theorem hasRes_rat (c : ℚ) : HasRes (algebraMap ℚ QQt c) c := by
  have h := hasRes_algebraMap (C c)
  rwa [constantCoeff_C, algebraMap_C] at h

theorem hasRes_zero : HasRes 0 0 := by simpa using hasRes_rat 0

theorem hasRes_one : HasRes 1 1 := by simpa using hasRes_rat 1

theorem hasRes_natCast (n : ℕ) : HasRes (n : QQt) (n : ℚ) := by simpa using hasRes_rat n

theorem hasRes_intCast (n : ℤ) : HasRes (n : QQt) (n : ℚ) := by simpa using hasRes_rat n

/-- The value of `0` at `q = t = 0` is `0`. -/
theorem res_zero : res 0 = 0 := hasRes_zero.res_eq

/-- The value of `1` at `q = t = 0` is `1`. -/
theorem res_one : res 1 = 1 := hasRes_one.res_eq

/-- If `x` and `y` are regular at `q = t = 0` with values `c` and `d`, then `x + y` is regular
with value `c + d`. -/
theorem HasRes.add {x y : QQt} {c d : ℚ} (hx : HasRes x c) (hy : HasRes y d) :
    HasRes (x + y) (c + d) := by
  obtain ⟨p, r, hr, e, hc⟩ := hx
  obtain ⟨p', r', hr', e', hd⟩ := hy
  refine ⟨p * r' + p' * r, r * r', by rw [map_mul]; exact mul_ne_zero hr hr', ?_, ?_⟩
  · simp only [map_add, map_mul]
    rw [← e, ← e']
    ring
  · simp only [map_add, map_mul]
    rw [hc, hd]
    ring

/-- If `x` and `y` are regular at `q = t = 0` with values `c` and `d`, then `x y` is regular
with value `c d`. -/
theorem HasRes.mul {x y : QQt} {c d : ℚ} (hx : HasRes x c) (hy : HasRes y d) :
    HasRes (x * y) (c * d) := by
  obtain ⟨p, r, hr, e, hc⟩ := hx
  obtain ⟨p', r', hr', e', hd⟩ := hy
  refine ⟨p * p', r * r', by rw [map_mul]; exact mul_ne_zero hr hr', ?_, ?_⟩
  · simp only [map_mul]
    rw [← e, ← e']
    ring
  · simp only [map_mul]
    rw [hc, hd]
    ring

/-- If `x` is regular at `q = t = 0` with value `c`, then `-x` is regular with value `-c`. -/
theorem HasRes.neg {x : QQt} {c : ℚ} (hx : HasRes x c) : HasRes (-x) (-c) := by
  obtain ⟨p, r, hr, e, hc⟩ := hx
  refine ⟨-p, r, hr, ?_, ?_⟩
  · rw [map_neg, ← e]
    ring
  · rw [map_neg, hc]
    ring

/-- If `x` and `y` are regular at `q = t = 0` with values `c` and `d`, then `x - y` is regular
with value `c - d`. -/
theorem HasRes.sub {x y : QQt} {c d : ℚ} (hx : HasRes x c) (hy : HasRes y d) :
    HasRes (x - y) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

/-- An element with nonzero value is invertible, and the inverse has the inverse value. -/
theorem HasRes.inv {x : QQt} {c : ℚ} (hx : HasRes x c) (hc0 : c ≠ 0) : HasRes x⁻¹ c⁻¹ := by
  obtain ⟨p, r, hr, e, hc⟩ := hx
  have hp : constantCoeff p ≠ 0 := by
    rw [hc]
    exact mul_ne_zero hc0 hr
  have hp' : algebraMap Pol QQt p ≠ 0 := by
    intro h0
    apply hp
    rw [algebraMap_pol_injective (h0.trans (map_zero _).symm), map_zero]
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact hp' e.symm
  refine ⟨r, p, hp, ?_, ?_⟩
  · rw [← e, inv_mul_cancel_left₀ hx0]
  · rw [hc, inv_mul_cancel_left₀ hc0]

/-- If `x` and `y` are regular at `q = t = 0` with values `c` and `d ≠ 0`, then `x / y` is
regular with value `c / d`. -/
theorem HasRes.div {x y : QQt} {c d : ℚ} (hx : HasRes x c) (hy : HasRes y d) (hd : d ≠ 0) :
    HasRes (x / y) (c / d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv hd)

/-- If `x` is regular at `q = t = 0` with value `c`, then `x^n` is regular with value `c^n`. -/
theorem HasRes.pow {x : QQt} {c : ℚ} (hx : HasRes x c) (n : ℕ) : HasRes (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using hasRes_one
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hx

/-- If `f b` is regular at `q = t = 0` with value `g b` for every `b ∈ s`, then `Σ_{b ∈ s} f b`
is regular with value `Σ_{b ∈ s} g b`. -/
theorem hasRes_sum {β : Type*} (s : Finset β) {f : β → QQt} {g : β → ℚ}
    (h : ∀ b ∈ s, HasRes (f b) (g b)) : HasRes (∑ b ∈ s, f b) (∑ b ∈ s, g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRes_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem hasRes_prod {β : Type*} (s : Finset β) {f : β → QQt} {g : β → ℚ}
    (h : ∀ b ∈ s, HasRes (f b) (g b)) : HasRes (∏ b ∈ s, f b) (∏ b ∈ s, g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRes_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The sum of two elements regular at `q = t = 0` is regular. -/
theorem IsReg.add {x y : QQt} (hx : IsReg x) (hy : IsReg y) : IsReg (x + y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  exact (hc.add hd).isReg

/-- The product of two elements regular at `q = t = 0` is regular. -/
theorem IsReg.mul {x y : QQt} (hx : IsReg x) (hy : IsReg y) : IsReg (x * y) := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨d, hd⟩ := hy
  exact (hc.mul hd).isReg

/-- The negative of an element regular at `q = t = 0` is regular. -/
theorem IsReg.neg {x : QQt} (hx : IsReg x) : IsReg (-x) := by
  obtain ⟨c, hc⟩ := hx
  exact hc.neg.isReg

/-- A finite sum of elements regular at `q = t = 0` is regular. -/
theorem isReg_sum {β : Type*} (s : Finset β) {f : β → QQt} (h : ∀ b ∈ s, IsReg (f b)) :
    IsReg (∑ b ∈ s, f b) := by
  classical
  choose g hg using h
  exact (hasRes_sum s (g := fun b => if hb : b ∈ s then g b hb else 0)
    fun b hb => by simpa [dif_pos hb] using hg b hb).isReg

theorem hasRes_zero_iff {x : QQt} {c : ℚ} (h : HasRes x c) (hx : x = 0) : c = 0 := by
  subst hx
  exact h.unique hasRes_zero

/-! ### `q`, `t` and the factors `1 - q^a t^b` -/

theorem hasRes_macQ : HasRes macQ 0 := by
  have h := hasRes_algebraMap (X 0)
  rwa [constantCoeff_X] at h

theorem hasRes_macT : HasRes macT 0 := by
  have h := hasRes_algebraMap (X 1)
  rwa [constantCoeff_X] at h

/-- `1 - q^a t^b` has value `1` for `(a, b) ≠ (0, 0)`. -/
theorem hasRes_one_sub (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) : HasRes (1 - macQ ^ a * macT ^ b) 1 := by
  have h1 := hasRes_one.sub ((hasRes_macQ.pow a).mul (hasRes_macT.pow b))
  have e : (1 : ℚ) - (0 : ℚ) ^ a * (0 : ℚ) ^ b = 1 := by
    rcases h with ha | hb
    · rw [zero_pow ha, zero_mul, sub_zero]
    · rw [zero_pow hb, mul_zero, sub_zero]
  rwa [e] at h1

/-- The weight `z_ρ Π_k ((1 - q^k)/(1 - t^k))^{m_k(ρ)}` of the Macdonald scalar product (VI (1.5),
p. 306) has value `z_ρ`, the weight of the Hall scalar product (I (4.7), p. 64). -/
theorem hasRes_macWeight (ρ : PowType) :
    HasRes (SymFun.macWeight macQ macT ρ) (ρ.zee : ℚ) := by
  have hk : ∀ k : ℕ+, HasRes ((1 - macQ ^ (k : ℕ)) / (1 - macT ^ (k : ℕ))) 1 := by
    intro k
    have h1 := hasRes_one_sub (k : ℕ) 0 (Or.inl k.ne_zero)
    have h2 := hasRes_one_sub 0 (k : ℕ) (Or.inr k.ne_zero)
    simp only [pow_zero, mul_one, one_mul] at h1 h2
    simpa using h1.div h2 one_ne_zero
  unfold SymFun.macWeight
  have h := (hasRes_natCast ρ.zee).mul (hasRes_prod ρ.support fun k _ => (hk k).pow (ρ k))
  simpa [Finsupp.prod] using h

/-- `c_λ(q, t) = Π_{c ∈ λ} (1 - q^{a(c)} t^{l(c)+1})` has value `1`. -/
theorem hasRes_macC (lam : YoungDiagram) : HasRes (SymFun.macC macQ macT lam) 1 := by
  unfold SymFun.macC SymFun.macLower
  simpa using hasRes_prod lam.cells fun c _ =>
    hasRes_one_sub (lam.arm c) (lam.leg c + 1) (Or.inr (Nat.succ_ne_zero _))

/-! ### The subring of regular elements -/

/-- The regular elements at `q = t = 0`, a subring of `ℚ(q, t)`. -/
def regSub : Subring QQt where
  carrier := {x | IsReg x}
  mul_mem' := fun ha hb => IsReg.mul ha hb
  one_mem' := hasRes_one.isReg
  add_mem' := fun ha hb => IsReg.add ha hb
  zero_mem' := hasRes_zero.isReg
  neg_mem' := fun ha => IsReg.neg ha

theorem mem_regSub {x : QQt} : x ∈ regSub ↔ IsReg x := Iff.rfl

/-- The value at `q = t = 0`, as a ring homomorphism on the regular elements. -/
def resHom : regSub →+* ℚ where
  toFun x := res x
  map_one' := res_one
  map_mul' x y := ((hasRes_res (mem_regSub.1 x.2)).mul (hasRes_res (mem_regSub.1 y.2))).res_eq
  map_zero' := res_zero
  map_add' x y := ((hasRes_res (mem_regSub.1 x.2)).add (hasRes_res (mem_regSub.1 y.2))).res_eq

/-! ### Matrices with regular entries -/

section Matrices

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A matrix with regular entries, as a matrix over the regular elements. -/
def toRegMat (A : Matrix m m QQt) (hA : ∀ i j, IsReg (A i j)) : Matrix m m regSub :=
  fun i j => ⟨A i j, hA i j⟩

theorem mapMatrix_toRegMat (A : Matrix m m QQt) (hA : ∀ i j, IsReg (A i j)) :
    regSub.subtype.mapMatrix (toRegMat A hA) = A := by
  ext i j
  rfl

/-- The determinant of a matrix with regular entries is regular, and its value is the
determinant of the matrix of values. -/
theorem hasRes_det (A : Matrix m m QQt) (hA : ∀ i j, IsReg (A i j)) :
    HasRes A.det (A.map res).det := by
  have h1 : A.det = regSub.subtype (toRegMat A hA).det := by
    rw [RingHom.map_det, mapMatrix_toRegMat]
  have h2 : resHom.mapMatrix (toRegMat A hA) = A.map res := by
    ext i j
    rfl
  have h3 : HasRes A.det (resHom (toRegMat A hA).det) := by
    rw [h1]
    exact hasRes_res (mem_regSub.1 ((toRegMat A hA).det).2)
  rwa [RingHom.map_det, h2] at h3

/-- **Cramer's rule over the regular elements.** If `A w = c`, where `A` and `c` are regular and
the value of `det A` is nonzero, then `w` is regular: `w = (det A)⁻¹ adj(A) c`. -/
theorem isReg_of_mulVec_eq (A : Matrix m m QQt) (hA : ∀ i j, IsReg (A i j))
    (hdet : (A.map res).det ≠ 0) {w c : m → QQt} (hc : ∀ i, IsReg (c i))
    (hw : A.mulVec w = c) (i : m) : IsReg (w i) := by
  have hd := hasRes_det A hA
  have hdet0 : A.det ≠ 0 := fun h => hdet (hasRes_zero_iff hd h)
  have hadj : ∀ i j, IsReg (A.adjugate i j) := by
    intro i j
    have h : A.adjugate = regSub.subtype.mapMatrix (toRegMat A hA).adjugate := by
      rw [RingHom.map_adjugate, mapMatrix_toRegMat]
    rw [h]
    exact mem_regSub.1 ((toRegMat A hA).adjugate i j).2
  have key : A.adjugate.mulVec c = A.det • w := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    funext j
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
  have hwi : w i = (A.det)⁻¹ * A.adjugate.mulVec c i := by
    rw [key, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hdet0]
  rw [hwi]
  refine (hd.inv hdet).isReg.mul ?_
  show IsReg (∑ j, A.adjugate i j * c j)
  exact isReg_sum _ fun j _ => (hadj i j).mul (hc j)

end Matrices

/-! ### Symmetric functions with regular coefficients -/

/-- All `p_ρ`-coefficients of `f` are regular at `q = t = 0`. -/
def RegSym (f : SymFun QQt) : Prop := ∀ ρ, IsReg (coeff ρ f)

/-- The coefficientwise value at `q = t = 0` of a symmetric function over `ℚ(q, t)`. -/
def resSym (f : SymFun QQt) : SymFun ℚ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange res res_zero (AddMonoidAlgebra.coeff f))

/-- The coefficient of `p_ρ` in `resSym f` is the value `res` at `q = t = 0` of the coefficient
of `p_ρ` in `f`. -/
theorem coeff_resSym (f : SymFun QQt) (ρ : PowType) :
    coeff ρ (resSym f) = res (coeff ρ f) := rfl

/-- Every `p_ρ` with a nonzero coefficient in `resSym f` has a nonzero coefficient in `f`. -/
theorem support_resSym_subset (f : SymFun QQt) : (resSym f).support ⊆ f.support := by
  intro ρ hρ
  rw [mem_support_iff] at hρ ⊢
  intro h0
  apply hρ
  rw [coeff_resSym, h0, res_zero]

/-- If `f` and `g` have `p_ρ`-coefficients regular at `q = t = 0`, so does `f + g`. -/
theorem RegSym.add {f g : SymFun QQt} (hf : RegSym f) (hg : RegSym g) : RegSym (f + g) := by
  intro ρ
  rw [coeff_add]
  exact (hf ρ).add (hg ρ)

/-- If `f` and `g` have `p_ρ`-coefficients regular at `q = t = 0`, so does `f g`. -/
theorem RegSym.mul {f g : SymFun QQt} (hf : RegSym f) (hg : RegSym g) : RegSym (f * g) := by
  classical
  intro ρ
  rw [coeff_mul]
  exact isReg_sum _ fun x _ => (hf x.1).mul (hg x.2)

/-- If `c ∈ ℚ(q, t)` is regular at `q = t = 0` and `f` has regular `p_ρ`-coefficients, then
`c f` has regular `p_ρ`-coefficients. -/
theorem RegSym.smul {c : QQt} {f : SymFun QQt} (hc : IsReg c) (hf : RegSym f) :
    RegSym (c • f) := by
  intro ρ
  rw [coeff_smul, smul_eq_mul]
  exact hc.mul (hf ρ)

theorem regSym_sum {β : Type*} (s : Finset β) {f : β → SymFun QQt}
    (h : ∀ b ∈ s, RegSym (f b)) : RegSym (∑ b ∈ s, f b) := by
  intro ρ
  rw [coeff_sum]
  exact isReg_sum s fun b hb => h b hb ρ

/-- `resSym` is multiplicative on symmetric functions with regular coefficients. -/
theorem resSym_mul {f g : SymFun QQt} (hf : RegSym f) (hg : RegSym g) :
    resSym (f * g) = resSym f * resSym g := by
  classical
  ext ρ
  rw [coeff_resSym, coeff_mul, coeff_mul]
  refine (hasRes_sum _ fun x _ =>
    (hasRes_res (hf x.1)).mul (hasRes_res (hg x.2))).res_eq.trans ?_
  rfl

/-- A symmetric function with rational coefficients has regular coefficients. -/
theorem regSym_map_rat (f : SymFun ℚ) : RegSym (MvPolynomial.map (algebraMap ℚ QQt) f) := by
  intro ρ
  rw [coeff_map]
  exact (hasRes_rat _).isReg

/-- The value of a symmetric function with rational coefficients is the same function. -/
theorem resSym_map_rat (f : SymFun ℚ) : resSym (MvPolynomial.map (algebraMap ℚ QQt) f) = f := by
  ext ρ
  rw [coeff_resSym, coeff_map]
  exact (hasRes_rat _).res_eq

end MacZero

end
