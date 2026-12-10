import StanleyConj.JackLimitDefs

/-!
# The coefficients of a Macdonald family are integral at the Jack limit

This file shows that the Macdonald polynomials `P_λ(q, t)` have a limit at `q = 1 + α ε`,
`t = 1 + ε`, `ε → 0`, taken algebraically with the notation of `JackLimitDefs.lean`, and that the
limits form a Jack family. Macdonald VI §10 (pp. 378–379) obtains this from the tableau formula
VI (7.13'), and here the proof uses linear algebra (Cramer's rule).

`JackLimit.int_macP`: after `ι` (`q ↦ 1 + α ε`, `t ↦ 1 + ε`) every `p_ρ`-coefficient of `P_λ(q, t)`
has no negative power of `ε`. Proof: `P_λ = m_λ + Σ_{μ < λ} u_μ m_μ` (`IsOrthoTriangular`,
`JackLimit.eq_mQ_add_sum`), and `P_λ` is orthogonal to every `m_ν` with `ν < λ`, since `m_ν` is a
combination of the `P_μ` with `μ ≤ ν` (`SymFun.mem_span_of_monCoeff`). So `G u = −b` with
`G_{νμ} = ⟨m_ν, m_μ⟩_{q,t}` and `b_ν = ⟨m_ν, m_λ⟩_{q,t}` (`ν, μ < λ`). The `p`-coefficients of the
`m_μ` are rational (`JackLimit.mQ` is the image of `m_μ` over `ℚ`), and the Macdonald weights are
integral with residue the Jack weights (`macWeight_limit`). So `ι(G)` is integral with residue the
Jack Gram matrix `G^J` of the residues of the `m_μ`. `det G^J ≠ 0`: the Jack scalar product over
`ℚ(α)` is anisotropic (`JackLimit.jackForm_anisotropic`; clear denominators and evaluate at the
rational points `α > 0`), and the residues of the `m_μ` are linearly independent, since their
coefficient of `m_ν` is `δ_{νμ}`. Hence `det ι(G)` is a unit of the integral elements
(`IsInt.inv`), and Cramer's rule (`JackLimit.isInt_of_mulVec_eq`) shows that the `ι(u_μ)` are
integral.

`JackLimit.isJackP_limit`: the residues form a Jack family. Homogeneity, monicity and triangularity
pass to residues coefficientwise (the coefficient of `m_μ` is a combination of the
`p_ρ`-coefficients with rational coefficients, `JackLimit.monCoeff_resSym`), and orthogonality is
the residue of the Macdonald orthogonality (`JackLimit.macForm_resSym`, `macWeight_limit`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (7.13'),
p. 346, VI (10.13), (10.14), p. 379.
-/

open MvPolynomial

noncomputable section

namespace JackLimit

/-! ### The integral elements of `ℚ(α)((ε))` -/

theorem isInt_zero : IsInt 0 := by
  intro n _
  exact HahnSeries.coeff_zero

theorem isInt_one : IsInt 1 := by
  intro n hn
  rw [HahnSeries.coeff_one, if_neg hn.ne]

/-- The negative of an integral element is integral. -/
theorem IsInt.neg {x : L} (hx : IsInt x) : IsInt (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, hx n hn, neg_zero]

/-- The residue of `0` is `0`. -/
theorem res_zero : res 0 = 0 := HahnSeries.coeff_zero

/-- The residue of `1` is `1`. -/
theorem res_one : res 1 = 1 := by
  rw [res, HahnSeries.coeff_one, if_pos rfl]

theorem res_sum {κ : Type*} (s : Finset κ) (f : κ → L) :
    res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, res_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, res_add, ih]

theorem isInt_sum {κ : Type*} (s : Finset κ) {f : κ → L} (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isInt_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The subring of integral elements of `ℚ(α)((ε))`. -/
def intSub : Subring L where
  carrier := {x | IsInt x}
  mul_mem' ha hb := IsInt.mul ha hb
  one_mem' := isInt_one
  add_mem' ha hb := IsInt.add ha hb
  zero_mem' := isInt_zero
  neg_mem' ha := IsInt.neg ha

/-- The residue, as a ring homomorphism on the integral elements. -/
def resHom : intSub →+* K where
  toFun x := res (x : L)
  map_one' := res_one
  map_mul' x y := res_mul x.2 y.2
  map_zero' := res_zero
  map_add' x y := res_add x y

/-! ### Matrices with integral entries -/

section Matrices

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A matrix with integral entries, as a matrix over the integral elements. -/
def toIntMat (A : Matrix m m L) (hA : ∀ i j, IsInt (A i j)) : Matrix m m intSub :=
  fun i j => ⟨A i j, hA i j⟩

theorem mapMatrix_toIntMat (A : Matrix m m L) (hA : ∀ i j, IsInt (A i j)) :
    intSub.subtype.mapMatrix (toIntMat A hA) = A := by
  ext i j
  rfl

/-- The determinant of a matrix with integral entries is integral, and its residue is the
determinant of the residue matrix. -/
theorem det_isInt (A : Matrix m m L) (hA : ∀ i j, IsInt (A i j)) :
    IsInt A.det ∧ res A.det = (A.map res).det := by
  have h1 : A.det = intSub.subtype (toIntMat A hA).det := by
    rw [RingHom.map_det, mapMatrix_toIntMat]
  have h2 : resHom.mapMatrix (toIntMat A hA) = A.map res := by
    ext i j
    rfl
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact ((toIntMat A hA).det).2
  · rw [h1, ← h2, ← RingHom.map_det]
    rfl

/-- **Cramer's rule over the integral elements.** If `A w = c`, where `A` and `c` are integral and
the residue of `det A` is nonzero, then `w` is integral. -/
theorem isInt_of_mulVec_eq (A : Matrix m m L) (hA : ∀ i j, IsInt (A i j))
    (hdet : (A.map res).det ≠ 0) {w c : m → L} (hc : ∀ i, IsInt (c i)) (hw : A.mulVec w = c)
    (i : m) : IsInt (w i) := by
  obtain ⟨hdI, hdR⟩ := det_isInt A hA
  have hres : res A.det ≠ 0 := by
    rw [hdR]
    exact hdet
  have hdet0 : A.det ≠ 0 := fun h => hres (by rw [h, res_zero])
  have hadj : ∀ i j, IsInt (A.adjugate i j) := by
    intro i j
    have h : A.adjugate = intSub.subtype.mapMatrix (toIntMat A hA).adjugate := by
      rw [RingHom.map_adjugate, mapMatrix_toIntMat]
    rw [h]
    exact ((toIntMat A hA).adjugate i j).2
  have key : A.adjugate.mulVec c = A.det • w := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
    funext j
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
  have hwi : w i = (A.det)⁻¹ * A.adjugate.mulVec c i := by
    rw [key, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hdet0]
  rw [hwi]
  refine (IsInt.inv hdI hres).1.mul ?_
  show IsInt (∑ j, A.adjugate i j * c j)
  exact isInt_sum _ fun j _ => (hadj i j).mul (hc j)

end Matrices

/-! ### Rational coefficients and residues of symmetric functions -/

/-- The coefficient of `m_μ` in `c p_ρ` is `c` times a rational number. -/
theorem monCoeff_monomial_eq {F : Type*} [Field F] (φ : ℚ →+* F) (N : ℕ) (μ : YoungDiagram)
    (ρ : PowType) (c : F) :
    SymFun.monCoeff N μ (monomial ρ c : SymFun F) =
      c * φ (SymFun.monCoeff N μ (monomial ρ 1 : SymFun ℚ)) := by
  rw [← SymFun.monCoeff_map φ, map_monomial, map_one, ← SymFun.monCoeff_smul, smul_monomial,
    smul_eq_mul, mul_one]

/-- The coefficient of `m_μ` in `f` is a combination of the `p_ρ`-coefficients of `f` with
rational coefficients. -/
theorem monCoeff_eq_sum {F : Type*} [Field F] (φ : ℚ →+* F) (N : ℕ) (μ : YoungDiagram)
    (f : SymFun F) {s : Finset PowType} (hs : f.support ⊆ s) :
    SymFun.monCoeff N μ f =
      ∑ ρ ∈ s, coeff ρ f * φ (SymFun.monCoeff N μ (monomial ρ 1 : SymFun ℚ)) := by
  conv_lhs => rw [as_sum f]
  rw [SymFun.monCoeff_sum]
  simp only [monCoeff_monomial_eq φ]
  apply Finset.sum_subset hs
  intro ρ _ hρ
  rw [notMem_support_iff.1 hρ, zero_mul]

/-- The `p_ρ`-coefficient of `resSym f` is the residue of `ι` of the `p_ρ`-coefficient of `f`. -/
theorem coeff_resSym (f : SymFun QQt) (ρ : PowType) :
    coeff ρ (resSym f) = res (ι (coeff ρ f)) := rfl

/-- Every `p_ρ` with a nonzero coefficient in `resSym f` has a nonzero coefficient in `f`. -/
theorem support_resSym_subset (f : SymFun QQt) : (resSym f).support ⊆ f.support :=
  Finsupp.support_mapRange (hf := by simp [res])

/-- A combination of the coefficients of an integral `f` with rational coefficients is
integral, and its residue is the same combination of the coefficients of `resSym f`. -/
theorem isInt_sum_rat {f : SymFun QQt} (hf : IntSym f) (s : Finset PowType) (a : PowType → ℚ) :
    IsInt (ι (∑ ρ ∈ s, coeff ρ f * algebraMap ℚ QQt (a ρ))) ∧
      res (ι (∑ ρ ∈ s, coeff ρ f * algebraMap ℚ QQt (a ρ))) =
        ∑ ρ ∈ s, coeff ρ (resSym f) * algebraMap ℚ K (a ρ) := by
  rw [map_sum]
  have hterm : ∀ ρ, IsInt (ι (coeff ρ f * algebraMap ℚ QQt (a ρ))) ∧
      res (ι (coeff ρ f * algebraMap ℚ QQt (a ρ))) =
        coeff ρ (resSym f) * algebraMap ℚ K (a ρ) := by
    intro ρ
    obtain ⟨h1, h2⟩ := isInt_algebraMap_rat (a ρ)
    rw [map_mul]
    exact ⟨(hf ρ).mul h1, by rw [res_mul (hf ρ) h1, h2, coeff_resSym]⟩
  exact ⟨isInt_sum _ fun ρ _ => (hterm ρ).1, by
    rw [res_sum]
    exact Finset.sum_congr rfl fun ρ _ => (hterm ρ).2⟩

/-- For integral `f`, the coefficient of `m_μ` in `f` is integral, and its residue is the
coefficient of `m_μ` in `resSym f`. -/
theorem monCoeff_resSym {f : SymFun QQt} (hf : IntSym f) (N : ℕ) (μ : YoungDiagram) :
    IsInt (ι (SymFun.monCoeff N μ f)) ∧
      res (ι (SymFun.monCoeff N μ f)) = SymFun.monCoeff N μ (resSym f) := by
  rw [monCoeff_eq_sum (algebraMap ℚ QQt) N μ f (Finset.Subset.refl _),
    monCoeff_eq_sum (algebraMap ℚ K) N μ (resSym f) (support_resSym_subset f)]
  exact isInt_sum_rat hf f.support fun ρ => SymFun.monCoeff N μ (monomial ρ 1 : SymFun ℚ)

/-- For integral `f` and `g`, `⟨f, g⟩_{q,t}` is integral, and its residue is
`⟨resSym f, resSym g⟩_α`. -/
theorem macForm_resSym {f g : SymFun QQt} (hf : IntSym f) (hg : IntSym g) :
    IsInt (ι (SymFun.macForm macQ macT f g)) ∧
      res (ι (SymFun.macForm macQ macT f g)) =
        SymFun.jackForm (RatFunc.X : K) (resSym f) (resSym g) := by
  rw [SymFun.jackForm, SymFun.diagForm_eq_sum_of_subset _ (support_resSym_subset f),
    SymFun.macForm, SymFun.diagForm, map_sum]
  have hterm : ∀ ρ, IsInt (ι (coeff ρ f * coeff ρ g * SymFun.macWeight macQ macT ρ)) ∧
      res (ι (coeff ρ f * coeff ρ g * SymFun.macWeight macQ macT ρ)) =
        coeff ρ (resSym f) * coeff ρ (resSym g) * SymFun.jackWeight (RatFunc.X : K) ρ := by
    intro ρ
    obtain ⟨h1, h2⟩ := macWeight_limit ρ
    rw [map_mul, map_mul]
    refine ⟨((hf ρ).mul (hg ρ)).mul h1, ?_⟩
    rw [res_mul ((hf ρ).mul (hg ρ)) h1, res_mul (hf ρ) (hg ρ), h2, coeff_resSym, coeff_resSym]
  exact ⟨isInt_sum _ fun ρ _ => (hterm ρ).1, by
    rw [res_sum]
    exact Finset.sum_congr rfl fun ρ _ => (hterm ρ).2⟩

/-! ### The monomial symmetric functions over `ℚ(q,t)` with rational coefficients -/

/-- `m_μ` over `ℚ(q,t)`, the image of `m_μ` over `ℚ`. -/
def mQ (μ : YoungDiagram) : SymFun QQt :=
  map (algebraMap ℚ QQt) (SymFun.monomialSF μ : SymFun ℚ)

theorem isHomogeneous_mQ (μ : YoungDiagram) : SymFun.IsHomogeneous (mQ μ) μ.size :=
  SymFun.isHomogeneous_map _ (SymFun.isHomogeneous_monomialSF μ)

/-- For `|μ| = n`, the coefficient of `x^μ` in `m_μ` evaluated in `n` variables is `1`. -/
theorem monCoeff_mQ_self {n : ℕ} {μ : YoungDiagram} (hμ : μ.size = n) :
    SymFun.monCoeff n μ (mQ μ) = 1 := by
  subst hμ
  rw [mQ, SymFun.monCoeff_map, SymFun.monCoeff_monomialSF μ μ (YoungDiagram.length_le_size μ),
    if_pos rfl, map_one]

/-- For `|μ| = n`, `ℓ(ν) ≤ n` and `ν ≠ μ`, the coefficient of `x^ν` in `m_μ` evaluated in `n`
variables is `0`. -/
theorem monCoeff_mQ_of_ne {n : ℕ} {μ ν : YoungDiagram} (hμ : μ.size = n) (hν : ν.length ≤ n)
    (hne : ν ≠ μ) : SymFun.monCoeff n ν (mQ μ) = 0 := by
  subst hμ
  rw [mQ, SymFun.monCoeff_map, SymFun.monCoeff_monomialSF μ ν hν, if_neg hne, map_zero]

theorem intSym_mQ (μ : YoungDiagram) : IntSym (mQ μ) := by
  intro ρ
  rw [mQ, coeff_map]
  exact (isInt_algebraMap_rat _).1

/-! ### The Jack scalar product over `ℚ(α)` is anisotropic -/

/-- `z_ρ = Π_k k^{m_k} m_k!` is positive. -/
theorem zee_pos (ρ : PowType) : 0 < ρ.zee := by
  unfold PowType.zee Finsupp.prod
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ =>
    mul_ne_zero (pow_ne_zero _ k.ne_zero) (Nat.factorial_ne_zero _))

/-- The Jack scalar product over `ℚ(α)` is anisotropic. Clearing denominators gives
`Σ_ρ h_ρ² z_ρ α^{ℓ(ρ)} = 0` in `ℚ[α]`, and at every rational `α > 0` each term is
nonnegative, so every `h_ρ` vanishes on `(0, ∞) ∩ ℚ`. -/
theorem jackForm_anisotropic (f : SymFun K) (h : SymFun.jackForm (RatFunc.X : K) f f = 0) :
    f = 0 := by
  classical
  set S := f.support with hSdef
  obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Polynomial ℚ)) (S.image fun ρ => coeff ρ f)
  have hint : ∀ ρ ∈ S, ∃ g : Polynomial ℚ,
      algebraMap (Polynomial ℚ) K g = algebraMap (Polynomial ℚ) K b * coeff ρ f := by
    intro ρ hρ
    obtain ⟨g, hg⟩ := hbint _ (Finset.mem_image_of_mem _ hρ)
    exact ⟨g, by rw [hg, Algebra.smul_def]⟩
  choose! hpol hhpol using hint
  let W : PowType → Polynomial ℚ := fun ρ => (ρ.zee : Polynomial ℚ) * Polynomial.X ^ ρ.length
  have hW : ∀ ρ, algebraMap (Polynomial ℚ) K (W ρ) = SymFun.jackWeight (RatFunc.X : K) ρ := by
    intro ρ
    simp only [W, map_mul, map_natCast, map_pow, RatFunc.algebraMap_X, SymFun.jackWeight]
  have hpoly : ∑ ρ ∈ S, hpol ρ ^ 2 * W ρ = 0 := by
    apply IsFractionRing.injective (Polynomial ℚ) K
    rw [map_zero, map_sum]
    have hexp : ∑ ρ ∈ S, algebraMap (Polynomial ℚ) K (hpol ρ ^ 2 * W ρ) =
        (algebraMap (Polynomial ℚ) K b) ^ 2 * SymFun.jackForm (RatFunc.X : K) f f := by
      rw [SymFun.jackForm, SymFun.diagForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [map_mul, map_pow, hhpol ρ hρ, hW]
      ring
    rw [hexp, h, mul_zero]
  have hWpos : ∀ x : ℚ, 0 < x → ∀ ρ, 0 < (W ρ).eval x := by
    intro x hx ρ
    simp only [W, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact mul_pos (Nat.cast_pos.2 (zee_pos ρ)) (pow_pos hx _)
  have hvanish : ∀ ρ ∈ S, hpol ρ = 0 := by
    intro ρ hρ
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.Ioi_infinite (0 : ℚ))
    intro x hx
    have hx0 : (0 : ℚ) < x := hx
    have hsum := congrArg (Polynomial.eval x) hpoly
    rw [Polynomial.eval_finset_sum, Polynomial.eval_zero] at hsum
    have hnonneg : ∀ ρ' ∈ S, 0 ≤ (hpol ρ' ^ 2 * W ρ').eval x := fun ρ' _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_pow]
      exact mul_nonneg (sq_nonneg _) (hWpos x hx0 ρ').le
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum ρ hρ
    rw [Polynomial.eval_mul, Polynomial.eval_pow] at hterm
    exact Polynomial.IsRoot.def.2 ((pow_eq_zero_iff two_ne_zero).1
      ((mul_eq_zero.1 hterm).resolve_right (hWpos x hx0 ρ).ne'))
  have hb0 : algebraMap (Polynomial ℚ) K b ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective (Polynomial ℚ) K (h0.trans (map_zero _).symm))
  ext ρ
  rw [coeff_zero]
  by_contra hne
  have hρ : ρ ∈ S := mem_support_iff.2 hne
  have hρpol := hhpol ρ hρ
  rw [hvanish ρ hρ, map_zero] at hρpol
  exact hne ((mul_eq_zero.1 hρpol.symm).resolve_left hb0)

/-- The scalar product with diagonal weights `w` on the `p_ρ` (`diagForm`) is linear in its second
argument: `⟨f, Σ_i c_i g_i⟩ = Σ_i c_i ⟨f, g_i⟩`. -/
theorem diagForm_sum_smul_right {F : Type*} [Field F] (w : PowType → F) (f : SymFun F)
    {κ : Type*} (s : Finset κ) (c : κ → F) (g : κ → SymFun F) :
    SymFun.diagForm w f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * SymFun.diagForm w f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, SymFun.diagForm_zero_right]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SymFun.diagForm_add_right,
      SymFun.diagForm_smul_right, ih]

/-- The Gram matrix of the Jack scalar product on a family `e_μ` (`μ ∈ S`) whose coefficient of
`m_ν` is `δ_{νμ}` for `ν ∈ S` has nonzero determinant. -/
theorem det_gram_ne_zero {n : ℕ} (S : Finset YoungDiagram) [DecidableEq S]
    (e : YoungDiagram → SymFun K)
    (he1 : ∀ μ ∈ S, SymFun.monCoeff n μ (e μ) = 1)
    (he0 : ∀ μ ∈ S, ∀ ν ∈ S, ν ≠ μ → SymFun.monCoeff n ν (e μ) = 0) :
    (Matrix.of fun ν μ : S => SymFun.jackForm (RatFunc.X : K) (e ν) (e μ)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hfe : ∀ ν : S, SymFun.jackForm (RatFunc.X : K) (e ν) (∑ μ : S, v μ • e μ) = 0 := by
    intro ν
    have h := congrFun hv ν
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [SymFun.jackForm, diagForm_sum_smul_right]
    refine Eq.trans (Finset.sum_congr rfl fun μ _ => mul_comm _ _) h
  have hff : SymFun.jackForm (RatFunc.X : K) (∑ μ : S, v μ • e μ) (∑ μ : S, v μ • e μ) = 0 := by
    have e1 : SymFun.jackForm (RatFunc.X : K) (∑ μ : S, v μ • e μ) (∑ μ : S, v μ • e μ) =
        ∑ μ : S, v μ * SymFun.diagForm (SymFun.jackWeight (RatFunc.X : K))
          (∑ μ : S, v μ • e μ) (e μ) :=
      diagForm_sum_smul_right _ _ _ _ _
    rw [e1]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [SymFun.diagForm_comm]
    exact mul_eq_zero_of_right _ (hfe μ)
  have hf0 := jackForm_anisotropic _ hff
  apply hv0
  funext ν
  have hc : SymFun.monCoeff n ν (∑ μ : S, v μ • e μ) = v ν := by
    rw [SymFun.monCoeff_sum]
    simp only [SymFun.monCoeff_smul]
    rw [Finset.sum_eq_single ν]
    · rw [he1 ν ν.2, mul_one]
    · intro μ _ hμν
      rw [he0 μ μ.2 ν ν.2 (fun h => hμν (Subtype.ext h).symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ ν) h
  rw [← hc, hf0, SymFun.monCoeff_zero]
  rfl

/-! ### The triangular expansion and the linear system for `P_λ` -/

/-- The partitions strictly below `λ` in dominance order. -/
def below (lam : YoungDiagram) : Finset YoungDiagram :=
  (Set.Finite.subset (SymFun.finite_size_eq lam.size)
    (t := {μ : YoungDiagram | μ.DomLE lam ∧ μ ≠ lam}) fun _ hμ => hμ.1.1).toFinset

/-- `μ` lies in `below λ` if and only if `μ ≤ λ` in dominance order and `μ ≠ λ`. -/
theorem mem_below {lam μ : YoungDiagram} : μ ∈ below lam ↔ μ.DomLE lam ∧ μ ≠ lam :=
  Set.Finite.mem_toFinset _

/-- `P_λ = m_λ + Σ_{μ < λ} u_μ m_μ`, with `u_μ` the coefficient of `m_μ` in `P_λ`. -/
theorem eq_mQ_add_sum {form : SymFun QQt → SymFun QQt → QQt} {P : YoungDiagram → SymFun QQt}
    (hP : SymFun.IsOrthoTriangular form P) (lam : YoungDiagram) :
    P lam = mQ lam + ∑ μ ∈ below lam, SymFun.monCoeff lam.size μ (P lam) • mQ μ := by
  have hsize : ∀ μ ∈ below lam, μ.size = lam.size := fun μ hμ => (mem_below.1 hμ).1.1
  have hhom : SymFun.IsHomogeneous
      (P lam - (mQ lam + ∑ μ ∈ below lam, SymFun.monCoeff lam.size μ (P lam) • mQ μ))
        lam.size := by
    refine (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) lam.size).sub_mem
      (hP.homogeneous lam)
      ((weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) lam.size).add_mem
        (isHomogeneous_mQ lam) (Submodule.sum_mem _ fun μ hμ => Submodule.smul_mem _ _ ?_))
    have h := isHomogeneous_mQ μ
    rw [hsize μ hμ] at h
    exact h
  refine sub_eq_zero.1 (SymFun.eq_zero_of_monCoeff hhom fun ν hν => ?_)
  rw [SymFun.monCoeff_sub, SymFun.monCoeff_add, SymFun.monCoeff_sum]
  simp only [SymFun.monCoeff_smul]
  by_cases hνl : ν = lam
  · rw [hνl, monCoeff_mQ_self rfl, hP.monic lam,
      Finset.sum_eq_zero fun μ hμ => by
        rw [monCoeff_mQ_of_ne (hsize μ hμ) (YoungDiagram.length_le_size lam)
          (fun h => (mem_below.1 hμ).2 h.symm), mul_zero]]
    simp
  · by_cases hνS : ν ∈ below lam
    · rw [monCoeff_mQ_of_ne rfl hν hνl, Finset.sum_eq_single ν]
      · rw [monCoeff_mQ_self (hsize ν hνS), mul_one]
        simp
      · intro μ hμ hμν
        rw [monCoeff_mQ_of_ne (hsize μ hμ) hν (Ne.symm hμν), mul_zero]
      · intro h
        exact absurd hνS h
    · have h0 : SymFun.monCoeff lam.size ν (P lam) = 0 := by
        by_contra hne
        exact hνS (mem_below.2 ⟨hP.triangular lam ν hν hne, hνl⟩)
      rw [h0, monCoeff_mQ_of_ne rfl hν hνl, Finset.sum_eq_zero fun μ hμ => by
        rw [monCoeff_mQ_of_ne (hsize μ hμ) hν (fun h => hνS (h ▸ hμ)), mul_zero]]
      simp

/-- `P_λ` is orthogonal to `m_ν` for `ν < λ`. -/
theorem macForm_P_mQ {P : YoungDiagram → SymFun QQt} (hP : SymFun.IsMacdonaldP macQ macT P)
    {lam ν : YoungDiagram} (hν : ν ∈ below lam) :
    SymFun.diagForm (SymFun.macWeight macQ macT) (P lam) (mQ ν) = 0 := by
  have hP' : SymFun.IsOrthoTriangular (SymFun.macForm macQ macT) P := hP
  obtain ⟨hνl, hνne⟩ := mem_below.1 hν
  have hhom : SymFun.IsHomogeneous (mQ ν - P ν) ν.size :=
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) ν.size).sub_mem
      (isHomogeneous_mQ ν) (hP'.homogeneous ν)
  have hsupp : ∀ μ : YoungDiagram, μ.length ≤ ν.size →
      SymFun.monCoeff ν.size μ (mQ ν - P ν) ≠ 0 →
        μ.DomLE ν ∧ μ ≠ ν ∧ μ.domMeasure < ν.domMeasure := by
    intro μ hμ hne
    rw [SymFun.monCoeff_sub] at hne
    by_cases hμν : μ = ν
    · rw [hμν, monCoeff_mQ_self rfl, hP'.monic ν, sub_self] at hne
      exact absurd rfl hne
    · rw [monCoeff_mQ_of_ne rfl hμ hμν, zero_sub, neg_ne_zero] at hne
      have hdom := hP'.triangular ν μ hμ hne
      exact ⟨hdom, hμν, YoungDiagram.domMeasure_lt hdom hμν⟩
  have hspan := SymFun.mem_span_of_monCoeff hP' ν ν.domMeasure _ hhom hsupp
  have hlt := YoungDiagram.domMeasure_lt hνl hνne
  have h1 : SymFun.diagForm (SymFun.macWeight macQ macT) (P lam) (mQ ν - P ν) = 0 := by
    refine SymFun.diagForm_eq_zero_of_mem_span _ ?_ hspan
    rintro _ ⟨μ, ⟨hμ, hμne⟩, rfl⟩
    have hμl : lam ≠ μ := by
      intro h
      subst h
      have := YoungDiagram.domMeasure_lt hμ hμne
      omega
    exact hP'.orthogonal lam μ hμl
  have h2 : SymFun.diagForm (SymFun.macWeight macQ macT) (P lam) (P ν) = 0 :=
    hP'.orthogonal lam ν (Ne.symm hνne)
  have e : mQ ν = (mQ ν - P ν) + P ν := (sub_add_cancel _ _).symm
  rw [e, SymFun.diagForm_add_right, h1, h2, add_zero]

/-- The linear system `⟨m_ν, m_λ⟩ + Σ_{μ < λ} u_μ ⟨m_ν, m_μ⟩ = 0` for `ν < λ`. -/
theorem macForm_system {P : YoungDiagram → SymFun QQt} (hP : SymFun.IsMacdonaldP macQ macT P)
    {lam ν : YoungDiagram} (hν : ν ∈ below lam) :
    SymFun.macForm macQ macT (mQ ν) (mQ lam) +
      ∑ μ ∈ below lam, SymFun.monCoeff lam.size μ (P lam) *
        SymFun.macForm macQ macT (mQ ν) (mQ μ) = 0 := by
  have hP' : SymFun.IsOrthoTriangular (SymFun.macForm macQ macT) P := hP
  have h := macForm_P_mQ hP hν
  rw [SymFun.diagForm_comm, eq_mQ_add_sum hP' lam, SymFun.diagForm_add_right,
    diagForm_sum_smul_right] at h
  exact h

/-- **The coefficients of a Macdonald family are integral** after `ι`: `P_λ(q, t)` has a limit at
the Jack limit, as stated in Macdonald VI §10, p. 379, before (10.13). The proof is the linear
algebra of the module docstring, not the tableau formula. -/
theorem int_macP {P : YoungDiagram → SymFun QQt} (hP : SymFun.IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) : IntSym (P lam) := by
  classical
  have hP' : SymFun.IsOrthoTriangular (SymFun.macForm macQ macT) P := hP
  have hA : ∀ ν μ : below lam, IsInt ((Matrix.of fun ν μ : below lam =>
      ι (SymFun.macForm macQ macT (mQ ν) (mQ μ))) ν μ) := fun ν μ =>
    (macForm_resSym (intSym_mQ ν) (intSym_mQ μ)).1
  have hc : ∀ ν : below lam, IsInt ((fun ν : below lam =>
      -ι (SymFun.macForm macQ macT (mQ ν) (mQ lam))) ν) := fun ν =>
    (macForm_resSym (intSym_mQ ν) (intSym_mQ lam)).1.neg
  have hAres : (Matrix.of fun ν μ : below lam =>
      ι (SymFun.macForm macQ macT (mQ ν) (mQ μ))).map res =
        Matrix.of fun ν μ : below lam =>
          SymFun.jackForm (RatFunc.X : K) (resSym (mQ ν)) (resSym (mQ μ)) := by
    ext ν μ
    simp only [Matrix.map_apply, Matrix.of_apply]
    exact (macForm_resSym (intSym_mQ ν) (intSym_mQ μ)).2
  have hdet : ((Matrix.of fun ν μ : below lam =>
      ι (SymFun.macForm macQ macT (mQ ν) (mQ μ))).map res).det ≠ 0 := by
    rw [hAres]
    refine det_gram_ne_zero (n := lam.size) (below lam) (fun μ => resSym (mQ μ)) ?_ ?_
    · intro μ hμ
      rw [← (monCoeff_resSym (intSym_mQ μ) _ _).2, monCoeff_mQ_self (mem_below.1 hμ).1.1,
        map_one, res_one]
    · intro μ hμ ν hν hne
      rw [← (monCoeff_resSym (intSym_mQ μ) _ _).2, monCoeff_mQ_of_ne (mem_below.1 hμ).1.1
        ((YoungDiagram.length_le_size ν).trans (mem_below.1 hν).1.1.le) hne, map_zero, res_zero]
  have hw : (Matrix.of fun ν μ : below lam =>
      ι (SymFun.macForm macQ macT (mQ ν) (mQ μ))).mulVec
        (fun μ : below lam => ι (SymFun.monCoeff lam.size μ (P lam))) =
      fun ν : below lam => -ι (SymFun.macForm macQ macT (mQ ν) (mQ lam)) := by
    funext ν
    have h := macForm_system hP ν.2
    have h' : ∑ μ ∈ below lam, SymFun.monCoeff lam.size μ (P lam) *
        SymFun.macForm macQ macT (mQ ν) (mQ μ) = -SymFun.macForm macQ macT (mQ ν) (mQ lam) :=
      eq_neg_of_add_eq_zero_right h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← map_neg, ← h', map_sum, ← Finset.sum_coe_sort (below lam)]
    exact Finset.sum_congr rfl fun μ _ => by rw [map_mul, mul_comm]
  have key := isInt_of_mulVec_eq _ hA hdet hc hw
  intro ρ
  rw [eq_mQ_add_sum hP' lam, coeff_add, coeff_sum, map_add, map_sum]
  refine (intSym_mQ lam ρ).add (isInt_sum _ fun μ hμ => ?_)
  rw [coeff_smul, smul_eq_mul, map_mul]
  exact (key ⟨μ, hμ⟩).mul (intSym_mQ μ ρ)

/-- **The residues of a Macdonald family form a Jack family**, that is, satisfy Macdonald VI (10.13)
and (10.14) (p. 379), which characterize the `P^{(α)}_λ`. -/
theorem isJackP_limit {P : YoungDiagram → SymFun QQt} (hP : SymFun.IsMacdonaldP macQ macT P) :
    SymFun.IsJackP (RatFunc.X : K) (fun lam => resSym (P lam)) := by
  have hP' : SymFun.IsOrthoTriangular (SymFun.macForm macQ macT) P := hP
  have hint := int_macP hP
  unfold SymFun.IsJackP
  refine ⟨fun lam => ?_, fun lam => ?_, fun lam μ hμ h => ?_, fun lam μ h => ?_⟩
  · intro d hd
    apply hP'.homogeneous lam
    intro h0
    apply hd
    rw [coeff_resSym, h0, map_zero, res_zero]
  · show SymFun.monCoeff lam.size lam (resSym (P lam)) = 1
    rw [← (monCoeff_resSym (hint lam) _ _).2, hP'.monic lam, map_one, res_one]
  · apply hP'.triangular lam μ hμ
    intro h0
    apply h
    rw [← (monCoeff_resSym (hint lam) _ _).2, h0, map_zero, res_zero]
  · show SymFun.jackForm (RatFunc.X : K) (resSym (P lam)) (resSym (P μ)) = 0
    rw [← (macForm_resSym (hint lam) (hint μ)).2, hP'.orthogonal lam μ h, map_zero, res_zero]

end JackLimit

end
