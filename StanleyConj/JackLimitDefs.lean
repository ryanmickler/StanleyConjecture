import StanleyConj.MacdonaldExists
import StanleyConj.MacVPieri
import StanleyConj.MacNormFormula
import StanleyConj.JackPieri
import Mathlib.RingTheory.LaurentSeries

/-!
# The Jack limit of Macdonald functions: definitions and statements

This file defines the Jack limit of Macdonald functions, as an algebraic residue, and states what
the library proves about it. Macdonald VI (10.23) obtains `J^{(α)}_λ` as the limit of
`(1 - t)^{-|λ|} J_λ(q, t)` as `(q, t) → (1, 1)` with `q = t^α`. Here the limit is taken
algebraically. The ring homomorphism
`ι : ℚ(q, t) → ℚ(α)((ε))` sends `q ↦ 1 + α ε` and `t ↦ 1 + ε` (`JackLimit.ι`). It is injective
because `α ε` and `ε` are algebraically independent over `ℚ`. An element of `ℚ(α)((ε))` is
*integral* if it has no negative powers of `ε` (`JackLimit.IsInt`), and its *residue* is its
coefficient of `ε^0` (`JackLimit.res`). On integral elements the residue is a ring homomorphism.

* `1 - q^a t^b ↦ −ε (a α + b + O(ε))`, so for `(a, b) ≠ (0, 0)` the quotient of two such
  elements is integral with residue the quotient of the linear forms. In particular the weight
  `z_ρ Π ((1 - q^k)/(1 - t^k))^{m_k}` of the Macdonald scalar product has residue `z_ρ α^{ℓ(ρ)}`,
  the weight of the Jack scalar product, and Macdonald's `b(a, l)` has residue
  `(a α + l + 1)/(a α + l + α)`, the Jack `b`.
* `JackLimit.int_macP`: the coefficients of a Macdonald family are integral. Proof: on the
  monomials `m_μ` with `μ < λ`, the Gram matrix of the Macdonald scalar product is integral, and
  its residue is the Jack Gram matrix, whose determinant is nonzero because the Jack scalar product
  over `ℚ(α)` is anisotropic (`JackLimit.jackForm_anisotropic` in `JackLimitInt.lean`). So the
  Gram matrix is invertible over the integral elements, and Cramer's rule gives the coefficients
  of `P_λ`.
* `JackLimit.isJackP_limit`: the residues of a Macdonald family form a Jack family.
* `JackLimit.knop_sahi1996_thm_6_3_jack_vertical_pieri_of_limit` and `JackLimit.jackForm_jackJ_self_of_limit`: the
  residues of the vertical Pieri formula (`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`) and of the norm formula
  (`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (1.4),
p. 305, VI (1.5), p. 306, VI (6.20), p. 340, VI (10.10), p. 379, VI (10.23), p. 381. The
algebraic residue (`ι`, `IsInt`, `res`) replaces the analytic limit of VI (10.23).
-/

open MvPolynomial

noncomputable section

namespace JackLimit

/-- The parameter field `ℚ(α)`. -/
abbrev K := RatFunc ℚ

/-- `ℚ(α)((ε))`. -/
abbrev L := LaurentSeries K

/-- `ε ∈ ℚ(α)((ε))`. -/
def eps : L := HahnSeries.single 1 1

/-- `α ∈ ℚ(α)((ε))`. -/
def alphaL : L := HahnSeries.C (RatFunc.X : K)

/-- The specialization `q ↦ 1 + α ε`, `t ↦ 1 + ε` on `ℚ[q, t]`. -/
def specPoly : MvPolynomial (Fin 2) ℚ →+* L :=
  MvPolynomial.eval₂Hom (algebraMap ℚ L) ![1 + alphaL * eps, 1 + eps]

/-! ### Injectivity of the specialization

`specPoly = specPoly₀ ∘ specShift`, where `specShift : X i ↦ 1 + X i` is injective (inverse
`X i ↦ X i - 1`) and `specPoly₀ : q ↦ α ε, t ↦ ε` sends the monomial `q^i t^j` to
`α^i ε^{i+j}`. The coefficient of `ε^n` in `specPoly₀ p` is the image in `ℚ(α)` of the
polynomial `Σ_{i+j=n} c_{ij} α^i`, so `specPoly₀ p = 0` forces every `c_{ij} = 0`. -/

theorem algebraMap_rat_L (c : ℚ) : algebraMap ℚ L c = HahnSeries.C (algebraMap ℚ K c) :=
  RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ L) (HahnSeries.C.comp (algebraMap ℚ K))) c

theorem alphaL_mul_eps : alphaL * eps = HahnSeries.single 1 (RatFunc.X : K) := by
  rw [alphaL, eps, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- The substitution `q ↦ α ε`, `t ↦ ε`. -/
def specPoly₀ : MvPolynomial (Fin 2) ℚ →+* L :=
  MvPolynomial.eval₂Hom (algebraMap ℚ L) ![alphaL * eps, eps]

theorem specPoly₀_monomial (m : Fin 2 →₀ ℕ) (c : ℚ) :
    specPoly₀ (monomial m c) =
      HahnSeries.single ((m 0 + m 1 : ℕ) : ℤ) (algebraMap ℚ K c * RatFunc.X ^ m 0) := by
  rw [specPoly₀, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [alphaL_mul_eps, eps, HahnSeries.single_pow, HahnSeries.single_pow,
    HahnSeries.single_mul_single, algebraMap_rat_L, HahnSeries.C_apply,
    HahnSeries.single_mul_single, one_pow, mul_one]
  congr 1
  simp

theorem specPoly₀_coeff (p : MvPolynomial (Fin 2) ℚ) (n : ℤ) :
    (specPoly₀ p).coeff n = ∑ m ∈ p.support,
      if n = ((m 0 + m 1 : ℕ) : ℤ) then algebraMap ℚ K (coeff m p) * RatFunc.X ^ m 0 else 0 := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [← HahnSeries.coeff.addMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [HahnSeries.coeff.addMonoidHom_apply, specPoly₀_monomial, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem specPoly₀_injective : Function.Injective specPoly₀ := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext m
  rw [coeff_zero]
  have h1 : (specPoly₀ p).coeff ((m 0 + m 1 : ℕ) : ℤ) = 0 := by rw [hp]; rfl
  rw [specPoly₀_coeff] at h1
  set P : Polynomial ℚ := ∑ m' ∈ p.support,
    if ((m 0 + m 1 : ℕ) : ℤ) = ((m' 0 + m' 1 : ℕ) : ℤ) then
      Polynomial.monomial (m' 0) (coeff m' p) else 0 with hPdef
  have hP : algebraMap (Polynomial ℚ) K P = 0 := by
    rw [← h1, hPdef, map_sum]
    refine Finset.sum_congr rfl fun m' _ => ?_
    split_ifs
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C, eq_ratCast RatFunc.C, eq_ratCast (algebraMap ℚ K)]
    · exact map_zero _
  have hP0 : P = 0 := RatFunc.algebraMap_injective ℚ (by rw [hP, map_zero])
  have h2 := congrArg (fun P : Polynomial ℚ => P.coeff (m 0)) hP0
  simp only [hPdef, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at h2
  rw [Finset.sum_eq_single m] at h2
  · simpa using h2
  · intro m' _ hm'
    split_ifs with h
    · rw [Polynomial.coeff_monomial, if_neg]
      intro h0
      apply hm'
      have h' : m 0 + m 1 = m' 0 + m' 1 := by exact_mod_cast h
      ext i
      fin_cases i
      · exact h0
      · show m' 1 = m 1
        omega
    · rfl
  · intro hm
    simp [notMem_support_iff.mp hm]

/-- The shift `X i ↦ 1 + X i`. -/
def specShift : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval fun i => 1 + X i

theorem specShift_injective : Function.Injective specShift := by
  have h : (aeval fun i : Fin 2 => (X i - 1 : MvPolynomial (Fin 2) ℚ)).comp specShift =
      AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [specShift]
  refine Function.LeftInverse.injective
    (g := aeval fun i : Fin 2 => (X i - 1 : MvPolynomial (Fin 2) ℚ)) ?_
  intro p
  rw [← AlgHom.comp_apply, h, AlgHom.id_apply]

theorem specPoly_eq_comp : specPoly = specPoly₀.comp specShift.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [specPoly, specPoly₀, specShift]
  · intro i
    fin_cases i <;> simp [specPoly, specPoly₀, specShift]

/-- `specPoly` is injective: `α ε` and `ε` are algebraically independent over `ℚ`. -/
theorem specPoly_injective : Function.Injective specPoly := by
  intro p q h
  have e := fun r => RingHom.congr_fun specPoly_eq_comp r
  rw [e p, e q, RingHom.comp_apply, RingHom.comp_apply] at h
  exact specShift_injective (specPoly₀_injective h)

/-- The embedding `ι : ℚ(q, t) → ℚ(α)((ε))`, `q ↦ 1 + α ε`, `t ↦ 1 + ε`. -/
def ι : QQt →+* L := IsFractionRing.lift specPoly_injective

/-- An element of `ℚ(α)((ε))` with no negative powers of `ε`. -/
def IsInt (x : L) : Prop := ∀ n : ℤ, n < 0 → x.coeff n = 0

/-- The coefficient of `ε^0`. -/
def res (x : L) : K := x.coeff 0

/-! ### Integral elements are the power series in `ε`

`IsInt x ↔ x = ofPowerSeries p` (`isInt_iff`), and then `res x` is the constant coefficient of
`p` (`res_ofPowerSeries`). So the integral elements form the subring `intSubring`, and `res` is a
ring homomorphism on it. -/

theorem isInt_ofPowerSeries (p : PowerSeries K) : IsInt (HahnSeries.ofPowerSeries ℤ K p) := by
  intro n hn
  rw [PowerSeries.coeff_coe, if_pos hn]

/-- The residue of a power series in `ε` is its constant coefficient. -/
theorem res_ofPowerSeries (p : PowerSeries K) :
    res (HahnSeries.ofPowerSeries ℤ K p) = PowerSeries.constantCoeff p := by
  rw [res, PowerSeries.coeff_coe, if_neg (lt_irrefl 0), Int.natAbs_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- An element is integral exactly when it is a power series in `ε`. -/
theorem isInt_iff {x : L} :
    IsInt x ↔ ∃ p : PowerSeries K, HahnSeries.ofPowerSeries ℤ K p = x := by
  constructor
  · intro hx
    refine ⟨PowerSeries.mk fun n => x.coeff n, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact (hx n hn).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]
  · rintro ⟨p, rfl⟩
    exact isInt_ofPowerSeries p

/-- The integral elements, the subring `ℚ(α)[[ε]]` of `ℚ(α)((ε))`. -/
def intSubring : Subring L := (HahnSeries.ofPowerSeries ℤ K).range

theorem isInt_iff_mem {x : L} : IsInt x ↔ x ∈ intSubring := by
  rw [isInt_iff, intSubring, RingHom.mem_range]

/-- The sum of two integral elements is integral. -/
theorem IsInt.add {x y : L} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add, hx n hn, hy n hn, add_zero]

/-- The product of two integral elements is integral. -/
theorem IsInt.mul {x y : L} (hx : IsInt x) (hy : IsInt y) : IsInt (x * y) :=
  isInt_iff_mem.2 (intSubring.mul_mem (isInt_iff_mem.1 hx) (isInt_iff_mem.1 hy))

/-- The residue (coefficient of `ε^0`) of a sum is the sum of the residues. -/
theorem res_add (x y : L) : res (x + y) = res x + res y := HahnSeries.coeff_add

/-- The residue of a product of two integral elements is the product of their residues. -/
theorem res_mul {x y : L} (hx : IsInt x) (hy : IsInt y) : res (x * y) = res x * res y := by
  obtain ⟨p, rfl⟩ := isInt_iff.1 hx
  obtain ⟨q, rfl⟩ := isInt_iff.1 hy
  rw [← map_mul, res_ofPowerSeries, res_ofPowerSeries, res_ofPowerSeries, map_mul]

/-- An integral element with nonzero residue is a unit of the integral elements. -/
theorem IsInt.inv {x : L} (hx : IsInt x) (h0 : res x ≠ 0) : IsInt x⁻¹ ∧ res x⁻¹ = (res x)⁻¹ := by
  obtain ⟨p, rfl⟩ := isInt_iff.1 hx
  rw [res_ofPowerSeries] at h0 ⊢
  have e : (HahnSeries.ofPowerSeries ℤ K p)⁻¹ = HahnSeries.ofPowerSeries ℤ K p⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [← map_mul, PowerSeries.mul_inv_cancel p h0, map_one])
  rw [e, res_ofPowerSeries, PowerSeries.constantCoeff_inv]
  exact ⟨isInt_ofPowerSeries _, rfl⟩

/-- `0` is integral. -/
theorem IsInt.zero : IsInt 0 := fun _ _ => HahnSeries.coeff_zero

/-- `1` is integral. -/
theorem IsInt.one : IsInt 1 := isInt_iff_mem.2 intSubring.one_mem

private theorem isInt_neg_aux {x : L} (hx : IsInt x) : IsInt (-x) :=
  isInt_iff_mem.2 (intSubring.neg_mem (isInt_iff_mem.1 hx))

/-- The difference of two integral elements is integral. -/
theorem IsInt.sub {x y : L} (hx : IsInt x) (hy : IsInt y) : IsInt (x - y) :=
  isInt_iff_mem.2 (intSubring.sub_mem (isInt_iff_mem.1 hx) (isInt_iff_mem.1 hy))

/-- Every power of an integral element is integral. -/
theorem IsInt.pow {x : L} (hx : IsInt x) (n : ℕ) : IsInt (x ^ n) :=
  isInt_iff_mem.2 (intSubring.pow_mem (isInt_iff_mem.1 hx) n)

/-- A finite sum of integral elements is integral. -/
theorem IsInt.sum {ι' : Type*} {s : Finset ι'} {f : ι' → L} (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) :=
  isInt_iff_mem.2 (intSubring.sum_mem fun i hi => isInt_iff_mem.1 (h i hi))

/-- A finite product of integral elements is integral. -/
theorem IsInt.prod {ι' : Type*} {s : Finset ι'} {f : ι' → L} (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∏ i ∈ s, f i) :=
  isInt_iff_mem.2 (intSubring.prod_mem fun i hi => isInt_iff_mem.1 (h i hi))

theorem isInt_natCast (n : ℕ) : IsInt (n : L) := by
  rw [← map_natCast (HahnSeries.ofPowerSeries ℤ K)]
  exact isInt_ofPowerSeries _

theorem isInt_intCast (n : ℤ) : IsInt (n : L) := by
  rw [← map_intCast (HahnSeries.ofPowerSeries ℤ K)]
  exact isInt_ofPowerSeries _

theorem isInt_C (c : K) : IsInt (HahnSeries.C c) := by
  rw [← HahnSeries.ofPowerSeries_C]
  exact isInt_ofPowerSeries _

theorem isInt_eps : IsInt eps := by
  rw [eps, ← HahnSeries.ofPowerSeries_X]
  exact isInt_ofPowerSeries _

theorem isInt_alphaL : IsInt alphaL := isInt_C _

private theorem res_zero_aux : res 0 = 0 := HahnSeries.coeff_zero

private theorem res_one_aux : res 1 = 1 := by
  rw [← map_one (HahnSeries.ofPowerSeries ℤ K), res_ofPowerSeries, map_one]

/-- The residue of `-x` is minus the residue of `x`. -/
theorem res_neg (x : L) : res (-x) = -res x := HahnSeries.coeff_neg

theorem res_sub (x y : L) : res (x - y) = res x - res y := HahnSeries.coeff_sub

private theorem res_sum_aux {ι' : Type*} (s : Finset ι') (f : ι' → L) :
    res (∑ i ∈ s, f i) = ∑ i ∈ s, res (f i) :=
  map_sum (HahnSeries.coeff.addMonoidHom (0 : ℤ)) f s

theorem res_C (c : K) : res (HahnSeries.C c) = c := by
  rw [← HahnSeries.ofPowerSeries_C, res_ofPowerSeries, PowerSeries.constantCoeff_C]

theorem res_eps : res eps = 0 := by
  rw [eps, ← HahnSeries.ofPowerSeries_X, res_ofPowerSeries, PowerSeries.constantCoeff_X]

theorem res_alphaL : res alphaL = RatFunc.X := res_C _

theorem res_natCast (n : ℕ) : res (n : L) = n := by
  rw [← map_natCast (HahnSeries.ofPowerSeries ℤ K), res_ofPowerSeries, map_natCast]

theorem res_intCast (n : ℤ) : res (n : L) = n := by
  rw [← map_intCast (HahnSeries.ofPowerSeries ℤ K), res_ofPowerSeries, map_intCast]

theorem res_pow {x : L} (hx : IsInt x) (n : ℕ) : res (x ^ n) = res x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, res_one_aux]
  | succ n ih => rw [pow_succ, pow_succ, res_mul (hx.pow n) hx, ih]

theorem res_prod {ι' : Type*} {s : Finset ι'} {f : ι' → L} (h : ∀ i ∈ s, IsInt (f i)) :
    res (∏ i ∈ s, f i) = ∏ i ∈ s, res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, res_one_aux]
  | @insert a s ha ih =>
    have h' : ∀ i ∈ s, IsInt (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      res_mul (h a (Finset.mem_insert_self a s)) (IsInt.prod h'), ih h']

/-- If `x` and `y` are integral and the residue of `y` is nonzero, then `x / y` is integral, with
residue the quotient of the residues. -/
theorem IsInt.div {x y : L} (hx : IsInt x) (hy : IsInt y) (h0 : res y ≠ 0) :
    IsInt (x / y) ∧ res (x / y) = res x / res y := by
  obtain ⟨h1, h2⟩ := hy.inv h0
  rw [div_eq_mul_inv, div_eq_mul_inv, res_mul hx h1, h2]
  exact ⟨hx.mul h1, rfl⟩

private theorem eps_ne_zero_aux : eps ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

/-! ### The embedding `ι` on `q`, `t` and on constants -/

theorem ι_algebraMap (p : MvPolynomial (Fin 2) ℚ) :
    ι (algebraMap (MvPolynomial (Fin 2) ℚ) QQt p) = specPoly p :=
  IsFractionRing.lift_algebraMap specPoly_injective p

theorem ι_macQ : ι macQ = 1 + alphaL * eps := by
  rw [macQ, ι_algebraMap]
  simp [specPoly]

theorem ι_macT : ι macT = 1 + eps := by
  rw [macT, ι_algebraMap]
  simp [specPoly]

theorem isInt_ι_macQ : IsInt (ι macQ) := by
  rw [ι_macQ]
  exact IsInt.one.add (isInt_alphaL.mul isInt_eps)

theorem res_ι_macQ : res (ι macQ) = 1 := by
  rw [ι_macQ, res_add, res_mul isInt_alphaL isInt_eps, res_one_aux, res_eps, mul_zero, add_zero]

theorem isInt_ι_macT : IsInt (ι macT) := by
  rw [ι_macT]
  exact IsInt.one.add isInt_eps

theorem res_ι_macT : res (ι macT) = 1 := by
  rw [ι_macT, res_add, res_one_aux, res_eps, add_zero]

theorem ι_algebraMap_rat (c : ℚ) : ι (algebraMap ℚ QQt c) = HahnSeries.C (algebraMap ℚ K c) :=
  RingHom.congr_fun (RingHom.ext_rat (ι.comp (algebraMap ℚ QQt))
    (HahnSeries.C.comp (algebraMap ℚ K))) c

/-- The image under `ι` of a rational number `c` is integral, with residue `c`. -/
theorem isInt_algebraMap_rat (c : ℚ) : IsInt (ι (algebraMap ℚ QQt c)) ∧
    res (ι (algebraMap ℚ QQt c)) = algebraMap ℚ K c := by
  rw [ι_algebraMap_rat]
  exact ⟨isInt_C _, res_C _⟩

theorem isInt_ι_natCast (n : ℕ) : IsInt (ι (n : QQt)) := by
  rw [map_natCast]
  exact isInt_natCast n

theorem res_ι_natCast (n : ℕ) : res (ι (n : QQt)) = n := by
  rw [map_natCast, res_natCast]

private theorem one_sub_geom {R : Type*} [CommRing R] (u e : R) (a b : ℕ) :
    1 - (1 + u * e) ^ a * (1 + e) ^ b = e * -(u * ∑ i ∈ Finset.range a, (1 + u * e) ^ i +
      (1 + u * e) ^ a * ∑ j ∈ Finset.range b, (1 + e) ^ j) := by
  have hQ := geom_sum_mul (1 + u * e) a
  have hT := geom_sum_mul (1 + e) b
  linear_combination hQ + (1 + u * e) ^ a * hT

/-- `1 - q^a t^b ↦ ε y` with `y` integral of residue `−(a α + b)`. -/
theorem iota_one_sub (a b : ℕ) : ∃ y : L, IsInt y ∧ res y = -((a : K) * RatFunc.X + (b : K)) ∧
    ι (1 - macQ ^ a * macT ^ b) = eps * y := by
  have hQ : IsInt (1 + alphaL * eps) := IsInt.one.add (isInt_alphaL.mul isInt_eps)
  have hQr : res (1 + alphaL * eps) = 1 := by
    rw [res_add, res_mul isInt_alphaL isInt_eps, res_one_aux, res_eps, mul_zero, add_zero]
  have hT : IsInt (1 + eps) := IsInt.one.add isInt_eps
  have hTr : res (1 + eps) = 1 := by rw [res_add, res_one_aux, res_eps, add_zero]
  have hSQ : IsInt (∑ i ∈ Finset.range a, (1 + alphaL * eps) ^ i) :=
    IsInt.sum fun i _ => hQ.pow i
  have hST : IsInt (∑ j ∈ Finset.range b, (1 + eps) ^ j) := IsInt.sum fun j _ => hT.pow j
  refine ⟨_, isInt_neg_aux ((isInt_alphaL.mul hSQ).add ((hQ.pow a).mul hST)), ?_, ?_⟩
  · rw [res_neg, res_add, res_mul isInt_alphaL hSQ, res_mul (hQ.pow a) hST, res_alphaL,
      res_pow hQ, hQr, res_sum_aux, res_sum_aux]
    simp only [res_pow hQ, res_pow hT, hQr, hTr, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one, one_mul]
    rw [mul_comm]
  · rw [map_sub, map_one, map_mul, map_pow, map_pow, ι_macQ, ι_macT]
    exact one_sub_geom alphaL eps a b

/-- `c α + d ≠ 0` in `ℚ(α)` for natural numbers `c, d`, not both zero. -/
theorem natLinForm_ne_zero {c d : ℕ} (h : c ≠ 0 ∨ d ≠ 0) :
    (c : K) * RatFunc.X + (d : K) ≠ 0 := by
  intro h0
  have e : algebraMap (Polynomial ℚ) K
      (Polynomial.C (c : ℚ) * Polynomial.X + Polynomial.C (d : ℚ)) =
      (c : K) * RatFunc.X + (d : K) := by
    rw [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_natCast, map_natCast]
  rw [← e, ← map_zero (algebraMap (Polynomial ℚ) K)] at h0
  have h1 := RatFunc.algebraMap_injective ℚ h0
  have hc := congrArg (fun P : Polynomial ℚ => P.coeff 1) h1
  have hd := congrArg (fun P : Polynomial ℚ => P.coeff 0) h1
  simp at hc hd
  omega

/-- `(1 - q^a t^b)/(1 - q^c t^d)` is integral, with residue `(a α + b)/(c α + d)`. -/
theorem iota_one_sub_div (a b c d : ℕ) (h : (c : K) * RatFunc.X + (d : K) ≠ 0) :
    IsInt (ι ((1 - macQ ^ a * macT ^ b) / (1 - macQ ^ c * macT ^ d))) ∧
    res (ι ((1 - macQ ^ a * macT ^ b) / (1 - macQ ^ c * macT ^ d))) =
      ((a : K) * RatFunc.X + (b : K)) / ((c : K) * RatFunc.X + (d : K)) := by
  obtain ⟨y₁, h₁, r₁, e₁⟩ := iota_one_sub a b
  obtain ⟨y₂, h₂, r₂, e₂⟩ := iota_one_sub c d
  rw [map_div₀, e₁, e₂, mul_div_mul_left _ _ eps_ne_zero_aux]
  have h0 : res y₂ ≠ 0 := by rw [r₂]; exact neg_ne_zero.2 h
  refine ⟨(h₁.div h₂ h0).1, ?_⟩
  rw [(h₁.div h₂ h0).2, r₁, r₂, neg_div_neg_eq]

/-- The weight `z_ρ Π ((1 - q^k)/(1 - t^k))^{m_k}` of the Macdonald scalar product (VI (1.5)) is
integral, with residue the weight `z_ρ α^{ℓ(ρ)}` of the Jack scalar product (VI (1.4)). -/
theorem macWeight_limit (ρ : PowType) : IsInt (ι (SymFun.macWeight macQ macT ρ)) ∧
    res (ι (SymFun.macWeight macQ macT ρ)) = SymFun.jackWeight (RatFunc.X : K) ρ := by
  have hk : ∀ k : ℕ+, IsInt (ι ((1 - macQ ^ (k : ℕ)) / (1 - macT ^ (k : ℕ)))) ∧
      res (ι ((1 - macQ ^ (k : ℕ)) / (1 - macT ^ (k : ℕ)))) = RatFunc.X := by
    intro k
    haveI : CharZero K := algebraRat.charZero _
    have hk0 : ((k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k.ne_zero
    have h := iota_one_sub_div k 0 0 k (by rw [Nat.cast_zero, zero_mul, zero_add]; exact hk0)
    simp only [pow_zero, mul_one, one_mul, Nat.cast_zero, add_zero, zero_mul, zero_add] at h
    refine ⟨h.1, ?_⟩
    rw [h.2, mul_div_cancel_left₀ _ hk0]
  have hp : ∀ k ∈ ρ.support,
      IsInt (ι (((1 - macQ ^ (k : ℕ)) / (1 - macT ^ (k : ℕ))) ^ ρ k)) := fun k _ => by
    rw [map_pow]; exact (hk k).1.pow _
  unfold SymFun.macWeight SymFun.jackWeight
  rw [map_mul, Finsupp.prod, map_prod]
  refine ⟨(isInt_ι_natCast _).mul (IsInt.prod hp), ?_⟩
  rw [res_mul (isInt_ι_natCast _) (IsInt.prod hp), res_ι_natCast, res_prod hp]
  congr 1
  rw [PowType.length, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, res_pow (hk k).1, (hk k).2]

/-- Macdonald's `b(a, l)` (the `b_λ(s)` of VI (6.20) at a cell of arm `a` and leg `l`) is integral,
with residue the Jack `b` of VI (10.10), `(l + 1 + a α)/(l + (a + 1) α)`. -/
theorem macB_limit (a l : ℕ) : IsInt (ι (macB a l)) ∧
    res (ι (macB a l)) = ((l : K) + 1 + (a : K) * RatFunc.X) / ((l : K) + ((a : K) + 1) * RatFunc.X) := by
  have e : macB a l = (1 - macQ ^ a * macT ^ (l + 1)) / (1 - macQ ^ (a + 1) * macT ^ l) := by
    rw [macB, show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      zpow_natCast]
  have h := iota_one_sub_div a (l + 1) (a + 1) l
    (natLinForm_ne_zero (Or.inl (Nat.succ_ne_zero a)))
  rw [e]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  push_cast
  ring

/-- The coefficientwise residue of a symmetric function over `ℚ(α)((ε))`, after `ι`. -/
def resSym (f : SymFun QQt) : SymFun K :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.mapRange (fun c => res (ι c)) (by simp [res]) (AddMonoidAlgebra.coeff f))

/-- All coefficients of `f` are integral after `ι`. -/
def IntSym (f : SymFun QQt) : Prop := ∀ ρ, IsInt (ι (MvPolynomial.coeff ρ f))

private theorem coeff_resSym_aux (f : SymFun QQt) (ρ : PowType) :
    MvPolynomial.coeff ρ (resSym f) = res (ι (MvPolynomial.coeff ρ f)) := rfl

/-- The coefficientwise residue of a sum of symmetric functions over `ℚ(q,t)` is the sum of their
coefficientwise residues. -/
theorem resSym_add (f g : SymFun QQt) : resSym (f + g) = resSym f + resSym g := by
  ext ρ
  rw [coeff_add, coeff_resSym_aux, coeff_resSym_aux, coeff_resSym_aux, coeff_add, map_add,
    res_add]

/-- `resSym` is multiplicative on integral symmetric functions. -/
theorem resSym_mul {f g : SymFun QQt} (hf : IntSym f) (hg : IntSym g) :
    resSym (f * g) = resSym f * resSym g := by
  classical
  ext ρ
  rw [coeff_resSym_aux, coeff_mul, coeff_mul, map_sum, res_sum_aux]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, res_mul (hf x.1) (hg x.2), coeff_resSym_aux, coeff_resSym_aux]

/-- The sum of two integral symmetric functions is integral. -/
theorem IntSym.add {f g : SymFun QQt} (hf : IntSym f) (hg : IntSym g) : IntSym (f + g) := by
  intro ρ
  rw [coeff_add, map_add]
  exact (hf ρ).add (hg ρ)

/-- The product of two integral symmetric functions is integral. -/
theorem IntSym.mul {f g : SymFun QQt} (hf : IntSym f) (hg : IntSym g) : IntSym (f * g) := by
  classical
  intro ρ
  rw [coeff_mul, map_sum]
  exact IsInt.sum fun x _ => by rw [map_mul]; exact (hf x.1).mul (hg x.2)

/-! ### Integral symmetric functions: monomials, constants, rational coefficients -/

theorem intSym_monomial (ρ : PowType) {c : QQt} (hc : IsInt (ι c)) :
    IntSym (monomial ρ c) := by
  classical
  intro σ
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · rw [map_zero]; exact IsInt.zero

theorem resSym_monomial (ρ : PowType) (c : QQt) :
    resSym (monomial ρ c) = monomial ρ (res (ι c)) := by
  classical
  ext σ
  rw [coeff_resSym_aux, coeff_monomial, coeff_monomial]
  split_ifs
  · rfl
  · rw [map_zero, res_zero_aux]

theorem intSym_C {c : QQt} (hc : IsInt (ι c)) : IntSym (C c) := intSym_monomial 0 hc

theorem resSym_C (c : QQt) : resSym (C c) = C (res (ι c)) := resSym_monomial 0 c

theorem intSym_one : IntSym 1 := by
  rw [← C_1]
  exact intSym_C (by rw [map_one]; exact IsInt.one)

theorem resSym_one : resSym 1 = 1 := by
  rw [← C_1, resSym_C, map_one, res_one_aux, C_1]

theorem intSym_zero : IntSym 0 := fun ρ => by rw [coeff_zero, map_zero]; exact IsInt.zero

theorem intSym_X (k : ℕ+) : IntSym (X k : SymFun QQt) :=
  intSym_monomial _ (by rw [map_one]; exact IsInt.one)

theorem resSym_X (k : ℕ+) : resSym (X k : SymFun QQt) = X k := by
  rw [X, resSym_monomial, map_one, res_one_aux]; rfl

theorem intSym_pMon (ρ : PowType) : IntSym (SymFun.pMon ρ : SymFun QQt) :=
  intSym_monomial ρ (by rw [map_one]; exact IsInt.one)

theorem resSym_pMon (ρ : PowType) : resSym (SymFun.pMon ρ : SymFun QQt) = SymFun.pMon ρ := by
  rw [SymFun.pMon, resSym_monomial, map_one, res_one_aux]; rfl

/-- A symmetric function with rational coefficients is integral. -/
theorem intSym_map_rat (f : SymFun ℚ) : IntSym (MvPolynomial.map (algebraMap ℚ QQt) f) := by
  intro ρ
  rw [coeff_map]
  exact (isInt_algebraMap_rat _).1

/-- The residue of a symmetric function with rational coefficients is the same function. -/
theorem resSym_map_rat (f : SymFun ℚ) :
    resSym (MvPolynomial.map (algebraMap ℚ QQt) f) = MvPolynomial.map (algebraMap ℚ K) f := by
  ext ρ
  rw [coeff_resSym_aux, coeff_map, coeff_map]
  exact (isInt_algebraMap_rat _).2

/-! ### Integral symmetric functions: ring operations -/

/-- The negative of an integral symmetric function is integral. -/
theorem IntSym.neg {f : SymFun QQt} (hf : IntSym f) : IntSym (-f) := fun ρ => by
  rw [coeff_neg, map_neg]
  exact isInt_neg_aux (hf ρ)

/-- The difference of two integral symmetric functions is integral. -/
theorem IntSym.sub {f g : SymFun QQt} (hf : IntSym f) (hg : IntSym g) : IntSym (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- If `ι(c)` is integral and `f` is an integral symmetric function, then `c f` is integral. -/
theorem IntSym.smul {c : QQt} {f : SymFun QQt} (hc : IsInt (ι c)) (hf : IntSym f) :
    IntSym (c • f) := by
  rw [smul_eq_C_mul]; exact (intSym_C hc).mul hf

/-- The integral symmetric functions, a subring of `SymFun QQt`. -/
def intSymSubring : Subring (SymFun QQt) where
  carrier := {f | IntSym f}
  mul_mem' := IntSym.mul
  one_mem' := intSym_one
  add_mem' := IntSym.add
  zero_mem' := intSym_zero
  neg_mem' := IntSym.neg

/-- Every power of an integral symmetric function is integral. -/
theorem IntSym.pow {f : SymFun QQt} (hf : IntSym f) (n : ℕ) : IntSym (f ^ n) :=
  intSymSubring.pow_mem (show f ∈ intSymSubring from hf) n

/-- A finite sum of integral symmetric functions is integral. -/
theorem IntSym.sum {ι' : Type*} {s : Finset ι'} {f : ι' → SymFun QQt}
    (h : ∀ i ∈ s, IntSym (f i)) : IntSym (∑ i ∈ s, f i) :=
  intSymSubring.sum_mem (fun i hi => show f i ∈ intSymSubring from h i hi)

/-- A finite product of integral symmetric functions is integral. -/
theorem IntSym.prod {ι' : Type*} {s : Finset ι'} {f : ι' → SymFun QQt}
    (h : ∀ i ∈ s, IntSym (f i)) : IntSym (∏ i ∈ s, f i) :=
  intSymSubring.prod_mem (fun i hi => show f i ∈ intSymSubring from h i hi)

theorem resSym_neg (f : SymFun QQt) : resSym (-f) = -resSym f := by
  ext ρ
  rw [coeff_neg, coeff_resSym_aux, coeff_resSym_aux, coeff_neg, map_neg, res_neg]

theorem resSym_sub (f g : SymFun QQt) : resSym (f - g) = resSym f - resSym g := by
  rw [sub_eq_add_neg, resSym_add, resSym_neg, sub_eq_add_neg]

theorem resSym_pow {f : SymFun QQt} (hf : IntSym f) (n : ℕ) : resSym (f ^ n) = resSym f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, resSym_one]
  | succ n ih => rw [pow_succ, pow_succ, resSym_mul (hf.pow n) hf, ih]

theorem resSym_prod {ι' : Type*} {s : Finset ι'} {f : ι' → SymFun QQt}
    (h : ∀ i ∈ s, IntSym (f i)) : resSym (∏ i ∈ s, f i) = ∏ i ∈ s, resSym (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, resSym_one]
  | @insert a s ha ih =>
    have h' : ∀ i ∈ s, IntSym (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      resSym_mul (h a (Finset.mem_insert_self a s)) (IntSym.prod h'), ih h']

end JackLimit

end
