import StanleyConj.MacPairPolynomial
import StanleyConj.PieriInduction

/-!
# Integer coefficients of the integral Macdonald pairing

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
§8, Example 11(b), p. 367, gives a conditional argument from Kostka integrality. Our proof
uses the vertical Pieri coefficient (6.13), the norm formula (6.19) and the vertical Pieri
rule (6.24)(iv), pp. 336 and 339–341.

The hook binomials have constant term one. Inverting them allows induction by removing the
last column over a localization of `ℤ[q,t]`. A rational polynomial in this localization has
integer coefficients, by induction on total degree.
-/

noncomputable section
open MvPolynomial Finset YoungDiagram SymFun
namespace MacZero

/-- Integer polynomials in the ordinary Macdonald parameters. -/
private abbrev ZPol := MvPolynomial (Fin 2) ℤ
/-- Extend the coefficients of a bivariate polynomial from integers to rationals. -/
private abbrev toRat := MvPolynomial.map (σ := Fin 2) (Int.castRingHom ℚ)
/-- View an integer polynomial as a rational function of the two parameters. -/
private abbrev toQt := (algebraMap Pol QQt).comp toRat

/-- Fractions of integer polynomials with a denominator of constant term one.
This subring supports subtraction when the leading Pieri term is isolated. -/
private def integralAtOrigin : Subring QQt where
  carrier := {x | ∃ a b : ZPol, constantCoeff b = 1 ∧ x * toQt b = toQt a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * d + c * b, b * d, by simp [hb, hd], ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    exact ⟨-a, b, hb, by rw [neg_mul, hx, map_neg]⟩
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨c, d, hd, hy⟩
    refine ⟨a * c, b * d, by simp [hb, hd], ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring

/-- If `a` or `b` is positive, `1 - q^a t^b` is nonzero and both it and its reciprocal lie in
`integralAtOrigin` because the binomial has constant term one. -/
private theorem hook_mem (a b : ℕ) (h : 0 < a ∨ 0 < b) :
    let x := 1 - macQ ^ a * macT ^ b
    x ≠ 0 ∧ x ∈ integralAtOrigin ∧ x⁻¹ ∈ integralAtOrigin := by
  let f : ZPol := 1 - X 0 ^ a * X 1 ^ b
  have hf : constantCoeff f = 1 := by
    rcases h with h | h <;> simp [f, zero_pow h.ne']
  have he : toQt f = 1 - macQ ^ a * macT ^ b := by simp [toQt, toRat, f, macQ, macT]
  have hn : toQt f ≠ 0 := by
    intro hz
    have hi := MacZero.algebraMap_pol_injective
    have hz' : toRat f = 0 := hi (by simpa using hz)
    have h0 := MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (hz'.trans (map_zero _).symm)
    simp [h0] at hf
  rw [← he]
  exact ⟨hn, ⟨f, 1, by simp, by simp⟩, ⟨1, f, hf, by rw [inv_mul_cancel₀ hn, map_one]⟩⟩

/-- The nonzero rational functions for which both the function and its reciprocal lie in
`integralAtOrigin`. This is the unit condition needed to divide by the leading Pieri
coefficient. -/
private def hookUnits : Submonoid QQt where
  carrier := {x | x ≠ 0 ∧ x ∈ integralAtOrigin ∧ x⁻¹ ∈ integralAtOrigin}
  one_mem' := ⟨one_ne_zero, integralAtOrigin.one_mem, by rw [inv_one]; exact integralAtOrigin.one_mem⟩
  mul_mem' := by
    rintro x y ⟨hx, hxr, hxi⟩ ⟨hy, hyr, hyi⟩
    exact ⟨mul_ne_zero hx hy, integralAtOrigin.mul_mem hxr hyr, by
      rw [mul_inv_rev]; exact integralAtOrigin.mul_mem hyi hxi⟩

/-- Division preserves the class of nonzero fractions for which both the
fraction and its reciprocal have integral denominators at the origin. -/
private theorem div_mem_hookUnits {x y : QQt} (hx : x ∈ hookUnits) (hy : y ∈ hookUnits) :
    x / y ∈ hookUnits := by
  rw [div_eq_mul_inv]
  exact hookUnits.mul_mem hx ⟨inv_ne_zero hy.1, hy.2.2, by simpa using hy.2.1⟩

/-- For any diagrams `μ, λ`, the product defining `vPieriCoeff μ λ` is a unit in
`integralAtOrigin`. For each pair of rows selected by Macdonald VI (6.13), p. 336, the
unchanged upper row is strictly longer in `μ` than the growing lower row. No vertical-strip
hypothesis is needed for the product. -/
private theorem vPieri_unit (μ lam : YoungDiagram) : vPieriCoeff μ lam ∈ hookUnits := by
  apply hookUnits.prod_mem
  intro j _
  apply hookUnits.prod_mem
  intro i hi
  obtain ⟨hij, he, hg⟩ := mem_filter.mp hi
  have hh := mem_range.mp hij
  have ha := lam.rowLen_anti i j hh.le
  apply div_mem_hookUnits
  · exact hookUnits.mul_mem (hook_mem _ _ (Or.inl (by omega))) (hook_mem _ _ (Or.inr (by omega)))
  · exact hookUnits.mul_mem (hook_mem _ _ (Or.inr (by omega))) (hook_mem _ _ (Or.inr (by omega)))

/-- The product of the lower Macdonald hooks and its inverse have integral
denominators of constant term one. -/
private theorem macC_unit (lam : YoungDiagram) : macC macQ macT lam ∈ hookUnits :=
  hookUnits.prod_mem fun _ _ => hook_mem _ _ (Or.inr (Nat.succ_pos _))

/-- For a Macdonald family, `⟨P_μ, P_λ⟩` belongs to `integralAtOrigin`. Orthogonality handles
distinct indices and the norm formula from Macdonald VI (6.19), p. 339, handles equal indices.
-/
private theorem norm_mem_origin {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (μ lam : YoungDiagram) : macForm macQ macT (P μ) (P lam) ∈ integralAtOrigin := by
  by_cases h : μ = lam
  · subst μ
    rw [MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds P hP]
    exact (div_mem_hookUnits (hookUnits.prod_mem fun _ _ => hook_mem _ _ (Or.inl (Nat.succ_pos _)))
      (macC_unit lam)).2.1
  · rw [hP.orthogonal μ lam h]
    exact integralAtOrigin.zero_mem

/-- For a Macdonald family and `r ≥ 1`, expanding `e_r` against either factor in
`⟨P_μ P_σ e_r, P_λ⟩` gives equal Pieri sums by Macdonald VI (6.24)(iv), pp. 340–341. Moving
`e_r` to the first factor lowers the degree of the second factor by `r`. -/
private theorem pair_pieri_transfer {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (μ σ lam : YoungDiagram) (r : ℕ) (hr : 1 ≤ r) :
    ∑ τ ∈ vStrips σ r, vPieriCoeff σ τ * macForm macQ macT (P μ * P τ) (P lam) =
      ∑ ν ∈ vStrips μ r, vPieriCoeff μ ν * macForm macQ macT (P ν * P σ) (P lam) := by
  have h (a b : YoungDiagram) :
      macForm macQ macT (P a * (P b * eFun r)) (P lam) =
        ∑ t ∈ vStrips b r, vPieriCoeff b t * macForm macQ macT (P a * P t) (P lam) := by
    rw [macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP b r hr, mul_sum]
    simp only [mul_smul_comm, macForm_sum_smul_left]
  rw [← h, mul_left_comm, h]
  exact sum_congr rfl fun t _ => by rw [mul_comm (P σ)]

/-- The empty partition indexes the unit in the monic Macdonald family. -/
private theorem macP_bot {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    P ⊥ = 1 := by
  apply toPoly_injective_of_homogeneous (n := 0) (N := 0) le_rfl
  · simpa [MacCongruence.size_bot'] using hP.homogeneous ⊥
  · exact MvPolynomial.isWeightedHomogeneous_one QQt _
  · rw [MacPieri.toPoly_P_bot hP, map_one]

/-- Suppose the values at the empty partition lie in `integralAtOrigin` and, whenever all
values at `σ` lie there, so do their vertical Pieri sums for each `r ≥ 1`. Then all values lie
in the ring. The leading Pieri coefficient is a unit, so we can solve for the leading term
after subtracting the others. -/
private theorem integral_by_pieri {ι : Type*} (v : YoungDiagram → ι → QQt)
    (hbot : ∀ t, v ⊥ t ∈ integralAtOrigin)
    (hstep : ∀ σ r, 1 ≤ r → (∀ t, v σ t ∈ integralAtOrigin) →
      ∀ t, ∑ τ ∈ vStrips σ r, vPieriCoeff σ τ * v τ t ∈ integralAtOrigin) :
    ∀ ν t, v ν t ∈ integralAtOrigin := by
  classical
  refine verticalPieri_induction (fun ν => ∀ t, v ν t ∈ integralAtOrigin) hbot ?_
  intro σ r n hr hrn _ hn hbase hrest t
  let I₀ := initSeg n r
  have h₀ : I₀ ∈ MacPieri.strips n r σ :=
    MacPieri.mem_strips.mpr ⟨card_initSeg hrn, MacPieri.anti_initSeg σ r⟩
  have hs := hstep σ r hr hbase t
  rw [sum_vStrips_by_rows σ r n hn] at hs
  rw [← add_sum_erase _ _ h₀] at hs
  have hl := integralAtOrigin.sub_mem hs (integralAtOrigin.sum_mem fun I hI =>
    integralAtOrigin.mul_mem (vPieri_unit σ (PairForm.addStrip σ I)).2.1 (hrest I hI t))
  rw [add_sub_cancel_right] at hl
  have hu := vPieri_unit σ (PairForm.addStrip σ I₀)
  simpa only [← mul_assoc, inv_mul_cancel₀ hu.1, one_mul] using integralAtOrigin.mul_mem hu.2.2 hl


/-- Moving `e_r` to the first input puts every three-point pairing of monic
Macdonald functions in the integral localization by induction on the second
input. The initial values come from the norm and orthogonality. -/
private theorem monic_pair_mem_origin {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν μ lam : YoungDiagram) : macForm macQ macT (P μ * P ν) (P lam) ∈ integralAtOrigin := by
  apply integral_by_pieri (fun τ (t : YoungDiagram × YoungDiagram) =>
    macForm macQ macT (P t.1 * P τ) (P t.2)) _ _ ν (μ, lam)
  · intro t
    rw [macP_bot hP, mul_one]
    exact norm_mem_origin hP t.1 t.2
  · intro σ r hr hbase t
    rw [pair_pieri_transfer hP t.1 σ t.2 r hr]
    exact integralAtOrigin.sum_mem fun u _ =>
      integralAtOrigin.mul_mem (vPieri_unit _ _).2.1 (hbase (u, t.2))

/-- Every finite-variable monomial coefficient of a monic Macdonald polynomial
has an integral denominator with constant term one. In a Pieri sum these are
coefficients of multiplication by the elementary symmetric polynomial. -/
private theorem macP_coeff_mem_origin {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (N : ℕ) : ∀ ν (d : Fin N →₀ ℕ), coeff d (toPoly N (P ν)) ∈ integralAtOrigin := by
  classical
  apply integral_by_pieri
  · intro d
    rw [macP_bot hP, map_one, coeff_one]
    split_ifs <;> first | exact integralAtOrigin.one_mem | exact integralAtOrigin.zero_mem
  · intro σ r hr hbase d
    have hp := congrArg (fun f => coeff d (toPoly N f))
      (macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP σ r hr)
    simp only [map_mul, map_sum, map_smul, coeff_sum, coeff_smul, smul_eq_mul, toPoly_eFun] at hp
    rw [← hp, coeff_mul]
    apply integralAtOrigin.sum_mem
    intro ij _
    apply integralAtOrigin.mul_mem (hbase _)
    rw [← MvPolynomial.map_esymm (Fin N) ℤ r (Int.castRingHom QQt), coeff_map]
    exact intCast_mem integralAtOrigin _

/-- A polynomial over `ℚ` that lies in `integralAtOrigin` has integer coefficients. Multiply
by an integer denominator of constant term one. At exponent `d`, only the constant term of the
denominator multiplies the unknown coefficient at `d`. Every other term involves a coefficient
of smaller total degree. -/
private theorem integral_of_mem_origin (p : Pol) (hp : algebraMap Pol QQt p ∈ integralAtOrigin) :
    ∃ f : ZPol, toRat f = p := by
  classical
  obtain ⟨a, b, hb, h⟩ := hp
  have he : p * toRat b = toRat a := MacZero.algebraMap_pol_injective (by rwa [map_mul])
  let Z := (Int.castRingHom ℚ).range
  have hall : ∀ n : ℕ, ∀ d : Fin 2 →₀ ℕ, d.degree = n → coeff d p ∈ Z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hd
      -- The term (d, 0) has multiplier one. All other terms have smaller first degree.
      have hh := congrArg (coeff d) he
      rw [coeff_mul, ← add_sum_erase _ _ (show (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d by simp)] at hh
      have hb0 : coeff 0 b = 1 := hb
      simp only [toRat, coeff_map, hb0, map_one, mul_one] at hh
      have hrest : (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0), coeff x.1 p *
          (Int.castRingHom ℚ) (coeff x.2 b)) ∈ Z := by
        apply Z.sum_mem
        rintro ⟨i, j⟩ hij
        obtain ⟨hne, hm⟩ := mem_erase.mp hij
        have hadd : i + j = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
        have hj : j ≠ 0 := by
          rintro rfl
          simp at hadd
          exact hne (Prod.ext hadd rfl)
        have hjd : j.degree ≠ 0 := fun hz => hj ((Finsupp.degree_eq_zero_iff j).mp hz)
        have hsum := congrArg Finsupp.degree hadd
        rw [map_add, hd] at hsum
        exact Z.mul_mem (ih _ (by omega : i.degree < n) i rfl) ⟨_, rfl⟩
      rw [eq_sub_of_add_eq hh]
      exact Z.sub_mem ⟨_, rfl⟩ hrest
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨d, _, rfl⟩ := mem_coeffs_iff.mp hc
  exact hall _ d rfl

end MacZero

namespace SymFun

/-- For every Macdonald family and every partition triple, `⟨J_μ J_ν, J_λ⟩` lies in `ℤ[q,t]`.

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
§8, Example 11(b), p. 367, derives this from the conjecture (8.18?). Here
`macPair_is_polynomial` gives a rational polynomial, and vertical Pieri induction with the
norm formula gives an integer denominator of constant term one. Together these imply
integrality. -/
theorem macPair_integral {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) : ∃ f : MvPolynomial (Fin 2) ℤ,
      algebraMap MacZero.Pol QQt (MvPolynomial.map (Int.castRingHom ℚ) f) =
        macPair macQ macT P μ ν lam := by
  obtain ⟨p, hp⟩ := macPair_is_polynomial hP μ ν lam
  obtain ⟨f, hf⟩ := MacZero.integral_of_mem_origin p (by
    rw [hp, MacZero.macPair_eq_mul]
    exact MacZero.integralAtOrigin.mul_mem ((MacZero.hookUnits.mul_mem
      (MacZero.hookUnits.mul_mem (MacZero.macC_unit μ) (MacZero.macC_unit ν)) (MacZero.macC_unit lam)).2.1)
      (MacZero.monic_pair_mem_origin hP ν μ lam))
  exact ⟨f, hf ▸ hp⟩

/-- For a Macdonald family in any `N` variables, the coefficient of the exponent vector formed
from the first `N` rows of `μ` in `J_λ` lies in `ℤ[q,t]`.

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
(8.3), p. 352, gives the normalization. Compare VI §8, Example 11(a), p. 367, which assumes
(8.18?). Here we combine the Laurent bound and regularity at the origin with integrality in
the localization from the vertical Pieri rule. -/
theorem macJ_monomial_integral {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (N : ℕ) (lam μ : YoungDiagram) : ∃ f : MvPolynomial (Fin 2) ℤ,
      algebraMap MacZero.Pol QQt (MvPolynomial.map (Int.castRingHom ℚ) f) =
        monCoeff N μ (macJ macQ macT P lam) := by
  have hreg : monCoeff N μ (macJ macQ macT P lam) ∈ MacZero.integralAtOrigin := by
    rw [macJ, monCoeff_smul]
    exact MacZero.integralAtOrigin.mul_mem (MacZero.macC_unit lam).2.1
      (MacZero.macP_coeff_mem_origin hP N lam _)
  have hr : MacZero.IsReg (monCoeff N μ (macJ macQ macT P lam)) := by
    obtain ⟨a, b, hb, he⟩ := hreg
    refine ⟨constantCoeff (MacZero.toRat a), MacZero.toRat a, MacZero.toRat b, ?_, he, ?_⟩ <;>
      simp [MacZero.toRat, constantCoeff_map, hb]
  have hl := MacCongruence.toPoly_mem_laurentPoly N (MacCongruence.macJ_isLaurent hP lam)
  obtain ⟨p, hp⟩ := MacZero.polynomial_of_laurent_of_regular
    (MacCongruence.mem_laurentPoly.mp hl (expVec μ N)) hr
  obtain ⟨f, hf⟩ := MacZero.integral_of_mem_origin p (hp ▸ hreg)
  exact ⟨f, hf ▸ hp⟩

end SymFun
