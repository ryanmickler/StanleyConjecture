import StanleyConj.ShiftedJackBar

/-!
# The bar monomial theorem of Naqvi, Sahi and Sergel

We prove `BarMonomialTheorem`. Put `r = α⁻¹`. For every `N > 0` there is a `ℚ(α)`-linear operator
`Ξ` on polynomials in `N` variables with the following two properties.

* Every coefficient of `Ξ(x^m)` is a polynomial in `r` with coefficients in `ℕ`.
* Let `S f(x) = f(-x)`. Let `f` be symmetric and homogeneous of degree `d`, and let `g` be a
  symmetric polynomial of degree at most `d` whose part of degree `d` is `f`. If `g` vanishes at
  `node N κ` for every partition `κ` with at most `N` rows and `|κ| < d`, then `S Ξ S f = g`.

**Source.** Y. Naqvi, S. Sahi and E. Sergel, *Interpolation polynomials, bar monomials, and their
positivity*, IMRN 2023 (8), 6809–6844,
[doi:10.1093/imrn/rnac049](https://doi.org/10.1093/imrn/rnac049),
[arXiv:2104.08598v1](https://arxiv.org/pdf/2104.08598v1#page=8), §§3–4. The result combines
Proposition 3.5, p. 9, with Theorem C, pp. 2 and 11, proved on p. 16. References marked NSS below
are to v1. Lean numbers the variables and the parts of a composition from zero.

**Difference from the source.** The source defines `Ξ` on the basis of nonsymmetric Jack polynomials
(Definition 3.1) and the bar monomial of `η` as `Ξ(x^η)` (Definition 3.10). It then deduces the
recursion (4.9) of Theorem 4.19. We take (4.9) as the definition of the bar monomials and prove that
they have the interpolation properties. The proof does not use Jack polynomials and has no admitted
result.

## Proof

1. **Bar monomials (`barMono`).** For a composition `η ≠ 0` let `η*` be `η` without its critical
   box, `w_η` its weight and `P[η]` the set of its nontrivial glissades. We define `barMono 0 = 1`
   and
   `barMono η = w_η · barMono η* + r · Σ_{γ ∈ P[η]} barMono γ`.
   All terms on the right belong to compositions of size `|η| - 1`. The coefficients are therefore
   in `ℕ[r]` (`barMono_isNatPolyR`). The degree is at most `|η|`, and the part of degree `|η|` is
   `x^η` (`barMono_degree_and_top`).
2. **Uniqueness (`eq_zero_of_eval_negBarNode`).** A polynomial of degree at most `d` is zero if it
   vanishes at `-barNode γ` for every composition `γ` with `|γ| ≤ d`. We clear denominators in `r`
   and set `r = 0`. The points become `-γ`, and a polynomial over `ℚ` of degree at most `d` that
   vanishes at all of them is zero by induction on `N` and `d`.
3. **Recursions and vanishing (`barMono_intertwine_and_vanish`).** By induction on `|η|` we prove
   three statements together:
   - `Φ⁺ (barMono η) = barMono (Φ η)`,
   - `σᵢ⁺ (barMono η) = barMono (sᵢ η)` for every adjacent transposition `sᵢ`,
   - `barMono η` vanishes at `-barNode γ` for every `γ` with `|γ| < |η|`.

   The first, and the second for `η_i ≠ η_{i+1}`, follow the source's Lemmas 4.14–4.17. The third
   follows from these two, since `Φ⁺` and `σᵢ⁺` preserve the vanishing condition and every `η ≠ 0`
   is obtained from a smaller composition by `Φ` and adjacent transpositions. The second for
   `η_i = η_{i+1}` follows from step 2, because both sides have the same top part.
4. **Symmetric polynomials (`barMonomialTheorem_holds`).** Extend `barMono` linearly to `Ξ`. If `f`
   is symmetric, step 3 gives `σᵢ⁺ (Ξ f) = Ξ f` for every `i`, hence `Ξ f` is symmetric. For
   symmetric homogeneous `f` of degree `d`, the difference of `S Ξ S f` and `g` has degree less than
   `d` and vanishes at `barNode γ` for every `γ` with `|γ| < d`. By step 2 it is zero.

**A sign slip in the source.** NSS (2.14) gives `∂ᵢ x_i = -1`, as in `demazure_X_left`, but the
proof of Lemma 4.16, p. 17, uses the value 1. Let `A_η = Σ_{γ ∈ P[η]} x̄^γ` and
`B_η = w_η x̄^{η*}`. In the exceptional case, where `i` is the critical row and `η_i - 1 > η_{i+1}`,
the source prints `σᵢ⁺ (A_η) = A_{sᵢη} - r x̄^{η*}` in Lemma 4.14, p. 16, and
`σᵢ⁺ (B_η) = B_{sᵢη} + r x̄^{η*}` in Lemma 4.16. The correct formulas are
`σᵢ⁺ (A_η) = A_{sᵢη} + x̄^{η*}`, by `glissades_swapComp`, and `σᵢ⁺ (B_η) = B_{sᵢη} - r x̄^{η*}`. The
two terms cancel in `B_η + r A_η`, so Lemma 4.17 and Theorem 4.19 hold as stated.
-/

open SymFun MvPolynomial

open scoped Classical

noncomputable section

namespace ShiftedJack
namespace NSSProof

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "A" => NodePoly

/-- The inverse Jack parameter `r = α⁻¹` in `ℚ(α)`. -/
private abbrev rParam : K := α⁻¹

/-- Evaluation of a polynomial over `ℚ` at `r = α⁻¹`. -/
private abbrev aevalR : Polynomial ℚ →ₐ[ℚ] K := Polynomial.aeval rParam

/-! ## Polynomials in `r = α⁻¹` -/

/-- The parameter `α` is nonzero in `ℚ(α)`. -/
private theorem jackAlpha_ne_zero : (α : K) ≠ 0 := by
  change (RatFunc.X : RatFunc ℚ) ≠ 0
  exact RatFunc.X_ne_zero

/-- The parameter `r = α⁻¹` is nonzero. -/
private theorem rParam_ne_zero : rParam ≠ 0 :=
  inv_ne_zero jackAlpha_ne_zero

/-- The reversed polynomial `∑_{i ≤ M} p_{M-i} X^i` of a polynomial `p` of degree at most `M`. -/
private def revPoly (M : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (M + 1), Polynomial.C (p.coeff (M - i)) * Polynomial.X ^ i

/-- For `p` of degree at most `M`, the value of `revPoly M p` at `r` is `r^M p(α)`. -/
private theorem aevalR_revPoly (M : ℕ) (p : Polynomial ℚ) (hp : p.natDegree ≤ M) :
    aevalR (revPoly M p) = rParam ^ M * algebraMap (Polynomial ℚ) K p := by
  have hα : (α : K) ≠ 0 := jackAlpha_ne_zero
  have hX : algebraMap (Polynomial ℚ) K Polynomial.X = α := RatFunc.algebraMap_X
  have hp_sum : p = ∑ j ∈ Finset.range (M + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ j :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_rhs => rw [hp_sum]
  rw [revPoly, map_sum, map_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j => rParam ^ M *
    algebraMap (Polynomial ℚ) K (Polynomial.C (p.coeff j) * Polynomial.X ^ j)) (M + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : M + 1 - 1 - i = M - i := by omega
  rw [hsub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    map_mul, map_pow, hX]
  have hC : algebraMap (Polynomial ℚ) K (Polynomial.C (p.coeff (M - i))) =
      algebraMap ℚ K (p.coeff (M - i)) :=
    (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) K (p.coeff (M - i))).symm
  rw [hC]
  have hpow : rParam ^ M * α ^ (M - i) = rParam ^ i := by
    have hsplit : M = (M - i) + i := by omega
    conv_lhs => arg 1; rw [hsplit, pow_add]
    rw [show rParam ^ (M - i) * rParam ^ i * α ^ (M - i) =
      (rParam * α) ^ (M - i) * rParam ^ i by rw [mul_pow]; ring]
    rw [inv_mul_cancel₀ hα, one_pow, one_mul]
  calc algebraMap ℚ K (p.coeff (M - i)) * rParam ^ i
      = algebraMap ℚ K (p.coeff (M - i)) * (rParam ^ M * α ^ (M - i)) := by rw [hpow]
    _ = rParam ^ M * (algebraMap ℚ K (p.coeff (M - i)) * α ^ (M - i)) := by ring

/-- The map `p ↦ p(r)` from `ℚ[X]` to `ℚ(α)` is injective. -/
private theorem aevalR_injective : Function.Injective aevalR := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hne
  have hX : algebraMap (Polynomial ℚ) K Polynomial.X = α := RatFunc.algebraMap_X
  have hα : (α : K) ≠ 0 := jackAlpha_ne_zero
  let D := p.natDegree
  have hmul : algebraMap (Polynomial ℚ) K (revPoly D p) = α ^ D * aevalR p := by
    have hp_sum : p = ∑ j ∈ Finset.range (D + 1),
        Polynomial.C (p.coeff j) * Polynomial.X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow p
    conv_rhs => rw [hp_sum]
    rw [revPoly, map_sum, map_sum, Finset.mul_sum]
    rw [← Finset.sum_range_reflect (fun j => α ^ D *
      aevalR (Polynomial.C (p.coeff j) * Polynomial.X ^ j)) (D + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : D + 1 - 1 - i = D - i := by omega
    rw [hsub, map_mul, map_pow, hX, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    have hC : algebraMap (Polynomial ℚ) K (Polynomial.C (p.coeff (D - i))) =
        algebraMap ℚ K (p.coeff (D - i)) :=
      (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) K (p.coeff (D - i))).symm
    rw [hC]
    have hpow : α ^ D * rParam ^ (D - i) = α ^ i := by
      have hsplit : D = (D - i) + i := by omega
      conv_lhs => arg 1; rw [hsplit, pow_add]
      rw [show α ^ (D - i) * α ^ i * rParam ^ (D - i) =
        (α * rParam) ^ (D - i) * α ^ i by rw [mul_pow]; ring]
      rw [mul_inv_cancel₀ hα, one_pow, one_mul]
    calc algebraMap ℚ K (p.coeff (D - i)) * α ^ i
        = algebraMap ℚ K (p.coeff (D - i)) *
            (α ^ D * rParam ^ (D - i)) := by rw [hpow]
      _ = α ^ D * (algebraMap ℚ K (p.coeff (D - i)) *
            rParam ^ (D - i)) := by ring
  rw [hp, mul_zero] at hmul
  have hzero : revPoly D p = 0 :=
    (IsFractionRing.injective (Polynomial ℚ) K) (hmul.trans (map_zero _).symm)
  have hc0 : (revPoly D p).coeff 0 = p.leadingCoeff := by
    rw [revPoly, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one, Nat.sub_zero,
        Polynomial.leadingCoeff]
    · intro b _ hb
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hb), mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  rw [hzero, Polynomial.coeff_zero] at hc0
  exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hc0.symm

/-- Every element of `ℚ(α)` is a quotient `a(r) / b(r)` with `a, b ∈ ℚ[X]` and `b ≠ 0`. -/
private theorem exists_aevalR_div (c : K) :
    ∃ a b : Polynomial ℚ, b ≠ 0 ∧ c = aevalR a / aevalR b := by
  let p := RatFunc.num c
  let q := RatFunc.denom c
  have hq : q ≠ 0 := RatFunc.denom_ne_zero c
  let M := max p.natDegree q.natDegree
  have hpM : p.natDegree ≤ M := le_max_left _ _
  have hqM : q.natDegree ≤ M := le_max_right _ _
  refine ⟨revPoly M p, revPoly M q, ?_, ?_⟩
  · intro h0
    have h1 := aevalR_revPoly M q hqM
    rw [h0, map_zero] at h1
    have hqK : algebraMap (Polynomial ℚ) K q ≠ 0 := by
      intro hz
      exact hq ((IsFractionRing.injective (Polynomial ℚ) K) (hz.trans (map_zero _).symm))
    exact mul_ne_zero (pow_ne_zero M rParam_ne_zero) hqK h1.symm
  · rw [aevalR_revPoly M p hpM, aevalR_revPoly M q hqM,
      mul_div_mul_left _ _ (pow_ne_zero M rParam_ne_zero)]
    exact (RatFunc.num_div_denom c).symm

/-- For integers `a ≠ 0` and `b`, the element `a + b r` of `ℚ(α)` is nonzero. -/
private theorem int_add_mul_rParam_ne_zero {a b : ℤ} (ha : a ≠ 0) :
    (a : K) + (b : K) * rParam ≠ 0 := by
  intro h
  have heq : aevalR (Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X) = 0 := by
    simpa [aevalR, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] using h
  have hp0 : Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X = 0 :=
    aevalR_injective (heq.trans (map_zero _).symm)
  have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) hp0
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_zero] at hc
  have ha0 : (a : ℚ) = 0 := by simpa using hc
  exact ha (by exact_mod_cast ha0)

/-! ## Vanishing on a simplex over `ℚ` -/

/-- The degree of an exponent vector is the sum of its entries. -/
private theorem degree_eq_sum {N : ℕ} (m : Fin N →₀ ℕ) :
    m.degree = ∑ i : Fin N, m i := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi)

/-- A nonzero exponent vector has positive degree. -/
private theorem degree_pos_of_ne_zero {N : ℕ} {m : Fin N →₀ ℕ} (hm : m ≠ 0) :
    0 < m.degree := by
  rw [degree_eq_sum, Finset.sum_pos_iff]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
  exact ⟨i, Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩

/-- An exponent vector in the support of `p` has degree at most the total degree of `p`. -/
private theorem degree_le_totalDegree {N : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin N) R} {m : Fin N →₀ ℕ} (hm : m ∈ p.support) :
    m.degree ≤ p.totalDegree := by
  rw [Finsupp.degree_apply]
  exact MvPolynomial.le_totalDegree hm

/-- Substituting polynomials of degree at most one does not increase the total degree. -/
private theorem totalDegree_aeval_le_of_le_one {N : ℕ} {R : Type*} [CommSemiring R]
    (f : Fin N → MvPolynomial (Fin N) R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin N) R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hprod : (m.prod fun i e => f i ^ e).totalDegree ≤ m.degree := by
    rw [Finsupp.prod, Finsupp.degree_apply]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (totalDegree_pow (f i) (m i)).trans ?_
    simpa [mul_one] using Nat.mul_le_mul_left (m i) (hf i)
  exact hprod.trans (degree_le_totalDegree hm)

/-- Applying a ring homomorphism to the coefficients does not increase the total degree. -/
private theorem totalDegree_map_le {N : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial (Fin N) R) :
    (MvPolynomial.map φ p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, MvPolynomial.coeff_map] at hm
  have hcm : coeff m p ≠ 0 := fun h => hm (by rw [h, map_zero])
  exact MvPolynomial.le_totalDegree (mem_support_iff.mpr hcm)

/-- A polynomial over `ℚ` in `N` variables of degree at most `d` is zero if it vanishes at `-γ` for
every `γ ∈ ℕ^N` with `|γ| ≤ d`. -/
private theorem eq_zero_of_eval_neg_simplex :
    ∀ (N d : ℕ) (q : MvPolynomial (Fin N) ℚ),
      q.totalDegree ≤ d →
      (∀ γ : Fin N →₀ ℕ, γ.degree ≤ d → eval (fun i => -(γ i : ℚ)) q = 0) →
      q = 0
  | 0, d, q, _, hv => by
    have hq : q = C (coeff 0 q) := by
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      subst hm
      simp
    have h0 := hv 0 (by simp)
    rw [hq, eval_C] at h0
    rw [hq, h0, map_zero]
  | N + 1, 0, q, hdeg, hv => by
    have hq : q = C (coeff 0 q) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [coeff_C, ite_eq_right (fun h => hm h.symm)]
        by_contra hne
        have hle := degree_le_totalDegree (mem_support_iff.mpr hne)
        have hpos := degree_pos_of_ne_zero hm
        omega
    have h0 := hv 0 (by simp)
    rw [hq, eval_C] at h0
    rw [hq, h0, map_zero]
  | N + 1, d + 1, q, hdeg, hv => by
    let e := MvPolynomial.finSuccEquiv ℚ N
    let P := e q
    -- Step 1: the constant term `P.coeff 0` (setting `x_0 = 0`) vanishes on the `N`-simplex.
    have hcoeff0 : P.coeff 0 = 0 := by
      refine eq_zero_of_eval_neg_simplex N (d + 1) (P.coeff 0) ?_ ?_
      · rw [totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hcm : coeff m (P.coeff 0) = coeff (Finsupp.cons 0 m) q := by
          rw [MvPolynomial.finSuccEquiv_coeff_coeff]
        have hmem : Finsupp.cons 0 m ∈ q.support := by
          rw [mem_support_iff, ← hcm]
          exact mem_support_iff.mp hm
        have hle := degree_le_totalDegree hmem
        have hdeg_cons : (Finsupp.cons (0 : ℕ) m).degree = m.degree := by
          rw [degree_eq_sum, degree_eq_sum, Fin.sum_univ_succ]
          simp
        change m.degree ≤ d + 1
        omega
      · intro γ' hγ'
        let γ : Fin (N + 1) →₀ ℕ := Finsupp.cons 0 γ'
        have hγ_deg : γ.degree ≤ d + 1 := by
          have : γ.degree = γ'.degree := by
            rw [degree_eq_sum, degree_eq_sum, Fin.sum_univ_succ]
            simp [γ]
          omega
        have hval := hv γ hγ_deg
        have hev : eval (fun i : Fin (N + 1) => -(γ i : ℚ)) q =
            eval (fun i : Fin N => -(γ' i : ℚ)) (P.coeff 0) := by
          have h1 := MvPolynomial.eval_eq_eval_mv_eval' (s := fun i : Fin N => -(γ' i : ℚ))
            (y := -(γ 0 : ℚ)) q
          have hcons : Fin.cons (-(γ 0 : ℚ)) (fun i : Fin N => -(γ' i : ℚ)) =
              (fun i : Fin (N + 1) => -(γ i : ℚ)) := by
            ext i
            refine Fin.cases ?_ ?_ i <;> simp [γ]
          rw [hcons] at h1
          have hγ0 : -(γ 0 : ℚ) = 0 := by simp [γ]
          rw [h1, hγ0]
          change (Polynomial.eval 0 (Polynomial.map (eval fun i => -(γ' i : ℚ)) P)) = _
          rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
        rw [← hev, hval]
    -- Step 2: since `P.coeff 0 = 0`, `X 0` divides `q`: `q = X 0 * q₁`.
    have hPX : P = Polynomial.X * P.divX := by
      have h := (Polynomial.X_mul_divX_add P).symm
      rw [hcoeff0, map_zero, add_zero] at h
      exact h
    let q₁ : MvPolynomial (Fin (N + 1)) ℚ := e.symm P.divX
    have hq_fac : q = X 0 * q₁ := by
      apply e.injective
      rw [map_mul, MvPolynomial.finSuccEquiv_X_zero]
      dsimp only [q₁, P]
      rw [AlgEquiv.apply_symm_apply]
      exact hPX
    -- Step 3: `q₁.totalDegree ≤ d`.
    have hq₁_deg : q₁.totalDegree ≤ d := by
      rw [totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have hcm : coeff (m + Finsupp.single 0 1) q = coeff m q₁ := by
        rw [hq_fac, MvPolynomial.coeff_X_mul']
        simp
      have hmem : m + Finsupp.single 0 1 ∈ q.support := by
        rw [mem_support_iff, hcm]
        exact mem_support_iff.mp hm
      have hle := degree_le_totalDegree hmem
      have hdeg_add : (m + Finsupp.single (0 : Fin (N + 1)) 1).degree = m.degree + 1 := by
        rw [map_add, Finsupp.degree_single]
      change m.degree ≤ d
      omega
    -- Step 4: shift `x_0 ↦ x_0 - 1` and apply IH on `d`.
    let shiftNeg : MvPolynomial (Fin (N + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (N + 1)) ℚ :=
      aeval (fun i : Fin (N + 1) => if i = 0 then X 0 - 1 else X i)
    let shiftPos : MvPolynomial (Fin (N + 1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (N + 1)) ℚ :=
      aeval (fun i : Fin (N + 1) => if i = 0 then X 0 + 1 else X i)
    have hq₂_deg : (shiftNeg q₁).totalDegree ≤ d := by
      have h1 : (shiftNeg q₁).totalDegree ≤ q₁.totalDegree := by
        refine totalDegree_aeval_le_of_le_one _ (fun i => ?_) q₁
        split_ifs
        · exact (totalDegree_sub _ _).trans (max_le (by rw [MvPolynomial.totalDegree_X]) (by simp))
        · rw [MvPolynomial.totalDegree_X]
      omega
    have hq₂_zero : shiftNeg q₁ = 0 := by
      refine eq_zero_of_eval_neg_simplex (N + 1) d (shiftNeg q₁) hq₂_deg ?_
      intro δ hδ
      let γ : Fin (N + 1) →₀ ℕ := δ + Finsupp.single 0 1
      have hγ_deg : γ.degree ≤ d + 1 := by
        have : γ.degree = δ.degree + 1 := by
          dsimp only [γ]; rw [map_add, Finsupp.degree_single]
        omega
      have hvγ := hv γ hγ_deg
      rw [hq_fac, map_mul, eval_X] at hvγ
      have hγ0_ne : -(γ 0 : ℚ) ≠ 0 := by
        have : γ 0 = δ 0 + 1 := by simp [γ]
        rw [this]
        exact neg_ne_zero.mpr (by positivity)
      have hq1_val : eval (fun i => -(γ i : ℚ)) q₁ = 0 :=
        (mul_eq_zero.mp hvγ).resolve_left hγ0_ne
      have hev : eval (fun i => -(δ i : ℚ)) (shiftNeg q₁) = eval (fun i => -(γ i : ℚ)) q₁ := by
        have hcomp : (aeval (fun i => -(δ i : ℚ))).comp shiftNeg = aeval (fun i => -(γ i : ℚ)) := by
          apply MvPolynomial.algHom_ext
          intro i
          by_cases hi : i = 0
          · subst hi; simp [shiftNeg, γ]; ring
          · simp [shiftNeg, γ, hi]
        simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp q₁
      rw [hev, hq1_val]
    have hq₁_zero : q₁ = 0 := by
      have hcomp : shiftPos (shiftNeg q₁) = q₁ := by
        have hid : shiftPos.comp shiftNeg = AlgHom.id ℚ (MvPolynomial (Fin (N + 1)) ℚ) := by
          apply MvPolynomial.algHom_ext
          intro i
          by_cases hi : i = 0
          · subst hi; simp [shiftPos, shiftNeg]
          · simp [shiftPos, shiftNeg, hi]
        exact AlgHom.congr_fun hid q₁
      rw [← hcomp, hq₂_zero, map_zero]
    rw [hq_fac, hq₁_zero, mul_zero]

/-! ## Interpolation nodes of compositions -/

section FixedN

variable {N : ℕ}

/-- The total order on `Fin N` that sorts the entries of `γ` in weakly decreasing order, with ties
broken by the index: `i` precedes `j` if `γ_i > γ_j`, or if `γ_i = γ_j` and `i < j`. -/
private def sortLt (γ : Fin N →₀ ℕ) (i j : Fin N) : Prop :=
  γ j < γ i ∨ (γ j = γ i ∧ i < j)

/-- The order `sortLt` is decidable. -/
private instance (γ : Fin N →₀ ℕ) (i j : Fin N) : Decidable (sortLt γ i j) := by
  unfold sortLt; infer_instance

/-- The number of indices after `i` in the order `sortLt γ`. For a partition it is `N - 1 - i`. -/
private def rankInv (γ : Fin N →₀ ℕ) (i : Fin N) : ℕ :=
  (Finset.univ.filter fun j : Fin N => sortLt γ i j).card

/-- The order `sortLt` is irreflexive. -/
private theorem sortLt_irrefl (γ : Fin N →₀ ℕ) (i : Fin N) : ¬ sortLt γ i i := by
  simp [sortLt]

/-- The order `sortLt` is transitive. -/
private theorem sortLt_trans {γ : Fin N →₀ ℕ} {i j k : Fin N}
    (hij : sortLt γ i j) (hjk : sortLt γ j k) : sortLt γ i k := by
  rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hjk with h3 | ⟨h3, h4⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h3.trans h1, h2.trans h4⟩

/-- Any two indices are equal or comparable in the order `sortLt`. -/
private theorem sortLt_trichotomy (γ : Fin N →₀ ℕ) (i j : Fin N) :
    sortLt γ i j ∨ i = j ∨ sortLt γ j i := by
  rcases lt_trichotomy (γ i) (γ j) with h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inr ⟨h.symm, hij⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h, hji⟩))
  · exact Or.inl (Or.inl h)

/-- The value `rankInv γ i` is less than `N`, since `i` itself is not counted. -/
private theorem rankInv_lt (γ : Fin N →₀ ℕ) (i : Fin N) : rankInv γ i < N := by
  have hsub : (Finset.univ.filter fun j : Fin N => sortLt γ i j) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    exact sortLt_irrefl γ j (Finset.mem_filter.mp hj).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  have hN : 0 < N := Fin.pos i
  rw [rankInv]
  omega

/-- If `i` precedes `j` in the order `sortLt γ`, then `rankInv γ j < rankInv γ i`. -/
private theorem rankInv_lt_of_sortLt {γ : Fin N →₀ ℕ} {i j : Fin N}
    (h : sortLt γ i j) : rankInv γ j < rankInv γ i := by
  rw [rankInv, rankInv]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ k, sortLt_trans h hk.2⟩
  · intro heq
    have hmem : j ∈ Finset.univ.filter (fun k : Fin N => sortLt γ i k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact sortLt_irrefl γ j hmem.2

/-- Distinct indices have distinct values of `rankInv γ`. -/
private theorem rankInv_injective (γ : Fin N →₀ ℕ) : Function.Injective (rankInv γ) := by
  intro i j hij
  rcases sortLt_trichotomy γ i j with h | rfl | h
  · exact absurd hij (ne_of_gt (rankInv_lt_of_sortLt h))
  · rfl
  · exact absurd hij (ne_of_lt (rankInv_lt_of_sortLt h))

/-- The interpolation node `γ̄` of a composition `γ`, with coordinates `γ_i + r · rankInv γ i`. This
is NSS (2.3) for `ρ = r(N-1, …, 1, 0)`. -/
private def barNode (γ : Fin N →₀ ℕ) (i : Fin N) : K :=
  (γ i : K) + rParam * ((rankInv γ i : ℕ) : K)

/-- The composition formed by the first `N` row lengths of the partition `κ`. -/
private def partComp (N : ℕ) (κ : YoungDiagram) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin N => κ.rowLen i.val)

/-- The entry of `partComp N κ` at `i` is the length of row `i` of `κ`. -/
private theorem partComp_apply (κ : YoungDiagram) (i : Fin N) :
    partComp N κ i = κ.rowLen i.val := rfl

/-- For a partition with at most `N` rows, `partComp N κ` has size `|κ|`. -/
private theorem partComp_degree {κ : YoungDiagram} (hκ : κ.length ≤ N) :
    (partComp N κ).degree = κ.size := by
  rw [degree_eq_sum]
  have h1 : (∑ i : Fin N, partComp N κ i) = ∑ i ∈ Finset.range N, κ.rowLen i := by
    simp only [partComp_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => κ.rowLen i)]
  rw [h1]
  have h2 : ∑ i ∈ Finset.range N, κ.rowLen i = ∑ i ∈ Finset.range κ.length, κ.rowLen i := by
    symm
    refine Finset.sum_subset (Finset.range_mono hκ) fun i _ hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    by_contra hne
    have hpos : 0 < κ.rowLen i := Nat.pos_of_ne_zero hne
    have hmem : (i, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    have hlt : i < κ.length := YoungDiagram.mem_iff_lt_colLen.mp hmem
    omega
  rw [h2]
  -- `κ.size = ∑ i < κ.length, κ.rowLen i`
  have hcells : κ.cells = (Finset.range κ.length).biUnion
      (fun i => (Finset.range (κ.rowLen i)).map ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · intro h
      have hi : i < κ.length :=
        YoungDiagram.mem_iff_lt_colLen.mp (κ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le j⟩) h)
      exact ⟨i, hi, j, YoungDiagram.mem_iff_lt_rowLen.mp h, rfl⟩
    · rintro ⟨i', _, j', hj', h⟩
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hj'
  rw [YoungDiagram.size, hcells, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_map, Finset.card_range]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_map] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h⟩
    exact hij (Prod.mk.inj h).1.symm

/-- For `m ≤ N` there are `m` elements of `Fin N` less than `m`. -/
private theorem card_filter_val_lt (m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter fun x : Fin N => x.val < m).card = m := by
  calc (Finset.univ.filter fun x : Fin N => x.val < m).card
      = (Finset.range m).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · intro x _ y _ hxy
          exact Fin.ext hxy
        · intro t ht
          have htm := Finset.mem_range.mp ht
          exact ⟨⟨t, lt_of_lt_of_le htm hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htm⟩, rfl⟩
    _ = m := Finset.card_range m

/-- The node of the composition `partComp N κ` is the partition node `node N κ`. -/
private theorem barNode_partComp (κ : YoungDiagram) (i : Fin N) :
    barNode (partComp N κ) i = node N κ i := by
  have hrank : rankInv (partComp N κ) i = N - 1 - i.val := by
    have hfilt : (Finset.univ.filter fun j : Fin N => sortLt (partComp N κ) i j) =
        Finset.univ.filter fun j : Fin N => i < j := by
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, sortLt, partComp_apply]
      constructor
      · rintro (h | ⟨_, hij⟩)
        · by_contra hle
          have hji : j.val ≤ i.val := not_lt.mp hle
          have hanti : κ.rowLen i.val ≤ κ.rowLen j.val := κ.rowLen_anti _ _ hji
          omega
        · exact hij
      · intro hij
        have hanti : κ.rowLen j.val ≤ κ.rowLen i.val := κ.rowLen_anti _ _ (le_of_lt hij)
        rcases hanti.lt_or_eq with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hij⟩
    rw [rankInv, hfilt]
    calc (Finset.univ.filter fun j : Fin N => i < j).card
        = (Finset.range (N - 1 - i.val)).card := by
          refine Finset.card_bij (fun j _ => j.val - i.val - 1) ?_ ?_ ?_
          · intro j hj
            have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
            have hjN := j.isLt
            exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 : i.val < j₁.val := (Finset.mem_filter.mp hj₁).2
            have h2 : i.val < j₂.val := (Finset.mem_filter.mp hj₂).2
            exact Fin.ext (by omega)
          · intro t ht
            have ht' := Finset.mem_range.mp ht
            have hiN := i.isLt
            refine ⟨⟨i.val + 1 + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact Fin.mk_lt_mk.mpr (by omega)
            · dsimp; omega
      _ = N - 1 - i.val := Finset.card_range _
  rw [barNode, node, partComp_apply, hrank]

/-- For every composition `γ` the coordinates of `barNode γ` are a permutation of those of
`node N κ`, where `κ` is a partition with at most `N` rows and `|κ| = |γ|`. -/
private theorem barNode_perm_node (γ : Fin N →₀ ℕ) :
    ∃ (κ : YoungDiagram) (σ : Equiv.Perm (Fin N)),
      κ.length ≤ N ∧ κ.size = γ.degree ∧ ∀ i : Fin N, barNode γ i = node N κ (σ i) := by
  let f : Fin N → Fin N := fun i => ⟨N - 1 - rankInv γ i, by
    have := rankInv_lt γ i; omega⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval := congrArg Fin.val hij
    dsimp [f] at hval
    have hi := rankInv_lt γ i
    have hj := rankInv_lt γ j
    exact rankInv_injective γ (by omega)
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_val : ∀ i : Fin N, (σ i).val = N - 1 - rankInv γ i := fun _ => rfl
  let a : Fin N → ℕ := fun t => γ (σ.symm t)
  have ha_anti : Antitone a := by
    intro t₁ t₂ ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · have hr : rankInv γ (σ.symm t₂) < rankInv γ (σ.symm t₁) := by
        have h1 := hσ_val (σ.symm t₁)
        have h2 := hσ_val (σ.symm t₂)
        rw [Equiv.apply_symm_apply] at h1 h2
        have hb1 := rankInv_lt γ (σ.symm t₁)
        have hb2 := rankInv_lt γ (σ.symm t₂)
        have htv : t₁.val < t₂.val := hlt
        omega
      rcases sortLt_trichotomy γ (σ.symm t₁) (σ.symm t₂) with h | heq | h
      · rcases h with hlt' | ⟨heq', _⟩
        · exact le_of_lt hlt'
        · exact le_of_eq heq'
      · exact absurd (congrArg (rankInv γ) heq) (ne_of_gt hr)
      · exact absurd (rankInv_lt_of_sortLt h) (not_lt.mpr (le_of_lt hr))
  let L : List ℕ := (List.ofFn a).filter (· ≠ 0)
  have hL_sorted : L.Pairwise (· ≥ ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact ha_anti (Fin.mk_le_mk.mpr (le_of_lt hij))
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    simp only [L, List.mem_filter, ne_eq, decide_eq_true_eq] at hx
    exact Nat.pos_of_ne_zero hx.2
  let κ : YoungDiagram := YoungDiagram.ofRowLens L (List.sortedGE_iff_pairwise.mpr hL_sorted)
  have hrowLen : ∀ t : Fin N, κ.rowLen t.val = a t := by
    -- Since `a` is antitone, filtering out zeros keeps the exact prefix of nonzero entries.
    have hprefix : ∃ k ≤ N, (∀ i : Fin N, i.val < k ↔ a i ≠ 0) ∧
        L = (List.ofFn a).take k := by
      let S := Finset.univ.filter (fun i : Fin N => a i ≠ 0)
      let k0 := S.card
      have hleN : k0 ≤ N := (Finset.card_le_univ S).trans (by simp)
      have hdown : ∀ x y : Fin N, x ≤ y → a y ≠ 0 → a x ≠ 0 := fun x y hxy hy => by
        have := ha_anti hxy; omega
      have hSEq : S = Finset.univ.filter (fun x : Fin N => x.val < k0) := by
        refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_filter_val_lt k0 hleN])
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        by_contra hge
        push Not at hge
        have hsub : Finset.univ.filter (fun x : Fin N => x.val < j.val + 1) ⊆ S := by
          intro x hx
          rw [Finset.mem_filter] at hx hj ⊢
          exact ⟨Finset.mem_univ x, hdown x j (Fin.mk_le_mk.mpr (by omega)) hj.2⟩
        have hc := Finset.card_le_card hsub
        rw [card_filter_val_lt (j.val + 1) j.isLt] at hc
        omega
      have hS_init : ∀ i : Fin N, i.val < k0 ↔ a i ≠ 0 := fun i => by
        have hmem : i ∈ S ↔ i ∈ Finset.univ.filter (fun x : Fin N => x.val < k0) := by
          rw [hSEq]
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem.symm
      refine ⟨k0, hleN, hS_init, ?_⟩
      conv_lhs => rw [show L = ((List.ofFn a).take k0 ++ (List.ofFn a).drop k0).filter (· ≠ 0) by
        rw [List.take_append_drop]]
      rw [List.filter_append]
      have h1 : ((List.ofFn a).take k0).filter (· ≠ 0) = (List.ofFn a).take k0 := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_take, List.getElem_ofFn]
        rw [List.length_take, List.length_ofFn] at hi
        have hiN : i < N := lt_of_lt_of_le hi (min_le_right _ _)
        have hiS : i < k0 := lt_of_lt_of_le hi (min_le_left _ _)
        exact decide_eq_true ((hS_init ⟨i, hiN⟩).mp hiS)
      have h2 : ((List.ofFn a).drop k0).filter (· ≠ 0) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_drop, List.getElem_ofFn]
        rw [List.length_drop, List.length_ofFn] at hi
        have hiN : k0 + i < N := by omega
        have hzero : a ⟨k0 + i, hiN⟩ = 0 := by
          by_contra hne
          have := (hS_init ⟨k0 + i, hiN⟩).mpr hne
          dsimp at this; omega
        simp [hzero]
      rw [h1, h2, List.append_nil]
    obtain ⟨k, hkN, hkiff, hLeq⟩ := hprefix
    intro t
    have hLlen : L.length = k := by
      rw [hLeq, List.length_take, List.length_ofFn, min_eq_left hkN]
    by_cases ht : t.val < k
    · have hmemL : t.val < L.length := by omega
      have hrow := YoungDiagram.rowLen_ofRowLens (w := L)
        (hw := List.sortedGE_iff_pairwise.mpr hL_sorted) ⟨t.val, hmemL⟩
      dsimp only [κ]
      rw [hrow]
      change L[t.val]'hmemL = a t
      simp only [hLeq, List.getElem_take, List.getElem_ofFn]
    · have hzero_κ : κ.rowLen t.val = 0 := by
        by_contra hne
        have hpos : 0 < κ.rowLen t.val := Nat.pos_of_ne_zero hne
        have hmem : (t.val, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
        rw [YoungDiagram.mem_ofRowLens] at hmem
        obtain ⟨hltL, _⟩ := hmem
        omega
      have hzero_a : a t = 0 := by
        by_contra hne
        exact ht ((hkiff t).mpr hne)
      rw [hzero_κ, hzero_a]
  have hlen : κ.length ≤ N := by
    by_contra hgt
    push Not at hgt
    have hmem : (N, 0) ∈ κ := YoungDiagram.mem_iff_lt_colLen.mpr hgt
    have hLle : L.length ≤ N :=
      (List.length_filter_le _ _).trans (by simp)
    rw [YoungDiagram.mem_ofRowLens] at hmem
    obtain ⟨hltL, _⟩ := hmem
    omega
  refine ⟨κ, σ, hlen, ?_, ?_⟩
  · rw [← partComp_degree hlen, degree_eq_sum, degree_eq_sum]
    calc ∑ t : Fin N, partComp N κ t
        = ∑ t : Fin N, γ (σ.symm t) := Finset.sum_congr rfl fun t _ => by
            rw [partComp_apply, hrowLen t]
      _ = ∑ i : Fin N, γ i := Equiv.sum_comp σ.symm γ
  · intro i
    rw [barNode, node, hrowLen (σ i)]
    dsimp only [a]
    rw [Equiv.symm_apply_apply, hσ_val i]
    have hr := rankInv_lt γ i
    have hN : 0 < N := Fin.pos i
    have hsub : N - 1 - (N - 1 - rankInv γ i) = rankInv γ i := by omega
    rw [hsub]

/-- **Uniqueness of nonsymmetric interpolation** (NSS Theorem 2.8, p. 6). A polynomial over `ℚ(α)`
in `N` variables of degree at most `d` is zero if it vanishes at `-barNode γ` for every composition
`γ` with `|γ| ≤ d`. -/
private theorem eq_zero_of_eval_negBarNode (d : ℕ) (f : A N)
    (hdeg : f.totalDegree ≤ d)
    (hv : ∀ γ : Fin N →₀ ℕ, γ.degree ≤ d → eval (fun i => -barNode γ i) f = 0) :
    f = 0 := by
  by_contra hne
  -- Express every coefficient of `f` as `aevalR (a m) / aevalR (b m)`.
  have hex : ∀ m : Fin N →₀ ℕ, ∃ a b : Polynomial ℚ, b ≠ 0 ∧ coeff m f = aevalR a / aevalR b :=
    fun m => exists_aevalR_div (coeff m f)
  choose a b hb hab using hex
  let D : Polynomial ℚ := ∏ m ∈ f.support, b m
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hb m
  have hD_K : aevalR D ≠ 0 := fun h => hD_ne (aevalR_injective (h.trans (map_zero _).symm))
  let c : (Fin N →₀ ℕ) → Polynomial ℚ := fun m =>
    if m ∈ f.support then a m * ∏ k ∈ f.support.erase m, b k else 0
  let F : MvPolynomial (Fin N) (Polynomial ℚ) := ∑ m ∈ f.support, monomial m (c m)
  have hF_map : MvPolynomial.map aevalR.toRingHom F = C (aevalR D) * f := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
    simp only [F, coeff_sum, coeff_monomial]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp only [ite_true, c, ite_eq_left hm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_mul, hab m]
        have hD_split : D = b m * ∏ k ∈ f.support.erase m, b k :=
          (Finset.mul_prod_erase f.support b hm).symm
        have hbm_ne : aevalR (b m) ≠ 0 := fun h =>
          hb m (aevalR_injective (h.trans (map_zero _).symm))
        rw [hD_split, map_mul]
        field_simp [hbm_ne]
      · intro k _ hkm; rw [ite_eq_right hkm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · have : coeff m f = 0 := not_ne_iff.mp (mem_support_iff.not.mp hm)
        simp [this]
      · intro k hk
        rw [ite_eq_right (fun (heq : k = m) => hm (heq ▸ hk))]
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hF_map
    exact mul_ne_zero (C_ne_zero.mpr hD_K) hne hF_map.symm
  have hF_deg : F.totalDegree ≤ d := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun m hm => ?_
    exact (MvPolynomial.totalDegree_monomial_le m _).trans ((le_totalDegree hm).trans hdeg)
  -- `F` vanishes at the polynomial nodes `-γ_i - X * rankInv γ i` in `ℚ[X]`.
  have hF_val : ∀ γ : Fin N →₀ ℕ, γ.degree ≤ d →
      eval (fun i : Fin N =>
        -Polynomial.C (γ i : ℚ) - Polynomial.X * Polynomial.C ((rankInv γ i : ℕ) : ℚ)) F = 0 := by
    intro γ hγ
    apply aevalR_injective
    rw [map_zero]
    have heval : aevalR (eval (fun i : Fin N =>
        -Polynomial.C (γ i : ℚ) - Polynomial.X * Polynomial.C ((rankInv γ i : ℕ) : ℚ)) F) =
        eval (fun i => -barNode γ i) (MvPolynomial.map aevalR.toRingHom F) := by
      rw [MvPolynomial.eval_map]
      change aevalR.toRingHom (eval₂ (RingHom.id _) _ F) = _
      rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
      congr 1
      funext i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_neg,
        map_mul, Polynomial.aeval_X, barNode, map_natCast]
      ring
    rw [heval, hF_map, map_mul, hv γ hγ, mul_zero]
  -- Divide `F` by the highest common power of `X`, by strong induction on the sum of the degrees.
  have hstrip : ∀ (n : ℕ) (G : MvPolynomial (Fin N) (Polynomial ℚ)),
      G ≠ 0 → G.totalDegree ≤ d →
      (∑ m ∈ G.support, (coeff m G).natDegree) ≤ n →
      (∀ γ : Fin N →₀ ℕ, γ.degree ≤ d →
        eval (fun i : Fin N =>
          -Polynomial.C (γ i : ℚ) - Polynomial.X * Polynomial.C ((rankInv γ i : ℕ) : ℚ)) G = 0) →
      False := by
    intro n
    induction n with
    | zero =>
      intro G hG_ne hG_deg hsum hG_val
      -- Every coefficient of `G` has `natDegree = 0`, so `eval 0` is injective on coefficients.
      let q : MvPolynomial (Fin N) ℚ := MvPolynomial.map (Polynomial.evalRingHom 0) G
      have hq_ne : q ≠ 0 := by
        obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hG_ne
        have hnat0 : (coeff m G).natDegree = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm).trans hsum)
        have hcm_ne : coeff m G ≠ 0 := mem_support_iff.mp hm
        have hq_m : coeff m q ≠ 0 := by
          rw [MvPolynomial.coeff_map]
          have heq := Polynomial.eq_C_of_natDegree_eq_zero hnat0
          intro hz
          apply hcm_ne
          rw [heq]
          have : (coeff m G).coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            simpa using hz
          simp [this]
        intro hq0; rw [hq0, coeff_zero] at hq_m; exact hq_m rfl
      have hq_deg : q.totalDegree ≤ d := (totalDegree_map_le _ _).trans hG_deg
      have hq_val : ∀ γ : Fin N →₀ ℕ, γ.degree ≤ d → eval (fun i => -(γ i : ℚ)) q = 0 := by
        intro γ hγ
        have h := congrArg (Polynomial.evalRingHom 0) (hG_val γ hγ)
        rw [map_zero] at h
        have hconv : Polynomial.evalRingHom 0 (eval (fun i : Fin N =>
            -Polynomial.C (γ i : ℚ) - Polynomial.X * Polynomial.C ((rankInv γ i : ℕ) : ℚ)) G) =
            eval (fun i => -(γ i : ℚ)) q := by
          rw [MvPolynomial.eval_map]
          change (Polynomial.evalRingHom 0) (eval₂ (RingHom.id _) _ G) = _
          rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
          congr 1
          funext i
          simp
        rw [← hconv, h]
      exact hq_ne (eq_zero_of_eval_neg_simplex N d q hq_deg hq_val)
    | succ n ih =>
      intro G hG_ne hG_deg hsum hG_val
      let q : MvPolynomial (Fin N) ℚ := MvPolynomial.map (Polynomial.evalRingHom 0) G
      by_cases hq0 : q = 0
      · -- Every coefficient has constant term 0, so `X` divides every coefficient of `G`.
        let G' : MvPolynomial (Fin N) (Polynomial ℚ) :=
          ∑ m ∈ G.support, monomial m (coeff m G).divX
        have hG_eq : G = C Polynomial.X * G' := by
          apply MvPolynomial.ext
          intro m
          rw [MvPolynomial.coeff_C_mul]
          simp only [G', coeff_sum, coeff_monomial]
          by_cases hm : m ∈ G.support
          · rw [Finset.sum_eq_single m]
            · simp only [ite_true]
              have hc0 : (coeff m G).coeff 0 = 0 := by
                have := congrArg (coeff m) hq0
                rw [Polynomial.coeff_zero_eq_eval_zero]
                simpa [q, MvPolynomial.coeff_map] using this
              have hdiv := (Polynomial.X_mul_divX_add (coeff m G)).symm
              rw [hc0, map_zero, add_zero] at hdiv
              exact hdiv
            · intro k _ hkm; rw [ite_eq_right hkm]
            · intro hnot; exact absurd hm hnot
          · rw [Finset.sum_eq_zero]
            · have : coeff m G = 0 := not_ne_iff.mp (mem_support_iff.not.mp hm)
              simp [this]
            · intro k hk; rw [ite_eq_right (fun (heq : k = m) => hm (heq ▸ hk))]
        have hG'_ne : G' ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hG_eq; exact hG_ne hG_eq
        have hG'_deg : G'.totalDegree ≤ d := by
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          refine Finset.sup_le fun m hm => ?_
          exact (MvPolynomial.totalDegree_monomial_le m _).trans ((le_totalDegree hm).trans hG_deg)
        have hG'_val : ∀ γ : Fin N →₀ ℕ, γ.degree ≤ d →
            eval (fun i : Fin N =>
              -Polynomial.C (γ i : ℚ) - Polynomial.X * Polynomial.C ((rankInv γ i : ℕ) : ℚ)) G' = 0 := by
          intro γ hγ
          have h := hG_val γ hγ
          rw [hG_eq, map_mul, eval_C] at h
          exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
        have hG'_supp : G'.support ⊆ G.support := by
          intro m hm
          rw [mem_support_iff] at hm
          by_contra hnot
          apply hm
          simp only [G', coeff_sum, coeff_monomial]
          exact Finset.sum_eq_zero fun k hk => ite_eq_right (fun (heq : k = m) => hnot (heq ▸ hk))
        have hG'_coeff : ∀ m ∈ G.support, coeff m G' = (coeff m G).divX := by
          intro m hm
          simp only [G', coeff_sum, coeff_monomial]
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; rw [ite_eq_right hkm]
          · intro hnot; exact absurd hm hnot
        have hsum_lt : (∑ m ∈ G'.support, (coeff m G').natDegree) <
            ∑ m ∈ G.support, (coeff m G).natDegree := by
          have hle_sum : (∑ m ∈ G'.support, (coeff m G').natDegree) ≤
              ∑ m ∈ G.support, (coeff m G').natDegree :=
            Finset.sum_le_sum_of_subset_of_nonneg hG'_supp (fun _ _ _ => Nat.zero_le _)
          refine lt_of_le_of_lt hle_sum ?_
          obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hG_ne
          refine Finset.sum_lt_sum ?_ ⟨m0, hm0, ?_⟩
          · intro m hm
            rw [hG'_coeff m hm]
            exact Polynomial.natDegree_divX_le
          · rw [hG'_coeff m0 hm0]
            have hne0 : coeff m0 G ≠ 0 := mem_support_iff.mp hm0
            have hc0 : (coeff m0 G).coeff 0 = 0 := by
              have := congrArg (coeff m0) hq0
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simpa [q, MvPolynomial.coeff_map] using this
            have hpos : 0 < (coeff m0 G).natDegree := by
              by_contra h0
              have hdeg0 : (coeff m0 G).natDegree = 0 := Nat.eq_zero_of_not_pos h0
              rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, hc0, map_zero] at hne0
              exact hne0 rfl
            have hmul : coeff m0 G = Polynomial.X * (coeff m0 G).divX := by
              have hdiv := (Polynomial.X_mul_divX_add (coeff m0 G)).symm
              rw [hc0, map_zero, add_zero] at hdiv
              exact hdiv
            have hdiv_ne : (coeff m0 G).divX ≠ 0 := by
              intro hd0; rw [hd0, mul_zero] at hmul; exact hne0 hmul
            have hnd : (coeff m0 G).natDegree = (coeff m0 G).divX.natDegree + 1 := by
              conv_lhs => rw [hmul]
              rw [Polynomial.natDegree_X_mul hdiv_ne]
            omega
        exact ih G' hG'_ne hG'_deg (by omega) hG'_val
      · have hq_deg : q.totalDegree ≤ d := (totalDegree_map_le _ _).trans hG_deg
        have hq_val : ∀ γ : Fin N →₀ ℕ, γ.degree ≤ d → eval (fun i => -(γ i : ℚ)) q = 0 := by
          intro γ hγ
          have h := congrArg (Polynomial.evalRingHom 0) (hG_val γ hγ)
          rw [map_zero] at h
          have hconv : Polynomial.evalRingHom 0 (eval (fun i : Fin N =>
              -Polynomial.C (γ i : ℚ) - Polynomial.X * Polynomial.C ((rankInv γ i : ℕ) : ℚ)) G) =
              eval (fun i => -(γ i : ℚ)) q := by
            rw [MvPolynomial.eval_map]
            change (Polynomial.evalRingHom 0) (eval₂ (RingHom.id _) _ G) = _
            rw [MvPolynomial.hom_eval₂, RingHom.comp_id]
            congr 1
            funext i
            simp
          rw [← hconv, h]
        exact hq0 (eq_zero_of_eval_neg_simplex N d q hq_deg hq_val)
  exact hstrip (∑ m ∈ F.support, (coeff m F).natDegree) F hF_ne hF_deg le_rfl hF_val

/-! ## The critical box, glissades and bar monomials -/

/-- The largest entry `m[η]` of a composition `η` (NSS Definition 4.1). -/
private def critVal (η : Fin N →₀ ℕ) : ℕ :=
  Finset.univ.sup η

/-- The largest entry of a nonzero composition is positive. -/
private theorem critVal_pos {η : Fin N →₀ ℕ} (hη : η ≠ 0) : 0 < critVal η := by
  obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by
    by_contra hall; push Not at hall; exact hη (Finsupp.ext hall)
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.le_sup (f := fun j => η j) (Finset.mem_univ i))

/-- Every entry of `η` is at most `critVal η`. -/
private theorem le_critVal (η : Fin N →₀ ℕ) (i : Fin N) : η i ≤ critVal η :=
  Finset.le_sup (f := fun j => η j) (Finset.mem_univ i)

/-- For `N > 0` some entry of `η` equals `critVal η`. -/
private theorem exists_eq_critVal (hN : 0 < N) (η : Fin N →₀ ℕ) :
    ∃ i : Fin N, η i = critVal η := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => η j)
  exact ⟨i, hi.symm⟩

/-- The critical row `k[η]`, the first index at which `η` has its largest entry (NSS Definition
4.1). -/
private def critRow (hN : 0 < N) (η : Fin N →₀ ℕ) : Fin N :=
  (Finset.univ.filter fun i : Fin N => η i = critVal η).min'
    (by
      obtain ⟨i, hi⟩ := exists_eq_critVal hN η
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

/-- The entry of `η` in its critical row is `critVal η`. -/
private theorem critRow_spec (hN : 0 < N) (η : Fin N →₀ ℕ) :
    η (critRow hN η) = critVal η := by
  unfold critRow
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun i : Fin N => η i = critVal η) _)).2

/-- The entries of `η` before the critical row are less than `critVal η`. -/
private theorem lt_critVal_of_lt_critRow (hN : 0 < N) (η : Fin N →₀ ℕ) {j : Fin N}
    (hj : j < critRow hN η) : η j < critVal η := by
  have hle := le_critVal η j
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · have hmem : j ∈ Finset.univ.filter (fun i : Fin N => η i = critVal η) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
    exact absurd (Finset.min'_le _ j hmem) (not_le.mpr hj)

/-- An index `k` is the critical row if `η_k` is greater than all earlier entries and at least all
later ones (NSS (4.1)). -/
private theorem eq_critRow_of_max (hN : 0 < N) (η : Fin N →₀ ℕ) (k : Fin N)
    (hlt : ∀ j : Fin N, j < k → η j < η k)
    (hle : ∀ j : Fin N, k ≤ j → η j ≤ η k) :
    critRow hN η = k := by
  have hmax : critVal η = η k := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      rcases lt_or_ge j k with h | h
      · exact le_of_lt (hlt j h)
      · exact hle j h
    · exact le_critVal η k
  have hk_mem : k ∈ Finset.univ.filter (fun i : Fin N => η i = critVal η) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmax.symm⟩
  apply le_antisymm
  · exact Finset.min'_le _ k hk_mem
  · by_contra hlt'
    push Not at hlt'
    have h1 := hlt (critRow hN η) hlt'
    rw [critRow_spec, hmax] at h1
    exact lt_irrefl _ h1

/-- The critical leg `l[η]`, the number of `j > k` with `η_j = m` plus the number of `j < k` with
`η_j = m - 1`, where `k` is the critical row and `m` the largest entry (NSS (4.2)). -/
private def critLeg (hN : 0 < N) (η : Fin N →₀ ℕ) : ℕ :=
  let k := critRow hN η
  let m := critVal η
  (Finset.univ.filter fun j : Fin N => k < j ∧ η j = m).card +
  (Finset.univ.filter fun j : Fin N => j < k ∧ η j = m - 1).card

/-- The critical leg is at most `N - 1`. -/
private theorem critLeg_le (hN : 0 < N) (η : Fin N →₀ ℕ) : critLeg hN η ≤ N - 1 := by
  let k := critRow hN η
  let m := critVal η
  let S₁ := Finset.univ.filter fun j : Fin N => k < j ∧ η j = m
  let S₂ := Finset.univ.filter fun j : Fin N => j < k ∧ η j = m - 1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have h1 := (Finset.mem_filter.mp hj1).2.1
    have h2 := (Finset.mem_filter.mp hj2).2.1
    exact lt_asymm h1 h2
  have hsub : S₁ ∪ S₂ ⊆ Finset.univ.erase k := by
    intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    rcases Finset.mem_union.mp hj with h1 | h2
    · exact lt_irrefl _ (Finset.mem_filter.mp h1).2.1
    · exact lt_irrefl _ (Finset.mem_filter.mp h2).2.1
  calc critLeg hN η = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
    _ = N - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

/-- The weight `w_η = x_k + (m - 1) + r (N - 1 - l[η])` of a composition with critical row `k` and
largest entry `m` (NSS Definition 4.12). -/
private def critWt (hN : 0 < N) (η : Fin N →₀ ℕ) : A N :=
  X (critRow hN η) + C ((critVal η - 1 : ℕ) : K) +
    C (((N - 1 - critLeg hN η : ℕ) : K) * rParam)

/-- The composition `η*` obtained from `η` by deleting the critical box (NSS Definition 4.4). -/
private def delCrit (hN : 0 < N) (η : Fin N →₀ ℕ) : Fin N →₀ ℕ :=
  η - Finsupp.single (critRow hN η) 1

/-- The entries of `η*` are those of `η`, except that the entry in the critical row is smaller by
one. -/
private theorem delCrit_apply (hN : 0 < N) (η : Fin N →₀ ℕ) (j : Fin N) :
    delCrit hN η j = if j = critRow hN η then η j - 1 else η j := by
  by_cases h : j = critRow hN η
  · subst h; simp [delCrit]
  · simp [delCrit, h]

/-- For `η ≠ 0` the composition `η*` has size `|η| - 1`. -/
private theorem delCrit_degree (hN : 0 < N) {η : Fin N →₀ ℕ} (hη : η ≠ 0) :
    (delCrit hN η).degree = η.degree - 1 := by
  have hk_pos : 1 ≤ η (critRow hN η) := by
    rw [critRow_spec]; exact critVal_pos hη
  rw [degree_eq_sum, degree_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (critRow hN η)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (critRow hN η))]
  have hrest : ∑ j ∈ Finset.univ.erase (critRow hN η), delCrit hN η j =
      ∑ j ∈ Finset.univ.erase (critRow hN η), η j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [delCrit_apply, ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [hrest, delCrit_apply, ite_eq_left rfl]
  omega

/-- The composition obtained from `η` by deleting the critical box and moving `l` boxes from the
critical row to row `j`. -/
private def glissMove (hN : 0 < N) (η : Fin N →₀ ℕ) (j : Fin N) (l : ℕ) : Fin N →₀ ℕ :=
  (delCrit hN η - Finsupp.single (critRow hN η) l) + Finsupp.single j l

/-- The condition on `(j, l)` for `glissMove η j l` to be a nontrivial glissade: `l > 0`, and
`η_k - η_j - l - 1` is positive for `j < k` and nonnegative for `j > k`, where `k` is the critical
row (NSS (4.5)). -/
private def IsGlissPair (hN : 0 < N) (η : Fin N →₀ ℕ) (j : Fin N) (l : ℕ) : Prop :=
  0 < l ∧ ((j < critRow hN η ∧ η j + l + 1 < critVal η) ∨
           (critRow hN η < j ∧ η j + l + 1 ≤ critVal η))

/-- The entries of `glissMove η j l`, for `j` different from the critical row `k`: they are
`η_k - 1 - l` at `k`, `η_j + l` at `j`, and those of `η` elsewhere. -/
private theorem glissMove_apply (hN : 0 < N) (η : Fin N →₀ ℕ) {j : Fin N} {l : ℕ}
    (hj : j ≠ critRow hN η) (i : Fin N) :
    glissMove hN η j l i =
      if i = critRow hN η then η i - 1 - l
      else if i = j then η i + l
      else η i := by
  simp only [glissMove, Finsupp.add_apply, Finsupp.tsub_apply, delCrit_apply, Finsupp.single_apply]
  by_cases hik : i = critRow hN η
  · subst hik
    simp [hj]
  · by_cases hij : i = j
    · subst hij
      simp [hik, Ne.symm hik]
    · simp [hik, Ne.symm hik, hij, Ne.symm hij]

/-- A nontrivial glissade of `η` has size `|η| - 1`. -/
private theorem glissMove_degree (hN : 0 < N) {η : Fin N →₀ ℕ} {j : Fin N} {l : ℕ}
    (h : IsGlissPair hN η j l) :
    (glissMove hN η j l).degree = η.degree - 1 := by
  have hjne : j ≠ critRow hN η := by
    rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ne_of_lt h1
    · exact ne_of_gt h1
  have hbound : 1 + l ≤ η (critRow hN η) := by
    rw [critRow_spec]
    rcases h.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hη : η ≠ 0 := by
    intro h0; subst h0; simp at hbound
  rw [degree_eq_sum, degree_eq_sum]
  let k := critRow hN η
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem]
  have hrest : ∑ i ∈ (Finset.univ.erase k).erase j, glissMove hN η j l i =
      ∑ i ∈ (Finset.univ.erase k).erase j, η i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij := (Finset.mem_erase.mp hi).1
    have hik := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [glissMove_apply hN η hjne, ite_eq_right hik, ite_eq_right hij]
  rw [hrest, glissMove_apply hN η hjne k, ite_eq_left rfl,
    glissMove_apply hN η hjne j, ite_eq_right hjne, ite_eq_left rfl]
  dsimp only [k] at *
  omega

/-- The set `P[η]` of nontrivial glissades of `η` (NSS (4.3)). -/
private def glissades (hN : 0 < N) (η : Fin N →₀ ℕ) : Finset (Fin N →₀ ℕ) :=
  ((Finset.univ ×ˢ Finset.range (critVal η + 1)).filter fun p : Fin N × ℕ =>
    IsGlissPair hN η p.1 p.2).image fun p => glissMove hN η p.1 p.2

/-- The elements of `P[η]` are the compositions `glissMove η j l` for the pairs `(j, l)` satisfying
`IsGlissPair`. -/
private theorem mem_glissades_iff (hN : 0 < N) (η γ : Fin N →₀ ℕ) :
    γ ∈ glissades hN η ↔ ∃ j l, IsGlissPair hN η j l ∧ γ = glissMove hN η j l := by
  simp only [glissades, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, l, ⟨_, hgl⟩, rfl⟩
    exact ⟨j, l, hgl, rfl⟩
  · rintro ⟨j, l, hgl, rfl⟩
    refine ⟨j, l, ⟨?_, hgl⟩, rfl⟩
    rcases hgl.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- Every element of `P[η]` has size `|η| - 1`. -/
private theorem degree_of_mem_glissades (hN : 0 < N) {η γ : Fin N →₀ ℕ}
    (hγ : γ ∈ glissades hN η) : γ.degree = η.degree - 1 := by
  obtain ⟨j, l, hgl, rfl⟩ := (mem_glissades_iff hN η γ).mp hγ
  exact glissMove_degree hN hgl

/-- The bar monomial of `η`, defined by recursion on `|η|`. It is 1 for `η = 0`, and otherwise `w_η`
times the bar monomial of `η*`, plus `r` times the sum of the bar monomials of the elements of
`P[η]`. The source defines it as `Ξ(x^η)` and proves this formula as Theorem 4.19, p. 18. -/
private def barMono (hN : 0 < N) (η : Fin N →₀ ℕ) : A N :=
  if hη : η = 0 then 1
  else
    critWt hN η * barMono hN (delCrit hN η) +
      C rParam * ∑ γ ∈ (glissades hN η).attach, barMono hN γ.1
termination_by η.degree
decreasing_by
  · have hpos := degree_pos_of_ne_zero hη
    rw [delCrit_degree hN hη]; omega
  · have hpos := degree_pos_of_ne_zero hη
    rw [degree_of_mem_glissades hN γ.2]; omega

/-- The bar monomial of the zero composition is 1. -/
private theorem barMono_zero (hN : 0 < N) : barMono hN 0 = 1 := by
  rw [barMono]; simp

/-- The recursion defining the bar monomials, NSS (4.9): for `η ≠ 0`,
`barMono η = w_η · barMono η* + r · ∑_{γ ∈ P[η]} barMono γ`. -/
private theorem barMono_of_ne_zero (hN : 0 < N) {η : Fin N →₀ ℕ} (hη : η ≠ 0) :
    barMono hN η = critWt hN η * barMono hN (delCrit hN η) +
      C rParam * ∑ γ ∈ glissades hN η, barMono hN γ := by
  rw [barMono, dite_eq_right hη, Finset.sum_attach (glissades hN η) (fun γ => barMono hN γ)]

/-! ## Positivity and the top part of bar monomials -/

/-- All coefficients of `f` are polynomials in `r` with coefficients in `ℕ`. -/
private def IsNatPolyR (f : A N) : Prop :=
  ∀ k : Fin N →₀ ℕ, ∃ p : Polynomial ℕ, coeff k f = Polynomial.aeval rParam p

/-- The zero polynomial has coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_zero : IsNatPolyR (0 : A N) := fun _ => ⟨0, by simp⟩

/-- The polynomial 1 has coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_one : IsNatPolyR (1 : A N) := fun k => by
  rw [coeff_one]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- Sums of polynomials with coefficients in `ℕ[r]` have coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_add {f g : A N} (hf : IsNatPolyR f) (hg : IsNatPolyR g) :
    IsNatPolyR (f + g) := fun k => by
  obtain ⟨p, hp⟩ := hf k
  obtain ⟨q, hq⟩ := hg k
  exact ⟨p + q, by rw [coeff_add, map_add, hp, hq]⟩

/-- Finite sums of polynomials with coefficients in `ℕ[r]` have coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_sum {ι : Type*} (s : Finset ι) (f : ι → A N)
    (hf : ∀ i ∈ s, IsNatPolyR (f i)) : IsNatPolyR (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isNatPolyR_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isNatPolyR_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Products of polynomials with coefficients in `ℕ[r]` have coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_mul {f g : A N} (hf : IsNatPolyR f) (hg : IsNatPolyR g) :
    IsNatPolyR (f * g) := fun k => by
  rw [coeff_mul]
  let S := Finset.HasAntidiagonal.antidiagonal k
  have hterm : ∀ ij ∈ S,
      ∃ p : Polynomial ℕ, coeff ij.1 f * coeff ij.2 g = Polynomial.aeval rParam p := fun ij _ => by
    obtain ⟨p, hp⟩ := hf ij.1
    obtain ⟨q, hq⟩ := hg ij.2
    exact ⟨p * q, by rw [map_mul, hp, hq]⟩
  choose ps hps using hterm
  refine ⟨∑ ij ∈ S.attach, ps ij.1 ij.2, ?_⟩
  rw [map_sum]
  change ∑ ij ∈ S, coeff ij.1 f * coeff ij.2 g = _
  rw [← Finset.sum_attach S (fun ij => coeff ij.1 f * coeff ij.2 g)]
  exact Finset.sum_congr rfl fun ij _ => hps ij.1 ij.2

/-- The variables have coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_X (i : Fin N) : IsNatPolyR (X i : A N) := fun k => by
  rw [coeff_X]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- Natural number constants have coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_C_nat (n : ℕ) : IsNatPolyR (C (n : K) : A N) := fun k => by
  rw [coeff_C]
  split_ifs
  · exact ⟨Polynomial.C n, by simp⟩
  · exact ⟨0, by simp⟩

/-- The constant `r` has coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_C_rParam : IsNatPolyR (C rParam : A N) := fun k => by
  rw [coeff_C]
  split_ifs
  · exact ⟨Polynomial.X, by simp⟩
  · exact ⟨0, by simp⟩

/-- The weight `w_η` has coefficients in `ℕ[r]`. -/
private theorem isNatPolyR_critWt (hN : 0 < N) (η : Fin N →₀ ℕ) :
    IsNatPolyR (critWt hN η) := by
  rw [critWt, map_mul]
  exact isNatPolyR_add (isNatPolyR_add (isNatPolyR_X _) (isNatPolyR_C_nat _))
    (isNatPolyR_mul (isNatPolyR_C_nat _) isNatPolyR_C_rParam)

/-- **Positivity of bar monomials.** Every coefficient of `barMono η` is in `ℕ[r]`. This is the
positivity in NSS Theorem C. -/
private theorem barMono_isNatPolyR (hN : 0 < N) : ∀ η : Fin N →₀ ℕ, IsNatPolyR (barMono hN η) := by
  intro η
  suffices h : ∀ d (γ : Fin N →₀ ℕ), γ.degree = d → IsNatPolyR (barMono hN γ) from h η.degree η rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro γ hγd
    by_cases hγ : γ = 0
    · subst hγ; rw [barMono_zero]; exact isNatPolyR_one
    · rw [barMono_of_ne_zero hN hγ]
      have hdpos : 0 < d := hγd ▸ degree_pos_of_ne_zero hγ
      refine isNatPolyR_add
        (isNatPolyR_mul (isNatPolyR_critWt hN γ)
          (ih (d - 1) (by omega) _ (by rw [delCrit_degree hN hγ, hγd])))
        (isNatPolyR_mul isNatPolyR_C_rParam
          (isNatPolyR_sum _ _ fun θ hθ =>
            ih (d - 1) (by omega) θ (by rw [degree_of_mem_glissades hN hθ, hγd])))

/-- The bar monomial of `η` has degree at most `|η|`, and its part of degree `|η|` is `x^η`. This is
NSS Theorem 3.11 (1). -/
private theorem barMono_degree_and_top (hN : 0 < N) :
    ∀ η : Fin N →₀ ℕ,
      (barMono hN η).totalDegree ≤ η.degree ∧
      homogeneousComponent η.degree (barMono hN η) = monomial η 1 := by
  intro η
  suffices h : ∀ d (γ : Fin N →₀ ℕ), γ.degree = d →
      (barMono hN γ).totalDegree ≤ d ∧ homogeneousComponent d (barMono hN γ) = monomial γ 1 from
    h η.degree η rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro γ hγd
    by_cases hγ : γ = 0
    · subst hγ
      have hd0 : d = 0 := by simpa using hγd.symm
      subst hd0
      rw [barMono_zero]
      refine ⟨by simp, ?_⟩
      ext m
      rw [coeff_homogeneousComponent, coeff_one, coeff_monomial]
      by_cases hm : m = 0
      · subst hm; simp
      · have hpos := degree_pos_of_ne_zero hm
        simp [Ne.symm hm, show m.degree ≠ 0 by omega]
    · have hdpos : 0 < d := hγd ▸ degree_pos_of_ne_zero hγ
      rw [barMono_of_ne_zero hN hγ]
      have hdel := ih (d - 1) (by omega) (delCrit hN γ) (by rw [delCrit_degree hN hγ, hγd])
      have hgl_deg : (C rParam * ∑ θ ∈ glissades hN γ, barMono hN θ).totalDegree ≤ d - 1 := by
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
        refine Finset.sup_le fun θ hθ =>
          (ih (d - 1) (by omega) θ (by rw [degree_of_mem_glissades hN hθ, hγd])).1
      have hwt_deg : (critWt hN γ).totalDegree ≤ 1 := by
        rw [critWt]
        refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le 1))
        exact (totalDegree_add _ _).trans
          (max_le (by rw [MvPolynomial.totalDegree_X]) (by rw [totalDegree_C]; exact Nat.zero_le 1))
      have hprod_deg : (critWt hN γ * barMono hN (delCrit hN γ)).totalDegree ≤ d := by
        refine (totalDegree_mul _ _).trans ?_
        have := hdel.1; omega
      constructor
      · refine (totalDegree_add _ _).trans (max_le hprod_deg (by omega))
      · rw [map_add]
        have hgl_top : homogeneousComponent d (C rParam * ∑ θ ∈ glissades hN γ, barMono hN θ) = 0 := by
          ext m
          rw [coeff_homogeneousComponent, coeff_zero]
          split_ifs with hm
          · by_contra hne
            have := degree_le_totalDegree (mem_support_iff.mpr hne)
            omega
          · rfl
        rw [hgl_top, add_zero]
        -- Expand `critWt hN γ = X k + C c`
        let c : K := ((critVal γ - 1 : ℕ) : K) + ((N - 1 - critLeg hN γ : ℕ) : K) * rParam
        have hwt_eq : critWt hN γ = X (critRow hN γ) + C c := by
          simp only [critWt, c, map_add]; ring
        rw [hwt_eq, add_mul, map_add]
        have hC_top : homogeneousComponent d (C c * barMono hN (delCrit hN γ)) = 0 := by
          ext m
          rw [coeff_homogeneousComponent, coeff_zero]
          split_ifs with hm
          · by_contra hne
            have hmul_le : (C c * barMono hN (delCrit hN γ)).totalDegree ≤ d - 1 := by
              refine (totalDegree_mul _ _).trans ?_
              rw [totalDegree_C, zero_add]
              exact hdel.1
            have hle := (degree_le_totalDegree (mem_support_iff.mpr hne)).trans hmul_le
            omega
          · rfl
        rw [hC_top, add_zero]
        ext m
        rw [coeff_homogeneousComponent, MvPolynomial.coeff_X_mul']
        by_cases hmd : m.degree = d
        · rw [ite_eq_left hmd]
          by_cases hmem : critRow hN γ ∈ m.support
          · rw [ite_eq_left hmem]
            have hle : Finsupp.single (critRow hN γ) 1 ≤ m :=
              Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
            have hsub_deg : (m - Finsupp.single (critRow hN γ) 1).degree = d - 1 := by
              have hadd := map_add Finsupp.degree (m - Finsupp.single (critRow hN γ) 1)
                (Finsupp.single (critRow hN γ) 1)
              rw [tsub_add_cancel_of_le hle, Finsupp.degree_single] at hadd
              omega
            have hc := congrArg (coeff (m - Finsupp.single (critRow hN γ) 1)) hdel.2
            rw [coeff_homogeneousComponent, ite_eq_left hsub_deg, coeff_monomial] at hc
            rw [hc, coeff_monomial]
            have hiff : delCrit hN γ = m - Finsupp.single (critRow hN γ) 1 ↔ γ = m := by
              have hγ_le : Finsupp.single (critRow hN γ) 1 ≤ γ :=
                Finsupp.single_le_iff.mpr (by rw [critRow_spec]; exact critVal_pos hγ)
              constructor
              · intro heq
                calc γ = delCrit hN γ + Finsupp.single (critRow hN γ) 1 :=
                      (tsub_add_cancel_of_le hγ_le).symm
                  _ = (m - Finsupp.single (critRow hN γ) 1) + Finsupp.single (critRow hN γ) 1 := by
                      rw [heq]
                  _ = m := tsub_add_cancel_of_le hle
              · rintro rfl; rfl
            by_cases hgm : γ = m
            · rw [ite_eq_left (hiff.mpr hgm), ite_eq_left hgm]
            · rw [ite_eq_right (mt hiff.mp hgm), ite_eq_right hgm]
          · rw [ite_eq_right hmem, coeff_monomial, ite_eq_right]
            rintro rfl
            have hpos : 0 < γ (critRow hN γ) := by rw [critRow_spec]; exact critVal_pos hγ
            exact hmem (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hpos))
        · rw [ite_eq_right hmd, coeff_monomial, ite_eq_right]
          rintro rfl
          exact hmd hγd

/-! ## The operators `Φ⁺` and `σᵢ⁺` -/

/-- The shift `Φ(η) = (η_1, …, η_{N-1}, η_0 + 1)` of a composition (NSS (2.10)). -/
private def phiComp (hN : 0 < N) (η : Fin N →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin N =>
    if h : i.val + 1 < N then η ⟨i.val + 1, h⟩ else η ⟨0, hN⟩ + 1

/-- For `i + 1 < N` the entry of `Φ(η)` at `i` is `η_{i+1}`. -/
private theorem phiComp_apply_lt (hN : 0 < N) (η : Fin N →₀ ℕ) {i : Fin N}
    (hi : i.val + 1 < N) : phiComp hN η i = η ⟨i.val + 1, hi⟩ := by
  change (if h : i.val + 1 < N then η ⟨i.val + 1, h⟩ else η ⟨0, hN⟩ + 1) = _
  rw [dite_eq_left hi]

/-- The last entry of `Φ(η)` is `η_0 + 1`. -/
private theorem phiComp_apply_last (hN : 0 < N) (η : Fin N →₀ ℕ) :
    phiComp hN η ⟨N - 1, by omega⟩ = η ⟨0, hN⟩ + 1 := by
  change (if h : (N - 1) + 1 < N then _ else η ⟨0, hN⟩ + 1) = _
  rw [dite_eq_right (by omega)]

/-- The composition `Φ(η)` has size `|η| + 1`. -/
private theorem phiComp_degree (hN : 0 < N) (η : Fin N →₀ ℕ) :
    (phiComp hN η).degree = η.degree + 1 := by
  rw [degree_eq_sum, degree_eq_sum]
  let last : Fin N := ⟨N - 1, by omega⟩
  let first : Fin N := ⟨0, hN⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ first), phiComp_apply_last]
  have hrest : ∑ i ∈ Finset.univ.erase last, phiComp hN η i =
      ∑ j ∈ Finset.univ.erase first, η j := by
    refine Finset.sum_bij (fun i hi => ⟨i.val + 1, by
        have hne := (Finset.mem_erase.mp hi).1
        have := i.isLt
        have : i.val ≠ N - 1 := fun h => hne (Fin.ext h)
        omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_erase]
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp [first] at this; omega, Finset.mem_univ _⟩
    · intro i₁ _ i₂ _ h
      have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      have hj0 : 0 < j.val := by
        have hne := (Finset.mem_erase.mp hj).1
        have : j.val ≠ 0 := fun h => hne (Fin.ext h)
        omega
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congrArg Fin.val h; dsimp [last] at this; omega, Finset.mem_univ _⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      have hlt : i.val + 1 < N := by
        have := i.isLt
        have : i.val ≠ N - 1 := fun h => hne (Fin.ext h)
        omega
      exact phiComp_apply_lt hN η hlt
  rw [hrest]
  dsimp only [first]
  omega

/-- The composition `Φ(η)` is nonzero. -/
private theorem phiComp_ne_zero (hN : 0 < N) (η : Fin N →₀ ℕ) : phiComp hN η ≠ 0 := by
  intro h0
  have := congrArg (fun γ : Fin N →₀ ℕ => γ ⟨N - 1, by omega⟩) h0
  rw [phiComp_apply_last] at this
  simp at this

/-- The composition `sᵢ η`, obtained from `η` by exchanging the entries at `i` and `i + 1`. -/
private def swapComp {i : Fin N} (hi : i.val + 1 < N) (η : Fin N →₀ ℕ) : Fin N →₀ ℕ :=
  η.equivMapDomain (Equiv.swap i ⟨i.val + 1, hi⟩)

/-- The entry of `sᵢ η` at `j` is the entry of `η` at `sᵢ(j)`. -/
private theorem swapComp_apply {i : Fin N} (hi : i.val + 1 < N) (η : Fin N →₀ ℕ) (j : Fin N) :
    swapComp hi η j = η (Equiv.swap i ⟨i.val + 1, hi⟩ j) := by
  rw [swapComp, Finsupp.equivMapDomain_apply, Equiv.symm_swap]

/-- Exchanging the entries at `i` and `i + 1` twice gives back `η`. -/
private theorem swapComp_involutive {i : Fin N} (hi : i.val + 1 < N) (η : Fin N →₀ ℕ) :
    swapComp hi (swapComp hi η) = η := by
  ext j
  rw [swapComp_apply, swapComp_apply, Equiv.swap_apply_self]

/-- The compositions `sᵢ η` and `η` have the same size. -/
private theorem swapComp_degree {i : Fin N} (hi : i.val + 1 < N) (η : Fin N →₀ ℕ) :
    (swapComp hi η).degree = η.degree := by
  rw [degree_eq_sum, degree_eq_sum]
  simp only [swapComp_apply]
  exact Equiv.sum_comp (Equiv.swap i ⟨i.val + 1, hi⟩) η

/-- The algebra homomorphism `ω̃` given by
`ω̃ f(x_0, …, x_{N-1}) = f(x_{N-1} + 1, x_0, …, x_{N-2})`. -/
private def omegaTilde (hN : 0 < N) : A N →ₐ[K] A N :=
  aeval fun i : Fin N =>
    if h : i.val = 0 then X ⟨N - 1, by omega⟩ + 1 else X ⟨i.val - 1, by omega⟩

/-- The affine intertwiner `Φ⁺ f = x_{N-1} · ω̃ f` (NSS (3.3)). -/
private def phiPlus (hN : 0 < N) : A N →ₗ[K] A N :=
  (LinearMap.mulLeft K (X ⟨N - 1, by omega⟩)).comp (omegaTilde hN).toLinearMap

/-- The definition of `Φ⁺`: `Φ⁺ f = x_{N-1} · ω̃ f`. -/
private theorem phiPlus_apply (hN : 0 < N) (f : A N) :
    phiPlus hN f = X ⟨N - 1, by omega⟩ * omegaTilde hN f := rfl

/-- For polynomials `f` and `g`, `Φ⁺(f g) = ω̃(f) · Φ⁺(g)` (NSS Lemma 4.15). -/
private theorem phiPlus_mul (hN : 0 < N) (f g : A N) :
    phiPlus hN (f * g) = omegaTilde hN f * phiPlus hN g := by
  rw [phiPlus_apply, phiPlus_apply, map_mul]; ring

/-- The exchange `sᵢ` of the variables `x_i` and `x_{i+1}`. -/
private def swapPoly {i : Fin N} (hi : i.val + 1 < N) : A N →ₐ[K] A N :=
  MvPolynomial.rename (Equiv.swap i ⟨i.val + 1, hi⟩)

/-- Exchanging `x_i` and `x_{i+1}` twice gives back `f`. -/
private theorem swapPoly_involutive {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    swapPoly hi (swapPoly hi f) = f := by
  rw [swapPoly, MvPolynomial.rename_rename]
  have hid : (Equiv.swap i ⟨i.val + 1, hi⟩) ∘ (Equiv.swap i ⟨i.val + 1, hi⟩) = id := by
    funext j; exact Equiv.swap_apply_self i ⟨i.val + 1, hi⟩ j
  rw [hid, MvPolynomial.rename_id]
  rfl

/-- Exchanging `x_i` and `x_{i+1}` sends `x^m` to `x^{sᵢ m}`. -/
private theorem swapPoly_monomial {i : Fin N} (hi : i.val + 1 < N) (m : Fin N →₀ ℕ) (a : K) :
    swapPoly hi (monomial m a) = monomial (swapComp hi m) a := by
  rw [swapPoly, MvPolynomial.rename_monomial]
  congr 1
  rw [swapComp, Finsupp.equivMapDomain_eq_mapDomain]

/-- The divided difference `∂ᵢ` of the monomial `x^m`, written as an explicit sum of monomials with
sign. -/
private def demazureMon {i : Fin N} (hi : i.val + 1 < N) (m : Fin N →₀ ℕ) : A N :=
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let a := m i
  let b := m i'
  let m₀ : Fin N →₀ ℕ := m - Finsupp.single i a - Finsupp.single i' b
  if b < a then
    -(monomial m₀ 1 * ∑ t ∈ Finset.range (a - b), X i ^ (b + t) * X i' ^ (a - 1 - t))
  else if a < b then
    monomial m₀ 1 * ∑ t ∈ Finset.range (b - a), X i ^ (a + t) * X i' ^ (b - 1 - t)
  else 0

/-- The divided difference `∂ᵢ f = (sᵢ f - f) / (x_i - x_{i+1})` (NSS (2.14)). -/
private def demazure {i : Fin N} (hi : i.val + 1 < N) : A N →ₗ[K] A N :=
  (basisMonomials (Fin N) K).constr K (demazureMon hi)

/-- On the monomial `x^m` the operator `∂ᵢ` is given by `demazureMon`. -/
private theorem demazure_monomial_one {i : Fin N} (hi : i.val + 1 < N) (m : Fin N →₀ ℕ) :
    demazure hi (monomial m 1) = demazureMon hi m :=
  Module.Basis.constr_basis (basisMonomials (Fin N) K) K (demazureMon hi) m

/-- The telescoping sum `(x - y) ∑_{t < d} x^{b+t} y^{b+d-1-t} = x^{b+d} y^b - x^b y^{b+d}`. -/
private theorem sub_mul_geom_sum {R : Type*} [CommRing R] (x y : R) (b d : ℕ) :
    (x - y) * ∑ t ∈ Finset.range d, x ^ (b + t) * y ^ (b + d - 1 - t) =
      x ^ (b + d) * y ^ b - x ^ b * y ^ (b + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hsplit : ∑ t ∈ Finset.range d, x ^ (b + t) * y ^ (b + (d + 1) - 1 - t) =
        y * ∑ t ∈ Finset.range d, x ^ (b + t) * y ^ (b + d - 1 - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      have hexp : b + (d + 1) - 1 - t = (b + d - 1 - t) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hsplit]
    have hlast : b + (d + 1) - 1 - d = b := by omega
    rw [hlast]
    calc (x - y) * (y * ∑ t ∈ Finset.range d, x ^ (b + t) * y ^ (b + d - 1 - t)) +
          (x - y) * (x ^ (b + d) * y ^ b)
        = y * ((x - y) * ∑ t ∈ Finset.range d, x ^ (b + t) * y ^ (b + d - 1 - t)) +
          (x - y) * (x ^ (b + d) * y ^ b) := by ring
      _ = y * (x ^ (b + d) * y ^ b - x ^ b * y ^ (b + d)) +
          (x - y) * (x ^ (b + d) * y ^ b) := by rw [ih]
      _ = x ^ (b + (d + 1)) * y ^ b - x ^ b * y ^ (b + (d + 1)) := by
          rw [show b + (d + 1) = (b + d) + 1 by omega, pow_succ, pow_succ]; ring

/-- The defining property of the divided difference: `(x_i - x_{i+1}) · ∂ᵢ f = sᵢ f - f`. -/
private theorem X_sub_X_mul_demazure {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    (X i - X ⟨i.val + 1, hi⟩) * demazure hi f = swapPoly hi f - f := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hii' : i ≠ i' := fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, mul_add, hf, hg, map_add]; ring
  | monomial m c =>
    have hmc : monomial m c = c • monomial m (1 : K) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hmc, map_smul, mul_smul_comm, map_smul, ← smul_sub]
    congr 1
    rw [demazure_monomial_one, swapPoly_monomial]
    let a := m i
    let b := m i'
    let m₀ : Fin N →₀ ℕ := m - Finsupp.single i a - Finsupp.single i' b
    have hm_split : m = m₀ + Finsupp.single i a + Finsupp.single i' b := by
      ext j
      simp only [m₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, a, b]
      by_cases hji : j = i
      · subst hji; simp [Ne.symm hii']
      · by_cases hji' : j = i'
        · subst hji'; simp [hii']
        · simp [Ne.symm hji, Ne.symm hji']
    have hms_split : swapComp hi m = m₀ + Finsupp.single i b + Finsupp.single i' a := by
      ext j
      simp only [swapComp_apply, m₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, a, b]
      by_cases hji : j = i
      · subst hji; simp [Ne.symm hii', i']
      · by_cases hji' : j = i'
        · subst hji'; simp [hii', i']
        · have hsw : Equiv.swap i i' j = j := Equiv.swap_apply_of_ne_of_ne hji hji'
          change m (Equiv.swap i i' j) = _
          rw [hsw]
          simp [Ne.symm hji, Ne.symm hji']
    have hmon1 : monomial m (1 : K) = monomial m₀ (1 : K) * (X i ^ a * X i' ^ b) := by
      rw [hm_split, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← mul_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, mul_one]
    have hmon2 : monomial (swapComp hi m) (1 : K) = monomial m₀ (1 : K) * (X i ^ b * X i' ^ a) := by
      rw [hms_split, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← mul_assoc, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one, mul_one]
    rw [hmon1, hmon2, ← mul_sub]
    dsimp only [demazureMon]
    by_cases hba : b < a
    · rw [ite_eq_left hba]
      have hab_eq : b + (a - b) = a := by omega
      have htel := sub_mul_geom_sum (X i : A N) (X i') b (a - b)
      rw [hab_eq] at htel
      calc (X i - X i' : A N) * -(monomial m₀ (1 : K) * ∑ t ∈ Finset.range (a - b),
              (X i : A N) ^ (b + t) * (X i' : A N) ^ (a - 1 - t))
          = monomial m₀ (1 : K) * -((X i - X i' : A N) * ∑ t ∈ Finset.range (a - b),
              (X i : A N) ^ (b + t) * (X i' : A N) ^ (a - 1 - t)) := by ring
        _ = monomial m₀ (1 : K) * -((X i : A N) ^ a * (X i' : A N) ^ b -
              (X i : A N) ^ b * (X i' : A N) ^ a) := by rw [htel]
        _ = monomial m₀ (1 : K) * ((X i : A N) ^ b * (X i' : A N) ^ a -
              (X i : A N) ^ a * (X i' : A N) ^ b) := by ring
    · rw [ite_eq_right hba]
      by_cases hab : a < b
      · rw [ite_eq_left hab]
        have hba_eq : a + (b - a) = b := by omega
        have htel := sub_mul_geom_sum (X i : A N) (X i') a (b - a)
        rw [hba_eq] at htel
        calc (X i - X i' : A N) * (monomial m₀ (1 : K) * ∑ t ∈ Finset.range (b - a),
                (X i : A N) ^ (a + t) * (X i' : A N) ^ (b - 1 - t))
            = monomial m₀ (1 : K) * ((X i - X i' : A N) * ∑ t ∈ Finset.range (b - a),
                (X i : A N) ^ (a + t) * (X i' : A N) ^ (b - 1 - t)) := by ring
          _ = monomial m₀ (1 : K) * ((X i : A N) ^ b * (X i' : A N) ^ a -
                (X i : A N) ^ a * (X i' : A N) ^ b) := by rw [htel]
      · rw [ite_eq_right hab]
        have heq : a = b := by omega
        rw [heq, sub_self, mul_zero, mul_zero]

/-- The polynomial `x_i - x_{i+1}` is nonzero. -/
private theorem X_sub_X_ne_zero {i : Fin N} (hi : i.val + 1 < N) :
    (X i - X ⟨i.val + 1, hi⟩ : A N) ≠ 0 := by
  intro h
  have hc := congrArg (coeff (Finsupp.single i 1)) h
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun heq => by
    have := congrArg Fin.val heq; dsimp at this; omega
  have hne' : Finsupp.single (⟨i.val + 1, hi⟩ : Fin N) (1 : ℕ) ≠ Finsupp.single i 1 := by
    intro heq
    have := congrArg (fun g : Fin N →₀ ℕ => g i) heq
    simp [Ne.symm hne] at this
  simp [coeff_sub, coeff_X, hne'] at hc

/-- The product rule `∂ᵢ(f g) = sᵢ(f) · ∂ᵢ(g) + ∂ᵢ(f) · g`, from the proof of NSS Lemma 4.15. -/
private theorem demazure_mul {i : Fin N} (hi : i.val + 1 < N) (f g : A N) :
    demazure hi (f * g) = swapPoly hi f * demazure hi g + demazure hi f * g := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  rw [X_sub_X_mul_demazure, mul_add,
    show (X i - X ⟨i.val + 1, hi⟩) * (swapPoly hi f * demazure hi g) =
      swapPoly hi f * ((X i - X ⟨i.val + 1, hi⟩) * demazure hi g) by ring,
    show (X i - X ⟨i.val + 1, hi⟩) * (demazure hi f * g) =
      ((X i - X ⟨i.val + 1, hi⟩) * demazure hi f) * g by ring,
    X_sub_X_mul_demazure, X_sub_X_mul_demazure, map_mul]
  ring

/-- The divided difference of a constant is zero. -/
private theorem demazure_C {i : Fin N} (hi : i.val + 1 < N) (c : K) :
    demazure hi (C c) = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  rw [X_sub_X_mul_demazure, swapPoly, MvPolynomial.rename_C, sub_self, mul_zero]

/-- The divided difference of `x_i` is `∂ᵢ x_i = -1`. The proof of NSS Lemma 4.16, p. 17, uses the
value 1, which is a sign slip. See the module header. -/
private theorem demazure_X_left {i : Fin N} (hi : i.val + 1 < N) :
    demazure hi (X i) = -1 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  rw [X_sub_X_mul_demazure, swapPoly, MvPolynomial.rename_X, Equiv.swap_apply_left]
  ring

/-- The divided difference `∂ᵢ x_j` is zero for `j` different from `i` and `i + 1`. -/
private theorem demazure_X_of_ne {i : Fin N} (hi : i.val + 1 < N) {j : Fin N}
    (hj1 : j ≠ i) (hj2 : j ≠ ⟨i.val + 1, hi⟩) :
    demazure hi (X j) = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  rw [X_sub_X_mul_demazure, swapPoly, MvPolynomial.rename_X,
    Equiv.swap_apply_of_ne_of_ne hj1 hj2, sub_self, mul_zero]

/-- The polynomial `∂ᵢ f` is symmetric in `x_i` and `x_{i+1}`. -/
private theorem swapPoly_demazure {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    swapPoly hi (demazure hi f) = demazure hi f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  have h1 := congrArg (swapPoly hi) (X_sub_X_mul_demazure hi f)
  rw [map_mul, map_sub (swapPoly hi) (swapPoly hi f) f, swapPoly_involutive] at h1
  have hX : swapPoly hi (X i - X ⟨i.val + 1, hi⟩) = -(X i - X ⟨i.val + 1, hi⟩) := by
    rw [map_sub, swapPoly, MvPolynomial.rename_X, MvPolynomial.rename_X,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  rw [hX, neg_mul] at h1
  rw [X_sub_X_mul_demazure]
  calc (X i - X ⟨i.val + 1, hi⟩) * swapPoly hi (demazure hi f)
      = -(f - swapPoly hi f) := by
        have := congrArg Neg.neg h1
        simpa using this
    _ = swapPoly hi f - f := by ring

/-- Exchanging `x_i` and `x_{i+1}` in `f` changes the sign of `∂ᵢ f`. -/
private theorem demazure_swapPoly {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    demazure hi (swapPoly hi f) = -demazure hi f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  rw [X_sub_X_mul_demazure, swapPoly_involutive, mul_neg, X_sub_X_mul_demazure]
  ring

/-- The square of `∂ᵢ` is zero. -/
private theorem demazure_demazure {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    demazure hi (demazure hi f) = 0 := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hi)
  rw [X_sub_X_mul_demazure, swapPoly_demazure, sub_self, mul_zero]

/-- If `f` has degree at most `d`, then `∂ᵢ f` has degree at most `d - 1`. It is zero for `d = 0`.
-/
private theorem totalDegree_demazure_lt {i : Fin N} (hi : i.val + 1 < N) {d : ℕ} {f : A N}
    (hf : f.totalDegree ≤ d) :
    (demazure hi f).totalDegree ≤ d - 1 ∧ (d = 0 → demazure hi f = 0) := by
  have hmon : ∀ m : Fin N →₀ ℕ, m.degree ≤ d →
      (demazureMon hi m).totalDegree ≤ d - 1 ∧ (d = 0 → demazureMon hi m = 0) := by
    intro m hm
    let i' : Fin N := ⟨i.val + 1, hi⟩
    have hii' : i ≠ i' := fun h => by have := congrArg Fin.val h; dsimp [i'] at this; omega
    let a := m i
    let b := m i'
    let m₀ : Fin N →₀ ℕ := m - Finsupp.single i a - Finsupp.single i' b
    have hm₀_deg : m₀.degree + a + b = m.degree := by
      have hm_split : m = m₀ + Finsupp.single i a + Finsupp.single i' b := by
        ext j
        simp only [m₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, a, b]
        by_cases hji : j = i
        · subst hji; simp [Ne.symm hii']
        · by_cases hji' : j = i'
          · subst hji'; simp [hii']
          · simp [Ne.symm hji, Ne.symm hji']
      conv_rhs => rw [hm_split]
      rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
    dsimp only [demazureMon]
    by_cases hba : b < a
    · rw [ite_eq_left hba]
      refine ⟨?_, fun hd0 => by omega⟩
      rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : (monomial m₀ (1 : K)).totalDegree ≤ m₀.degree := by
        rw [Finsupp.degree_apply]; exact totalDegree_monomial_le m₀ _
      have h2 : (∑ t ∈ Finset.range (a - b), (X i : A N) ^ (b + t) * X i' ^ (a - 1 - t)).totalDegree
          ≤ a + b - 1 := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
        refine Finset.sup_le fun t ht => ?_
        have ht' := Finset.mem_range.mp ht
        refine (totalDegree_mul _ _).trans ?_
        have hp1 : ((X i : A N) ^ (b + t)).totalDegree ≤ b + t := by
          have := totalDegree_pow (X i : A N) (b + t)
          rw [MvPolynomial.totalDegree_X, mul_one] at this; exact this
        have hp2 : ((X i' : A N) ^ (a - 1 - t)).totalDegree ≤ a - 1 - t := by
          have := totalDegree_pow (X i' : A N) (a - 1 - t)
          rw [MvPolynomial.totalDegree_X, mul_one] at this; exact this
        omega
      change (monomial m₀ (1 : K)).totalDegree +
        (∑ t ∈ Finset.range (a - b), (X i : A N) ^ (b + t) * X i' ^ (a - 1 - t)).totalDegree ≤ d - 1
      omega
    · rw [ite_eq_right hba]
      by_cases hab : a < b
      · rw [ite_eq_left hab]
        refine ⟨?_, fun hd0 => by omega⟩
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (monomial m₀ (1 : K)).totalDegree ≤ m₀.degree := by
          rw [Finsupp.degree_apply]; exact totalDegree_monomial_le m₀ _
        have h2 : (∑ t ∈ Finset.range (b - a), (X i : A N) ^ (a + t) * X i' ^ (b - 1 - t)).totalDegree
            ≤ a + b - 1 := by
          refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
          refine Finset.sup_le fun t ht => ?_
          have ht' := Finset.mem_range.mp ht
          refine (totalDegree_mul _ _).trans ?_
          have hp1 : ((X i : A N) ^ (a + t)).totalDegree ≤ a + t := by
            have := totalDegree_pow (X i : A N) (a + t)
            rw [MvPolynomial.totalDegree_X, mul_one] at this; exact this
          have hp2 : ((X i' : A N) ^ (b - 1 - t)).totalDegree ≤ b - 1 - t := by
            have := totalDegree_pow (X i' : A N) (b - 1 - t)
            rw [MvPolynomial.totalDegree_X, mul_one] at this; exact this
          omega
        change (monomial m₀ (1 : K)).totalDegree +
          (∑ t ∈ Finset.range (b - a), (X i : A N) ^ (a + t) * X i' ^ (b - 1 - t)).totalDegree ≤ d - 1
        omega
      · rw [ite_eq_right hab]; simp
  have heq : f = ∑ m ∈ f.support, coeff m f • monomial m (1 : K) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [heq, map_sum]
  constructor
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun m hm => ?_
    rw [map_smul, demazure_monomial_one]
    exact (totalDegree_smul_le _ _).trans (hmon m ((le_totalDegree hm).trans hf)).1
  · intro hd0
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [map_smul, demazure_monomial_one, (hmon m ((le_totalDegree hm).trans hf)).2 hd0, smul_zero]

/-- The operator `σᵢ⁺ = sᵢ + r ∂ᵢ` (NSS (3.3)). -/
private def sigmaPlus {i : Fin N} (hi : i.val + 1 < N) : A N →ₗ[K] A N :=
  (swapPoly hi).toLinearMap + (LinearMap.mulLeft K (C rParam)).comp (demazure hi)

/-- The definition of `σᵢ⁺`: `σᵢ⁺ f = sᵢ f + r · ∂ᵢ f`. -/
private theorem sigmaPlus_apply {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    sigmaPlus hi f = swapPoly hi f + C rParam * demazure hi f := rfl

/-- For polynomials `f` and `g`, `σᵢ⁺(f g) = sᵢ(f) · σᵢ⁺(g) + r · ∂ᵢ(f) · g` (NSS Lemma 4.15). -/
private theorem sigmaPlus_mul {i : Fin N} (hi : i.val + 1 < N) (f g : A N) :
    sigmaPlus hi (f * g) = swapPoly hi f * sigmaPlus hi g + C rParam * demazure hi f * g := by
  rw [sigmaPlus_apply, sigmaPlus_apply, map_mul, demazure_mul]
  ring

/-- The square of `σᵢ⁺` is the identity. NSS uses this in the proof of Lemma 4.17, p. 18. -/
private theorem sigmaPlus_involutive {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    sigmaPlus hi (sigmaPlus hi f) = f := by
  have hC : swapPoly hi (C rParam) = C rParam := by rw [swapPoly, MvPolynomial.rename_C]
  rw [sigmaPlus_apply, sigmaPlus_apply, map_add, map_mul, hC,
    swapPoly_involutive, swapPoly_demazure, map_add, demazure_swapPoly,
    demazure_mul, demazure_C, zero_mul, add_zero, demazure_demazure, mul_zero]
  ring

/-- If `σᵢ⁺ f = f`, then `sᵢ f = f`. This is the argument of NSS Proposition 3.4. -/
private theorem swapPoly_eq_self_of_sigmaPlus_eq_self {i : Fin N} (hi : i.val + 1 < N) {f : A N}
    (hf : sigmaPlus hi f = f) : swapPoly hi f = f := by
  have h1 : (X i - X ⟨i.val + 1, hi⟩) * (sigmaPlus hi f - f) = 0 := by
    rw [hf, sub_self, mul_zero]
  have h2 : (X i - X ⟨i.val + 1, hi⟩) * (sigmaPlus hi f - f) =
      (X i - X ⟨i.val + 1, hi⟩ + C rParam) * (swapPoly hi f - f) := by
    rw [sigmaPlus_apply]
    calc (X i - X ⟨i.val + 1, hi⟩) * (swapPoly hi f + C rParam * demazure hi f - f)
        = (X i - X ⟨i.val + 1, hi⟩) * (swapPoly hi f - f) +
            C rParam * ((X i - X ⟨i.val + 1, hi⟩) * demazure hi f) := by ring
      _ = (X i - X ⟨i.val + 1, hi⟩) * (swapPoly hi f - f) +
            C rParam * (swapPoly hi f - f) := by rw [X_sub_X_mul_demazure]
      _ = (X i - X ⟨i.val + 1, hi⟩ + C rParam) * (swapPoly hi f - f) := by ring
  rw [h2] at h1
  have hne : (X i - X ⟨i.val + 1, hi⟩ + C rParam : A N) ≠ 0 := by
    intro h0
    have hc := congrArg (coeff (Finsupp.single i 1)) h0
    have hii' : i ≠ ⟨i.val + 1, hi⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne' : Finsupp.single (⟨i.val + 1, hi⟩ : Fin N) (1 : ℕ) ≠ Finsupp.single i 1 := by
      intro heq
      have := congrArg (fun g : Fin N →₀ ℕ => g i) heq
      simp [Ne.symm hii'] at this
    have hsingle : (0 : Fin N →₀ ℕ) ≠ Finsupp.single i 1 := by
      intro h; have := congrArg (fun g : Fin N →₀ ℕ => g i) h; simp at this
    simp [coeff_add, coeff_sub, coeff_X, coeff_C, hne', hsingle] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hne)

/-- The value of `σᵢ⁺ f` at a point `v`, multiplied by `v_i - v_{i+1}`, is
`(v_i - v_{i+1} + r) f(sᵢ v) - r f(v)`. -/
private theorem eval_sigmaPlus_mul {i : Fin N} (hi : i.val + 1 < N) (v : Fin N → K) (f : A N) :
    (v i - v ⟨i.val + 1, hi⟩) * eval v (sigmaPlus hi f) =
      (v i - v ⟨i.val + 1, hi⟩ + rParam) * eval (v ∘ Equiv.swap i ⟨i.val + 1, hi⟩) f -
        rParam * eval v f := by
  have hpoly : (X i - X ⟨i.val + 1, hi⟩) * sigmaPlus hi f =
      (X i - X ⟨i.val + 1, hi⟩ + C rParam) * swapPoly hi f - C rParam * f := by
    rw [sigmaPlus_apply]
    calc (X i - X ⟨i.val + 1, hi⟩) * (swapPoly hi f + C rParam * demazure hi f)
        = (X i - X ⟨i.val + 1, hi⟩) * swapPoly hi f +
            C rParam * ((X i - X ⟨i.val + 1, hi⟩) * demazure hi f) := by ring
      _ = (X i - X ⟨i.val + 1, hi⟩) * swapPoly hi f +
            C rParam * (swapPoly hi f - f) := by rw [X_sub_X_mul_demazure]
      _ = (X i - X ⟨i.val + 1, hi⟩ + C rParam) * swapPoly hi f - C rParam * f := by ring
  have hev := congrArg (eval v) hpoly
  simp only [map_mul, map_sub, map_add, eval_X, eval_C] at hev
  rw [swapPoly, MvPolynomial.eval_rename] at hev
  exact hev

/-! ## The operators `Φ⁺` and `σᵢ⁺` preserve vanishing -/

/-- The values of `rankInv` for `Φ(γ)` are those for `γ`, shifted cyclically. -/
private theorem rankInv_phiComp (hN : 0 < N) (γ : Fin N →₀ ℕ) (i : Fin N) :
    rankInv (phiComp hN γ) i =
      if h : i.val + 1 < N then rankInv γ ⟨i.val + 1, h⟩ else rankInv γ ⟨0, hN⟩ := by
  let last : Fin N := ⟨N - 1, by omega⟩
  let first : Fin N := ⟨0, hN⟩
  let cyc : Fin N → Fin N := fun j => if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else first
  have hcyc_bij : Function.Bijective cyc := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val + 1 < N <;> by_cases hb : b.val + 1 < N
      · simp only [cyc, dite_eq_left ha, dite_eq_left hb] at hab
        have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
      · simp only [cyc, dite_eq_left ha, dite_eq_right hb] at hab
        have := congrArg Fin.val hab; dsimp [first] at this; omega
      · simp only [cyc, dite_eq_right ha, dite_eq_left hb] at hab
        have := congrArg Fin.val hab; dsimp [first] at this; omega
      · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
    · intro j
      by_cases hj : j.val = 0
      · refine ⟨last, ?_⟩
        have hnot : ¬ (last.val + 1 < N) := by dsimp [last]; omega
        simp only [cyc, dite_eq_right hnot, first]
        exact Fin.ext hj.symm
      · have hlt : (j.val - 1) + 1 < N := by have := j.isLt; omega
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        simp only [cyc, dite_eq_left hlt]
        exact Fin.ext (by change j.val - 1 + 1 = j.val; omega)
  have hmain : ∀ i : Fin N, rankInv (phiComp hN γ) i = rankInv γ (cyc i) := by
    intro i
    rw [rankInv, rankInv]
    refine Finset.card_bij (fun j _ => cyc j) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hsort : sortLt (phiComp hN γ) i j := hj.2
      dsimp only [sortLt] at hsort ⊢
      by_cases hi : i.val + 1 < N <;> by_cases hj' : j.val + 1 < N
      · simp only [cyc, dite_eq_left hi, dite_eq_left hj']
        rw [phiComp_apply_lt hN γ hi, phiComp_apply_lt hN γ hj'] at hsort
        rcases hsort with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Fin.mk_lt_mk.mpr (by have : i.val < j.val := h2; omega)⟩
      · have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
        subst hjlast
        simp only [cyc, dite_eq_left hi, dite_eq_right hj']
        rw [phiComp_apply_lt hN γ hi, phiComp_apply_last] at hsort
        dsimp only [first]
        rcases hsort with h1 | ⟨h1, _⟩
        · left; omega
        · left; omega
      · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        subst hilast
        simp only [cyc, dite_eq_right hi, dite_eq_left hj']
        rw [phiComp_apply_last, phiComp_apply_lt hN γ hj'] at hsort
        dsimp only [first]
        rcases hsort with h1 | ⟨_, h2⟩
        · have hle : γ ⟨j.val + 1, hj'⟩ ≤ γ ⟨0, hN⟩ := by omega
          rcases hle.lt_or_eq with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, Fin.mk_lt_mk.mpr (by omega)⟩
        · exfalso; have hlt : last.val < j.val := h2; have := j.isLt; dsimp [last] at hlt; omega
      · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
        subst hilast; subst hjlast
        exact absurd hj.2 (sortLt_irrefl _ _)
    · intro a _ b _ hab; exact hcyc_bij.1 hab
    · intro k hk
      obtain ⟨j, rfl⟩ := hcyc_bij.2 k
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
      rw [Finset.mem_filter] at hk
      have hsort : sortLt γ (cyc i) (cyc j) := hk.2
      dsimp only [sortLt] at hsort ⊢
      by_cases hi : i.val + 1 < N <;> by_cases hj' : j.val + 1 < N
      · simp only [cyc, dite_eq_left hi, dite_eq_left hj'] at hsort
        rw [phiComp_apply_lt hN γ hi, phiComp_apply_lt hN γ hj']
        rcases hsort with h1 | ⟨h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, Fin.mk_lt_mk.mpr (by have : i.val + 1 < j.val + 1 := h2; omega)⟩
      · have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
        subst hjlast
        simp only [cyc, dite_eq_left hi, dite_eq_right hj'] at hsort
        rw [phiComp_apply_lt hN γ hi, phiComp_apply_last]
        dsimp only [first] at hsort
        rcases hsort with h1 | ⟨_, h2⟩
        · have hle : γ ⟨0, hN⟩ + 1 ≤ γ ⟨i.val + 1, hi⟩ := by omega
          rcases hle.lt_or_eq with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, Fin.mk_lt_mk.mpr (by omega)⟩
        · exfalso; have hlt : i.val + 1 < 0 := h2; omega
      · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        subst hilast
        simp only [cyc, dite_eq_right hi, dite_eq_left hj'] at hsort
        rw [phiComp_apply_last, phiComp_apply_lt hN γ hj']
        dsimp only [first] at hsort
        rcases hsort with h1 | ⟨h1, _⟩
        · left; omega
        · left; omega
      · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
        subst hilast; subst hjlast
        exact absurd hk.2 (sortLt_irrefl _ _)
  rw [hmain i]
  by_cases hi : i.val + 1 < N
  · simp only [cyc, dite_eq_left hi]
  · simp only [cyc, dite_eq_right hi, first]

/-- If `f` vanishes at `-barNode δ` for all `δ` with `|δ| < d`, then `Φ⁺ f` vanishes at `-barNode γ`
for all `γ` with `|γ| < d + 1`. -/
private theorem eval_phiPlus_negBarNode_eq_zero (hN : 0 < N) {d : ℕ} {f : A N}
    (hf : ∀ δ : Fin N →₀ ℕ, δ.degree < d → eval (fun i => -barNode δ i) f = 0)
    {γ : Fin N →₀ ℕ} (hγ : γ.degree < d + 1) :
    eval (fun i => -barNode γ i) (phiPlus hN f) = 0 := by
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [phiPlus_apply, map_mul, eval_X]
  by_cases hlast : γ last = 0
  · -- When `γ_{N-1} = 0`, `rankInv γ (N-1) = 0` so `barNode γ (N-1) = 0`.
    have hr0 : rankInv γ last = 0 := by
      rw [rankInv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _
      dsimp only [sortLt]
      rw [hlast]
      rintro (h1 | ⟨_, h2⟩)
      · exact Nat.not_lt_zero _ h1
      · have hlt : last.val < j.val := h2
        have hjN := j.isLt
        dsimp [last] at hlt; omega
    have hbn0 : barNode γ last = 0 := by simp [barNode, hlast, hr0]
    change -barNode γ last * _ = 0
    rw [hbn0, neg_zero, zero_mul]
  · -- When `γ_{N-1} > 0`, write `γ = Φ δ` with `δ.degree = γ.degree - 1 < d`.
    let δ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin N =>
      if h : i.val = 0 then γ last - 1 else γ ⟨i.val - 1, by omega⟩
    have hγ_eq : γ = phiComp hN δ := by
      ext i
      by_cases hi : i.val + 1 < N
      · rw [phiComp_apply_lt hN δ hi]
        change γ i = if h : i.val + 1 = 0 then γ last - 1 else γ ⟨(i.val + 1) - 1, by omega⟩
        rw [dite_eq_right (by omega)]
        rfl
      · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
        subst hilast
        rw [phiComp_apply_last]
        change γ last = (if h : (0 : ℕ) = 0 then γ last - 1 else γ ⟨0 - 1, by omega⟩) + 1
        rw [dite_eq_left rfl]
        omega
    have hδ_deg : δ.degree < d := by
      have := phiComp_degree hN δ
      rw [← hγ_eq] at this; omega
    have hev : eval (fun i => -barNode γ i) (omegaTilde hN f) =
        eval (fun i => -barNode δ i) f := by
      have hcomp : (aeval (fun i => -barNode γ i)).comp (omegaTilde hN) =
          aeval (fun i => -barNode δ i) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply, omegaTilde, aeval_X, aeval_X, hγ_eq]
        by_cases hi0 : i.val = 0
        · rw [dite_eq_left hi0, map_add, map_one, aeval_X]
          have hi_eq : i = ⟨0, hN⟩ := Fin.ext hi0
          rw [hi_eq, barNode, barNode, phiComp_apply_last, rankInv_phiComp,
            dite_eq_right (by omega : ¬ ((N - 1) + 1 < N)), Nat.cast_add, Nat.cast_one]
          ring
        · rw [dite_eq_right hi0, aeval_X, barNode, barNode]
          have hlt : (i.val - 1) + 1 < N := by have := i.isLt; omega
          rw [phiComp_apply_lt hN δ hlt, rankInv_phiComp hN δ ⟨i.val - 1, by omega⟩,
            dite_eq_left hlt]
          have heq : (⟨i.val - 1 + 1, hlt⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
          rw [heq]
      simpa [MvPolynomial.aeval_eq_eval] using AlgHom.congr_fun hcomp f
    rw [hev, hf δ hδ_deg, mul_zero]

/-- If `γ_i ≠ γ_{i+1}`, the values of `rankInv` for `sᵢ γ` are those for `γ` with the entries at `i`
and `i + 1` exchanged. -/
private theorem rankInv_swapComp_of_ne {i : Fin N} (hi : i.val + 1 < N) {γ : Fin N →₀ ℕ}
    (hne : γ i ≠ γ ⟨i.val + 1, hi⟩) (a : Fin N) :
    rankInv (swapComp hi γ) a = rankInv γ (Equiv.swap i ⟨i.val + 1, hi⟩ a) := by
  set i' : Fin N := ⟨i.val + 1, hi⟩
  set τ := Equiv.swap i i'
  rw [rankInv, rankInv]
  refine Finset.card_bij (fun j _ => τ j) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hsort : sortLt (swapComp hi γ) a j := hj.2
    dsimp only [sortLt] at hsort ⊢
    simp only [swapComp_apply] at hsort
    rcases hsort with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨h1, ?_⟩
      by_cases ha : a = i
      · rw [ha] at h1 h2 ⊢
        have hji' : j ≠ i' := by
          intro h
          rw [h, show τ i = i' from Equiv.swap_apply_left i i',
            show τ i' = i from Equiv.swap_apply_right i i'] at h1
          exact hne h1
        have hji : j ≠ i := ne_of_gt h2
        rw [show τ i = i' from Equiv.swap_apply_left i i',
          show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hji']
        have h1' : i.val < j.val := h2
        have h2' : j.val ≠ i.val + 1 := fun h => hji' (Fin.ext h)
        exact Fin.mk_lt_mk.mpr (by omega)
      · by_cases ha' : a = i'
        · rw [ha'] at h2 ⊢
          have hji : j ≠ i := fun h => by
            rw [h] at h2; have hlt : i'.val < i.val := h2; dsimp [i'] at hlt; omega
          have hji' : j ≠ i' := ne_of_gt h2
          rw [show τ i' = i from Equiv.swap_apply_right i i',
            show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hji']
          have hlt : i'.val < j.val := h2; dsimp [i'] at hlt
          exact Fin.mk_lt_mk.mpr (by omega)
        · rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne ha ha']
          by_cases hj1 : j = i
          · rw [hj1] at h2 ⊢
            rw [show τ i = i' from Equiv.swap_apply_left i i']
            have hlt : a.val < i.val := h2
            exact Fin.mk_lt_mk.mpr (by omega)
          · by_cases hj2 : j = i'
            · rw [hj2] at h2 ⊢
              rw [show τ i' = i from Equiv.swap_apply_right i i']
              have h1' : a.val < i.val + 1 := h2
              have h2' : a.val ≠ i.val := fun h => ha (Fin.ext h)
              exact Fin.mk_lt_mk.mpr (by omega)
            · rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact h2
  · intro a₁ _ a₂ _ h; exact τ.injective h
  · intro k hk
    refine ⟨τ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Equiv.swap_apply_self _ _ _⟩
    rw [Finset.mem_filter] at hk
    have hsort : sortLt γ (τ a) k := hk.2
    dsimp only [sortLt] at hsort ⊢
    rw [swapComp_apply, swapComp_apply, show τ (τ k) = k from Equiv.swap_apply_self i i' k]
    rcases hsort with h1 | ⟨h1, h2⟩
    · exact Or.inl h1
    · right
      refine ⟨h1, ?_⟩
      by_cases ha : a = i
      · rw [ha] at h2 ⊢
        rw [show τ i = i' from Equiv.swap_apply_left i i'] at h2
        have hki : k ≠ i := fun h => by
          rw [h] at h2; have hlt : i'.val < i.val := h2; dsimp [i'] at hlt; omega
        have hki' : k ≠ i' := ne_of_gt h2
        rw [show τ k = k from Equiv.swap_apply_of_ne_of_ne hki hki']
        have hlt : i'.val < k.val := h2; dsimp [i'] at hlt
        exact Fin.mk_lt_mk.mpr (by omega)
      · by_cases ha' : a = i'
        · rw [ha'] at h1 h2 ⊢
          rw [show τ i' = i from Equiv.swap_apply_right i i'] at h1 h2
          have hki' : k ≠ i' := fun h => by rw [h] at h1; exact hne h1.symm
          have hki : k ≠ i := ne_of_gt h2
          rw [show τ k = k from Equiv.swap_apply_of_ne_of_ne hki hki']
          have h1' : i.val < k.val := h2
          have h2' : k.val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
          exact Fin.mk_lt_mk.mpr (by omega)
        · rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne ha ha'] at h2
          by_cases hk1 : k = i
          · rw [hk1] at h2 ⊢
            rw [show τ i = i' from Equiv.swap_apply_left i i']
            have hlt : a.val < i.val := h2
            exact Fin.mk_lt_mk.mpr (by omega)
          · by_cases hk2 : k = i'
            · rw [hk2] at h2 ⊢
              rw [show τ i' = i from Equiv.swap_apply_right i i']
              have h1' : a.val < i.val + 1 := h2
              have h2' : a.val ≠ i.val := fun h => ha (Fin.ext h)
              exact Fin.mk_lt_mk.mpr (by omega)
            · rw [show τ k = k from Equiv.swap_apply_of_ne_of_ne hk1 hk2]; exact h2

/-- If `γ_i = γ_{i+1}`, then `rankInv γ i = rankInv γ (i + 1) + 1`. -/
private theorem rankInv_eq_succ_of_eq {i : Fin N} (hi : i.val + 1 < N) {γ : Fin N →₀ ℕ}
    (heq : γ i = γ ⟨i.val + 1, hi⟩) :
    rankInv γ i = rankInv γ ⟨i.val + 1, hi⟩ + 1 := by
  set i' : Fin N := ⟨i.val + 1, hi⟩
  have hlt : i < i' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
  have hset : (Finset.univ.filter fun j : Fin N => sortLt γ i j) =
      insert i' (Finset.univ.filter fun j : Fin N => sortLt γ i' j) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, sortLt]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inr (Or.inl (by omega))
      · by_cases hji' : j = i'
        · exact Or.inl hji'
        · right; right
          refine ⟨by omega, ?_⟩
          have h1' : i.val < j.val := h2
          have h2' : j.val ≠ i.val + 1 := fun h => hji' (Fin.ext h)
          exact Fin.mk_lt_mk.mpr (by omega)
    · rintro (rfl | h1 | ⟨h1, h2⟩)
      · exact Or.inr ⟨heq.symm, hlt⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, hlt.trans h2⟩
  have hnotmem : i' ∉ Finset.univ.filter (fun j : Fin N => sortLt γ i' j) := by
    rw [Finset.mem_filter]; intro ⟨_, h⟩; exact sortLt_irrefl γ i' h
  rw [rankInv, rankInv, hset, Finset.card_insert_of_notMem hnotmem]

/-- If `f` vanishes at `-barNode δ` for all `δ` with `|δ| < d`, then so does `σᵢ⁺ f`. -/
private theorem eval_sigmaPlus_negBarNode_eq_zero {i : Fin N} (hi : i.val + 1 < N)
    {d : ℕ} {f : A N}
    (hf : ∀ δ : Fin N →₀ ℕ, δ.degree < d → eval (fun j => -barNode δ j) f = 0)
    {γ : Fin N →₀ ℕ} (hγ : γ.degree < d) :
    eval (fun j => -barNode γ j) (sigmaPlus hi f) = 0 := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hmul := eval_sigmaPlus_mul hi (fun j => -barNode γ j) f
  by_cases heq : γ i = γ i'
  · have hr := rankInv_eq_succ_of_eq hi heq
    have hdiff : (-barNode γ i) - (-barNode γ i') = -rParam := by
      simp only [barNode, heq, hr, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff] at hmul
    have hcoeff : -rParam + rParam = (0 : K) := neg_add_cancel _
    rw [hcoeff, zero_mul, zero_sub, hf γ hγ, mul_zero, neg_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr rParam_ne_zero)
  · have hbar_swap : (fun j => -barNode γ j) ∘ Equiv.swap i i' =
        (fun j => -barNode (swapComp hi γ) j) := by
      ext j
      simp only [Function.comp_apply, barNode, swapComp_apply, rankInv_swapComp_of_ne hi heq]
      rfl
    have hdiff_ne : (-barNode γ i) - (-barNode γ i') ≠ 0 := by
      have heq_diff : (-barNode γ i) - (-barNode γ i') =
          (((γ i' : ℤ) - (γ i : ℤ) : ℤ) : K) +
            (((rankInv γ i' : ℤ) - (rankInv γ i : ℤ) : ℤ) : K) * rParam := by
        simp only [barNode, Int.cast_sub, Int.cast_natCast]
        ring
      rw [heq_diff]
      exact int_add_mul_rParam_ne_zero (by omega)
    rw [hbar_swap, hf (swapComp hi γ) (by rw [swapComp_degree]; exact hγ),
      hf γ hγ, mul_zero, mul_zero, sub_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hdiff_ne

/-! ## The critical box and glissades under `Φ` and `sᵢ` -/

/-- The critical row of `Φ(η)` is `k - 1` if the critical row `k` of `η` is positive, and `N - 1` if
`k = 0` (NSS Proposition 4.2 (1)). -/
private theorem critRow_phiComp (hN : 0 < N) (η : Fin N →₀ ℕ) :
    critRow hN (phiComp hN η) =
      if _ : (critRow hN η).val = 0 then ⟨N - 1, by omega⟩
      else ⟨(critRow hN η).val - 1, by omega⟩ := by
  set k := critRow hN η
  set m := critVal η
  have hkm : η k = m := critRow_spec hN η
  by_cases hk0 : k.val = 0
  · rw [dite_eq_left hk0]
    have hk_eq : k = ⟨0, hN⟩ := Fin.ext hk0
    refine eq_critRow_of_max hN (phiComp hN η) ⟨N - 1, by omega⟩ ?_ ?_
    · intro j hj
      have hjlt : j.val + 1 < N := by have : j.val < N - 1 := hj; omega
      rw [phiComp_apply_lt hN η hjlt, phiComp_apply_last, ← hk_eq, hkm]
      have := le_critVal η ⟨j.val + 1, hjlt⟩
      omega
    · intro j hj
      have hjlast : j = ⟨N - 1, by omega⟩ :=
        Fin.ext (by have := j.isLt; have hle : N - 1 ≤ j.val := hj; dsimp; omega)
      rw [hjlast]
  · rw [dite_eq_right hk0]
    let k' : Fin N := ⟨k.val - 1, by omega⟩
    have hk'lt : k'.val + 1 < N := by have := k.isLt; dsimp [k']; omega
    have hk'_next : (⟨k'.val + 1, hk'lt⟩ : Fin N) = k := Fin.ext (by dsimp [k']; omega)
    refine eq_critRow_of_max hN (phiComp hN η) k' ?_ ?_
    · intro j hj
      have hjk : j.val < k.val - 1 := hj
      have hjlt : j.val + 1 < N := by have := k.isLt; omega
      rw [phiComp_apply_lt hN η hjlt, phiComp_apply_lt hN η hk'lt, hk'_next, hkm]
      exact lt_critVal_of_lt_critRow hN η (Fin.mk_lt_mk.mpr (by change j.val + 1 < k.val; omega))
    · intro j _
      rw [phiComp_apply_lt hN η hk'lt, hk'_next, hkm]
      by_cases hjlt : j.val + 1 < N
      · rw [phiComp_apply_lt hN η hjlt]; exact le_critVal η _
      · have hjlast : j = ⟨N - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hjlast, phiComp_apply_last]
        have h0lt : (⟨0, hN⟩ : Fin N) < k := Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hk0)
        have := lt_critVal_of_lt_critRow hN η h0lt
        omega

/-- The largest entry of `Φ(η)` is that of `η`, plus one if the critical row of `η` is the first
(NSS Proposition 4.2 (1)). -/
private theorem critVal_phiComp (hN : 0 < N) (η : Fin N →₀ ℕ) :
    critVal (phiComp hN η) =
      if (critRow hN η).val = 0 then critVal η + 1 else critVal η := by
  rw [← critRow_spec hN (phiComp hN η), critRow_phiComp]
  by_cases hk0 : (critRow hN η).val = 0
  · rw [dite_eq_left hk0, ite_eq_left hk0, phiComp_apply_last]
    have hk : critRow hN η = ⟨0, hN⟩ := Fin.ext hk0
    rw [← hk, critRow_spec]
  · rw [dite_eq_right hk0, ite_eq_right hk0]
    have hlt : (critRow hN η).val - 1 + 1 < N := by have := (critRow hN η).isLt; omega
    rw [phiComp_apply_lt hN η hlt]
    have heq : (⟨(critRow hN η).val - 1 + 1, hlt⟩ : Fin N) = critRow hN η := Fin.ext (by dsimp; omega)
    rw [heq, critRow_spec]

/-- The compositions `Φ(η)` and `η` have the same critical leg (NSS Lemma 4.3). -/
private theorem critLeg_phiComp (hN : 0 < N) (η : Fin N →₀ ℕ) :
    critLeg hN (phiComp hN η) = critLeg hN η := by
  set k := critRow hN η
  set m := critVal η
  let last : Fin N := ⟨N - 1, by omega⟩
  let first : Fin N := ⟨0, hN⟩
  rw [critLeg, critLeg, critRow_phiComp, critVal_phiComp]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = first := Fin.ext hk0
    change (Finset.univ.filter fun j : Fin N =>
        (if h : k.val = 0 then last else ⟨k.val - 1, by omega⟩) < j ∧
        phiComp hN η j = (if k.val = 0 then m + 1 else m)).card +
      (Finset.univ.filter fun j : Fin N =>
        j < (if h : k.val = 0 then last else ⟨k.val - 1, by omega⟩) ∧
        phiComp hN η j = (if k.val = 0 then m + 1 else m) - 1).card = _
    simp only [dite_eq_left hk0, ite_eq_left hk0]
    have h1 : (Finset.univ.filter fun j : Fin N => last < j ∧ phiComp hN η j = m + 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hj, _⟩; have hlt : last.val < j.val := hj; have := j.isLt; dsimp [last] at hlt; omega
    have h2 : (Finset.univ.filter fun j : Fin N => j < k ∧ η j = m - 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hj, _⟩; have hlt : j.val < k.val := hj; omega
    rw [h1, h2, zero_add, add_zero]
    refine Finset.card_bij (fun j hj => ⟨j.val + 1, by
        have hlt : j.val < last.val := (Finset.mem_filter.mp hj).2.1
        dsimp [last] at hlt; omega⟩) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      have hlt : j.val + 1 < N := by have hlt' : j.val < last.val := hj.2.1; dsimp [last] at hlt'; omega
      refine ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by change k.val < j.val + 1; omega), ?_⟩
      have heq := hj.2.2
      rw [phiComp_apply_lt hN η hlt, Nat.add_sub_cancel] at heq
      exact heq
    · intro a _ b _ h; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_filter] at hj
      have hj0 : 0 < j.val := by have hlt : k.val < j.val := hj.2.1; omega
      have hlt : j.val - 1 < last.val := by have := j.isLt; dsimp [last]; omega
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.mk_lt_mk.mpr hlt, ?_⟩, Fin.ext (by dsimp; omega)⟩
      rw [phiComp_apply_lt hN η (by dsimp; omega), Nat.add_sub_cancel]
      have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
      rw [heq]; exact hj.2.2
  · let k' : Fin N := ⟨k.val - 1, by omega⟩
    change (Finset.univ.filter fun j : Fin N =>
        (if h : k.val = 0 then last else k') < j ∧
        phiComp hN η j = (if k.val = 0 then m + 1 else m)).card +
      (Finset.univ.filter fun j : Fin N =>
        j < (if h : k.val = 0 then last else k') ∧
        phiComp hN η j = (if k.val = 0 then m + 1 else m) - 1).card = _
    simp only [dite_eq_right hk0, ite_eq_right hk0]
    have hcard :
        (Finset.univ.filter fun j : Fin N => (k' < j ∧ phiComp hN η j = m) ∨
            (j < k' ∧ phiComp hN η j = m - 1)).card =
        (Finset.univ.filter fun j : Fin N => (k < j ∧ η j = m) ∨
            (j < k ∧ η j = m - 1)).card := by
      let cyc : Fin N → Fin N := fun j => if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else first
      refine Finset.card_bij (fun j _ => cyc j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hjlt : j.val + 1 < N
        · simp only [cyc, dite_eq_left hjlt]
          rw [phiComp_apply_lt hN η hjlt] at hj
          rcases hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have h1' : k.val - 1 < j.val := h1
            exact ⟨Fin.mk_lt_mk.mpr (by change k.val < j.val + 1; omega), h2⟩
          · right
            have h1' : j.val < k.val - 1 := h1
            exact ⟨Fin.mk_lt_mk.mpr (by change j.val + 1 < k.val; omega), h2⟩
        · have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
          subst hjlast
          simp only [cyc, dite_eq_right hjlt]
          rw [phiComp_apply_last] at hj
          dsimp only [first]
          rcases hj.2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · right
            refine ⟨Fin.mk_lt_mk.mpr (by change 0 < k.val; omega), by omega⟩
          · exfalso
            have h1' : N - 1 < k.val - 1 := h1
            have := k.isLt; omega
      · intro a _ b _ hab
        by_cases ha : a.val + 1 < N <;> by_cases hb : b.val + 1 < N
        · simp only [cyc, dite_eq_left ha, dite_eq_left hb] at hab
          have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
        · simp only [cyc, dite_eq_left ha, dite_eq_right hb] at hab
          have := congrArg Fin.val hab; dsimp [first] at this; omega
        · simp only [cyc, dite_eq_right ha, dite_eq_left hb] at hab
          have := congrArg Fin.val hab; dsimp [first] at this; omega
        · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
      · intro j hj
        rw [Finset.mem_filter] at hj
        by_cases hj0 : j.val = 0
        · have hjf : j = first := Fin.ext hj0
          subst hjf
          have hnot : ¬ (last.val + 1 < N) := by dsimp [last]; omega
          refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp only [cyc, dite_eq_right hnot]⟩
          rcases hj.2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · exfalso; have h1' : k.val < 0 := h1; omega
          · left
            have hm_pos : 0 < m := by
              have h0lt : first < k := Fin.mk_lt_mk.mpr (by change 0 < k.val; omega)
              have := lt_critVal_of_lt_critRow hN η h0lt
              omega
            refine ⟨Fin.mk_lt_mk.mpr (by have := k.isLt; change k.val - 1 < N - 1; omega), ?_⟩
            rw [phiComp_apply_last]; dsimp [first] at h2; omega
        · have hlt : (j.val - 1) + 1 < N := by have := j.isLt; omega
          have heq : (⟨j.val - 1 + 1, hlt⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
          refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp only [cyc, dite_eq_left hlt]; exact heq⟩
          rw [phiComp_apply_lt hN η hlt, heq]
          rcases hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; have h1' : k.val < j.val := h1
            exact ⟨Fin.mk_lt_mk.mpr (by omega), h2⟩
          · right; have h1' : j.val < k.val := h1
            exact ⟨Fin.mk_lt_mk.mpr (by omega), h2⟩
    have hsplit : ∀ (P Q : Fin N → Prop) [DecidablePred P] [DecidablePred Q],
        (∀ j, ¬ (P j ∧ Q j)) →
        (Finset.univ.filter fun j => P j ∨ Q j).card =
        (Finset.univ.filter P).card + (Finset.univ.filter Q).card := by
      intro P Q _ _ hPQ
      rw [Finset.filter_or, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact hPQ j ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hL := hsplit (fun j => k' < j ∧ phiComp hN η j = m)
      (fun j => j < k' ∧ phiComp hN η j = m - 1) (fun j ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => lt_asymm h1 h2)
    have hR := hsplit (fun j => k < j ∧ η j = m)
      (fun j => j < k ∧ η j = m - 1) (fun j ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => lt_asymm h1 h2)
    have hL' : (Finset.univ.filter fun j : Fin N =>
          (k' < j ∧ phiComp hN η j = m) ∨ (j < k' ∧ phiComp hN η j = m - 1)).card =
        (Finset.univ.filter fun j : Fin N => k' < j ∧ phiComp hN η j = m).card +
        (Finset.univ.filter fun j : Fin N => j < k' ∧ phiComp hN η j = m - 1).card := by
      convert hL
    have hR' : (Finset.univ.filter fun j : Fin N =>
          (k < j ∧ η j = m) ∨ (j < k ∧ η j = m - 1)).card =
        (Finset.univ.filter fun j : Fin N => k < j ∧ η j = m).card +
        (Finset.univ.filter fun j : Fin N => j < k ∧ η j = m - 1).card := by
      convert hR
    have hcard' : (Finset.univ.filter fun j : Fin N =>
          (k' < j ∧ phiComp hN η j = m) ∨ (j < k' ∧ phiComp hN η j = m - 1)).card =
        (Finset.univ.filter fun j : Fin N =>
          (k < j ∧ η j = m) ∨ (j < k ∧ η j = m - 1)).card := by
      convert hcard
    change (Finset.univ.filter fun j : Fin N => k' < j ∧ phiComp hN η j = m).card +
        (Finset.univ.filter fun j : Fin N => j < k' ∧ phiComp hN η j = m - 1).card =
      (Finset.univ.filter fun j : Fin N => k < j ∧ η j = m).card +
        (Finset.univ.filter fun j : Fin N => j < k ∧ η j = m - 1).card
    rw [← hL', hcard', hR']

/-- The weights satisfy `ω̃(w_η) = w_{Φ(η)}` for `η ≠ 0`. This is shown in the proof of NSS Lemma
4.16. -/
private theorem omegaTilde_critWt (hN : 0 < N) {η : Fin N →₀ ℕ} (hη : η ≠ 0) :
    omegaTilde hN (critWt hN η) = critWt hN (phiComp hN η) := by
  have hm_pos : 0 < critVal η := critVal_pos hη
  rw [critWt, critWt, map_add, map_add, omegaTilde, aeval_X, aeval_C, aeval_C,
    MvPolynomial.algebraMap_eq,
    critRow_phiComp, critVal_phiComp, critLeg_phiComp]
  by_cases hk0 : (critRow hN η).val = 0
  · simp only [dite_eq_left hk0, ite_eq_left hk0, Nat.add_sub_cancel]
    have hsub : (critVal η - 1 : ℕ) + 1 = critVal η := by omega
    have hcast : ((critVal η - 1 : ℕ) : K) + 1 = (critVal η : K) := by
      exact_mod_cast hsub
    have hC : (1 : A N) + C ((critVal η - 1 : ℕ) : K) = C (critVal η : K) := by
      rw [← map_one C, ← map_add, add_comm, hcast]
    rw [add_assoc (X ⟨N - 1, by omega⟩ : A N) 1 _, hC]
  · simp only [dite_eq_right hk0, ite_eq_right hk0]

/-- For `η ≠ 0`, `(Φ(η))* = Φ(η*)` (NSS Corollary 4.5). -/
private theorem delCrit_phiComp (hN : 0 < N) {η : Fin N →₀ ℕ} (hη : η ≠ 0) :
    delCrit hN (phiComp hN η) = phiComp hN (delCrit hN η) := by
  ext i
  rw [delCrit_apply, critRow_phiComp]
  by_cases hk0 : (critRow hN η).val = 0
  · have hk : critRow hN η = ⟨0, hN⟩ := Fin.ext hk0
    rw [dite_eq_left hk0]
    by_cases hi : i.val + 1 < N
    · have hine : i ≠ ⟨N - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hne0 : (⟨i.val + 1, hi⟩ : Fin N) ≠ critRow hN η := by
        rw [hk]; intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right hine, phiComp_apply_lt hN η hi, phiComp_apply_lt hN _ hi,
        delCrit_apply, ite_eq_right hne0]
    · have hilast : i = ⟨N - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hilast, ite_eq_left rfl, phiComp_apply_last, phiComp_apply_last, delCrit_apply, ← hk,
        ite_eq_left rfl]
      have hpos : 0 < η (critRow hN η) := by rw [critRow_spec]; exact critVal_pos hη
      omega
  · rw [dite_eq_right hk0]
    by_cases hi : i.val + 1 < N
    · rw [phiComp_apply_lt hN η hi, phiComp_apply_lt hN _ hi, delCrit_apply]
      have hiff : i = ⟨(critRow hN η).val - 1, by omega⟩ ↔ ⟨i.val + 1, hi⟩ = critRow hN η := by
        constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
      by_cases h : i = ⟨(critRow hN η).val - 1, by omega⟩
      · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
    · have hilast : i = ⟨N - 1, by omega⟩ := Fin.ext (by have := i.isLt; change i.val = N - 1; omega)
      rw [hilast]
      have hine : (⟨N - 1, by omega⟩ : Fin N) ≠ ⟨(critRow hN η).val - 1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; have := (critRow hN η).isLt; dsimp at hv; omega
      have h0ne : (⟨0, hN⟩ : Fin N) ≠ critRow hN η := fun h => hk0 (congrArg Fin.val h).symm
      rw [ite_eq_right hine, phiComp_apply_last, phiComp_apply_last, delCrit_apply, ite_eq_right h0ne]

/-- For `η ≠ 0`, `P[Φ(η)] = Φ(P[η])` (NSS Proposition 4.7). -/
private theorem glissades_phiComp (hN : 0 < N) {η : Fin N →₀ ℕ} (hη : η ≠ 0) :
    glissades hN (phiComp hN η) = (glissades hN η).image (phiComp hN) := by
  set k := critRow hN η
  set m := critVal η
  let last : Fin N := ⟨N - 1, by omega⟩
  let first : Fin N := ⟨0, hN⟩
  have hm_pos : 0 < m := critVal_pos hη
  ext δ
  rw [mem_glissades_iff, Finset.mem_image]
  constructor
  · rintro ⟨j, l, hgl, rfl⟩
    let j' : Fin N := if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else first
    have hgl' : IsGlissPair hN η j' l := by
      refine ⟨hgl.1, ?_⟩
      have hcr := critRow_phiComp hN η
      have hcv := critVal_phiComp hN η
      rcases hgl.2 with ⟨hjk, hbd⟩ | ⟨hkj, hbd⟩
      · rw [hcr] at hjk; rw [hcv] at hbd
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0] at hjk; rw [ite_eq_left hk0] at hbd
          have hjlt : j.val + 1 < N := by have : j.val < N - 1 := hjk; omega
          simp only [j', dite_eq_left hjlt]
          rw [phiComp_apply_lt hN η hjlt] at hbd
          right
          exact ⟨Fin.mk_lt_mk.mpr (by change k.val < j.val + 1; omega), by omega⟩
        · rw [dite_eq_right hk0] at hjk; rw [ite_eq_right hk0] at hbd
          have hjlt : j.val + 1 < N := by have : j.val < k.val - 1 := hjk; have := k.isLt; omega
          simp only [j', dite_eq_left hjlt]
          rw [phiComp_apply_lt hN η hjlt] at hbd
          left
          exact ⟨Fin.mk_lt_mk.mpr (by have : j.val < k.val - 1 := hjk; change j.val + 1 < k.val; omega), hbd⟩
      · rw [hcr] at hkj; rw [hcv] at hbd
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0] at hkj
          exfalso; have : N - 1 < j.val := hkj; have := j.isLt; omega
        · rw [dite_eq_right hk0] at hkj; rw [ite_eq_right hk0] at hbd
          by_cases hjlt : j.val + 1 < N
          · simp only [j', dite_eq_left hjlt]
            rw [phiComp_apply_lt hN η hjlt] at hbd
            right
            exact ⟨Fin.mk_lt_mk.mpr (by have : k.val - 1 < j.val := hkj; change k.val < j.val + 1; omega), hbd⟩
          · have hjlast : j = last := Fin.ext (by have := j.isLt; dsimp [last]; omega)
            subst hjlast
            simp only [j', dite_eq_right hjlt]
            rw [phiComp_apply_last] at hbd
            left
            exact ⟨Fin.mk_lt_mk.mpr (by change 0 < k.val; omega), by dsimp [first]; omega⟩
    refine ⟨glissMove hN η j' l, (mem_glissades_iff hN η _).mpr ⟨j', l, hgl', rfl⟩, ?_⟩
    have hjne : j ≠ critRow hN (phiComp hN η) := by
      rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ne_of_lt h
      · exact ne_of_gt h
    have hj'ne : j' ≠ k := by
      rcases hgl'.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ne_of_lt h
      · exact ne_of_gt h
    have hbd_k : 1 + l ≤ η k := by
      rw [critRow_spec]
      rcases hgl'.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    ext i
    rw [glissMove_apply hN (phiComp hN η) hjne]
    by_cases hi : i.val + 1 < N
    · rw [phiComp_apply_lt hN _ hi, phiComp_apply_lt hN η hi, glissMove_apply hN η hj'ne]
      have hiff_k : i = critRow hN (phiComp hN η) ↔ ⟨i.val + 1, hi⟩ = k := by
        rw [critRow_phiComp]
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0]
          constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
        · rw [dite_eq_right hk0]
          constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
      have hiff_j : i = j ↔ ⟨i.val + 1, hi⟩ = j' := by
        dsimp only [j']
        by_cases hjlt : j.val + 1 < N
        · rw [dite_eq_left hjlt]
          constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
        · rw [dite_eq_right hjlt]
          constructor <;> intro h
          · have hv := congrArg Fin.val h; have := j.isLt; omega
          · have hv := congrArg Fin.val h; dsimp [first] at hv; omega
      by_cases h1 : i = critRow hN (phiComp hN η)
      · rw [ite_eq_left h1, ite_eq_left (hiff_k.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff_k.mpr h1)]
        by_cases h2 : i = j
        · rw [ite_eq_left h2, ite_eq_left (hiff_j.mp h2)]
        · rw [ite_eq_right h2, ite_eq_right (mt hiff_j.mpr h2)]
    · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
      subst hilast
      rw [phiComp_apply_last, phiComp_apply_last, glissMove_apply hN η hj'ne]
      have hiff_k : last = critRow hN (phiComp hN η) ↔ first = k := by
        rw [critRow_phiComp]
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0]; exact ⟨fun _ => Fin.ext hk0.symm, fun _ => rfl⟩
        · rw [dite_eq_right hk0]
          constructor <;> intro h
          · have hv := congrArg Fin.val h; have hkN := k.isLt; dsimp [last] at hv; omega
          · have hv := congrArg Fin.val h; dsimp [first] at hv; omega
      have hiff_j : last = j ↔ first = j' := by
        dsimp only [j']
        by_cases hjlt : j.val + 1 < N
        · rw [dite_eq_left hjlt]
          constructor <;> intro h
          · have hv := congrArg Fin.val h; dsimp [last] at hv; omega
          · have hv := congrArg Fin.val h; dsimp [first] at hv; omega
        · rw [dite_eq_right hjlt]
          exact ⟨fun _ => rfl, fun _ => Fin.ext (by have := j.isLt; dsimp [last]; omega)⟩
      by_cases h1 : last = critRow hN (phiComp hN η)
      · have hfk : first = k := hiff_k.mp h1
        rw [ite_eq_left h1, ite_eq_left hfk]
        have hbd_f : 1 + l ≤ η first := by rwa [hfk]
        dsimp only [first] at hbd_f ⊢; omega
      · rw [ite_eq_right h1, ite_eq_right (mt hiff_k.mpr h1)]
        by_cases h2 : last = j
        · rw [ite_eq_left h2, ite_eq_left (hiff_j.mp h2)]; omega
        · rw [ite_eq_right h2, ite_eq_right (mt hiff_j.mpr h2)]
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨j', l, hgl', rfl⟩ := (mem_glissades_iff hN η γ).mp hγ
    let j : Fin N := if h : j'.val = 0 then last else ⟨j'.val - 1, by omega⟩
    have hgl : IsGlissPair hN (phiComp hN η) j l := by
      refine ⟨hgl'.1, ?_⟩
      rw [critRow_phiComp, critVal_phiComp]
      rcases hgl'.2 with ⟨hjk, hbd⟩ | ⟨hkj, hbd⟩
      · have hk0 : (critRow hN η).val ≠ 0 := fun h => by have : j'.val < (critRow hN η).val := hjk; omega
        simp only [dite_eq_right hk0, ite_eq_right hk0]
        by_cases hj0 : j'.val = 0
        · simp only [j, dite_eq_left hj0]
          have hjf : j' = first := Fin.ext hj0
          rw [hjf] at hbd
          right
          refine ⟨Fin.mk_lt_mk.mpr (by have := k.isLt; change k.val - 1 < N - 1; omega), ?_⟩
          rw [phiComp_apply_last]; dsimp only [first] at hbd; omega
        · simp only [j, dite_eq_right hj0]
          have hlt : j'.val - 1 + 1 < N := by have := j'.isLt; omega
          have heq : (⟨j'.val - 1 + 1, hlt⟩ : Fin N) = j' := Fin.ext (by dsimp; omega)
          left
          refine ⟨Fin.mk_lt_mk.mpr (by have : j'.val < k.val := hjk; omega), ?_⟩
          rw [phiComp_apply_lt hN η hlt, heq]; exact hbd
      · have hj0 : j'.val ≠ 0 := fun h => by have : k.val < j'.val := hkj; omega
        simp only [j, dite_eq_right hj0]
        have hlt : j'.val - 1 + 1 < N := by have := j'.isLt; omega
        have heq : (⟨j'.val - 1 + 1, hlt⟩ : Fin N) = j' := Fin.ext (by dsimp; omega)
        by_cases hk0 : (critRow hN η).val = 0
        · simp only [dite_eq_left hk0, ite_eq_left hk0]
          left
          refine ⟨Fin.mk_lt_mk.mpr (by have := j'.isLt; omega), ?_⟩
          rw [phiComp_apply_lt hN η hlt, heq]; omega
        · simp only [dite_eq_right hk0, ite_eq_right hk0]
          right
          refine ⟨Fin.mk_lt_mk.mpr (by have : k.val < j'.val := hkj; omega), ?_⟩
          rw [phiComp_apply_lt hN η hlt, heq]; exact hbd
    refine ⟨j, l, hgl, ?_⟩
    have hjne : j ≠ critRow hN (phiComp hN η) := by
      rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ne_of_lt h
      · exact ne_of_gt h
    have hj'ne : j' ≠ k := by
      rcases hgl'.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact ne_of_lt h
      · exact ne_of_gt h
    have hbd_k : 1 + l ≤ η k := by
      rw [critRow_spec]
      rcases hgl'.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    ext i
    rw [glissMove_apply hN (phiComp hN η) hjne]
    by_cases hi : i.val + 1 < N
    · rw [phiComp_apply_lt hN _ hi, phiComp_apply_lt hN η hi, glissMove_apply hN η hj'ne]
      have hiff_k : i = critRow hN (phiComp hN η) ↔ ⟨i.val + 1, hi⟩ = k := by
        rw [critRow_phiComp]
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0]
          constructor <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
        · rw [dite_eq_right hk0]
          constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
      have hiff_j : i = j ↔ ⟨i.val + 1, hi⟩ = j' := by
        dsimp only [j]
        by_cases hj0 : j'.val = 0
        · rw [dite_eq_left hj0]
          constructor <;> intro h
          · have hv := congrArg Fin.val h; dsimp [last] at hv; omega
          · have hv := congrArg Fin.val h; dsimp at hv; omega
        · rw [dite_eq_right hj0]
          constructor <;> intro h <;> exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
      by_cases h1 : i = critRow hN (phiComp hN η)
      · rw [ite_eq_left h1, ite_eq_left (hiff_k.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff_k.mpr h1)]
        by_cases h2 : i = j
        · rw [ite_eq_left h2, ite_eq_left (hiff_j.mp h2)]
        · rw [ite_eq_right h2, ite_eq_right (mt hiff_j.mpr h2)]
    · have hilast : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
      subst hilast
      rw [phiComp_apply_last, phiComp_apply_last, glissMove_apply hN η hj'ne]
      have hiff_k : last = critRow hN (phiComp hN η) ↔ first = k := by
        rw [critRow_phiComp]
        by_cases hk0 : k.val = 0
        · rw [dite_eq_left hk0]; exact ⟨fun _ => Fin.ext hk0.symm, fun _ => rfl⟩
        · rw [dite_eq_right hk0]
          constructor <;> intro h
          · have hv := congrArg Fin.val h; have hkN := k.isLt; dsimp [last] at hv; omega
          · have hv := congrArg Fin.val h; dsimp [first] at hv; omega
      have hiff_j : last = j ↔ first = j' := by
        dsimp only [j]
        by_cases hj0 : j'.val = 0
        · rw [dite_eq_left hj0]; exact ⟨fun _ => Fin.ext hj0.symm, fun _ => rfl⟩
        · rw [dite_eq_right hj0]
          constructor <;> intro h
          · have hv := congrArg Fin.val h; have hjN := j'.isLt; dsimp [last] at hv; omega
          · have hv := congrArg Fin.val h; dsimp [first] at hv; omega
      by_cases h1 : last = critRow hN (phiComp hN η)
      · have hfk : first = k := hiff_k.mp h1
        rw [ite_eq_left h1, ite_eq_left hfk]
        have hbd_f : 1 + l ≤ η first := by rwa [hfk]
        dsimp only [first] at hbd_f ⊢; omega
      · rw [ite_eq_right h1, ite_eq_right (mt hiff_k.mpr h1)]
        by_cases h2 : last = j
        · rw [ite_eq_left h2, ite_eq_left (hiff_j.mp h2)]; omega
        · rw [ite_eq_right h2, ite_eq_right (mt hiff_j.mpr h2)]

/-- The map `Φ` on compositions is injective. -/
private theorem phiComp_injective (hN : 0 < N) : Function.Injective (phiComp hN) := by
  intro a b hab
  ext j
  by_cases hj0 : j.val = 0
  · have h1 := congrArg (fun γ : Fin N →₀ ℕ => γ ⟨N - 1, by omega⟩) hab
    rw [phiComp_apply_last, phiComp_apply_last] at h1
    have hjf : j = ⟨0, hN⟩ := Fin.ext hj0
    rw [hjf]; omega
  · have hlt : (j.val - 1) + 1 < N := by have := j.isLt; omega
    have h1 := congrArg (fun γ : Fin N →₀ ℕ => γ ⟨j.val - 1, by omega⟩) hab
    rw [phiComp_apply_lt hN a hlt, phiComp_apply_lt hN b hlt] at h1
    have heq : (⟨j.val - 1 + 1, hlt⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    rw [heq] at h1; exact h1

/-- If `η_i > η_{i+1}`, the critical row of `sᵢ η` is the image under `sᵢ` of the critical row of
`η` (NSS Proposition 4.2 (2)). -/
private theorem critRow_swapComp (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N)
    {η : Fin N →₀ ℕ} (hgt : η ⟨i.val + 1, hi⟩ < η i) :
    critRow hN (swapComp hi η) = Equiv.swap i ⟨i.val + 1, hi⟩ (critRow hN η) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let τ := Equiv.swap i i'
  have hki' : critRow hN η ≠ i' := by
    intro h
    have := le_critVal η i
    rw [← critRow_spec hN η, h] at this
    dsimp [i'] at this; omega
  refine eq_critRow_of_max hN (swapComp hi η) (τ (critRow hN η)) ?_ ?_
  · intro j hj
    rw [swapComp_apply, swapComp_apply, Equiv.swap_apply_self]
    by_cases hki : critRow hN η = i
    · rw [hki] at hj ⊢
      rw [show τ i = i' from Equiv.swap_apply_left i i'] at hj
      by_cases hji : j = i
      · rw [hji, show τ i = i' from Equiv.swap_apply_left i i']
        exact hgt
      · have hjlt : j < critRow hN η := by
          rw [hki]
          refine Fin.mk_lt_mk.mpr ?_
          have h1 : j.val < i.val + 1 := hj
          have h2 : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega
        have hji' : j ≠ i' := ne_of_lt hj
        rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hji', ← hki, critRow_spec]
        exact lt_critVal_of_lt_critRow hN η hjlt
    · rw [show τ (critRow hN η) = critRow hN η from Equiv.swap_apply_of_ne_of_ne hki hki'] at hj
      have hτj_lt : τ j < critRow hN η := by
        by_cases hji : j = i
        · rw [hji, show τ i = i' from Equiv.swap_apply_left i i']
          rw [hji] at hj
          have h1 : i.val < (critRow hN η).val := hj
          have h2 : (critRow hN η).val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
          exact Fin.mk_lt_mk.mpr (by change i.val + 1 < (critRow hN η).val; omega)
        · by_cases hji' : j = i'
          · rw [hji', show τ i' = i from Equiv.swap_apply_right i i']
            rw [hji'] at hj
            have h1 : i.val + 1 < (critRow hN η).val := hj
            exact Fin.mk_lt_mk.mpr (by change i.val < (critRow hN η).val; omega)
          · rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hji']; exact hj
      rw [critRow_spec]
      exact lt_critVal_of_lt_critRow hN η hτj_lt
  · intro j _
    rw [swapComp_apply, swapComp_apply, Equiv.swap_apply_self, critRow_spec]
    exact le_critVal η _

/-- If `η_i > η_{i+1}`, the compositions `sᵢ η` and `η` have the same largest entry (NSS Proposition
4.2 (2)). -/
private theorem critVal_swapComp (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N)
    {η : Fin N →₀ ℕ} (hgt : η ⟨i.val + 1, hi⟩ < η i) :
    critVal (swapComp hi η) = critVal η := by
  rw [← critRow_spec hN (swapComp hi η), critRow_swapComp hN hi hgt,
    swapComp_apply, Equiv.swap_apply_self, critRow_spec]

/-- If `η_i > η_{i+1}`, then `(sᵢ η)* = sᵢ(η*)` (NSS Corollary 4.5). -/
private theorem delCrit_swapComp (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N)
    {η : Fin N →₀ ℕ} (hgt : η ⟨i.val + 1, hi⟩ < η i) :
    delCrit hN (swapComp hi η) = swapComp hi (delCrit hN η) := by
  let τ := Equiv.swap i ⟨i.val + 1, hi⟩
  ext j
  rw [delCrit_apply, critRow_swapComp hN hi hgt, swapComp_apply, swapComp_apply, delCrit_apply]
  have hiff : j = τ (critRow hN η) ↔ τ j = critRow hN η := by
    constructor
    · rintro rfl; exact Equiv.swap_apply_self _ _ _
    · intro h; rw [← h, Equiv.swap_apply_self]
  by_cases h : j = τ (critRow hN η)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Suppose that `η_i > η_{i+1}`. The critical leg of `sᵢ η` is `l[η] + 1` if `i` is the critical
row and `η_{i+1} = η_i - 1`. Otherwise it is `l[η]` (NSS Lemma 4.3). -/
private theorem critLeg_swapComp (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N)
    {η : Fin N →₀ ℕ} (hgt : η ⟨i.val + 1, hi⟩ < η i) :
    critLeg hN (swapComp hi η) =
      if critRow hN η = i ∧ η ⟨i.val + 1, hi⟩ + 1 = critVal η then critLeg hN η + 1
      else critLeg hN η := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let τ := Equiv.swap i i'
  have hki' : critRow hN η ≠ i' := by
    intro h
    have := le_critVal η i
    rw [← critRow_spec hN η, h] at this
    dsimp [i'] at this; omega
  rw [critLeg, critLeg, critRow_swapComp hN hi hgt, critVal_swapComp hN hi hgt]
  by_cases hki : critRow hN η = i
  · rw [hki, show Equiv.swap i ⟨i.val + 1, hi⟩ i = i' from Equiv.swap_apply_left i i']
    have hgt_m : η i' < critVal η := by rwa [← critRow_spec hN η, hki]
    have hS1 : (Finset.univ.filter fun j : Fin N => i' < j ∧ swapComp hi η j = critVal η).card =
        (Finset.univ.filter fun j : Fin N => i < j ∧ η j = critVal η).card := by
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapComp_apply]
      constructor
      · rintro ⟨hj, hval⟩
        have hji : j ≠ i := fun h => by rw [h] at hj; have hlt : i'.val < i.val := hj; dsimp [i'] at hlt; omega
        have hji' : j ≠ i' := ne_of_gt hj
        rw [Equiv.swap_apply_of_ne_of_ne hji hji'] at hval
        exact ⟨lt_trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)) hj, hval⟩
      · rintro ⟨hj, hval⟩
        have hji' : j ≠ i' := fun h => by rw [h] at hval; omega
        have hji : j ≠ i := ne_of_gt hj
        rw [Equiv.swap_apply_of_ne_of_ne hji hji']
        refine ⟨Fin.mk_lt_mk.mpr ?_, hval⟩
        have h1 : i.val < j.val := hj
        have h2 : j.val ≠ i.val + 1 := fun h => hji' (Fin.ext h)
        change i.val + 1 < j.val; omega
    have hS2_eq : (Finset.univ.filter fun j : Fin N => j < i' ∧ swapComp hi η j = critVal η - 1) =
        if η i' + 1 = critVal η then
          insert i (Finset.univ.filter fun j : Fin N => j < i ∧ η j = critVal η - 1)
        else
          Finset.univ.filter fun j : Fin N => j < i ∧ η j = critVal η - 1 := by
      split_ifs with h1
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, swapComp_apply]
        constructor
        · rintro ⟨hj, hval⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · right
            have hji' : j ≠ i' := ne_of_lt hj
            rw [Equiv.swap_apply_of_ne_of_ne hji hji'] at hval
            refine ⟨Fin.mk_lt_mk.mpr ?_, hval⟩
            have h2 : j.val < i.val + 1 := hj
            have h3 : j.val ≠ i.val := fun h => hji (Fin.ext h)
            omega
        · rintro (hji | ⟨hj, hval⟩)
          · rw [hji, Equiv.swap_apply_left]
            exact ⟨Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val), by dsimp [i'] at h1; omega⟩
          · have hji : j ≠ i := ne_of_lt hj
            have hji' : j ≠ i' := ne_of_lt (lt_trans hj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)))
            rw [Equiv.swap_apply_of_ne_of_ne hji hji']
            exact ⟨lt_trans hj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)), hval⟩
      · ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapComp_apply]
        constructor
        · rintro ⟨hj, hval⟩
          have hji : j ≠ i := by
            intro h
            rw [h, Equiv.swap_apply_left] at hval
            dsimp [i'] at h1 hgt_m; omega
          have hji' : j ≠ i' := ne_of_lt hj
          rw [Equiv.swap_apply_of_ne_of_ne hji hji'] at hval
          refine ⟨Fin.mk_lt_mk.mpr ?_, hval⟩
          have h2 : j.val < i.val + 1 := hj
          have h3 : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega
        · rintro ⟨hj, hval⟩
          have hji : j ≠ i := ne_of_lt hj
          have hji' : j ≠ i' := ne_of_lt (lt_trans hj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)))
          rw [Equiv.swap_apply_of_ne_of_ne hji hji']
          exact ⟨lt_trans hj (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)), hval⟩
    rw [hS1, hS2_eq]
    by_cases h1 : η i' + 1 = critVal η
    · rw [ite_eq_left h1, ite_eq_left ⟨rfl, h1⟩, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.2)]
  · rw [ite_eq_right (fun h => hki h.1),
      show Equiv.swap i ⟨i.val + 1, hi⟩ (critRow hN η) = critRow hN η from
        Equiv.swap_apply_of_ne_of_ne hki hki']
    have hside : ∀ j : Fin N,
        (critRow hN η < j ↔ critRow hN η < τ j) ∧ (j < critRow hN η ↔ τ j < critRow hN η) := by
      intro j
      have h1 : (critRow hN η).val ≠ i.val := fun h => hki (Fin.ext h)
      have h2 : (critRow hN η).val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
      by_cases hji : j = i
      · rw [hji, show τ i = i' from Equiv.swap_apply_left i i']
        refine ⟨⟨fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val := h; change (critRow hN η).val < i.val + 1; omega),
          fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val + 1 := h; change (critRow hN η).val < i.val; omega)⟩,
          ⟨fun h => Fin.mk_lt_mk.mpr (by have : i.val < (critRow hN η).val := h; change i.val + 1 < (critRow hN η).val; omega),
          fun h => Fin.mk_lt_mk.mpr (by have : i.val + 1 < (critRow hN η).val := h; change i.val < (critRow hN η).val; omega)⟩⟩
      · by_cases hji' : j = i'
        · rw [hji', show τ i' = i from Equiv.swap_apply_right i i']
          refine ⟨⟨fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val + 1 := h; change (critRow hN η).val < i.val; omega),
            fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val := h; change (critRow hN η).val < i.val + 1; omega)⟩,
            ⟨fun h => Fin.mk_lt_mk.mpr (by have : i.val + 1 < (critRow hN η).val := h; change i.val < (critRow hN η).val; omega),
            fun h => Fin.mk_lt_mk.mpr (by have : i.val < (critRow hN η).val := h; change i.val + 1 < (critRow hN η).val; omega)⟩⟩
        · rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hji']
          exact ⟨Iff.rfl, Iff.rfl⟩
    congr 1
    · refine Finset.card_bij (fun j _ => τ j) ?_ (fun _ _ _ _ h => τ.injective h) ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        rw [swapComp_apply] at hj
        exact ⟨Finset.mem_univ _, (hside j).1.mp hj.2.1, hj.2.2⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Equiv.swap_apply_self _ _ _⟩
        · exact (hside (τ j)).1.mpr (by rw [Equiv.swap_apply_self]; exact hj.2.1)
        · rw [swapComp_apply, Equiv.swap_apply_self]; exact hj.2.2
    · refine Finset.card_bij (fun j _ => τ j) ?_ (fun _ _ _ _ h => τ.injective h) ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        rw [swapComp_apply] at hj
        exact ⟨Finset.mem_univ _, (hside j).2.mp hj.2.1, hj.2.2⟩
      · intro j hj
        rw [Finset.mem_filter] at hj
        refine ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Equiv.swap_apply_self _ _ _⟩
        · exact (hside (τ j)).2.mpr (by rw [Equiv.swap_apply_self]; exact hj.2.1)
        · rw [swapComp_apply, Equiv.swap_apply_self]; exact hj.2.2

/-- Suppose that `η_i > η_{i+1}`. If `i` is the critical row and `η_{i+1} < η_i - 1`, then
`sᵢ(P[η])` is `P[sᵢ η]` together with `η*`. Otherwise `sᵢ(P[η]) = P[sᵢ η]` (NSS Proposition 4.7). -/
private theorem glissades_swapComp (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N)
    {η : Fin N →₀ ℕ} (hgt : η ⟨i.val + 1, hi⟩ < η i) :
    (glissades hN η).image (swapComp hi) =
      if critRow hN η = i ∧ η ⟨i.val + 1, hi⟩ + 1 < critVal η then
        insert (delCrit hN η) (glissades hN (swapComp hi η))
      else
        glissades hN (swapComp hi η) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let τ := Equiv.swap i i'
  have hki' : critRow hN η ≠ i' := by
    intro h
    have := le_critVal η i
    rw [← critRow_spec hN η, h] at this
    dsimp [i'] at this; omega
  have hii' : i ≠ i' := fun h => by have hv := congrArg Fin.val h; dsimp [i'] at hv; omega
  have hmove : ∀ j l, j ≠ critRow hN η →
      swapComp hi (glissMove hN η j l) = glissMove hN (swapComp hi η) (τ j) l := by
    intro j l hjk
    have hτjk : τ j ≠ critRow hN (swapComp hi η) := by
      rw [critRow_swapComp hN hi hgt]; exact fun h => hjk (τ.injective h)
    ext a
    rw [swapComp_apply, glissMove_apply hN η hjk, glissMove_apply hN (swapComp hi η) hτjk,
      critRow_swapComp hN hi hgt, swapComp_apply]
    have hiff1 : τ a = critRow hN η ↔ a = τ (critRow hN η) := by
      constructor <;> intro h
      · rw [← h, Equiv.swap_apply_self]
      · rw [h, Equiv.swap_apply_self]
    have hiff2 : τ a = j ↔ a = τ j := by
      constructor <;> intro h
      · rw [← h, Equiv.swap_apply_self]
      · rw [h, Equiv.swap_apply_self]
    by_cases h1 : τ a = critRow hN η
    · rw [ite_eq_left h1, ite_eq_left (hiff1.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff1.mpr h1)]
      by_cases h2 : τ a = j
      · rw [ite_eq_left h2, ite_eq_left (hiff2.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (mt hiff2.mpr h2)]
  by_cases hki : critRow hN η = i
  · have hcr_sw : critRow hN (swapComp hi η) = i' := by
      rw [critRow_swapComp hN hi hgt, hki, Equiv.swap_apply_left]
    have hcv_sw : critVal (swapComp hi η) = critVal η := critVal_swapComp hN hi hgt
    have hηi : η i = critVal η := by rw [← hki, critRow_spec]
    have hgt_m : η i' < critVal η := by dsimp [i']; omega
    by_cases hgap : η i' + 1 < critVal η
    · rw [ite_eq_left ⟨hki, hgap⟩]
      ext δ
      rw [Finset.mem_image, Finset.mem_insert, mem_glissades_iff]
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        obtain ⟨j, l, hgl, rfl⟩ := (mem_glissades_iff hN η γ).mp hγ
        have hjk : j ≠ i := by
          rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
          · rw [hki] at h; exact ne_of_lt h
          · rw [hki] at h; exact ne_of_gt h
        have hjk' : j ≠ critRow hN η := by rwa [hki]
        by_cases hji' : j = i'
        · rw [hji'] at hgl hjk' ⊢
          rcases hgl.2 with ⟨h, _⟩ | ⟨_, hbd⟩
          · exfalso; rw [hki] at h; have hlt : i'.val < i.val := h; dsimp [i'] at hlt; omega
          · rcases hbd.lt_or_eq with hlt | heq
            · right
              refine ⟨i, l, ⟨hgl.1, Or.inl ?_⟩, ?_⟩
              · rw [hcr_sw, hcv_sw, swapComp_apply, Equiv.swap_apply_left]
                exact ⟨Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val), hlt⟩
              · rw [hmove i' l hjk', show τ i' = i from Equiv.swap_apply_right i i']
            · left
              ext a
              rw [swapComp_apply, glissMove_apply hN η hjk', delCrit_apply, hki]
              by_cases hai : a = i
              · rw [hai, show τ i = i' from Equiv.swap_apply_left i i',
                  ite_eq_right (Ne.symm hii'), ite_eq_left rfl, ite_eq_left rfl]
                omega
              · by_cases hai' : a = i'
                · rw [hai', show τ i' = i from Equiv.swap_apply_right i i',
                    ite_eq_left rfl, ite_eq_right (Ne.symm hii')]
                  omega
                · rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne hai hai',
                    ite_eq_right hai, ite_eq_right hai', ite_eq_right hai]
        · right
          refine ⟨j, l, ⟨hgl.1, ?_⟩, ?_⟩
          · rw [hcr_sw, hcv_sw, swapComp_apply, Equiv.swap_apply_of_ne_of_ne hjk hji']
            rcases hgl.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [hki] at h1
              left; exact ⟨lt_trans h1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)), h2⟩
            · rw [hki] at h1
              right
              refine ⟨Fin.mk_lt_mk.mpr ?_, h2⟩
              have h3 : i.val < j.val := h1
              have h4 : j.val ≠ i.val + 1 := fun h => hji' (Fin.ext h)
              change i.val + 1 < j.val; omega
          · rw [hmove j l hjk', show τ j = j from Equiv.swap_apply_of_ne_of_ne hjk hji']
      · rintro (rfl | ⟨j, l, hgl, rfl⟩)
        · let l₀ := critVal η - 1 - η i'
          have hgl₀ : IsGlissPair hN η i' l₀ :=
            ⟨by omega, Or.inr ⟨by rw [hki]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val), by omega⟩⟩
          refine ⟨glissMove hN η i' l₀, (mem_glissades_iff hN η _).mpr ⟨i', l₀, hgl₀, rfl⟩, ?_⟩
          ext a
          rw [swapComp_apply, glissMove_apply hN η (by rw [hki]; exact Ne.symm hii'), delCrit_apply, hki]
          by_cases hai : a = i
          · rw [hai, show τ i = i' from Equiv.swap_apply_left i i',
              ite_eq_right (Ne.symm hii'), ite_eq_left rfl, ite_eq_left rfl]
            omega
          · by_cases hai' : a = i'
            · rw [hai', show τ i' = i from Equiv.swap_apply_right i i',
                ite_eq_left rfl, ite_eq_right (Ne.symm hii')]
              omega
            · rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne hai hai',
                ite_eq_right hai, ite_eq_right hai', ite_eq_right hai]
        · have hjk : j ≠ i' := by
            rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
            · rw [hcr_sw] at h; exact ne_of_lt h
            · rw [hcr_sw] at h; exact ne_of_gt h
          have hτjk : τ j ≠ critRow hN η := by
            rw [hki]
            intro h
            have h1 := congrArg τ h
            rw [Equiv.swap_apply_self, show τ i = i' from Equiv.swap_apply_left i i'] at h1
            exact hjk h1
          have hgl' : IsGlissPair hN η (τ j) l := by
            refine ⟨hgl.1, ?_⟩
            by_cases hji : j = i
            · rw [hji] at hgl ⊢
              rw [show τ i = i' from Equiv.swap_apply_left i i']
              rcases hgl.2 with ⟨_, hbd⟩ | ⟨h, _⟩
              · rw [hcv_sw, swapComp_apply, Equiv.swap_apply_left] at hbd
                exact Or.inr ⟨by rw [hki]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val), le_of_lt hbd⟩
              · rw [hcr_sw] at h
                exfalso; have hlt : i'.val < i.val := h; dsimp [i'] at hlt; omega
            · rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hjk]
              rcases hgl.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [hcr_sw] at h1
                rw [hcv_sw, swapComp_apply, Equiv.swap_apply_of_ne_of_ne hji hjk] at h2
                left
                refine ⟨by rw [hki]; exact Fin.mk_lt_mk.mpr (by
                  have h3 : j.val < i.val + 1 := h1
                  have h4 : j.val ≠ i.val := fun h => hji (Fin.ext h)
                  omega), h2⟩
              · rw [hcr_sw] at h1
                rw [hcv_sw, swapComp_apply, Equiv.swap_apply_of_ne_of_ne hji hjk] at h2
                right
                exact ⟨by rw [hki]; exact lt_trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)) h1, h2⟩
          refine ⟨glissMove hN η (τ j) l, (mem_glissades_iff hN η _).mpr ⟨τ j, l, hgl', rfl⟩, ?_⟩
          rw [hmove (τ j) l hτjk, Equiv.swap_apply_self]
    · rw [ite_eq_right (fun h => hgap h.2)]
      ext δ
      rw [Finset.mem_image, mem_glissades_iff]
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        obtain ⟨j, l, hgl, rfl⟩ := (mem_glissades_iff hN η γ).mp hγ
        have hjk : j ≠ i := by
          rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
          · rw [hki] at h; exact ne_of_lt h
          · rw [hki] at h; exact ne_of_gt h
        have hjk' : j ≠ critRow hN η := by rwa [hki]
        have hji' : j ≠ i' := by
          intro h; rw [h] at hgl
          rcases hgl.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> have := hgl.1 <;> omega
        refine ⟨j, l, ⟨hgl.1, ?_⟩, ?_⟩
        · rw [hcr_sw, hcv_sw, swapComp_apply, Equiv.swap_apply_of_ne_of_ne hjk hji']
          rcases hgl.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hki] at h1
            left; exact ⟨lt_trans h1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)), h2⟩
          · rw [hki] at h1
            right
            refine ⟨Fin.mk_lt_mk.mpr ?_, h2⟩
            have h3 : i.val < j.val := h1
            have h4 : j.val ≠ i.val + 1 := fun h => hji' (Fin.ext h)
            change i.val + 1 < j.val; omega
        · rw [hmove j l hjk', show τ j = j from Equiv.swap_apply_of_ne_of_ne hjk hji']
      · rintro ⟨j, l, hgl, rfl⟩
        have hjk : j ≠ i' := by
          rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
          · rw [hcr_sw] at h; exact ne_of_lt h
          · rw [hcr_sw] at h; exact ne_of_gt h
        have hji : j ≠ i := by
          intro h; rw [h] at hgl
          rcases hgl.2 with ⟨_, h2⟩ | ⟨_, h2⟩
          · rw [hcv_sw, swapComp_apply, Equiv.swap_apply_left] at h2; have := hgl.1; dsimp [i'] at hgap; omega
          · rw [hcv_sw, swapComp_apply, Equiv.swap_apply_left] at h2; have := hgl.1; dsimp [i'] at hgap; omega
        have hgl' : IsGlissPair hN η j l := by
          refine ⟨hgl.1, ?_⟩
          rcases hgl.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hcr_sw] at h1
            rw [hcv_sw, swapComp_apply, Equiv.swap_apply_of_ne_of_ne hji hjk] at h2
            left
            refine ⟨by rw [hki]; exact Fin.mk_lt_mk.mpr (by
              have h3 : j.val < i.val + 1 := h1
              have h4 : j.val ≠ i.val := fun h => hji (Fin.ext h)
              omega), h2⟩
          · rw [hcr_sw] at h1
            rw [hcv_sw, swapComp_apply, Equiv.swap_apply_of_ne_of_ne hji hjk] at h2
            right
            exact ⟨by rw [hki]; exact lt_trans (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)) h1, h2⟩
        refine ⟨glissMove hN η j l, (mem_glissades_iff hN η _).mpr ⟨j, l, hgl', rfl⟩, ?_⟩
        rw [hmove j l (by rwa [hki]), show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hjk]
  · rw [ite_eq_right (fun h => hki h.1)]
    have hcr_sw : critRow hN (swapComp hi η) = critRow hN η := by
      rw [critRow_swapComp hN hi hgt, Equiv.swap_apply_of_ne_of_ne hki hki']
    have hcv_sw : critVal (swapComp hi η) = critVal η := critVal_swapComp hN hi hgt
    have hside : ∀ j : Fin N,
        (critRow hN η < j ↔ critRow hN η < τ j) ∧ (j < critRow hN η ↔ τ j < critRow hN η) := by
      intro j
      have h1 : (critRow hN η).val ≠ i.val := fun h => hki (Fin.ext h)
      have h2 : (critRow hN η).val ≠ i.val + 1 := fun h => hki' (Fin.ext h)
      by_cases hji : j = i
      · rw [hji, show τ i = i' from Equiv.swap_apply_left i i']
        refine ⟨⟨fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val := h; change (critRow hN η).val < i.val + 1; omega),
          fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val + 1 := h; change (critRow hN η).val < i.val; omega)⟩,
          ⟨fun h => Fin.mk_lt_mk.mpr (by have : i.val < (critRow hN η).val := h; change i.val + 1 < (critRow hN η).val; omega),
          fun h => Fin.mk_lt_mk.mpr (by have : i.val + 1 < (critRow hN η).val := h; change i.val < (critRow hN η).val; omega)⟩⟩
      · by_cases hji' : j = i'
        · rw [hji', show τ i' = i from Equiv.swap_apply_right i i']
          refine ⟨⟨fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val + 1 := h; change (critRow hN η).val < i.val; omega),
            fun h => Fin.mk_lt_mk.mpr (by have : (critRow hN η).val < i.val := h; change (critRow hN η).val < i.val + 1; omega)⟩,
            ⟨fun h => Fin.mk_lt_mk.mpr (by have : i.val + 1 < (critRow hN η).val := h; change i.val < (critRow hN η).val; omega),
            fun h => Fin.mk_lt_mk.mpr (by have : i.val < (critRow hN η).val := h; change i.val + 1 < (critRow hN η).val; omega)⟩⟩
        · rw [show τ j = j from Equiv.swap_apply_of_ne_of_ne hji hji']; exact ⟨Iff.rfl, Iff.rfl⟩
    ext δ
    rw [Finset.mem_image, mem_glissades_iff]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨j, l, hgl, rfl⟩ := (mem_glissades_iff hN η γ).mp hγ
      have hjk : j ≠ critRow hN η := by
        rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ne_of_lt h; exact ne_of_gt h]
      refine ⟨τ j, l, ⟨hgl.1, ?_⟩, hmove j l hjk⟩
      rw [hcr_sw, hcv_sw, swapComp_apply, Equiv.swap_apply_self]
      rcases hgl.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hside j).2.mp h1, h2⟩
      · exact Or.inr ⟨(hside j).1.mp h1, h2⟩
    · rintro ⟨j, l, hgl, rfl⟩
      have hτjk : τ j ≠ critRow hN η := by
        rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
        · rw [hcr_sw] at h; exact ne_of_lt ((hside j).2.mp h)
        · rw [hcr_sw] at h; exact ne_of_gt ((hside j).1.mp h)
      have hgl' : IsGlissPair hN η (τ j) l := by
        refine ⟨hgl.1, ?_⟩
        rcases hgl.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hcr_sw] at h1; rw [hcv_sw, swapComp_apply] at h2
          exact Or.inl ⟨(hside j).2.mp h1, h2⟩
        · rw [hcr_sw] at h1; rw [hcv_sw, swapComp_apply] at h2
          exact Or.inr ⟨(hside j).1.mp h1, h2⟩
      refine ⟨glissMove hN η (τ j) l, (mem_glissades_iff hN η _).mpr ⟨τ j, l, hgl', rfl⟩, ?_⟩
      rw [hmove (τ j) l hτjk, Equiv.swap_apply_self]

/-- In the exceptional case of `glissades_swapComp`, the composition `η*` is not in `P[sᵢ η]`. -/
private theorem delCrit_notMem_glissades_swapComp (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N)
    {η : Fin N →₀ ℕ} (hgt : η ⟨i.val + 1, hi⟩ < η i)
    (hki : critRow hN η = i) (hgap : η ⟨i.val + 1, hi⟩ + 1 < critVal η) :
    delCrit hN η ∉ glissades hN (swapComp hi η) := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  intro hmem
  obtain ⟨j, l, hgl, heq⟩ := (mem_glissades_iff hN _ _).mp hmem
  have hcr : critRow hN (swapComp hi η) = i' := by
    rw [critRow_swapComp hN hi hgt, hki, Equiv.swap_apply_left]
  have hcv : critVal (swapComp hi η) = critVal η := critVal_swapComp hN hi hgt
  have hji' : j ≠ i' := by
    rcases hgl.2 with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hcr] at h; exact ne_of_lt h
    · rw [hcr] at h; exact ne_of_gt h
  have hval_i := congrArg (fun γ : Fin N →₀ ℕ => γ i) heq
  rw [delCrit_apply, hki, ite_eq_left rfl, glissMove_apply hN (swapComp hi η) (by rwa [hcr]), hcr,
    ite_eq_right (fun h => by have hv := congrArg Fin.val h; dsimp [i'] at hv; omega),
    swapComp_apply, Equiv.swap_apply_left] at hval_i
  have hηi : η i = critVal η := by rw [← hki, critRow_spec]
  by_cases hji : j = i
  · rw [hji] at hval_i hgl
    rw [ite_eq_left rfl] at hval_i
    rcases hgl.2 with ⟨_, hbd⟩ | ⟨h, _⟩
    · rw [hcv, swapComp_apply, Equiv.swap_apply_left] at hbd; omega
    · rw [hcr] at h; have hlt : i'.val < i.val := h; dsimp [i'] at hlt; omega
  · rw [ite_eq_right (Ne.symm hji)] at hval_i
    omega

/-! ## Recursions and vanishing for bar monomials -/

/-- The relation `Φ⁺(barMono 0) = barMono (Φ(0))`. -/
private theorem phiPlus_barMono_zero (hN : 0 < N) :
    phiPlus hN (barMono hN 0) = barMono hN (phiComp hN 0) := by
  let last : Fin N := ⟨N - 1, by omega⟩
  rw [barMono_zero, phiPlus_apply, map_one, mul_one]
  have hne : phiComp hN 0 ≠ 0 := phiComp_ne_zero hN 0
  have hphi_eq : phiComp hN 0 = Finsupp.single last 1 := by
    ext j
    by_cases hj : j.val + 1 < N
    · rw [phiComp_apply_lt hN 0 hj, Finsupp.zero_apply, Finsupp.single_apply, ite_eq_right]
      intro h; have hv := congrArg Fin.val h; dsimp [last] at hv; omega
    · have hjl : j = last := Fin.ext (by have := j.isLt; change j.val = N - 1; omega)
      subst hjl; rw [phiComp_apply_last]; simp
  have hcr : critRow hN (phiComp hN 0) = last := by
    refine eq_critRow_of_max hN (phiComp hN 0) last ?_ ?_
    · intro j hj
      have hjlt : j.val + 1 < N := by have : j.val < N - 1 := hj; omega
      rw [phiComp_apply_lt hN 0 hjlt, phiComp_apply_last]; simp
    · intro j hj
      have hjl : j = last := Fin.ext (by have := j.isLt; have hle : N - 1 ≤ j.val := hj; change j.val = N - 1; omega)
      rw [hjl]
  have hcv : critVal (phiComp hN 0) = 1 := by
    rw [← critRow_spec hN (phiComp hN 0), hcr, phiComp_apply_last]; simp
  have hcl : critLeg hN (phiComp hN 0) = N - 1 := by
    rw [critLeg, hcr, hcv]
    have h1 : (Finset.univ.filter fun j : Fin N => last < j ∧ phiComp hN 0 j = 1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ ⟨hj, _⟩; have hlt : last.val < j.val := hj; have := j.isLt; dsimp [last] at hlt; omega
    have h2 : (Finset.univ.filter fun j : Fin N => j < last ∧ phiComp hN 0 j = 0) =
        Finset.univ.erase last := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨hj, _⟩; exact ne_of_lt hj
      · intro hne'
        have hjlt : j.val + 1 < N := by
          have := j.isLt; have hne'' : j.val ≠ N - 1 := fun h => hne' (Fin.ext h); omega
        exact ⟨Fin.mk_lt_mk.mpr (by omega), by rw [phiComp_apply_lt hN 0 hjlt]; simp⟩
    rw [h1, Nat.sub_self, h2, zero_add, Finset.card_erase_of_mem (Finset.mem_univ last),
      Finset.card_univ, Fintype.card_fin]
  have hdel : delCrit hN (phiComp hN 0) = 0 := by
    rw [delCrit, hcr, hphi_eq, tsub_self]
  have hgl : glissades hN (phiComp hN 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    obtain ⟨j, l, hgl, _⟩ := (mem_glissades_iff hN _ _).mp hγ
    rcases hgl.2 with ⟨_, h⟩ | ⟨_, h⟩
    · rw [hcv] at h; have := hgl.1; omega
    · rw [hcv] at h; have := hgl.1; omega
  rw [barMono_of_ne_zero hN hne, hdel, hgl, Finset.sum_empty, mul_zero, add_zero,
    barMono_zero, mul_one, critWt, hcr, hcv, hcl]
  simp [last]

/-- **Recursions and vanishing for bar monomials.** For every composition `η`,
`σᵢ⁺(barMono η) = barMono (sᵢ η)`, `Φ⁺(barMono η) = barMono (Φ(η))`, and `barMono η` vanishes at
`-barNode γ` for every `γ` with `|γ| < |η|`. These are NSS Theorems 3.13 and 3.11 (2). The statement
for `d` contains the first and third claims for `|η| ≤ d` and the second for `|η| < d`, and the
proof is by induction on `d`. -/
private theorem barMono_intertwine_and_vanish (hN : 0 < N) :
    ∀ d : ℕ,
      (∀ η : Fin N →₀ ℕ, η.degree ≤ d →
        (∀ γ : Fin N →₀ ℕ, γ.degree < η.degree → eval (fun j => -barNode γ j) (barMono hN η) = 0) ∧
        (∀ (i : Fin N) (hi : i.val + 1 < N),
          sigmaPlus hi (barMono hN η) = barMono hN (swapComp hi η))) ∧
      (∀ η : Fin N →₀ ℕ, η.degree < d →
        phiPlus hN (barMono hN η) = barMono hN (phiComp hN η)) := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun η hη => ?_, fun η hη => absurd hη (Nat.not_lt_zero _)⟩
    have h0 : η = 0 := by
      ext j
      have := Finset.single_le_sum (f := fun k => η k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [degree_eq_sum] at hη
      simp; omega
    subst h0
    refine ⟨fun γ hγ => absurd hγ (Nat.not_lt_zero _), fun i hi => ?_⟩
    have hsw : swapComp hi (0 : Fin N →₀ ℕ) = 0 := by ext j; simp [swapComp_apply]
    rw [hsw, barMono_zero, sigmaPlus_apply, swapPoly, map_one, ← map_one (C : K →+* A N),
      demazure_C, mul_zero, add_zero]
  | succ d ih =>
    obtain ⟨ih_le, ih_phi⟩ := ih
    -- Step 1: `phiPlus (barMono η) = barMono (phiComp η)` for `η.degree < d + 1`.
    have hphi_succ : ∀ η : Fin N →₀ ℕ, η.degree < d + 1 →
        phiPlus hN (barMono hN η) = barMono hN (phiComp hN η) := by
      intro η hηd
      by_cases hlt : η.degree < d
      · exact ih_phi η hlt
      · have heq : η.degree = d := by omega
        by_cases hη0 : η = 0
        · subst hη0; exact phiPlus_barMono_zero hN
        · have hdpos : 0 < d := by rw [← heq]; exact degree_pos_of_ne_zero hη0
          rw [barMono_of_ne_zero hN hη0, barMono_of_ne_zero hN (phiComp_ne_zero hN η),
            map_add, phiPlus_mul, omegaTilde_critWt hN hη0,
            ih_phi (delCrit hN η) (by rw [delCrit_degree hN hη0, heq]; omega),
            delCrit_phiComp hN hη0, phiPlus_mul]
          have homC : omegaTilde hN (C rParam) = C rParam := by simp [omegaTilde]
          rw [homC, map_sum, glissades_phiComp hN hη0,
            Finset.sum_image (fun a _ b _ h => phiComp_injective hN h)]
          congr 2
          refine Finset.sum_congr rfl fun γ hγ => ?_
          exact ih_phi γ (by rw [degree_of_mem_glissades hN hγ, heq]; omega)
    -- Step 2: `sigmaPlus hi (barMono η) = barMono (swapComp hi η)` for `η.degree = d + 1` and
    -- `η i ≠ η (i + 1)`.
    have hsig_gt : ∀ (η : Fin N →₀ ℕ), η.degree = d + 1 →
        ∀ (i : Fin N) (hi : i.val + 1 < N), η ⟨i.val + 1, hi⟩ < η i →
        sigmaPlus hi (barMono hN η) = barMono hN (swapComp hi η) := by
      intro η hηd i hi hgt
      let i' : Fin N := ⟨i.val + 1, hi⟩
      have hη0 : η ≠ 0 := by intro h0; subst h0; simp at hηd
      have hsη0 : swapComp hi η ≠ 0 := by
        intro h0
        have := swapComp_degree hi η
        rw [h0, map_zero] at this; omega
      rw [barMono_of_ne_zero hN hη0, barMono_of_ne_zero hN hsη0,
        map_add, sigmaPlus_mul]
      have hih_del : sigmaPlus hi (barMono hN (delCrit hN η)) =
          barMono hN (delCrit hN (swapComp hi η)) := by
        rw [(ih_le (delCrit hN η) (by rw [delCrit_degree hN hη0, hηd]; omega)).2 i hi,
          delCrit_swapComp hN hi hgt]
      rw [hih_del]
      have hsig_C : sigmaPlus hi (C rParam * ∑ γ ∈ glissades hN η, barMono hN γ) =
          C rParam * ∑ δ ∈ (glissades hN η).image (swapComp hi), barMono hN δ := by
        rw [sigmaPlus_mul, demazure_C, mul_zero, zero_mul, add_zero,
          swapPoly, MvPolynomial.rename_C, map_sum,
          Finset.sum_image (fun a _ b _ h => by
            have := congrArg (swapComp hi) h
            rwa [swapComp_involutive, swapComp_involutive] at this)]
        congr 1
        refine Finset.sum_congr rfl fun γ hγ => ?_
        exact (ih_le γ (by rw [degree_of_mem_glissades hN hγ, hηd]; omega)).2 i hi
      rw [hsig_C, glissades_swapComp hN hi hgt]
      have hki' : critRow hN η ≠ i' := by
        rintro h
        have := le_critVal η i
        rw [← critRow_spec hN η, h] at this; dsimp [i'] at this; omega
      -- The three cases in the proof of NSS Lemma 4.16.
      by_cases hki : critRow hN η = i
      · have hdem_wt : demazure hi (critWt hN η) = -1 := by
          rw [critWt, hki, map_add, map_add, demazure_X_left, demazure_C, demazure_C]
          ring
        have hgt_m : η i' < critVal η := by rw [← critRow_spec hN η, hki]; exact hgt
        by_cases hgap : η i' + 1 < critVal η
        · -- Case `k = i` and `η i' + 1 < m`. The two exceptional terms cancel.
          rw [ite_eq_left ⟨hki, hgap⟩,
            Finset.sum_insert (delCrit_notMem_glissades_swapComp hN hi hgt hki hgap)]
          have hwt_eq : swapPoly hi (critWt hN η) = critWt hN (swapComp hi η) := by
            rw [critWt, critWt, map_add, map_add, swapPoly, MvPolynomial.rename_X,
              MvPolynomial.rename_C, MvPolynomial.rename_C, critRow_swapComp hN hi hgt,
              critVal_swapComp hN hi hgt, critLeg_swapComp hN hi hgt,
              ite_eq_right (fun h => by dsimp [i'] at hgap; omega)]
          rw [hwt_eq, hdem_wt]
          ring
        · -- Case `k = i` and `η i' + 1 = m`.
          have hgap_eq : η i' + 1 = critVal η := by omega
          rw [ite_eq_right (fun h => hgap h.2)]
          have hcl_eq : critLeg hN (swapComp hi η) = critLeg hN η + 1 := by
            rw [critLeg_swapComp hN hi hgt, ite_eq_left ⟨hki, hgap_eq⟩]
          have hcl_lt : critLeg hN η + 1 ≤ N - 1 := by
            rw [← hcl_eq]; exact critLeg_le hN (swapComp hi η)
          have hwt_eq : swapPoly hi (critWt hN η) = critWt hN (swapComp hi η) + C rParam := by
            rw [critWt, critWt, map_add, map_add, swapPoly, MvPolynomial.rename_X,
              MvPolynomial.rename_C, MvPolynomial.rename_C, critRow_swapComp hN hi hgt,
              critVal_swapComp hN hi hgt, hcl_eq]
            have hsub : (N - 1 - critLeg hN η : ℕ) = (N - 1 - (critLeg hN η + 1) : ℕ) + 1 := by omega
            rw [hsub, Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add]
            ring
          -- Here `delCrit (s_i η) = delCrit η`, since both have value `m - 1` at `i` and `i'`.
          have hdel_eq : delCrit hN (swapComp hi η) = delCrit hN η := by
            rw [delCrit_swapComp hN hi hgt]
            ext a
            rw [swapComp_apply, delCrit_apply, delCrit_apply, hki]
            have hηi : η i = critVal η := by rw [← hki, critRow_spec]
            have hii' : i ≠ i' := fun h => by have hv := congrArg Fin.val h; dsimp [i'] at hv; omega
            by_cases hai : a = i
            · rw [hai, Equiv.swap_apply_left, ite_eq_right (Ne.symm hii'), ite_eq_left rfl]
              dsimp [i'] at hgap_eq; omega
            · by_cases hai' : a = i'
              · rw [hai', Equiv.swap_apply_right, ite_eq_left rfl, ite_eq_right (Ne.symm hii')]
                dsimp [i'] at hgap_eq; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hai hai', ite_eq_right hai]
          rw [hwt_eq, hdem_wt, hdel_eq]
          ring
      · -- Case `k ∉ {i, i'}`.
        rw [ite_eq_right (fun h => hki h.1)]
        have hdem_wt : demazure hi (critWt hN η) = 0 := by
          rw [critWt, map_add, map_add, demazure_X_of_ne hi hki hki', demazure_C, demazure_C]
          ring
        have hwt_eq : swapPoly hi (critWt hN η) = critWt hN (swapComp hi η) := by
          rw [critWt, critWt, map_add, map_add, swapPoly, MvPolynomial.rename_X,
            MvPolynomial.rename_C, MvPolynomial.rename_C, critRow_swapComp hN hi hgt,
            critVal_swapComp hN hi hgt, critLeg_swapComp hN hi hgt,
            ite_eq_right (fun h => hki h.1)]
        rw [hwt_eq, hdem_wt]
        ring
    have hsig_ne : ∀ (η : Fin N →₀ ℕ), η.degree = d + 1 →
        ∀ (i : Fin N) (hi : i.val + 1 < N), η i ≠ η ⟨i.val + 1, hi⟩ →
        sigmaPlus hi (barMono hN η) = barMono hN (swapComp hi η) := by
      intro η hηd i hi hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgt' : swapComp hi η ⟨i.val + 1, hi⟩ < swapComp hi η i := by
          rw [swapComp_apply, swapComp_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact hlt
        have h1 := hsig_gt (swapComp hi η) (by rw [swapComp_degree]; exact hηd) i hi hgt'
        rw [swapComp_involutive] at h1
        rw [← h1, sigmaPlus_involutive]
      · exact hsig_gt η hηd i hi hgt
    -- Step 3: vanishing at `-barNode γ` for `|γ| < d + 1` and `η.degree = d + 1`, by induction on
    -- the distance `N - 1 - i` from a nonzero entry `η i` to the last coordinate.
    have hvan_aux : ∀ (m : ℕ) (η : Fin N →₀ ℕ), η.degree = d + 1 →
        (∃ i : Fin N, N - 1 - i.val ≤ m ∧ η i ≠ 0) →
        ∀ γ : Fin N →₀ ℕ, γ.degree < d + 1 →
          eval (fun j => -barNode γ j) (barMono hN η) = 0 := by
      intro m
      induction m with
      | zero =>
        intro η hηd ⟨i, hi, hηi⟩ γ hγ
        have hilast : i = ⟨N - 1, by omega⟩ := Fin.ext (by have := i.isLt; change i.val = N - 1; omega)
        rw [hilast] at hηi
        let θ : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin N =>
          if h : j.val = 0 then η ⟨N - 1, by omega⟩ - 1 else η ⟨j.val - 1, by omega⟩
        have hη_eq : η = phiComp hN θ := by
          ext j
          by_cases hj : j.val + 1 < N
          · rw [phiComp_apply_lt hN θ hj]
            change η j = if h : j.val + 1 = 0 then η ⟨N - 1, by omega⟩ - 1 else η ⟨(j.val + 1) - 1, by omega⟩
            rw [dite_eq_right (by omega)]
            rfl
          · have hjl : j = ⟨N - 1, by omega⟩ := Fin.ext (by have := j.isLt; change j.val = N - 1; omega)
            rw [hjl, phiComp_apply_last]
            change η ⟨N - 1, by omega⟩ =
              (if h : (0 : ℕ) = 0 then η ⟨N - 1, by omega⟩ - 1 else η ⟨0 - 1, by omega⟩) + 1
            rw [dite_eq_left rfl]; omega
        have hθ_deg : θ.degree = d := by
          have := phiComp_degree hN θ; rw [← hη_eq, hηd] at this; omega
        rw [hη_eq, ← hphi_succ θ (by omega)]
        exact eval_phiPlus_negBarNode_eq_zero hN
          (fun δ hδ => (ih_le θ (by omega)).1 δ (by omega)) hγ
      | succ m ih_m =>
        intro η hηd ⟨i, hi, hηi⟩ γ hγ
        by_cases hex : ∃ j : Fin N, N - 1 - j.val ≤ m ∧ η j ≠ 0
        · exact ih_m η hηd hex γ hγ
        · push Not at hex
          have hi_eq : N - 1 - i.val = m + 1 := by
            have : ¬ (N - 1 - i.val ≤ m) := fun hle => hηi (hex i hle)
            omega
          have hilt : i.val + 1 < N := by omega
          let i' : Fin N := ⟨i.val + 1, hilt⟩
          have hηi' : η i' = 0 := hex i' (by dsimp [i']; omega)
          have hne : η i ≠ η i' := by rw [hηi']; exact hηi
          let θ := swapComp hilt η
          have hθ_deg : θ.degree = d + 1 := by rw [swapComp_degree]; exact hηd
          have hθ_ne : θ i ≠ θ i' := by
            rw [swapComp_apply, swapComp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact Ne.symm hne
          have hbar_eq : barMono hN η = sigmaPlus hilt (barMono hN θ) := by
            rw [hsig_ne θ hθ_deg i hilt hθ_ne, swapComp_involutive]
          rw [hbar_eq]
          refine eval_sigmaPlus_negBarNode_eq_zero hilt (d := d + 1) ?_ hγ
          intro δ hδ
          refine ih_m θ hθ_deg ⟨i', by dsimp [i']; omega, ?_⟩ δ hδ
          rw [swapComp_apply, Equiv.swap_apply_right]
          exact hηi
    have hvan_eq : ∀ η : Fin N →₀ ℕ, η.degree = d + 1 →
        ∀ γ : Fin N →₀ ℕ, γ.degree < d + 1 →
          eval (fun j => -barNode γ j) (barMono hN η) = 0 := by
      intro η hηd
      have hη0 : η ≠ 0 := by intro h0; subst h0; simp at hηd
      obtain ⟨i, hi⟩ : ∃ i, η i ≠ 0 := by
        by_contra hall; push Not at hall; exact hη0 (Finsupp.ext hall)
      exact hvan_aux (N - 1 - i.val) η hηd ⟨i, le_rfl, hi⟩
    -- Step 4: `sigmaPlus hi (barMono η) = barMono (swapComp hi η)` for `η.degree = d + 1`. For
    -- `η i = η (i + 1)` we use the uniqueness theorem `eq_zero_of_eval_negBarNode`.
    have hsig_all : ∀ (η : Fin N →₀ ℕ), η.degree = d + 1 →
        ∀ (i : Fin N) (hi : i.val + 1 < N),
          sigmaPlus hi (barMono hN η) = barMono hN (swapComp hi η) := by
      intro η hηd i hi
      by_cases hne : η i ≠ η ⟨i.val + 1, hi⟩
      · exact hsig_ne η hηd i hi hne
      · push Not at hne
        have hsw_eq : swapComp hi η = η := by
          ext j
          rw [swapComp_apply]
          by_cases hji : j = i
          · subst hji; rw [Equiv.swap_apply_left]; exact hne.symm
          · by_cases hji' : j = ⟨i.val + 1, hi⟩
            · subst hji'; rw [Equiv.swap_apply_right]; exact hne
            · rw [Equiv.swap_apply_of_ne_of_ne hji hji']
        rw [hsw_eq]
        apply sub_eq_zero.mp
        refine eq_zero_of_eval_negBarNode d (sigmaPlus hi (barMono hN η) - barMono hN η) ?_ ?_
        · -- `totalDegree (sigmaPlus hi (barMono η) - barMono η) ≤ d`
          have htop := barMono_degree_and_top hN η
          rw [hηd] at htop
          have hsw_deg : (swapPoly hi (barMono hN η)).totalDegree ≤ d + 1 := by
            rw [swapPoly]
            refine (MvPolynomial.totalDegree_rename_le _ _).trans htop.1
          have hdem_deg : (C rParam * demazure hi (barMono hN η)).totalDegree ≤ d := by
            refine (totalDegree_mul _ _).trans ?_
            rw [totalDegree_C, zero_add]
            exact (totalDegree_demazure_lt hi htop.1).1
          have hdiff_le : (sigmaPlus hi (barMono hN η) - barMono hN η).totalDegree ≤ d + 1 := by
            rw [sigmaPlus_apply]
            refine (totalDegree_sub _ _).trans (max_le ?_ htop.1)
            exact (totalDegree_add _ _).trans (max_le hsw_deg (by omega))
          have hsw_top : homogeneousComponent (d + 1) (swapPoly hi (barMono hN η)) = monomial η 1 := by
            ext m
            have hcm : coeff m (swapPoly hi (barMono hN η)) = coeff (swapComp hi m) (barMono hN η) := by
              rw [swapPoly]
              have h := MvPolynomial.coeff_rename_mapDomain (R := K)
                (Equiv.swap i ⟨i.val + 1, hi⟩) (Equiv.swap i ⟨i.val + 1, hi⟩).injective
                (barMono hN η) (swapComp hi m)
              have heq : Finsupp.mapDomain (Equiv.swap i ⟨i.val + 1, hi⟩) (swapComp hi m) = m := by
                ext j
                rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply,
                  swapComp_apply, Equiv.symm_swap, Equiv.swap_apply_self]
              rwa [heq] at h
            rw [coeff_homogeneousComponent, hcm]
            have hc := congrArg (coeff (swapComp hi m)) htop.2
            rw [coeff_homogeneousComponent, swapComp_degree] at hc
            by_cases hmd : m.degree = d + 1
            · rw [ite_eq_left hmd] at hc ⊢
              rw [hc, coeff_monomial, coeff_monomial]
              have hiff : η = swapComp hi m ↔ η = m := by
                constructor
                · intro h; rw [← hsw_eq, h, swapComp_involutive]
                · intro h; rw [← h, hsw_eq]
              by_cases h : η = m
              · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
              · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
            · rw [ite_eq_right hmd, coeff_monomial, ite_eq_right]
              rintro rfl; exact hmd hηd
          have htop0 : homogeneousComponent (d + 1)
              (sigmaPlus hi (barMono hN η) - barMono hN η) = 0 := by
            rw [sigmaPlus_apply, map_sub, map_add, hsw_top, htop.2]
            have hd0 : homogeneousComponent (d + 1) (C rParam * demazure hi (barMono hN η)) = 0 := by
              ext m
              rw [coeff_homogeneousComponent, coeff_zero]
              split_ifs with hm
              · by_contra hne'
                have := (degree_le_totalDegree (mem_support_iff.mpr hne')).trans hdem_deg
                omega
              · rfl
            rw [hd0, add_zero, sub_self]
          rw [totalDegree]
          refine Finset.sup_le fun m hm => ?_
          have hle := (degree_le_totalDegree hm).trans hdiff_le
          have hne_d : m.degree ≠ d + 1 := by
            intro heq
            have hc := congrArg (coeff m) htop0
            rw [coeff_homogeneousComponent, ite_eq_left heq, coeff_zero] at hc
            exact (mem_support_iff.mp hm) hc
          change m.degree ≤ d
          omega
        · intro γ hγ
          rw [map_sub, hvan_eq η hηd γ (by omega),
            eval_sigmaPlus_negBarNode_eq_zero hi (hvan_eq η hηd) (by omega), sub_self]
    refine ⟨fun η hη => ?_, hphi_succ⟩
    by_cases hle : η.degree ≤ d
    · exact ih_le η hle
    · have heq : η.degree = d + 1 := by omega
      exact ⟨fun γ hγ => hvan_eq η heq γ (by omega), fun i hi => hsig_all η heq i hi⟩

/-! ## Symmetric polynomials and the theorem -/

/-- A polynomial fixed by every adjacent transposition of the variables is symmetric. -/
private theorem isSymmetric_of_swapPoly_eq {f : A N}
    (hswap : ∀ (i : Fin N) (hi : i.val + 1 < N), swapPoly hi f = f) :
    f.IsSymmetric := by
  have hadj : ∀ (a b : Fin N), MvPolynomial.rename (Equiv.swap a b) f = f := by
    have hlt : ∀ (k : ℕ) (a b : Fin N), a.val < b.val → b.val - a.val = k →
        MvPolynomial.rename (Equiv.swap a b) f = f := by
      intro k
      induction k with
      | zero => intro a b h1 h2; omega
      | succ k ih =>
        intro a b hab hdiff
        by_cases hk : k = 0
        · subst hk
          have ha : a.val + 1 < N := by have := b.isLt; omega
          have hb : b = ⟨a.val + 1, ha⟩ := Fin.ext (by dsimp; omega)
          subst hb
          exact hswap a ha
        · have ha : a.val + 1 < N := by have := b.isLt; omega
          let c : Fin N := ⟨a.val + 1, ha⟩
          have hcb : c.val < b.val := by dsimp [c]; omega
          have hcb_diff : b.val - c.val = k := by dsimp [c]; omega
          have h_ac : MvPolynomial.rename (Equiv.swap a c) f = f := hswap a ha
          have h_cb : MvPolynomial.rename (Equiv.swap c b) f = f := ih c b hcb hcb_diff
          have hcomp : Equiv.swap a b =
              (Equiv.swap a c).trans ((Equiv.swap c b).trans (Equiv.swap a c)) := by
            ext x
            simp only [Equiv.trans_apply]
            have hac : a ≠ c := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
            have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; dsimp [c] at this; omega
            have hab' : a ≠ b := ne_of_lt hab
            by_cases hxa : x = a
            · subst hxa
              rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne (Ne.symm hab') hbc]
            · by_cases hxb : x = b
              · subst hxb
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hab') hbc,
                  Equiv.swap_apply_right, Equiv.swap_apply_right]
              · by_cases hxc : x = c
                · subst hxc
                  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
                    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac hab',
                    Equiv.swap_apply_left]
                · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                    Equiv.swap_apply_of_ne_of_ne hxa hxc,
                    Equiv.swap_apply_of_ne_of_ne hxc hxb,
                    Equiv.swap_apply_of_ne_of_ne hxa hxc]
          have hren : MvPolynomial.rename (Equiv.swap a b) f =
              MvPolynomial.rename (Equiv.swap a c)
                (MvPolynomial.rename (Equiv.swap c b) (MvPolynomial.rename (Equiv.swap a c) f)) := by
            rw [hcomp, Equiv.coe_trans, Equiv.coe_trans,
              MvPolynomial.rename_rename, MvPolynomial.rename_rename]
          rw [hren, h_ac, h_cb, h_ac]
    intro a b
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact hlt (b.val - a.val) a b h rfl
    · have hab : a = b := Fin.ext h
      subst hab; simp
    · rw [Equiv.swap_comm]; exact hlt (a.val - b.val) b a h rfl
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul σ a b _ ih =>
    have hcomp : (Equiv.swap a b * σ : Equiv.Perm (Fin N)) = σ.trans (Equiv.swap a b) := rfl
    rw [hcomp]
    have hren : MvPolynomial.rename (σ.trans (Equiv.swap a b)) f =
        MvPolynomial.rename (Equiv.swap a b) (MvPolynomial.rename σ f) := by
      rw [Equiv.coe_trans, MvPolynomial.rename_rename]
    rw [hren, ih, hadj a b]

/-- Evaluation at a point is linear in scalars. -/
private theorem eval_smul_eq (v : Fin N → K) (c : K) (f : A N) :
    eval v (c • f) = c * eval v f := by
  rw [smul_eq_C_mul, map_mul, eval_C]

/-- The weight of an exponent vector with all weights equal to one is its degree. -/
private theorem weight_one_eq_degree (m : Fin N →₀ ℕ) :
    Finsupp.weight (1 : Fin N → ℕ) m = m.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply]
  simp [Finsupp.sum]

/-- The value of `S f` at `v` is the value of `f` at `-v`. -/
private theorem signChange_eval (v : Fin N → K) (f : A N) :
    eval v (signChange N f) = eval (fun i => -v i) f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | monomial m c =>
    rw [signChange_monomial, eval_smul_eq, eval_monomial, eval_monomial]
    have hprod : ∏ i : Fin N, (-v i) ^ m i = (-1 : K) ^ m.degree * ∏ i : Fin N, v i ^ m i := by
      rw [degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow, neg_one_mul]
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Finsupp.prod_fintype _ _ (fun _ => by simp),
      hprod]
    ring

/-- The sign change `S` is an involution. -/
private theorem signChange_involutive (f : A N) :
    signChange N (signChange N f) = f := by
  ext m
  rw [coeff_signChange, coeff_signChange, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- On a homogeneous polynomial of degree `d` the sign change `S` is multiplication by `(-1)^d`. -/
private theorem signChange_isHomogeneous {d : ℕ} {f : A N} (hf : f.IsHomogeneous d) :
    signChange N f = (-1 : K) ^ d • f := by
  ext m
  rw [coeff_signChange, coeff_smul, smul_eq_mul]
  by_cases hmd : m.degree = d
  · rw [hmd]
  · have h0 : coeff m f = 0 := by
      by_contra hne
      have hw := hf hne
      rw [weight_one_eq_degree] at hw
      exact hmd hw
    rw [h0, mul_zero, mul_zero]

/-- The sign change `S` preserves symmetric polynomials. -/
private theorem signChange_isSymmetric {f : A N} (hf : f.IsSymmetric) :
    (signChange N f).IsSymmetric := by
  intro σ
  ext m
  have h1 : coeff m (MvPolynomial.rename σ (signChange N f)) =
      coeff (m.equivMapDomain σ.symm) (signChange N f) := by
    have := MvPolynomial.coeff_rename_mapDomain (R := K) σ σ.injective (signChange N f)
      (m.equivMapDomain σ.symm)
    have heq : Finsupp.mapDomain σ (m.equivMapDomain σ.symm) = m := by
      ext j
      rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply,
        Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rwa [heq] at this
  have h2 : coeff m (MvPolynomial.rename σ f) = coeff (m.equivMapDomain σ.symm) f := by
    have := MvPolynomial.coeff_rename_mapDomain (R := K) σ σ.injective f (m.equivMapDomain σ.symm)
    have heq : Finsupp.mapDomain σ (m.equivMapDomain σ.symm) = m := by
      ext j
      rw [← Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_apply,
        Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rwa [heq] at this
  have hdeg : (m.equivMapDomain σ.symm).degree = m.degree := by
    rw [degree_eq_sum, degree_eq_sum]
    simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    exact Equiv.sum_comp σ m
  rw [h1, coeff_signChange, coeff_signChange, hdeg, ← h2, hf σ]

/-- The sign change `S` does not increase the degree. -/
private theorem signChange_totalDegree_le (f : A N) :
    (signChange N f).totalDegree ≤ f.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun m hm => ?_
  rw [mem_support_iff, coeff_signChange] at hm
  have hcm : coeff m f ≠ 0 := fun h => hm (by rw [h, mul_zero])
  exact le_totalDegree (mem_support_iff.mpr hcm)

/-- The part of degree `d` of `S f` is `(-1)^d` times the part of degree `d` of `f`. -/
private theorem homogeneousComponent_signChange (d : ℕ) (f : A N) :
    homogeneousComponent d (signChange N f) = (-1 : K) ^ d • homogeneousComponent d f := by
  ext m
  rw [coeff_homogeneousComponent, coeff_signChange, coeff_smul, smul_eq_mul,
    coeff_homogeneousComponent]
  split_ifs with h
  · rw [h]
  · simp

/-- The dehomogenization operator `Ξ`, the linear operator that sends `x^m` to `barMono m`. -/
private def barOp (hN : 0 < N) : A N →ₗ[K] A N :=
  (basisMonomials (Fin N) K).constr K (barMono hN)

/-- The operator `Ξ` sends `x^m` to the bar monomial of `m`. -/
private theorem barOp_monomial_one (hN : 0 < N) (m : Fin N →₀ ℕ) :
    barOp hN (monomial m 1) = barMono hN m :=
  Module.Basis.constr_basis (basisMonomials (Fin N) K) K (barMono hN) m

/-- The operator `Ξ` satisfies `Ξ(sᵢ f) = σᵢ⁺(Ξ f)` (NSS (3.4)). -/
private theorem barOp_swapPoly (hN : 0 < N) {i : Fin N} (hi : i.val + 1 < N) (f : A N) :
    barOp hN (swapPoly hi f) = sigmaPlus hi (barOp hN f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | monomial m c =>
    have hmc : monomial m c = c • monomial m (1 : K) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [hmc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [swapPoly_monomial, barOp_monomial_one, barOp_monomial_one]
    exact ((barMono_intertwine_and_vanish hN m.degree).1 m le_rfl).2 i hi |>.symm

/-- The operator `Ξ` preserves symmetric polynomials (NSS Theorem 3.9). -/
private theorem barOp_isSymmetric (hN : 0 < N) {f : A N} (hf : f.IsSymmetric) :
    (barOp hN f).IsSymmetric := by
  refine isSymmetric_of_swapPoly_eq fun i hi => ?_
  refine swapPoly_eq_self_of_sigmaPlus_eq_self hi ?_
  rw [← barOp_swapPoly hN hi f]
  have hsw : swapPoly hi f = f := hf (Equiv.swap i ⟨i.val + 1, hi⟩)
  rw [hsw]

/-- Let `f` be homogeneous of degree `d`. Then `Ξ f` has degree at most `d`, its part of degree `d`
is `f`, and it vanishes at `-barNode γ` for every `γ` with `|γ| < d` (NSS Theorem 3.8). -/
private theorem barOp_homogeneous_props (hN : 0 < N) {d : ℕ} {f : A N} (hf : f.IsHomogeneous d) :
    (barOp hN f).totalDegree ≤ d ∧
    homogeneousComponent d (barOp hN f) = f ∧
    ∀ γ : Fin N →₀ ℕ, γ.degree < d → eval (fun i => -barNode γ i) (barOp hN f) = 0 := by
  have heq : f = ∑ m ∈ f.support, coeff m f • monomial m (1 : K) := by
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_smul, smul_eq_mul, mul_one]
  have hdeg_m : ∀ m ∈ f.support, m.degree = d := fun m hm => by
    rw [← weight_one_eq_degree]; exact hf (mem_support_iff.mp hm)
  rw [heq, map_sum]
  refine ⟨?_, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun m hm => ?_
    rw [map_smul, barOp_monomial_one]
    refine (totalDegree_smul_le _ _).trans ?_
    rw [← hdeg_m m hm]
    exact (barMono_degree_and_top hN m).1
  · rw [map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_smul, map_smul, barOp_monomial_one, ← hdeg_m m hm, (barMono_degree_and_top hN m).2]
  · intro γ hγ
    rw [map_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [map_smul, eval_smul_eq, barOp_monomial_one]
    have h0 := ((barMono_intertwine_and_vanish hN d).1 m (le_of_eq (hdeg_m m hm))).1 γ
      (by rw [hdeg_m m hm]; exact hγ)
    rw [h0, mul_zero]

end FixedN

/-- **The bar monomial theorem of Naqvi, Sahi and Sergel.** The operator `Ξ = barOp` satisfies
`BarMonomialTheorem`: its values on monomials have coefficients in `ℕ[r]`, and for symmetric
homogeneous `f` the polynomial `S Ξ S f` is characterized by symmetry, its top part `f` and
vanishing at the nodes `node N κ` with `|κ| < deg f`. The proof has no admitted result. -/
theorem barMonomialTheorem_holds : BarMonomialTheorem := by
  intro N hN
  refine ⟨barOp hN, ?_, ?_⟩
  · intro m k
    rw [barOp_monomial_one]
    exact barMono_isNatPolyR hN m k
  · intro d f g hfsym hfhom hgsym hgdeg hgtop hgvan
    let h := signChange N (barOp hN (signChange N f))
    have h_eq : h = (-1 : K) ^ d • signChange N (barOp hN f) := by
      dsimp only [h]
      rw [signChange_isHomogeneous hfhom, map_smul, map_smul]
    obtain ⟨hdeg_op, htop_op, hvan_op⟩ := barOp_homogeneous_props hN hfhom
    have hsym : h.IsSymmetric := by
      rw [h_eq]
      exact (signChange_isSymmetric (barOp_isSymmetric hN hfsym)).smul _
    have hdeg : h.totalDegree ≤ d := by
      rw [h_eq]
      exact (totalDegree_smul_le _ _).trans ((signChange_totalDegree_le _).trans hdeg_op)
    have htop : homogeneousComponent d h = f := by
      rw [h_eq, map_smul, homogeneousComponent_signChange, htop_op, smul_smul, ← pow_add,
        ← two_mul, pow_mul]
      norm_num
    have hvan : ∀ κ : YoungDiagram, κ.length ≤ N → κ.size < d → eval (node N κ) h = 0 := by
      intro κ hκlen hκsz
      rw [h_eq, eval_smul_eq, signChange_eval]
      have hnode : (fun i => -node N κ i) = fun i => -barNode (partComp N κ) i := by
        ext i; rw [barNode_partComp]
      rw [hnode, hvan_op (partComp N κ) (by rw [partComp_degree hκlen]; exact hκsz), mul_zero]
    -- It remains to show that `h - g = 0`.
    apply sub_eq_zero.mp
    set q := h - g
    have hq_sym : q.IsSymmetric := hsym.sub hgsym
    have hq_deg_le : q.totalDegree ≤ d := (totalDegree_sub _ _).trans (max_le hdeg hgdeg)
    have hq_top : homogeneousComponent d q = 0 := by
      rw [map_sub, htop, hgtop, sub_self]
    cases d with
    | zero =>
      ext m
      by_cases hm : m = 0
      · subst hm
        have hc := congrArg (coeff 0) hq_top
        rw [coeff_homogeneousComponent, ite_eq_left (by simp)] at hc
        exact hc
      · rw [coeff_zero]
        by_contra hne
        have hle := (degree_le_totalDegree (mem_support_iff.mpr hne)).trans hq_deg_le
        have hpos : 0 < m.degree := degree_pos_of_ne_zero hm
        omega
    | succ d' =>
      have hq_deg' : q.totalDegree ≤ d' := by
        rw [totalDegree]
        refine Finset.sup_le fun m hm => ?_
        have hle := (degree_le_totalDegree hm).trans hq_deg_le
        have hne : m.degree ≠ d' + 1 := by
          intro heq
          have hc := congrArg (coeff m) hq_top
          rw [coeff_homogeneousComponent, ite_eq_left heq, coeff_zero] at hc
          exact (mem_support_iff.mp hm) hc
        change m.degree ≤ d'
        omega
      have hsq_zero : signChange N q = 0 := by
        refine eq_zero_of_eval_negBarNode d' (signChange N q)
          ((signChange_totalDegree_le q).trans hq_deg') ?_
        intro γ hγ
        rw [signChange_eval]
        have hneg : (fun i => -(-barNode γ i)) = barNode γ := by ext i; ring
        rw [hneg]
        obtain ⟨κ, σ, hκlen, hκsz, hbar⟩ := barNode_perm_node γ
        have hev : eval (barNode γ) q = eval (node N κ) q := by
          have hcomp : barNode γ = (node N κ) ∘ σ := funext hbar
          rw [hcomp, ← MvPolynomial.eval_rename, hq_sym σ]
        rw [hev, show q = h - g from rfl, map_sub,
          hvan κ hκlen (by omega), hgvan κ hκlen (by omega), sub_self]
      rw [← signChange_involutive q, hsq_zero, map_zero]

end NSSProof
end ShiftedJack
