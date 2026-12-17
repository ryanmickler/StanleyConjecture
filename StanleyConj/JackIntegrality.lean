import StanleyConj.JackTableau
import StanleyConj.MacPairIntegral
import StanleyConj.BddPairPolynomial

/-!
# Integral coefficients of Jack symmetric functions and their pairings

There are two routes to integrality. Knop–Sahi's tableau formula gives nonnegative integer
coefficients in the augmented monomial basis. I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI,
Remark (10.33), p. 382, explains how this implies integrality of the pairing via power sums.

Independently, we prove Lapointe–Vinet's ordinary monomial integrality and `jackPair_integral`
by specializing integer Macdonald polynomials as in VI §10, Example 2(c,d), p. 384. These
proofs require neither a Rodrigues identity nor the tableau formula.
-/

noncomputable section

namespace SymFun

open MvPolynomial

local notation "K" => RatFunc ℚ
/-- The subring of `ℚ(α)` obtained by evaluating integer polynomials at `α`. -/
private abbrev Zα : Subring K := (Polynomial.aeval (R := ℤ) jackAlpha).toRingHom.range

variable {P : YoungDiagram → SymFun K}

/-- For every Jack family and `|λ| = |μ|`, the coefficient of `m_μ` in `J_λ` is `u_μ` times a
polynomial in `ℕ[α]`, where `u_μ` is the product of the factorials of the positive part
multiplicities.

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Theorem 1.1, p. 2. Theorem 5.1
expresses the coefficient as a sum of tableau weights. The free relabeling action from §1, p.
3, gives the factor `u_μ`. -/
theorem knop_sahi1996_thm_1_1_augmented_monomial (hP : IsJackP jackAlpha P)
    (lam μ : YoungDiagram) (hs : μ.size = lam.size) :
    ∃ f : Polynomial ℕ, monCoeff lam.size μ (jackJ jackAlpha P lam) =
      μ.rowMultiplicityFactorial * Polynomial.aeval jackAlpha f := by
  obtain ⟨f, hf⟩ := KnopSahi.sum_weight_eq_factor_mul lam μ
  refine ⟨f, ?_⟩
  rw [KnopSahi.knop_sahi1996_thm_5_1_tableau_coeff hP lam μ hs, hf, map_mul, map_natCast]

/-- For any Jack family and partitions `λ, μ` of equal size, the ordinary monomial coefficient
of `m_μ` in `J_λ` belongs to `ℤ[α]`.

L. Lapointe and L. Vinet, *A Rodrigues formula for the Jack polynomials and the
Macdonald-Stanley conjecture*, [arXiv:q-alg/9509002v1](https://arxiv.org/abs/q-alg/9509002v1),
Theorem 2, PDF p. 6, uses the Rodrigues formula. Our proof instead takes the Jack limit as in
Macdonald VI §10, Example 2(c), p. 384. We extract the coefficient of `γ^|λ|` after
substituting `q = 1 + αγ`, `t = 1 + γ` in the integral Macdonald coefficient, with sign
`(-1)^|λ|` from the normalization. -/
theorem lapointe_vinet1995_thm_2_monomial_integral (hP : IsJackP jackAlpha P)
    (lam μ : YoungDiagram) (hs : μ.size = lam.size) :
    ∃ f : Polynomial ℤ, Polynomial.aeval jackAlpha f = monCoeff lam.size μ (jackJ jackAlpha P lam) := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  obtain ⟨p, hp⟩ := macJ_monomial_integral hQ μ.size lam μ
  rw [hs] at hp
  obtain ⟨y, hy, hr, he⟩ := JackLimit.macC_limit lam
  obtain ⟨hc, hres⟩ := JackLimit.monCoeff_resSym (JackLimit.int_macP hQ lam) lam.size μ
  have hPQ := JackLimit.jackP_unique hP (JackLimit.isJackP_limit hQ)
  let z := y * JackLimit.ι (monCoeff lam.size μ (Q lam))
  have hz : JackLimit.res z = monCoeff lam.size μ (jackJ jackAlpha P lam) := by
    rw [jackJ, monCoeff_smul, hPQ]
    exact (JackLimit.res_mul hy hc).trans (by rw [hr, hres])
  have h : JackLimit.specPoly (MvPolynomial.map (Int.castRingHom ℚ) p) =
      (-JackLimit.eps) ^ lam.size * z := by
    rw [← JackLimit.ι_algebraMap, hp, macJ, monCoeff_smul, map_mul, he, mul_assoc]
  rw [← hz]
  rcases Nat.even_or_odd lam.size with hpar | hpar
  · apply JackLimit.integral_polynomial_of_scaled_limit p lam.size z
    rwa [hpar.neg_pow JackLimit.eps] at h
  · apply JackLimit.integral_polynomial_of_scaled_limit (-p) lam.size z
    rw [map_neg, map_neg, h, hpar.neg_pow JackLimit.eps, neg_mul, neg_neg]

/-- If `J` is homogeneous of degree `n` and its augmented-monomial coefficients in degree `n`
lie in `ℤ[α]`, all its power-sum coefficients lie in `ℤ[α]`. This is the lattice step in
Macdonald VI, Remark (10.33), p. 382. -/
private theorem powerSumCoeff_integral_of_augmented {n : ℕ} {J : SymFun K}
    (hJ : IsHomogeneous J n)
    (hcoeff : ∀ μ : YoungDiagram, μ.size = n → ∃ f : Polynomial ℤ,
      monCoeff n μ J = μ.rowMultiplicityFactorial * Polynomial.aeval jackAlpha f)
    (ρ : PowType) : coeff ρ J ∈ Zα := by
  classical
  rw [eq_sum_monomialSF hJ, coeff_sum]
  apply Zα.sum_mem
  intro μ hμ
  obtain ⟨hlen, hne⟩ := (Set.Finite.mem_toFinset (finite_monSupport n J)).mp hμ
  obtain ⟨f, hf⟩ := hcoeff μ (size_eq_of_monCoeff_ne_zero hJ hlen hne)
  obtain ⟨m, hm⟩ := macdonald1995_i_ex_6_10_augmented_monomial_integral μ
  rw [hf, mul_comm, ← smul_smul, ← hm, coeff_smul, smul_eq_mul, coeff_map]
  exact Zα.mul_mem ⟨f, rfl⟩ (intCast_mem Zα _)

/-- Every power-sum coefficient of the ordinary integral Jack function is in `ℤ[α]`.
Apply the augmented monomial assertion of Knop–Sahi, *A recursion and a combinatorial
formula for Jack polynomials*, [arXiv:q-alg/9610016v1](https://arxiv.org/pdf/q-alg/9610016v1#page=2),
Theorem 1.1, p. 2, then use Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
I §6, Example 10. This is the integral lattice needed in the shifted character formula. -/
theorem jackJ_powerSumCoeff_integral (hP : IsJackP jackAlpha P)
    (lam : YoungDiagram) (ρ : PowType) :
    ∃ f : Polynomial ℤ, Polynomial.aeval jackAlpha f = coeff ρ (jackJ jackAlpha P lam) := by
  refine powerSumCoeff_integral_of_augmented (J := jackJ jackAlpha P lam)
    (isHomogeneous_smul (hP.homogeneous lam) _) ?_ ρ
  intro μ hμ
  obtain ⟨f, hf⟩ := knop_sahi1996_thm_1_1_augmented_monomial hP lam μ hμ
  refine ⟨f.map (Nat.castRingHom ℤ), ?_⟩
  rw [hf, ← Polynomial.aeval_eq_aeval_map (by ext; simp)]

/-- For a Jack family, assume every `J_λ` has augmented-monomial coefficients in `ℤ[α]`. Then
`⟨J_μ J_ν, J_λ⟩_α` lies in `ℤ[α]` for every triple.

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI,
Remark (10.33), p. 382, deduces this implication from the integral power-sum lattice. The
product has integral power-sum coefficients and the scalar product has diagonal weights
`z_ρ α^ℓ(ρ)`. -/
theorem macdonald1995_vi_remark_10_33_jackPair_integral_of_augmented (hP : IsJackP jackAlpha P)
    (hcoeff : ∀ lam μ : YoungDiagram, μ.size = lam.size → ∃ f : Polynomial ℤ,
      monCoeff lam.size μ (jackJ jackAlpha P lam) =
        μ.rowMultiplicityFactorial * Polynomial.aeval jackAlpha f)
    (μ ν lam : YoungDiagram) :
    ∃ f : Polynomial ℤ, Polynomial.aeval jackAlpha f = jackPair jackAlpha P μ ν lam := by
  classical
  have hpower (σ : YoungDiagram) (ρ : PowType) : coeff ρ (jackJ jackAlpha P σ) ∈ Zα :=
    powerSumCoeff_integral_of_augmented (isHomogeneous_smul (hP.homogeneous σ) _) (hcoeff σ) ρ
  change jackPair jackAlpha P μ ν lam ∈ Zα
  unfold jackPair jackForm diagForm
  apply Zα.sum_mem
  intro ρ _
  have hprod : coeff ρ (jackJ jackAlpha P μ * jackJ jackAlpha P ν) ∈ Zα := by
    rw [coeff_mul]
    exact Zα.sum_mem fun ij _ => Zα.mul_mem (hpower μ ij.1) (hpower ν ij.2)
  have hα : jackAlpha ∈ Zα := ⟨Polynomial.X, Polynomial.aeval_X _⟩
  exact Zα.mul_mem (Zα.mul_mem hprod (hpower lam ρ))
    (Zα.mul_mem (natCast_mem Zα (PowType.zee ρ)) (Zα.pow_mem hα (PowType.length ρ)))

/-- For any Jack family and any partition triple, `⟨J_μ J_ν, J_λ⟩_α` belongs to `ℤ[α]`.

I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
§10, Example 2(d), p. 384, uses the Macdonald coefficient in matching degree. Here
`macPair_integral` supplies integrality directly. When `|μ| + |ν| = |λ|`, the Jack pairing is
the coefficient of `γ^(2|λ|)` after substituting `q = 1 + αγ`, `t = 1 + γ`. Otherwise it
vanishes by homogeneity. -/
theorem jackPair_integral (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram) :
    ∃ f : Polynomial ℤ, Polynomial.aeval jackAlpha f = jackPair jackAlpha P μ ν lam := by
  by_cases hs : μ.size + ν.size = lam.size
  · obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
    obtain ⟨p, hp⟩ := macPair_integral hQ μ ν lam
    obtain ⟨y, _, hr, he⟩ := JackLimit.macPair_limit hQ hP hs
    rw [← hr]
    exact JackLimit.integral_polynomial_of_scaled_limit p (2 * lam.size) y
      (by rwa [← JackLimit.ι_algebraMap, hp])
  · have hJ (ρ : YoungDiagram) : IsHomogeneous (jackJ jackAlpha P ρ) ρ.size :=
      isHomogeneous_smul (hP.homogeneous ρ) _
    exact ⟨0, (map_zero _).trans (diagForm_eq_zero_of_isHomogeneous _
      (MvPolynomial.IsWeightedHomogeneous.mul (hJ μ) (hJ ν)) (hJ lam) hs).symm⟩

end SymFun
