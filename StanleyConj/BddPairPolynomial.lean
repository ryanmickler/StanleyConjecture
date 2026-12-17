import StanleyConj.MacPairPolynomial
import StanleyConj.MacStanleyC1

/-!
# The normalized Macdonald coefficient and its Jack specialization

H. Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/abs/2404.03904v2), §5.1, equations
(35)–(36), p. 18, substitutes `q = 1 + αγ` and `t = 1 + γ` and divides each `J_ρ` by
`(1-t)^|ρ|`. Conjecture 3, p. 19, asks for nonnegative integer coefficients of the resulting
normalized Macdonald coefficient. Here we prove polynomiality over `ℚ` for all triples.

In matching degree `N` the ordinary pairing belongs to `ℚ[α][γ]` after substitution. The Jack
limit makes its first `2N` coefficients in `γ` vanish. Dividing by `γ^(2N)` gives the required
polynomial with the Jack pairing as constant term. The integral coefficient extraction used
later in `JackIntegrality` follows I. G. Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
§10, Example 2(a), p. 384.
-/

noncomputable section

open MvPolynomial SymFun

namespace JackLimit

local notation "B" => Polynomial (Polynomial ℚ)

/-- Expand the ordinary parameters at `(1,1)` with slope `α`, keeping `γ` as
the outer polynomial variable so its powers can be divided out. -/
private def expandBdd : MacZero.Pol →+* B :=
  eval₂Hom (algebraMap ℚ B)
    ![1 + Polynomial.C Polynomial.X * Polynomial.X, 1 + Polynomial.X]

/-- Embed a polynomial in `γ` with coefficients in `ℚ[α]` into the Laurent
series field by sending `α` to the Jack parameter and `γ` to `ε`. -/
private def bddSeries : B →+* L :=
  (HahnSeries.ofPowerSeries ℤ K).comp (Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom (algebraMap (Polynomial ℚ) K)))

/-- The `n`th Laurent coefficient of a BDD polynomial is the image of its
`n`th polynomial coefficient under `ℚ[α] ↪ ℚ(α)`. -/
private theorem bddSeries_coeff (p : B) (n : ℕ) :
    (bddSeries p).coeff n = algebraMap (Polynomial ℚ) K (p.coeff n) := by
  change (((p.map _ : Polynomial K) : PowerSeries K) : L).coeff n = _
  rw [LaurentSeries.coeff_coe_powerSeries, Polynomial.coeff_coe, Polynomial.coeff_map]

/-- The series expansion of the Macdonald coefficient uses the same substitution
as the Jack limit. -/
private theorem bddSeries_expand : bddSeries.comp expandBdd = specPoly := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_rat ((bddSeries.comp expandBdd).comp C) (specPoly.comp C)) r
  · intro i
    fin_cases i <;> simp [expandBdd, bddSeries, specPoly, Polynomial.coeToPowerSeries.ringHom_apply,
      HahnSeries.ofPowerSeries_X, HahnSeries.ofPowerSeries_C, alphaL, eps]

/-- Read a polynomial in `ℚ[α][γ]` in the two-variable ring used to state
Ben Dali–D'Adderio's Conjecture 3, with `α` in slot zero and `γ` in slot one. -/
private def bddBivariate : B →+* MacZero.Pol :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 0)) (X 1)

/-- Setting the second variable to zero extracts the constant coefficient
in `γ`, retaining its full dependence on `α`. -/
private theorem bddBivariate_at_zero :
    (aeval ![Polynomial.X, (0 : Polynomial ℚ)]).toRingHom.comp bddBivariate =
      Polynomial.constantCoeff := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · simp [bddBivariate]
  · simp [bddBivariate]

/-- The BDD coordinates in `ℚ(q,t)` specialize to `α` and `ε` under the
Jack-limit embedding. -/
private theorem iota_bddBivariate :
    (ι.comp (aeval ![bddAlpha, bddGamma]).toRingHom).comp bddBivariate = bddSeries := by
  have hα : ι bddAlpha = alphaL := by
    rw [bddAlpha, map_div₀, map_sub, map_sub, map_one, ι_macQ, ι_macT]
    apply (div_eq_iff (by simpa using eps_ne_zero : (1 : L) - (1 + eps) ≠ 0)).mpr
    ring
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext_rat _ _
    · simp [bddBivariate, bddSeries, Polynomial.coeToPowerSeries.ringHom_apply, hα,
        HahnSeries.ofPowerSeries_C, alphaL]
  · simp [bddBivariate, bddSeries, Polynomial.coeToPowerSeries.ringHom_apply, bddGamma, ι_macT,
      HahnSeries.ofPowerSeries_X, eps]

/-- If the Jack expansion of an ordinary polynomial is `ε^n y` with `y`
regular, `y` is itself a polynomial in `α, ε`. Injectivity of `ℚ[α] ↪ ℚ(α)`
turns the vanishing Laurent coefficients into divisibility in `ℚ[α][γ]`. -/
private theorem exists_bddSeries_of_limit (p : MacZero.Pol) (n : ℕ) {y : L}
    (hy : IsInt y) (h : specPoly p = eps ^ n * y) : ∃ f : B, bddSeries f = y := by
  have he : bddSeries (expandBdd p) = eps ^ n * y :=
    (RingHom.congr_fun bddSeries_expand p).trans h
  have hd : Polynomial.X ^ n ∣ expandBdd p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    apply RatFunc.algebraMap_injective ℚ
    rw [map_zero, ← bddSeries_coeff, he, eps, HahnSeries.single_pow, HahnSeries.coeff_single_mul]
    simpa using hy ((d : ℤ) - n) (by omega)
  obtain ⟨f, hf⟩ := hd
  refine ⟨f, mul_left_cancel₀ (pow_ne_zero n eps_ne_zero) ?_⟩
  simpa [hf, bddSeries, Polynomial.coeToPowerSeries.ringHom_apply, HahnSeries.ofPowerSeries_X, eps]
    using he

/-- Substitution of `q = 1 + αγ` and `t = 1 + γ` over the integers. The
coefficient of each power of `γ` is an integer polynomial in `α`. -/
private def expandBddInt : MvPolynomial (Fin 2) ℤ →+* Polynomial (Polynomial ℤ) :=
  eval₂Hom (Int.castRingHom _) ![1 + Polynomial.C Polynomial.X * Polynomial.X, 1 + Polynomial.X]

/-- Suppose an integer polynomial in `q,t` expands as `ε^n y` with `y` regular. Its
coefficient of `γ^n` after substituting `q = 1 + αγ`, `t = 1 + γ` is an integer polynomial in
`α` representing the residue of `y`. This is a formal series version of Macdonald VI §10,
Example 2(a), p. 384, with `γ = t - 1`. -/
theorem integral_polynomial_of_scaled_limit (p : MvPolynomial (Fin 2) ℤ) (n : ℕ) (y : L)
    (h : specPoly (MvPolynomial.map (Int.castRingHom ℚ) p) = eps ^ n * y) :
    ∃ f : Polynomial ℤ, Polynomial.aeval jackAlpha f = res y := by
  let liftZ := Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have he : expandBdd.comp (MvPolynomial.map (Int.castRingHom ℚ)) = liftZ.comp expandBddInt := by
    apply MvPolynomial.ringHom_ext
    · intro z
      rw [← MvPolynomial.algebraMap_eq, eq_intCast, map_intCast, map_intCast]
    · intro i
      fin_cases i <;> simp [liftZ, expandBdd, expandBddInt]
  have hα : (Polynomial.aeval (R := ℤ) jackAlpha).toRingHom =
      (algebraMap (Polynomial ℚ) K).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    apply Polynomial.ringHom_ext'
    · exact RingHom.ext_int _ _
    · simp [jackAlpha, RatFunc.algebraMap_X]
  refine ⟨(expandBddInt p).coeff n, ?_⟩
  have hcoeff := bddSeries_coeff (liftZ (expandBddInt p)) n
  rw [← show expandBdd (MvPolynomial.map (Int.castRingHom ℚ) p) = liftZ (expandBddInt p) from
    RingHom.congr_fun he p, show bddSeries (expandBdd _) = _ from RingHom.congr_fun bddSeries_expand _,
    h, eps, HahnSeries.single_pow, HahnSeries.coeff_single_mul] at hcoeff
  rw [show expandBdd (MvPolynomial.map (Int.castRingHom ℚ) p) = liftZ (expandBddInt p) from
    RingHom.congr_fun he p] at hcoeff
  change (Polynomial.aeval (R := ℤ) jackAlpha).toRingHom _ = _
  rw [hα]
  simpa [res, liftZ] using hcoeff.symm

end JackLimit

namespace SymFun

/-- Dividing each integral form by `(1-t)^|ρ|` divides the whole Macdonald coefficient by
`(1-t)^(|μ|+|ν|+|λ|)`, by bilinearity. This holds for every family. -/
theorem bddPair_eq_macPair_div {F : Type*} [Field F] (q t : F) (P : YoungDiagram → SymFun F)
    (μ ν lam : YoungDiagram) : bddPair q t P μ ν lam =
      macPair q t P μ ν lam / (1 - t) ^ (μ.size + ν.size + lam.size) := by
  unfold bddPair bddJ macPair
  rw [smul_mul_smul_comm, macForm_smul_left, macForm_smul_right, pow_add, pow_add]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

open JackLimit

/-- For every triple and any monic Macdonald and Jack families, the normalized Macdonald coefficient
has a representative `f ∈ ℚ[α,γ]` with `f(α,0) = ⟨J_μ J_ν, J_λ⟩_α`. When `N = |μ|+|ν| = |λ|`,
the Jack limit gives divisibility of `G(1+αγ,1+γ)` by `γ^(2N)` and identifies the constant
term of the quotient. Mismatched sizes give zero. The coefficient signs are a separate claim.

H. Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=18), (35)–(36), p. 18. -/
theorem bddPair_polynomial_with_jack_specialization
    {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {P : YoungDiagram → SymFun K} (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram) :
    ∃ f : MvPolynomial (Fin 2) ℚ,
      aeval ![bddAlpha, bddGamma] f = bddPair macQ macT Q μ ν lam ∧
      algebraMap (Polynomial ℚ) K (aeval ![Polynomial.X, (0 : Polynomial ℚ)] f) =
        jackPair jackAlpha P μ ν lam := by
  by_cases hs : μ.size + ν.size = lam.size
  case neg =>
    have hJ (ρ : YoungDiagram) : IsHomogeneous (jackJ jackAlpha P ρ) ρ.size :=
      isHomogeneous_smul (IsOrthoTriangular.homogeneous hP ρ) _
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero, bddPair_eq_macPair_div, macPair_eq_zero_of_size_ne hQ hs, zero_div]
    · rw [map_zero, map_zero]
      exact (diagForm_eq_zero_of_isHomogeneous _ (IsWeightedHomogeneous.mul (hJ μ) (hJ ν))
        (hJ lam) hs).symm
  obtain ⟨p, hp⟩ := macPair_is_polynomial hQ μ ν lam
  obtain ⟨y, hy, hr, he⟩ := macPair_limit hQ hP hs
  obtain ⟨f, hf⟩ := exists_bddSeries_of_limit p (2 * lam.size) hy
    (by rwa [← ι_algebraMap, hp])
  refine ⟨bddBivariate f, ι.injective ?_, ?_⟩
  · rw [show ι (aeval ![bddAlpha, bddGamma] (bddBivariate f)) = bddSeries f from
      RingHom.congr_fun iota_bddBivariate f, hf, bddPair_eq_macPair_div, map_div₀, he, map_pow,
      map_sub, map_one, ι_macT, hs, ← two_mul, show (1 : L) - (1 + eps) = -eps by ring,
      (even_two_mul lam.size).neg_pow eps]
    field_simp [eps_ne_zero]
  · rw [show aeval ![Polynomial.X, (0 : Polynomial ℚ)] (bddBivariate f) = f.coeff 0 from
      RingHom.congr_fun bddBivariate_at_zero f]
    simpa only [← hr, ← hf, res, Nat.cast_zero] using (bddSeries_coeff f 0).symm

/-- For every Macdonald family and every triple of partitions the normalized Macdonald coefficient belongs
to `ℚ[α,γ]`, with `α = (1-q)/(1-t)` and `γ = t-1`. This proves rational polynomiality in H.
Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/abs/2404.03904v2), Conjecture 3, p. 19.
Conjecture 3 asks for nonnegative integer coefficients. -/
theorem bddPair_is_polynomial {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    (μ ν lam : YoungDiagram) : ∃ f : MvPolynomial (Fin 2) ℚ,
      aeval ![bddAlpha, bddGamma] f = bddPair macQ macT Q μ ν lam := by
  obtain ⟨f, hf, -⟩ := bddPair_polynomial_with_jack_specialization hQ (isJackP_limit hQ) μ ν lam
  exact ⟨f, hf⟩

/-- For every Jack family and every partition triple the integral Jack pairing lies in `ℚ[α]`.
It is the constant coefficient in `γ` of the normalized Macdonald coefficient. The stronger
integrality result `jackPair_integral` is proved separately in `JackIntegrality`. -/
theorem jackPair_is_polynomial {P : YoungDiagram → SymFun K} (hP : IsJackP jackAlpha P)
    (μ ν lam : YoungDiagram) :
    ∃ f : Polynomial ℚ, algebraMap _ K f = jackPair jackAlpha P μ ν lam := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  obtain ⟨f, -, hf⟩ := bddPair_polynomial_with_jack_specialization hQ hP μ ν lam
  exact ⟨_, hf⟩

end SymFun
