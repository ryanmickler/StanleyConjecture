import StanleyConj.GeoKPolyFinite
import StanleyConj.GeoKrullHilb
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Proofs of additivity and positivity of multidegrees

This file proves the forms of two theorems of Knutson and Miller [KM05, Theorems 1.7.1 and D] that
`GeoExternal.lean` states, for homogeneous ideals of `ℂ[σ]` under a positive grading
`w : σ → G →₀ ℤ`:

1. `codim_moment_and_positivity`: for every homogeneous proper ideal `I` of `ℂ[σ]`, there is
   `c : Finset σ → ℕ` supported on subsets of size `codim(I)` such that
   `mdeg w I = ∑_{T ⊆ σ} c(T) • ∏_{m ∈ T} lin (w m)`, and the lowest nonzero moment of `kPoly w I`
   occurs at degree `codim(I)`.
2. `additivity_multidegree`: for every homogeneous proper ideal `I` of `ℂ[σ]`, there are a finite
   set `s` of homogeneous minimal primes of `I` of dimension `krullDim I` and `m : Ideal → ℕ` such
   that `mdeg w I = ∑_{P ∈ s} m(P) • mdeg w P`.

## Proof outline

* **Monomial ideals** (`kMoment_monomial`): by Noetherian induction on a proper monomial ideal `M`.
  If `M` is a coordinate ideal `⟨X m : m ∈ T⟩`, then `kPoly w M = oneSubProdF T w` (via
  `kPoly_ker_graph`), its lowest nonzero moment is at degree `|T| = codim M` with value
  `(-1)^|T| |T|! ∏_{m ∈ T} lin (w m)`. Otherwise some variable `X x ∉ M` splits `M` into strictly
  larger proper monomial ideals `M₁ = M + (X x)` and `M₂ = (M : X x)`, with
  `krullDim M = max (krullDim M₁) (krullDim M₂)` and
  `kPoly w M γ = kPoly w M₁ γ + kPoly w M₂ (γ - w x)`. Let `χ` be a functional that is positive on
  the weights. Evaluating along `χ` shows that a sum of products `∏_{m ∈ T} lin (w m)` with
  coefficients in `ℕ`, not all zero, is nonzero. So the lowest nonzero moment of `M` is at degree
  `min (codim M₁) (codim M₂) = codim M`.
* **Reduction to the initial ideal** (`hilb_inIdeal_eq`): for any homogeneous ideal `I` and the
  monomial order `KrullAux.someMonomialOrder σ`, the initial ideal `inIdeal m I` has the same
  Hilbert function as `I`, hence the same `K`-polynomial, moments, multidegree, and Krull dimension
  (`krullDim_eq_of_hilb_eq`). This proves the positivity of Theorem D for quotients of `ℂ[σ]` and
  identifies the lowest nonzero moment degree of every homogeneous proper ideal `I` with `codim I`.
* **Additivity** (`additivity_multidegree`): by Noetherian induction on a homogeneous proper ideal
  `I`. If `I` is prime, take `s = {I}` and `m(I) = 1`. Otherwise choose `a, b ∉ I` with
  `a * b ∈ I`. A lexicographic order on the finitely many grading coordinates that occur in `a` and
  `b` gives homogeneous components `f` of `a` and `g` of `b`, neither in `I`, with `f * g ∈ I`.
  Then `I₁ = I + (f)` and `I₂ = (I : f)` are strictly larger proper homogeneous ideals with
  `krullDim I = max (krullDim I₁) (krullDim I₂)`. At degree `codim I` the shift does not change the
  moment of `I₂`. Every prime above `I₁` or `I₂` of dimension `krullDim I` is a minimal prime of `I`
  (`mem_minimalPrimes_of_krullDim_eq`).

**Sources.** A. Knutson, E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math. 161
(2005), 1245–1318, arXiv:math/0110058v3: Theorem 1.7.1 (p. 17) and Theorem D (p. 18). The
statements are theirs. Theorem 1.7.1 there is for finitely generated graded modules and computes the
multiplicities. Here the module is `ℂ[σ]/I` and some natural numbers are shown to exist.
-/

open MvPolynomial

namespace Geo

namespace MultidegreeProofs

variable {σ G : Type*} [Fintype σ] [DecidableEq σ]

section EvalAndCodim

/-- The evaluation of polynomials in `ℚ[G]` that sends the variable `g` to `χ (single g 1)`, for an
additive functional `χ : (G →₀ ℤ) →+ ℤ`. -/
noncomputable def evalChi (χ : (G →₀ ℤ) →+ ℤ) : MvPolynomial G ℚ →+* ℚ :=
  MvPolynomial.eval fun g => (χ (Finsupp.single g 1) : ℚ)

/-- The value of the linear form `lin γ` along `χ` is `χ γ`. -/
theorem evalChi_lin (χ : (G →₀ ℤ) →+ ℤ) (γ : G →₀ ℤ) :
    evalChi χ (lin γ) = (χ γ : ℚ) := by
  induction γ using Finsupp.induction_linear with
  | zero =>
    simp [evalChi, lin]
  | add α β hα hβ =>
    rw [ProductAux.lin_add, map_add, hα, hβ, map_add, Int.cast_add]
  | single b k =>
    unfold evalChi lin
    rw [Finsupp.sum_single_index (by simp)]
    simp only [map_mul, eval_C, eval_X]
    have hsmul : Finsupp.single b k = k • Finsupp.single b (1 : ℤ) := by
      ext x
      simp
    rw [hsmul, map_zsmul, zsmul_eq_mul, Int.cast_mul]
    simp

omit [Fintype σ] [DecidableEq σ] in
/-- If `χ` is positive on every weight, then its value on every product `∏_{m ∈ T} lin (w m)` is
positive. -/
theorem evalChi_prod_lin_pos (χ : (G →₀ ℤ) →+ ℤ) (w : σ → G →₀ ℤ)
    (hχ : ∀ m, 0 < χ (w m)) (T : Finset σ) :
    0 < evalChi χ (∏ m ∈ T, lin (w m)) := by
  rw [map_prod]
  refine Finset.prod_pos fun m _ => ?_
  rw [evalChi_lin]
  exact Int.cast_pos.mpr (hχ m)

omit [DecidableEq σ] in
/-- For a positive grading, a sum of the products `∏_{m ∈ T} lin (w m)` with coefficients in `ℕ`,
not all zero, is nonzero. -/
theorem sum_prod_lin_ne_zero (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (coeffs : Finset σ → ℕ) (hne : ∃ T, coeffs T ≠ 0) :
    (∑ T ∈ (Finset.univ : Finset σ).powerset, (coeffs T : ℚ) • ∏ m ∈ T, lin (w m)) ≠ 0 := by
  obtain ⟨χ, hχ⟩ := hw
  obtain ⟨T₀, hT₀⟩ := hne
  intro hzero
  have heval : evalChi χ
      (∑ T ∈ (Finset.univ : Finset σ).powerset, (coeffs T : ℚ) • ∏ m ∈ T, lin (w m)) = 0 := by
    rw [hzero, map_zero]
  have hpos : 0 < evalChi χ
      (∑ T ∈ (Finset.univ : Finset σ).powerset, (coeffs T : ℚ) • ∏ m ∈ T, lin (w m)) := by
    rw [map_sum]
    refine Finset.sum_pos' (fun T _ => ?_) ⟨T₀, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    · rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, evalChi, eval_C]
      exact mul_nonneg (Nat.cast_nonneg _) (evalChi_prod_lin_pos χ w hχ T).le
    · rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, evalChi, eval_C]
      exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT₀)) (evalChi_prod_lin_pos χ w hχ T₀)
  linarith

/-- The Krull dimension of a proper ideal `I` of `ℂ[σ]` as a natural number. -/
noncomputable def krullDimNat (I : Ideal (MvPolynomial σ ℂ)) (hne : I ≠ ⊤) : ℕ :=
  (KrullAux.krullDim_eq_nat I hne).choose

/-- The Krull dimension of `ℂ[σ]/I` for a proper ideal `I` is the natural number `krullDimNat I`. -/
theorem krullDim_eq_krullDimNat (I : Ideal (MvPolynomial σ ℂ)) (hne : I ≠ ⊤) :
    krullDim I = (krullDimNat I hne : WithBot ℕ∞) :=
  (KrullAux.krullDim_eq_nat I hne).choose_spec

/-- The dimension of `ℂ[σ]/I` is at most the number of variables. -/
theorem krullDimNat_le_card (I : Ideal (MvPolynomial σ ℂ)) (hne : I ≠ ⊤) :
    krullDimNat I hne ≤ Fintype.card σ := by
  have h := krullDim_le_card I
  rw [krullDim_eq_krullDimNat I hne] at h
  exact_mod_cast h

/-- The codimension `|σ| - dim(ℂ[σ]/I)` of a proper ideal `I` of `ℂ[σ]`. -/
noncomputable def codim (I : Ideal (MvPolynomial σ ℂ)) (hne : I ≠ ⊤) : ℕ :=
  Fintype.card σ - krullDimNat I hne

/-- The codimension of a proper ideal and the dimension of its quotient add up to the number of
variables. -/
theorem codim_add_krullDim (I : Ideal (MvPolynomial σ ℂ)) (hne : I ≠ ⊤) :
    (codim I hne : WithBot ℕ∞) + krullDim I = Fintype.card σ := by
  rw [krullDim_eq_krullDimNat I hne, codim]
  have hle := krullDimNat_le_card I hne
  exact_mod_cast Nat.sub_add_cancel hle

/-- The codimension of `I` is the only natural number `c` with `c + krullDim I = |σ|`. -/
theorem codim_eq_of_add_eq (I : Ideal (MvPolynomial σ ℂ)) (hne : I ≠ ⊤) (c : ℕ)
    (hc : (c : WithBot ℕ∞) + krullDim I = Fintype.card σ) :
    codim I hne = c := by
  rw [krullDim_eq_krullDimNat I hne] at hc
  have hnat : c + krullDimNat I hne = Fintype.card σ := by exact_mod_cast hc
  unfold codim
  omega

omit [Fintype σ] [DecidableEq σ] in
/-- Let `I ≤ J`. A chain of primes of `ℂ[σ]/I` whose smallest prime contains `J` has length at most
the dimension of `ℂ[σ]/J`. -/
theorem length_le_krullDim_of_le {I J : Ideal (MvPolynomial σ ℂ)} (hIJ : I ≤ J)
    (p : LTSeries (PrimeSpectrum (MvPolynomial σ ℂ ⧸ I)))
    (hJ : J ≤ (p 0).asIdeal.comap (Ideal.Quotient.mk I)) :
    (p.length : WithBot ℕ∞) ≤ krullDim J := by
  let f : MvPolynomial σ ℂ ⧸ I →+* MvPolynomial σ ℂ ⧸ J := Ideal.Quotient.factor hIJ
  have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hIJ
  have hker : ∀ i, RingHom.ker f ≤ (p i).asIdeal := by
    intro i x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrJ : r ∈ J := by
      rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact hx
    have h0i : p 0 ≤ p i := p.monotone (Fin.zero_le i)
    exact h0i (hJ hrJ)
  let q : LTSeries (PrimeSpectrum (MvPolynomial σ ℂ ⧸ J)) :=
    { length := p.length
      toFun := fun i =>
        ⟨(p i).asIdeal.map f, Ideal.map_isPrime_of_surjective hf (hker i)⟩
      step := fun i => by
        have hlt : (p i.castSucc).asIdeal < (p i.succ).asIdeal := p.step i
        show (p i.castSucc).asIdeal.map f < (p i.succ).asIdeal.map f
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
        have hc1 : ((p i.castSucc).asIdeal.map f).comap f = (p i.castSucc).asIdeal :=
          (Ideal.comap_map_of_surjective f hf _).trans (sup_eq_left.mpr (hker i.castSucc))
        have hc2 : ((p i.succ).asIdeal.map f).comap f = (p i.succ).asIdeal :=
          (Ideal.comap_map_of_surjective f hf _).trans (sup_eq_left.mpr (hker i.succ))
        rw [← hc1, ← hc2, heq] }
  calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := rfl
    _ ≤ Order.krullDim (PrimeSpectrum (MvPolynomial σ ℂ ⧸ J)) := le_iSup (fun s : LTSeries _ => (s.length : WithBot ℕ∞)) q
    _ = krullDim J := rfl

omit [Fintype σ] [DecidableEq σ] in
/-- If `I` is contained in `I₁` and `I₂` and contains the product `I₁ I₂`, then the dimension of
`ℂ[σ]/I` is the larger of the dimensions of `ℂ[σ]/I₁` and `ℂ[σ]/I₂`. -/
theorem krullDim_eq_max_of_mul_le {I I₁ I₂ : Ideal (MvPolynomial σ ℂ)}
    (h1 : I ≤ I₁) (h2 : I ≤ I₂) (hmul : I₁ * I₂ ≤ I) :
    krullDim I = max (krullDim I₁) (krullDim I₂) := by
  apply le_antisymm
  · unfold krullDim ringKrullDim Order.krullDim
    apply iSup_le
    intro p
    let P₀ : Ideal (MvPolynomial σ ℂ) := (p 0).asIdeal.comap (Ideal.Quotient.mk I)
    have hP₀ : P₀.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) (p 0).asIdeal
    have hIP₀ : I ≤ P₀ := fun r hr => by
      show Ideal.Quotient.mk I r ∈ (p 0).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact (p 0).asIdeal.zero_mem
    rcases hP₀.mul_le.mp (hmul.trans hIP₀) with hI₁ | hI₂
    · exact (length_le_krullDim_of_le h1 p hI₁).trans (le_max_left _ _)
    · exact (length_le_krullDim_of_le h2 p hI₂).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor h1)
        (Ideal.Quotient.factor_surjective h1)
    · exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor h2)
        (Ideal.Quotient.factor_surjective h2)

/-- If the dimension for `I` is the larger of the dimensions for `I₁` and `I₂`, all proper ideals,
then the codimension of `I` is the smaller of their codimensions. -/
theorem codim_eq_min_of_krullDim_eq_max {I I₁ I₂ : Ideal (MvPolynomial σ ℂ)}
    (hne : I ≠ ⊤) (h1 : I₁ ≠ ⊤) (h2 : I₂ ≠ ⊤)
    (hdim : krullDim I = max (krullDim I₁) (krullDim I₂)) :
    codim I hne = min (codim I₁ h1) (codim I₂ h2) := by
  rw [krullDim_eq_krullDimNat I hne, krullDim_eq_krullDimNat I₁ h1,
    krullDim_eq_krullDimNat I₂ h2] at hdim
  have hmax : krullDimNat I hne = max (krullDimNat I₁ h1) (krullDimNat I₂ h2) := by
    have hle1 : krullDimNat I₁ h1 ≤ krullDimNat I hne := by
      have : ((krullDimNat I₁ h1 : ℕ) : WithBot ℕ∞) ≤ ((krullDimNat I hne : ℕ) : WithBot ℕ∞) := by
        rw [hdim]; exact le_max_left _ _
      exact_mod_cast this
    have hle2 : krullDimNat I₂ h2 ≤ krullDimNat I hne := by
      have : ((krullDimNat I₂ h2 : ℕ) : WithBot ℕ∞) ≤ ((krullDimNat I hne : ℕ) : WithBot ℕ∞) := by
        rw [hdim]; exact le_max_right _ _
      exact_mod_cast this
    have hge : krullDimNat I hne ≤ max (krullDimNat I₁ h1) (krullDimNat I₂ h2) := by
      rcases le_total (krullDimNat I₁ h1) (krullDimNat I₂ h2) with h | h
      · have h' : ((krullDimNat I₁ h1 : ℕ) : WithBot ℕ∞) ≤ ((krullDimNat I₂ h2 : ℕ) : WithBot ℕ∞) := by
          exact_mod_cast h
        rw [max_eq_right h'] at hdim
        have heq : krullDimNat I hne = krullDimNat I₂ h2 := by exact_mod_cast hdim
        omega
      · have h' : ((krullDimNat I₂ h2 : ℕ) : WithBot ℕ∞) ≤ ((krullDimNat I₁ h1 : ℕ) : WithBot ℕ∞) := by
          exact_mod_cast h
        rw [max_eq_left h'] at hdim
        have heq : krullDimNat I hne = krullDimNat I₁ h1 := by exact_mod_cast hdim
        omega
    omega
  unfold codim
  have hl1 := krullDimNat_le_card I₁ h1
  have hl2 := krullDimNat_le_card I₂ h2
  omega

/-- A prime ideal that contains `I` and has the same dimension as `I` is a minimal prime of `I`. -/
theorem mem_minimalPrimes_of_krullDim_eq {I P : Ideal (MvPolynomial σ ℂ)}
    (hP : P.IsPrime) (hIP : I ≤ P) (hdim : krullDim P = krullDim I) :
    P ∈ I.minimalPrimes := by
  refine ⟨⟨hP, hIP⟩, fun Q ⟨hQ, hIQ⟩ hQP => ?_⟩
  have hle1 : krullDim P ≤ krullDim Q :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQP)
      (Ideal.Quotient.factor_surjective hQP)
  have hle2 : krullDim Q ≤ krullDim I :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIQ)
      (Ideal.Quotient.factor_surjective hIQ)
  have hQP_dim : krullDim P = krullDim Q := le_antisymm hle1 (hle2.trans_eq hdim.symm)
  exact (eq_of_le_of_krullDim_eq P Q hP hQ hQP hQP_dim).le

end EvalAndCodim

section Moments

/-- The `k`-th moment `∑_γ F γ • (lin γ)^k` of a function `F : (G →₀ ℤ) → ℤ`. -/
noncomputable def fnMoment (F : (G →₀ ℤ) → ℤ) (k : ℕ) : MvPolynomial G ℚ :=
  ∑ᶠ γ, (F γ : ℚ) • lin γ ^ k

omit [DecidableEq σ] in
/-- The moments `kMoment w I k` of an ideal are the moments of its `K`-polynomial. -/
theorem kMoment_eq_fnMoment (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (k : ℕ) :
    kMoment w I k = fnMoment (kPoly w I) k := rfl

/-- The terms of the `k`-th moment of `F` vanish outside the support of `F`. -/
theorem support_fnMoment_term_subset (F : (G →₀ ℤ) → ℤ) (k : ℕ) :
    Function.support (fun γ => (F γ : ℚ) • lin γ ^ k) ⊆ Function.support F := by
  intro γ hγ
  simp only [Function.mem_support, ne_eq] at hγ ⊢
  intro hF
  apply hγ
  simp [hF]

/-- The moments of a sum of two finitely supported functions are the sums of their moments. -/
theorem fnMoment_add {F H : (G →₀ ℤ) → ℤ} (hF : (Function.support F).Finite)
    (hH : (Function.support H).Finite) (k : ℕ) :
    fnMoment (fun γ => F γ + H γ) k = fnMoment F k + fnMoment H k := by
  unfold fnMoment
  simp_rw [Int.cast_add, add_smul]
  exact finsum_add_distrib (hF.subset (support_fnMoment_term_subset F k))
    (hH.subset (support_fnMoment_term_subset H k))

/-- The moments of a difference of two finitely supported functions are the differences of their
moments. -/
theorem fnMoment_sub {F H : (G →₀ ℤ) → ℤ} (hF : (Function.support F).Finite)
    (hH : (Function.support H).Finite) (k : ℕ) :
    fnMoment (fun γ => F γ - H γ) k = fnMoment F k - fnMoment H k := by
  unfold fnMoment
  simp_rw [Int.cast_sub, sub_smul]
  exact finsum_sub_distrib (hF.subset (support_fnMoment_term_subset F k))
    (hH.subset (support_fnMoment_term_subset H k))

/-- The `k`-th moment of the shift `γ ↦ F (γ - d)` in terms of the moments of `F`, by the binomial
theorem. -/
theorem fnMoment_shift {F : (G →₀ ℤ) → ℤ} (hF : (Function.support F).Finite)
    (d : G →₀ ℤ) (k : ℕ) :
    fnMoment (fun γ => F (γ - d)) k =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ) • (lin d ^ (k - j) * fnMoment F j) := by
  have hre : fnMoment (fun γ => F (γ - d)) k =
      ∑ᶠ γ, (F γ : ℚ) • lin (γ + d) ^ k := by
    unfold fnMoment
    rw [← finsum_comp_equiv (Equiv.addRight d)]
    simp [Equiv.addRight]
  rw [hre]
  have hS : Function.support (fun γ => (F γ : ℚ) • lin (γ + d) ^ k) ⊆ ↑hF.toFinset := by
    intro γ hγ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    simp only [Function.mem_support, ne_eq] at hγ ⊢
    intro h0
    apply hγ
    simp [h0]
  rw [finsum_eq_sum_of_support_subset _ hS]
  have hterm : ∀ j, fnMoment F j = ∑ γ ∈ hF.toFinset, (F γ : ℚ) • lin γ ^ j := by
    intro j
    unfold fnMoment
    refine finsum_eq_sum_of_support_subset _ ?_
    exact (support_fnMoment_term_subset F j).trans (by simp)
  simp_rw [hterm, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [ProductAux.lin_add, add_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_C_mul, map_natCast]
  ring

/-- If the moments of `F` of degree less than `k` vanish, then `F` and its shift by `d` have the same
`k`-th moment. -/
theorem fnMoment_shift_eq_self {F : (G →₀ ℤ) → ℤ} (hF : (Function.support F).Finite)
    (d : G →₀ ℤ) (k : ℕ) (hzero : ∀ j < k, fnMoment F j = 0) :
    fnMoment (fun γ => F (γ - d)) k = fnMoment F k := by
  rw [fnMoment_shift hF d k, Finset.sum_eq_single k]
  · simp
  · intro j hj hne
    have hlt : j < k := by
      rw [Finset.mem_range] at hj
      omega
    rw [hzero j hlt, mul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

/-- If the moments of `F` of degree at most `k` vanish, then the `k`-th moment of its shift by `d`
vanishes. -/
theorem fnMoment_shift_eq_zero {F : (G →₀ ℤ) → ℤ} (hF : (Function.support F).Finite)
    (d : G →₀ ℤ) (k : ℕ) (hzero : ∀ j ≤ k, fnMoment F j = 0) :
    fnMoment (fun γ => F (γ - d)) k = 0 := by
  rw [fnMoment_shift_eq_self hF d k (fun j hj => hzero j hj.le), hzero k le_rfl]

/-- Suppose the moments of `F` of degree less than `c` vanish. Then the moments of
`dOp v F = F - F(· - v)` of degree less than `c + 1` vanish, and its moment of degree `c + 1` is
`-(c + 1) lin v` times the `c`-th moment of `F`. -/
theorem fnMoment_dOp {F : (G →₀ ℤ) → ℤ} (hF : (Function.support F).Finite)
    (v : G →₀ ℤ) (c : ℕ) (hzero : ∀ j < c, fnMoment F j = 0) :
    (∀ k < c + 1, fnMoment (KTheory.dOp v F) k = 0) ∧
    fnMoment (KTheory.dOp v F) (c + 1) = -((c + 1 : ℕ) : ℚ) • (lin v * fnMoment F c) := by
  have hFs : (Function.support (fun γ => F (γ - v))).Finite :=
    hF.preimage (f := fun γ => γ - v) sub_left_injective.injOn
  constructor
  · intro k hk
    change fnMoment (fun γ => F γ - F (γ - v)) k = 0
    rw [fnMoment_sub hF hFs k, fnMoment_shift_eq_self hF v k (fun j hj => hzero j (by omega)),
      sub_self]
  · change fnMoment (fun γ => F γ - F (γ - v)) (c + 1) = _
    rw [fnMoment_sub hF hFs (c + 1), fnMoment_shift hF v (c + 1)]
    have hsplit : ∑ j ∈ Finset.range (c + 1 + 1),
        ((c + 1).choose j : ℚ) • (lin v ^ (c + 1 - j) * fnMoment F j) =
        ((c + 1 : ℕ) : ℚ) • (lin v * fnMoment F c) + fnMoment F (c + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, one_mul, Nat.cast_one,
        one_smul]
      congr 1
      rw [Finset.sum_eq_single c]
      · simp [Nat.choose_succ_self_right]
      · intro j hj hne
        have hlt : j < c := by
          rw [Finset.mem_range] at hj
          omega
        rw [hzero j hlt, mul_zero, smul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self c)) h
    rw [hsplit, sub_add_eq_sub_sub, sub_sub_cancel_left, neg_smul]

omit [DecidableEq σ] in
/-- For a homogeneous ideal `I` and a homogeneous polynomial `f` of degree `d`,
`kPoly w I γ = kPoly w (I + (f)) γ + kPoly w (I : f) (γ - d)`. This is the additivity of Hilbert
functions on the exact sequence `0 → ℂ[σ]/(I : f) → ℂ[σ]/I → ℂ[σ]/(I + (f)) → 0`, where the first
map is multiplication by `f`. -/
theorem kPoly_sup_colon_homog (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (f : MvPolynomial σ ℂ) (d : G →₀ ℤ) (hf : IsWeightedHomogeneous w f d) (γ : G →₀ ℤ) :
    kPoly w I γ = kPoly w (I ⊔ Ideal.span {f}) γ +
      kPoly w (I.colon (Ideal.span {f})) (γ - d) := by
  unfold kPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← mul_add]
  congr 1
  have h := KPolyFinite.hilb_sup_colon w hw I hI f d hf (γ - ∑ x ∈ T, w x)
  rw [sub_right_comm] at h
  omega

omit [DecidableEq σ] in
/-- If `c` is the lowest degree with a nonzero moment, then the multidegree is
`((-1)^c / c!) • kMoment w I c`. -/
theorem mdeg_eq_of_lowest_moment (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) (c : ℕ)
    (hzero : ∀ k < c, kMoment w I k = 0) (hne : kMoment w I c ≠ 0) :
    mdeg w I = ((-1 : ℚ) ^ c / (c.factorial : ℚ)) • kMoment w I c := by
  classical
  have hex : ∃ k, kMoment w I k ≠ 0 := ⟨c, hne⟩
  have hfind : Nat.find hex = c := by
    rw [Nat.find_eq_iff]
    exact ⟨hne, fun k hk => not_not.mpr (hzero k hk)⟩
  unfold mdeg
  simp only [hex, ↓reduceDIte, hfind]

end Moments

section CoordIdeal

/-- The ideal of `ℂ[σ]` generated by the variables `X m` with `m ∈ T`. -/
noncomputable def coordIdeal (T : Finset σ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span ((fun m => (X m : MvPolynomial σ ℂ)) '' (T : Set σ))

omit [Fintype σ] in
/-- A monomial lies in `coordIdeal T` if and only if it is divisible by a variable in `T`. -/
theorem monomial_mem_coordIdeal_iff (T : Finset σ) (a : σ →₀ ℕ) :
    monomial a (1 : ℂ) ∈ coordIdeal T ↔ ∃ m ∈ T, a m ≠ 0 := by
  let free : σ → Bool := fun x => !decide (x ∈ T)
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial {x : σ // free x = true} ℂ :=
    KTheory.graphMap free (fun _ => 0)
  have hle : coordIdeal T ≤ RingHom.ker φ := by
    rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change φ (X m) = 0
    have hm' : m ∈ T := Finset.mem_coe.mp hm
    have hf : free m = false := by simp [free, hm']
    simp [φ, hf]
  constructor
  · intro hmem
    have h0 : φ (monomial a 1) = 0 := hle hmem
    by_contra hnone
    push Not at hnone
    have heval : φ (monomial a 1) =
        monomial (a.subtypeDomain fun x => free x = true) (1 : ℂ) := by
      simp only [φ, KTheory.graphMap, aeval_monomial, map_one, one_mul]
      rw [Finsupp.prod]
      have hprod : ∏ x ∈ a.support,
          (if h : free x = true then
            (X ⟨x, h⟩ : MvPolynomial {x : σ // free x = true} ℂ) else 0) ^ a x =
          ∏ x ∈ (a.subtypeDomain fun x => free x = true).support,
            (X x : MvPolynomial {x : σ // free x = true} ℂ) ^ a x.1 := by
        refine Finset.prod_bij (fun x hx => ⟨x, by
            have hnot : x ∉ T := fun hm => (Finsupp.mem_support_iff.mp hx) (hnone x hm)
            simp [free, hnot]⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp [Finsupp.mem_support_iff] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ h
          exact congrArg Subtype.val h
        · intro y hy
          refine ⟨y.1, ?_, rfl⟩
          simp [Finsupp.mem_support_iff] at hy ⊢
          exact hy
        · intro x hx
          have hnot : x ∉ T := fun hm => (Finsupp.mem_support_iff.mp hx) (hnone x hm)
          have hfx : free x = true := by simp [free, hnot]
          simp [hfx]
      rw [hprod, monomial_eq, map_one, one_mul, Finsupp.prod]
      rfl
    rw [heval] at h0
    exact (monomial_eq_zero.not.mpr one_ne_zero) h0
  · rintro ⟨m, hm, ham⟩
    have hsplit : a = (a - Finsupp.single m 1) + Finsupp.single m 1 := by
      ext x
      by_cases hx : x = m
      · subst hx; simp; omega
      · simp [hx]
    rw [hsplit, ← mul_one (1 : ℂ), ← monomial_mul_monomial, ← X]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, hm, rfl⟩)

omit [Fintype σ] in
/-- The ideal `coordIdeal T` is the kernel of the map to the polynomial ring in the variables outside
`T` that sends the variables in `T` to zero. -/
theorem coordIdeal_eq_ker_graphMap (T : Finset σ) :
    coordIdeal T = RingHom.ker
      (KTheory.graphMap (fun x => !decide (x ∈ T))
        (fun _ => (0 : MvPolynomial {x : σ // (!decide (x ∈ T)) = true} ℂ))) := by
  let free : σ → Bool := fun x => !decide (x ∈ T)
  let φ := KTheory.graphMap free (fun _ => (0 : MvPolynomial {x : σ // free x = true} ℂ))
  apply le_antisymm
  · rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    change φ (X m) = 0
    have hm' : m ∈ T := Finset.mem_coe.mp hm
    have hf : free m = false := by simp [free, hm']
    simp [φ, hf]
  · intro f hf
    rw [RingHom.mem_ker] at hf
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hmem : monomial a (1 : ℂ) ∈ coordIdeal T := by
      rw [monomial_mem_coordIdeal_iff]
      by_contra hnone
      push Not at hnone
      let a' : {x : σ // free x = true} →₀ ℕ := a.subtypeDomain fun x => free x = true
      have hcoeff : coeff a' (φ f) = coeff a f := by
        conv_lhs => rw [f.as_sum]
        rw [map_sum, coeff_sum]
        rw [Finset.sum_eq_single a]
        · have heval : φ (monomial a (coeff a f)) = monomial a' (coeff a f) := by
            simp only [φ, KTheory.graphMap, aeval_monomial, MvPolynomial.algebraMap_eq]
            rw [Finsupp.prod]
            have hprod : ∏ x ∈ a.support,
                (if h : free x = true then
                  (X ⟨x, h⟩ : MvPolynomial {x : σ // free x = true} ℂ) else 0) ^ a x =
                ∏ x ∈ a'.support,
                  (X x : MvPolynomial {x : σ // free x = true} ℂ) ^ a' x := by
              refine Finset.prod_bij (fun x hx => ⟨x, by
                  have hnot : x ∉ T := fun hm => (Finsupp.mem_support_iff.mp hx) (hnone x hm)
                  simp [free, hnot]⟩) ?_ ?_ ?_ ?_
              · intro x hx
                simp [a', Finsupp.mem_support_iff] at hx ⊢
                exact hx
              · intro x₁ _ x₂ _ h
                exact congrArg Subtype.val h
              · intro y hy
                refine ⟨y.1, ?_, rfl⟩
                simp [a', Finsupp.mem_support_iff] at hy ⊢
                exact hy
              · intro x hx
                have hnot : x ∉ T := fun hm => (Finsupp.mem_support_iff.mp hx) (hnone x hm)
                have hfx : free x = true := by simp [free, hnot]
                simp [a', hfx]
            rw [hprod, monomial_eq, Finsupp.prod]
          rw [heval, coeff_monomial]
          simp
        · intro b hb hba
          by_cases hkill : ∃ m ∈ T, b m ≠ 0
          · obtain ⟨m, hm, hbm⟩ := hkill
            have hbm_supp : m ∈ b.support := Finsupp.mem_support_iff.mpr hbm
            have hf0 : φ (monomial b (coeff b f)) = 0 := by
              simp only [φ, KTheory.graphMap, aeval_monomial, Finsupp.prod]
              have hfm : free m = false := by simp [free, hm]
              have hterm0 : (if h : free m = true then
                  (X ⟨m, h⟩ : MvPolynomial {x : σ // free x = true} ℂ) else 0) ^ b m = 0 := by
                simp [hfm, zero_pow hbm]
              rw [Finset.prod_eq_zero hbm_supp hterm0, mul_zero]
            rw [hf0, coeff_zero]
          · push Not at hkill
            let b' : {x : σ // free x = true} →₀ ℕ := b.subtypeDomain fun x => free x = true
            have heval : φ (monomial b (coeff b f)) = monomial b' (coeff b f) := by
              simp only [φ, KTheory.graphMap, aeval_monomial, MvPolynomial.algebraMap_eq]
              rw [Finsupp.prod]
              have hprod : ∏ x ∈ b.support,
                  (if h : free x = true then
                    (X ⟨x, h⟩ : MvPolynomial {x : σ // free x = true} ℂ) else 0) ^ b x =
                  ∏ x ∈ b'.support,
                    (X x : MvPolynomial {x : σ // free x = true} ℂ) ^ b' x := by
                refine Finset.prod_bij (fun x hx => ⟨x, by
                    have hnot : x ∉ T := fun hm => (Finsupp.mem_support_iff.mp hx) (hkill x hm)
                    simp [free, hnot]⟩) ?_ ?_ ?_ ?_
                · intro x hx
                  simp [b', Finsupp.mem_support_iff] at hx ⊢
                  exact hx
                · intro x₁ _ x₂ _ h
                  exact congrArg Subtype.val h
                · intro y hy
                  refine ⟨y.1, ?_, rfl⟩
                  simp [b', Finsupp.mem_support_iff] at hy ⊢
                  exact hy
                · intro x hx
                  have hnot : x ∉ T := fun hm => (Finsupp.mem_support_iff.mp hx) (hkill x hm)
                  have hfx : free x = true := by simp [free, hnot]
                  simp [b', hfx]
              rw [hprod, monomial_eq, Finsupp.prod]
            rw [heval, coeff_monomial]
            have hne' : b' ≠ a' := by
              intro hEq
              apply hba
              ext x
              by_cases hxT : x ∈ T
              · rw [hkill x hxT, hnone x hxT]
              · have hfx : free x = true := by simp [free, hxT]
                have := DFunLike.congr_fun hEq ⟨x, hfx⟩
                simpa [a', b'] using this
            simp [hne']
        · intro h
          exact absurd ha h
      rw [hf, coeff_zero] at hcoeff
      exact (mem_support_iff.mp ha) hcoeff.symm
    have hsmul : monomial a (coeff a f) = C (coeff a f) * monomial a 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hsmul]
    exact Ideal.mul_mem_left _ _ hmem

omit [Fintype σ] in
/-- The ideal `coordIdeal T` is proper. -/
theorem coordIdeal_ne_top (T : Finset σ) : coordIdeal T ≠ ⊤ := by
  intro htop
  have h1 : monomial (0 : σ →₀ ℕ) (1 : ℂ) ∈ coordIdeal T := by
    rw [monomial_zero', map_one]
    exact htop ▸ Submodule.mem_top
  rw [monomial_mem_coordIdeal_iff] at h1
  obtain ⟨m, _, hm⟩ := h1
  simp at hm

/-- The quotient of `ℂ[σ]` by `coordIdeal T` has dimension `|σ| - |T|`. -/
theorem card_add_krullDim_coordIdeal (T : Finset σ) :
    (T.card : WithBot ℕ∞) + krullDim (coordIdeal T) = Fintype.card σ := by
  let free : σ → Bool := fun x => !decide (x ∈ T)
  let φ := KTheory.graphMap free (fun _ => (0 : MvPolynomial {x : σ // free x = true} ℂ))
  have hsurj : Function.Surjective φ := fun y =>
    ⟨rename Subtype.val y, KTheory.graphMap_rename free _ y⟩
  have heq : coordIdeal T = RingHom.ker φ := coordIdeal_eq_ker_graphMap T
  let e : MvPolynomial σ ℂ ⧸ coordIdeal T ≃+* MvPolynomial {x : σ // free x = true} ℂ :=
    (Ideal.quotientEquivAlgOfEq ℂ heq).toRingEquiv.trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).toRingEquiv
  have hdim : krullDim (coordIdeal T) = Fintype.card {x : σ // free x = true} := by
    change ringKrullDim (MvPolynomial σ ℂ ⧸ coordIdeal T) = _
    rw [ringKrullDim_eq_of_ringEquiv e, KrullAux.ringKrullDim_mvPolynomial_field ℂ _]
    simp [Nat.card_eq_fintype_card]
  rw [hdim]
  have hcard : T.card + Fintype.card {x : σ // free x = true} = Fintype.card σ := by
    have h1 : Fintype.card {x : σ // free x = true} = Fintype.card {x : σ // x ∉ T} := by
      refine Fintype.card_congr ?_
      exact Equiv.subtypeEquivRight fun x => by simp [free]
    have h2 : Fintype.card {x : σ // x ∈ T} = T.card := Fintype.card_coe T
    rw [h1, ← h2]
    exact Fintype.card_subtype_compl (fun x : σ => x ∈ T) |>.symm ▸ by
      have hle : Fintype.card {x : σ // x ∈ T} ≤ Fintype.card σ := Fintype.card_subtype_le _
      omega
  exact_mod_cast hcard

/-- The codimension of `coordIdeal T` is `|T|`. -/
theorem codim_coordIdeal (T : Finset σ) :
    codim (coordIdeal T) (coordIdeal_ne_top T) = T.card :=
  codim_eq_of_add_eq _ _ _ (card_add_krullDim_coordIdeal T)

/-- The `K`-polynomial of `coordIdeal T` is `∏_{m ∈ T} (1 - e^{w m})`, whose coefficients are
`oneSubProdF T w`. -/
theorem kPoly_coordIdeal [DecidableEq G] (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (T : Finset σ) :
    kPoly w (coordIdeal T) = oneSubProdF T w := by
  let free : σ → Bool := fun x => !decide (x ∈ T)
  have hker := coordIdeal_eq_ker_graphMap T
  rw [hker]
  have hgraph := kPoly_ker_graph w hw free (fun _ => 0)
    (fun _ _ => isWeightedHomogeneous_zero _ _ _)
  have hfilt : (Finset.univ.filter fun x : σ => free x = false) = T := by
    ext x
    simp [free]
  rw [hfilt] at hgraph
  exact hgraph

omit [Fintype σ] in
/-- For `x ∉ T`, multiplying `∏_{m ∈ T} (1 - e^{w m})` by `1 - e^{w x}` applies the difference
operator `dOp (w x)` to the coefficients. -/
theorem oneSubProdF_insert [DecidableEq G] (w : σ → G →₀ ℤ) {x : σ} {T : Finset σ} (hx : x ∉ T) :
    oneSubProdF (insert x T) w = KTheory.dOp (w x) (oneSubProdF T w) := by
  funext γ
  simp only [oneSubProdF, KTheory.dOp]
  rw [Finset.sum_powerset_insert hx, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem hxS, Finset.sum_insert hxS, pow_succ]
  have hiff : (w x + ∑ i ∈ S, w i = γ) ↔ (∑ i ∈ S, w i = γ - w x) :=
    ⟨fun h => eq_sub_of_add_eq' h, fun h => by rw [h, add_sub_cancel]⟩
  by_cases h : ∑ i ∈ S, w i = γ - w x
  · simp only [h, add_sub_cancel, ↓reduceIte]
    ring
  · have h' : ¬ (w x + ∑ i ∈ S, w i = γ) := fun h1 => h (hiff.mp h1)
    simp only [h', h, ↓reduceIte]
    ring

omit [Fintype σ] [DecidableEq σ] in
/-- The product `∏_{m ∈ T} (1 - e^{w m})` has finitely many nonzero coefficients. -/
theorem oneSubProdF_support_finite [DecidableEq G] (w : σ → G →₀ ℤ) (T : Finset σ) :
    (Function.support (oneSubProdF T w)).Finite := by
  refine (T.powerset.image fun S => ∑ i ∈ S, w i).finite_toSet.subset ?_
  intro γ hγ
  simp only [Function.mem_support, oneSubProdF, ne_eq] at hγ
  obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨S, hS, ?_⟩
  by_contra hneq
  simp [hneq] at hne

omit [Fintype σ] in
/-- The moments of `∏_{m ∈ T} (1 - e^{w m})` of degree less than `|T|` vanish, and the moment of
degree `|T|` is `(-1)^|T| |T|! ∏_{m ∈ T} lin (w m)`. -/
theorem fnMoment_oneSubProdF [DecidableEq G] (w : σ → G →₀ ℤ) (T : Finset σ) :
    (∀ k < T.card, fnMoment (oneSubProdF T w) k = 0) ∧
    fnMoment (oneSubProdF T w) T.card =
      ((-1 : ℚ) ^ T.card * (T.card.factorial : ℚ)) • ∏ m ∈ T, lin (w m) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk => absurd hk (Nat.not_lt_zero k), ?_⟩
    simp only [Finset.card_empty, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Finset.prod_empty, one_smul]
    unfold fnMoment
    rw [finsum_eq_sum_of_support_subset _ (s := {(0 : G →₀ ℤ)})]
    · simp [oneSubProdF]
    · intro γ hγ
      simp only [Function.mem_support, ne_eq, Finset.coe_singleton, Set.mem_singleton_iff] at hγ ⊢
      by_contra hne
      apply hγ
      have h0 : oneSubProdF (∅ : Finset σ) w γ = 0 := by
        simp [oneSubProdF, Ne.symm hne]
      simp [h0]
  | insert x T hx ih =>
    rw [oneSubProdF_insert w hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    have hdOp := fnMoment_dOp (oneSubProdF_support_finite w T) (w x) T.card ih.1
    refine ⟨hdOp.1, ?_⟩
    rw [hdOp.2, ih.2, mul_smul_comm, smul_smul, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    ring

/-- The moments of `coordIdeal T` of degree less than `|T|` vanish, and
`((-1)^|T| / |T|!) • kMoment w (coordIdeal T) |T| = ∏_{m ∈ T} lin (w m)`. So the multidegree of
`coordIdeal T` is the product of the weights in `T`. -/
theorem kMoment_coordIdeal (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (T : Finset σ) :
    (∀ k < T.card, kMoment w (coordIdeal T) k = 0) ∧
    ((-1 : ℚ) ^ T.card / (T.card.factorial : ℚ)) • kMoment w (coordIdeal T) T.card =
      ∏ m ∈ T, lin (w m) := by
  classical
  rw [kMoment_eq_fnMoment, kPoly_coordIdeal w hw T]
  have h := fnMoment_oneSubProdF w T
  refine ⟨fun k hk => by rw [kMoment_eq_fnMoment, kPoly_coordIdeal w hw T]; exact h.1 k hk, ?_⟩
  rw [h.2, smul_smul]
  have hfac : (T.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoef : (-1 : ℚ) ^ T.card / (T.card.factorial : ℚ) *
      ((-1 : ℚ) ^ T.card * (T.card.factorial : ℚ)) = 1 := by
    field_simp
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hcoef, one_smul]

end CoordIdeal

section MonomialIdeals

/-- The ideal `M` of `ℂ[σ]` is a monomial ideal: it contains every monomial that occurs in one of
its elements. -/
def IsMonomialIdeal (M : Ideal (MvPolynomial σ ℂ)) : Prop :=
  ∀ p ∈ M, ∀ a ∈ p.support, monomial a (1 : ℂ) ∈ M

omit [Fintype σ] [DecidableEq σ] in
/-- A monomial ideal is homogeneous for every grading `w`. -/
theorem isHomogeneousIdeal_of_isMonomialIdeal (w : σ → G →₀ ℤ) {M : Ideal (MvPolynomial σ ℂ)}
    (hM : IsMonomialIdeal M) : IsHomogeneousIdeal w M := by
  classical
  intro p hp γ
  rw [(weightedHomogeneousComponent w γ p).as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have hap : a ∈ p.support := by
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at ha
    rw [mem_support_iff]
    intro h0
    simp [h0] at ha
  have hsmul : monomial a (coeff a (weightedHomogeneousComponent w γ p)) =
      C (coeff a (weightedHomogeneousComponent w γ p)) * monomial a 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hsmul]
  exact Ideal.mul_mem_left _ _ (hM p hp a hap)

omit [Fintype σ] in
/-- The ideal generated by a monomial ideal and a variable is a monomial ideal. -/
theorem isMonomialIdeal_sup_span_X {M : Ideal (MvPolynomial σ ℂ)} (hM : IsMonomialIdeal M) (x : σ) :
    IsMonomialIdeal (M ⊔ Ideal.span {X x}) := by
  intro p hp a ha
  by_cases hax : a x = 0
  · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hcoeff : coeff a (q * X x) = 0 := by
      rw [X, mul_comm, coeff_monomial_mul']
      simp [Finsupp.single_le_iff, hax]
    have hay : a ∈ y.support := by
      rw [mem_support_iff] at ha ⊢
      rw [coeff_add, hcoeff, add_zero] at ha
      exact ha
    exact Ideal.mem_sup_left (hM y hy a hay)
  · have hsplit : a = (a - Finsupp.single x 1) + Finsupp.single x 1 := by
      ext y
      by_cases hy : y = x
      · subst hy; simp; omega
      · simp [hy]
    rw [hsplit, ← mul_one (1 : ℂ), ← monomial_mul_monomial, ← X]
    exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (X x)))

omit [Fintype σ] [DecidableEq σ] in
/-- For a monomial ideal `M` and a variable `X x`, the ideal `(M : X x)` is a monomial ideal. -/
theorem isMonomialIdeal_colon_X {M : Ideal (MvPolynomial σ ℂ)} (hM : IsMonomialIdeal M) (x : σ) :
    IsMonomialIdeal (M.colon (Ideal.span {(X x : MvPolynomial σ ℂ)})) := by
  intro p hp a ha
  rw [Ideal.mem_colon_span_singleton] at hp ⊢
  have hsupp : a + Finsupp.single x 1 ∈ (p * X x).support := by
    rw [mem_support_iff] at ha ⊢
    rw [X, mul_comm, add_comm, coeff_monomial_mul]
    simpa using ha
  have hmon := hM (p * X x) hp (a + Finsupp.single x 1) hsupp
  rwa [← mul_one (1 : ℂ), ← monomial_mul_monomial, ← X] at hmon

/-- Let `χ` be positive on every weight. If `I` is a homogeneous proper ideal and `f` is homogeneous
of a degree `d` with `χ d > 0`, then `I + (f)` is a proper ideal. -/
theorem sup_span_ne_top_of_chi_pos (w : σ → G →₀ ℤ) (χ : (G →₀ ℤ) →+ ℤ)
    (hχ : ∀ m, 0 < χ (w m)) {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I)
    (hne : I ≠ ⊤) {f : MvPolynomial σ ℂ} {d : G →₀ ℤ}
    (hf : IsWeightedHomogeneous w f d) (hd : 0 < χ d) :
    I ⊔ Ideal.span {f} ≠ ⊤ := by
  classical
  intro htop
  have h1 : (1 : MvPolynomial σ ℂ) ∈ I ⊔ Ideal.span {f} := htop ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h1
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hcomp : weightedHomogeneousComponent w 0 (1 : MvPolynomial σ ℂ) =
      weightedHomogeneousComponent w 0 y + weightedHomogeneousComponent w (-d) q * f := by
    rw [← hyz, map_add, KTheory.component_mul_right w hf, zero_sub]
  have hq0 : weightedHomogeneousComponent w (-d) q = 0 := by
    ext a
    rw [coeff_weightedHomogeneousComponent, coeff_zero]
    have hwa : Finsupp.weight w a ≠ -d := by
      intro hEq
      have hnonneg : 0 ≤ χ (Finsupp.weight w a) := by
        rw [KrullAux.chi_weight]
        exact Finset.sum_nonneg fun m _ => mul_nonneg (Nat.cast_nonneg _) (hχ m).le
      rw [hEq, map_neg] at hnonneg
      linarith
    simp [hwa]
  have h1_0 : weightedHomogeneousComponent w 0 (1 : MvPolynomial σ ℂ) = 1 :=
    (isWeightedHomogeneous_one ℂ w).weightedHomogeneousComponent_same
  rw [hq0, zero_mul, add_zero, h1_0] at hcomp
  have h1I : (1 : MvPolynomial σ ℂ) ∈ I := hcomp ▸ hI y hy 0
  exact hne (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)

/-- A proper monomial ideal `M` is generated by variables, or there is a variable `X x ∉ M` for which
`(M : X x)` is strictly larger than `M`. In the second case `M + (X x)` is also strictly larger. -/
theorem eq_coordIdeal_or_exists_X_split {M : Ideal (MvPolynomial σ ℂ)}
    (hM : IsMonomialIdeal M) (hne : M ≠ ⊤) :
    (∃ T : Finset σ, M = coordIdeal T) ∨
    (∃ x : σ, (X x : MvPolynomial σ ℂ) ∉ M ∧ M < M.colon (Ideal.span {(X x : MvPolynomial σ ℂ)})) := by
  classical
  let T : Finset σ := Finset.univ.filter fun x => (X x : MvPolynomial σ ℂ) ∈ M
  have hTM : coordIdeal T ≤ M := by
    rw [coordIdeal, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    exact (Finset.mem_filter.mp hm).2
  by_cases hMT : M ≤ coordIdeal T
  · exact Or.inl ⟨T, le_antisymm hMT hTM⟩
  · right
    have hex_deg : ∃ n : ℕ, ∃ a : σ →₀ ℕ,
        a.sum (fun _ k => k) = n ∧ monomial a (1 : ℂ) ∈ M ∧ ∀ x ∈ a.support, (X x : MvPolynomial σ ℂ) ∉ M := by
      have hex_p : ∃ p ∈ M, p ∉ coordIdeal T := SetLike.not_le_iff_exists.mp hMT
      obtain ⟨p, hpM, hpT⟩ := hex_p
      have hex_a : ∃ a ∈ p.support, monomial a (1 : ℂ) ∉ coordIdeal T := by
        by_contra hall
        push Not at hall
        apply hpT
        rw [p.as_sum]
        refine Ideal.sum_mem _ fun a ha => ?_
        have hsmul : monomial a (coeff a p) = C (coeff a p) * monomial a 1 := by
          rw [C_mul_monomial, mul_one]
        rw [hsmul]
        exact Ideal.mul_mem_left _ _ (hall a ha)
      obtain ⟨a, hap, haT⟩ := hex_a
      refine ⟨a.sum (fun _ k => k), a, rfl, hM p hpM a hap, fun x hx hxM => haT ?_⟩
      rw [monomial_mem_coordIdeal_iff]
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxM⟩, Finsupp.mem_support_iff.mp hx⟩
    let n₀ := Nat.find hex_deg
    obtain ⟨a, ha_deg, haM, ha_notX⟩ := Nat.find_spec hex_deg
    have ha_ne0 : a ≠ 0 := by
      intro h0
      subst h0
      rw [monomial_zero'] at haM
      exact hne (Ideal.eq_top_of_isUnit_mem M haM isUnit_one)
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr ha_ne0
    have hxM : (X x : MvPolynomial σ ℂ) ∉ M := ha_notX x hx
    let b : σ →₀ ℕ := a - Finsupp.single x 1
    have hax_pos : 0 < a x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have hsplit : b + Finsupp.single x 1 = a := by
      ext y
      by_cases hy : y = x
      · subst hy; simp [b]; omega
      · simp [b, hy]
    have hb_deg : b.sum (fun _ k => k) < n₀ := by
      have hsum : b.sum (fun _ k => k) + 1 = a.sum (fun _ k => k) := by
        rw [← hsplit, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      omega
    have hb_notM : monomial b (1 : ℂ) ∉ M := by
      intro hbM
      have hmin := Nat.find_min hex_deg hb_deg
      refine hmin ⟨b, rfl, hbM, fun y hy => ha_notX y ?_⟩
      rw [Finsupp.mem_support_iff] at hy ⊢
      intro hay
      apply hy
      simp [b, hay]
    have hb_col : monomial b (1 : ℂ) ∈ M.colon (Ideal.span {(X x : MvPolynomial σ ℂ)}) := by
      rw [Ideal.mem_colon_span_singleton, X, monomial_mul_monomial, mul_one, hsplit]
      exact haM
    refine ⟨x, hxM, lt_of_le_of_ne (KPolyFinite.le_colon M (X x)) fun heq => hb_notM ?_⟩
    rw [heq]
    exact hb_col

/-- **Moments of a monomial ideal.** For a positive grading `w` and a proper monomial ideal `M`
with `c = codim M`, all moments of `kPoly w M` below degree `c` vanish, and
`((-1)^c / c!) • kMoment w M c` is a sum of products `∏_{m ∈ T} lin (w m)` with `|T| = c`, with
coefficients in `ℕ` that are not all zero. The proof is by Noetherian induction, using
`eq_coordIdeal_or_exists_X_split` and `KPolyFinite.kPoly_sup_colon`. -/
theorem kMoment_monomial (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (M : Ideal (MvPolynomial σ ℂ)) (hM : IsMonomialIdeal M) (hne : M ≠ ⊤) :
    (∀ k < codim M hne, kMoment w M k = 0) ∧
    ∃ coeffs : Finset σ → ℕ,
      (∀ T, coeffs T ≠ 0 → T.card = codim M hne) ∧
      (∃ T, coeffs T ≠ 0) ∧
      ((-1 : ℚ) ^ codim M hne / ((codim M hne).factorial : ℚ)) • kMoment w M (codim M hne) =
        ∑ T ∈ (Finset.univ : Finset σ).powerset, (coeffs T : ℚ) • ∏ m ∈ T, lin (w m) := by
  revert hM hne
  refine WellFoundedGT.induction
    (motive := fun M => IsMonomialIdeal M → (hne : M ≠ ⊤) →
      (∀ k < codim M hne, kMoment w M k = 0) ∧
      ∃ coeffs : Finset σ → ℕ,
        (∀ T, coeffs T ≠ 0 → T.card = codim M hne) ∧
        (∃ T, coeffs T ≠ 0) ∧
        ((-1 : ℚ) ^ codim M hne / ((codim M hne).factorial : ℚ)) • kMoment w M (codim M hne) =
          ∑ T ∈ (Finset.univ : Finset σ).powerset, (coeffs T : ℚ) • ∏ m ∈ T, lin (w m))
    M ?_
  intro M IH hM hne
  rcases eq_coordIdeal_or_exists_X_split hM hne with ⟨T, rfl⟩ | ⟨x, hxM, hcol_gt⟩
  · have hcod : codim (coordIdeal T) hne = T.card := codim_coordIdeal T
    have hc := kMoment_coordIdeal w hw T
    refine ⟨fun k hk => hc.1 k (hcod ▸ hk),
      fun S => if S = T then 1 else 0, ?_, ⟨T, by simp⟩, ?_⟩
    · intro S hS
      have hST : S = T := by
        by_contra hne'
        simp [hne'] at hS
      rw [hST, hcod]
    · rw [hcod, hc.2, Finset.sum_eq_single T]
      · simp
      · intro S _ hST
        simp [hST]
      · intro h
        exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ T)) h
  · obtain ⟨χ, hχ⟩ := hw
    have hMh : IsHomogeneousIdeal w M := isHomogeneousIdeal_of_isMonomialIdeal w hM
    let M₁ : Ideal (MvPolynomial σ ℂ) := M ⊔ Ideal.span {(X x : MvPolynomial σ ℂ)}
    let M₂ : Ideal (MvPolynomial σ ℂ) := M.colon (Ideal.span {(X x : MvPolynomial σ ℂ)})
    have hM₁_gt : M < M₁ := lt_of_le_of_ne le_sup_left fun heq =>
      hxM (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self (X x)))
    have hM₁_mon : IsMonomialIdeal M₁ := isMonomialIdeal_sup_span_X hM x
    have hM₂_mon : IsMonomialIdeal M₂ := isMonomialIdeal_colon_X hM x
    have hM₁_ne : M₁ ≠ ⊤ :=
      sup_span_ne_top_of_chi_pos w χ hχ hMh hne (isWeightedHomogeneous_X ℂ w x) (hχ x)
    have hM₂_ne : M₂ ≠ ⊤ := fun htop => by
      have h1 : (1 : MvPolynomial σ ℂ) ∈ M₂ := htop ▸ Submodule.mem_top
      rw [Ideal.mem_colon_span_singleton, one_mul] at h1
      exact hxM h1
    have hmul : M₁ * M₂ ≤ M := by
      rw [Ideal.mul_le]
      intro r hr s hs
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [add_mul]
      refine M.add_mem (M.mul_mem_right s hy) ?_
      rw [mul_assoc, mul_comm (X x) s]
      exact M.mul_mem_left q (Ideal.mem_colon_span_singleton.mp hs)
    have hdim : krullDim M = max (krullDim M₁) (krullDim M₂) :=
      krullDim_eq_max_of_mul_le le_sup_left (KPolyFinite.le_colon M (X x)) hmul
    have hcod : codim M hne = min (codim M₁ hM₁_ne) (codim M₂ hM₂_ne) :=
      codim_eq_min_of_krullDim_eq_max hne hM₁_ne hM₂_ne hdim
    obtain ⟨hz1, c1, hc1_card, hc1_ne, hc1_eq⟩ := IH M₁ hM₁_gt hM₁_mon hM₁_ne
    obtain ⟨hz2, c2, hc2_card, hc2_ne, hc2_eq⟩ := IH M₂ hcol_gt hM₂_mon hM₂_ne
    have hfin1 : (Function.support (kPoly w M₁)).Finite :=
      kPoly_support_finite w ⟨χ, hχ⟩ M₁ (isHomogeneousIdeal_of_isMonomialIdeal w hM₁_mon)
    have hfin2 : (Function.support (kPoly w M₂)).Finite :=
      kPoly_support_finite w ⟨χ, hχ⟩ M₂ (isHomogeneousIdeal_of_isMonomialIdeal w hM₂_mon)
    have hfin2s : (Function.support (fun γ => kPoly w M₂ (γ - w x))).Finite :=
      hfin2.preimage (f := fun γ => γ - w x) sub_left_injective.injOn
    have hkpoly : kPoly w M = fun γ => kPoly w M₁ γ + kPoly w M₂ (γ - w x) :=
      funext (KPolyFinite.kPoly_sup_colon w ⟨χ, hχ⟩ x M hMh)
    have hkmom : ∀ k, kMoment w M k =
        kMoment w M₁ k + fnMoment (fun γ => kPoly w M₂ (γ - w x)) k := by
      intro k
      rw [kMoment_eq_fnMoment, hkpoly, fnMoment_add hfin1 hfin2s k, ← kMoment_eq_fnMoment]
    have hzero : ∀ k < codim M hne, kMoment w M k = 0 := by
      intro k hk
      rw [hkmom k, hz1 k (by omega),
        fnMoment_shift_eq_zero hfin2 (w x) k (fun j hj => hz2 j (by omega)), add_zero]
    have htop_mom : kMoment w M (codim M hne) =
        kMoment w M₁ (codim M hne) + kMoment w M₂ (codim M hne) := by
      rw [hkmom (codim M hne),
        fnMoment_shift_eq_self hfin2 (w x) (codim M hne) (fun j hj => hz2 j (by omega))]
      rfl
    refine ⟨hzero, ?_⟩
    rcases lt_trichotomy (codim M₁ hM₁_ne) (codim M₂ hM₂_ne) with hlt | heq | hgt
    · have hcm : codim M hne = codim M₁ hM₁_ne := by omega
      refine ⟨c1, fun T hT => (hc1_card T hT).trans hcm.symm, hc1_ne, ?_⟩
      rw [htop_mom, hz2 (codim M hne) (by omega), add_zero, hcm, hc1_eq]
    · have hcm1 : codim M hne = codim M₁ hM₁_ne := by omega
      have hcm2 : codim M hne = codim M₂ hM₂_ne := by omega
      refine ⟨fun T => c1 T + c2 T, ?_, ?_, ?_⟩
      · intro T hT
        dsimp only at hT
        by_cases h1 : c1 T ≠ 0
        · exact (hc1_card T h1).trans hcm1.symm
        · push Not at h1
          have h2 : c2 T ≠ 0 := by omega
          exact (hc2_card T h2).trans hcm2.symm
      · obtain ⟨T, hT⟩ := hc1_ne
        exact ⟨T, by dsimp only; omega⟩
      · rw [htop_mom, smul_add]
        conv_lhs =>
          rw [hcm1, hc1_eq, ← hcm1, hcm2, hc2_eq]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Nat.cast_add, add_smul]
    · have hcm : codim M hne = codim M₂ hM₂_ne := by omega
      refine ⟨c2, fun T hT => (hc2_card T hT).trans hcm.symm, hc2_ne, ?_⟩
      rw [htop_mom, hz1 (codim M hne) (by omega), zero_add, hcm, hc2_eq]

end MonomialIdeals

section InitialIdeal

/-- The set of leading exponents `m.degree f` of the nonzero elements `f` of `I`, for the monomial
order `m`. -/
def inSet (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ ℂ)) : Set (σ →₀ ℕ) :=
  { a | ∃ f ∈ I, f ≠ 0 ∧ m.degree f = a }

/-- The initial ideal of `I` for the monomial order `m`, generated by the leading monomials of its
nonzero elements. -/
noncomputable def inIdeal (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ ℂ)) :
    Ideal (MvPolynomial σ ℂ) :=
  Ideal.span ((fun a => monomial a (1 : ℂ)) '' inSet m I)

omit [Fintype σ] [DecidableEq σ] in
/-- Adding any exponent to a leading exponent of `I` gives a leading exponent of `I`. -/
theorem inSet_add (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ ℂ)) {a : σ →₀ ℕ}
    (ha : a ∈ inSet m I) (b : σ →₀ ℕ) : a + b ∈ inSet m I := by
  obtain ⟨f, hfI, hf0, hdeg⟩ := ha
  have hmb : monomial b (1 : ℂ) ≠ 0 := monomial_eq_zero.not.mpr one_ne_zero
  refine ⟨f * monomial b (1 : ℂ), I.mul_mem_right _ hfI, mul_ne_zero hf0 hmb, ?_⟩
  rw [m.degree_mul hf0 hmb, hdeg]
  simp [m.degree_monomial]

omit [Fintype σ] in
/-- A polynomial lies in the initial ideal of `I` if and only if each of its exponents is a leading
exponent of `I`. -/
theorem mem_inIdeal_iff (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ ℂ))
    (p : MvPolynomial σ ℂ) :
    p ∈ inIdeal m I ↔ ∀ a ∈ p.support, a ∈ inSet m I := by
  constructor
  · intro hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨a, ha, rfl⟩ b hb
      have hba : b = a := by
        rw [mem_support_iff, coeff_monomial] at hb
        by_contra hne
        have hne' : a ≠ b := Ne.symm hne
        simp [hne'] at hb
      exact hba ▸ ha
    · intro a ha; simp at ha
    · intro x y _ _ hx hy a ha
      rw [mem_support_iff, coeff_add] at ha
      by_cases hax : coeff a x ≠ 0
      · exact hx a (mem_support_iff.mpr hax)
      · push Not at hax
        rw [hax, zero_add] at ha
        exact hy a (mem_support_iff.mpr ha)
    · intro r x _ hx a ha
      change a ∈ (r * x).support at ha
      rw [mem_support_iff, coeff_mul] at ha
      obtain ⟨⟨b, c⟩, hbc, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
      have hc : c ∈ x.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
      have hsum : c + b = a := by
        rw [add_comm]
        exact Finset.mem_antidiagonal.mp hbc
      rw [← hsum]
      exact inSet_add m I (hx c hc) b
  · intro hsupp
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun a ha => ?_
    have hsmul : monomial a (coeff a p) = C (coeff a p) * monomial a 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hsmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨a, hsupp a ha, rfl⟩)

omit [Fintype σ] in
/-- The initial ideal is a monomial ideal. -/
theorem isMonomialIdeal_inIdeal (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ ℂ)) :
    IsMonomialIdeal (inIdeal m I) := by
  intro p hp a ha
  rw [mem_inIdeal_iff] at hp ⊢
  intro b hb
  have hba : b = a := by
    rw [mem_support_iff, coeff_monomial] at hb
    by_contra hne
    have hne' : a ≠ b := Ne.symm hne
    simp [hne'] at hb
  exact hba ▸ hp a ha

omit [Fintype σ] in
/-- The initial ideal of a proper ideal is proper. -/
theorem inIdeal_ne_top (m : MonomialOrder σ) {I : Ideal (MvPolynomial σ ℂ)} (hne : I ≠ ⊤) :
    inIdeal m I ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial σ ℂ) ∈ inIdeal m I := htop ▸ Submodule.mem_top
  rw [mem_inIdeal_iff] at h1
  have h0 : (0 : σ →₀ ℕ) ∈ inSet m I := h1 0 (by simp)
  obtain ⟨f, hfI, hf0, hdeg⟩ := h0
  have hfC : f = C (coeff 0 f) := by
    ext a
    by_cases ha : a = 0
    · subst ha; simp
    · rw [coeff_C]
      have ha' : 0 ≠ a := Ne.symm ha
      simp only [ha', ↓reduceIte]
      by_contra hne0
      have hle : m.toSyn a ≤ m.toSyn (m.degree f) := m.le_degree (mem_support_iff.mpr hne0)
      rw [hdeg, map_zero] at hle
      have h0le : (0 : m.syn) ≤ m.toSyn a := bot_le
      have heq : m.toSyn a = 0 := le_antisymm hle h0le
      exact ha (m.toSyn.injective (by simpa using heq))
  have hc0 : coeff 0 f ≠ 0 := by
    intro h0'
    rw [h0', map_zero] at hfC
    exact hf0 hfC
  have hunit : IsUnit f := by
    rw [hfC]
    exact (IsUnit.mk0 (coeff 0 f) hc0).map C
  exact hne (Ideal.eq_top_of_isUnit_mem I hfI hunit)

/-- For a positive grading, a homogeneous ideal and its initial ideal have the same Hilbert
function. In each degree, the monomials that are not leading monomials of `I` form a basis of the
quotient by either ideal. -/
theorem hilb_inIdeal_eq (m : MonomialOrder σ) (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (γ : G →₀ ℤ) :
    hilb w (inIdeal m I) γ = hilb w I γ := by
  classical
  have hfin := ProductAux.finite_weight_fiber w hw γ
  let S : Finset (σ →₀ ℕ) := hfin.toFinset.filter fun a => a ∉ inSet m I
  have hfin_piece : Module.Finite ℂ (gradedPiece w γ) := ProductAux.gradedPiece_finite w hw γ
  have hS_le : ∀ (J : Ideal (MvPolynomial σ ℂ)),
      (∀ f ∈ J, f ≠ 0 → m.degree f ∈ inSet m I) → S.card ≤ hilb w J γ := by
    intro J hJ
    let K := (J.restrictScalars ℂ).comap (gradedPiece w γ).subtype
    let y : S → gradedPiece w γ := fun a =>
      ⟨monomial a.1 1, by
        have ha : Finsupp.weight w a.1 = γ := by
          have hmem := (Finset.mem_filter.mp a.2).1
          exact (Set.Finite.mem_toFinset hfin).mp hmem
        exact ha ▸ KrullAux.monomial_mem_gradedPiece w a.1 1⟩
    let v : S → gradedPiece w γ ⧸ K := fun a => Submodule.Quotient.mk (y a)
    have hv : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmem : (∑ i, c i • y i) ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
        simpa [map_smul, v] using hc
      let f : MvPolynomial σ ℂ := ∑ i : S, c i • monomial i.1 (1 : ℂ)
      have hfJ : f ∈ J := by
        have h' := Submodule.mem_comap.mp hmem
        simpa [f, y] using h'
      have hf0 : f = 0 := by
        by_contra hfne
        have hdeg_in : m.degree f ∈ inSet m I := hJ f hfJ hfne
        have hdeg_supp : m.degree f ∈ f.support := m.degree_mem_support hfne
        have hdeg_S : m.degree f ∈ S := by
          rw [mem_support_iff, coeff_sum] at hdeg_supp
          obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdeg_supp
          simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hi
          have heq : i.1 = m.degree f := by
            by_contra hne'
            simp [hne'] at hi
          exact heq ▸ i.2
        exact (Finset.mem_filter.mp hdeg_S).2 hdeg_in
      intro i
      have hcoeff := congrArg (coeff i.1) hf0
      rw [coeff_sum, coeff_zero] at hcoeff
      simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
      rw [Finset.sum_eq_single i
        (fun b _ hb => by
          have hne' : b.1 ≠ i.1 := fun h => hb (Subtype.ext h)
          simp [hne'])
        (fun h => absurd (Finset.mem_univ i) h)] at hcoeff
      simpa using hcoeff
    have hcard := hv.fintype_card_le_finrank
    rwa [Fintype.card_coe] at hcard
  have hle_I : hilb w I γ ≤ S.card :=
    KrullAux.hilb_le_card m w I hI (inSet m I) (fun _ ha => ha) γ S fun a ha hnot =>
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr ha, hnot⟩
  have hge_I : S.card ≤ hilb w I γ := hS_le I fun f hfI hf0 => ⟨f, hfI, hf0, rfl⟩
  have hle_in : hilb w (inIdeal m I) γ ≤ S.card :=
    KrullAux.hilb_le_card m w (inIdeal m I)
      (isHomogeneousIdeal_of_isMonomialIdeal w (isMonomialIdeal_inIdeal m I)) (inSet m I)
      (fun a ha => ⟨monomial a 1, Ideal.subset_span ⟨a, ha, rfl⟩,
        monomial_eq_zero.not.mpr one_ne_zero, by simp [m.degree_monomial]⟩)
      γ S fun a ha hnot => Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin).mpr ha, hnot⟩
  have hge_in : S.card ≤ hilb w (inIdeal m I) γ :=
    hS_le (inIdeal m I) fun f hfI hf0 =>
      (mem_inIdeal_iff m I f).mp hfI (m.degree f) (m.degree_mem_support hf0)
  omega

/-- **Positivity, and the lowest nonzero moment, for a homogeneous proper ideal.**
For a positive grading `w` and homogeneous proper ideal `I` of `ℂ[σ]` with `c = codim I`:
1. every moment of `kPoly w I` of degree `< c` vanishes;
2. `kMoment w I c ≠ 0`;
3. `mdeg w I = ((-1)^c / c!) • kMoment w I c`;
4. `mdeg w I = ∑_{T ⊆ σ} coeffs(T) • ∏_{m ∈ T} lin (w m)` for some `coeffs : Finset σ → ℕ`
   that is zero on every `T` with `|T| ≠ c`.

This follows from `kMoment_monomial` for the initial ideal of `I`, which has the same Hilbert
function as `I`. For a prime ideal, item 4 is [KM05, Theorem D]. -/
theorem codim_moment_and_positivity (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    (∀ k < codim I hne, kMoment w I k = 0) ∧
    kMoment w I (codim I hne) ≠ 0 ∧
    mdeg w I = ((-1 : ℚ) ^ codim I hne / ((codim I hne).factorial : ℚ)) •
      kMoment w I (codim I hne) ∧
    ∃ coeffs : Finset σ → ℕ,
      (∀ T, coeffs T ≠ 0 → (T.card : WithBot ℕ∞) + krullDim I = Fintype.card σ) ∧
      mdeg w I = ∑ T ∈ (Finset.univ : Finset σ).powerset, (coeffs T : ℚ) • ∏ m ∈ T, lin (w m) := by
  let m := KrullAux.someMonomialOrder σ
  let M := inIdeal m I
  have hM_mon : IsMonomialIdeal M := isMonomialIdeal_inIdeal m I
  have hM_h : IsHomogeneousIdeal w M := isHomogeneousIdeal_of_isMonomialIdeal w hM_mon
  have hM_ne : M ≠ ⊤ := inIdeal_ne_top m hne
  have hhilb : hilb w M = hilb w I := funext (hilb_inIdeal_eq m w hw I hI)
  have hdim : krullDim M = krullDim I := krullDim_eq_of_hilb_eq w hw M I hM_h hI hhilb
  have hcod : codim M hM_ne = codim I hne :=
    codim_eq_of_add_eq M hM_ne (codim I hne) (by rw [hdim, codim_add_krullDim])
  have hkpoly : kPoly w M = kPoly w I := by
    funext γ; unfold kPoly; simp_rw [hhilb]
  have hkmom : ∀ k, kMoment w M k = kMoment w I k := by
    intro k; unfold kMoment; rw [hkpoly]
  obtain ⟨hzero, coeffs, hcard, hcoeff_ne, heq⟩ := kMoment_monomial w hw M hM_mon hM_ne
  rw [hcod] at hzero hcard heq
  simp_rw [hkmom] at hzero heq
  have hmdeg_ne0 :
      ((-1 : ℚ) ^ codim I hne / ((codim I hne).factorial : ℚ)) • kMoment w I (codim I hne) ≠ 0 := by
    rw [heq]
    exact sum_prod_lin_ne_zero w hw coeffs hcoeff_ne
  have hkmom_ne0 : kMoment w I (codim I hne) ≠ 0 := fun h0 => by
    rw [h0, smul_zero] at hmdeg_ne0
    exact hmdeg_ne0 rfl
  have hmdeg : mdeg w I = ((-1 : ℚ) ^ codim I hne / ((codim I hne).factorial : ℚ)) •
      kMoment w I (codim I hne) := mdeg_eq_of_lowest_moment w I (codim I hne) hzero hkmom_ne0
  refine ⟨hzero, hkmom_ne0, hmdeg, coeffs, ?_, hmdeg.trans heq⟩
  intro T hT
  rw [hcard T hT, codim_add_krullDim]

end InitialIdeal

section Additivity

omit [Fintype σ] [DecidableEq σ] in
/-- If a homogeneous proper ideal `I` of `ℂ[σ]` is not prime, there are polynomials `f` and `g`
outside `I` with `f * g ∈ I`, where `f` is homogeneous. In the proof, `f` and `g` are the
homogeneous components outside `I` of largest degree, in a lexicographic order, of two polynomials
whose product is in `I`. The statement records the homogeneity only of `f`. -/
theorem exists_homog_split_of_not_isPrime (w : σ → G →₀ ℤ)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤)
    (hnp : ¬ I.IsPrime) :
    ∃ (d : G →₀ ℤ) (f g : MvPolynomial σ ℂ),
      IsWeightedHomogeneous w f d ∧ f ∉ I ∧ g ∉ I ∧ f * g ∈ I := by
  classical
  have hnot_mul : ¬ (∀ a b : MvPolynomial σ ℂ, a * b ∈ I → a ∈ I ∨ b ∈ I) := fun h =>
    hnp ⟨hne, fun {a b} hab => h a b hab⟩
  push Not at hnot_mul
  obtain ⟨a, b, habI, haI, hbI⟩ := hnot_mul
  let suppA : Finset (G →₀ ℤ) := (weightedHomogeneousComponent_finsupp (w := w) a).toFinset
  let suppB : Finset (G →₀ ℤ) := (weightedHomogeneousComponent_finsupp (w := w) b).toFinset
  let Sa : Finset (G →₀ ℤ) := suppA.filter fun α => weightedHomogeneousComponent w α a ∉ I
  let Sb : Finset (G →₀ ℤ) := suppB.filter fun β => weightedHomogeneousComponent w β b ∉ I
  have hSa : Sa.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply haI
    rw [← finsum_weightedHomogeneousComponent w a,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) a)]
    refine Ideal.sum_mem _ fun α hα => ?_
    by_contra hnot
    have hmem : α ∈ Sa := Finset.mem_filter.mpr ⟨hα, hnot⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty α hmem
  have hSb : Sb.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hbI
    rw [← finsum_weightedHomogeneousComponent w b,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) b)]
    refine Ideal.sum_mem _ fun β hβ => ?_
    by_contra hnot
    have hmem : β ∈ Sb := Finset.mem_filter.mpr ⟨hβ, hnot⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty β hmem
  let G₀ : Finset G := (suppA ∪ suppB).biUnion fun γ => γ.support
  let e : G₀ ≃ Fin G₀.card := G₀.equivFin
  let φ : (G →₀ ℤ) →+ Lex (Fin G₀.card → ℤ) :=
    { toFun := fun γ => toLex fun i => γ (e.symm i).1
      map_zero' := ofLex.injective (by funext i; rfl)
      map_add' := fun x y => ofLex.injective (by funext i; rfl) }
  have hφ_inj : ∀ γ₁ γ₂ : G →₀ ℤ, γ₁.support ⊆ G₀ → γ₂.support ⊆ G₀ →
      φ γ₁ = φ γ₂ → γ₁ = γ₂ := by
    intro γ₁ γ₂ h1 h2 heq
    ext g
    by_cases hg : g ∈ G₀
    · have hval := congrFun (congrArg ofLex heq) (e ⟨g, hg⟩)
      simpa [φ] using hval
    · have hg1 : g ∉ γ₁.support := fun h => hg (h1 h)
      have hg2 : g ∉ γ₂.support := fun h => hg (h2 h)
      rw [Finsupp.notMem_support_iff.mp hg1, Finsupp.notMem_support_iff.mp hg2]
  obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_max_image Sa φ hSa
  obtain ⟨β, hβ_mem, hβ_max⟩ := Finset.exists_max_image Sb φ hSb
  have ha_sum : a = ∑ α' ∈ suppA, weightedHomogeneousComponent w α' a := by
    conv_lhs => rw [← finsum_weightedHomogeneousComponent w a]
    exact finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) a)
  have hb_sum : b = ∑ β' ∈ suppB, weightedHomogeneousComponent w β' b := by
    conv_lhs => rw [← finsum_weightedHomogeneousComponent w b]
    exact finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) b)
  have hcomp_ab : weightedHomogeneousComponent w (α + β) (a * b) =
      ∑ p ∈ (suppA ×ˢ suppB).filter (fun p => p.1 + p.2 = α + β),
        weightedHomogeneousComponent w p.1 a * weightedHomogeneousComponent w p.2 b := by
    conv_lhs => rw [ha_sum, hb_sum, Finset.sum_mul_sum, ← Finset.sum_product', map_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hmul_hom : IsWeightedHomogeneous w
        (weightedHomogeneousComponent w p.1 a * weightedHomogeneousComponent w p.2 b)
        (p.1 + p.2) :=
      (weightedHomogeneousComponent_isWeightedHomogeneous p.1 a).mul
        (weightedHomogeneousComponent_isWeightedHomogeneous p.2 b)
    by_cases hsum : p.1 + p.2 = α + β
    · simp only [hsum, ↓reduceIte]
      rw [← hsum]
      exact hmul_hom.weightedHomogeneousComponent_same
    · simp only [hsum, ↓reduceIte]
      exact hmul_hom.weightedHomogeneousComponent_ne (α + β) (Ne.symm hsum)
  have hαβ_in : (α, β) ∈ (suppA ×ˢ suppB).filter (fun p => p.1 + p.2 = α + β) :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hα_mem).1, (Finset.mem_filter.mp hβ_mem).1⟩, rfl⟩
  have hrest_in : ∑ p ∈ ((suppA ×ˢ suppB).filter (fun p => p.1 + p.2 = α + β)).erase (α, β),
      weightedHomogeneousComponent w p.1 a * weightedHomogeneousComponent w p.2 b ∈ I := by
    refine Ideal.sum_mem _ fun p hp => ?_
    obtain ⟨hne_p, hfilt⟩ := Finset.mem_erase.mp hp
    obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hfilt
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    have hφ_sum : φ p.1 + φ p.2 = φ α + φ β := by
      rw [← map_add, ← map_add, hsum]
    rcases lt_trichotomy (φ α) (φ p.1) with hlt | heq | hgt
    · have hp1_I : weightedHomogeneousComponent w p.1 a ∈ I := by
        by_contra hnot
        have hle := hα_max p.1 (Finset.mem_filter.mpr ⟨hp1, hnot⟩)
        exact not_lt_of_ge hle hlt
      exact Ideal.mul_mem_right _ I hp1_I
    · have h1_eq : p.1 = α := hφ_inj p.1 α
        (Finset.subset_biUnion_of_mem _ (Finset.mem_union_left _ hp1))
        (Finset.subset_biUnion_of_mem _ (Finset.mem_union_left _ (Finset.mem_filter.mp hα_mem).1))
        heq.symm
      have h2_eq : p.2 = β := by
        rw [h1_eq] at hsum
        exact add_left_cancel hsum
      exact absurd (Prod.ext h1_eq h2_eq) hne_p
    · have hβ_lt : φ β < φ p.2 := by
        by_contra hle
        have hle' : φ p.2 ≤ φ β := le_of_not_gt hle
        have hsum_lt : φ p.1 + φ p.2 < φ α + φ β := add_lt_add_of_lt_of_le hgt hle'
        exact hsum_lt.ne hφ_sum
      have hp2_I : weightedHomogeneousComponent w p.2 b ∈ I := by
        by_contra hnot
        have hle := hβ_max p.2 (Finset.mem_filter.mpr ⟨hp2, hnot⟩)
        exact not_lt_of_ge hle hβ_lt
      exact Ideal.mul_mem_left I _ hp2_I
  have htotal_in : weightedHomogeneousComponent w (α + β) (a * b) ∈ I := hI (a * b) habI (α + β)
  rw [hcomp_ab, ← Finset.add_sum_erase _ _ hαβ_in] at htotal_in
  have hprod_in : weightedHomogeneousComponent w α a * weightedHomogeneousComponent w β b ∈ I := by
    have := I.sub_mem htotal_in hrest_in
    rwa [add_sub_cancel_right] at this
  exact ⟨α, weightedHomogeneousComponent w α a, weightedHomogeneousComponent w β b,
    weightedHomogeneousComponent_isWeightedHomogeneous α a,
    (Finset.mem_filter.mp hα_mem).2, (Finset.mem_filter.mp hβ_mem).2, hprod_in⟩

/-- **Additivity of multidegrees** ([KM05, Theorem 1.7.1, weak form]).
For a positive grading `w` and a homogeneous proper ideal `I` of `ℂ[σ]`, there are a finite set `s`
of homogeneous minimal primes `P` of `I` with `krullDim P = krullDim I` and natural numbers `m(P)`
with `mdeg w I = ∑_{P ∈ s} m(P) • mdeg w P`. [KM05] identifies `m(P)` with the multiplicity of the
component, which is not proved here. -/
theorem additivity_multidegree (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) :
    ∃ (s : Finset (Ideal (MvPolynomial σ ℂ))) (m : Ideal (MvPolynomial σ ℂ) → ℕ),
      (∀ P ∈ s, P ∈ I.minimalPrimes ∧ IsHomogeneousIdeal w P ∧ krullDim P = krullDim I) ∧
      mdeg w I = ∑ P ∈ s, (m P : ℚ) • mdeg w P := by
  classical
  revert hI hne
  refine WellFoundedGT.induction
    (motive := fun I => IsHomogeneousIdeal w I → I ≠ ⊤ →
      ∃ (s : Finset (Ideal (MvPolynomial σ ℂ))) (m : Ideal (MvPolynomial σ ℂ) → ℕ),
        (∀ P ∈ s, P ∈ I.minimalPrimes ∧ IsHomogeneousIdeal w P ∧ krullDim P = krullDim I) ∧
        mdeg w I = ∑ P ∈ s, (m P : ℚ) • mdeg w P)
    I ?_
  intro I IH hI hne
  by_cases hP : I.IsPrime
  · refine ⟨{I}, fun _ => 1, ?_, by simp⟩
    intro P hPI
    rw [Finset.mem_singleton.mp hPI]
    exact ⟨mem_minimalPrimes_of_krullDim_eq hP le_rfl rfl, hI, rfl⟩
  · obtain ⟨χ, hχ⟩ := hw
    obtain ⟨d, f, g, hf, hfI, hgI, hfgI⟩ := exists_homog_split_of_not_isPrime w hI hne hP
    have hf_ne0 : f ≠ 0 := fun h0 => hfI (h0 ▸ I.zero_mem)
    have hd_pos : 0 < χ d := by
      have hne_supp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        exact hf_ne0 (support_eq_empty.mp h0)
      obtain ⟨a, ha⟩ := hne_supp
      have hwa : Finsupp.weight w a = d := hf (mem_support_iff.mp ha)
      by_cases ha0 : a = 0
      · exfalso
        have hd0 : d = 0 := by rw [← hwa, ha0, map_zero]
        have hfC : f = C (coeff 0 f) := by
          ext b
          by_cases hb : b = 0
          · subst hb; simp
          · rw [coeff_C]
            have hb' : 0 ≠ b := Ne.symm hb
            simp only [hb', ↓reduceIte]
            by_contra hnb
            have hwb : Finsupp.weight w b = 0 := hd0 ▸ hf hnb
            obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hb
            have hle : (b x : ℤ) ≤ χ (Finsupp.weight w b) := KrullAux.le_chi_weight χ w hχ b x
            rw [hwb, map_zero] at hle
            have hpos : 0 < b x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
            omega
        have hc0 : coeff 0 f ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hfC
          exact hf_ne0 hfC
        have hunit : IsUnit f := by
          rw [hfC]
          exact (IsUnit.mk0 (coeff 0 f) hc0).map C
        exact hgI (by
          rcases hunit with ⟨u, rfl⟩
          have hmem := I.mul_mem_left (↑u⁻¹) hfgI
          rwa [← mul_assoc, Units.inv_mul, one_mul] at hmem)
      · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr ha0
        have hle := KrullAux.le_chi_weight χ w hχ a x
        rw [hwa] at hle
        have hpos : 0 < a x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        omega
    let I₁ : Ideal (MvPolynomial σ ℂ) := I ⊔ Ideal.span {f}
    let I₂ : Ideal (MvPolynomial σ ℂ) := I.colon (Ideal.span {f})
    have hI₁_gt : I < I₁ := lt_of_le_of_ne le_sup_left fun heq =>
      hfI (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
    have hI₂_gt : I < I₂ := lt_of_le_of_ne (KPolyFinite.le_colon I f) fun heq =>
      hgI (by
        have hg2 : g ∈ I₂ := by
          rw [Ideal.mem_colon_span_singleton, mul_comm]
          exact hfgI
        rwa [← heq] at hg2)
    have hI₁_h : IsHomogeneousIdeal w I₁ := KPolyFinite.isHomogeneousIdeal_sup_span w hI hf
    have hI₂_h : IsHomogeneousIdeal w I₂ := KPolyFinite.isHomogeneousIdeal_colon w hI hf
    have hI₁_ne : I₁ ≠ ⊤ := sup_span_ne_top_of_chi_pos w χ hχ hI hne hf hd_pos
    have hI₂_ne : I₂ ≠ ⊤ := fun htop => by
      have h1 : (1 : MvPolynomial σ ℂ) ∈ I₂ := htop ▸ Submodule.mem_top
      rw [Ideal.mem_colon_span_singleton, one_mul] at h1
      exact hfI h1
    have hmul : I₁ * I₂ ≤ I := by
      rw [Ideal.mul_le]
      intro r hr s hs
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hr
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      rw [add_mul]
      refine I.add_mem (I.mul_mem_right s hy) ?_
      rw [mul_assoc, mul_comm f s]
      exact I.mul_mem_left q (Ideal.mem_colon_span_singleton.mp hs)
    have hdim : krullDim I = max (krullDim I₁) (krullDim I₂) :=
      krullDim_eq_max_of_mul_le le_sup_left (KPolyFinite.le_colon I f) hmul
    have hcod : codim I hne = min (codim I₁ hI₁_ne) (codim I₂ hI₂_ne) :=
      codim_eq_min_of_krullDim_eq_max hne hI₁_ne hI₂_ne hdim
    obtain ⟨s₁, m₁, hs₁, hm₁⟩ := IH I₁ hI₁_gt hI₁_h hI₁_ne
    obtain ⟨s₂, m₂, hs₂, hm₂⟩ := IH I₂ hI₂_gt hI₂_h hI₂_ne
    obtain ⟨_, _, hmdegI, _⟩ := codim_moment_and_positivity w ⟨χ, hχ⟩ I hI hne
    obtain ⟨hz1, _, hmdeg1, _⟩ := codim_moment_and_positivity w ⟨χ, hχ⟩ I₁ hI₁_h hI₁_ne
    obtain ⟨hz2, _, hmdeg2, _⟩ := codim_moment_and_positivity w ⟨χ, hχ⟩ I₂ hI₂_h hI₂_ne
    have hfin1 : (Function.support (kPoly w I₁)).Finite :=
      kPoly_support_finite w ⟨χ, hχ⟩ I₁ hI₁_h
    have hfin2 : (Function.support (kPoly w I₂)).Finite :=
      kPoly_support_finite w ⟨χ, hχ⟩ I₂ hI₂_h
    have hfin2s : (Function.support (fun γ => kPoly w I₂ (γ - d))).Finite :=
      hfin2.preimage (f := fun γ => γ - d) sub_left_injective.injOn
    have hkpoly : kPoly w I = fun γ => kPoly w I₁ γ + kPoly w I₂ (γ - d) :=
      funext (kPoly_sup_colon_homog w ⟨χ, hχ⟩ I hI f d hf)
    have htop_mom : kMoment w I (codim I hne) =
        kMoment w I₁ (codim I hne) + kMoment w I₂ (codim I hne) := by
      rw [kMoment_eq_fnMoment, hkpoly, fnMoment_add hfin1 hfin2s (codim I hne),
        fnMoment_shift_eq_self hfin2 d (codim I hne) (fun j hj => hz2 j (by omega))]
      rfl
    have hdim1_eq : codim I hne = codim I₁ hI₁_ne → krullDim I₁ = krullDim I := by
      intro hceq
      have h1 := codim_add_krullDim I hne
      have h2 := codim_add_krullDim I₁ hI₁_ne
      rw [krullDim_eq_krullDimNat I hne] at h1 ⊢
      rw [krullDim_eq_krullDimNat I₁ hI₁_ne] at h2 ⊢
      have h1' : codim I hne + krullDimNat I hne = Fintype.card σ := by exact_mod_cast h1
      have h2' : codim I₁ hI₁_ne + krullDimNat I₁ hI₁_ne = Fintype.card σ := by exact_mod_cast h2
      have : krullDimNat I₁ hI₁_ne = krullDimNat I hne := by omega
      exact_mod_cast this
    have hdim2_eq : codim I hne = codim I₂ hI₂_ne → krullDim I₂ = krullDim I := by
      intro hceq
      have h1 := codim_add_krullDim I hne
      have h2 := codim_add_krullDim I₂ hI₂_ne
      rw [krullDim_eq_krullDimNat I hne] at h1 ⊢
      rw [krullDim_eq_krullDimNat I₂ hI₂_ne] at h2 ⊢
      have h1' : codim I hne + krullDimNat I hne = Fintype.card σ := by exact_mod_cast h1
      have h2' : codim I₂ hI₂_ne + krullDimNat I₂ hI₂_ne = Fintype.card σ := by exact_mod_cast h2
      have : krullDimNat I₂ hI₂_ne = krullDimNat I hne := by omega
      exact_mod_cast this
    rcases lt_trichotomy (codim I₁ hI₁_ne) (codim I₂ hI₂_ne) with hlt | heq | hgt
    · have hcm : codim I hne = codim I₁ hI₁_ne := by omega
      have hkd : krullDim I₁ = krullDim I := hdim1_eq hcm
      refine ⟨s₁, m₁, ?_, ?_⟩
      · intro P hP1
        obtain ⟨hmin1, hPh, hPdim⟩ := hs₁ P hP1
        have hPdimI : krullDim P = krullDim I := hPdim.trans hkd
        exact ⟨mem_minimalPrimes_of_krullDim_eq hmin1.1.1 (le_sup_left.trans hmin1.1.2) hPdimI,
          hPh, hPdimI⟩
      · rw [hmdegI, htop_mom, hz2 (codim I hne) (by omega), add_zero, hcm, ← hmdeg1, hm₁]
    · have hcm1 : codim I hne = codim I₁ hI₁_ne := by omega
      have hcm2 : codim I hne = codim I₂ hI₂_ne := by omega
      have hkd1 : krullDim I₁ = krullDim I := hdim1_eq hcm1
      have hkd2 : krullDim I₂ = krullDim I := hdim2_eq hcm2
      refine ⟨s₁ ∪ s₂, fun P => (if P ∈ s₁ then m₁ P else 0) + (if P ∈ s₂ then m₂ P else 0),
        ?_, ?_⟩
      · intro P hPu
        rcases Finset.mem_union.mp hPu with hP1 | hP2
        · obtain ⟨hmin1, hPh, hPdim⟩ := hs₁ P hP1
          have hPdimI : krullDim P = krullDim I := hPdim.trans hkd1
          exact ⟨mem_minimalPrimes_of_krullDim_eq hmin1.1.1 (le_sup_left.trans hmin1.1.2) hPdimI,
            hPh, hPdimI⟩
        · obtain ⟨hmin2, hPh, hPdim⟩ := hs₂ P hP2
          have hPdimI : krullDim P = krullDim I := hPdim.trans hkd2
          exact ⟨mem_minimalPrimes_of_krullDim_eq hmin2.1.1
            ((KPolyFinite.le_colon I f).trans hmin2.1.2) hPdimI, hPh, hPdimI⟩
      · have hsum_mdeg : mdeg w I = mdeg w I₁ + mdeg w I₂ := by
          rw [hmdegI, htop_mom, smul_add]
          conv_lhs => rw [hcm1, ← hmdeg1, ← hcm1, hcm2, ← hmdeg2]
        rw [hsum_mdeg, hm₁, hm₂]
        have h1 : ∑ P ∈ s₁ ∪ s₂, ((if P ∈ s₁ then m₁ P else 0 : ℕ) : ℚ) • mdeg w P =
            ∑ P ∈ s₁, (m₁ P : ℚ) • mdeg w P := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun P hP => by simp [hP]
          · intro P _ hP; simp [hP]
        have h2 : ∑ P ∈ s₁ ∪ s₂, ((if P ∈ s₂ then m₂ P else 0 : ℕ) : ℚ) • mdeg w P =
            ∑ P ∈ s₂, (m₂ P : ℚ) • mdeg w P := by
          rw [← Finset.sum_subset Finset.subset_union_right]
          · refine Finset.sum_congr rfl fun P hP => by simp [hP]
          · intro P _ hP; simp [hP]
        rw [← h1, ← h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Nat.cast_add, add_smul]
    · have hcm : codim I hne = codim I₂ hI₂_ne := by omega
      have hkd : krullDim I₂ = krullDim I := hdim2_eq hcm
      refine ⟨s₂, m₂, ?_, ?_⟩
      · intro P hP2
        obtain ⟨hmin2, hPh, hPdim⟩ := hs₂ P hP2
        have hPdimI : krullDim P = krullDim I := hPdim.trans hkd
        exact ⟨mem_minimalPrimes_of_krullDim_eq hmin2.1.1
          ((KPolyFinite.le_colon I f).trans hmin2.1.2) hPdimI, hPh, hPdimI⟩
      · rw [hmdegI, htop_mom, hz1 (codim I hne) (by omega), zero_add, hcm, ← hmdeg2, hm₂]

end Additivity

end MultidegreeProofs

end Geo
