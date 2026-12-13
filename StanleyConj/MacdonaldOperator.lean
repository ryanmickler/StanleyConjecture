import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Tuple.Sort
import StanleyConj.Vandermonde
import StanleyConj.MonomialBasis

/-!
# Macdonald's operators `D_n^r`

This file defines Macdonald's operators `D_n^r` on polynomials in `n` variables and proves that
`D_n^r` maps symmetric polynomials to symmetric polynomials, is triangular for the dominance order
on the monomial symmetric polynomials, and has the diagonal entries of Macdonald VI (3.8), (3.10).
It is used by `MacdonaldExistence.lean` and `KernelIdentity.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI §3,
(3.1)–(3.10), pp. 315–317.

The variables `X 0, …, X (n-1)` are Macdonald's
`x_1, …, x_n`, `δ = (n - 1, …, 1, 0)` is `rhoVec n`, and `a_δ = Π_{i < j} (X i - X j)` is
`vandermondeProd n F`.

* `shiftOp u I` is `T_{u, x_I} = Π_{i ∈ I} T_{u, x_i}` (VI (3.1)).
* `macDNum n r q t f = Σ_{|I| = r} (T_{t, x_I} a_δ) (T_{q, x_I} f)`. By VI (3.4)_r and the first
  line of (3.5)_r, `A_I(x; t) = a_δ⁻¹ T_{t, x_I} a_δ`, so this is `a_δ D_n^r f`.
* `macD n r q t f` is `D_n^r f`: the quotient of `macDNum n r q t f` by `a_δ` if `a_δ` divides
  it, and `0` otherwise. For symmetric `f`, `a_δ` divides it over every field
  (`vandermondeProd_dvd_macDNum`), so `macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd` has no hypothesis on the
  characteristic. For `i < j`, the summands for `I` and `(i j)(I)` cancel under `X i ↦ X j`, and
  the summand for `I = (i j)(I)` vanishes there because `T_{t, x_I} (X i - X j)` does.
* `macDLin n r q t` is `D_n^r` as an `F`-linear endomorphism of the symmetric polynomials.

The triangularity VI (3.7)–(3.10) is proved in coefficient form
(`macdonald1995_vi_eq_3_7_macd_triangular`, `macdonald1995_vi_eq_3_8_macd_diagonal_coeff`, `macdonald1995_vi_eq_3_10_macd_one_eigenvalue`).
The proof uses monomial coefficients instead of the Schur functions of VI (3.6). For
`d L : Fin n → ℕ`, `IsDom d L` says that `Σ_i d i = Σ_i L i` and that every sum of `k` entries of
`d` is at most `L 0 + ⋯ + L (k-1)`.

1. Every monomial of `a_δ` is a rearrangement of `x^δ`, and the coefficient of `x^δ` is `± 1`
   (the Leibniz expansion of `det (X i ^ j)`).
2. Every monomial `x^d` of `a_δ D_n^r m_λ` has `IsDom d (λ + δ)`.
3. If `D` is symmetric and every monomial `x^d` of `a_δ D` has `IsDom d (L + δ)`, then every
   monomial `x^d` of `D` has `IsDom d L`. Otherwise, take a monomial `x^μ` of `D` with `μ`
   decreasing, `¬ IsDom μ L` and `Σ_i μ_i^2` maximal. For every other pair of monomials `x^e` of
   `a_δ` and `x^d` of `D` with `e + d = μ + δ`, the rearrangement inequality gives
   `Σ_i d_i^2 > Σ_i μ_i^2`, so the coefficient of `x^{μ + δ}` in `a_δ D` is `± 1` times the
   coefficient of `x^μ` in `D`.
4. Comparing the coefficients of `x^{λ + δ}` in `a_δ D_n^r m_λ` and in `macDNum n r q t m_λ`
   gives the eigenvalue.
-/

open Finset Equiv MvPolynomial

noncomputable section

namespace SymFun

variable {F : Type*} [Field F] {n : ℕ}

/-! ### The shift operators -/

/-- The shift operator `T_{u, x_I} = Π_{i ∈ I} T_{u, x_i}` of Macdonald VI (3.1): it sends `X i`
to `u X i` for `i ∈ I` and fixes `X i` for `i ∉ I`. -/
def shiftOp (u : F) (I : Finset (Fin n)) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F :=
  aeval fun i => if i ∈ I then C u * X i else X i

/-- `T_{u, x_I}` sends `X i` to `u X i` if `i ∈ I` and to `X i` otherwise. -/
theorem shiftOp_X (u : F) (I : Finset (Fin n)) (i : Fin n) :
    shiftOp u I (X i) = if i ∈ I then C u * X i else X i :=
  aeval_X _ _

theorem shiftOp_monomial (u : F) (I : Finset (Fin n)) (d : Fin n →₀ ℕ) (a : F) :
    shiftOp u I (monomial d a) = monomial d (u ^ (∑ i ∈ I, d i) * a) := by
  have h1 : ∀ i : Fin n, (if i ∈ I then C u * X i else X i) ^ d i =
      C (if i ∈ I then u ^ d i else 1) * (X i : MvPolynomial (Fin n) F) ^ d i := by
    intro i
    split_ifs <;> simp [mul_pow]
  rw [shiftOp, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [h1, prod_mul_distrib, ← map_prod, prod_ite_mem, univ_inter, prod_pow_eq_pow_sum]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), algebraMap_eq, ← mul_assoc,
    ← map_mul, mul_comm a]

/-- The coefficient of `x^e` in `T_{u, x_I} p` is `u^{Σ_{i ∈ I} e_i}` times the coefficient of
`x^e` in `p`. -/
theorem coeff_shiftOp (u : F) (I : Finset (Fin n)) (p : MvPolynomial (Fin n) F)
    (e : Fin n →₀ ℕ) : coeff e (shiftOp u I p) = u ^ (∑ i ∈ I, e i) * coeff e p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [shiftOp_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p p' hp hp' => rw [map_add, coeff_add, coeff_add, hp, hp', mul_add]

/-- `rename σ ∘ T_{u, x_I} = T_{u, x_{σ(I)}} ∘ rename σ`. -/
theorem rename_shiftOp (σ : Perm (Fin n)) (u : F) (I : Finset (Fin n))
    (p : MvPolynomial (Fin n) F) :
    rename σ (shiftOp u I p) = shiftOp u (I.map σ.toEmbedding) (rename σ p) := by
  have h : (rename σ).comp (shiftOp u I) =
      (shiftOp u (I.map σ.toEmbedding)).comp (rename (R := F) σ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, shiftOp_X, rename_X, mem_map_equiv, symm_apply_apply]
    split_ifs <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F => φ p) h

/-! ### The numerator `a_δ D_n^r f` -/

/-- The numerator `Σ_{|I| = r} (T_{t, x_I} a_δ) (T_{q, x_I} f)`, the sum over the `r`-element
subsets `I` of the variables. By Macdonald VI (3.4)_r and the first line of (3.5)_r,
`A_I(x; t) = a_δ⁻¹ T_{t, x_I} a_δ`, so this is `a_δ D_n^r f`. -/
def macDNum (n r : ℕ) (q t : F) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
    shiftOp t I (vandermondeProd n F) * shiftOp q I f

theorem macDNum_add (r : ℕ) (q t : F) (f g : MvPolynomial (Fin n) F) :
    macDNum n r q t (f + g) = macDNum n r q t f + macDNum n r q t g := by
  simp only [macDNum, map_add, mul_add, sum_add_distrib]

theorem macDNum_smul (r : ℕ) (q t c : F) (f : MvPolynomial (Fin n) F) :
    macDNum n r q t (c • f) = c • macDNum n r q t f := by
  simp only [macDNum, map_smul, mul_smul_comm, smul_sum]

/-- For symmetric `f`, `rename σ` sends the summand of `macDNum` for the set `I` to `sign σ`
times the summand for `σ(I)`. -/
theorem rename_macDNum_summand {f : MvPolynomial (Fin n) F} (hf : f.IsSymmetric)
    (σ : Perm (Fin n)) (q t : F) (I : Finset (Fin n)) :
    rename σ (shiftOp t I (vandermondeProd n F) * shiftOp q I f) =
      (Perm.sign σ : ℤ) • (shiftOp t (I.map σ.toEmbedding) (vandermondeProd n F) *
        shiftOp q (I.map σ.toEmbedding) f) := by
  rw [map_mul, rename_shiftOp, rename_shiftOp, vandermondeProd_isAntisymmetric σ, hf σ,
    map_zsmul, smul_mul_assoc]

/-- If `f` is symmetric, then `macDNum n r q t f` is antisymmetric. -/
theorem isAntisymmetric_macDNum {r : ℕ} {q t : F} {f : MvPolynomial (Fin n) F}
    (hf : f.IsSymmetric) : IsAntisymmetric (macDNum n r q t f) := by
  intro σ
  rw [macDNum, map_sum, smul_sum]
  simp only [rename_macDNum_summand hf]
  let g : Finset (Fin n) → MvPolynomial (Fin n) F := fun J =>
    (Perm.sign σ : ℤ) • (shiftOp t J (vandermondeProd n F) * shiftOp q J f)
  have h := Finset.sum_map ((univ : Finset (Fin n)).powersetCard r)
    (Finset.mapEmbedding σ.toEmbedding).toEmbedding g
  rw [← powersetCard_map, map_univ_equiv] at h
  simpa only [g, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply] using h.symm

/-! ### Divisibility by `a_δ` in every characteristic -/

/-- If `p` vanishes under `X i ↦ X j` for all `i < j`, then `a_δ ∣ p`. -/
theorem vandermondeProd_dvd_of_rename_replaceVar {p : MvPolynomial (Fin n) F}
    (hp : ∀ i j : Fin n, i < j → rename (replaceVar i j) p = 0) : vandermondeProd n F ∣ p := by
  have hV : vandermondeProd n F =
      ∏ x ∈ (univ : Finset (Fin n)).sigma (fun i => Ioi i), (X x.1 - X x.2) :=
    prod_sigma' univ (fun i => Ioi i) (fun i j => (X i - X j : MvPolynomial (Fin n) F))
  rw [hV]
  refine prod_X_sub_X_dvd (κ := (_ : Fin n) × Fin n) (fun x => x.1) (fun x => x.2) _ ?_ p ?_
  · rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy h
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx hy
    obtain ⟨rfl, rfl⟩ := replaceVar_eq_replaceVar_imp hx hy h
    rfl
  · intro x hx
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    exact hp _ _ hx

/-- For `i < j` and `i ∈ I ↔ j ∈ I`, `T_{t, x_I} a_δ` vanishes under `X i ↦ X j`: its factor
`T_{t, x_I} (X i - X j)` does. -/
theorem rename_replaceVar_shiftOp_vandermondeProd {i j : Fin n} (hij : i < j)
    {I : Finset (Fin n)} (hI : i ∈ I ↔ j ∈ I) (t : F) :
    rename (replaceVar i j) (shiftOp t I (vandermondeProd n F)) = 0 := by
  rw [vandermondeProd, map_prod, map_prod]
  refine prod_eq_zero (mem_univ i) ?_
  rw [map_prod, map_prod]
  refine prod_eq_zero (mem_Ioi.mpr hij) ?_
  have hi : replaceVar i j i = j := if_pos rfl
  have hj : replaceVar i j j = j := by unfold replaceVar; split_ifs <;> simp_all
  simp only [map_sub, shiftOp_X]
  by_cases h : i ∈ I
  · rw [if_pos h, if_pos (hI.mp h)]
    simp [hi, hj]
  · rw [if_neg h, if_neg (mt hI.mpr h)]
    simp [hi, hj]

/-- If `f` is symmetric, then `macDNum n r q t f` vanishes under `X i ↦ X j` for `i < j`. The
summands for `I` and `(i j)(I)` cancel, and the summand for `I = (i j)(I)` vanishes. No
assumption on the characteristic of `F` is needed. -/
theorem rename_replaceVar_macDNum {r : ℕ} {q t : F} {f : MvPolynomial (Fin n) F}
    (hf : f.IsSymmetric) {i j : Fin n} (hij : i < j) :
    rename (replaceVar i j) (macDNum n r q t f) = 0 := by
  rw [macDNum, map_sum]
  refine Finset.sum_involution (fun I _ => I.map (swap i j).toEmbedding) ?_ ?_ ?_ ?_
  · intro I _
    have h := rename_macDNum_summand hf (swap i j) q t I
    rw [Perm.sign_swap hij.ne, Units.val_neg, Units.val_one, neg_one_zsmul] at h
    rw [← neg_eq_iff_eq_neg.mpr h, map_neg, rename_rename, replaceVar_comp_swap,
      add_neg_cancel]
  · intro I _ hne heq
    apply hne
    have heq' : I.map (swap i j).toEmbedding = I := heq
    have hI : i ∈ I ↔ j ∈ I := by
      constructor
      · intro hi
        have h := mem_map_of_mem (swap i j).toEmbedding hi
        rw [heq'] at h
        simpa using h
      · intro hj
        have h := mem_map_of_mem (swap i j).toEmbedding hj
        rw [heq'] at h
        simpa using h
    rw [map_mul, rename_replaceVar_shiftOp_vandermondeProd hij hI, zero_mul]
  · intro I hI
    rw [mem_powersetCard] at hI ⊢
    exact ⟨subset_univ _, (card_map _).trans hI.2⟩
  · intro I _
    show (I.map (swap i j).toEmbedding).map (swap i j).toEmbedding = I
    rw [Finset.map_map]
    convert map_refl (s := I)
    ext k
    simp

/-- If `f` is symmetric, then `a_δ` divides `macDNum n r q t f`, over every field. -/
theorem vandermondeProd_dvd_macDNum {r : ℕ} {q t : F} {f : MvPolynomial (Fin n) F}
    (hf : f.IsSymmetric) : vandermondeProd n F ∣ macDNum n r q t f :=
  vandermondeProd_dvd_of_rename_replaceVar fun _ _ hij => rename_replaceVar_macDNum hf hij

/-! ### The operators `D_n^r` -/

open Classical in
/-- Macdonald's operator `D_n^r` (VI (3.3), (3.4)_r). For symmetric `f` it is the unique
polynomial with `a_δ · D_n^r f = macDNum n r q t f` (`macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd`). If `a_δ` does not
divide `macDNum n r q t f`, then `f` is not symmetric, and `macD n r q t f = 0`. -/
def macD (n r : ℕ) (q t : F) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  if h : vandermondeProd n F ∣ macDNum n r q t f then Classical.choose h else 0

/-- `a_δ · D_n^r f = Σ_{|I| = r} (T_{t, x_I} a_δ) (T_{q, x_I} f)` for symmetric `f`
(Macdonald VI (3.4)_r with the first line of (3.5)_r, pp. 315–316). The book defines `D_n^r` by
(3.4)_r with the coefficients `A_I(x; t)` of (3.5)_r, and the first line of (3.5)_r writes
`A_I(x; t) = a_δ⁻¹ T_{t, x_I} a_δ`. Here `D_n^r` is defined by `macD`, and this identity says that
`macD` agrees with the book's operator on symmetric `f`. -/
theorem macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd {r : ℕ} {q t : F} {f : MvPolynomial (Fin n) F}
    (hf : f.IsSymmetric) : vandermondeProd n F * macD n r q t f = macDNum n r q t f := by
  have h := vandermondeProd_dvd_macDNum (r := r) (q := q) (t := t) hf
  rw [macD, dif_pos h]
  exact (Classical.choose_spec h).symm

/-- For symmetric `f`, if `a_δ g = macDNum n r q t f`, then `D_n^r f = g`. -/
theorem macD_eq_of_mul_eq {r : ℕ} {q t : F} {f g : MvPolynomial (Fin n) F}
    (hf : f.IsSymmetric) (hg : vandermondeProd n F * g = macDNum n r q t f) :
    macD n r q t f = g :=
  mul_left_cancel₀ vandermondeProd_ne_zero ((macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf).trans hg.symm)

/-- `D_n^r` maps symmetric polynomials to symmetric polynomials (Macdonald VI §3, p. 316, the
sentence after (3.5)_r, which has no number). Proof: `macDNum` is antisymmetric
(`isAntisymmetric_macDNum`), and `a_δ · D_n^r f` is `macDNum` by
`macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd`. -/
theorem macdonald1995_vi_sec_3_macd_preserves_symmetric {r : ℕ} {q t : F} {f : MvPolynomial (Fin n) F} (hf : f.IsSymmetric) :
    (macD n r q t f).IsSymmetric :=
  isSymmetric_of_isAntisymmetric_of_eq_mul (isAntisymmetric_macDNum hf)
    (macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf).symm

/-- For symmetric `f` and `g`, `D_n^r (f + g) = D_n^r f + D_n^r g`. -/
theorem macD_add {r : ℕ} {q t : F} {f g : MvPolynomial (Fin n) F} (hf : f.IsSymmetric)
    (hg : g.IsSymmetric) : macD n r q t (f + g) = macD n r q t f + macD n r q t g :=
  macD_eq_of_mul_eq (hf.add hg) (by
    rw [mul_add, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hg, macDNum_add])

/-- For symmetric `f` and `c ∈ F`, `D_n^r (c f) = c D_n^r f`. -/
theorem macD_smul {r : ℕ} {q t : F} (c : F) {f : MvPolynomial (Fin n) F} (hf : f.IsSymmetric) :
    macD n r q t (c • f) = c • macD n r q t f :=
  macD_eq_of_mul_eq (hf.smul c) (by
    rw [mul_smul_comm, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf, macDNum_smul])

/-- `D_n^r` as an `F`-linear endomorphism of the symmetric polynomials in `n` variables. -/
def macDLin (n r : ℕ) (q t : F) :
    symmetricSubalgebra (Fin n) F →ₗ[F] symmetricSubalgebra (Fin n) F where
  toFun f := ⟨macD n r q t f, macdonald1995_vi_sec_3_macd_preserves_symmetric f.2⟩
  map_add' f g := Subtype.ext (macD_add f.2 g.2)
  map_smul' c f := Subtype.ext (macD_smul c f.2)

/-- The linear endomorphism `macDLin n r q t` acts on a symmetric polynomial `f` as `D_n^r f`. -/
theorem coe_macDLin_apply (r : ℕ) (q t : F) (f : symmetricSubalgebra (Fin n) F) :
    (macDLin n r q t f : MvPolynomial (Fin n) F) = macD n r q t f := rfl

/-! ### The monomials of `a_δ` -/

/-- The exponent vector `δ = (n - 1, n - 2, …, 1, 0)`, 0-indexed: `rhoVec n i = n - 1 - i`. -/
def rhoVec (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => n - 1 - i

/-- The entry of `δ` at the index `i` (from `0`) is `n - 1 - i`. -/
theorem rhoVec_apply (i : Fin n) : rhoVec n i = n - 1 - i := rfl

/-- `δ = (n - 1, …, 1, 0)` is weakly decreasing. -/
theorem rhoVec_antitone : Antitone (rhoVec n) := fun a b hab => by
  simp only [rhoVec_apply]
  have : (a : ℕ) ≤ b := hab
  omega

/-- The exponent `k ↦ σ⁻¹ k` of the term `Π_i X (σ i) ^ i` of the Leibniz expansion of
`det (X i ^ j)`. -/
def leibnizExp (σ : Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => (σ.symm k : ℕ)

theorem prod_X_pow_perm (σ : Perm (Fin n)) :
    ∏ i, (X (σ i) : MvPolynomial (Fin n) F) ^ (i : ℕ) = monomial (leibnizExp σ) 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_1, one_mul]
  have h := Equiv.prod_comp σ (fun k => (X k : MvPolynomial (Fin n) F) ^ (σ.symm k : ℕ))
  simp only [symm_apply_apply] at h
  rw [h]
  rfl

theorem coeff_det_vandermonde (d : Fin n →₀ ℕ) :
    coeff d (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin n) F)).det =
      ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • (if leibnizExp σ = d then (1 : F) else 0) := by
  rw [Matrix.det_apply, coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [Matrix.vandermonde_apply, prod_X_pow_perm, Units.smul_def, coeff_smul,
    coeff_monomial]

/-- The coefficient of `x^d` in `a_δ` is `(-1)^{n(n-1)/2} Σ_σ sign(σ)`, the sum over the
permutations `σ` with `leibnizExp σ = d`. -/
theorem coeff_vandermondeProd (d : Fin n →₀ ℕ) :
    coeff d (vandermondeProd n F) = (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : F)) *
      ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • (if leibnizExp σ = d then (1 : F) else 0) := by
  rw [vandermondeProd_eq_mul_det, ← coeff_det_vandermonde,
    show (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : MvPolynomial (Fin n) F)) =
      C (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : F)) by simp only [map_prod, map_neg, map_one],
    coeff_C_mul]

/-- Every monomial `x^e` of `a_δ` is a rearrangement of `x^δ`. -/
theorem exists_perm_of_coeff_vandermondeProd_ne_zero {e : Fin n →₀ ℕ}
    (h : coeff e (vandermondeProd n F) ≠ 0) : ∃ w : Perm (Fin n), ∀ i, e i = rhoVec n (w i) := by
  rw [coeff_vandermondeProd] at h
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have he : leibnizExp σ = e := by
    by_contra hne
    rw [if_neg hne, smul_zero] at hσ
    exact hσ rfl
  refine ⟨σ.symm.trans Fin.revPerm, fun i => ?_⟩
  rw [← he]
  simp only [leibnizExp, Finsupp.coe_equivFunOnFinite_symm, rhoVec_apply, trans_apply,
    Fin.revPerm_apply, Fin.val_rev]
  have := (σ.symm i).isLt
  omega

theorem leibnizExp_eq_rhoVec_iff (σ : Perm (Fin n)) : leibnizExp σ = rhoVec n ↔ σ = Fin.revPerm := by
  constructor
  · intro h
    rw [← Fin.revPerm_symm, ← symm_symm σ]
    congr 1
    ext k
    have hk := congrArg (fun d : Fin n →₀ ℕ => d k) h
    simp only [leibnizExp, Finsupp.coe_equivFunOnFinite_symm, rhoVec_apply] at hk
    simp only [Fin.revPerm_apply, Fin.val_rev, hk]
    omega
  · rintro rfl
    ext k
    simp only [leibnizExp, Finsupp.coe_equivFunOnFinite_symm, rhoVec_apply,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
    omega

/-- The coefficient of `x^δ` in `a_δ` is a unit `± 1`, hence nonzero. -/
theorem coeff_rhoVec_vandermondeProd_ne_zero : coeff (rhoVec n) (vandermondeProd n F) ≠ 0 := by
  rw [coeff_vandermondeProd, sum_eq_single Fin.revPerm]
  · rw [if_pos ((leibnizExp_eq_rhoVec_iff _).mpr rfl)]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ =>
      neg_ne_zero.mpr one_ne_zero) ?_
    rcases Int.units_eq_one_or (Perm.sign (Fin.revPerm : Perm (Fin n))) with h | h <;> simp [h]
  · intro σ _ hσ
    rw [if_neg (fun h => hσ ((leibnizExp_eq_rhoVec_iff σ).mp h)), smul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-! ### Dominance for exponent vectors -/

/-- The first `k` indices, `{i : Fin n | i < k}`. -/
def initSeg (n k : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < k

theorem map_val_initSeg {k : ℕ} (hk : k ≤ n) : (initSeg n k).map Fin.valEmbedding = range k := by
  ext m
  simp only [initSeg, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hm
    exact ⟨⟨m, by omega⟩, hm, rfl⟩

/-- For `k ≤ n`, the set `{i < k}` of the first `k` indices has `k` elements. -/
theorem card_initSeg {k : ℕ} (hk : k ≤ n) : (initSeg n k).card = k := by
  rw [← card_map Fin.valEmbedding, map_val_initSeg hk, card_range]

/-- For `k ≤ n` and `g : ℕ → ℕ`, the sum of `g` over the first `k` indices of `Fin n` is
`Σ_{i<k} g(i)`. -/
theorem sum_initSeg {k : ℕ} (hk : k ≤ n) (g : ℕ → ℕ) :
    ∑ i ∈ initSeg n k, g i = ∑ i ∈ range k, g i := by
  rw [← map_val_initSeg hk, sum_map]
  rfl

theorem initSeg_succ (i : Fin n) : initSeg n (i + 1) = insert i (initSeg n i) := by
  ext j
  simp only [initSeg, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem not_mem_initSeg_self (i : Fin n) : i ∉ initSeg n i := by
  simp [initSeg]

/-- For antitone `L`, the sum of `L` over a set `S` of indices is at most the sum of the first
`|S|` entries of `L`. -/
theorem sum_le_sum_initSeg {L : Fin n → ℕ} (hL : Antitone L) (S : Finset (Fin n)) :
    ∑ i ∈ S, L i ≤ ∑ i ∈ initSeg n S.card, L i := by
  set T := initSeg n S.card with hT
  have hcard : T.card = S.card :=
    card_initSeg ((card_le_univ S).trans_eq (Fintype.card_fin n))
  rw [← sum_sdiff (inter_subset_left : S ∩ T ⊆ S), ← sum_sdiff (inter_subset_right : S ∩ T ⊆ T)]
  refine Nat.add_le_add_right ?_ _
  have hc : (S \ (S ∩ T)).card = (T \ (S ∩ T)).card := by
    rw [card_sdiff_of_subset inter_subset_left, card_sdiff_of_subset inter_subset_right, hcard]
  have hlt : ∀ a ∈ S \ (S ∩ T), ∀ b ∈ T \ (S ∩ T), L a ≤ L b := by
    intro a ha b hb
    simp only [mem_sdiff, mem_inter, hT, initSeg, mem_filter, mem_univ, true_and] at ha hb
    apply hL
    have ha' : ¬ (a : ℕ) < S.card := fun h => ha.2 ⟨ha.1, h⟩
    exact Fin.le_iff_val_le_val.mpr (by omega)
  rcases (T \ (S ∩ T)).eq_empty_or_nonempty with h | h
  · rw [h, card_empty, card_eq_zero] at hc
    rw [hc, h]
  · calc ∑ i ∈ S \ (S ∩ T), L i ≤ (S \ (S ∩ T)).card • (T \ (S ∩ T)).inf' h L :=
          sum_le_card_nsmul _ _ _ fun a ha => le_inf' h L fun b hb => hlt a ha b hb
      _ = (T \ (S ∩ T)).card • (T \ (S ∩ T)).inf' h L := by rw [hc]
      _ ≤ ∑ i ∈ T \ (S ∩ T), L i := card_nsmul_le_sum _ _ _ fun b hb => inf'_le L hb

/-- `IsDom d L` says that `Σ_i d i = Σ_i L i` and that for every set `S` of indices,
`Σ_{i ∈ S} d i` is at most the sum of the first `|S|` entries of `L`. For antitone `L`, it says
that the decreasing rearrangement of `d` is at most `L` in dominance order
(`isDom_of_antitone`, `domLE_of_isDom`). -/
def IsDom (d L : Fin n → ℕ) : Prop :=
  ∑ i, d i = ∑ i, L i ∧ ∀ S : Finset (Fin n), ∑ i ∈ S, d i ≤ ∑ i ∈ initSeg n S.card, L i

/-- If `IsDom d L` and `k ≤ n`, then `d_0 + ⋯ + d_{k-1} ≤ L_0 + ⋯ + L_{k-1}`. -/
theorem IsDom.sum_initSeg_le {d L : Fin n → ℕ} (h : IsDom d L) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ initSeg n k, d i ≤ ∑ i ∈ initSeg n k, L i := by
  have := h.2 (initSeg n k)
  rwa [card_initSeg hk] at this

/-- If `IsDom d L`, then `IsDom (d ∘ σ) L` for every permutation `σ` of the indices. -/
theorem IsDom.comp_perm {d L : Fin n → ℕ} (h : IsDom d L) (σ : Perm (Fin n)) :
    IsDom (d ∘ σ) L := by
  refine ⟨?_, fun S => ?_⟩
  · rw [← h.1]
    exact Equiv.sum_comp σ d
  · have := h.2 (S.map σ.toEmbedding)
    rw [sum_map, card_map] at this
    simpa using this

/-- For antitone `L`, every rearrangement `L ∘ σ` satisfies `IsDom (L ∘ σ) L`. -/
theorem isDom_comp_perm_self {L : Fin n → ℕ} (hL : Antitone L) (σ : Perm (Fin n)) :
    IsDom (L ∘ σ) L := by
  refine ⟨Equiv.sum_comp σ L, fun S => ?_⟩
  have := sum_le_sum_initSeg hL (S.map σ.toEmbedding)
  rw [sum_map, card_map] at this
  simpa using this

/-- If `IsDom a A` and `IsDom b B`, then `IsDom (a + b) (A + B)`. -/
theorem IsDom.add {a b A B : Fin n → ℕ} (ha : IsDom a A) (hb : IsDom b B) :
    IsDom (a + b) (A + B) := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [Pi.add_apply, sum_add_distrib, ha.1, hb.1]
  · simp only [Pi.add_apply, sum_add_distrib]
    exact Nat.add_le_add (ha.2 S) (hb.2 S)

/-- For antitone `d`, the inequalities over the initial segments give `IsDom d L`. -/
theorem isDom_of_antitone {d L : Fin n → ℕ} (hd : Antitone d) (hsum : ∑ i, d i = ∑ i, L i)
    (hk : ∀ k ≤ n, ∑ i ∈ initSeg n k, d i ≤ ∑ i ∈ initSeg n k, L i) : IsDom d L :=
  ⟨hsum, fun S => (sum_le_sum_initSeg hd S).trans
    (hk _ ((card_le_univ S).trans_eq (Fintype.card_fin n)))⟩

/-- Two vectors `e, D : Fin n → ℕ` with equal sums over the first `k` indices for every `k ≤ n`
are equal. -/
theorem eq_of_sum_initSeg_eq {e D : Fin n → ℕ}
    (h : ∀ k ≤ n, ∑ i ∈ initSeg n k, e i = ∑ i ∈ initSeg n k, D i) : e = D := by
  funext i
  have h1 := h (i + 1) i.isLt
  have h0 := h i i.isLt.le
  rw [initSeg_succ, sum_insert (not_mem_initSeg_self i), sum_insert (not_mem_initSeg_self i)]
    at h1
  omega

/-- If `IsDom e D`, `IsDom d L` and `e + d = L + D`, then `e = D` and `d = L`. -/
theorem eq_of_isDom_of_add_eq {e d D L : Fin n → ℕ} (he : IsDom e D) (hd : IsDom d L)
    (hsum : ∀ i, e i + d i = L i + D i) : e = D ∧ d = L := by
  have hk : ∀ k ≤ n, ∑ i ∈ initSeg n k, e i = ∑ i ∈ initSeg n k, D i := by
    intro k hk
    have h1 := he.sum_initSeg_le hk
    have h2 := hd.sum_initSeg_le hk
    have h3 : ∑ i ∈ initSeg n k, e i + ∑ i ∈ initSeg n k, d i =
        ∑ i ∈ initSeg n k, L i + ∑ i ∈ initSeg n k, D i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => hsum i
    omega
  have hE := eq_of_sum_initSeg_eq hk
  refine ⟨hE, funext fun i => ?_⟩
  have := hsum i
  rw [hE] at this
  omega

/-- Let `μ` be antitone. If `IsDom e D`, `e + d = μ + D` and `IsDom d L`, then `IsDom μ L`. -/
theorem isDom_of_add_eq {μ e d D L : Fin n → ℕ} (hμ : Antitone μ) (he : IsDom e D)
    (hsum : ∀ i, e i + d i = μ i + D i) (hd : IsDom d L) : IsDom μ L := by
  have hsplit : ∀ s : Finset (Fin n), ∑ i ∈ s, e i + ∑ i ∈ s, d i =
      ∑ i ∈ s, μ i + ∑ i ∈ s, D i := fun s => by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hsum i
  refine isDom_of_antitone hμ ?_ fun k hk => ?_
  · have := hsplit univ
    have h1 := he.1
    have h2 := hd.1
    omega
  · have := hsplit (initSeg n k)
    have h1 := he.sum_initSeg_le hk
    have h2 := hd.sum_initSeg_le hk
    omega

/-- For antitone `μ`, `IsDom (μ + D) (L + D)` implies `IsDom μ L`. -/
theorem IsDom.of_add_right {μ D L : Fin n → ℕ} (hμ : Antitone μ) (h : IsDom (μ + D) (L + D)) :
    IsDom μ L := by
  refine isDom_of_antitone hμ ?_ fun k hk => ?_
  · have := h.1
    simp only [Pi.add_apply, sum_add_distrib] at this
    omega
  · have := h.sum_initSeg_le hk
    simp only [Pi.add_apply, sum_add_distrib] at this
    omega

/-- Let `μ` and `D` be antitone, `D ∘ w ≠ D` and `D ∘ w + d = μ + D`. Then
`Σ_i (μ i)^2 < Σ_i (d i)^2`. -/
theorem sum_sq_lt_of_add_eq {μ d D : Fin n → ℕ} (hμ : Antitone μ) (hD : Antitone D)
    (w : Perm (Fin n)) (hne : D ∘ w ≠ D)
    (hsum : ∀ i, D (w i) + d i = μ i + D i) : ∑ i, μ i ^ 2 < ∑ i, d i ^ 2 := by
  have hd : ∀ i, (d i : ℤ) = μ i + D i - D (w i) := fun i => by
    have := hsum i
    omega
  have hre : ∑ i, (μ i : ℤ) • (D (w i) : ℤ) ≤ ∑ i, (μ i : ℤ) • (D i : ℤ) :=
    Monovary.sum_smul_comp_perm_le_sum_smul
      (Antitone.monovary (fun a b h => Nat.cast_le.mpr (hμ h))
        (fun a b h => Nat.cast_le.mpr (hD h)))
  simp only [smul_eq_mul] at hre
  have hpos : 0 < ∑ i, ((D i : ℤ) - D (w i)) ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, D (w i) ≠ D i := by
      by_contra h
      push_neg at h
      exact hne (funext h)
    refine sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, ?_⟩
    have : (D i : ℤ) - D (w i) ≠ 0 := by
      intro h0
      exact hi (by omega)
    positivity
  have hexp : ∑ i, (d i : ℤ) ^ 2 = ∑ i, (μ i : ℤ) ^ 2 +
      2 * (∑ i, (μ i : ℤ) * D i - ∑ i, (μ i : ℤ) * D (w i)) +
        ∑ i, ((D i : ℤ) - D (w i)) ^ 2 := by
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd i]
    ring
  have : (∑ i, μ i ^ 2 : ℕ) < (∑ i, d i ^ 2 : ℕ) := by
    have h := hexp
    zify
    linarith
  exact this

/-- The entry of the exponent vector `(λ_1, …, λ_n)` at the index `i` (from `0`) is the length of
row `i` of `λ`. -/
theorem expVec_apply' (lam : YoungDiagram) (i : Fin n) : expVec lam n i = lam.rowLen i := rfl

/-- The exponent vector `(λ_1, …, λ_n)` of a partition is weakly decreasing. -/
theorem expVec_antitone (lam : YoungDiagram) : Antitone (expVec lam n) := fun _ _ hab =>
  lam.rowLen_anti _ _ hab

/-- Every monomial `x^e` of `a_δ` has `IsDom e δ`. -/
theorem isDom_of_coeff_vandermondeProd_ne_zero {e : Fin n →₀ ℕ}
    (h : coeff e (vandermondeProd n F) ≠ 0) : IsDom e (rhoVec n) := by
  obtain ⟨w, hw⟩ := exists_perm_of_coeff_vandermondeProd_ne_zero h
  convert isDom_comp_perm_self (rhoVec_antitone (n := n)) w using 1
  exact funext hw

/-- Every monomial `x^d` of `m_λ(x_1, …, x_n)` has `IsDom d (λ_1, …, λ_n)`. -/
theorem isDom_of_mem_orbit {lam : YoungDiagram} {d : Fin n →₀ ℕ} (h : d ∈ orbit n lam) :
    IsDom d (expVec lam n) := by
  obtain ⟨τ, rfl⟩ := mem_orbit.mp h
  convert isDom_comp_perm_self (expVec_antitone (n := n) lam) τ.symm using 1
  funext i
  simp [Finsupp.mapDomain_equiv_apply]

theorem mem_orbit_of_coeff_msymmPoly_ne_zero {lam : YoungDiagram} {d : Fin n →₀ ℕ}
    (h : coeff d (msymmPoly n lam : MvPolynomial (Fin n) F) ≠ 0) : d ∈ orbit n lam := by
  rw [coeff_msymmPoly] at h
  by_contra hc
  exact h (if_neg hc)

/-! ### Triangularity of `D_n^r` on the monomial symmetric polynomials -/

/-- Every monomial `x^d` of `macDNum n r q t m_λ` has `IsDom d (λ + δ)`. -/
theorem isDom_of_coeff_macDNum_ne_zero {r : ℕ} {q t : F} {lam : YoungDiagram}
    {d : Fin n →₀ ℕ} (h : coeff d (macDNum n r q t (msymmPoly n lam)) ≠ 0) :
    IsDom d (expVec lam n + rhoVec n) := by
  classical
  rw [macDNum, coeff_sum] at h
  obtain ⟨I, _, hI⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at hI
  obtain ⟨⟨e, d'⟩, hed, hne⟩ := exists_ne_zero_of_sum_ne_zero hI
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hed
  have he := left_ne_zero_of_mul hne
  have hd := right_ne_zero_of_mul hne
  rw [coeff_shiftOp] at he hd
  have h1 := isDom_of_coeff_vandermondeProd_ne_zero (right_ne_zero_of_mul he)
  have h2 := isDom_of_mem_orbit (mem_orbit_of_coeff_msymmPoly_ne_zero (right_ne_zero_of_mul hd))
  rw [← hed, Finsupp.coe_add, add_comm (⇑(expVec lam n))]
  exact h1.add h2

/-- Let `D` be symmetric. If every monomial `x^d` of `a_δ D` has `IsDom d (L + δ)`, then every
monomial `x^d` of `D` has `IsDom d L`. -/
theorem isDom_of_coeff_ne_zero_of_vandermondeProd_mul {D : MvPolynomial (Fin n) F}
    (hD : D.IsSymmetric) {L : Fin n → ℕ}
    (h : ∀ d : Fin n →₀ ℕ, coeff d (vandermondeProd n F * D) ≠ 0 → IsDom d (L + rhoVec n))
    (d : Fin n →₀ ℕ) (hd : coeff d D ≠ 0) : IsDom d L := by
  classical
  by_contra hbad
  set B := D.support.filter fun d : Fin n →₀ ℕ => ¬ IsDom d L with hB
  have hBne : B.Nonempty := ⟨d, mem_filter.mpr ⟨mem_support_iff.mpr hd, hbad⟩⟩
  obtain ⟨d₀, hd₀B, hmax⟩ := B.exists_max_image (fun d : Fin n →₀ ℕ => ∑ i, d i ^ 2) hBne
  rw [mem_filter, mem_support_iff] at hd₀B
  set σ := Tuple.sort (fun i => OrderDual.toDual (d₀ i)) with hσ
  set μ : Fin n →₀ ℕ := d₀.mapDomain σ.symm with hμdef
  have hμ : ∀ i, μ i = d₀ (σ i) := fun i => by
    rw [hμdef, Finsupp.mapDomain_equiv_apply, symm_symm]
  have hμanti : Antitone μ := by
    intro a b hab
    have := Tuple.monotone_sort (fun i => OrderDual.toDual (d₀ i)) hab
    rw [hμ, hμ]
    exact this
  have hμD : coeff μ D ≠ 0 := by
    have : coeff μ D = coeff d₀ D := by
      rw [hμdef]
      conv_lhs => rw [← hD σ.symm]
      exact coeff_rename_mapDomain _ σ.symm.injective D d₀
    rw [this]
    exact hd₀B.1
  have hμbad : ¬ IsDom μ L := by
    intro h'
    apply hd₀B.2
    convert h'.comp_perm σ.symm using 1
    funext i
    simp [hμ]
  have hΦ : ∑ i, μ i ^ 2 = ∑ i, d₀ i ^ 2 := by
    simp only [hμ]
    exact Equiv.sum_comp σ (fun i => d₀ i ^ 2)
  have hcoeff : coeff (μ + rhoVec n) (vandermondeProd n F * D) =
      coeff (rhoVec n) (vandermondeProd n F) * coeff μ D := by
    rw [coeff_mul]
    refine sum_eq_single (rhoVec n, μ) ?_ ?_
    · rintro ⟨e, d'⟩ hed hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hed
      by_contra hprod
      obtain ⟨w, hw⟩ :=
        exists_perm_of_coeff_vandermondeProd_ne_zero (left_ne_zero_of_mul hprod)
      have hd' : coeff d' D ≠ 0 := right_ne_zero_of_mul hprod
      have hsum : ∀ i, rhoVec n (w i) + d' i = μ i + rhoVec n i := fun i => by
        rw [← hw i]
        exact congrArg (fun x : Fin n →₀ ℕ => x i) hed
      have hwne : ⇑(rhoVec n) ∘ w ≠ rhoVec n := by
        intro hc
        apply hne
        have he : e = rhoVec n := Finsupp.ext fun i => by rw [hw i]; exact congrFun hc i
        have hd'μ : d' = μ := Finsupp.ext fun i => by
          have h1 := hsum i
          have h2 := congrFun hc i
          simp only [Function.comp_apply] at h2
          omega
        rw [he, hd'μ]
      have hlt := sum_sq_lt_of_add_eq hμanti rhoVec_antitone w hwne hsum
      have hgood : IsDom d' L := by
        by_contra hb
        have := hmax d' (mem_filter.mpr ⟨mem_support_iff.mpr hd', hb⟩)
        omega
      exact hμbad (isDom_of_add_eq (e := ⇑(rhoVec n) ∘ w) hμanti
        (isDom_comp_perm_self rhoVec_antitone w) hsum hgood)
    · intro h
      exfalso
      apply h
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      exact add_comm _ _
  have hne0 : coeff (μ + rhoVec n) (vandermondeProd n F * D) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero coeff_rhoVec_vandermondeProd_ne_zero hμD
  have h' := h _ hne0
  rw [Finsupp.coe_add] at h'
  exact hμbad (h'.of_add_right hμanti)

/-- If every monomial `x^d` of `D` has `IsDom d L`, then the coefficient of `x^{L + δ}` in
`a_δ D` is the coefficient of `x^δ` in `a_δ` times the coefficient of `x^L` in `D`. -/
theorem coeff_vandermondeProd_mul_of_isDom {D : MvPolynomial (Fin n) F} {L : Fin n →₀ ℕ}
    (hD : ∀ d : Fin n →₀ ℕ, coeff d D ≠ 0 → IsDom d L) :
    coeff (L + rhoVec n) (vandermondeProd n F * D) =
      coeff (rhoVec n) (vandermondeProd n F) * coeff L D := by
  classical
  rw [coeff_mul]
  refine sum_eq_single (rhoVec n, L) ?_ ?_
  · rintro ⟨e, d⟩ hed hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hed
    by_contra hprod
    obtain ⟨h1, h2⟩ := eq_of_isDom_of_add_eq
      (isDom_of_coeff_vandermondeProd_ne_zero (left_ne_zero_of_mul hprod))
      (hD d (right_ne_zero_of_mul hprod)) (fun i => congrArg (fun x : Fin n →₀ ℕ => x i) hed)
    exact hne (Prod.ext (DFunLike.coe_injective h1) (DFunLike.coe_injective h2))
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_comm _ _

/-- The coefficient of `x^{λ + δ}` in `macDNum n r q t m_λ` is the coefficient of `x^δ` in
`a_δ` times `Σ_{|I| = r} Π_{i ∈ I} q^{λ_{i+1}} t^{n-1-i}`, the sum over the `r`-element sets
`I ⊆ {0, …, n-1}`. -/
theorem coeff_macDNum_msymmPoly_self (r : ℕ) (q t : F) (lam : YoungDiagram) :
    coeff (expVec lam n + rhoVec n) (macDNum n r q t (msymmPoly n lam)) =
      coeff (rhoVec n) (vandermondeProd n F) *
        ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
          ∏ i ∈ I, q ^ lam.rowLen i * t ^ (n - 1 - i) := by
  classical
  rw [macDNum, coeff_sum, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [coeff_mul, sum_eq_single (rhoVec n, expVec lam n)]
  · simp only [coeff_shiftOp, coeff_msymmPoly, if_pos (expVec_mem_orbit n lam), mul_one,
      prod_mul_distrib, prod_pow_eq_pow_sum, rhoVec_apply, expVec_apply']
    ring
  · rintro ⟨e, d⟩ hed hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hed
    by_contra hprod
    have he := left_ne_zero_of_mul hprod
    have hd := right_ne_zero_of_mul hprod
    rw [coeff_shiftOp] at he hd
    obtain ⟨h1, h2⟩ := eq_of_isDom_of_add_eq
      (isDom_of_coeff_vandermondeProd_ne_zero (right_ne_zero_of_mul he))
      (isDom_of_mem_orbit (mem_orbit_of_coeff_msymmPoly_ne_zero (right_ne_zero_of_mul hd)))
      (fun i => congrArg (fun x : Fin n →₀ ℕ => x i) hed)
    exact hne (Prod.ext (DFunLike.coe_injective h1) (DFunLike.coe_injective h2))
  · intro h
    exfalso
    apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_comm _ _

/-- Every monomial `x^d` of `D_n^r m_λ` has `IsDom d (λ_1, …, λ_n)`. -/
theorem isDom_of_coeff_macD_msymmPoly_ne_zero {r : ℕ} {q t : F} {lam : YoungDiagram}
    {d : Fin n →₀ ℕ} (h : coeff d (macD n r q t (msymmPoly n lam)) ≠ 0) :
    IsDom d (expVec lam n) := by
  have hsym := msymmPoly_isSymmetric (F := F) n lam
  refine isDom_of_coeff_ne_zero_of_vandermondeProd_mul (macdonald1995_vi_sec_3_macd_preserves_symmetric hsym)
    (fun d' hd' => ?_) d h
  rw [macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hsym] at hd'
  exact isDom_of_coeff_macDNum_ne_zero hd'

/-- For partitions `μ`, `λ` of length at most `n`, `IsDom (μ_1, …, μ_n) (λ_1, …, λ_n)` is the
dominance `μ ≤ λ`. -/
theorem domLE_of_isDom {lam μ : YoungDiagram} (hlam : lam.length ≤ n) (hμ : μ.length ≤ n)
    (h : IsDom (expVec μ n) (expVec lam n)) : μ.DomLE lam := by
  have huniv : initSeg n n = univ := by
    ext i
    simp [initSeg, i.isLt]
  have hsize : μ.size = lam.size := by
    rw [← YoungDiagram.sum_range_rowLen_of_length_le hμ,
      ← YoungDiagram.sum_range_rowLen_of_length_le hlam, ← sum_initSeg le_rfl,
      ← sum_initSeg le_rfl, huniv]
    exact h.1
  refine ⟨hsize, fun k => ?_⟩
  rcases le_or_gt k n with hk | hk
  · rw [← sum_initSeg hk, ← sum_initSeg hk]
    exact h.sum_initSeg_le hk
  · rw [YoungDiagram.sum_range_rowLen_of_length_le (hμ.trans hk.le),
      YoungDiagram.sum_range_rowLen_of_length_le (hlam.trans hk.le), hsize]

/-- **Triangularity of `D_n^r`** (Macdonald VI (3.7), (3.9), p. 317). Let `λ`, `μ` be partitions of
length at most `n`. If the coefficient of `x^μ` in `D_n^r m_λ` is nonzero, then `μ ≤ λ` in
dominance order. Since `D_n^r m_λ` is symmetric
(`macdonald1995_vi_sec_3_macd_preserves_symmetric`), this coefficient is the coefficient of `m_μ`
in `D_n^r m_λ`. The book states (3.7) for the generating operator `D_n(X; q, t)` and (3.9) for
`D_n^r`, and proves them from (3.6) with Schur functions. Here the proof uses monomial
coefficients (module docstring). -/
theorem macdonald1995_vi_eq_3_7_macd_triangular {r : ℕ} {q t : F} {lam μ : YoungDiagram}
    (hlam : lam.length ≤ n) (hμ : μ.length ≤ n)
    (h : coeff (expVec μ n) (macD n r q t (msymmPoly n lam)) ≠ 0) : μ.DomLE lam :=
  domLE_of_isDom hlam hμ (isDom_of_coeff_macD_msymmPoly_ne_zero h)

/-- The contrapositive of `macdonald1995_vi_eq_3_7_macd_triangular`: for partitions `λ`, `μ` of length at
most `n` with `μ ≰ λ`, the coefficient of `x^μ` in `D_n^r m_λ` is `0`. -/
theorem coeff_macD_msymmPoly_eq_zero_of_not_domLE {r : ℕ} {q t : F} {lam μ : YoungDiagram}
    (hlam : lam.length ≤ n) (hμ : μ.length ≤ n) (h : ¬ μ.DomLE lam) :
    coeff (expVec μ n) (macD n r q t (msymmPoly n lam)) = 0 := by
  by_contra hne
  exact h (macdonald1995_vi_eq_3_7_macd_triangular hlam hμ hne)

/-- **The eigenvalues of `D_n^r`** (Macdonald VI (3.8), p. 317). The coefficient of `x^λ` in
`D_n^r m_λ` is `Σ_{|I| = r} Π_{i ∈ I} q^{λ_{i+1}} t^{n-1-i}`, the sum over the `r`-element sets
`I ⊆ {0, …, n-1}`. The book prints (3.8) as `a_{λλ}(X; q, t) = Π_{i=1}^n (1 + X t^{n-i} q^{λ_i})`
for the generating operator, and the Lean statement is the coefficient of `X^r`. No bound on the
length of `λ` is needed: for `ℓ(λ) > n`, `msymmPoly n λ` is `m_λ` of the truncation
`(λ_1, …, λ_n)`. -/
theorem macdonald1995_vi_eq_3_8_macd_diagonal_coeff (r : ℕ) (q t : F) (lam : YoungDiagram) :
    coeff (expVec lam n) (macD n r q t (msymmPoly n lam)) =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
        ∏ i ∈ I, q ^ lam.rowLen i * t ^ (n - 1 - i) := by
  have hsym := msymmPoly_isSymmetric (F := F) n lam
  have h1 := coeff_vandermondeProd_mul_of_isDom (D := macD n r q t (msymmPoly n lam))
    (L := expVec lam n) fun d hd => isDom_of_coeff_macD_msymmPoly_ne_zero hd
  rw [macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hsym, coeff_macDNum_msymmPoly_self] at h1
  exact (mul_left_cancel₀ coeff_rhoVec_vandermondeProd_ne_zero h1).symm

/-- **The eigenvalues of `D_n^1`** (Macdonald VI (3.10), p. 317). The coefficient of `x^λ` in
`D_n^1 m_λ` is `Σ_{i=0}^{n-1} q^{λ_{i+1}} t^{n-1-i}`, that is `Σ_{i=1}^n q^{λ_i} t^{n-i}`. This
is the printed statement. Proof: the case `r = 1` of
`macdonald1995_vi_eq_3_8_macd_diagonal_coeff`. -/
theorem macdonald1995_vi_eq_3_10_macd_one_eigenvalue (q t : F) (lam : YoungDiagram) :
    coeff (expVec lam n) (macD n 1 q t (msymmPoly n lam)) =
      ∑ i : Fin n, q ^ lam.rowLen i * t ^ (n - 1 - i) := by
  rw [macdonald1995_vi_eq_3_8_macd_diagonal_coeff, powersetCard_one, sum_map]
  simp

end SymFun
