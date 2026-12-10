import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import StanleyConj.Uniqueness
import StanleyConj.Macdonald

/-!
# Uniqueness of the Macdonald symmetric functions over `ℚ(q,t)`

This file proves the uniqueness part of Macdonald VI (4.7) over `ℚ(q,t)`. Existence, and the
combination of the two, are in `MacdonaldExists.lean`.

* `SymFun.macForm_anisotropic`: the Macdonald scalar product on `ℚ(q,t)[p_1, p_2, …]` is
  anisotropic: `⟨f, f⟩_{q,t} = 0` only for `f = 0`.
* `SymFun.macdonald1995_vi_eq_4_7_uniqueness`: at most one family satisfies the characterization
  VI (4.7) over `ℚ(q,t)`.
* Existence is `SymFun.macdonald1995_vi_eq_4_7_existence` and
  `SymFun.macdonald1995_vi_eq_4_7_exists_unique` in `MacdonaldExists.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (4.7),
pp. 322–323, with the remark on p. 323 that the scalar product (1.5) is positive definite for real
`q, t` in `(0, 1)`. That remark is the book's justification that `⟨P_μ, P_μ⟩ ≠ 0`. The proof of
anisotropy below is ours.

Proof of anisotropy. Write `⟨f, f⟩ = Σ_ρ f_ρ² w_ρ` with
`w_ρ = z_ρ Π_k ((1 - q^k)/(1 - t^k))^{ρ(k)}`. Multiplying by `b² T`, where `b ∈ ℚ[q,t]` clears
the denominators of the `f_ρ` and `T = Π_ρ Π_k (1 - t^k)^{ρ(k)}`, gives a polynomial identity
`Σ_ρ h_ρ² W_ρ = 0` in `ℚ[q,t]`, where `b f_ρ = h_ρ` and `W_ρ` is `z_ρ` times a product of factors
`1 - q^k` and `1 - t^k`. At a rational point of `(0,1)²` every `W_ρ` is positive, so every
`h_ρ` vanishes there, hence `h_ρ = 0` (`MvPolynomial.eq_zero_of_eval_zero_on_pi`) and `f = 0`.
-/

open MvPolynomial

noncomputable section

namespace MvPolynomial

/-- A polynomial over a domain that vanishes at every point of `S^n`, for an infinite set `S`,
is `0`. (Mathlib's `MvPolynomial.funext` is the case `S = R`; the proof is the same.) -/
theorem eq_zero_of_eval_zero_on_pi {R : Type*} [CommRing R] [IsDomain R] {S : Set R}
    (hS : S.Infinite) :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) R},
      (∀ x : Fin n → R, (∀ i, x i ∈ S) → eval x p = 0) → p = 0 := by
  intro n
  induction n with
  | zero =>
    intro p h
    apply (isEmptyRingEquiv R (Fin 0)).injective
    rw [RingEquiv.map_zero]
    convert h finZeroElim (fun i => Fin.elim0 i)
    rw [isEmptyRingEquiv_eq_coeff_zero]
    conv_rhs => rw [p.eq_C_of_isEmpty]
    rw [eval_C]
  | succ n ih =>
    intro p h
    apply (finSuccEquiv R n).injective
    rw [map_zero]
    refine Polynomial.ext fun j => ?_
    rw [Polynomial.coeff_zero]
    apply ih
    intro y hy
    have hpoly : Polynomial.map (eval y) (finSuccEquiv R n p) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      refine Set.Infinite.mono ?_ hS
      intro a ha
      show Polynomial.IsRoot _ a
      rw [Polynomial.IsRoot.def, ← eval_eq_eval_mv_eval']
      exact h _ (Fin.forall_fin_succ.2 ⟨by simpa using ha, fun i => by simpa using hy i⟩)
    have := congrArg (fun P => Polynomial.coeff P j) hpoly
    simpa [Polynomial.coeff_map] using this

end MvPolynomial

namespace SymFun

theorem one_sub_X_pow_ne_zero (i : Fin 2) {k : ℕ} (hk : 0 < k) :
    (1 - X i ^ k : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  classical
  intro h
  have h0 := congrArg (coeff 0) h
  rw [coeff_sub, coeff_one, coeff_X_pow, coeff_zero] at h0
  simp [Finsupp.single_eq_zero, hk.ne'] at h0

/-- `Π_k (1 - q^k)^{ρ(k)}` in `ℚ[q,t]`. -/
def polyQ (ρ : PowType) : MvPolynomial (Fin 2) ℚ := ρ.prod fun k m => (1 - X 0 ^ (k : ℕ)) ^ m

/-- `Π_k (1 - t^k)^{ρ(k)}` in `ℚ[q,t]`. -/
def polyT (ρ : PowType) : MvPolynomial (Fin 2) ℚ := ρ.prod fun k m => (1 - X 1 ^ (k : ℕ)) ^ m

theorem algebraMap_polyQ (ρ : PowType) :
    algebraMap (MvPolynomial (Fin 2) ℚ) QQt (polyQ ρ) =
      ρ.prod fun k m => (1 - macQ ^ (k : ℕ)) ^ m := by
  simp [polyQ, map_finsuppProd, macQ]

theorem algebraMap_polyT (ρ : PowType) :
    algebraMap (MvPolynomial (Fin 2) ℚ) QQt (polyT ρ) =
      ρ.prod fun k m => (1 - macT ^ (k : ℕ)) ^ m := by
  simp [polyT, map_finsuppProd, macT]

theorem one_sub_macT_pow_ne_zero {k : ℕ} (hk : 0 < k) : (1 - macT ^ k : QQt) ≠ 0 := by
  intro h
  apply one_sub_X_pow_ne_zero 1 hk
  apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
  simpa [macT] using h

theorem polyT_mul_macWeight (ρ : PowType) :
    algebraMap (MvPolynomial (Fin 2) ℚ) QQt (polyT ρ) * macWeight macQ macT ρ =
      (ρ.zee : QQt) * algebraMap (MvPolynomial (Fin 2) ℚ) QQt (polyQ ρ) := by
  rw [algebraMap_polyT, algebraMap_polyQ, macWeight, mul_left_comm, ← Finsupp.prod_mul]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  dsimp only
  rw [← mul_pow, mul_div_cancel₀ _ (one_sub_macT_pow_ne_zero k.pos)]

theorem eval_polyQ_pos {x : Fin 2 → ℚ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℚ) 1) (ρ : PowType) :
    0 < eval x (polyQ ρ) := by
  rw [polyQ, map_finsuppProd]
  refine Finset.prod_pos fun k _ => ?_
  simp only [map_pow, map_sub, map_one, eval_X]
  exact pow_pos (sub_pos.2 (pow_lt_one₀ (hx 0).1.le (hx 0).2 k.ne_zero)) _

theorem eval_polyT_pos {x : Fin 2 → ℚ} (hx : ∀ i, x i ∈ Set.Ioo (0 : ℚ) 1) (ρ : PowType) :
    0 < eval x (polyT ρ) := by
  rw [polyT, map_finsuppProd]
  refine Finset.prod_pos fun k _ => ?_
  simp only [map_pow, map_sub, map_one, eval_X]
  exact pow_pos (sub_pos.2 (pow_lt_one₀ (hx 1).1.le (hx 1).2 k.ne_zero)) _

/-- The Macdonald scalar product over `ℚ(q,t)` is anisotropic: `⟨f, f⟩_{q,t} = 0` only for `f = 0`.
The book (VI, p. 323, in the proof of (4.7)) only notes that `⟨P_μ, P_μ⟩ ≠ 0`, because the scalar
product (1.5) is positive definite for real `q, t` in `(0, 1)`. The proof here evaluates at such
points (see the module docstring). -/
theorem macForm_anisotropic (f : SymFun QQt) (h : macForm macQ macT f f = 0) : f = 0 := by
  classical
  set S := f.support with hSdef
  obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) (S.image fun ρ => coeff ρ f)
  have hint : ∀ ρ ∈ S, ∃ g : MvPolynomial (Fin 2) ℚ,
      algebraMap (MvPolynomial (Fin 2) ℚ) QQt g =
        algebraMap (MvPolynomial (Fin 2) ℚ) QQt b * coeff ρ f := by
    intro ρ hρ
    obtain ⟨g, hg⟩ := hbint _ (Finset.mem_image_of_mem _ hρ)
    exact ⟨g, by rw [hg, Algebra.smul_def]⟩
  choose! hpol hhpol using hint
  let W : PowType → MvPolynomial (Fin 2) ℚ := fun ρ =>
    (PowType.zee ρ : MvPolynomial (Fin 2) ℚ) * polyQ ρ * ∏ ρ' ∈ S.erase ρ, polyT ρ'
  have hW : ∀ ρ ∈ S, algebraMap (MvPolynomial (Fin 2) ℚ) QQt (∏ ρ' ∈ S, polyT ρ') *
      macWeight macQ macT ρ = algebraMap (MvPolynomial (Fin 2) ℚ) QQt (W ρ) := by
    intro ρ hρ
    rw [← Finset.mul_prod_erase S polyT hρ, map_mul, mul_comm (algebraMap _ QQt (polyT ρ)),
      mul_assoc, polyT_mul_macWeight]
    simp only [W, map_mul, map_natCast]
    ring
  have hpoly : ∑ ρ ∈ S, hpol ρ ^ 2 * W ρ = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    rw [map_zero, map_sum]
    have hexp : ∑ ρ ∈ S, algebraMap (MvPolynomial (Fin 2) ℚ) QQt (hpol ρ ^ 2 * W ρ) =
        (algebraMap (MvPolynomial (Fin 2) ℚ) QQt b) ^ 2 *
          algebraMap (MvPolynomial (Fin 2) ℚ) QQt (∏ ρ' ∈ S, polyT ρ') *
            macForm macQ macT f f := by
      rw [macForm, diagForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [map_mul, map_pow, hhpol ρ hρ, ← hW ρ hρ]
      ring
    rw [hexp, h, mul_zero]
  have hWpos : ∀ x : Fin 2 → ℚ, (∀ i, x i ∈ Set.Ioo (0 : ℚ) 1) → ∀ ρ ∈ S, 0 < eval x (W ρ) := by
    intro x hx ρ _
    simp only [W, map_mul, map_natCast, map_prod]
    refine mul_pos (mul_pos ?_ (eval_polyQ_pos hx ρ)) (Finset.prod_pos fun ρ' _ =>
      eval_polyT_pos hx ρ')
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero (by
      unfold PowType.zee Finsupp.prod
      exact Finset.prod_ne_zero_iff.2 fun k _ =>
        mul_ne_zero (pow_ne_zero _ k.ne_zero) (Nat.factorial_ne_zero _)))
  have hvanish : ∀ ρ ∈ S, hpol ρ = 0 := by
    intro ρ hρ
    apply MvPolynomial.eq_zero_of_eval_zero_on_pi (Set.Ioo_infinite (zero_lt_one' ℚ))
    intro x hx
    have hsum := congrArg (eval x) hpoly
    rw [map_sum, map_zero] at hsum
    have hnonneg : ∀ ρ' ∈ S, 0 ≤ eval x (hpol ρ' ^ 2 * W ρ') := fun ρ' hρ' => by
      rw [map_mul, map_pow]
      exact mul_nonneg (sq_nonneg _) (hWpos x hx ρ' hρ').le
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum ρ hρ
    rw [map_mul, map_pow] at hterm
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hterm).resolve_right
      (hWpos x hx ρ hρ).ne')
  have hb0 : algebraMap (MvPolynomial (Fin 2) ℚ) QQt b ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hb
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt (h0.trans (map_zero _).symm))
  ext ρ
  rw [coeff_zero]
  by_contra hne
  have hρ : ρ ∈ S := mem_support_iff.2 hne
  have hρpol := hhpol ρ hρ
  rw [hvanish ρ hρ, map_zero] at hρpol
  exact hne ((mul_eq_zero.1 hρpol.symm).resolve_left hb0)

/-- **Uniqueness in Macdonald VI (4.7), pp. 322–323,** over `ℚ(q,t)`: two families that both satisfy
`IsMacdonaldP macQ macT` are equal. This is the uniqueness part of the printed statement. Proof:
`IsOrthoTriangular.unique` with `macForm_anisotropic`. -/
theorem macdonald1995_vi_eq_4_7_uniqueness {P P' : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hP' : IsMacdonaldP macQ macT P') : P = P' :=
  IsOrthoTriangular.unique (w := macWeight macQ macT) macForm_anisotropic hP hP'

end SymFun
