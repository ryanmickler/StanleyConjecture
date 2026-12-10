import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Antisymmetric polynomials and the Vandermonde product

Let `R` be a commutative ring and `n : ℕ`. The Vandermonde product
`vandermondeProd n R = ∏_{i < j} (X i - X j)` is Macdonald's `a_δ`, `δ = (n - 1, …, 1, 0)`
(Macdonald, *Symmetric functions and Hall polynomials*, I §3). A polynomial `p` in the
variables `X 0, …, X (n-1)` is antisymmetric if `rename σ p = sign σ • p` for every
permutation `σ`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), I §3,
p. 40, and VI §3, (3.2)–(3.4), pp. 314–315. The statements are elementary.

If `R` is a domain with `2 ≠ 0`, every antisymmetric `p` equals `vandermondeProd n R * q` for a
unique `q`, and `q` is symmetric (`exists_unique_symmetric_of_isAntisymmetric`). The operators
`D_n^r` of Macdonald VI §3, (3.2)–(3.4), are quotients of sums `antisymmetrize f` by `a_δ`.

The proof of divisibility uses no factoriality of `MvPolynomial`. With
`replaceVar i j k = if k = i then j else k`, every `p` satisfies
`X i - X j ∣ p - rename (replaceVar i j) p` (`X_sub_X_dvd_sub_rename_replaceVar`). If
`rename (swap i j) p = -p` and `2 ≠ 0`, then `rename (replaceVar i j) p = 0`. For a pair
`(k, l) ≠ (i, j)` with `k < l` and `i < j`, `rename (replaceVar k l) (X i - X j) ≠ 0`, so the
factors `X i - X j`, `i < j`, are split off one at a time (`prod_X_sub_X_dvd`).
-/

open Finset Equiv

noncomputable section

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

section Definitions

/-- The Vandermonde product `∏_{i < j} (X i - X j)`. It equals Macdonald's
`a_δ = det (x_i ^ (n - j))` (Macdonald I §3), the denominator of the operators `D_n^r` of
Macdonald VI §3, (3.2)–(3.4). -/
def vandermondeProd (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, ∏ j ∈ Ioi i, (X i - X j)

/-- `p` is antisymmetric if `rename σ p = sign σ • p` for every permutation `σ` of the
variables, where `sign σ ∈ ℤˣ` acts through its coercion to `ℤ`. -/
def IsAntisymmetric (p : MvPolynomial (Fin n) R) : Prop :=
  ∀ σ : Perm (Fin n), rename σ p = (Perm.sign σ : ℤ) • p

/-- The antisymmetrization `∑_σ sign σ • rename σ f`. For `f = X^α` it is Macdonald's `a_α`
(Macdonald I §3). The operators `D_n^r` of Macdonald VI §3, (3.2)–(3.4), are built from such
sums. -/
def antisymmetrize (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • rename σ f

end Definitions

section Vandermonde

/-- Over a domain, the Vandermonde product `∏_{i < j} (X i - X j)` is nonzero. -/
theorem vandermondeProd_ne_zero [IsDomain R] : vandermondeProd n R ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr (X_injective.ne (mem_Ioi.mp hj).ne)

/-- `vandermondeProd n R = (∏_{i < j} (-1)) * det (X i ^ k)`, the determinant being
Mathlib's `Matrix.vandermonde`. -/
theorem vandermondeProd_eq_mul_det :
    vandermondeProd n R = (∏ i : Fin n, ∏ _j ∈ Ioi i, (-1 : MvPolynomial (Fin n) R)) *
      (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin n) R)).det := by
  rw [Matrix.det_vandermonde, vandermondeProd, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by ring

theorem rename_det_vandermonde_X (σ : Perm (Fin n)) :
    rename σ (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin n) R)).det =
      (Perm.sign σ : ℤ) • (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin n) R)).det := by
  rw [AlgHom.map_det, zsmul_eq_mul, ← Matrix.det_permute]
  congr 1
  ext i k
  simp [Matrix.vandermonde_apply]

/-- The Vandermonde product is antisymmetric: `rename σ a_δ = sign σ • a_δ` for every
permutation `σ`. -/
theorem vandermondeProd_isAntisymmetric : IsAntisymmetric (vandermondeProd n R) := by
  intro σ
  rw [vandermondeProd_eq_mul_det, map_mul, rename_det_vandermonde_X, mul_smul_comm]
  congr 2
  simp only [map_prod, map_neg, map_one]

end Vandermonde

section Divisibility

variable {ι : Type*} [DecidableEq ι]

/-- `replaceVar i j k = if k = i then j else k`. Under `rename`, it replaces `X i` by `X j`. -/
def replaceVar (i j : ι) (k : ι) : ι := if k = i then j else k

/-- Replacing `i` by `j` after the transposition of `i` and `j` is replacing `i` by `j`:
`replaceVar i j ∘ swap i j = replaceVar i j`. -/
theorem replaceVar_comp_swap (i j : ι) : replaceVar i j ∘ swap i j = replaceVar i j := by
  funext k
  simp only [Function.comp, replaceVar, swap_apply_def]
  split_ifs <;> simp_all

/-- `X i - X j` divides `p - p|_{X i ↦ X j}`. -/
theorem X_sub_X_dvd_sub_rename_replaceVar (i j : ι) (p : MvPolynomial ι R) :
    X i - X j ∣ p - rename (replaceVar i j) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p k hp =>
    have hk : X i - X j ∣ (X k : MvPolynomial ι R) - X (replaceVar i j k) := by
      unfold replaceVar
      split_ifs with h
      · rw [h]
      · simp
    rw [map_mul, rename_X,
      show p * X k - rename (replaceVar i j) p * X (replaceVar i j k) =
        (p - rename (replaceVar i j) p) * X k +
          rename (replaceVar i j) p * (X k - X (replaceVar i j k)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hk _)

theorem X_sub_X_dvd_of_rename_replaceVar_eq_zero {i j : ι} {p : MvPolynomial ι R}
    (hp : rename (replaceVar i j) p = 0) : X i - X j ∣ p := by
  simpa [hp] using X_sub_X_dvd_sub_rename_replaceVar i j p

/-- Over a domain with `2 ≠ 0`, if `rename (swap i j) p = -p`, then substituting `X j` for `X i`
in `p` gives `0`. -/
theorem rename_replaceVar_eq_zero [IsDomain R] (h2 : (2 : R) ≠ 0) {i j : ι}
    {p : MvPolynomial ι R} (hp : rename (swap i j) p = -p) : rename (replaceVar i j) p = 0 := by
  have h := congrArg (rename (replaceVar i j)) hp
  rw [rename_rename, replaceVar_comp_swap, map_neg] at h
  have h2' : (2 : MvPolynomial ι R) ≠ 0 := by
    rw [← map_ofNat C 2]
    exact C_ne_zero.mpr h2
  have h3 : (2 : MvPolynomial ι R) * rename (replaceVar i j) p = 0 := by
    rw [two_mul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  exact (mul_eq_zero.mp h3).resolve_left h2'

/-- If `rename (swap i j) p = -p` and `2 ≠ 0` in the domain `R`, then `X i - X j ∣ p`.
For `i = j` the hypothesis forces `p = 0`. -/
theorem X_sub_X_dvd_of_rename_swap_eq_neg [IsDomain R] (h2 : (2 : R) ≠ 0) {i j : ι}
    {p : MvPolynomial ι R} (hp : rename (swap i j) p = -p) : X i - X j ∣ p :=
  X_sub_X_dvd_of_rename_replaceVar_eq_zero (rename_replaceVar_eq_zero h2 hp)

/-- An antisymmetric polynomial changes sign under the transposition of two different
variables: `rename (swap i j) p = -p` for `i ≠ j`. -/
theorem rename_swap_eq_neg_of_isAntisymmetric {p : MvPolynomial (Fin n) R}
    (hp : IsAntisymmetric p) {i j : Fin n} (hij : i ≠ j) : rename (swap i j) p = -p := by
  rw [hp, Perm.sign_swap hij]
  simp

/-- An antisymmetric polynomial over a domain with `2 ≠ 0` is divisible by `X i - X j`
for `i ≠ j`. -/
theorem X_sub_X_dvd_of_isAntisymmetric [IsDomain R] (h2 : (2 : R) ≠ 0)
    {p : MvPolynomial (Fin n) R} (hp : IsAntisymmetric p) {i j : Fin n} (hij : i ≠ j) :
    X i - X j ∣ p :=
  X_sub_X_dvd_of_rename_swap_eq_neg h2 (rename_swap_eq_neg_of_isAntisymmetric hp hij)

/-- Let `a b : κ → ι` and `s : Finset κ`. If `rename (replaceVar (a x) (b x)) p = 0` for every
`x ∈ s`, and `replaceVar (a x) (b x)` identifies `a y` and `b y` only for `y = x`, then
`∏_{x ∈ s} (X (a x) - X (b x)) ∣ p`. -/
theorem prod_X_sub_X_dvd [IsDomain R] {κ : Type*} [DecidableEq κ] (a b : κ → ι) (s : Finset κ)
    (hs : ∀ x ∈ s, ∀ y ∈ s,
      replaceVar (a x) (b x) (a y) = replaceVar (a x) (b x) (b y) → x = y)
    (p : MvPolynomial ι R) (hp : ∀ x ∈ s, rename (replaceVar (a x) (b x)) p = 0) :
    ∏ x ∈ s, (X (a x) - X (b x)) ∣ p := by
  induction s using Finset.induction_on generalizing p with
  | empty => simp
  | @insert y t hy ih =>
    obtain ⟨q, rfl⟩ := X_sub_X_dvd_of_rename_replaceVar_eq_zero (hp y (mem_insert_self y t))
    rw [prod_insert hy]
    refine mul_dvd_mul_left _ (ih (fun x hx z hz => hs x (mem_insert_of_mem hx) z
      (mem_insert_of_mem hz)) q fun x hx => ?_)
    have hx' := hp x (mem_insert_of_mem hx)
    rw [map_mul, map_sub, rename_X, rename_X] at hx'
    refine (mul_eq_zero.mp hx').resolve_left (sub_ne_zero.mpr (X_injective.ne fun h => ?_))
    exact hy (hs x (mem_insert_of_mem hx) y (mem_insert_self y t) h ▸ hx)

/-- For `a < b` and `c < d` in `Fin n`, if `replaceVar a b` sends `c` and `d` to the same index,
then `a = c` and `b = d`. -/
theorem replaceVar_eq_replaceVar_imp {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (h : replaceVar a b c = replaceVar a b d) : a = c ∧ b = d := by
  unfold replaceVar at h
  split_ifs at h with h1 h2 h2
  · exact absurd (h1.trans h2.symm) hcd.ne
  · exact ⟨h1.symm, h⟩
  · subst h2
    subst h
    exact (lt_asymm hab hcd).elim
  · exact absurd h hcd.ne

/-- An antisymmetric polynomial over a domain with `2 ≠ 0` is divisible by the Vandermonde
product `a_δ`. -/
theorem vandermondeProd_dvd_of_isAntisymmetric [IsDomain R] (h2 : (2 : R) ≠ 0)
    {p : MvPolynomial (Fin n) R} (hp : IsAntisymmetric p) : vandermondeProd n R ∣ p := by
  have hV : vandermondeProd n R =
      ∏ x ∈ (univ : Finset (Fin n)).sigma (fun i => Ioi i), (X x.1 - X x.2) :=
    prod_sigma' univ (fun i => Ioi i) (fun i j => (X i - X j : MvPolynomial (Fin n) R))
  rw [hV]
  refine prod_X_sub_X_dvd (κ := (_ : Fin n) × Fin n) (fun x => x.1) (fun x => x.2) _ ?_ p ?_
  · rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy h
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx hy
    obtain ⟨rfl, rfl⟩ := replaceVar_eq_replaceVar_imp hx hy h
    rfl
  · intro x hx
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    exact rename_replaceVar_eq_zero h2 (rename_swap_eq_neg_of_isAntisymmetric hp hx.ne)

end Divisibility

section Quotient

/-- If `p` is antisymmetric and `p = vandermondeProd n R * q` over a domain, then `q` is
symmetric. -/
theorem isSymmetric_of_isAntisymmetric_of_eq_mul [IsDomain R] {p q : MvPolynomial (Fin n) R}
    (hp : IsAntisymmetric p) (hpq : p = vandermondeProd n R * q) : q.IsSymmetric := by
  intro σ
  have h := hp σ
  rw [hpq, map_mul, vandermondeProd_isAntisymmetric σ, smul_mul_assoc] at h
  have h' := congrArg (fun r => (Perm.sign σ : ℤ) • r) h
  simp only [smul_smul, Int.units_coe_mul_self, one_smul] at h'
  exact mul_left_cancel₀ vandermondeProd_ne_zero h'

/-- Over a domain `R` with `2 ≠ 0`, an antisymmetric `p` equals `vandermondeProd n R * q` for
exactly one `q`, and this `q` is symmetric. This is the division by `a_δ` in Macdonald VI §3,
(3.2)–(3.4). -/
theorem exists_unique_symmetric_of_isAntisymmetric [IsDomain R] (h2 : (2 : R) ≠ 0)
    {p : MvPolynomial (Fin n) R} (hp : IsAntisymmetric p) :
    (∃! q : MvPolynomial (Fin n) R, p = vandermondeProd n R * q) ∧
      ∀ q : MvPolynomial (Fin n) R, p = vandermondeProd n R * q → q.IsSymmetric := by
  obtain ⟨q, hq⟩ := vandermondeProd_dvd_of_isAntisymmetric h2 hp
  exact ⟨⟨q, hq, fun q' hq' => mul_left_cancel₀ vandermondeProd_ne_zero (hq'.symm.trans hq)⟩,
    fun q' hq' => isSymmetric_of_isAntisymmetric_of_eq_mul hp hq'⟩

end Quotient

section Antisymmetrize

theorem isAntisymmetric_antisymmetrize (f : MvPolynomial (Fin n) R) :
    IsAntisymmetric (antisymmetrize f) := by
  intro τ
  simp only [antisymmetrize, map_sum, map_zsmul, rename_rename, smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp only [Equiv.coe_mulLeft, Perm.coe_mul, map_mul, Units.val_mul, smul_smul, ← mul_assoc,
    Int.units_coe_mul_self, one_mul]

end Antisymmetrize

end MvPolynomial
