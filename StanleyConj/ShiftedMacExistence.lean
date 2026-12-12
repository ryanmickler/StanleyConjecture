import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import StanleyConj.MacCongruenceDefs
import StanleyConj.Injectivity
import StanleyConj.Homogeneity

/-!
# Existence and uniqueness of the integral shifted Macdonald functions

This file proves that the integral shifted (interpolation) Macdonald functions `J#_μ` exist, are
unique, form a basis of the shifted symmetric functions, and have structure constants `d^λ_{μν}`.
The functions `J#_μ` and the model of the shifted symmetric functions are those of
`MacCongruenceDefs.lean` (`IsShiftedMacJ`). The results are used in `MacSkewDuality.lean` and
`MacShiftLaurentMain.lean`.

**Sources.**
* F. Knop, *Symmetric and non-symmetric quantum Capelli polynomials*, Comment. Math. Helv. 72
  (1997), 84–100, in the version arXiv:q-alg/9603028v1 (Theorems 2.3 and 2.4).
* S. Sahi, *Interpolation, integrality, and a generalization of Macdonald's polynomials*,
  Internat. Math. Res. Notices 1996, no. 10, 457–471.
* A. Okounkov, *(Shifted) Macdonald polynomials: q-integral representation and combinatorial
  formula*, Compositio Math. 112 (1998), 147–182, in the version arXiv:q-alg/9605013v2 (§4).
* R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*, arXiv:2606.17822v3
  (`congruences.tex`), §3.1, which states the existence and uniqueness of `J#_μ` and cites the
  three papers listed here without theorem numbers.

* `eq_zero_of_shiftedEval_eq_zero`: a shifted symmetric function of degree at most `d` that
  vanishes at `q^λ` for every `λ` with `|λ| ≤ d` is `0`.
* `exists_isShiftedMacJ`, `isShiftedMacJ_unique`: the family `J#_μ` exists and is unique.
* `isShiftedMacJ_linearIndependent`: the `J#_μ` are linearly independent.
* `isShiftedMacJ_span`: every `f` of degree at most `N` is a linear combination of the `J#_λ`
  with `|λ| ≤ N`.
* `exists_isShiftedLR`: the shifted Littlewood–Richardson coefficients `d^λ_{μν}` exist.

Proof of the interpolation lemma. Put `N = d + 1`. The substitution
`p°_k ↦ t^{-k d} (p_k - Σ_{j=0}^{d} t^{k j})` followed by `p_k ↦ x_0^k + ⋯ + x_d^k` sends `f` to a
symmetric polynomial `G` of total degree at most `d`, with
`f(q^λ) = G(q^{λ_d} t^0, q^{λ_{d-1}} t^1, …, q^{λ_0} t^d)` (`ShiftedInterp.shiftedEval_eq`).
Both maps are injective on degree at most `d` (the first is invertible, the second by
`SymFun.pNat_mem_range` and the fundamental theorem of symmetric polynomials). The vanishing of
`G` is the `n`-variable statement `ShiftedInterp.eq_zero_of_eval_interpPoint`, proved by induction
on `n` and then on `d`: setting one variable to `1` (an empty row) gives an `(n-1)`-variable
polynomial with the same property, so by symmetry `G(z + 1) = z_0 ⋯ z_{n-1} H_1(z)`, and
`H_1(q w - 1)` has the same property in degree `d - n`.

Existence follows by counting: the monomials `p°_ρ` with `|ρ| ≤ d` and the partitions `λ` with
`|λ| ≤ d` are equinumerous (`ρ(λ)` has one part `λ_i` for each row), so evaluation at the `q^λ`
is bijective on degree at most `d`.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

namespace ShiftedInterp

/-! ## Substitutions in polynomial rings -/

section Generic

variable {K : Type*} [Field K]

/-- Substituting `f` and then `g` is the substitution of the polynomials `g(f_i)`:
`g(f(p)) = p(g(f_i))_i`. -/
theorem aeval_aeval_poly {σ τ υ : Type*} (f : σ → MvPolynomial τ K) (g : τ → MvPolynomial υ K)
    (p : MvPolynomial σ K) : aeval g (aeval f p) = aeval (fun i => aeval g (f i)) p :=
  aeval_bind₁ g f p

/-- Evaluating the substitution `p(f_i)_i` at a point `x` is evaluating `p` at the point
`(f_i(x))_i`. -/
theorem eval_aeval_poly {σ τ : Type*} (f : σ → MvPolynomial τ K) (x : τ → K)
    (p : MvPolynomial σ K) : eval x (aeval f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

/-- A substitution by polynomials of total degree at most `1` does not raise the total degree. -/
theorem totalDegree_aeval_le {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ K) :
    (aeval f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  calc m i * (f i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = m i := mul_one _

/-- A substitution compatible with every permutation of the target variables preserves
symmetry. -/
theorem isSymmetric_aeval {n m : ℕ} (f : Fin n → MvPolynomial (Fin m) K)
    (hf : ∀ e : Equiv.Perm (Fin m), ∃ e' : Equiv.Perm (Fin n), ∀ i, rename e (f i) = f (e' i))
    {p : MvPolynomial (Fin n) K} (hp : p.IsSymmetric) : (aeval f p).IsSymmetric := by
  intro e
  obtain ⟨e', hcompat⟩ := hf e
  rw [← AlgHom.comp_apply, comp_aeval]
  have : (fun i => rename e (f i)) = f ∘ e' := funext hcompat
  rw [this, ← aeval_rename, hp e']

theorem totalDegree_affine_le {σ : Type*} (s c : K) (i : σ) :
    (C s * X i + C c : MvPolynomial σ K).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
  · rw [totalDegree_C, totalDegree_X]
  · rw [totalDegree_C]
    exact Nat.zero_le _

/-- The substitution `x_i ↦ s x_i + c` in every variable. -/
def affineSubst (n : ℕ) (s c : K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun i => C s * X i + C c

/-- Evaluating the substitution `x_i ↦ s x_i + c` of `p` at `x` is evaluating `p` at
`(s x_i + c)_i`. -/
theorem eval_affineSubst (n : ℕ) (s c : K) (x : Fin n → K) (p : MvPolynomial (Fin n) K) :
    eval x (affineSubst n s c p) = eval (fun i => s * x i + c) p := by
  rw [affineSubst, eval_aeval_poly]
  simp

/-- The substitution `x_i ↦ s x_i + c` sends symmetric polynomials to symmetric polynomials. -/
theorem isSymmetric_affineSubst (n : ℕ) (s c : K) {p : MvPolynomial (Fin n) K}
    (hp : p.IsSymmetric) : (affineSubst n s c p).IsSymmetric :=
  isSymmetric_aeval _ (fun e => ⟨e, fun i => by simp⟩) hp

/-- The substitution `x_i ↦ s x_i + c` does not raise the total degree. -/
theorem totalDegree_affineSubst_le (n : ℕ) (s c : K) (p : MvPolynomial (Fin n) K) :
    (affineSubst n s c p).totalDegree ≤ p.totalDegree :=
  totalDegree_aeval_le _ (fun i => totalDegree_affine_le s c i) p

theorem affineSubst_affineSubst (n : ℕ) (s c s' c' : K) (p : MvPolynomial (Fin n) K) :
    affineSubst n s' c' (affineSubst n s c p) = affineSubst n (s * s') (s * c' + c) p := by
  rw [affineSubst, affineSubst, affineSubst, aeval_aeval_poly]
  refine congrArg (fun f => aeval f p) (funext fun i => ?_)
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, C_mul, C_add]
  ring

theorem eq_zero_of_affineSubst_eq_zero {n : ℕ} {s c : K} (hs : s ≠ 0)
    {p : MvPolynomial (Fin n) K} (h : affineSubst n s c p = 0) : p = 0 := by
  have h2 := congrArg (affineSubst n s⁻¹ (-(c * s⁻¹))) h
  rw [affineSubst_affineSubst, map_zero, mul_inv_cancel₀ hs,
    show s * -(c * s⁻¹) + c = 0 by field_simp; ring] at h2
  rw [← h2, affineSubst]
  simp only [C_1, one_mul, C_0, add_zero]
  exact (aeval_X_left_apply p).symm

/-- If the substitution `x_0 ↦ 0`, `x_{i+1} ↦ x_i` sends `H` to `0`, then `x_0` divides `H`. -/
theorem X_zero_dvd_of_aeval_cons_zero {n : ℕ} {H : MvPolynomial (Fin (n + 1)) K}
    (h : aeval (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) K) H = 0) : X 0 ∣ H := by
  have key : ∀ p : MvPolynomial (Fin (n + 1)) K, Polynomial.eval 0 (finSuccEquiv K n p) =
      aeval (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) K) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes]
      simp
    | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, hp, map_mul]
      congr 1
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  have hc : (finSuccEquiv K n H).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, key, h]
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hc
  refine ⟨(finSuccEquiv K n).symm r, ?_⟩
  apply (finSuccEquiv K n).injective
  rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hr]

/-- The exponent vector of `x_0 x_1 ⋯ x_{n-1}`. -/
def onesVec (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

theorem sum_onesVec_add (n : ℕ) (m : Fin n →₀ ℕ) :
    (onesVec n + m).sum (fun _ e => e) = n + m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [onesVec_apply, Finset.sum_add_distrib]

theorem rename_monomial_onesVec (n : ℕ) (e : Equiv.Perm (Fin n)) :
    rename e (monomial (onesVec n) (1 : K)) = monomial (onesVec n) 1 := by
  have : Finsupp.mapDomain e (onesVec n) = onesVec n := by
    ext j
    rw [Finsupp.mapDomain_equiv_apply, onesVec_apply, onesVec_apply]
  rw [rename_monomial, this]

/-- If every variable occurs in every monomial of `H`, then
`H = x_0 ⋯ x_{n-1} · H.divMonomial (onesVec n)`. -/
theorem eq_monomial_mul_divMonomial {n : ℕ} {H : MvPolynomial (Fin n) K}
    (h : ∀ m ∈ H.support, ∀ i, m i ≠ 0) :
    H = monomial (onesVec n) 1 * H.divMonomial (onesVec n) := by
  have hmod : H.modMonomial (onesVec n) = 0 := by
    ext m
    by_cases hle : onesVec n ≤ m
    · rw [coeff_modMonomial_of_le _ hle, coeff_zero]
    · rw [coeff_modMonomial_of_not_le _ hle, coeff_zero]
      by_contra hne
      apply hle
      intro i
      rw [onesVec_apply]
      exact Nat.one_le_iff_ne_zero.mpr (h m (mem_support_iff.mpr hne) i)
  have := divMonomial_add_modMonomial H (onesVec n)
  rw [hmod, add_zero] at this
  exact this.symm

end Generic

/-! ## The vanishing lemma in `n` variables -/

section Claim

variable {K : Type*} [Field K]

/-- The point `(q^{a_0} t^0, q^{a_1} t^1, …, q^{a_{n-1}} t^{n-1})`. -/
def interpPoint (q t : K) {n : ℕ} (a : Fin n → ℕ) : Fin n → K := fun j => q ^ a j * t ^ (j : ℕ)

theorem monotone_cons_zero {n : ℕ} {b : Fin n → ℕ} (hb : Monotone b) :
    Monotone (Fin.cons 0 b : Fin (n + 1) → ℕ) := by
  intro i j
  refine Fin.cases (fun _ => by simp) (fun i' => ?_) i
  refine Fin.cases (fun h => absurd h (not_le.mpr (Fin.succ_pos i'))) (fun j' h => ?_) j
  simp only [Fin.cons_succ]
  exact hb (Fin.succ_le_succ_iff.mp h)

/-- **Vanishing lemma in `n` variables.** Let `q, t ≠ 0` with `q^a t^j ≠ 1` for `a ≥ 1`, `j ≥ 0`.
A symmetric polynomial `G` in `n` variables of total degree at most `d` that vanishes at
`(q^{a_j} t^j)_{j < n}` for every weakly increasing `a` with `Σ_j a_j ≤ d` is `0`. This is the
uniqueness in Knop, arXiv:q-alg/9603028v1, Theorem 2.3. Knop's points are `q^{λ_i} t^{-(i-1)}`
with `λ_1 ≥ ⋯ ≥ λ_n`, so the points here are Knop's, in reverse order and multiplied by `t^{n-1}`.
Knop's hypothesis is `q^a t^b ≠ 1` for `a, b ≥ 1`. Proved by induction on `n` and `d`. -/
theorem eq_zero_of_eval_interpPoint (q t : K) (hq : q ≠ 0) (ht : t ≠ 0)
    (hqt : ∀ a j : ℕ, 0 < a → q ^ a * t ^ j ≠ 1) :
    ∀ (n d : ℕ) (G : MvPolynomial (Fin n) K), G.IsSymmetric → G.totalDegree ≤ d →
      (∀ a : Fin n → ℕ, Monotone a → ∑ i, a i ≤ d → eval (interpPoint q t a) G = 0) →
        G = 0 := by
  intro n
  induction n with
  | zero =>
    intro d G _ _ h
    have h0 := h (fun i => i.elim0) (fun i => i.elim0) (by simp)
    rw [eq_C_of_isEmpty G, eval_C] at h0
    rw [eq_C_of_isEmpty G, h0, C_0]
  | succ n ih =>
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro G hsym hdeg hvan
      -- `H(z) = G(z + 1)`
      set H := affineSubst (n + 1) 1 1 G with hHdef
      have hGH : G = affineSubst (n + 1) 1 (-1) H := by
        rw [hHdef, affineSubst_affineSubst]
        norm_num
        rw [affineSubst]
        simp only [C_1, one_mul, C_0, add_zero]
        exact (aeval_X_left_apply G).symm
      have hHsym : H.IsSymmetric := isSymmetric_affineSubst _ _ _ hsym
      have hHdeg : H.totalDegree ≤ d := (totalDegree_affineSubst_le _ _ _ _).trans hdeg
      have hHeval : ∀ z, eval z H = eval (fun i => z i + 1) G := by
        intro z
        rw [hHdef, eval_affineSubst]
        simp
      -- `z_0 = 0`, that is `x_0 = 1` (an empty row), and `z_{k+1} = t w_k - 1`
      set ψ : Fin (n + 1) → MvPolynomial (Fin n) K := Fin.cons 0 (fun k => C t * X k + C (-1))
        with hψ
      have hG'sym : (aeval ψ H).IsSymmetric := by
        refine isSymmetric_aeval ψ
          (fun e => ⟨Equiv.Perm.decomposeFin.symm (0, e), fun i => ?_⟩) hHsym
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [hψ]
        · simp [hψ]
      have hG'deg : (aeval ψ H).totalDegree ≤ d := by
        refine (totalDegree_aeval_le ψ (fun i => ?_) H).trans hHdeg
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [hψ]
        · simp only [hψ, Fin.cons_succ]
          exact totalDegree_affine_le _ _ _
      have hG'van : ∀ b : Fin n → ℕ, Monotone b → ∑ i, b i ≤ d →
          eval (interpPoint q t b) (aeval ψ H) = 0 := by
        intro b hb hbd
        rw [eval_aeval_poly, hHeval]
        have hpt : (fun i => eval (interpPoint q t b) (ψ i) + 1) =
            interpPoint q t (Fin.cons 0 b : Fin (n + 1) → ℕ) := by
          funext i
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [hψ, interpPoint]
          · simp only [hψ, interpPoint, Fin.cons_succ, map_add, map_mul, eval_C, eval_X,
              Fin.val_succ]
            ring
        rw [hpt]
        exact hvan _ (monotone_cons_zero hb) (by rw [Fin.sum_cons]; simpa using hbd)
      have hG'0 : aeval ψ H = 0 := ih d _ hG'sym hG'deg hG'van
      -- hence `z_0` divides `H`, and by symmetry every `z_i` does
      have hres : aeval (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) K) H = 0 := by
        have : aeval (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) K) H =
            aeval (fun k => C t⁻¹ * (X k + C 1)) (aeval ψ H) := by
          rw [aeval_aeval_poly]
          refine congrArg (fun f => aeval f H) (funext fun i => ?_)
          refine Fin.cases ?_ (fun k => ?_) i
          · simp [hψ]
          · simp only [hψ, Fin.cons_succ, map_add, map_mul, aeval_C, aeval_X, algebraMap_eq]
            rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ht, C_1, one_mul, C_neg, C_1]
            ring
        rw [this, hG'0, map_zero]
      have hX0 : X 0 ∣ H := X_zero_dvd_of_aeval_cons_zero hres
      have hXi : ∀ i, X i ∣ H := by
        intro i
        have := map_dvd (rename (Equiv.swap 0 i)) hX0
        rwa [rename_X, Equiv.swap_apply_left, hHsym] at this
      have hsupp : ∀ m ∈ H.support, ∀ i, m i ≠ 0 := by
        intro m hm i hmi
        obtain ⟨r, hr⟩ := hXi i
        rw [mem_support_iff, hr, coeff_X_mul', if_neg (by simpa using hmi)] at hm
        exact hm rfl
      -- `H = z_0 ⋯ z_n · H_1`
      set H1 := H.divMonomial (onesVec (n + 1)) with hH1def
      have hHM : H = monomial (onesVec (n + 1)) 1 * H1 := eq_monomial_mul_divMonomial hsupp
      have hMne : (monomial (onesVec (n + 1)) (1 : K)) ≠ 0 := by
        rw [Ne, monomial_eq_zero]
        exact one_ne_zero
      have hH1sym : H1.IsSymmetric := by
        intro e
        apply mul_left_cancel₀ hMne
        have := hHsym e
        conv_rhs => rw [← hHM]
        conv_rhs => rw [← this, hHM, map_mul, rename_monomial_onesVec]
      have hH1deg : ∀ m ∈ H1.support, m.sum (fun _ e => e) + (n + 1) ≤ d := by
        intro m hm
        have hm' : onesVec (n + 1) + m ∈ H.support := by
          rw [mem_support_iff] at hm ⊢
          rwa [hH1def, coeff_divMonomial] at hm
        have := (le_totalDegree hm').trans hHdeg
        rw [sum_onesVec_add] at this
        omega
      have hH10 : H1 = 0 := by
        by_cases hd : d < n + 1
        · rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
          intro m hm
          have := hH1deg m hm
          omega
        · -- `G_2(w) = H_1(q w - 1)` vanishes at the points with `Σ_j b_j ≤ d - (n + 1)`
          have hG2sym := isSymmetric_affineSubst (n + 1) q (-1) hH1sym
          have hG2deg : (affineSubst (n + 1) q (-1) H1).totalDegree ≤ d - (n + 1) := by
            refine (totalDegree_affineSubst_le _ _ _ _).trans ?_
            unfold totalDegree
            refine Finset.sup_le fun m hm => ?_
            have := hH1deg m hm
            omega
          have hG2van : ∀ b : Fin (n + 1) → ℕ, Monotone b → ∑ i, b i ≤ d - (n + 1) →
              eval (interpPoint q t b) (affineSubst (n + 1) q (-1) H1) = 0 := by
            intro b hb hbd
            rw [eval_affineSubst]
            have hva := hvan (fun i => b i + 1)
              (fun i j hij => Nat.add_le_add_right (hb hij) 1)
              (by rw [Finset.sum_add_distrib]; simp; omega)
            rw [hGH, eval_affineSubst, hHM, map_mul, eval_monomial, one_mul] at hva
            have hfun : (fun i => 1 * interpPoint q t (fun i => b i + 1) i + -1) =
                (fun i => q * interpPoint q t b i + -1) := by
              funext i
              simp only [interpPoint]
              ring
            rw [← hfun]
            refine (mul_eq_zero.mp hva).resolve_left ?_
            rw [Finsupp.prod]
            refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
            simp only [interpPoint, one_mul]
            rw [← sub_eq_add_neg, sub_ne_zero]
            exact hqt _ _ (Nat.succ_pos _)
          exact eq_zero_of_affineSubst_eq_zero hq
            (ihd (d - (n + 1)) (by omega) _ hG2sym hG2deg hG2van)
      rw [hGH, hHM, hH10, mul_zero, map_zero]

end Claim

/-! ## The parameters `q, t` -/

/-- The parameter `q` is nonzero in `ℚ(q,t)`. -/
theorem macQ_ne_zero : macQ ≠ 0 := by
  rw [macQ, Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt)]
  exact X_ne_zero 0

/-- The parameter `t` is nonzero in `ℚ(q,t)`. -/
theorem macT_ne_zero : macT ≠ 0 := by
  rw [macT, Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt)]
  exact X_ne_zero 1

/-- `q^a t^j ≠ 1` in `ℚ(q,t)` unless `a = j = 0`. -/
theorem macQ_pow_mul_macT_pow_ne_one {a j : ℕ} (h : a ≠ 0 ∨ j ≠ 0) :
    macQ ^ a * macT ^ j ≠ 1 := by
  intro hq
  rw [macQ, macT, ← map_pow, ← map_pow, ← map_mul,
    ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) QQt)] at hq
  have h2 := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt hq
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, ← C_1, C_apply] at h2
  have h3 := (monomial_left_injective (one_ne_zero (α := ℚ))) h2
  have h0 := DFunLike.congr_fun h3 0
  have h1 := DFunLike.congr_fun h3 1
  simp at h0 h1
  omega

/-- The factor `u_λ = (-1)^{|λ|} q^{n(λ')} t^{-2 n(λ)}` of `uFactor` is nonzero. -/
theorem uFactor_ne_zero (lam : YoungDiagram) : uFactor lam ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ macQ_ne_zero)) (zpow_ne_zero _ macT_ne_zero)

/-- `j_λ = Π_{c ∈ λ} (1 - q^{a(c)+1} t^{l(c)}) (1 - q^{a(c)} t^{l(c)+1}) ≠ 0` in `ℚ(q,t)`. -/
theorem macNorm_ne_zero (lam : YoungDiagram) : macNorm macQ macT lam ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun c _ => mul_ne_zero ?_ ?_
  · exact sub_ne_zero.mpr (macQ_pow_mul_macT_pow_ne_one (Or.inl (Nat.succ_ne_zero _))).symm
  · exact sub_ne_zero.mpr (macQ_pow_mul_macT_pow_ne_one (Or.inr (Nat.succ_ne_zero _))).symm

/-! ## Degrees of shifted symmetric functions -/

/-- The power types `ρ` with `|ρ| ≤ d`. -/
def powSet (d : ℕ) : Set PowType := {ρ | ρ.size ≤ d}

/-- The partitions `λ` with `|λ| ≤ d`. -/
def ydSet (d : ℕ) : Set YoungDiagram := {lam | lam.size ≤ d}

/-- The span of the monomials `p°_ρ` with `|ρ| ≤ d`. -/
def degSub (d : ℕ) : Submodule QQt (SymFun QQt) := restrictSupport QQt (powSet d)

/-- `f` has degree at most `d` (for `deg p°_k = k`) if and only if it lies in the span `degSub d`
of the monomials `p°_ρ` with `|ρ| ≤ d`. -/
theorem degLE_iff_mem {f : SymFun QQt} {d : ℕ} : DegLE f d ↔ f ∈ degSub d := by
  rw [degSub, mem_restrictSupport_iff]
  constructor
  · intro h ρ hρ
    exact h ρ (mem_support_iff.mp hρ)
  · intro h ρ hρ
    exact h (mem_support_iff.mpr hρ)

/-- The size of power types is additive: `|ρ + σ| = |ρ| + |σ|`. -/
theorem powType_size_add (ρ σ : PowType) : (ρ + σ).size = ρ.size + σ.size := by
  unfold PowType.size
  exact Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)

/-- The power type with `m` parts equal to `k` and no other parts has size `k m`. -/
theorem powType_size_single (k : ℕ+) (m : ℕ) :
    PowType.size (Finsupp.single k m) = (k : ℕ) * m := by
  unfold PowType.size
  exact Finsupp.sum_single_index (mul_zero _)

/-- For every `k`, `k · m_k(ρ) ≤ |ρ|`, where `m_k(ρ)` is the number of parts of `ρ` equal to `k`. -/
theorem powType_mul_le_size (ρ : PowType) (k : ℕ+) : (k : ℕ) * ρ k ≤ ρ.size := by
  by_cases hk : k ∈ ρ.support
  · unfold PowType.size Finsupp.sum
    exact Finset.single_le_sum (f := fun i : ℕ+ => (i : ℕ) * ρ i) (fun _ _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk, mul_zero]
    exact Nat.zero_le _

theorem degLE_mono {f : SymFun QQt} {d e : ℕ} (hf : DegLE f d) (hde : d ≤ e) : DegLE f e :=
  fun ρ hρ => (hf ρ hρ).trans hde

theorem degLE_mul {f g : SymFun QQt} {a b : ℕ} (hf : DegLE f a) (hg : DegLE g b) :
    DegLE (f * g) (a + b) := by
  intro ρ hρ
  rw [coeff_mul] at hρ
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, powType_size_add]
  exact Nat.add_le_add (hf _ (left_ne_zero_of_mul hne)) (hg _ (right_ne_zero_of_mul hne))

theorem degLE_C (c : QQt) : DegLE (C c) 0 := by
  intro ρ hρ
  rw [coeff_C] at hρ
  split_ifs at hρ with h
  · rw [← h]
    simp [PowType.size]
  · exact absurd rfl hρ

/-- The variable `p°_k` has degree at most `k`. -/
theorem degLE_X (k : ℕ+) : DegLE (X k) k := by
  intro ρ hρ
  rw [coeff_X'] at hρ
  split_ifs at hρ with h
  · rw [← h, powType_size_single, mul_one]
  · exact absurd rfl hρ

/-- If `f` has degree at most `a`, then `f^m` has degree at most `a m`. -/
theorem degLE_pow {f : SymFun QQt} {a : ℕ} (hf : DegLE f a) (m : ℕ) : DegLE (f ^ m) (a * m) := by
  induction m with
  | zero =>
    rw [pow_zero, ← C_1]
    exact degLE_mono (degLE_C 1) (Nat.zero_le _)
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one]
    exact degLE_mul ih hf

theorem degLE_prod {ι : Type*} (s : Finset ι) (g : ι → SymFun QQt) (w : ι → ℕ)
    (h : ∀ i ∈ s, DegLE (g i) (w i)) : DegLE (∏ i ∈ s, g i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ← C_1]
    exact degLE_C 1
  | insert _ _ ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact degLE_mul (h _ (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A substitution `p°_k ↦ f_k` with `f_k` of degree at most `k` does not raise the degree. -/
theorem degLE_aeval {f : ℕ+ → SymFun QQt} (hf : ∀ k, DegLE (f k) k) {p : SymFun QQt} {d : ℕ}
    (hp : DegLE p d) : DegLE (aeval f p) d := by
  rw [degLE_iff_mem, p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun ρ hρ => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, ← degLE_iff_mem]
  have h1 := degLE_mul (degLE_C (coeff ρ p))
    (degLE_prod ρ.support (fun k => f k ^ ρ k) (fun k => (k : ℕ) * ρ k)
      (fun k _ => degLE_pow (hf k) (ρ k)))
  rw [zero_add] at h1
  exact degLE_mono h1 (hp ρ (mem_support_iff.mp hρ))

/-! ## Evaluation in finitely many variables -/

/-- `p_k(x_0, …, x_{N-1})` has total degree at most `k`. -/
theorem totalDegree_psum_le (N k : ℕ) : (psum (Fin N) QQt k).totalDegree ≤ k := by
  rw [psum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [totalDegree_X_pow]

/-- If `g` has degree at most `d` for the grading in which the variable `k` has degree `k`
(`DegLE`), then its evaluation `X k ↦ x_0^k + ⋯ + x_{N-1}^k` in `N` variables (`toPoly N`) has
total degree at most `d`. -/
theorem totalDegree_toPoly_le {N d : ℕ} {g : SymFun QQt} (hg : DegLE g d) :
    (SymFun.toPoly N g).totalDegree ≤ d := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun ρ hρ => ?_)
  rw [SymFun.toPoly, aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans ?_ (hg ρ (mem_support_iff.mp hρ))
  unfold PowType.size Finsupp.sum
  refine Finset.sum_le_sum fun k _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (totalDegree_psum_le N k)

/-- The evaluation `p_k ↦ x_0^k + ⋯ + x_{N-1}^k` of every `g` is a symmetric polynomial. -/
theorem isSymmetric_toPoly (N : ℕ) (g : SymFun QQt) : (SymFun.toPoly N g).IsSymmetric := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [SymFun.toPoly, aeval_C, MvPolynomial.algebraMap_eq]
    exact IsSymmetric.C a
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p k hp =>
    rw [map_mul, SymFun.toPoly, aeval_X]
    exact hp.mul (psum_isSymmetric _ _ _)

/-- For `d ≤ N`, every `f` of degree at most `d` is a polynomial in `e_1, …, e_N`: it lies in the
range of the map `E_i ↦ e_{i+1}` (`SymFun.eAlgHom N`). -/
theorem mem_range_eAlgHom_of_degLE {N d : ℕ} (hd : d ≤ N) {f : SymFun QQt} (hf : DegLE f d) :
    f ∈ (SymFun.eAlgHom N).range := by
  rw [f.as_sum]
  refine sum_mem fun ρ hρ => ?_
  rw [monomial_eq]
  refine mul_mem (by rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ _) ?_
  simp only [Finsupp.prod]
  refine prod_mem fun k hk => pow_mem ?_ _
  have hkd : (k : ℕ) ≤ d := by
    have hρk : 0 < ρ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hk)
    exact le_trans (Nat.le_mul_of_pos_right _ hρk)
      ((powType_mul_le_size ρ k).trans (hf ρ (mem_support_iff.mp hρ)))
  have hX : (X k : SymFun QQt) = SymFun.pNat k := by
    simp only [SymFun.pNat, dif_pos k.pos, SymFun.p]
    rfl
  rw [hX]
  exact SymFun.pNat_mem_range N k k.pos (hkd.trans hd)

/-- On shifted symmetric functions of degree at most `d ≤ N`, the evaluation
`p_k ↦ x_0^k + ⋯ + x_{N-1}^k` is injective. -/
theorem toPoly_eq_zero_of_degLE {N d : ℕ} (hd : d ≤ N) {f : SymFun QQt} (hf : DegLE f d)
    (h : SymFun.toPoly N f = 0) : f = 0 := by
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 (mem_range_eAlgHom_of_degLE hd hf)
  have h2 : ((symmetricSubalgebra (Fin N) QQt).val.comp (esymmAlgHom (Fin N) QQt N)) g = 0 := by
    rw [← SymFun.toPoly_comp_eAlgHom]
    exact h
  have h3 : esymmAlgHom (Fin N) QQt N g = 0 := by
    simpa using h2
  have h4 : g = 0 := esymmAlgHom_injective (σ := Fin N) (R := QQt) (n := N) (by simp)
    (h3.trans (map_zero _).symm)
  rw [h4, map_zero]

/-- `t^{-k d}`. -/
def shiftScale (d : ℕ) (k : ℕ+) : QQt := macT ^ (-((k : ℕ) * d : ℤ))

/-- `Σ_{j=0}^{d} t^{k j}`. -/
def shiftConst (d : ℕ) (k : ℕ+) : QQt := ∑ j ∈ Finset.range (d + 1), macT ^ ((k : ℕ) * j)

/-- The substitution `p°_k ↦ t^{-k d} (p_k - Σ_{j=0}^{d} t^{k j})`. -/
def shiftSubst (d : ℕ) : SymFun QQt →ₐ[QQt] SymFun QQt :=
  aeval fun k => C (shiftScale d k) * (X k - C (shiftConst d k))

theorem shiftScale_ne_zero (d : ℕ) (k : ℕ+) : shiftScale d k ≠ 0 := zpow_ne_zero _ macT_ne_zero

theorem eq_zero_of_shiftSubst_eq_zero {d : ℕ} {f : SymFun QQt} (h : shiftSubst d f = 0) :
    f = 0 := by
  have key :
      aeval (fun k => C (shiftScale d k)⁻¹ * X k + C (shiftConst d k)) (shiftSubst d f) = f := by
    rw [shiftSubst, aeval_aeval_poly]
    conv_rhs => rw [← aeval_X_left_apply f]
    refine congrArg (fun g => aeval g f) (funext fun k => ?_)
    simp only [map_mul, map_sub, aeval_C, aeval_X, algebraMap_eq]
    rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (shiftScale_ne_zero d k),
      C_1, one_mul]
  rw [← key, h, map_zero]

theorem degLE_shiftSubst {d : ℕ} {f : SymFun QQt} (hf : DegLE f d) :
    DegLE (shiftSubst d f) d := by
  refine degLE_aeval (fun k => ?_) hf
  have h1 : DegLE (X k - C (shiftConst d k)) k := by
    rw [degLE_iff_mem]
    exact Submodule.sub_mem _ (degLE_iff_mem.mp (degLE_X k))
      (degLE_iff_mem.mp (degLE_mono (degLE_C _) (Nat.zero_le _)))
  have h2 := degLE_mul (degLE_C (shiftScale d k)) h1
  rwa [zero_add] at h2

/-- The row `i` of `λ` (rows from `0`) is empty when `ℓ(λ) ≤ i`. -/
theorem rowLen_eq_zero_of_length_le {lam : YoungDiagram} {i : ℕ} (hi : lam.length ≤ i) :
    lam.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have := YoungDiagram.mem_iff_lt_colLen.mp hmem
  unfold YoungDiagram.length at hi
  omega

/-- For `ℓ(λ) ≤ d + 1`, `f(q^λ) = G(q^{λ_d} t^0, q^{λ_{d-1}} t^1, …, q^{λ_0} t^d)` with
`G = toPoly (d + 1) (shiftSubst d f)`. -/
theorem shiftedEval_eq (d : ℕ) (lam : YoungDiagram) (hlam : lam.length ≤ d + 1)
    (f : SymFun QQt) :
    shiftedEval lam f =
      eval (interpPoint macQ macT (fun j : Fin (d + 1) => lam.rowLen (d - j)))
        (SymFun.toPoly (d + 1) (shiftSubst d f)) := by
  have hhom : shiftedEval lam =
      (aeval (interpPoint macQ macT (fun j : Fin (d + 1) => lam.rowLen (d - j)))).comp
        ((SymFun.toPoly (d + 1)).comp (shiftSubst d)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, shiftedEval, aeval_X, shiftSubst, SymFun.toPoly, map_mul,
      map_sub, aeval_C, algebraMap_eq, psum, map_sum, map_pow]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, interpPoint]
    rw [shiftedPowerSumAt, Fin.sum_univ_eq_sum_range
      (fun j => (macQ ^ lam.rowLen (d - j) * macT ^ j) ^ (k : ℕ)) (d + 1), shiftConst,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_subset (Finset.range_subset_range.mpr hlam)
      (fun i _ hi => by rw [rowLen_eq_zero_of_length_le (by simpa using hi)]; simp)]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show d + 1 - 1 - j = d - j by omega, shiftScale,
      show (-(((k : ℕ) : ℤ) * ((d - j : ℕ) : ℤ))) = -(((k : ℕ) : ℤ) * (d : ℤ)) +
        (((k : ℕ) * j : ℕ) : ℤ) by push_cast [Nat.cast_sub hj']; ring,
      zpow_add₀ macT_ne_zero, zpow_natCast]
    ring
  rw [hhom]
  rfl

/-- The partition with rows `b 0 ≥ b 1 ≥ ⋯ ≥ b (n - 1)` (rows from `0`). -/
def ydOfAntitone (b : ℕ → ℕ) (hb : Antitone b) (n : ℕ) : YoungDiagram where
  cells := (Finset.range n).biUnion fun i => (Finset.range (b i)).image fun j => (i, j)
  isLowerSet := by
    intro c c' hle hc
    simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, Set.mem_iUnion,
      Set.mem_image, Finset.mem_coe, Finset.mem_range, Set.mem_Iio] at hc ⊢
    obtain ⟨i, hi, j, hj, rfl⟩ := hc
    refine ⟨c'.1, lt_of_le_of_lt hle.1 hi, c'.2, ?_, rfl⟩
    exact lt_of_le_of_lt hle.2 (lt_of_lt_of_le hj (hb hle.1))

theorem mem_ydOfAntitone {b : ℕ → ℕ} {hb : Antitone b} {n i j : ℕ} :
    (i, j) ∈ ydOfAntitone b hb n ↔ i < n ∧ j < b i := by
  rw [← YoungDiagram.mem_cells]
  simp [ydOfAntitone]

/-- For `i < n`, the row `i` of `ydOfAntitone b hb n` has length `b i`. -/
theorem rowLen_ydOfAntitone {b : ℕ → ℕ} {hb : Antitone b} {n i : ℕ} (hi : i < n) :
    (ydOfAntitone b hb n).rowLen i = b i :=
  eq_of_forall_lt_iff fun j => by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_ydOfAntitone]
    exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩

/-- The partition `ydOfAntitone b hb n` has at most `n` rows. -/
theorem length_ydOfAntitone_le (b : ℕ → ℕ) (hb : Antitone b) (n : ℕ) :
    (ydOfAntitone b hb n).length ≤ n := by
  by_contra hlt
  push_neg at hlt
  have : (n, 0) ∈ ydOfAntitone b hb n := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  rw [mem_ydOfAntitone] at this
  exact lt_irrefl n this.1

theorem size_ydOfAntitone (b : ℕ → ℕ) (hb : Antitone b) (n : ℕ) :
    (ydOfAntitone b hb n).size = ∑ i ∈ Finset.range n, b i := by
  rw [YoungDiagram.size, ydOfAntitone, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (fun j j' h => by simpa using h), Finset.card_range]
  · intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_image] at hc hc'
    obtain ⟨j, _, rfl⟩ := hc
    obtain ⟨j', _, h⟩ := hc'
    exact hii' (congrArg Prod.fst h).symm

end ShiftedInterp

open ShiftedInterp

/-- **Interpolation lemma.** A shifted symmetric function of degree at most `d` that vanishes at
`q^λ` for every partition `λ` with `|λ| ≤ d` is `0`. This is the uniqueness of the polynomials
`P*_μ` in Okounkov, arXiv:q-alg/9605013v2, §4 (4.2)–(4.3) (stated there for `n` variables), for
infinitely many variables. Proved from `ShiftedInterp.eq_zero_of_eval_interpPoint` (module
docstring). -/
theorem eq_zero_of_shiftedEval_eq_zero {f : SymFun QQt} {d : ℕ} (hf : DegLE f d)
    (h : ∀ lam : YoungDiagram, lam.size ≤ d → shiftedEval lam f = 0) : f = 0 := by
  have hT : DegLE (shiftSubst d f) d := degLE_shiftSubst hf
  have hG : SymFun.toPoly (d + 1) (shiftSubst d f) = 0 := by
    refine eq_zero_of_eval_interpPoint macQ macT macQ_ne_zero macT_ne_zero
      (fun a j ha => macQ_pow_mul_macT_pow_ne_one (Or.inl ha.ne')) (d + 1) d _
      (isSymmetric_toPoly _ _) (totalDegree_toPoly_le hT) ?_
    intro a ha had
    set b : ℕ → ℕ := fun i => if h : i < d + 1 then a ⟨d - i, by omega⟩ else 0 with hbdef
    have hb : Antitone b := by
      intro i i' hii'
      simp only [hbdef]
      split_ifs with h1 h2
      · exact ha (Fin.mk_le_mk.mpr (by omega))
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hba : ∀ j : Fin (d + 1), b (d - j) = a j := by
      intro j
      simp only [hbdef, dif_pos (show d - (j : ℕ) < d + 1 by omega)]
      congr 1
      ext
      simp only
      omega
    have hrow : (fun j : Fin (d + 1) => (ydOfAntitone b hb (d + 1)).rowLen (d - j)) = a := by
      funext j
      rw [rowLen_ydOfAntitone (by omega), hba]
    have hsize : (ydOfAntitone b hb (d + 1)).size ≤ d := by
      rw [size_ydOfAntitone, ← Finset.sum_range_reflect, ← Fin.sum_univ_eq_sum_range]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) had
      rw [show d + 1 - 1 - (j : ℕ) = d - j by omega, hba]
    rw [← hrow, ← shiftedEval_eq d _ (length_ydOfAntitone_le b hb (d + 1))]
    exact h _ hsize
  exact eq_zero_of_shiftSubst_eq_zero (toPoly_eq_zero_of_degLE (Nat.le_succ d) hT hG)

namespace ShiftedInterp

/-! ## Counting -/

theorem powSet_finite (d : ℕ) : (powSet d).Finite := by
  classical
  let g : PowType := Finsupp.onFinset ((Finset.range d).image Nat.succPNat)
    (fun k => if (k : ℕ) ≤ d then d else 0) (by
      intro k hk
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
      rw [Finset.mem_image]
      refine ⟨k.natPred, Finset.mem_range.mpr ?_, PNat.succPNat_natPred k⟩
      have h1 := PNat.natPred_add_one k
      omega)
  refine (Set.finite_Iic g).subset fun ρ hρ => ?_
  rw [Set.mem_Iic]
  intro k
  have h1 := powType_mul_le_size ρ k
  have h2 : ρ.size ≤ d := hρ
  have hk := k.pos
  simp only [g, Finsupp.onFinset_apply]
  split_ifs with hkd
  · exact le_trans (Nat.le_mul_of_pos_left _ hk) (h1.trans h2)
  · by_contra hne
    have : (k : ℕ) ≤ k * ρ k := Nat.le_mul_of_pos_right _ (by omega)
    omega

instance (d : ℕ) : Finite (powSet d) := (powSet_finite d).to_subtype

theorem size_toFinsupp (s : Multiset ℕ+) :
    PowType.size (Multiset.toFinsupp s) = (s.map fun k : ℕ+ => (k : ℕ)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [PowType.size]
  | cons a s ih =>
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton, powType_size_add,
      powType_size_single, ih, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, mul_one]

/-- `ρ(λ)`: one part `λ_i` for each nonzero row `λ_i` of `λ`. -/
def powOfYD (lam : YoungDiagram) : PowType :=
  Multiset.toFinsupp ((lam.rowLens : Multiset ℕ).map Nat.toPNat')

theorem map_val_map_toPNat' {s : Multiset ℕ} (hs : ∀ x ∈ s, 0 < x) :
    (s.map Nat.toPNat').map (fun k : ℕ+ => (k : ℕ)) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  exact Multiset.map_congr rfl fun x hx => by simp [Nat.toPNat'_coe, hs x hx]

/-- The sum of the row lengths of `λ` is `|λ|`. -/
theorem sum_rowLens (lam : YoungDiagram) : lam.rowLens.sum = lam.size := by
  rw [YoungDiagram.size_eq_sum_rowLen, YoungDiagram.rowLens, Finset.sum_eq_multiset_sum,
    Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]
  rfl

theorem size_powOfYD (lam : YoungDiagram) : PowType.size (powOfYD lam) = lam.size := by
  rw [powOfYD, size_toFinsupp, map_val_map_toPNat' (fun x hx => lam.pos_of_mem_rowLens x hx),
    Multiset.sum_coe, sum_rowLens]

theorem powOfYD_injective : Function.Injective powOfYD := by
  intro lam mu h
  have h1 := Multiset.toFinsupp.injective h
  have h2 := congrArg (Multiset.map (fun k : ℕ+ => (k : ℕ))) h1
  rw [map_val_map_toPNat' (fun x hx => lam.pos_of_mem_rowLens x hx),
    map_val_map_toPNat' (fun x hx => mu.pos_of_mem_rowLens x hx), Multiset.coe_eq_coe] at h2
  have h3 := List.Perm.eq_of_sortedGE lam.rowLens_sorted mu.rowLens_sorted h2
  exact YoungDiagram.equivListRowLens.injective (Subtype.ext h3)

/-- `λ ↦ ρ(λ)`, from partitions of size at most `d` to power types of size at most `d`. -/
def ydToPow (d : ℕ) (lam : ydSet d) : powSet d :=
  ⟨powOfYD lam.1, show PowType.size (powOfYD lam.1) ≤ d by rw [size_powOfYD]; exact lam.2⟩

theorem ydToPow_injective (d : ℕ) : Function.Injective (ydToPow d) :=
  fun _ _ h => Subtype.ext (powOfYD_injective (congrArg Subtype.val h))

instance (d : ℕ) : Finite (ydSet d) := Finite.of_injective _ (ydToPow_injective d)

theorem ydSet_finite (d : ℕ) : (ydSet d).Finite := Set.toFinite _

instance (d : ℕ) : FiniteDimensional QQt (degSub d) :=
  Module.Finite.of_basis (basisRestrictSupport QQt (powSet d))

/-- Evaluation at `q^λ` for all `λ` with `|λ| ≤ d`. -/
def evalMap (d : ℕ) : degSub d →ₗ[QQt] (ydSet d → QQt) :=
  LinearMap.pi fun lam => (shiftedEval lam.1).toLinearMap.comp (degSub d).subtype

/-- Evaluation at `q^λ` for all `λ` with `|λ| ≤ d` is injective on the shifted symmetric
functions of degree at most `d`. -/
theorem evalMap_injective (d : ℕ) : Function.Injective (evalMap d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  exact Subtype.ext (eq_zero_of_shiftedEval_eq_zero (degLE_iff_mem.mpr f.2)
    (fun lam hlam => congrFun hf ⟨lam, hlam⟩))

/-- The shifted symmetric functions of degree at most `d` form a space of dimension the number
of partitions `λ` with `|λ| ≤ d`. -/
theorem finrank_degSub (d : ℕ) : Module.finrank QQt (degSub d) = Nat.card (ydSet d) := by
  have : Fintype (ydSet d) := Fintype.ofFinite _
  have h1 := LinearMap.finrank_le_finrank_of_injective (evalMap_injective d)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1
  have h2 := Nat.card_le_card_of_injective _ (ydToPow_injective d)
  have h3 : Module.finrank QQt (degSub d) = Nat.card (powSet d) :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport QQt (powSet d))
  omega

/-- Evaluation at `q^λ` for all `λ` with `|λ| ≤ d`, on the shifted symmetric functions of degree
at most `d`, is surjective onto the vectors of values indexed by the `λ` with `|λ| ≤ d`. -/
theorem evalMap_surjective (d : ℕ) : Function.Surjective (evalMap d) := by
  have : Fintype (ydSet d) := Fintype.ofFinite _
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp (evalMap_injective d)
  rw [finrank_degSub, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- For any values `v λ`, there is a shifted symmetric function of degree at most `d` with
value `v λ` at `q^λ` for every `λ` with `|λ| ≤ d`. -/
theorem exists_interpolant (d : ℕ) (v : YoungDiagram → QQt) :
    ∃ f : SymFun QQt, DegLE f d ∧
      ∀ lam : YoungDiagram, lam.size ≤ d → shiftedEval lam f = v lam := by
  obtain ⟨f, hf⟩ := evalMap_surjective d (fun lam => v lam.1)
  exact ⟨f.1, degLE_iff_mem.mpr f.2, fun lam hlam => congrFun hf ⟨lam, hlam⟩⟩

end ShiftedInterp

/-- **Existence of the integral shifted Macdonald functions** `J#_μ`. There is a family `J#_μ` of
shifted symmetric functions over `ℚ(q,t)` with `J#_μ` of degree at most `|μ|`, `J#_μ(q^λ) = 0` for
`λ ≠ μ` with `|λ| ≤ |μ|`, and `J#_μ(q^μ) = u_μ j_μ` (`IsShiftedMacJ`). Existence of the
interpolation polynomials is Knop, arXiv:q-alg/9603028v1, Theorem 2.4 (b), in `n` variables and
with leading monomial `m_μ` of coefficient `1`, and Okounkov, arXiv:q-alg/9605013v2, §4 (4.2)–(4.3)
and Proposition 4.1, with `P*_μ(q^μ) = H(μ)`. Here `J#_μ = Π_s (1 - q^{a(s)} t^{l(s)+1}) P*_μ`
over the boxes `s` of `μ`, since `u_μ j_μ = H(μ) Π_s (1 - q^{a(s)} t^{l(s)+1})`. Proved by
interpolation in each degree (module docstring). -/
theorem exists_isShiftedMacJ : ∃ Js : YoungDiagram → SymFun QQt, IsShiftedMacJ Js := by
  classical
  have h : ∀ μ : YoungDiagram, ∃ f : SymFun QQt, DegLE f μ.size ∧
      ∀ lam : YoungDiagram, lam.size ≤ μ.size →
        shiftedEval lam f = if lam = μ then uFactor μ * macNorm macQ macT μ else 0 :=
    fun μ => exists_interpolant μ.size _
  choose Js hdeg hval using h
  refine ⟨Js, hdeg, fun μ lam hne hle => ?_, fun μ => ?_⟩
  · rw [hval μ lam hle, if_neg hne]
  · rw [hval μ μ le_rfl, if_pos rfl]

/-- **Uniqueness of the integral shifted Macdonald functions** `J#_μ`. Two families that both
satisfy the conditions of `IsShiftedMacJ` (degree at most `|μ|`, vanishing at `q^λ` for `λ ≠ μ`
with `|λ| ≤ |μ|`, value `u_μ j_μ` at `q^μ`) are equal. Uniqueness is in Knop,
arXiv:q-alg/9603028v1, Theorem 2.4 (b), and Okounkov, arXiv:q-alg/9605013v2, §4, after (4.3).
Proved from `eq_zero_of_shiftedEval_eq_zero` applied to the difference. -/
theorem isShiftedMacJ_unique {Js Js' : YoungDiagram → SymFun QQt} (h1 : IsShiftedMacJ Js)
    (h2 : IsShiftedMacJ Js') : Js = Js' := by
  funext μ
  rw [← sub_eq_zero]
  refine eq_zero_of_shiftedEval_eq_zero (d := μ.size) ?_ fun lam hlam => ?_
  · rw [degLE_iff_mem]
    exact Submodule.sub_mem _ (degLE_iff_mem.mp (h1.deg μ)) (degLE_iff_mem.mp (h2.deg μ))
  · rw [map_sub, sub_eq_zero]
    by_cases hlμ : lam = μ
    · rw [hlμ, h1.diag, h2.diag]
    · rw [h1.vanish μ lam hlμ hlam, h2.vanish μ lam hlμ hlam]

/-- The `J#_μ` are linearly independent over `ℚ(q,t)`. Proved by evaluating a vanishing linear
combination at `q^λ` for a `λ` of least size among those with a nonzero coefficient. -/
theorem isShiftedMacJ_linearIndependent {Js : YoungDiagram → SymFun QQt}
    (hJs : IsShiftedMacJ Js) : LinearIndependent QQt Js := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push_neg at hne
  obtain ⟨i0, hi0s, hi0⟩ := hne
  have hT : (s.filter fun j => g j ≠ 0).Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0s, hi0⟩⟩
  obtain ⟨i, hiT, hmin⟩ := Finset.exists_min_image _ YoungDiagram.size hT
  obtain ⟨hi_s, hi⟩ := Finset.mem_filter.mp hiT
  have h := congrArg (shiftedEval i) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · rw [map_smul, hJs.diag, smul_eq_mul] at h
    exact mul_ne_zero hi (mul_ne_zero (uFactor_ne_zero i) (macNorm_ne_zero i)) h
  · intro j hjs hji
    rw [map_smul, smul_eq_mul]
    by_cases hj : g j = 0
    · rw [hj, zero_mul]
    · rw [hJs.vanish j i (Ne.symm hji) (hmin j (Finset.mem_filter.mpr ⟨hjs, hj⟩)), mul_zero]
  · intro h'
    exact absurd hi_s h'

/-- Every shifted symmetric function of degree at most `N` is a linear combination of the
`J#_λ` with `|λ| ≤ N`. Proved from `isShiftedMacJ_linearIndependent` and the dimension
`finrank_degSub` of the space of such functions. -/
theorem isShiftedMacJ_span {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {f : SymFun QQt} {N : ℕ} (hf : DegLE f N) (s : Finset YoungDiagram)
    (hs : ∀ lam, lam ∈ s ↔ lam.size ≤ N) :
    ∃ c : YoungDiagram → QQt, f = ∑ lam ∈ s, c lam • Js lam := by
  classical
  let v : s → degSub N := fun lam =>
    ⟨Js lam.1, degLE_iff_mem.mp (degLE_mono (hJs.deg lam.1) ((hs lam.1).mp lam.2))⟩
  have hli : LinearIndependent QQt v := by
    refine LinearIndependent.of_comp (degSub N).subtype ?_
    exact (isShiftedMacJ_linearIndependent hJs).comp _ Subtype.val_injective
  have hne : Nonempty s := ⟨⟨⊥, (hs ⊥).mpr (by simp [YoungDiagram.size])⟩⟩
  have hcard : Fintype.card s = Module.finrank QQt (degSub N) := by
    rw [finrank_degSub, Fintype.card_coe, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun lam => (hs lam).trans Iff.rfl)
  have hspan := hli.span_eq_top_of_card_eq_finrank hcard
  have hmem : (⟨f, degLE_iff_mem.mp hf⟩ : degSub N) ∈ Submodule.span QQt (Set.range v) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun QQt).mp hmem
  refine ⟨fun lam => if h : lam ∈ s then c ⟨lam, h⟩ else 0, ?_⟩
  have hc' : ∑ i, ((c i • v i : degSub N) : SymFun QQt) = f := by
    rw [← Submodule.coe_sum, hc]
  rw [← hc', ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun lam _ => ?_
  simp only [dif_pos lam.2, Subtype.coe_eta]
  rfl

/-- **Existence of the shifted Macdonald Littlewood–Richardson coefficients** `d^λ_{μν}(q,t)`:
`J#_μ J#_ν = Σ_{|λ| ≤ |μ|+|ν|} d^λ_{μν} J#_λ`, as defined in `congruences.tex` §3.1. Proved from
`isShiftedMacJ_span`, since `J#_μ J#_ν` has degree at most `|μ| + |ν|`. -/
theorem exists_isShiftedLR {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) :
    ∃ d : YoungDiagram → YoungDiagram → YoungDiagram → QQt, IsShiftedLR Js d := by
  classical
  have h : ∀ μ ν : YoungDiagram, ∃ c : YoungDiagram → QQt,
      Js μ * Js ν = ∑ lam ∈ (ydSet_finite (μ.size + ν.size)).toFinset, c lam • Js lam :=
    fun μ ν => isShiftedMacJ_span hJs (degLE_mul (hJs.deg μ) (hJs.deg ν)) _
      (fun lam => (Set.Finite.mem_toFinset _).trans Iff.rfl)
  choose c hc using h
  refine ⟨fun μ ν lam => if lam.size ≤ μ.size + ν.size then c μ ν lam else 0, ?_, ?_⟩
  · intro μ ν s hs
    have hs' : s = (ydSet_finite (μ.size + ν.size)).toFinset := by
      ext lam
      rw [hs, Set.Finite.mem_toFinset]
      rfl
    rw [hs', hc μ ν]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    rw [Set.Finite.mem_toFinset] at hlam
    rw [if_pos (show lam.size ≤ μ.size + ν.size from hlam)]
  · intro μ ν lam hlt
    rw [if_neg (not_le.mpr hlt)]

end MacCongruence
