import StanleyConj.MacEvalOp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Macdonald VI (6.8): `det (u_π(m_ν)) ≠ 0`

This file proves that the monomial symmetric polynomials `m_ρ`, for `ρ` in a finite set `T` of
partitions of length at most `n`, are linearly independent as functions on the points `u_π`,
`π ∈ T`. Here `u_π = (q^{π_1} t^{n-1}, q^{π_2} t^{n-2}, …, q^{π_n})` is the point `uPt` of
`MacEvalOp.lean`. The result `MacPieri.coeff_eq_zero_of_eval_msymmPoly` says: if
`Σ_{ρ ∈ T} c_ρ m_ρ(u_π) = 0` for every `π ∈ T`, then every `c_ρ` is `0`. It is used in
`MacSymmetry.lean` for the proof of Macdonald VI (6.6) and (6.7).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995),
VI (6.8), pp. 333–334.
-/

open Finset MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacPieri

variable {n : ℕ}

/-- `⟨α, π⟩ = Σ_i α_i π_i`. -/
def ipRow (α : Fin n →₀ ℕ) (π : YoungDiagram) : ℕ := ∑ i : Fin n, α i * π.rowLen i

/-- `⟨α, δ⟩ = Σ_i α_i (n - 1 - i)`. -/
def ipDelta (α : Fin n →₀ ℕ) : ℕ := ∑ i : Fin n, α i * (n - 1 - (i : ℕ))

/-- `m_ρ(u_π)` as a polynomial in `q`, `t`. -/
def Mp (π ρ : YoungDiagram) : MvPolynomial (Fin 2) ℚ :=
  ∑ α ∈ orbit n ρ, monomial (Finsupp.single 0 (ipRow α π) + Finsupp.single 1 (ipDelta α)) 1

theorem monomial_two (a b : ℕ) :
    (monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 : MvPolynomial (Fin 2) ℚ) =
      X 0 ^ a * X 1 ^ b := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

theorem eval_uPt_msymmPoly (π ρ : YoungDiagram) :
    eval (uPt (PairForm.rowVec n π)) (msymmPoly n ρ : MvPolynomial (Fin n) QQt) =
      algebraMap (MvPolynomial (Fin 2) ℚ) QQt (Mp (n := n) π ρ) := by
  unfold msymmPoly Mp
  rw [map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_two,
    map_mul, map_pow, map_pow]
  show ∏ i, uPt (PairForm.rowVec n π) i ^ α i = macQ ^ ipRow α π * macT ^ ipDelta α
  unfold uPt PairForm.rowVec ipRow ipDelta
  simp only [zpow_natCast, mul_pow, ← pow_mul]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  congr 2 <;> exact sum_congr rfl fun i _ => mul_comm _ _

/-- `⟨α, δ⟩ = Σ_{k < n} (α_1 + ⋯ + α_k)`. -/
theorem ipDelta_eq (α : Fin n →₀ ℕ) :
    ipDelta α = ∑ k ∈ range n, ∑ i ∈ initSeg n k, α i := by
  unfold ipDelta initSeg
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  congr 1
  have h : (range n).filter (fun k => (i : ℕ) < k) = Ico ((i : ℕ) + 1) n := by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  omega

theorem initSeg_self : initSeg n n = univ := by
  ext i
  simp [initSeg]

/-- For a rearrangement `α` of `τ`, `⟨α, δ⟩ ≤ ⟨τ, δ⟩`, with equality only for `α = τ`. -/
theorem ipDelta_le {τ : YoungDiagram} {α : Fin n →₀ ℕ} (hα : α ∈ orbit n τ) :
    ipDelta α ≤ ipDelta (expVec τ n) ∧ (ipDelta α = ipDelta (expVec τ n) → α = expVec τ n) := by
  have hdom := isDom_of_mem_orbit hα
  rw [ipDelta_eq, ipDelta_eq]
  have hle : ∀ k ∈ range n, ∑ i ∈ initSeg n k, α i ≤ ∑ i ∈ initSeg n k, expVec τ n i :=
    fun k hk => hdom.sum_initSeg_le (mem_range.1 hk).le
  refine ⟨sum_le_sum hle, fun heq => ?_⟩
  have h1 := (sum_eq_sum_iff_of_le hle).1 heq
  apply DFunLike.coe_injective
  apply eq_of_sum_initSeg_eq
  intro k hk
  rcases Nat.lt_or_ge k n with hlt | hge
  · exact h1 k (mem_range.2 hlt)
  · have : k = n := le_antisymm hk hge
    subst this
    rw [initSeg_self]
    exact hdom.1

/-- `Σ_τ ⟨τ, σ τ⟩ = Σ_τ ⟨τ, τ⟩` only for `σ = 1`. -/
theorem perm_eq_one_of_ipRow {T : Finset YoungDiagram} (hT : ∀ τ ∈ T, τ.length ≤ n)
    (σ : Equiv.Perm T)
    (h : ∑ τ : T, ipRow (expVec τ.1 n) (σ τ).1 = ∑ τ : T, ipRow (expVec τ.1 n) τ.1) :
    σ = 1 := by
  set a : T → Fin n → ℤ := fun τ i => (τ.1.rowLen i : ℤ) with ha
  have h1 : ∑ τ : T, ∑ i : Fin n, a τ i * a (σ τ) i = ∑ τ : T, ∑ i : Fin n, a τ i * a τ i := by
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [ipRow, Nat.cast_sum, Nat.cast_mul] at this
    exact this
  have h2 : ∑ τ : T, ∑ i : Fin n, a (σ τ) i * a (σ τ) i = ∑ τ : T, ∑ i : Fin n, a τ i * a τ i :=
    Equiv.sum_comp σ fun τ => ∑ i : Fin n, a τ i * a τ i
  have h3 : ∑ τ : T, ∑ i : Fin n, (a τ i - a (σ τ) i) ^ 2 = 0 := by
    have : ∀ τ : T, ∑ i : Fin n, (a τ i - a (σ τ) i) ^ 2 =
        ∑ i : Fin n, a τ i * a τ i + ∑ i : Fin n, a (σ τ) i * a (σ τ) i -
          2 * ∑ i : Fin n, a τ i * a (σ τ) i := by
      intro τ
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [sum_congr rfl fun τ _ => this τ, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2]
    ring
  have h4 := (sum_eq_zero_iff_of_nonneg fun τ _ =>
    sum_nonneg fun i _ => sq_nonneg (a τ i - a (σ τ) i)).1 h3
  ext τ : 1
  rw [Equiv.Perm.one_apply]
  apply Subtype.ext
  refine (PairForm.eq_of_rowLen_fin_eq (hT τ.1 τ.2) (hT (σ τ).1 (σ τ).2) fun i => ?_).symm
  have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (a τ i - a (σ τ) i)).1
    (h4 τ (mem_univ τ)) i (mem_univ i)
  have h6 : a τ i = a (σ τ) i := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5)
  simp only [ha] at h6
  exact_mod_cast h6

theorem single_two_eq {A B E D : ℕ}
    (h : (Finsupp.single (0 : Fin 2) A + Finsupp.single 1 B) =
      Finsupp.single (0 : Fin 2) E + Finsupp.single 1 D) : A = E ∧ B = D := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

/-
Proof (Macdonald VI (6.8), p. 334, with VI §6, Example 1, p. 341).

Let $T$ be a finite set of partitions of length $\le n$. For $\pi,\rho\in T$,
\[ u_\pi(m_\rho)=\sum_{\alpha\in S_n\rho}q^{\langle\alpha,\pi\rangle}t^{\langle\alpha,\delta\rangle},
   \qquad \delta=(n-1,\dots,1,0) \]
(`eval_uPt_msymmPoly`), and by the Leibniz formula
\[ \det\bigl(u_\pi(m_\rho)\bigr)_{\pi,\rho\in T}=\sum_{w\in S_T}\varepsilon(w)
   \sum_{(\alpha_\rho)}q^{\sum_\rho\langle\alpha_\rho,w\rho\rangle}
   t^{\sum_\rho\langle\alpha_\rho,\delta\rangle},\qquad \alpha_\rho\in S_n\rho . \]
As in the book, look first at the power of $t$:
$\langle\alpha,\delta\rangle=\sum_{k<n}(\alpha_1+\dots+\alpha_k)\le\langle\rho,\delta\rangle$ for
$\alpha\in S_n\rho$, with equality only for $\alpha=\rho$ (`ipDelta_eq`, `ipDelta_le`). For
$\alpha_\rho=\rho$,
$2\sum_\rho\langle\rho,\rho\rangle-2\sum_\rho\langle\rho,w\rho\rangle
=\sum_\rho\lVert\rho-w\rho\rVert^2>0$ unless $w=1$ (Example 1; `perm_eq_one_of_ipRow`). So the
coefficient of $q^{\sum\langle\rho,\rho\rangle}t^{\sum\langle\rho,\delta\rangle}$ in the
determinant is $1$. The book first replaces $P_\nu$ by $m_\nu$ in the determinant. Here the
statement is for the $m_\nu$ and for an arbitrary finite set $T$, and the step from $P_\nu$ to
$m_\nu$ is made where (6.8) is used (`eq_zero_of_eval_eq_zero` in `MacSymmetry.lean`).
-/
open Classical in
/-- **Macdonald VI (6.8), p. 333.** The matrix `(m_ρ(u_π))_{π, ρ ∈ T}` of polynomials in `q`, `t`
has a nonzero determinant: the coefficient of `q^E t^D`, `E = Σ_τ ⟨τ, τ⟩`, `D = Σ_τ ⟨τ, δ⟩`, is `1`.
The book states (6.8) for the matrix `(u_π(P̃_ν))`, with `P̃_ν = P_ν / u_0(P_ν)`, and reduces it on
p. 334 to the matrix `(m_ρ(u_π))` by unitriangularity. The Lean statement is that reduced form. -/
theorem macdonald1995_vi_eq_6_8_det_monomial_eval_ne_zero (T : Finset YoungDiagram) (hT : ∀ τ ∈ T, τ.length ≤ n) :
    (Matrix.of fun π ρ : T => Mp (n := n) π.1 ρ.1).det ≠ 0 := by
  classical
  set E : ℕ := ∑ τ : T, ipRow (expVec τ.1 n) τ.1 with hE
  set D : ℕ := ∑ τ : T, ipDelta (expVec τ.1 n) with hD
  set f₀ : (i : T) → (Fin n →₀ ℕ) := fun i => expVec i.1 n with hf₀
  have hprod : ∀ σ : Equiv.Perm T, ∏ i : T, Mp (n := n) (σ i).1 i.1 =
      ∑ f ∈ Fintype.piFinset (fun i : T => orbit n i.1),
        monomial (Finsupp.single 0 (∑ i, ipRow (f i) (σ i).1) +
          Finsupp.single 1 (∑ i, ipDelta (f i))) 1 := by
    intro σ
    unfold Mp
    rw [Finset.prod_univ_sum]
    refine sum_congr rfl fun f _ => ?_
    simp only [monomial_two]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  have hfD : ∀ f ∈ Fintype.piFinset (fun i : T => orbit n i.1),
      ∑ i, ipDelta (f i) = D → f = f₀ := by
    intro f hf hsum
    rw [Fintype.mem_piFinset] at hf
    have h1 := (sum_eq_sum_iff_of_le fun i _ => (ipDelta_le (hf i)).1).1 hsum
    funext i
    exact (ipDelta_le (hf i)).2 (h1 i (mem_univ i))
  have hf₀mem : f₀ ∈ Fintype.piFinset (fun i : T => orbit n i.1) :=
    Fintype.mem_piFinset.2 fun i => expVec_mem_orbit n i.1
  have hcoef : ∀ σ : Equiv.Perm T,
      coeff (Finsupp.single 0 E + Finsupp.single 1 D) (∏ i : T, Mp (n := n) (σ i).1 i.1) =
        if σ = 1 then 1 else 0 := by
    intro σ
    rw [hprod, coeff_sum]
    simp only [coeff_monomial]
    split_ifs with hσ
    · subst hσ
      rw [sum_eq_single_of_mem f₀ hf₀mem]
      · rw [if_pos]
        rfl
      · intro f hf hne
        rw [if_neg]
        intro h
        exact hne (hfD f hf (single_two_eq h).2)
    · refine sum_eq_zero fun f hf => ?_
      rw [if_neg]
      intro h
      obtain ⟨h1, h2⟩ := single_two_eq h
      have := hfD f hf h2
      subst this
      exact hσ (perm_eq_one_of_ipRow hT σ h1)
  intro hdet
  have h1 := congrArg (coeff (Finsupp.single 0 E + Finsupp.single 1 D)) hdet
  rw [Matrix.det_apply, coeff_sum, coeff_zero] at h1
  rw [sum_eq_single_of_mem (1 : Equiv.Perm T) (mem_univ _)] at h1
  · rw [Equiv.Perm.sign_one, one_smul] at h1
    have h2 := hcoef 1
    rw [if_pos rfl] at h2
    simp only [Matrix.of_apply] at h1
    rw [h2] at h1
    exact one_ne_zero h1
  · intro σ _ hσ
    rw [Units.smul_def, coeff_smul]
    have h2 := hcoef σ
    rw [if_neg hσ] at h2
    simp only [Matrix.of_apply]
    rw [h2, smul_zero]

/-- **Macdonald VI (6.8), as used.** For a finite set `T` of partitions of length at most `n`, if
`Σ_{ρ ∈ T} c_ρ m_ρ(u_π) = 0` for every `π ∈ T`, then `c_ρ = 0` for every `ρ ∈ T`. -/
theorem coeff_eq_zero_of_eval_msymmPoly (T : Finset YoungDiagram) (hT : ∀ τ ∈ T, τ.length ≤ n)
    (c : YoungDiagram → QQt)
    (h : ∀ π ∈ T, ∑ ρ ∈ T, c ρ * eval (uPt (PairForm.rowVec n π))
      (msymmPoly n ρ : MvPolynomial (Fin n) QQt) = 0) :
    ∀ ρ ∈ T, c ρ = 0 := by
  classical
  set A : Matrix T T (MvPolynomial (Fin 2) ℚ) := Matrix.of fun π ρ : T => Mp (n := n) π.1 ρ.1
    with hA
  set M : Matrix T T QQt := (algebraMap (MvPolynomial (Fin 2) ℚ) QQt).mapMatrix A with hM
  have hdet : M.det ≠ 0 := by
    rw [hM, ← RingHom.map_det]
    intro h0
    exact macdonald1995_vi_eq_6_8_det_monomial_eval_ne_zero T hT
      (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
        (h0.trans (map_zero (algebraMap (MvPolynomial (Fin 2) ℚ) QQt)).symm))
  set v : T → QQt := fun ρ => c ρ.1 with hv
  have hMv : M.mulVec v = 0 := by
    funext π
    have h1 := h π.1 π.2
    rw [← Finset.sum_coe_sort T] at h1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← h1]
    refine sum_congr rfl fun ρ _ => ?_
    rw [eval_uPt_msymmPoly, mul_comm]
    rfl
  have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
  intro ρ hρ
  exact congrFun hv0 ⟨ρ, hρ⟩

end MacPieri

end
