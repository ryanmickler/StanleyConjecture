import StanleyConj.MacCommute

/-!
# Macdonald VI (4.15) for every `r`

Proves `MacPieri.macdonald1995_vi_eq_4_15_dr_eigenvalue`: in `n` variables, for `ℓ(λ) ≤ n`,
`D_n^r P_λ = e_r(q^{λ_1} t^{n-1}, …, q^{λ_n}) P_λ`, from the case `r = 1`
(`MacEigen.lean`) and the commutation of `D_n^1` and `D_n^r` (`MacCommute.lean`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter
VI: (4.15), p. 324.
-/

open Finset MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacPieri

variable {n : ℕ}

/-- `e_r(q^{λ_1} t^{n-1}, …, q^{λ_n})`, the coefficient of `X^r` in
`Π_{i=1}^n (1 + X t^{n-i} q^{λ_i})` (Macdonald VI (3.8), (4.15)). -/
def eigR (n r : ℕ) (lam : YoungDiagram) : QQt :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
    ∏ i ∈ I, macQ ^ lam.rowLen i * macT ^ (n - 1 - (i : ℕ))

/-- For a Macdonald family `P` and `ℓ(λ) ≤ n`, the coefficient of `x^λ` in `D_n^r P_λ` (in `n`
variables) is `e_r(q^{λ_1} t^{n-1}, …, q^{λ_n})` (`eigR`, Macdonald VI (3.7)–(3.9)). -/
theorem coeff_macD_toPoly_P_self {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {lam : YoungDiagram} (hlam : lam.length ≤ n) (r : ℕ) :
    coeff (expVec lam n) (macD n r macQ macT (toPoly n (P lam))) = eigR n r lam := by
  classical
  set f := toPoly n (P lam) with hf
  have hsym : f.IsSymmetric := toPoly_isSymmetric n _
  set T := (partitionsOf lam.size).filter (fun τ => τ.length ≤ n) with hT
  have heq : f = ∑ τ ∈ T, coeff (expVec τ n) f • (msymmPoly n τ : MvPolynomial (Fin n) QQt) := by
    refine eq_sum_msymmPoly hsym T (fun τ hτ => (mem_filter.1 hτ).2) fun τ hτ hne => ?_
    rw [hT, mem_filter, PairForm.mem_partitionsOf]
    exact ⟨(domLE_of_coeff_toPoly_P_ne_zero hP hτ hne).1, hτ⟩
  have hD : macD n r macQ macT f =
      ∑ τ ∈ T, coeff (expVec τ n) f • macD n r macQ macT (msymmPoly n τ) :=
    (congrArg (macD n r macQ macT) heq).trans
      (macD_sum_smul T _ _ fun τ _ => msymmPoly_isSymmetric n τ)
  have hlamT : lam ∈ T := by
    rw [hT, mem_filter, PairForm.mem_partitionsOf]
    exact ⟨rfl, hlam⟩
  rw [hD, coeff_sum, sum_eq_single_of_mem lam hlamT]
  · rw [coeff_smul, macdonald1995_vi_eq_3_8_macd_diagonal_coeff, hf, coeff_toPoly_P_self hP hlam, smul_eq_mul,
      one_mul]
    rfl
  · intro τ hτ hne
    rw [coeff_smul, smul_eq_mul]
    by_cases hc : coeff (expVec τ n) f = 0
    · rw [hc, zero_mul]
    · have hdom := domLE_of_coeff_toPoly_P_ne_zero hP (mem_filter.1 hτ).2 hc
      rw [coeff_macD_msymmPoly_eq_zero_of_not_domLE (mem_filter.1 hτ).2 hlam
        (fun h => hne (domLE_antisymm hdom h)), mul_zero]

/-
Proof (Macdonald, VI (4.15), p. 324, with (3.7)--(3.10) and (4.7)).

The book proves VI (4.15) from the fact that the operators $D_n^r$ commute with one another,
which it obtains from the kernel identity VI (3.12) for every $r$ (all $D_n^r$ are
self-adjoint for the scalar product in $n$ variables, and triangular, hence diagonal in the
basis $(P_\lambda)$). The Lean proof departs at this point: it uses the commutation of $D_n^r$
with $D_n^1$ only, proved directly in `MacCommute.lean`, and VI (4.15) for $r=1$
(`macdonald1995_vi_eq_4_15_d1_eigenvalue_holds`).

Let $\ell(\lambda)\le n$, $f=P_\lambda(x_1,\dots,x_n)$ and $G=D_n^rf$. $G$ is symmetric and
homogeneous of degree $|\lambda|$, so $G=\sum_\tau c_\tau P_\tau(x_1,\dots,x_n)$ over the
partitions $\tau$ of $|\lambda|$ of length $\le n$ (VI (4.7), (4.10)). By VI (4.15) for $r=1$,
with $e_n(\tau)=\sum_{i=1}^n q^{\tau_i}t^{n-i}$,
\[ D_n^1G=\sum_\tau c_\tau e_n(\tau)P_\tau,\qquad
   D_n^1G=D_n^1D_n^rf=D_n^rD_n^1f=e_n(\lambda)G=\sum_\tau e_n(\lambda)c_\tau P_\tau . \]
The $P_\tau(x_1,\dots,x_n)$, $\ell(\tau)\le n$, are linearly independent and
$e_n(\tau)\ne e_n(\lambda)$ for $\tau\ne\lambda$ (VI (3.10)), so $c_\tau=0$ for
$\tau\ne\lambda$ and $G=c_\lambda f$. The coefficient of $x^\lambda$ in $f$ is $1$, and in
$G=D_n^r\bigl(m_\lambda+\sum_{\mu<\lambda}u_{\lambda\mu}m_\mu\bigr)$ it is the coefficient of
$X^r$ in $\prod_{i=1}^n(1+Xt^{n-i}q^{\lambda_i})$ by VI (3.7)--(3.9)
(`coeff_macD_toPoly_P_self`). Hence $c_\lambda=e_r(q^{\lambda}t^{\delta})$.
-/
/-- **Macdonald VI (4.15) for every `r`.** In `n` variables, for `ℓ(λ) ≤ n`,
`D_n^r P_λ = e_r(q^{λ_1} t^{n-1}, …, q^{λ_n}) P_λ`. -/
theorem macdonald1995_vi_eq_4_15_dr_eigenvalue {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {lam : YoungDiagram} (hlam : lam.length ≤ n) (r : ℕ) :
    macD n r macQ macT (toPoly n (P lam)) = eigR n r lam • toPoly n (P lam) := by
  classical
  set f := toPoly n (P lam) with hf
  have hsym : f.IsSymmetric := toPoly_isSymmetric n _
  have hhom : f.IsHomogeneous lam.size := isHomogeneous_toPoly n (hP.homogeneous lam)
  set G := macD n r macQ macT f with hG
  have hGs : G.IsSymmetric := macdonald1995_vi_sec_3_macd_preserves_symmetric hsym
  have hGh : G.IsHomogeneous lam.size := macdonald1995_vi_sec_3_macd_preserves_degree hsym hhom
  obtain ⟨g, hg, hgG⟩ := exists_homogeneous_toPoly_eq hGs hGh
  have hgsum := eq_sum_macPCoeff hP hg
  set c : YoungDiagram → QQt := fun τ => macPCoeff macQ macT P g τ with hc
  set S := (partitionsOf lam.size).filter (fun τ => τ.length ≤ n) with hS
  have hSlen : ∀ τ ∈ S, τ.length ≤ n := fun τ hτ => (mem_filter.1 hτ).2
  have hGsum : G = ∑ τ ∈ S, c τ • toPoly n (P τ) := by
    rw [← hgG]
    conv_lhs => rw [hgsum]
    rw [map_sum, hS, sum_filter]
    refine sum_congr rfl fun τ _ => ?_
    split_ifs with hτ
    · rw [map_smul]
    · rw [map_smul, macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hP (not_le.1 hτ), smul_zero]
  have hD1 : macD n 1 macQ macT G = ∑ τ ∈ S, (c τ * macEigen macQ macT n τ) • toPoly n (P τ) := by
    refine (congrArg (macD n 1 macQ macT) hGsum).trans ?_
    rw [macD_sum_smul S c _ fun τ _ => toPoly_isSymmetric n _]
    refine sum_congr rfl fun τ hτ => ?_
    rw [macdonald1995_vi_eq_4_15_d1_eigenvalue_holds P hP n τ (hSlen τ hτ), smul_smul]
  have hD1' : macD n 1 macQ macT G = ∑ τ ∈ S, (macEigen macQ macT n lam * c τ) • toPoly n (P τ) := by
    rw [hG, macD_one_comm hsym, hf, macdonald1995_vi_eq_4_15_d1_eigenvalue_holds P hP n lam hlam, macD_smul _ hsym,
      ← hG, hGsum, smul_sum]
    exact sum_congr rfl fun τ _ => by rw [smul_smul]
  have hzero : ∀ τ ∈ S, τ ≠ lam → c τ = 0 := by
    intro τ hτ hne
    have h1 := PairForm.coeff_eq_of_sum_toPoly_P_eq hP S S hSlen hSlen _ _ (hD1.symm.trans hD1')
      hτ hτ
    have h2 := macdonald1995_vi_eq_3_10_eigenvalues_distinct (hSlen τ hτ) hlam hne
    have h3 : c τ * (macEigen macQ macT n τ - macEigen macQ macT n lam) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)
  have hlamS : lam ∈ S := by
    rw [hS, mem_filter, PairForm.mem_partitionsOf]
    exact ⟨rfl, hlam⟩
  have hGc : G = c lam • f := by
    rw [hGsum, sum_eq_single_of_mem lam hlamS fun τ hτ hne => by rw [hzero τ hτ hne, zero_smul]]
  have hcoef := coeff_macD_toPoly_P_self hP hlam r
  rw [← hf, ← hG, hGc, coeff_smul, hf, coeff_toPoly_P_self hP hlam, smul_eq_mul, mul_one] at hcoef
  rw [hGc, hcoef]

end MacPieri

end
