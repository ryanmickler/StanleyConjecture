import StanleyConj.MacNormFormula

/-!
# `J_λ ∈ Λ_{[q±,t±]}` and Proposition 6 of congruences.tex (arXiv v3, `prop:mac-skew-laurent`)

This file proves the final results of the duality route of `MacSkewDuality.lean`, with Macdonald's
norm formula `macdonald1995_vi_eq_6_19_norm_formula_holds` (`MacNormFormula.lean`) in place of the
hypothesis there. Here `Λ_{[q±,t±]}` is the space of symmetric functions with coefficients in
`ℚ[q^±, t^±]`, `J_τ` is the integral Macdonald function, `g^λ_{μτ}` is the normalized shifted
coefficient `gShifted`, and `j_τ` is the norm `macNorm`.
* `macJ_isLaurent`: `J_λ ∈ Λ_{[q±,t±]}`.
* `mickler_2606_17822v3_prop_6_skew_laurent`: for all partitions `μ, λ` and every `m`,
  `Ψ^{(m)}_{λ/μ} = Σ_{|τ| = m} (g^λ_{μτ} / j_τ) J_τ ∈ Λ_{[q±,t±]}`.
* `mickler_2606_17822v2_prop_7_skew_laurent_of_subset`: the same with the unused hypothesis `μ ⊆ λ`.

**Sources.** R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*,
arXiv:2606.17822: Proposition 6 of v3 (`prop:mac-skew-laurent`, tag `congruences-arxiv-v3`), and
Proposition 7 of v2 (tag `congruences-arxiv-v2`), which has the hypothesis `μ ⊆ λ`.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

/-- **`J_λ ∈ Λ_{[q±,t±]}`** for every partition `λ` (Step 7 of the route of `MacSkewDuality.lean`).
Proof: `macJ_isLaurent_of_normFormula` with the norm formula. -/
theorem macJ_isLaurent {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) : IsLaurentSF (macJ macQ macT P lam) :=
  macJ_isLaurent_of_normFormula macdonald1995_vi_eq_6_19_norm_formula_holds hP lam

/-- **Proposition 6 of congruences.tex (arXiv:2606.17822v3).** For all partitions `μ, λ` and every
`m`, `Σ_{|τ| = m} (g^λ_{μτ} / j_τ) J_τ ∈ Λ_{[q±,t±]}`. This is the printed statement. Proof, as in
the paper: `J#_{μ'} ∈ Λ*_L` by `macJ_isLaurent` and Theorem 3, so
`mickler_2606_17822v3_lem_8_skew_sum_dual_laurent` for `(λ', μ')` gives `Ψ^{(m)}_{λ'/μ'} ∈ Λ_L^∨`.
Then `ϖ(Ψ^{(m)}_{λ'/μ'}) ∈ Λ_L`, and this is `c Ψ^{(m)}_{λ/μ}` with `c` a unit (`varpi_skewSum`). -/
theorem mickler_2606_17822v3_prop_6_skew_laurent {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ lam : YoungDiagram} (m : ℕ) (s : Finset YoungDiagram)
    (hs : ∀ τ, τ ∈ s ↔ τ.size = m) :
    IsLaurentSF (∑ τ ∈ s, (gShifted d μ τ lam / macNorm macQ macT τ) • macJ macQ macT P τ) := by
  have hJsμ : IsLaurentSF (Js μ.transpose) := by
    have h := (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs {μ.transpose} (fun _ => 1)).1 (by
      rw [Finset.sum_singleton, one_smul]
      exact macJ_isLaurent hP _)
    rwa [Finset.sum_singleton, one_smul] at h
  have h1 := isLaurentSF_varpi_iff.2
    (mickler_2606_17822v3_lem_8_skew_sum_dual_laurent macdonald1995_vi_eq_6_19_norm_formula_holds hP hJs hd hJsμ lam.transpose m s hs)
  rw [varpi_skewSum hP hJs hd μ lam hs] at h1
  have h2 := smul_mem_laurentPoly (skewConst_inv_mem μ lam m) h1
  rw [smul_smul, inv_mul_cancel₀ (skewConst_ne_zero μ lam m), one_smul] at h2
  exact h2

/-- **Proposition 7 of congruences.tex, arXiv:2606.17822v2** (tag `congruences-arxiv-v2`). For
`μ ⊆ λ` and every `m`, the degree-`m` part `Σ_{|τ| = m} (g^λ_{μτ} / j_τ) J_τ` of `Ψ_{λ/μ}` lies in
`Λ_{[q±,t±]}`. The v2 statement is `Ψ_{λ/μ} ∈ Λ_{[q±,t±]}` for `μ ⊆ λ`, and the Lean statement is
its degree-`m` parts. Proof: the hypothesis `μ ⊆ λ` is not used, so it is
`mickler_2606_17822v3_prop_6_skew_laurent`. -/
theorem mickler_2606_17822v2_prop_7_skew_laurent_of_subset {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ lam : YoungDiagram} (hsub : μ ≤ lam) (m : ℕ) (s : Finset YoungDiagram)
    (hs : ∀ τ, τ ∈ s ↔ τ.size = m) :
    IsLaurentSF (∑ τ ∈ s, (gShifted d μ τ lam / macNorm macQ macT τ) • macJ macQ macT P τ) :=
  mickler_2606_17822v3_prop_6_skew_laurent hP hJs hd m s hs

end MacCongruence
