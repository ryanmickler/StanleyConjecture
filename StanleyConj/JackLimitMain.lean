import StanleyConj.JackLimitApply

/-!
# The Jack norm formula and the vertical Pieri formula, proved

The norm formula and the vertical Pieri formula for Jack functions, which the library uses, proved
as residues at the Jack limit `q = 1 + α ε`, `t = 1 + ε`, `ε → 0` of results about Macdonald
functions that are proved in the library (`JackLimit*.lean`). The file also proves that the Jack
family exists and is unique.

* `SymFun.jackForm_jackJ_self`: `⟨J_λ, J_λ⟩_α = Π_{c ∈ λ} h^*_λ(c) h_*^λ(c)` (Macdonald VI (10.16),
  (10.21), (10.22); Stanley 1989, Theorem 5.8), from Macdonald VI (6.19)
  (`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`).
* `SymFun.jackForm_P_self`: `⟨P_λ, P_λ⟩_α = c'_λ(α) / c_λ(α)` (Macdonald VI (10.16)).
* `knop_sahi1996_thm_6_3_jack_vertical_pieri_holds`: `P_μ e_r = Σ_λ ψ'_{λ/μ}(α) P_λ` over the
  vertical `r`-strips `λ/μ`, from Macdonald VI (6.24)(iv)
  (`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`). Knop and Sahi, Theorem 6.3, state the same
  formula. `knop_sahi1996_thm_6_3_jack_vertical_pieri_of_stanley_pieri` (`JackVPieriDerive.lean`)
  derives it from Stanley's Pieri rule and duality, which are stated in `JackStanleyCited.lean` and
  proved in `JackStanleyPieriProof.lean` and `JackStanleyDualityProof.lean`.
* `SymFun.macdonald1995_vi_sec_10_jack_exists_unique`: there is exactly one Jack family over
  `ℚ(α)`. Hence `stanley1989_conj_8_3_nonnegativity_iff_unique_jack_family`: Stanley's
  Conjecture 8.3 is the statement for that family.

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (6.19), p. 339,
  VI (6.24)(iv), pp. 340–341, VI §10, pp. 379–381.
* R. P. Stanley, Adv. Math. 77 (1989), 76–115: Theorem 5.8, p. 97, Conjecture 8.3, p. 110.
* F. Knop, S. Sahi, IMRN 1996, no. 10, 473–486: Theorem 6.3, p. 484.
-/

open YoungDiagram

noncomputable section

namespace SymFun

/-- **The Jack norm formula**: for the Jack family over `ℚ(α)`,
`⟨J_λ, J_λ⟩_α = c_λ(α) c'_λ(α) = j_λ(α)`, the product of the lower and the upper hooks. This is
Stanley (1989), Theorem 5.8 (p. 97), and follows from Macdonald VI (10.16), (10.21), (10.22).
Proved as the residue of Macdonald's norm formula (`JackLimit.jackForm_jackJ_self_of_limit`). -/
theorem jackForm_jackJ_self {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (lam : YoungDiagram) :
    jackForm jackAlpha (jackJ jackAlpha P lam) (jackJ jackAlpha P lam) =
      jackNorm jackAlpha lam :=
  JackLimit.jackForm_jackJ_self_of_limit hP lam

/-- `⟨P_λ, P_λ⟩_α = c'_λ(α) / c_λ(α)`, the inverse of the `b^{(α)}_λ` of Macdonald VI (10.16).
Proof: the Jack norm formula `jackForm_jackJ_self`. -/
theorem jackForm_P_self {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    (lam : YoungDiagram) :
    jackForm jackAlpha (P lam) (P lam) = jackCU jackAlpha lam / jackC jackAlpha lam := by
  have hc := jackC_alpha_ne_zero lam
  have h := jackForm_jackJ_self hP lam
  rw [jackJ, jackForm, diagForm_smul_right, diagForm_comm, diagForm_smul_right, jackNorm,
    Finset.prod_mul_distrib] at h
  rw [eq_div_iff hc]
  apply mul_left_cancel₀ hc
  rw [jackForm, jackCU]
  rw [jackC] at h ⊢
  linear_combination h

end SymFun

/-- Proof of `knop_sahi1996_thm_6_3_jack_vertical_pieri` (`JackPieri.lean`), the vertical Pieri
formula `P_μ e_r = Σ_λ ψ'_{λ/μ}(α) P_λ`. It is the residue of Macdonald VI (6.24)(iv)
(`JackLimit.knop_sahi1996_thm_6_3_jack_vertical_pieri_of_limit`). Knop and Sahi, Theorem 6.3
(p. 484), state the same formula for Jack polynomials in `n` variables. -/
theorem knop_sahi1996_thm_6_3_jack_vertical_pieri_holds : knop_sahi1996_thm_6_3_jack_vertical_pieri := JackLimit.knop_sahi1996_thm_6_3_jack_vertical_pieri_of_limit

/-- **Existence and uniqueness of the Jack symmetric functions** over `ℚ(α)`: there is exactly one
family satisfying Macdonald VI (10.13) and (10.14). Macdonald states this on p. 379, after (10.14):
the `P^{(α)}_λ` are the limits of `P_λ(q, t)` as `q = t^α`, `t → 1`, and are characterized by
(10.13), (10.14). Existence is proved here by the residues at the Jack limit of a Macdonald family
(`SymFun.macdonald1995_vi_eq_4_7_existence`, `JackLimit.isJackP_limit`). Uniqueness is
`JackLimit.jackP_unique` (the argument of VI (4.7), with the Jack scalar product anisotropic over
`ℚ(α)`). -/
theorem SymFun.macdonald1995_vi_sec_10_jack_exists_unique :
    ∃! P : YoungDiagram → SymFun (RatFunc ℚ), SymFun.IsJackP jackAlpha P := by
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  exact ⟨fun lam => JackLimit.resSym (Q lam), JackLimit.isJackP_limit hQ,
    fun P hP => JackLimit.jackP_unique hP (JackLimit.isJackP_limit hQ)⟩

/-- Stanley's Conjecture 8.3 (`stanley1989_conj_8_3_nonnegativity`, stated for every family
satisfying `IsJackP`) holds if and only if there is a Jack family `P` over `ℚ(α)` for which every
`⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with coefficients in `ℕ`. Since the Jack family exists
and is unique, the conjecture is the statement for the Jack symmetric functions themselves. -/
theorem stanley1989_conj_8_3_nonnegativity_iff_unique_jack_family :
    stanley1989_conj_8_3_nonnegativity ↔
      ∃ P : YoungDiagram → SymFun (RatFunc ℚ), SymFun.IsJackP jackAlpha P ∧
      ∀ μ ν lam : YoungDiagram,
        ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = SymFun.jackPair jackAlpha P μ ν lam := by
  obtain ⟨P₀, hP₀, huniq⟩ := SymFun.macdonald1995_vi_sec_10_jack_exists_unique
  constructor
  · intro H
    exact ⟨P₀, hP₀, H P₀ hP₀⟩
  · rintro ⟨P, hP, H⟩ P' hP'
    rw [huniq P' hP', ← huniq P hP]
    exact H

end
