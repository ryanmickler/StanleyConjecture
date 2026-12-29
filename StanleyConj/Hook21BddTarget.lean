import StanleyConj.Hook21BddBalance

/-!
# Ben Dali–D'Adderio nonnegativity for every hook input `(2,1^k)`

Ben Dali and D'Adderio, *Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
Conjecture 3, p. 19, with the normalization of (35)–(36), p. 18.
Here `k` counts the parts equal to one. The hook has size `k+2`.

For `N = |λ| = |μ| + |ν|`, write `G` for the Macdonald coefficient.
The theorem gives a witness in `ℕ[α,γ]` for `G(1+αγ,1+γ)/γ^(2N)`.
Its constant term in `γ` is the integral Jack pairing by
`SymFun.bddPair_polynomial_with_jack_specialization`. The geometric
proof in `Hook21Target` computes that degree using a multidegree.
Here we need every coefficient. See `notes/hook_family/examples.md`.

Our proof splits by Schur multiplicity.

* At multiplicity zero or one, `BddSmallMultiplicity` gives vanishing
  or one Stanley diagram. This part uses the three cited inputs of Conjecture 8.5.
* At higher multiplicity, the skew shape is a vertical strip in `n ≥ 3`
  columns. Double Pieri gives a window with `n²+1` factors to normalize.
  A disjoint partition counts each lattice point once, including points
  on shared faces. The sign count makes each resulting rational summand
  nonnegative after clearing the denominators. This part uses no admissions.

The calculations are in `notes/hook_family/double_pieri.md` (version of 12 December 2026), §§2–4, and
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §§2–6.
-/

open SymFun

namespace UnionCorr.Zeta

/-- Every vertical strip in `n = m+1 ≥ 3` columns admits the balanced
expansion of its path series. The partition gives the rational identity.
The independent sign count gives `m` ordinary and `m` inverted characters
on every full support, even if the cone has lattice index greater than one. -/
theorem HookFan.WindowExpansion_holds : HookFan.WindowExpansion := by
  intro μ lam k m hn hL
  cases m with
  | zero =>
    have h := hL.2.2
    omega
  | succ d =>
    exact HookFan.Lattice.cone_of_signCounts hn hL (HookFan.Lattice.signCounts_holds d)

/-- The physical specialization of `PMacF` divided by `(1-t)^(n²+1)` lies in
`ℕ[α,γ]`. Reversing the inverted characters cancels the common sign and
corrects each numerator to an ordinary monomial. The remaining `n²+1`
labels supply the normalized binomials. -/
theorem BddHook21Window_holds : BddHook21Window :=
  HookFan.window_of_expansion HookFan.WindowExpansion_holds

/-- For a vertical strip of `k+2` boxes in `n ≥ 3` columns, multiply the
normalized window by the `2|λ| - n² - 1` normalized exterior and observer
hooks. This proves coefficientwise nonnegativity of the entire Macdonald
coefficient in `α,γ` at Schur multiplicity greater than one, without admissions. -/
theorem bddNonneg_hook21_of_lShaped
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ lam : YoungDiagram} {k : ℕ} (hL : LShaped μ lam k) :
    BddNonneg (bddPair macQ macT P μ (hook21 k) lam) :=
  bddNonneg_hook21_of_lShaped_of_window BddHook21Window_holds hP hL

/-- **Ben Dali–D'Adderio, Conjecture 3 for `ν = (2,1^k)`.** For every monic Macdonald
family and all `μ, λ, k` with `N = |λ| = |μ| + k + 2`, the Macdonald coefficient `G` satisfies
`G(1+αγ,1+γ) / γ^(2N) ∈ ℕ[α,γ]`. Its coefficient of `γ^0` is Stanley's integral Jack
pairing. At Schur multiplicity greater than one, the balanced expansion proves the
signs for every power of `γ` without admissions. The small-multiplicity proof uses
the cited inputs of Conjecture 8.5. When sizes disagree the Macdonald coefficient is zero.

Ben Dali and D'Adderio, *Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
(35)–(36) and Conjecture 3, pp. 18–19. Dividing each integral form by
`(1-t)^size` gives the divisor `γ^(2N)` in matching degree. -/
theorem bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k :=
  HookFan.bdd_hook21_of_expansion HookFan.WindowExpansion_holds

/-- Commutativity gives the same nonnegativity with the hook as the
first factor, for every other input and output. -/
theorem bddNonneg_hook21_first {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) (k : ℕ) :
    BddNonneg (bddPair macQ macT P (hook21 k) μ lam) :=
  bddNonneg_hook21_first_of_window BddHook21Window_holds hP μ lam k

end UnionCorr.Zeta
