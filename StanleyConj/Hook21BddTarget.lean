import StanleyConj.Hook21BddBalance

/-!
# Ben Dali–D'Adderio nonnegativity for every hook input `(2,1^k)`

Ben Dali and D'Adderio, *Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
Conjecture 3, p. 19, with the normalization of (35)–(36), p. 18.
Here `k` is the number of parts equal to one, so the hook has size `k+2`.

The proof of this family is ours. On vertical strips in at least three
columns we use the double Pieri calculation in `notes/bdd_hook.md` and
the balanced expansion in `notes/bdd_hook_fan.md`, §§2–6, commit
`fd0360d`. The latter proof computes a rational sum on the full lattice.
The preferred supports have the two sign counts required for positivity.
All other triples have Schur multiplicity zero or one. That part uses the
existing geometric results in `BddSmallMultiplicity`.
-/

open SymFun

namespace UnionCorr.Zeta

/-- Each L-shaped triple has a balanced expansion of its physical path
series. The strip has at least three columns, so the interior path is
nonempty. The sign count applies to every full minimizing support. -/
theorem HookFan.WindowExpansion_holds : HookFan.WindowExpansion := by
  intro μ lam k m hn hL
  cases m with
  | zero =>
    have h := hL.2.2
    omega
  | succ d =>
    exact HookFan.Lattice.cone_of_signCounts hn hL (HookFan.Lattice.signCounts_holds d)

/-- The normalized physical window has nonnegative integer coefficients
in `α, γ`. Reversing half of the cone characters cancels the ambient
sign and leaves a product of normalized binomials. -/
theorem BddHook21Window_holds : BddHook21Window :=
  HookFan.window_of_expansion HookFan.WindowExpansion_holds

/-- On a vertical strip in at least three columns, the normalized
Macdonald pairing for the hook is nonnegative by the window calculation
and the ordinary exterior and observer hooks. -/
theorem bddNonneg_hook21_of_lShaped
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ lam : YoungDiagram} {k : ℕ} (hL : LShaped μ lam k) :
    BddNonneg (bddPair macQ macT P μ (hook21 k) lam) :=
  bddNonneg_hook21_of_lShaped_of_window BddHook21Window_holds hP hL

/-- **Ben Dali–D'Adderio, Conjecture 3 for `ν = (2,1^k)`.** For all
`μ, λ`, all `k ≥ 0` and every monic Macdonald family, the pairing of
the three integral forms divided individually by `(1-t)^size` has
coefficients in `ℕ` after `q = 1 + αγ` and `t = 1 + γ`.

Ben Dali and D'Adderio, *Macdonald characters from a new formula for
Macdonald polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
Conjecture 3, p. 19. The restriction to this hook family follows from
the balanced expansion and the multiplicity-zero and one cases. -/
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
