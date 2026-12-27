import StanleyConj.HookRibbonWindow

/-!
# Ben Dali–D'Adderio Conjecture 3 for hook inputs from the ribbon factorization

Ben Dali and D'Adderio, *Macdonald characters from a new formula for Macdonald polynomials*,
[arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19), (35)–(36), p. 18, and
Conjecture 3, p. 19, restricted to triples with a hook input `(r+1, 1^l)`.

Codex's written proof (`bdd_circular_positroids.md`, Theorem 1, at `52e4bc7`, 13 December
2026, unpublished and ours) has two parts.

* **The ribbon factorization** (`bdd_hook_ribbons.md`, §§2–4). Either the Macdonald
  coefficient vanishes, or it is a product of binomials `1 - q^u t^v` with natural exponents and
  the active factor `P_{p,a}` of `HookRibbonWindow`, at physical nodes. We state it as the
  interface `RibbonFactorization`, in the normalized form used for BDD.
* **The active window** (`ActiveWindow p a` for `a < p`). Codex has a written proof from a
  squarefree Cohen–Macaulay degeneration of a variety of circular complexes. Lean proves
  `ActiveWindow p 0` (`activeWindow_zero`) and `ActiveWindow p 1` (`activeWindow_one`, in
  `Hook21BddRibbon`), but not the statement for general `a`.

This file deduces BDD for every hook input from these two statements
(`bdd_hook_inputs_of_factorization_of_window`). The Lean proof of BDD for every hook input is
`bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds` in
`HookRibbonPhysical`. It obtains the sign from the union tangent cone and uses neither statement.
-/

open SymFun

noncomputable section

namespace SymFun.HookRibbon

/-- The hook `(r+1, 1^l)`, with arm `r` and leg `l` at its corner: the cells `(0, j)` for
`j ≤ r` and `(i, 0)` for `i ≤ l`. Rows are the first coordinate. -/
def hookShape (r l : ℕ) : YoungDiagram where
  cells := (Finset.range (l + 1) ×ˢ Finset.range (r + 1)).filter fun c => c.1 = 0 ∨ c.2 = 0
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_ofPred_eq] at ha ⊢
    have h1 : b.1 ≤ a.1 := hba.1
    have h2 : b.2 ≤ a.2 := hba.2
    omega

/-- **The ribbon factorization, in normalized form.** For every monic Macdonald family and every
triple with first input a hook, either the normalized Macdonald coefficient vanishes, or there are
`a < p`, physical nodes `X, Y`, a number `e` of outside factors and their product `x` such that
`x/(1-t)^e` lies in `ℕ[α,γ]` and

`bddPair = x · activeFactor p a / (1-t)^{e + p² + 1}`.

This is a consequence of Codex's factorization `G = E W C A_r B_{m-1} P_{p,a}`
(`bdd_hook_ribbons.md`, §3, (2), and §4, at `52e4bc7`), where `x` is the product of the
`e = 2N - p² - 1` outside binomials in the orientation `1 - q^u t^v`. It is proved in
`HookRibbonSum` (`ribbonFactorization_holds`). -/
def RibbonFactorization : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ (r l : ℕ) (ν lam : YoungDiagram),
      bddPair macQ macT P (hookShape r l) ν lam = 0 ∨
        ∃ (p a : ℕ) (X Y : Fin p → QQt) (x : QQt) (e : ℕ),
          a < p ∧ PhysicalNodes p X Y ∧ BddNonneg (x / (1 - macT) ^ e) ∧
            bddPair macQ macT P (hookShape r l) ν lam =
              x * activeFactor p a (macQ / macT) X Y / (1 - macT) ^ (e + (p ^ 2 + 1))

/-- **Ben Dali–D'Adderio, Conjecture 3 for hook inputs.** For every monic Macdonald family, every
hook `μ = (r+1, 1^l)` and all `ν, λ`, the normalized Macdonald coefficient
`⟨𝔍_μ 𝔍_ν, 𝔍_λ⟩_{q,t}`, with `𝔍_ρ = J_ρ/(1-t)^{|ρ|}`, lies in `ℕ[α,γ]` for `α = (1-q)/(1-t)` and
`γ = t-1`. When `N = |λ| = |μ| + |ν|` this says `G(1+αγ, 1+γ)/γ^{2N} ∈ ℕ[α,γ]`.

Ben Dali and D'Adderio, *Macdonald characters from a new formula for Macdonald polynomials*,
[arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19), (35)–(36), p. 18, and
Conjecture 3, p. 19, restricted to these triples. Proved as
`bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds` in
`HookRibbonPhysical`. -/
def bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ (r l : ℕ) (ν lam : YoungDiagram), BddNonneg (bddPair macQ macT P (hookShape r l) ν lam)

/-- **BDD for hook inputs from the ribbon factorization and the active window.** The vanishing case
is immediate. Otherwise the normalized outside product and the normalized active window multiply,
and their numbers of factors `e` and `p² + 1` add. This is the last step of Codex's proof of
`bdd_circular_positroids.md`, Theorem 1, at `52e4bc7`. -/
theorem bdd_hook_inputs_of_factorization_of_window (hA : RibbonFactorization)
    (hW : ∀ p a : ℕ, a < p → ActiveWindow p a) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs := by
  intro P hP r l ν lam
  rcases hA P hP r l ν lam with h | ⟨p, a, X, Y, x, e, hap, hXY, hx, h⟩
  · rw [h]
    exact BddNonneg.zero
  · rw [h]
    exact BddNonneg.normalized_mul hx (hW p a hap X Y hXY)

/-- The same conclusion with the hook as the second input, by commutativity of the product of
the two normalized forms. -/
theorem bddNonneg_hook_second_of_factorization_of_window (hA : RibbonFactorization)
    (hW : ∀ p a : ℕ, a < p → ActiveWindow p a)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (r l : ℕ)
    (μ lam : YoungDiagram) : BddNonneg (bddPair macQ macT P μ (hookShape r l) lam) := by
  rw [bddPair, mul_comm, ← bddPair]
  exact bdd_hook_inputs_of_factorization_of_window hA hW P hP r l μ lam

end SymFun.HookRibbon
