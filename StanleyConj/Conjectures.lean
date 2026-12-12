import StanleyConj.Jack
import StanleyConj.Macdonald
import StanleyConj.StanleyDiagram
import StanleyConj.Homogeneity

/-!
# Statements of the conjectures

This file states Stanley's Conjectures 8.3 and 8.5 for the integral Jack pairing
`⟨J_μ J_ν, J_λ⟩_α`, Ben Dali and D'Adderio's Macdonald analogue of 8.3, and the Macdonald
hook-product version of 8.5. It proves that Stanley's hook counts in 8.5 are equivalent to
Mickler's weight-zero diagram formulation. See `StanleySmoothFinal.lean`, `UnionRoute.lean`,
and `MacStanleyC1.lean` for consequences of these statements.

**Sources.**
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, Conjectures 8.3 and 8.5.
* R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3, Conjectures 1.5 and 1.7.
* H. Ben Dali, M. D'Adderio, *Macdonald characters from a new formula for Macdonald polynomials*,
  arXiv:2404.03904v2, §5.2.2, Conjecture 3.
* `wall_factorization_2.tex` (our unpublished notes, `stanley/hidden_structure_2/`), Definition 2.6
  and Conjectures 2.7, 2.8 and 2.10.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI §10 and
  VI (4.7), for the Jack and the Macdonald families.

Each conjecture is a `Prop`, stated for every family `P` satisfying the characterization of the
Jack (resp. Macdonald) symmetric functions. `SymFun.macdonald1995_vi_sec_10_jack_exists_unique`
(proved, `JackLimitMain.lean`) and `SymFun.macdonald1995_vi_eq_4_7_exists_unique` (proved,
`MacdonaldExists.lean`) say that there is exactly one such family, so each statement is about the
Jack (resp. Macdonald) symmetric functions themselves. See
`stanley1989_conj_8_3_nonnegativity_iff_unique_jack_family` (`JackLimitMain.lean`) for the form of
this remark in one case.

A Stanley diagram `D` for `(μ, ν; λ)` assigns a state `U` or `L` to every cell of `μ`, `ν` and
`λ` (`StanleyDiagram.lean`; `wall_factorization_2.tex`, Definition 2.6). For Jack or Macdonald
hooks, its value `[D]` is the product over the cells of `μ` and `ν` of the hook of the cell's
state, times the product over the cells of `λ` of the hook of the opposite state. Its weight is
`wt(D) = #{c ∈ μ ⊔ ν : D(c) = L} - #{c ∈ λ : D(c) = L}`.

* `stanley1989_conj_8_3_nonnegativity`: Stanley (1989), Conjecture 8.3.
* `stanley1989_conj_8_5_c1_hook_product`: Stanley (1989), Conjecture 8.5, in Stanley's
  formulation (a choice of upper or lower hook at every cell).
* `mickler_2401_01582v3_conj_1_5_c1_diagram_exists`: Conjecture 8.5 with Stanley diagrams of
  weight `0` (Mickler, arXiv:2401.01582v3, Conjecture 1.5; `wall_factorization_2.tex`,
  Conjecture 2.7). The theorem
  `stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists`
  proves that it is equivalent to `stanley1989_conj_8_5_c1_hook_product`.
* `stanley_conj_8_5_macdonald_c1_common_diagram_exists`: the Macdonald form of Conjecture 8.5
  (`wall_factorization_2.tex`, Conjecture 2.8), in which the same diagram gives the Jack and the
  Macdonald coefficient.
* `macdonald_c1_diagram_value_exists`: the Macdonald `c = 1` conjecture, in which the Macdonald
  coefficient is the value of a Stanley diagram with Macdonald hooks.
* `bendali_daddario_2404_03904v2_conj_3_nonnegativity`: Ben Dali and D'Adderio,
  arXiv:2404.03904v2, §5.2.2, Conjecture 3.
* `mickler_2401_01582v3_conj_1_7_general_structure_jack`: Mickler, arXiv:2401.01582v3,
  Conjecture 1.7 (Jack case).
-/

open MvPolynomial SymFun StanleyDiagram

noncomputable section

/-- The Jack hook of state `U` (upper) or `L` (lower). -/
def jackHook {F : Type*} [Field F] (α : F) : HookState → YoungDiagram → ℕ × ℕ → F
  | .U => jackUpper α
  | .L => jackLower α

/-- The Macdonald hook of state `U` (upper) or `L` (lower). -/
def macHook {F : Type*} [Field F] (q t : F) : HookState → YoungDiagram → ℕ × ℕ → F
  | .U => macUpper q t
  | .L => macLower q t

/-- **Stanley (1989), Conjecture 8.3.** For all partitions `μ, ν, λ`, the quantity
`⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with nonnegative integer coefficients. -/
def stanley1989_conj_8_3_nonnegativity : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram,
      ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = jackPair jackAlpha P μ ν lam

/-- **Stanley (1989), Conjecture 8.5**, in Stanley's formulation. If `⟨s_μ s_ν, s_λ⟩ = 1`, then
`⟨J_μ J_ν, J_λ⟩_α = Π_{c ∈ μ} h̃_μ(c) · Π_{c ∈ ν} h̃_ν(c) · Π_{c ∈ λ} h̃_λ(c)`, where each
`h̃_σ(c)` is the upper hook `h^*_σ(c)` or the lower hook `h_*^σ(c)`, and the upper hook and the
lower hook are each chosen exactly `|λ|` times. -/
def stanley1989_conj_8_5_c1_hook_product : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 →
      ∃ s : StanleyDiagram μ ν lam,
        jackPair jackAlpha P μ ν lam = stanleyProduct (jackHook jackAlpha) s ∧
        numU s.1 + numU s.2.1 + numU s.2.2 = lam.size ∧
        numL s.1 + numL s.2.1 + numL s.2.2 = lam.size

/-- **Conjecture 8.5 with Stanley diagrams** (Mickler, arXiv:2401.01582 v3, Conjecture 1.5,
"Strong Stanley Conjecture - rephrased"; wall_factorization_2.tex, Conjecture 2.7). If
`c^λ_{μν} = 1`, there is a Stanley diagram `D` for `(μ, ν; λ)` of weight `0` with
`g_T = [D]` for Jack hooks. -/
def mickler_2401_01582v3_conj_1_5_c1_diagram_exists : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 →
      ∃ D : StanleyDiagram μ ν lam,
        weight D = 0 ∧ jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D

/-- **Macdonald form of Conjecture 8.5** (wall_factorization_2.tex, Conjectures 2.7 and 2.8).
If `c^λ_{μν} = 1`, there is a Stanley diagram `D` of weight `0` whose value with Jack hooks is
the Jack `g_T` and whose value with Macdonald hooks is the Macdonald `g_T`. -/
def stanley_conj_8_5_macdonald_c1_common_diagram_exists : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 →
      ∃ D : StanleyDiagram μ ν lam, weight D = 0 ∧
        jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D ∧
        macPair macQ macT Q μ ν lam = value (macHook macQ macT) D

/-- **The Macdonald `c = 1` conjecture.** If `c^λ_{μν} = 1`, the Macdonald `g_T` is the value
with Macdonald hooks of some Stanley diagram `D` for `(μ, ν; λ)`, with no condition on the weight
of `D`. It is equivalent to `stanley_conj_8_5_macdonald_c1_common_diagram_exists` and implies
Stanley's Conjecture 8.5 (`MacStanleyC1.lean`): for such a `D`, `wt(D) = 0`
(`SymFun.weight_eq_zero_of_macPair_eq_value`) and the Jack `g_T` is `[D]` with Jack hooks. -/
def macdonald_c1_diagram_value_exists : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 →
      ∃ D : StanleyDiagram μ ν lam, macPair macQ macT Q μ ν lam = value (macHook macQ macT) D

/-- **Ben Dali–D'Adderio, Conjecture 3** (arXiv:2404.03904 v2, §5.2.2). For all partitions
`λ, μ, ν`, the quantity `⟨𝔍_λ 𝔍_μ, 𝔍_ν⟩_{q,t}` is a polynomial in `α = (1 - q)/(1 - t)` and
`γ = t - 1` with nonnegative integer coefficients. -/
def bendali_daddario_2404_03904v2_conj_3_nonnegativity : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ lam μ ν : YoungDiagram,
      ∃ f : MvPolynomial (Fin 2) ℕ,
        MvPolynomial.aeval ![bddAlpha, bddGamma] f = bddPair macQ macT P lam μ ν

/-- **General structure conjecture, Jack case** (Mickler, arXiv:2401.01582 v3, Conjecture 1.7;
wall_factorization_2.tex, Conjecture 2.10). For every triple `(μ, ν; λ)` there are integers
`c_D`, one for each Stanley diagram `D`, with `Σ_D c_D [D] = g_T` for Jack hooks and
`Σ_D c_D wt(D) = 0`. -/
def mickler_2401_01582v3_conj_1_7_general_structure_jack : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram,
      ∃ c : StanleyDiagram μ ν lam → ℤ,
        ∑ D, (c D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam ∧
        ∑ D, c D * weight D = 0

/-- If `c^λ_{μν} = 1` then `|μ| + |ν| = |λ|` (`lrCoeff_ne_zero_size`). -/
theorem lrCoeff_eq_one_size {μ ν lam : YoungDiagram} (h : lrCoeff μ ν lam = 1) :
    μ.cells.card + ν.cells.card = lam.cells.card :=
  lrCoeff_ne_zero_size (by rw [h]; exact one_ne_zero)

/-- Stanley's formulation of Conjecture 8.5 and the formulation by Stanley diagrams of
weight `0` are equivalent. -/
theorem stanley1989_conj_8_5_c1_hook_product_iff_mickler_2401_01582v3_conj_1_5_c1_diagram_exists :
    stanley1989_conj_8_5_c1_hook_product ↔
      mickler_2401_01582v3_conj_1_5_c1_diagram_exists := by
  constructor
  · intro H P hP μ ν lam hc
    exact (exists_stanleyForm_iff_exists_diagram (jackHook jackAlpha)
      (lrCoeff_eq_one_size hc) _).1 (H P hP μ ν lam hc)
  · intro H P hP μ ν lam hc
    exact (exists_stanleyForm_iff_exists_diagram (jackHook jackAlpha)
      (lrCoeff_eq_one_size hc) _).2 (H P hP μ ν lam hc)

/- `stanley1989_conj_8_3_nonnegativity_iff_unique_jack_family` (with the existence and uniqueness of
the Jack family, `stanley1989_conj_8_3_nonnegativity` is the statement for the Jack symmetric
functions themselves) is in `JackLimitMain.lean`, after the proof of
`SymFun.macdonald1995_vi_sec_10_jack_exists_unique`. -/
