import StanleyConj.Conjectures

/-!
# The diagram of weight 0 for triples with Kostka number 1 (Matveev–Wei)

For a triple `T = (μ, ν; λ)` whose semistandard tableau of shape `ν` and content `λ - μ` is the
only one (Kostka number `K_{ν,λ-μ} = 1`), this file defines an explicit Stanley diagram `D` of
weight `0` (`MWTab.ruleDiagram`), read off from formula (1.4) of Matveev and Wei, and the pair
form of their Theorem 1.4 (`matveev_wei_2301_06500v1_thm_1_4_pair_form`). The two theorems
`rule_spec` and `mw_rule` on the diagram are stated and proved in `StanleyConj/MWRuleSpec.lean`.

**Sources.**
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Theorem 1.4 and formula (1.4).
* `matveev_wei_notes.md` (`stanley/hidden_structure_2/`, notes of 5 December 2026), §10.1 to
  §10.4. Ours. Below, "note §n" means `matveev_wei_notes.md` §n.
* `mw_rule.tex` (version of 5 December 2026), Theorems 2.11 and 2.13 and Lemma 13.1. Ours.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.19).

Rows and columns are numbered from `0`, as in `Partition.lean`. The tableau is given by its
columns (`MWTab`), a column being the set of its entries, and an entry `i` stands for a cell of
`λ/μ` in row `i`. The triple is given by three `YoungDiagram`s and the compatibility
hypotheses `lam.rowLen j = μ.rowLen j + chi j` and
`ν.rowLen r = #{columns with more than r entries}`.

* `MWTab.N`, `MWTab.chi`, `MWTab.rows`, `MWTab.ColCond`, `MWTab.Semistandard`, `MWTab.block`,
  `MWTab.bigClasses`: the data of the tableau (note §10.1).
* `MWTab.PartALam`, `MWTab.PartAMu`, `MWTab.PartBLam`, `MWTab.PartBMu`, `MWTab.PartBNu`: the
  cells named by the rule (note §10.2), and `MWTab.ruleDiagram`, the diagram.
* `MWTab.pairProd`, `MWTab.psiBlocks`: the pair form of (1.4) for an arbitrary function `b` of
  (arm, leg) (note §10.4, Steps 1 and 5).
* `matveev_wei_2301_06500v1_thm_1_4_pair_form`: Matveev–Wei, Theorem 1.4, in the pair form, a `Prop`. It is proved as
  `matveev_wei_2301_06500v1_thm_1_4_pair_form_holds` (`MacPieriHolds.lean`), and `mw_rule` takes it as a hypothesis.

In `StanleyConj/MWRuleSpec.lean`:

* `rule_spec`: for hooks in a commutative group, the diagram has weight `0` and its value `[D]`
  is the value of the diagram with every cell in state L times the pair form. No Macdonald
  polynomial occurs. The lemmas of the proof are in `StanleyConj/MWRuleLemmas.lean`,
  `StanleyConj/MWRulePartA.lean` and `StanleyConj/MWRulePartB.lean`.
* `mw_rule`: under `matveev_wei_2301_06500v1_thm_1_4_pair_form`, the diagram has weight `0` and `⟨J_μ J_ν, J_λ⟩_{q,t} = [D]` with
  Macdonald hooks.

The rule is evaluated on the nine test vectors of
`stanley/hidden_structure_2/code/mw23_rule_testvectors.json` at the end of the file, and on
case 0 with an empty column appended.
-/

open YoungDiagram SymFun StanleyDiagram

/-- The tableau of the rule, given by its columns from left to right. A column is the set of its
entries, and an entry `i` is a row of `λ/μ`, numbered from `0`. -/
structure MWTab where
  /-- The columns, from left to right. -/
  cols : List (Finset ℕ)

namespace MWTab

variable (Y : MWTab)

/-- `N j k`: the number of columns that contain `k` and not `j`. -/
def N (j k : ℕ) : ℕ := (Y.cols.filter fun C => k ∈ C ∧ j ∉ C).length

/-- `chi j`: the number of columns that contain `j`, which is the number of cells of `λ/μ` in
row `j`. -/
def chi (j : ℕ) : ℕ := (Y.cols.filter fun C => j ∈ C).length

/-- One more than the largest entry, and `0` when there is no entry. -/
def rows : ℕ := Y.cols.toFinset.sup fun C => C.sup (· + 1)

/-- The entry in row `r` (from `0`) of the column `C`, which is the `r`-th smallest element
of `C`. -/
def colEntry (C : Finset ℕ) (r : ℕ) : ℕ := (C.sort (· ≤ ·)).getD r 0

/-- The column condition of Matveev–Wei, Proposition 1.3, for the sets of entries of two
columns, in symmetric form: one is a subset of the other, or the two have the same number of
entries and differ in one entry. -/
def ColCond : Prop :=
  ∀ C ∈ Y.cols, ∀ D ∈ Y.cols, C ⊆ D ∨ D ⊆ C ∨ (C.card = D.card ∧ (C \ D).card = 1)

/-- The columns are those of a semistandard tableau. From each column to the next, the number of
entries does not increase, and the entry in each row does not decrease. -/
def Semistandard : Prop :=
  Y.cols.IsChain fun C D => D.card ≤ C.card ∧ ∀ r < D.card, colEntry C r ≤ colEntry D r

/-- The column lengths that occur. -/
def lengths : Finset ℕ := (Y.cols.map Finset.card).toFinset

/-- The block of length `L`: the columns with `L` entries, from left to right. -/
def block (L : ℕ) : List (Finset ℕ) := Y.cols.filter fun C => C.card = L

/-- The classes of the block of length `L` that have more than `a` columns. A class is a maximal
set of equal columns. Each class is listed once, at the position of its last column in the
block (`List.dedup`). In a semistandard tableau equal columns are adjacent, and the classes are
then listed from left to right. -/
def bigClasses (L a : ℕ) : List (Finset ℕ) :=
  (Y.block L).dedup.filter fun S => a < (Y.block L).count S

/-- The pairs `(S, R)` of consecutive classes in `bigClasses L a`, with `S` before `R`. -/
def classPairs (L a : ℕ) : List (Finset ℕ × Finset ℕ) :=
  (Y.bigClasses L a).zip (Y.bigClasses L a).tail

/-- Part A of the rule in `λ` (note §10.2, rows and columns from `0`). The pair of rows `j < k`
names the cell `(j, c)` of `λ` when `λ_k - N j k ≤ c < λ_k`, except when
`μ_{k+1} + chi j ≤ c < μ_{k+1} + chi j + N j (k+1)`. Here `λ_k` is `lam.rowLen k` and `μ_k` is
`μ.rowLen k`. A cell is in Part A when some pair names it outside the exception of that pair. -/
def PartALam (μ lam : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  ∃ k ∈ Finset.range Y.rows, c.1 < k ∧
    (lam.rowLen k : ℤ) - Y.N c.1 k ≤ c.2 ∧ c.2 < lam.rowLen k ∧
    ¬ (μ.rowLen (k + 1) + Y.chi c.1 ≤ c.2 ∧
        c.2 < μ.rowLen (k + 1) + Y.chi c.1 + Y.N c.1 (k + 1))

/-- Part A of the rule in `μ` (note §10.2, rows and columns from `0`). The pair of rows `j < k`
names the cell `(j, c)` of `μ` when `μ_k ≤ c < μ_k + N j k`, except, when `j + 2 ≤ k`, when
`λ_{k-1} - N j (k-1) ≤ c + chi j < λ_{k-1}`. A cell is in Part A when some pair names it outside
the exception of that pair. -/
def PartAMu (μ lam : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  ∃ k ∈ Finset.range Y.rows, c.1 < k ∧
    μ.rowLen k ≤ c.2 ∧ c.2 < μ.rowLen k + Y.N c.1 k ∧
    ¬ (c.1 + 2 ≤ k ∧ (lam.rowLen (k - 1) : ℤ) - Y.N c.1 (k - 1) ≤ c.2 + Y.chi c.1 ∧
        c.2 + Y.chi c.1 < lam.rowLen (k - 1))

/-- The cells of `ν` named by Part B of the rule (note §10.2). For a column length `L` that
occurs and `a` less than the number of columns of length `L`, when no class of the block has
more than `a` columns, the cell `(L - 1, ν_{L-1} - 1 - a)`, where `ν_{L-1}` is
`ν.rowLen (L - 1)`. -/
def PartBNu (ν : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  ∃ L ∈ Y.lengths, ∃ a ∈ Finset.range (Y.block L).length,
    Y.bigClasses L a = [] ∧ c = (L - 1, ν.rowLen (L - 1) - 1 - a)

/-- The cells of `λ` named by Part B of the rule (note §10.2). For consecutive classes `S, R` of
the block of length `L` with more than `a` columns, and the entry `p` of `S` that is not in `R`,
the cell `(p, λ_p - 1 - a)` when `a < λ_p - λ_{p+1}`. -/
def PartBLam (lam : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  ∃ L ∈ Y.lengths, ∃ a ∈ Finset.range (Y.block L).length, ∃ SR ∈ Y.classPairs L a,
    ∃ p ∈ SR.1 \ SR.2, (a : ℤ) < (lam.rowLen p : ℤ) - lam.rowLen (p + 1) ∧
      c = (p, lam.rowLen p - 1 - a)

/-- The cells of `μ` put back in state L by Part B of the rule (note §10.2). For `L`, `a`, `S`,
`R` and `p` as in `PartBLam`, the cell `(p, μ_p - 1 - a)` when `λ_p - λ_{p+1} ≤ a`. -/
def PartBMu (μ lam : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  ∃ L ∈ Y.lengths, ∃ a ∈ Finset.range (Y.block L).length, ∃ SR ∈ Y.classPairs L a,
    ∃ p ∈ SR.1 \ SR.2, ¬ ((a : ℤ) < (lam.rowLen p : ℤ) - lam.rowLen (p + 1)) ∧
      c = (p, μ.rowLen p - 1 - a)

instance : Decidable Y.ColCond := by unfold ColCond; infer_instance

instance : Decidable Y.Semistandard := by unfold Semistandard; infer_instance

instance (μ lam : YoungDiagram) : DecidablePred (Y.PartALam μ lam) := fun _ => by
  unfold PartALam; infer_instance

instance (μ lam : YoungDiagram) : DecidablePred (Y.PartAMu μ lam) := fun _ => by
  unfold PartAMu; infer_instance

instance (ν : YoungDiagram) : DecidablePred (Y.PartBNu ν) := fun _ => by
  unfold PartBNu; infer_instance

instance (lam : YoungDiagram) : DecidablePred (Y.PartBLam lam) := fun _ => by
  unfold PartBLam; infer_instance

instance (μ lam : YoungDiagram) : DecidablePred (Y.PartBMu μ lam) := fun _ => by
  unfold PartBMu; infer_instance

/-- The diagram of the rule (note §10.2). A cell of `μ` is in state U when it is in Part A and is
not put back by Part B. A cell of `ν` is in state U when Part B names it. A cell of `λ` is in
state U when it is in Part A or is named by Part B. Every other cell is in state L. -/
def ruleDiagram (μ ν lam : YoungDiagram) : StanleyDiagram μ ν lam :=
  (fun c => if Y.PartAMu μ lam c.1 ∧ ¬ Y.PartBMu μ lam c.1 then .U else .L,
   fun c => if Y.PartBNu ν c.1 then .U else .L,
   fun c => if Y.PartALam μ lam c.1 ∨ Y.PartBLam lam c.1 then .U else .L)

variable {G : Type*} [DivisionCommMonoid G]

/-- The double product of the pair form of Matveev–Wei (1.4) (note §10.4, Step 1), rows from `0`:
over rows `j < k` and `x < N j k`, the factor
`b(λ_j - λ_k + x, k - j) / b(μ_j - μ_k - 1 - x, k - j - 1)`. -/
def pairProd (μ lam : YoungDiagram) (b : ℤ → ℕ → G) : G :=
  ∏ k ∈ Finset.range Y.rows, ∏ j ∈ Finset.range k, ∏ x ∈ Finset.range (Y.N j k),
    b ((lam.rowLen j : ℤ) - lam.rowLen k + x) (k - j) /
      b ((μ.rowLen j : ℤ) - μ.rowLen k - 1 - x) (k - j - 1)

/-- The factor `ψ` of Matveev–Wei as a product over the blocks (note §10.4, Step 5): over the
column lengths `L` that occur and `a` less than the number of columns of length `L`, the factor
`b(a, 0)` to the power `s_a - 1`, where `s_a` is the number of classes of the block with more
than `a` columns. -/
def psiBlocks (b : ℤ → ℕ → G) : G :=
  ∏ L ∈ Y.lengths, ∏ a ∈ Finset.range (Y.block L).length,
    b a 0 ^ (((Y.bigClasses L a).length : ℤ) - 1)

end MWTab

/-- The hook function with upper hook `hU` and lower hook `hL`, given as functions of
(arm, leg). -/
def hookOf {G : Type*} (hU hL : ℕ → ℕ → G) : HookState → YoungDiagram → ℕ × ℕ → G
  | .U, σ, c => hU (σ.arm c) (σ.leg c)
  | .L, σ, c => hL (σ.arm c) (σ.leg c)

/-- The Macdonald hooks `macHook q t` are `hookOf` of the upper hook `(a, l) ↦ 1 - q^(a+1) t^l`
and the lower hook `(a, l) ↦ 1 - q^a t^(l+1)`. These are the factors of `c'_λ` and `c_λ`
(Macdonald VI (8.1′) and (8.1), p. 352). -/
theorem macHook_eq_hookOf {F : Type*} [Field F] (q t : F) :
    macHook q t =
      hookOf (fun a l => 1 - q ^ (a + 1) * t ^ l) (fun a l => 1 - q ^ a * t ^ (l + 1)) := by
  funext s σ c
  cases s <;> rfl

noncomputable section

/-- `b(A, l) = (1 - q^A t^(l+1)) / (1 - q^(A+1) t^l)` in `ℚ(q,t)`, for an integer `A`. For a
cell with arm `A` and leg `l` it is the lower hook divided by the upper hook (note §10.1). -/
def macB (A : ℤ) (l : ℕ) : QQt :=
  (1 - macQ ^ A * macT ^ (l + 1)) / (1 - macQ ^ (A + 1) * macT ^ l)

/-- **Matveev–Wei, arXiv:2301.06500v1, Theorem 1.4, in the pair form.** For the columns of a
semistandard tableau of shape `ν` and content `λ - μ` that satisfy the column condition, and the
row gaps `μ_j - μ_{j+1} ≥ N j (j+1)`,
`⟨J_μ J_ν, J_λ⟩_{q,t} = c_μ c_ν c'_λ · ψ · Π_{j<k} Π_{x<N j k} b(λ_j - λ_k + x, k - j) /
b(μ_j - μ_k - 1 - x, k - j - 1)`, with `b = macB`, `ψ = psiBlocks macB` and the product `pairProd`.
This is not the printed formula (1.4). It is the statement for the Macdonald coefficient `macPair`, which is
`c_μ c_ν c'_λ` times the coefficient of `P_λ` in `P_μ P_ν`, with the first factor of (1.4) written
as `psiBlocks` and the product of (1.4) rewritten as `pairProd` (note §10.4, Step 1). The row gaps
are an added hypothesis: the printed theorem also covers the triples with a small row gap, where
both sides are `0`. Proof: `matveev_wei_2301_06500v1_thm_1_4_pair_form_holds`
(`MacPieriHolds.lean`), from `pair_form` (`mw_rule.tex` Theorem 2.13) and the norm formula
Macdonald VI (6.19). -/
def matveev_wei_2301_06500v1_thm_1_4_pair_form : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ (Y : MWTab) (μ ν lam : YoungDiagram), Y.Semistandard → Y.ColCond →
    (∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) →
    (∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) →
    (∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) →
    macPair macQ macT P μ ν lam =
      macC macQ macT μ * macC macQ macT ν * (∏ c ∈ lam.cells, macUpper macQ macT lam c) *
        (Y.psiBlocks macB * Y.pairProd μ lam macB)

end

/-! ## The nine test vectors

The cases of `stanley/hidden_structure_2/code/mw23_rule_testvectors.json`, numbered from `0`,
written by `mw23_rule_abstract.py` from the rule of `mw23_rule.py`. For each case, the first
check is the hypotheses of `rule_spec` and `mw_rule` (the conditions on rows for rows `j < 8`,
which covers every nonzero row). The second compares the cells in state U of `ruleDiagram` in
`μ`, `ν`, `λ` with the lists `U_mu`, `U_nu`, `U_lam`. The third compares Part A in `μ`, the
cells of `μ` put back by Part B, Part A in `λ` and Part B in `λ` with the lists `partA_mu`,
`partB_mu_back_to_L`, `partA_lam`, `partB_lam`. Case 0 is evaluated a second time with an empty
column appended (`Y0e`), which is allowed by the hypotheses and gives the same cells. -/

namespace StanleyDiagram

/-- The cells in state U of a state function on the cells of a partition. -/
def cellsU {X : Finset (ℕ × ℕ)} (s : X → HookState) : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun c => s c = .U).map (Function.Embedding.subtype _)

end StanleyDiagram

namespace MWTab.TestVectors

/-- The cells in state U of `ruleDiagram` in `μ`, in `ν` and in `λ`. -/
def ruleU (Y : MWTab) (μ ν lam : YoungDiagram) :
    Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) :=
  (cellsU (Y.ruleDiagram μ ν lam).1, cellsU (Y.ruleDiagram μ ν lam).2.1,
    cellsU (Y.ruleDiagram μ ν lam).2.2)

/-- The cells of `μ` in Part A, the cells of `μ` put back by Part B, the cells of `λ` in Part A,
and the cells of `λ` named by Part B. -/
def ruleParts (Y : MWTab) (μ lam : YoungDiagram) :
    Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) × Finset (ℕ × ℕ) :=
  (μ.cells.filter (Y.PartAMu μ lam), μ.cells.filter (Y.PartBMu μ lam),
    lam.cells.filter (Y.PartALam μ lam), lam.cells.filter (Y.PartBLam lam))

/-- The hypotheses of `rule_spec` and `mw_rule`, with the conditions on rows for rows `j < n`. -/
def HypsUpTo (Y : MWTab) (μ ν lam : YoungDiagram) (n : ℕ) : Prop :=
  Y.ColCond ∧ Y.Semistandard ∧
    ∀ j < n, lam.rowLen j = μ.rowLen j + Y.chi j ∧
      ν.rowLen j = (Y.cols.filter fun C => j < C.card).length ∧
      μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j

instance (Y : MWTab) (μ ν lam : YoungDiagram) (n : ℕ) : Decidable (HypsUpTo Y μ ν lam n) := by
  unfold HypsUpTo; infer_instance

/-- Case 0 (`matveev_wei_notes.md` §10.5): the tableau with columns `{0, 1}`, `{1, 2}`, for
`μ = (1)`, `ν = (2, 2)`, `λ = (2, 2, 1)`. -/
def Y0 : MWTab := ⟨[{0, 1}, {1, 2}]⟩
/-- `μ = (1)` of case 0. -/
def mu0 : YoungDiagram := ofRowLens [1, 0, 0] (by decide)
/-- `ν = (2, 2)` of case 0. -/
def nu0 : YoungDiagram := ofRowLens [2, 2] (by decide)
/-- `λ = (2, 2, 1)` of case 0. -/
def lam0 : YoungDiagram := ofRowLens [2, 2, 1] (by decide)

example : HypsUpTo Y0 mu0 nu0 lam0 8 := by native_decide
example : ruleU Y0 mu0 nu0 lam0 = (∅, {(1, 0)}, {(0, 0)}) := by native_decide
example : ruleParts Y0 mu0 lam0 = ({(0, 0)}, {(0, 0)}, {(0, 0)}, ∅) := by native_decide

/-- Case 0 with an empty column appended: the tableau with columns `{0, 1}`, `{1, 2}`, `∅`, for
`μ`, `ν`, `λ` as in case 0. The cells in state U are those of case 0. -/
def Y0e : MWTab := ⟨[{0, 1}, {1, 2}, ∅]⟩

example : HypsUpTo Y0e mu0 nu0 lam0 8 := by native_decide
example : ruleU Y0e mu0 nu0 lam0 = ruleU Y0 mu0 nu0 lam0 := by native_decide
example : ruleU Y0e mu0 nu0 lam0 = (∅, {(1, 0)}, {(0, 0)}) := by native_decide
example : ruleParts Y0e mu0 lam0 = ruleParts Y0 mu0 lam0 := by native_decide

/-- Case 1: the tableau with columns `{0, 2}`, `{1, 2}`, `{2}`, for `μ = (3, 2)`, `ν = (3, 2)`,
`λ = (4, 3, 3)`. -/
def Y1 : MWTab := ⟨[{0, 2}, {1, 2}, {2}]⟩
/-- `μ = (3, 2)` of case 1. -/
def mu1 : YoungDiagram := ofRowLens [3, 2, 0] (by decide)
/-- `ν = (3, 2)` of case 1. -/
def nu1 : YoungDiagram := ofRowLens [3, 2] (by decide)
/-- `λ = (4, 3, 3)` of case 1. -/
def lam1 : YoungDiagram := ofRowLens [4, 3, 3] (by decide)

example : HypsUpTo Y1 mu1 nu1 lam1 8 := by native_decide
example : ruleU Y1 mu1 nu1 lam1 =
    ({(0, 0), (0, 2), (1, 0), (1, 1)}, {(1, 0)},
      {(0, 1), (0, 2), (0, 3), (1, 1), (1, 2)}) := by native_decide
example : ruleParts Y1 mu1 lam1 =
    ({(0, 0), (0, 2), (1, 0), (1, 1)}, ∅, {(0, 1), (0, 2), (1, 1), (1, 2)}, {(0, 3)}) := by
  native_decide

/-- Case 2, in which Part B puts a cell of `μ` back in state L: the tableau with columns
`{0, 1}`, `{1, 2}`, `{1}`, for `μ = (3, 1)`, `ν = (3, 2)`, `λ = (4, 4, 1)`. -/
def Y2 : MWTab := ⟨[{0, 1}, {1, 2}, {1}]⟩
/-- `μ = (3, 1)` of case 2. -/
def mu2 : YoungDiagram := ofRowLens [3, 1, 0] (by decide)
/-- `ν = (3, 2)` of case 2. -/
def nu2 : YoungDiagram := ofRowLens [3, 2] (by decide)
/-- `λ = (4, 4, 1)` of case 2. -/
def lam2 : YoungDiagram := ofRowLens [4, 4, 1] (by decide)

example : HypsUpTo Y2 mu2 nu2 lam2 8 := by native_decide
example : ruleU Y2 mu2 nu2 lam2 = ({(0, 0), (0, 1)}, {(1, 0)}, {(0, 0), (0, 2), (0, 3)}) := by
  native_decide
example : ruleParts Y2 mu2 lam2 =
    ({(0, 0), (0, 1), (0, 2)}, {(0, 2)}, {(0, 0), (0, 2), (0, 3)}, ∅) := by native_decide

/-- Case 3: the tableau with columns `{0, 1, 2}`, `{2}`, for `μ = (1, 1)`, `ν = (2, 1, 1)`,
`λ = (2, 2, 2)`. -/
def Y3 : MWTab := ⟨[{0, 1, 2}, {2}]⟩
/-- `μ = (1, 1)` of case 3. -/
def mu3 : YoungDiagram := ofRowLens [1, 1, 0] (by decide)
/-- `ν = (2, 1, 1)` of case 3. -/
def nu3 : YoungDiagram := ofRowLens [2, 1, 1] (by decide)
/-- `λ = (2, 2, 2)` of case 3. -/
def lam3 : YoungDiagram := ofRowLens [2, 2, 2] (by decide)

example : HypsUpTo Y3 mu3 nu3 lam3 8 := by native_decide
example : ruleU Y3 mu3 nu3 lam3 = ({(0, 0), (1, 0)}, ∅, {(0, 1), (1, 1)}) := by native_decide
example : ruleParts Y3 mu3 lam3 = ({(0, 0), (1, 0)}, ∅, {(0, 1), (1, 1)}, ∅) := by
  native_decide

/-- Case 4, a case of the vertical Pieri rule: the tableau with the single column `{1, 2}`, for
`μ = (2, 1)`, `ν = (1, 1)`, `λ = (2, 2, 1)`. -/
def Y4 : MWTab := ⟨[{1, 2}]⟩
/-- `μ = (2, 1)` of case 4. -/
def mu4 : YoungDiagram := ofRowLens [2, 1, 0] (by decide)
/-- `ν = (1, 1)` of case 4. -/
def nu4 : YoungDiagram := ofRowLens [1, 1] (by decide)
/-- `λ = (2, 2, 1)` of case 4. -/
def lam4 : YoungDiagram := ofRowLens [2, 2, 1] (by decide)

example : HypsUpTo Y4 mu4 nu4 lam4 8 := by native_decide
example : ruleU Y4 mu4 nu4 lam4 = ({(0, 0), (0, 1)}, ∅, {(0, 0), (0, 1)}) := by native_decide
example : ruleParts Y4 mu4 lam4 = ({(0, 0), (0, 1)}, ∅, {(0, 0), (0, 1)}, ∅) := by
  native_decide

/-- Case 5, a case of the horizontal Pieri rule: the tableau with columns `{0}`, `{1}`, `{1}`,
`{2}`, for `μ = (5, 3)`, `ν = (4)`, `λ = (6, 5, 1)`. -/
def Y5 : MWTab := ⟨[{0}, {1}, {1}, {2}]⟩
/-- `μ = (5, 3)` of case 5. -/
def mu5 : YoungDiagram := ofRowLens [5, 3, 0] (by decide)
/-- `ν = (4)` of case 5. -/
def nu5 : YoungDiagram := ofRowLens [4] (by decide)
/-- `λ = (6, 5, 1)` of case 5. -/
def lam5 : YoungDiagram := ofRowLens [6, 5, 1] (by decide)

example : HypsUpTo Y5 mu5 nu5 lam5 8 := by native_decide
example : ruleU Y5 mu5 nu5 lam5 =
    ({(0, 0), (0, 3), (0, 4), (1, 0)}, {(0, 0), (0, 1)},
      {(0, 0), (0, 3), (0, 4), (0, 5), (1, 0), (1, 4)}) := by native_decide
example : ruleParts Y5 mu5 lam5 =
    ({(0, 0), (0, 3), (0, 4), (1, 0)}, ∅, {(0, 0), (0, 3), (0, 4), (1, 0)},
      {(0, 5), (1, 4)}) := by native_decide

/-- Case 6, with a block of the third kind of Matveev–Wei (arXiv:2301.06500v1, Proposition 1.6;
`mw_rule.tex` Proposition 2.7): the tableau with columns `{0, 1}`,
`{0, 3}`, `{1, 3}`, for `μ = (3, 2, 2)`, `ν = (3, 3)`, `λ = (5, 4, 2, 2)`. -/
def Y6 : MWTab := ⟨[{0, 1}, {0, 3}, {1, 3}]⟩
/-- `μ = (3, 2, 2)` of case 6. -/
def mu6 : YoungDiagram := ofRowLens [3, 2, 2, 0] (by decide)
/-- `ν = (3, 3)` of case 6. -/
def nu6 : YoungDiagram := ofRowLens [3, 3] (by decide)
/-- `λ = (5, 4, 2, 2)` of case 6. -/
def lam6 : YoungDiagram := ofRowLens [5, 4, 2, 2] (by decide)

example : HypsUpTo Y6 mu6 nu6 lam6 8 := by native_decide
example : ruleU Y6 mu6 nu6 lam6 =
    ({(0, 0), (0, 2), (1, 0), (2, 0), (2, 1)}, {(1, 0), (1, 1)},
      {(0, 1), (0, 3), (0, 4), (1, 1), (1, 3), (2, 0), (2, 1)}) := by native_decide
example : ruleParts Y6 mu6 lam6 =
    ({(0, 0), (0, 2), (1, 0), (2, 0), (2, 1)}, ∅,
      {(0, 1), (0, 3), (1, 1), (2, 0), (2, 1)}, {(0, 4), (1, 3)}) := by native_decide

/-- Case 7 (`matveev_wei_notes.md` §10.6): the tableau with columns `{0, 1, 3, 5}`,
`{1, 2, 3, 5}`, `{1, 3, 4, 5}`, `{1}`, `{3}`, `{5}`, for `μ = (9, 6, 6, 3, 3)`,
`ν = (6, 3, 3, 3)`, `λ = (10, 10, 7, 7, 4, 4)`. -/
def Y7 : MWTab := ⟨[{0, 1, 3, 5}, {1, 2, 3, 5}, {1, 3, 4, 5}, {1}, {3}, {5}]⟩
/-- `μ = (9, 6, 6, 3, 3)` of case 7. -/
def mu7 : YoungDiagram := ofRowLens [9, 6, 6, 3, 3, 0] (by decide)
/-- `ν = (6, 3, 3, 3)` of case 7. -/
def nu7 : YoungDiagram := ofRowLens [6, 3, 3, 3] (by decide)
/-- `λ = (10, 10, 7, 7, 4, 4)` of case 7. -/
def lam7 : YoungDiagram := ofRowLens [10, 10, 7, 7, 4, 4] (by decide)

example : HypsUpTo Y7 mu7 nu7 lam7 8 := by native_decide
example : ruleU Y7 mu7 nu7 lam7 =
    ({(0, 0), (0, 1), (0, 3), (0, 4), (0, 6), (0, 7), (1, 0), (1, 3), (2, 0), (2, 1), (2, 3),
        (2, 4), (3, 0), (4, 0), (4, 1), (4, 2)},
      {(0, 3), (0, 4), (3, 0), (3, 1)},
      {(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (1, 3), (1, 6), (1, 9), (2, 1),
        (2, 2), (2, 3), (2, 5), (2, 6), (3, 3), (3, 6), (4, 1), (4, 2), (4, 3)}) := by
  native_decide
example : ruleParts Y7 mu7 lam7 =
    ({(0, 0), (0, 1), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (1, 0), (1, 3), (2, 0), (2, 1),
        (2, 3), (2, 4), (2, 5), (3, 0), (4, 0), (4, 1), (4, 2)},
      {(0, 8), (2, 5)},
      {(0, 1), (0, 2), (0, 3), (0, 5), (0, 6), (0, 8), (0, 9), (1, 3), (1, 6), (2, 1), (2, 2),
        (2, 3), (2, 5), (2, 6), (3, 3), (4, 1), (4, 2), (4, 3)},
      {(1, 9), (3, 6)}) := by native_decide

/-- Case 8 (`matveev_wei_notes.md` §10.6): the tableau with columns `{0, 1, 2, 5, 6}`,
`{1, 2, 4, 5, 6}`, `{1, 2, 6}`, `{2, 5, 6}`, `{2}`, `{6}`, for `μ = (9, 7, 5, 5, 4, 2)`,
`ν = (6, 4, 4, 2, 2)`, `λ = (10, 10, 10, 5, 5, 5, 5)`. -/
def Y8 : MWTab := ⟨[{0, 1, 2, 5, 6}, {1, 2, 4, 5, 6}, {1, 2, 6}, {2, 5, 6}, {2}, {6}]⟩
/-- `μ = (9, 7, 5, 5, 4, 2)` of case 8. -/
def mu8 : YoungDiagram := ofRowLens [9, 7, 5, 5, 4, 2, 0] (by decide)
/-- `ν = (6, 4, 4, 2, 2)` of case 8. -/
def nu8 : YoungDiagram := ofRowLens [6, 4, 4, 2, 2] (by decide)
/-- `λ = (10, 10, 10, 5, 5, 5, 5)` of case 8. -/
def lam8 : YoungDiagram := ofRowLens [10, 10, 10, 5, 5, 5, 5] (by decide)

example : HypsUpTo Y8 mu8 nu8 lam8 8 := by native_decide
example : ruleU Y8 mu8 nu8 lam8 =
    ({(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (1, 0), (1, 2), (1, 5), (2, 0),
        (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1)},
      {(0, 4), (2, 2), (4, 0)},
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (0, 9), (1, 3), (1, 4), (1, 8),
        (1, 9), (2, 4), (2, 9), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3),
        (4, 4), (5, 3), (5, 4)}) := by
  native_decide
example : ruleParts Y8 mu8 lam8 =
    ({(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 0), (1, 2), (1, 5),
        (1, 6), (2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3),
        (5, 0), (5, 1)},
      {(0, 8), (1, 6)},
      {(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 8), (0, 9), (1, 3), (1, 4), (1, 8),
        (1, 9), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (4, 4),
        (5, 3), (5, 4)},
      {(2, 9)}) := by native_decide

end MWTab.TestVectors
