import StanleyConj.MWRuleFinal

/-!
# The ψ-weight of the tableau, and Theorem 1.4 of Matveev–Wei as printed

This file defines the ψ-weight `psiTab` of a semistandard tableau given by its columns, the
factor `ψ_T(q,t)` in Theorem 1.4 of Matveev–Wei, together with the counts `p_s`, `p'_s`, `M`, `E`
used in its evaluation (`MWPsiBox.lean`, `MWPsiColumn.lean`, `MWPsiMain.lean`).

**Sources.**
* K. Matveev, Y. Wei, arXiv:2301.06500v1, §1.2.4 and Theorem 1.4.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995).
* `mw_rule.tex` (version of 5 December 2026), equation (13.1) and Lemma 13.1. Ours.

Matveev–Wei define `ψ_T(q,t)` as "the ψ-weight of the tableau `T` as in the formula
`P_μ(x) = Σ_T ψ_T(q,t) x^T`". It is Macdonald's product VI (7.11′) (p. 346) with the factors
`ψ_{λ/μ}` of VI (6.24)(ii) (p. 340). This is equation (13.1) of `mw_rule.tex`, and here it is
`MWTab.psiTab`. It is a product attached to the tableau, not the coefficient of a monomial.

Everything is numbered from `0`. For an entry value `i`, `ν(i-1)` is the shape of the entries
`< i`: its row `r` has `shapeLt i r` boxes, the number of columns `C` with `r < |C|` whose entry
in row `r` (`colEntry C r`, the `r`-th smallest element of `C`) is `< i`. So `ν(-1)` is empty
(`shapeLt 0 r = 0`), and `ν(i) = ν((i+1)-1)` has row lengths `shapeLt (i + 1) r`.

* `psiTab b`: the product, over the entry values `i < rows` and over the boxes `s = (r, c)` of
  `ν(i-1)` such that row `r` of `Y` contains `i` (row `r` of `ν(i)` is longer than row `r` of
  `ν(i-1)`) and the column `C_c` does not contain `i`, of `b(arm, leg)` of `s` in `ν(i-1)`
  divided by `b(arm, leg)` of `s` in `ν(i)`.
* `boxP`, `boxP'`, `colM`, `colE`: the quantities `p_s`, `p'_s`, `M`, `E` of the proof of
  Lemma 13.1 of `mw_rule.tex`.

The theorems are in other files: the box identity in `MWPsiBox.lean`, the column identity in
`MWPsiColumn.lean`, and in `MWPsiMain.lean` `psiTab_eq_psiBlocks` (Lemma 13.1 from equation
(13.1) on) and `matveev_wei_2301_06500v1_thm_1_4_as_printed_of_macdonald_pieri_rules`. The
latter is Theorem 1.4 of Matveev–Wei as printed, from the four results of Macdonald used by
`pair_form`, with the hypothesis "Kostka number `1`" replaced by "semistandard with the column
condition".

Not formalized: the coefficient of the monomial `x^Y` in `P_ν` (`psiCoeff`) equals `psiTab`
when the tableau is the only one of its shape and content (Macdonald VI (7.13′)), Proposition 1.3
of Matveev–Wei, and Proposition 2.12 of `mw_rule.tex`.

The twelve test vectors of `stanley/hidden_structure_2/code/mw23_psi_testvectors.json` are
evaluated at the end of the file, in the free abelian group on the symbols `b(arm, leg)`.
-/

open YoungDiagram SymFun StanleyDiagram

namespace MWTab

variable (Y : MWTab)

/-- The length of row `r` of `ν(i-1)`, the shape of the entries `< i`: the number of columns `C`
with `r < |C|` whose entry in row `r` is `< i`. -/
def shapeLt (i r : ℕ) : ℕ :=
  (Y.cols.filter fun C => r < C.card ∧ colEntry C r < i).length

/-- The arm of the box `(r, c)` in the shape of the entries `< i`: `shapeLt i r - c - 1`. -/
def armLt (i r c : ℕ) : ℤ := (Y.shapeLt i r : ℤ) - c - 1

/-- The leg of the box `(r, c)` in the shape of the entries `< i`: the number of rows `r' > r`
of that shape with more than `c` boxes. Every row of the shape is `< rows`. -/
def legLt (i r c : ℕ) : ℕ :=
  ((Finset.range Y.rows).filter fun r' => r < r' ∧ c < Y.shapeLt i r').card

variable {G : Type*} [DivisionCommMonoid G]

/-- **The ψ-weight of the tableau** (Macdonald VI (7.11′) with (6.24)(ii); mw_rule.tex,
equation (13.1)). Over the entry values `i < rows` and the rows `r` of `Y` that contain `i`, the
product over the boxes `(r, c)` of the shape of the entries `< i` whose column `C_c` does not
contain `i`, of `b(armLt i r c, legLt i r c) / b(armLt (i+1) r c, legLt (i+1) r c)`. -/
def psiTab (b : ℤ → ℕ → G) : G :=
  ∏ i ∈ Finset.range Y.rows, ∏ r ∈ Finset.range Y.rows,
    if Y.shapeLt i r < Y.shapeLt (i + 1) r then
      ∏ c ∈ Finset.range (Y.shapeLt i r),
        if i ∈ Y.col c then 1
        else b (Y.armLt i r c) (Y.legLt i r c) / b (Y.armLt (i + 1) r c) (Y.legLt (i + 1) r c)
    else 1

/-! ### The quantities of the proof of Lemma 13.1 of `mw_rule.tex`

For a column `c` and a row `r < |C_c|` (the box `s = (r, c)` of `ν`), with `y_r` the entry of
`s` and `y_{r+1}` the next entry of `C_c` (`∞` if `s` is the last box of its column):
`boxP r c` is the `p_s` of `mw_rule.tex`, the number of columns `c'` of the block of `c` (the
columns with `|C_{c'}| = |C_c|`) to the right of `c` with `Y(r, c') = y_r`, and `boxP' r c` is
`p'_s`, the number of columns of the block of `c` to the right of `c` with `Y(r, c') < y_{r+1}`.
For a column `c`, `colM c` is the number of columns of its block to the right of `c`, and
`colE c` the number of them equal to `C_c`. -/

/-- `p_s` for the box `s = (r, c)`: the number of columns `c' > c` with `|C_{c'}| = |C_c|` whose
entry in row `r` equals that of `C_c`. -/
def boxP (r c : ℕ) : ℕ :=
  ((Finset.range Y.cols.length).filter fun c' =>
    c < c' ∧ (Y.col c').card = (Y.col c).card ∧ colEntry (Y.col c') r = colEntry (Y.col c) r).card

/-- `p'_s` for the box `s = (r, c)`: the number of columns `c' > c` with `|C_{c'}| = |C_c|` whose
entry in row `r` is less than the entry of `C_c` in row `r + 1` (all such columns when `r` is the
last row of `C_c`). -/
def boxP' (r c : ℕ) : ℕ :=
  ((Finset.range Y.cols.length).filter fun c' =>
    c < c' ∧ (Y.col c').card = (Y.col c).card ∧
      (r + 1 < (Y.col c).card → colEntry (Y.col c') r < colEntry (Y.col c) (r + 1))).card

/-- `M` for the column `c`: the number of columns `c' > c` with `|C_{c'}| = |C_c|`. -/
def colM (c : ℕ) : ℕ :=
  ((Finset.range Y.cols.length).filter fun c' =>
    c < c' ∧ (Y.col c').card = (Y.col c).card).card

/-- `E` for the column `c`: the number of columns `c' > c` with `C_{c'} = C_c`. -/
def colE (c : ℕ) : ℕ :=
  ((Finset.range Y.cols.length).filter fun c' => c < c' ∧ Y.col c' = Y.col c).card

end MWTab

/-! ## The twelve test vectors

`stanley/hidden_structure_2/code/mw23_psi_testvectors.json`, numbered from `0`. The group is the
free abelian group on the symbols `b(a, l)`, `0 ≤ a < 6`, `l < 3`, written multiplicatively as
`Fin 6 × Fin 3 → ℤ` (every arm and leg of the vectors is in this range). `symProd L` is the
product of `b(a, l)^e` over the triples `(a, l, e)` of the list `L`. For each vector, `psiTab`
and `psiBlocks` are compared with the lists `psi_tab` and `psi_blocks` of the file. Vectors 0–7
satisfy the column condition and their two lists agree; vectors 8–11 do not, and their two lists
differ. These are checks of the definitions, not proofs. -/

namespace MWTab.PsiTestVectors

/-- The symbol `b(a, l)` in the free abelian group on `Fin 6 × Fin 3`. -/
def bT (a : ℤ) (l : ℕ) : Multiplicative (Fin 6 × Fin 3 → ℤ) :=
  Multiplicative.ofAdd fun p => if (p.1 : ℤ) = a ∧ (p.2 : ℕ) = l then 1 else 0

/-- `Π_{(a, l, e) ∈ L} b(a, l)^e`. -/
def symProd (L : List (ℤ × ℕ × ℤ)) : Multiplicative (Fin 6 × Fin 3 → ℤ) :=
  (L.map fun x => bT x.1 x.2.1 ^ x.2.2).prod

/-- Test vector 0 (Example 2.9 of `mw_rule.tex`): the tableau with columns `{0, 2}`, `{1, 2}`,
`{2}`. -/
def T0 : MWTab := ⟨[{0, 2}, {1, 2}, {2}]⟩
example : T0.Semistandard ∧ T0.ColCond := by native_decide
example : T0.psiTab bT = symProd [(0, 0, 1), (1, 0, -1)] := by native_decide
example : T0.psiBlocks bT = symProd [(0, 0, 1), (1, 0, -1)] := by native_decide

/-- Test vector 1 (Example 2.10 of `mw_rule.tex`): the tableau with columns `{0, 1}`, `{1, 2}`. -/
def T1 : MWTab := ⟨[{0, 1}, {1, 2}]⟩
example : T1.Semistandard ∧ T1.ColCond := by native_decide
example : T1.psiTab bT = symProd [(0, 0, 1), (1, 0, -1)] := by native_decide
example : T1.psiBlocks bT = symProd [(0, 0, 1), (1, 0, -1)] := by native_decide

/-- Test vector 2 (Example 4.1 of `mw_rule.tex`): the tableau with columns `{0, 1, 3, 5}`,
`{1, 2, 3, 5}`, `{1, 3, 4, 5}`, `{1}`, `{3}`, `{5}`. -/
def T2 : MWTab := ⟨[{0, 1, 3, 5}, {1, 2, 3, 5}, {1, 3, 4, 5}, {1}, {3}, {5}]⟩
example : T2.Semistandard ∧ T2.ColCond := by native_decide
example : T2.psiTab bT = symProd [(0, 0, 4), (1, 0, -2), (2, 0, -2)] := by native_decide
example : T2.psiBlocks bT = symProd [(0, 0, 4), (1, 0, -2), (2, 0, -2)] := by native_decide

/-- Test vector 3: the tableau with the single column `{0, 2, 3}`. -/
def T3 : MWTab := ⟨[{0, 2, 3}]⟩
example : T3.Semistandard ∧ T3.ColCond := by native_decide
example : T3.psiTab bT = symProd [] := by native_decide
example : T3.psiBlocks bT = symProd [] := by native_decide

/-- Test vector 4: the one-row tableau with entries `0, 0, 1, 3, 3, 3`. -/
def T4 : MWTab := ⟨[{0}, {0}, {1}, {3}, {3}, {3}]⟩
example : T4.Semistandard ∧ T4.ColCond := by native_decide
example : T4.psiTab bT =
    symProd [(0, 0, 2), (1, 0, 1), (3, 0, -1), (4, 0, -1), (5, 0, -1)] := by native_decide
example : T4.psiBlocks bT =
    symProd [(0, 0, 2), (1, 0, 1), (3, 0, -1), (4, 0, -1), (5, 0, -1)] := by native_decide

/-- Test vector 5: the tableau with columns `{0, 1}`, `{0, 1}`, `{0, 2}`, `{0, 3}`, `{0, 3}`, all of
length `2` and all containing `0`. -/
def T5 : MWTab := ⟨[{0, 1}, {0, 1}, {0, 2}, {0, 3}, {0, 3}]⟩
example : T5.Semistandard ∧ T5.ColCond := by native_decide
example : T5.psiTab bT =
    symProd [(0, 0, 2), (1, 0, 1), (2, 0, -1), (3, 0, -1), (4, 0, -1)] := by native_decide
example : T5.psiBlocks bT =
    symProd [(0, 0, 2), (1, 0, 1), (2, 0, -1), (3, 0, -1), (4, 0, -1)] := by native_decide

/-- Test vector 6: the tableau with columns `{0, 1}`, `{0, 2}`, `{0, 2}`, `{1, 2}`, all of length
`2` and contained in `{0, 1, 2}`. -/
def T6 : MWTab := ⟨[{0, 1}, {0, 2}, {0, 2}, {1, 2}]⟩
example : T6.Semistandard ∧ T6.ColCond := by native_decide
example : T6.psiTab bT = symProd [(0, 0, 2), (2, 0, -1), (3, 0, -1)] := by native_decide
example : T6.psiBlocks bT = symProd [(0, 0, 2), (2, 0, -1), (3, 0, -1)] := by native_decide

/-- Test vector 7: the tableau with columns `{0, 1, 3}`, `{1, 2, 3}`, `{1}`, `{1}`, `{3}`, with
two column lengths. -/
def T7 : MWTab := ⟨[{0, 1, 3}, {1, 2, 3}, {1}, {1}, {3}]⟩
example : T7.Semistandard ∧ T7.ColCond := by native_decide
example : T7.psiTab bT = symProd [(0, 0, 2), (1, 0, -1), (2, 0, -1)] := by native_decide
example : T7.psiBlocks bT = symProd [(0, 0, 2), (1, 0, -1), (2, 0, -1)] := by native_decide

/-- Test vector 8: the tableau with columns `{0, 1, 2}`, `{0, 1, 3}`, `{1}`, `{1}`, `{3}`. It
violates the column condition, since `{3}` is not contained in `{0, 1, 2}`. -/
def T8 : MWTab := ⟨[{0, 1, 2}, {0, 1, 3}, {1}, {1}, {3}]⟩
example : T8.Semistandard ∧ ¬ T8.ColCond := by native_decide
example : T8.psiTab bT =
    symProd [(0, 0, 2), (1, 0, -1), (2, 0, -1), (3, 2, 1), (4, 2, -1)] := by native_decide
example : T8.psiBlocks bT = symProd [(0, 0, 2), (1, 0, -1), (2, 0, -1)] := by native_decide

/-- Test vector 9: the tableau with columns `{0, 1}`, `{2, 3}`, which violates the column
condition. -/
def T9 : MWTab := ⟨[{0, 1}, {2, 3}]⟩
example : T9.Semistandard ∧ ¬ T9.ColCond := by native_decide
example : T9.psiTab bT =
    symProd [(0, 0, 1), (0, 1, 1), (1, 0, -1), (1, 1, -1)] := by native_decide
example : T9.psiBlocks bT = symProd [(0, 0, 1), (1, 0, -1)] := by native_decide

/-- Test vector 10: the tableau with columns `{0, 2}`, `{0}`, `{1}`, which violates the column
condition. -/
def T10 : MWTab := ⟨[{0, 2}, {0}, {1}]⟩
example : T10.Semistandard ∧ ¬ T10.ColCond := by native_decide
example : T10.psiTab bT = symProd [(0, 0, 1), (2, 0, -1)] := by native_decide
example : T10.psiBlocks bT = symProd [(0, 0, 1), (1, 0, -1)] := by native_decide

/-- Test vector 11: the tableau with columns `{0, 1}`, `{0, 2}`, `{1, 3}`, which violates the
column condition. -/
def T11 : MWTab := ⟨[{0, 1}, {0, 2}, {1, 3}]⟩
example : T11.Semistandard ∧ ¬ T11.ColCond := by native_decide
example : T11.psiTab bT = symProd [(0, 0, 3), (1, 0, -2), (2, 0, -1)] := by native_decide
example : T11.psiBlocks bT = symProd [(0, 0, 2), (1, 0, -1), (2, 0, -1)] := by native_decide

/-! ### The three steps of the proof of Lemma 13.1 on the test vectors

`boxProd` is the right side of the box identity (`MWPsiBox.lean`), `colProd` that of the column
identity (`MWPsiColumn.lean`), and `colsProd` the product over the columns of
`b(E, 0) / b(M, 0)`. On vectors 0–7 (column condition) the box and column identities hold; the
block product `colsProd = psiBlocks` needs no hypothesis and holds on all twelve. -/

/-- `Π_c Π_{r < |C_c|} b(p_s, 0) / b(p'_s, 0)`. -/
def boxProd (T : MWTab) : Multiplicative (Fin 6 × Fin 3 → ℤ) :=
  ∏ c ∈ Finset.range T.cols.length, ∏ r ∈ Finset.range (T.col c).card,
    bT (T.boxP r c) 0 / bT (T.boxP' r c) 0

/-- `Π_{r < |C_c|} b(p_s, 0) / b(p'_s, 0)` for the column `c`. -/
def colProd (T : MWTab) (c : ℕ) : Multiplicative (Fin 6 × Fin 3 → ℤ) :=
  ∏ r ∈ Finset.range (T.col c).card, bT (T.boxP r c) 0 / bT (T.boxP' r c) 0

/-- `Π_c b(E, 0) / b(M, 0)`. -/
def colsProd (T : MWTab) : Multiplicative (Fin 6 × Fin 3 → ℤ) :=
  ∏ c ∈ Finset.range T.cols.length, bT (T.colE c) 0 / bT (T.colM c) 0

/-- The box and column identities hold for the tableau `T`: `psiTab = boxProd` on `T`, and for
every column `c` of `T`, `colProd T c = b(E, 0) / b(M, 0)` with `E = colE c` and `M = colM c`. -/
def boxColOK (T : MWTab) : Prop :=
  T.psiTab bT = boxProd T ∧
    ∀ c ∈ Finset.range T.cols.length, colProd T c = bT (T.colE c) 0 / bT (T.colM c) 0

instance (T : MWTab) : Decidable (boxColOK T) := by unfold boxColOK; infer_instance

example : boxColOK T0 ∧ boxColOK T1 ∧ boxColOK T2 ∧ boxColOK T3 := by native_decide
example : boxColOK T4 ∧ boxColOK T5 ∧ boxColOK T6 ∧ boxColOK T7 := by native_decide
example : colsProd T0 = T0.psiBlocks bT ∧ colsProd T1 = T1.psiBlocks bT ∧
    colsProd T2 = T2.psiBlocks bT ∧ colsProd T3 = T3.psiBlocks bT ∧
    colsProd T4 = T4.psiBlocks bT ∧ colsProd T5 = T5.psiBlocks bT := by native_decide
example : colsProd T6 = T6.psiBlocks bT ∧ colsProd T7 = T7.psiBlocks bT ∧
    colsProd T8 = T8.psiBlocks bT ∧ colsProd T9 = T9.psiBlocks bT ∧
    colsProd T10 = T10.psiBlocks bT ∧ colsProd T11 = T11.psiBlocks bT := by native_decide

end MWTab.PsiTestVectors
