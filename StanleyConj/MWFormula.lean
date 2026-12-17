import StanleyConj.MWRuleSpec
import Mathlib.Data.List.GetD

/-!
# Formula (1.4) of Matveev–Wei as printed, and its pair form

Derives the pair form `matveev_wei_2301_06500v1_thm_1_4_pair_form` of the Macdonald coefficient
`⟨J_μ J_ν, J_λ⟩_{q,t}` from formula (1.4) of Matveev–Wei (their Theorem 1.4), the value of the
coefficient `ψ_Y`, and Macdonald's norm formula. The pair form is the hypothesis of `mw_rule`
(`StanleyConj/MWRule.lean`, `StanleyConj/MWRuleSpec.lean`). It is replaced here by three
hypotheses, each a statement of Matveev–Wei, of Macdonald's book, or of `mw_rule.tex`. All three
are proved (`matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff_holds`, `mwPsiBlocks_holds` in
`MacPieriHolds.lean`, and `MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds` in
`MacNormFormula.lean`):

* `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`: Matveev–Wei, arXiv:2301.06500v1, Theorem 1.4
  as printed (`mw_rule.tex`, Theorem 13.2), with the column condition in place of the hypothesis
  `K_{ν,λ-μ} = 1`.
* `MWPsiBlocks`: the coefficient `ψ_Y` of the monomial `x^Y` in `P_ν` is `psiBlocks macB`
  (`mw_rule.tex`, Lemma 13.1).
* `macdonald1995_vi_eq_6_19_norm_formula`: `⟨P_λ, P_λ⟩_{q,t} = c'_λ / c_λ` (Macdonald VI (6.19)).

The lemmas (L1) to (L6) below give the pair form from formula (1.4) (`mw_rule.tex`, proof of
Theorem 13.2, with Lemma 3.1(b), (c) and Lemma 7.2). The result is `mwPairForm_of_mwFormula`, and
`mw_rule_of_mwFormula` is `mw_rule` with the three hypotheses. No result of this file is left as
`sorry`, and `mw_rule_of_mwFormula` assumes exactly
`matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`, `MWPsiBlocks` and
`macdonald1995_vi_eq_6_19_norm_formula`.

**Sources.**
* K. Matveev and Y. Wei, *Factorization of certain Macdonald Littlewood–Richardson coefficients*,
  arXiv:2301.06500v1: Theorem 1.4 (formula (1.4)) and Proposition 1.3.
* `mw_rule.tex` (version of 5 December 2026), ours and unpublished: Theorem 13.2, Lemma 13.1,
  Lemma 3.1 (b), (c), Lemma 7.2.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (6.19), p. 339,
  VI (4.11), p. 323, VI (7.11′), (7.13′), p. 346.

Matveev–Wei write the product `P_λ P_μ = Σ_ν c^ν_{λμ} P_ν`, so their triple `(λ, μ; ν)` is
`(μ, ν; λ)` here, their tableau `T` is `Y`, their `a(j, k, m)` and `b(j, k, m)` are `u j k w` and
`v j k w`, their coefficient `c^ν_{λμ}(q,t)` is `macPCoeff macQ macT P (P μ * P ν) λ`, and they
number rows and columns from `1`. Their product is over `1 ≤ j < k ≤ n` with `λ_{n+1} = 0`. Here
every admissible triple has `k` an entry of `Y`, so `λ_k ≥ chi k > 0`, and the bound on `k` is
automatic. The printed proof of their Theorem 1.4 is incomplete (`matveev_wei_notes.md`, §10.10,
version of 7 December 2026): for blocks of the second and of the third kind it compares two
coefficients at one fixed `λ`, where the comparison can be `0 / 0` or have a factor `0`, and the
multiplicativity of `ψ` over blocks is not proved.

Rows and columns are numbered from `0`. `m r` is `μ.rowLen r`, `l r` is `lam.rowLen r`, and the
column of index `w` is `Y.col w`.

Two readings of the statement of Matveev–Wei:

* The coefficient of `P_λ` in a symmetric function `f` is `macPCoeff q t P f λ`, which is
  `⟨f, P_λ⟩_{q,t} / ⟨P_λ, P_λ⟩_{q,t}`, the pairing of `f` with the element
  `P_λ / ⟨P_λ, P_λ⟩_{q,t}` of the dual basis. For a family with `IsMacdonaldP` over `ℚ(q,t)` and
  `f = Σ_{κ ∈ s} a_κ P_κ` with `λ ∈ s`, it is `a_λ` (`SymFun.macPCoeff_eq_of_eq_sum`, proved
  here from the orthogonality of the `P_κ` and `macForm_anisotropic`). The norm formula
  VI (6.19) is not used for this.
* The coefficient `ψ_Y` of the monomial `x^Y` in `P_ν` is `psiCoeff`, the coefficient of
  `x_0^{chi 0} ⋯ x_{n-1}^{chi (n-1)}` in `P_ν(x_0, …, x_{n-1})` for `n = rows`. The project's
  `monCoeff` is not used, since it reads the coefficient of `x^μ` for a partition `μ`, and the
  exponents `(chi 0, chi 1, …)` need not decrease weakly.

At the end of the file, for the nine test vectors of `MWRule.lean`, the arguments of `macB` that
(L5) gives for `mwProd` are compared with the arguments of `macB` in `pairProd`, as multisets.
They agree in all nine cases. This is a check of the statement of (L6) on these cases. (L6) is
proved in general (`MWTab.mwProd_eq_pairProd`).
-/

open YoungDiagram SymFun StanleyDiagram

namespace MWTab

variable (Y : MWTab)

/-- The column of index `w`, numbered from `0`, as the set of its entries. It is `∅` when `w` is
at least the number of columns. -/
def col (w : ℕ) : Finset ℕ := Y.cols.getD w ∅

/-- The triple `(j, k, w)` is admissible (Matveev–Wei, Theorem 1.4): `j < k`, and the column of
index `w` contains `k` and does not contain `j`. -/
def Admissible (j k w : ℕ) : Prop := j < k ∧ k ∈ Y.col w ∧ j ∉ Y.col w

instance (j k w : ℕ) : Decidable (Y.Admissible j k w) := by
  unfold Admissible; infer_instance

/-- The admissible triples `(j, k, w)`, as a filter of `range rows × range rows × range n`, where
`n` is the number of columns. By `mem_admTriples` every admissible triple is in it. -/
def admTriples : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range Y.rows ×ˢ Finset.range Y.rows ×ˢ Finset.range Y.cols.length).filter
    fun τ => Y.Admissible τ.1 τ.2.1 τ.2.2

/-- `u j k w`: the number of columns to the left of the column of index `w` that contain `k` and
not `j`. It is `a(j, k, w)` of Matveev–Wei, Theorem 1.4. -/
def u (j k w : ℕ) : ℕ := ((Y.cols.take w).filter fun C => k ∈ C ∧ j ∉ C).length

/-- `v j k w`: the number of columns to the left of the column of index `w` that contain `j` and
not `k`. It is `b(j, k, w)` of Matveev–Wei, Theorem 1.4. -/
def v (j k w : ℕ) : ℕ := ((Y.cols.take w).filter fun C => j ∈ C ∧ k ∉ C).length

/-- A triple is in `admTriples` exactly when it is admissible: an entry `k` of a column is less
than `rows`, and a column that contains an entry has an index less than the number of
columns. -/
theorem mem_admTriples {τ : ℕ × ℕ × ℕ} : τ ∈ Y.admTriples ↔ Y.Admissible τ.1 τ.2.1 τ.2.2 := by
  obtain ⟨j, k, w⟩ := τ
  rw [admTriples, Finset.mem_filter]
  simp only [Admissible, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨hjk, hk, hj⟩
    have hw : w < Y.cols.length := by
      by_contra hw
      rw [col, List.getD_eq_default _ _ (not_lt.1 hw)] at hk
      exact Finset.notMem_empty k hk
    have hmem : Y.col w ∈ Y.cols := by
      rw [col, List.getD_eq_getElem _ _ hw]
      exact List.getElem_mem hw
    have hkr := Y.lt_rows_of_mem hmem hk
    exact ⟨⟨by omega, hkr, hw⟩, hjk, hk, hj⟩

/-- A column that contains an entry has an index less than the number of columns. -/
theorem lt_length_of_mem_col {x w : ℕ} (h : x ∈ Y.col w) : w < Y.cols.length := by
  by_contra hw
  rw [col, List.getD_eq_default _ _ (not_lt.1 hw)] at h
  exact Finset.notMem_empty x h

/-- A column that contains an entry is one of the columns of `Y`. -/
theorem col_mem_cols {x w : ℕ} (h : x ∈ Y.col w) : Y.col w ∈ Y.cols := by
  have hw := Y.lt_length_of_mem_col h
  rw [col, List.getD_eq_getElem _ _ hw]
  exact List.getElem_mem hw

/-- For a test `p` on columns with `p ∅ = false`, the number of columns among the first `w` that
pass `p` is the number of indices `i < w` whose column passes `p`. -/
theorem length_filter_take (p : Finset ℕ → Bool) (hp : p ∅ = false) (w : ℕ) :
    ((Y.cols.take w).filter p).length =
      ((Finset.range w).filter fun i => p (Y.col i) = true).card := by
  induction w with
  | zero => simp
  | succ w ih =>
    have hnot : w ∉ (Finset.range w).filter fun i => p (Y.col i) = true := by simp
    rw [List.take_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hw : w < Y.cols.length
    · have hcol : Y.col w = Y.cols[w] := List.getD_eq_getElem _ _ hw
      rw [List.getElem?_eq_getElem hw, Option.toList_some, ← hcol]
      by_cases hpw : p (Y.col w) = true
      · rw [if_pos hpw, Finset.card_insert_of_notMem hnot, List.filter_cons_of_pos hpw]
        rfl
      · rw [if_neg hpw, List.filter_cons_of_neg hpw]
        rfl
    · have hcol : Y.col w = ∅ := List.getD_eq_default _ _ (not_lt.1 hw)
      rw [List.getElem?_eq_none (not_lt.1 hw),
        if_neg (show ¬ (p (Y.col w) = true) by rw [hcol, hp]; decide)]
      rfl

/-- `u j k w` is the number of indices `i < w` whose column contains `k` and not `j`. -/
theorem u_eq_card (j k w : ℕ) :
    Y.u j k w = ((Finset.range w).filter fun i => k ∈ Y.col i ∧ j ∉ Y.col i).card := by
  rw [u, Y.length_filter_take (fun C => decide (k ∈ C ∧ j ∉ C)) (by simp) w]
  congr 1
  ext i
  simp

/-- `v j k w` is the number of indices `i < w` whose column contains `j` and not `k`. -/
theorem v_eq_card (j k w : ℕ) :
    Y.v j k w = ((Finset.range w).filter fun i => j ∈ Y.col i ∧ k ∉ Y.col i).card := by
  rw [v, Y.length_filter_take (fun C => decide (j ∈ C ∧ k ∉ C)) (by simp) w]
  congr 1
  ext i
  simp

/-- `N j k` is the number of indices of columns that contain `k` and not `j`. -/
theorem N_eq_card (j k : ℕ) :
    Y.N j k =
      ((Finset.range Y.cols.length).filter fun i => k ∈ Y.col i ∧ j ∉ Y.col i).card := by
  have h := Y.length_filter_take (fun C => decide (k ∈ C ∧ j ∉ C)) (by simp) Y.cols.length
  rw [List.take_of_length_le le_rfl] at h
  rw [N, h]
  congr 1
  ext i
  simp

/-- The sum of the entries of a column `C`, read row by row with `colEntry`, is the sum of the
elements of `C`. -/
theorem sum_colEntry (C : Finset ℕ) :
    ∑ r ∈ Finset.range C.card, colEntry C r = ∑ c ∈ C, c := by
  have h1 : ∀ l : List ℕ, ∑ r ∈ Finset.range l.length, l.getD r 0 = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
      simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
      exact add_comm _ _
  unfold colEntry
  rw [← Finset.length_sort (· ≤ ·) (s := C), h1, ← Multiset.sum_coe, Finset.sort_eq,
    Finset.sum_eq_multiset_sum, Multiset.map_id']

end MWTab

noncomputable section

namespace MWTab

variable (Y : MWTab)

/-- The exponents of the monomial `x^Y` in the variables `x_0, …, x_{n-1}`: the exponent of `x_i`
is `chi i`, the number of entries of `Y` equal to `i`. -/
def contentVec (n : ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => Y.chi i

/-- `ψ_Y`, the coefficient of the monomial `x^Y` in `P_ν` (Matveev–Wei, Theorem 1.4; Macdonald
VI (7.13′)): the coefficient of `x_0^{chi 0} ⋯ x_{n-1}^{chi (n-1)}` in `P_ν(x_0, …, x_{n-1})`,
the image of `P_ν` under `toPoly n`, with `n = rows`. Every entry of `Y` is less than `n`, and
setting the variables `x_i` with `i ≥ n` to `0` does not change the coefficient of a monomial in
`x_0, …, x_{n-1}`. -/
def psiCoeff {F : Type*} [Field F] (P : YoungDiagram → SymFun F) (ν : YoungDiagram) : F :=
  MvPolynomial.coeff (Y.contentVec Y.rows) (toPoly Y.rows (P ν))

end MWTab

/-- `X_r = q^{μ_r} t^{-r}` in `ℚ(q,t)`, for a row `r` numbered from `0`. Matveev–Wei number rows
from `1` and write `X_i = q^{λ_i} t^{1-i}`, where their `λ` is the partition `μ` here. -/
def mwX (μ : YoungDiagram) (r : ℕ) : QQt := macQ ^ μ.rowLen r * macT ^ (-(r : ℤ))

/-- The first fraction of Matveev–Wei (1.4) for rows `j`, `k` and integers `u`, `v`:
`(X_k - q^{v-u-1} t X_j) / (X_k - q^{v-u} X_j)`. -/
def mwFrac1 (μ : YoungDiagram) (j k : ℕ) (u v : ℤ) : QQt :=
  (mwX μ k - macQ ^ (v - u - 1) * macT * mwX μ j) / (mwX μ k - macQ ^ (v - u) * mwX μ j)

/-- The second fraction of Matveev–Wei (1.4) for rows `j`, `k` and an integer `u`:
`(X_k - q^{-u} t^{-1} X_j) / (X_k - q^{-u-1} X_j)`. -/
def mwFrac2 (μ : YoungDiagram) (j k : ℕ) (u : ℤ) : QQt :=
  (mwX μ k - macQ ^ (-u) * macT⁻¹ * mwX μ j) / (mwX μ k - macQ ^ (-u - 1) * mwX μ j)

/-- For every partition `μ` and row `r`, `X_r = q^{μ_r} t^{-r}` is nonzero in `ℚ(q,t)`. -/
theorem mwX_ne_zero (μ : YoungDiagram) (r : ℕ) : mwX μ r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (zpow_ne_zero _ macT_ne_zero)

/-- `X_j = X_k · q^{μ_j - μ_k} t^{k-j}`, with integer exponents. -/
theorem mwX_eq_mul (μ : YoungDiagram) (j k : ℕ) :
    mwX μ j = mwX μ k * (macQ ^ ((μ.rowLen j : ℤ) - μ.rowLen k) * macT ^ ((k : ℤ) - j)) := by
  unfold mwX
  rw [← zpow_natCast macQ (μ.rowLen j), ← zpow_natCast macQ (μ.rowLen k), mul_mul_mul_comm,
    ← zpow_add₀ macQ_ne_zero, ← zpow_add₀ macT_ne_zero]
  congr 2 <;> ring

/-- For `X ≠ 0`: `(X - a X r) / (X - b X r) = (1 - a r) / (1 - b r)`. -/
theorem div_sub_mul_eq_div_sub_mul {X a b r : QQt} (hX : X ≠ 0) :
    (X - a * (X * r)) / (X - b * (X * r)) = (1 - a * r) / (1 - b * r) := by
  rw [show X - a * (X * r) = X * (1 - a * r) by ring,
    show X - b * (X * r) = X * (1 - b * r) by ring, mul_div_mul_left _ _ hX]

/-- The product of Matveev–Wei (1.4): over the admissible triples `(j, k, w)`, the first fraction
`mwFrac1` with `u = u j k w`, `v = v j k w` times the second fraction `mwFrac2` with
`u = u j k w`. No denominator is `0`: `X_k - q^a X_j = X_k (1 - q^{a + μ_j - μ_k} t^{k-j})` with
`k - j ≥ 1`, and `1 - q^A t^n ≠ 0` for `n ≥ 1` (`one_sub_macQ_zpow_mul_macT_pow_ne_zero`). -/
def MWTab.mwProd (Y : MWTab) (μ : YoungDiagram) : QQt :=
  ∏ τ ∈ Y.admTriples,
    mwFrac1 μ τ.1 τ.2.1 (Y.u τ.1 τ.2.1 τ.2.2) (Y.v τ.1 τ.2.1 τ.2.2) *
      mwFrac2 μ τ.1 τ.2.1 (Y.u τ.1 τ.2.1 τ.2.2)

namespace SymFun

variable {F : Type*} [Field F]

/-- The coefficient of `P_λ` in `f`, read with the dual basis:
`⟨f, P_λ⟩_{q,t} / ⟨P_λ, P_λ⟩_{q,t}`. For a family with `IsMacdonaldP` over `ℚ(q,t)`, and `f` a
finite combination of the `P_κ` in which `P_λ` occurs, it is the coefficient of `P_λ` in that
combination (`macPCoeff_eq_of_eq_sum`). The definition does not use Macdonald's norm formula
VI (6.19). -/
def macPCoeff (q t : F) (P : YoungDiagram → SymFun F) (f : SymFun F) (lam : YoungDiagram) : F :=
  macForm q t f (P lam) / macForm q t (P lam) (P lam)

/-- For a family `P` with `IsMacdonaldP` over `ℚ(q,t)` and `f = Σ_{κ ∈ s} a_κ P_κ` with `λ ∈ s`,
`macPCoeff macQ macT P f λ = a_λ`. The proof uses the orthogonality of the `P_κ` and
`⟨P_λ, P_λ⟩_{q,t} ≠ 0` (`macForm_anisotropic`, and `P_λ ≠ 0` because its coefficient of `m_λ` is
`1`). -/
theorem macPCoeff_eq_of_eq_sum {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {f : SymFun QQt} {s : Finset YoungDiagram} {a : YoungDiagram → QQt}
    (hf : f = ∑ κ ∈ s, a κ • P κ) {lam : YoungDiagram} (hlam : lam ∈ s) :
    macPCoeff macQ macT P f lam = a lam := by
  classical
  have hsum : ∀ t : Finset YoungDiagram,
      diagForm (macWeight macQ macT) (P lam) (∑ κ ∈ t, a κ • P κ) =
        ∑ κ ∈ t, a κ * diagForm (macWeight macQ macT) (P lam) (P κ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, diagForm_zero_right]
    | @insert κ t hκ ih =>
      rw [Finset.sum_insert hκ, Finset.sum_insert hκ, diagForm_add_right, diagForm_smul_right,
        ih]
  have hnorm : macForm macQ macT (P lam) (P lam) ≠ 0 := by
    intro h0
    have h1 := hP.monic lam
    rw [macForm_anisotropic (P lam) h0] at h1
    simp [monCoeff] at h1
  subst hf
  unfold macPCoeff
  rw [show macForm macQ macT (∑ κ ∈ s, a κ • P κ) (P lam) =
      diagForm (macWeight macQ macT) (P lam) (∑ κ ∈ s, a κ • P κ) from diagForm_comm _ _ _,
    hsum, Finset.sum_eq_single_of_mem lam hlam]
  · exact mul_div_cancel_right₀ _ hnorm
  · intro κ _ hκ
    have h0 : macForm macQ macT (P lam) (P κ) = 0 := hP.orthogonal lam κ (Ne.symm hκ)
    rw [macForm] at h0
    rw [h0, mul_zero]

end SymFun

/-! ## The three hypotheses -/

/-- **Matveev–Wei, arXiv:2301.06500v1, Theorem 1.4** (`mw_rule.tex`, Theorem 13.2). Let the columns
of `Y` be those of a semistandard tableau of shape `ν` (`hnu`) and content `λ - μ` (`hlam`) that
satisfy the column condition. Then the coefficient of `P_λ` in `P_μ P_ν` (`macPCoeff`) is `ψ_Y`
times the product over the admissible triples `(j, k, w)` of
`(X_k - q^{v-u-1} t X_j) / (X_k - q^{v-u} X_j) · (X_k - q^{-u} t^{-1} X_j) / (X_k - q^{-u-1} X_j)`,
with `u = u j k w`, `v = v j k w`, `X_r = q^{μ_r} t^{-r}` (`mwProd`). Here `ψ_Y` is the coefficient
of the monomial `x^Y` in `P_ν` (`psiCoeff`).
Differences from the printed theorem: the hypothesis `K_{ν,λ-μ} = 1` is replaced by the column
condition `ColCond`, which gives the uniqueness of the tableau by their Proposition 1.3. Their `ψ_T`
is the ψ-weight of the tableau (`MWTab.psiTab`). It equals `psiCoeff` by Macdonald VI (7.13′) when
the tableau is unique, which is not proved in this library. Empty columns are allowed.
Proof: `matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff_holds` (`MacPieriHolds.lean`). -/
def matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ (Y : MWTab) (μ ν lam : YoungDiagram), Y.Semistandard → Y.ColCond →
    (∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) →
    (∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) →
    macPCoeff macQ macT P (P μ * P ν) lam = Y.psiCoeff P ν * Y.mwProd μ

/-- **The value of `ψ_Y`** (mw_rule.tex, Lemma 13.1). For the columns of a semistandard tableau of
shape `ν` that satisfy the column condition, the coefficient `ψ_Y` of the monomial `x^Y` in
`P_ν` (`psiCoeff`) is `Π_L Π_{a < m_L} b(a, 0)^{s_{L,a} - 1}` with `b = macB` (`psiBlocks`). Here
`L` runs over the column lengths that occur, `m_L` is the number of columns with `L` entries, and
`s_{L,a}` is the number of classes of these columns with more than `a` columns. The coefficient
`psiCoeff` equals the ψ-weight of the tableau (`MWTab.psiTab`) when the tableau is the only one
of its shape and content by Macdonald VI (7.13′), and this equality is not proved in this
library.

This is a `Prop`. It is proved as `mwPsiBlocks_holds` (`MacPieriHolds.lean`), from the two Pieri
formulas (`mwPsiBlocks_of_pieri`, `MWPsiLimit.lean`). The proof of Lemma 13.1 in mw_rule.tex
uses Macdonald VI (7.13′), (7.11′) and (6.24)(ii), and Propositions 1.3 and 1.6 of Matveev–Wei. -/
def MWPsiBlocks : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ (Y : MWTab) (ν : YoungDiagram), Y.Semistandard → Y.ColCond →
    (∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) →
    Y.psiCoeff P ν = Y.psiBlocks macB

/-- **Macdonald's norm formula**, VI (6.19): `b_λ(q,t) = Π_{s ∈ λ} (1 - q^{a(s)} t^{l(s)+1}) /
(1 - q^{a(s)+1} t^{l(s)})`, where `b_λ(q,t) = ⟨P_λ, P_λ⟩_{q,t}^{-1}` by VI (4.11). Stated here as
`⟨P_λ, P_λ⟩_{q,t} = c'_λ / c_λ`, with `c'_λ` the product of the upper hooks of `λ` and
`c_λ = macC macQ macT λ` the product of the lower hooks.

This is a `Prop`. It is proved as `MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds` (`MacNormFormula.lean`).
With the definition of `macPair` by the scalar product, it gives
`macPair macQ macT P μ ν λ = c_μ c_ν c'_λ · macPCoeff macQ macT P (P μ * P ν) λ`, which is used in
the proof of `mwPairForm_of_mwFormula`. -/
def macdonald1995_vi_eq_6_19_norm_formula : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ lam : YoungDiagram,
    macForm macQ macT (P lam) (P lam) =
      (∏ c ∈ lam.cells, macUpper macQ macT lam c) / macC macQ macT lam

/-! ## (L1) to (L3): the columns of a semistandard tableau -/

/-- **(L1)** In a semistandard tableau, for columns `w < w'`, the column `w'` has at most as many
entries as the column `w`, and for every row `r` of the column `w'` the entry of the column `w`
in row `r` is at most the entry of the column `w'` in row `r`. From `Semistandard`, a
`List.Chain'` of a transitive relation. -/
theorem MWTab.Semistandard.col_le {Y : MWTab} (hss : Y.Semistandard) {w w' : ℕ} (hw : w < w') :
    (Y.col w').card ≤ (Y.col w).card ∧
      ∀ r < (Y.col w').card, MWTab.colEntry (Y.col w) r ≤ MWTab.colEntry (Y.col w') r := by
  by_cases hw' : w' < Y.cols.length
  · have hw0 : w < Y.cols.length := lt_trans hw hw'
    haveI : IsTrans (Finset ℕ) (fun C D => D.card ≤ C.card ∧
        ∀ r < D.card, MWTab.colEntry C r ≤ MWTab.colEntry D r) :=
      ⟨fun _ _ _ hab hbc => ⟨hbc.1.trans hab.1,
        fun r hr => (hab.2 r (lt_of_lt_of_le hr hbc.1)).trans (hbc.2 r hr)⟩⟩
    have hpw := List.pairwise_iff_getElem.1 (List.isChain_iff_pairwise.1 hss) w w' hw0 hw' hw
    simp only [MWTab.col]
    rw [List.getD_eq_getElem _ _ hw0, List.getD_eq_getElem _ _ hw']
    exact hpw
  · have h0 : Y.col w' = ∅ := List.getD_eq_default _ _ (not_lt.1 hw')
    rw [h0]
    simp

/-- **(L2)** mw_rule.tex, Lemma 3.1(b). In a semistandard tableau, let `w < w'`, let `x` be an
entry of the column `w` and `y` not, and let the column `w'` be the column `w` with `x` replaced
by `y`. Then `x < y`. By (L1) the sum of the entries of the column `w'` is at least that of the
column `w`, and the difference of the two sums is `y - x`. -/
theorem MWTab.Semistandard.lt_of_col_eq_insert_erase {Y : MWTab} (hss : Y.Semistandard)
    {w w' x y : ℕ} (hw : w < w') (hx : x ∈ Y.col w) (hy : y ∉ Y.col w)
    (h : Y.col w' = insert y ((Y.col w).erase x)) : x < y := by
  have hy' : y ∉ (Y.col w).erase x := fun h' => hy (Finset.mem_of_mem_erase h')
  have hcard : (Y.col w').card = (Y.col w).card := by
    rw [h, Finset.card_insert_of_notMem hy', Finset.card_erase_of_mem hx]
    have := Finset.card_pos.2 ⟨x, hx⟩
    omega
  have hle := (hss.col_le hw).2
  have hsum : ∑ r ∈ Finset.range (Y.col w).card, MWTab.colEntry (Y.col w) r ≤
      ∑ r ∈ Finset.range (Y.col w').card, MWTab.colEntry (Y.col w') r := by
    rw [hcard]
    exact Finset.sum_le_sum fun r hr => hle r (by rw [hcard]; exact Finset.mem_range.1 hr)
  rw [MWTab.sum_colEntry, MWTab.sum_colEntry, h, Finset.sum_insert hy',
    ← Finset.add_sum_erase _ _ hx] at hsum
  have hne : x ≠ y := fun hxy => hy (hxy ▸ hx)
  omega

/-- **(L3)** mw_rule.tex, Lemma 3.1(c). Let `(j, k, w)` be admissible, so that `j < k` and the
column `w` contains `k` and not `j`. Every column `w'` that contains `j` and not `k` is to the
left of the column `w`. Otherwise `w < w'`, by the column condition the column `w'` is the column
`w` with `k` replaced by `j` (`eq_insert_erase_of_colCond`), and (L2) gives `k < j`. -/
theorem MWTab.lt_of_admissible {Y : MWTab} (hss : Y.Semistandard) (hC : Y.ColCond)
    {j k w w' : ℕ} (h : Y.Admissible j k w) (hj : j ∈ Y.col w') (hk : k ∉ Y.col w') :
    w' < w := by
  obtain ⟨hjk, hkw, hjw⟩ := h
  by_contra hlt
  rw [not_lt] at hlt
  have hne : w ≠ w' := fun he => hjw (by rw [he]; exact hj)
  have hww' : w < w' := lt_of_le_of_ne hlt hne
  have hD := Y.eq_insert_erase_of_colCond hC (Y.col_mem_cols hkw) (Y.col_mem_cols hj) hkw hjw
    hj hk
  have := hss.lt_of_col_eq_insert_erase hww' hkw hjw hD
  omega

/-! ## (L4): the numbers `u` and `v` -/

/-- **(L4)**, first part. For an admissible `(j, k, w)`, `v j k w = N k j`: by (L3) every column
that contains `j` and not `k` is to the left of the column `w`. -/
theorem MWTab.v_eq_N {Y : MWTab} (hss : Y.Semistandard) (hC : Y.ColCond) {j k w : ℕ}
    (h : Y.Admissible j k w) : Y.v j k w = Y.N k j := by
  have hw : w < Y.cols.length := Y.lt_length_of_mem_col h.2.1
  rw [Y.v_eq_card, Y.N_eq_card k j]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hji, hki⟩
    exact ⟨lt_trans hi hw, hji, hki⟩
  · rintro ⟨_, hji, hki⟩
    exact ⟨Y.lt_of_admissible hss hC h hji hki, hji, hki⟩

/-- **(L4)**, second part. The map `w ↦ u j k w` is a bijection from the set of indices of the
columns that contain `k` and not `j` to `{0, …, N j k - 1}`. -/
theorem MWTab.u_bijOn (Y : MWTab) (j k : ℕ) :
    Set.BijOn (Y.u j k) {w | k ∈ Y.col w ∧ j ∉ Y.col w} (Set.Iio (Y.N j k)) := by
  have hlt : ∀ w₁ w₂, k ∈ Y.col w₁ ∧ j ∉ Y.col w₁ → w₁ < w₂ → Y.u j k w₁ < Y.u j k w₂ := by
    intro w₁ w₂ h1 h12
    rw [Y.u_eq_card, Y.u_eq_card]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset
      (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h12.le))]
    exact ⟨w₁, Finset.mem_filter.2 ⟨Finset.mem_range.2 h12, h1⟩,
      fun h => lt_irrefl w₁ (Finset.mem_range.1 (Finset.mem_filter.1 h).1)⟩
  have huN : Y.u j k Y.cols.length = Y.N j k := by rw [Y.u_eq_card, Y.N_eq_card]
  have hmaps : ∀ w, k ∈ Y.col w ∧ j ∉ Y.col w → Y.u j k w < Y.N j k := by
    intro w hw
    have := hlt w Y.cols.length hw (Y.lt_length_of_mem_col hw.1)
    rwa [huN] at this
  have hinj : Set.InjOn (Y.u j k) {w | k ∈ Y.col w ∧ j ∉ Y.col w} := by
    intro w₁ h1 w₂ h2 he
    rcases lt_trichotomy w₁ w₂ with h | h | h
    · exact absurd he (hlt w₁ w₂ h1 h).ne
    · exact h
    · exact absurd he (hlt w₂ w₁ h2 h).ne'
  refine ⟨fun w hw => hmaps w hw, hinj, fun n hn => ?_⟩
  have hsS : (((Finset.range Y.cols.length).filter fun w => k ∈ Y.col w ∧ j ∉ Y.col w :
      Finset ℕ) : Set ℕ) ⊆ {w | k ∈ Y.col w ∧ j ∉ Y.col w} :=
    fun w hw => (Finset.mem_filter.1 hw).2
  have hsub : ((Finset.range Y.cols.length).filter fun w => k ∈ Y.col w ∧ j ∉ Y.col w).image
      (Y.u j k) ⊆ Finset.range (Y.N j k) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2 (hmaps w (Finset.mem_filter.1 hw).2)
  have hcard : (Finset.range (Y.N j k)).card ≤
      (((Finset.range Y.cols.length).filter fun w => k ∈ Y.col w ∧ j ∉ Y.col w).image
        (Y.u j k)).card :=
    le_of_eq (by rw [Finset.card_range, Finset.card_image_of_injOn (hinj.mono hsS),
      Y.N_eq_card])
  have hn' : n ∈ ((Finset.range Y.cols.length).filter fun w => k ∈ Y.col w ∧ j ∉ Y.col w).image
      (Y.u j k) := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    exact Finset.mem_range.2 hn
  obtain ⟨w, hw, hwn⟩ := Finset.mem_image.1 hn'
  exact ⟨w, (Finset.mem_filter.1 hw).2, hwn⟩

/-! ## (L5): the two fractions as values of `macB` -/

/-- **(L5)**, first fraction. For `j < k`, the first fraction of (1.4) is
`b(μ_j - μ_k + v - u - 1, k - j)` (`macB`), since `X_j / X_k = q^{μ_j - μ_k} t^{k-j}`. -/
theorem mwFrac1_eq_macB (μ : YoungDiagram) {j k : ℕ} (hjk : j < k) (u v : ℤ) :
    mwFrac1 μ j k u v = macB ((μ.rowLen j : ℤ) - μ.rowLen k + v - u - 1) (k - j) := by
  have hK : ((k - j : ℕ) : ℤ) = (k : ℤ) - j := by omega
  unfold mwFrac1 macB
  rw [mwX_eq_mul μ j k, div_sub_mul_eq_div_sub_mul (mwX_ne_zero μ k)]
  congr 2
  · rw [show (μ.rowLen j : ℤ) - μ.rowLen k + v - u - 1 =
        (v - u - 1) + ((μ.rowLen j : ℤ) - μ.rowLen k) by ring,
      zpow_add₀ macQ_ne_zero, ← zpow_natCast macT (k - j + 1), Nat.cast_add, Nat.cast_one, hK,
      zpow_add_one₀ macT_ne_zero]
    ring
  · rw [show (μ.rowLen j : ℤ) - μ.rowLen k + v - u - 1 + 1 =
        (v - u) + ((μ.rowLen j : ℤ) - μ.rowLen k) by ring,
      zpow_add₀ macQ_ne_zero, ← zpow_natCast macT (k - j), hK]
    ring

/-- **(L5)**, second fraction. For `j < k`, the second fraction of (1.4) is
`b(μ_j - μ_k - u - 1, k - j - 1)⁻¹`. At the argument `(-1, 0)` both sides are `0`: the numerator
of the fraction is `0`, and `macB (-1) 0 = 0` by the convention `x / 0 = 0`, so its inverse is
`0`. This agrees with the convention `b(-1, 0)^{-1} = 0` of mw_rule.tex, §2.1. -/
theorem mwFrac2_eq_inv_macB (μ : YoungDiagram) {j k : ℕ} (hjk : j < k) (u : ℤ) :
    mwFrac2 μ j k u = (macB ((μ.rowLen j : ℤ) - μ.rowLen k - u - 1) (k - j - 1))⁻¹ := by
  have hK1 : ((k - j - 1 : ℕ) : ℤ) = (k : ℤ) - j - 1 := by omega
  have hK2 : ((k - j - 1 + 1 : ℕ) : ℤ) = (k : ℤ) - j := by omega
  unfold mwFrac2 macB
  rw [mwX_eq_mul μ j k, div_sub_mul_eq_div_sub_mul (mwX_ne_zero μ k), inv_div]
  congr 2
  · rw [show (μ.rowLen j : ℤ) - μ.rowLen k - u - 1 + 1 =
        -u + ((μ.rowLen j : ℤ) - μ.rowLen k) by ring,
      zpow_add₀ macQ_ne_zero, ← zpow_natCast macT (k - j - 1), hK1, zpow_sub_one₀ macT_ne_zero]
    ring
  · rw [show (μ.rowLen j : ℤ) - μ.rowLen k - u - 1 =
        (-u - 1) + ((μ.rowLen j : ℤ) - μ.rowLen k) by ring,
      zpow_add₀ macQ_ne_zero, ← zpow_natCast macT (k - j - 1 + 1), hK2]
    ring

/-- The product over the admissible triples, as a product over `k`, then `j < k`, then the
indices `w` of the columns that contain `k` and not `j`. -/
theorem MWTab.prod_admTriples {M : Type*} [CommMonoid M] (Y : MWTab) (g : ℕ → ℕ → ℕ → M) :
    ∏ τ ∈ Y.admTriples, g τ.1 τ.2.1 τ.2.2 =
      ∏ k ∈ Finset.range Y.rows, ∏ j ∈ Finset.range k,
        ∏ w ∈ (Finset.range Y.cols.length).filter (fun w => k ∈ Y.col w ∧ j ∉ Y.col w),
          g j k w := by
  rw [MWTab.admTriples, Finset.prod_filter]
  simp only [Finset.prod_product]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← Finset.prod_subset (Finset.range_subset_range.2 hk.le)]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun w _ => ?_
    by_cases hp : k ∈ Y.col w ∧ j ∉ Y.col w
    · rw [if_pos (show Y.Admissible j k w from ⟨hj, hp⟩), if_pos hp]
    · rw [if_neg (show ¬ Y.Admissible j k w from fun h => hp ⟨h.2.1, h.2.2⟩), if_neg hp]
  · intro j _ hj
    rw [Finset.mem_range, not_lt] at hj
    exact Finset.prod_eq_one fun w _ => if_neg fun h => absurd h.1 (by omega)

/-- By (L4), the product over the columns `w` that contain `k` and not `j` of `f (u j k w)` is
the product of `f x` over `x < N j k`. -/
theorem MWTab.prod_filter_u {M : Type*} [CommMonoid M] (Y : MWTab) (j k : ℕ) (f : ℕ → M) :
    ∏ w ∈ (Finset.range Y.cols.length).filter (fun w => k ∈ Y.col w ∧ j ∉ Y.col w),
      f (Y.u j k w) = ∏ x ∈ Finset.range (Y.N j k), f x := by
  have hb := Y.u_bijOn j k
  have hS : (((Finset.range Y.cols.length).filter fun w => k ∈ Y.col w ∧ j ∉ Y.col w :
      Finset ℕ) : Set ℕ) = {w | k ∈ Y.col w ∧ j ∉ Y.col w} := by
    ext w
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨Y.lt_length_of_mem_col h.1, h⟩⟩
  rw [← hS, ← Finset.coe_range] at hb
  exact Finset.prod_nbij (Y.u j k) (fun a ha => hb.mapsTo ha) hb.injOn hb.surjOn
    (fun a _ => rfl)

/-! ## (L6): the pair form -/

/-- **(L6)** mw_rule.tex, proof of Theorem 13.2 (with Lemma 3.1(c) and Lemma 7.2), rows from `0`:
`mwProd Y μ = pairProd μ lam macB`. By (L4)
and (L5), with `μ_j - μ_k + N k j = λ_j - λ_k + N j k` (`chi_add_N` and `hlam`), and the
reindexing `x = N j k - 1 - u` in the first fractions and `x = u` in the second fractions. The
row gaps are not needed: by (L5) the factors agree also at the argument `(-1, 0)`, where both
are `0`. -/
theorem MWTab.mwProd_eq_pairProd {Y : MWTab} (hss : Y.Semistandard) (hC : Y.ColCond)
    (μ lam : YoungDiagram) (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) :
    Y.mwProd μ = Y.pairProd μ lam macB := by
  unfold MWTab.mwProd MWTab.pairProd
  refine (Y.prod_admTriples (fun j k w =>
    mwFrac1 μ j k (Y.u j k w) (Y.v j k w) * mwFrac2 μ j k (Y.u j k w))).trans ?_
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have e1 : ∀ w ∈ (Finset.range Y.cols.length).filter (fun w => k ∈ Y.col w ∧ j ∉ Y.col w),
      mwFrac1 μ j k (Y.u j k w) (Y.v j k w) * mwFrac2 μ j k (Y.u j k w) =
        macB ((μ.rowLen j : ℤ) - μ.rowLen k + Y.N k j - (Y.u j k w : ℤ) - 1) (k - j) *
          (macB ((μ.rowLen j : ℤ) - μ.rowLen k - (Y.u j k w : ℤ) - 1) (k - j - 1))⁻¹ := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [mwFrac1_eq_macB μ hj, mwFrac2_eq_inv_macB μ hj, Y.v_eq_N hss hC ⟨hj, hw.2.1, hw.2.2⟩]
  rw [Finset.prod_congr rfl e1, Y.prod_filter_u j k (fun y : ℕ =>
      macB ((μ.rowLen j : ℤ) - μ.rowLen k + Y.N k j - (y : ℤ) - 1) (k - j) *
        (macB ((μ.rowLen j : ℤ) - μ.rowLen k - (y : ℤ) - 1) (k - j - 1))⁻¹),
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  congr 1
  · refine (Finset.prod_range_reflect (fun y : ℕ =>
      macB ((μ.rowLen j : ℤ) - μ.rowLen k + Y.N k j - (y : ℤ) - 1) (k - j)) _).symm.trans ?_
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    have h1 := Y.chi_add_N j k
    have h2 := hlam j
    have h3 := hlam k
    show macB _ (k - j) = macB _ (k - j)
    congr 1
    omega
  · congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    show macB _ (k - j - 1) = macB _ (k - j - 1)
    congr 1
    ring

/-! ## The result -/

/-- **`matveev_wei_2301_06500v1_thm_1_4_pair_form` from the three hypotheses.** For a triple as in `matveev_wei_2301_06500v1_thm_1_4_pair_form`:
`macPair = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_{q,t}` (bilinearity, `macForm_smul_left`,
`macForm_smul_right`), `⟨P_μ P_ν, P_λ⟩_{q,t} = macPCoeff · ⟨P_λ, P_λ⟩_{q,t}` and
`c_λ ⟨P_λ, P_λ⟩_{q,t} = c'_λ` (`macdonald1995_vi_eq_6_19_norm_formula`, with `c_λ ≠ 0` and `c'_λ ≠ 0`),
`macPCoeff = ψ_Y · mwProd Y μ` (`matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`), `ψ_Y = psiBlocks macB` (`MWPsiBlocks`), and
`mwProd Y μ = pairProd μ lam macB` (L6). The row gaps of `matveev_wei_2301_06500v1_thm_1_4_pair_form` are not used. -/
theorem mwPairForm_of_mwFormula (hMW : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff) (hψ : MWPsiBlocks) (hN : macdonald1995_vi_eq_6_19_norm_formula) :
    matveev_wei_2301_06500v1_thm_1_4_pair_form := by
  intro P hP Y μ ν lam hss hC hlam hnu _
  have hF := hMW P hP Y μ ν lam hss hC hlam hnu
  rw [hψ P hP Y ν hss hC hnu, Y.mwProd_eq_pairProd hss hC μ lam hlam] at hF
  have hc : macC macQ macT lam ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ =>
      one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero _))
  have hc' : ∏ c ∈ lam.cells, macUpper macQ macT lam c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ =>
      one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))
  have hNl := hN P hP lam
  have hnorm : macForm macQ macT (P lam) (P lam) ≠ 0 := by
    rw [hNl]
    exact div_ne_zero hc' hc
  have hform : macForm macQ macT (P μ * P ν) (P lam) =
      macPCoeff macQ macT P (P μ * P ν) lam * macForm macQ macT (P lam) (P lam) := by
    unfold macPCoeff
    rw [div_mul_cancel₀ _ hnorm]
  have hpair : macPair macQ macT P μ ν lam = macC macQ macT μ * macC macQ macT ν *
      macC macQ macT lam * macForm macQ macT (P μ * P ν) (P lam) := by
    unfold macPair macJ
    rw [smul_mul_smul_comm, macForm_smul_left, macForm_smul_right]
    ring
  rw [hpair, hform, hF, hNl]
  field_simp

/-- **The rule for the Macdonald coefficient, from the literature** (`mw_rule` with the hypotheses
`matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff`, `MWPsiBlocks`, `macdonald1995_vi_eq_6_19_norm_formula` in place of `matveev_wei_2301_06500v1_thm_1_4_pair_form`). Let `P` be a family with
`IsMacdonaldP`. For the columns of a semistandard tableau of shape `ν` (`hnu`) and content
`λ - μ` (`hlam`) that satisfy the column condition and the row gaps
`μ_j - μ_{j+1} ≥ N j (j+1)`, the diagram `D` of the rule has weight `0` and
`⟨J_μ J_ν, J_λ⟩_{q,t} = [D]` with Macdonald hooks. -/
theorem mw_rule_of_mwFormula (hMW : matveev_wei_2301_06500v1_thm_1_4_psi_monomial_coeff) (hψ : MWPsiBlocks) (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) :=
  mw_rule (mwPairForm_of_mwFormula hMW hψ hN) P hP Y hss hC μ ν lam hlam hnu hgap

end

/-! ## The arguments of `macB` on the test vectors

For each of the nine test vectors of `MWRule.lean`, `mwArgs` lists, over the admissible triples,
the arguments `(μ_j - μ_k + v - u - 1, k - j)` of the first fractions and
`(μ_j - μ_k - u - 1, k - j - 1)` of the inverted second fractions given by (L5). `pairArgs` lists
the arguments `(λ_j - λ_k + x, k - j)` of the numerators and `(μ_j - μ_k - 1 - x, k - j - 1)` of
the denominators of `pairProd`, over `j < k` and `x < N j k`. The two pairs of multisets are
equal in all nine cases, so (L6) holds in these cases (it is proved in general). The last example
shows
that the comparison can fail: with `λ` of case 2 in place of `λ` of case 1 the multisets
differ. -/

namespace MWTab.TestVectors

/-- The arguments of `macB` in the first fractions of `mwProd`, and of the `macB` whose inverses
are the second fractions, by (L5). -/
def mwArgs (Y : MWTab) (μ : YoungDiagram) : Multiset (ℤ × ℕ) × Multiset (ℤ × ℕ) :=
  (Y.admTriples.val.map fun τ =>
      ((μ.rowLen τ.1 : ℤ) - μ.rowLen τ.2.1 + Y.v τ.1 τ.2.1 τ.2.2 - Y.u τ.1 τ.2.1 τ.2.2 - 1,
        τ.2.1 - τ.1),
    Y.admTriples.val.map fun τ =>
      ((μ.rowLen τ.1 : ℤ) - μ.rowLen τ.2.1 - Y.u τ.1 τ.2.1 τ.2.2 - 1, τ.2.1 - τ.1 - 1))

/-- The triples `(j, k, x)` with `j < k < rows` and `x < N j k`, which index the factors of
`pairProd`. -/
def pairTriples (Y : MWTab) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range Y.rows ×ˢ Finset.range Y.rows ×ˢ Finset.range Y.cols.length).filter
    fun τ => τ.1 < τ.2.1 ∧ τ.2.2 < Y.N τ.1 τ.2.1

/-- The arguments of `macB` in the numerators and in the denominators of `pairProd μ lam`. -/
def pairArgs (Y : MWTab) (μ lam : YoungDiagram) : Multiset (ℤ × ℕ) × Multiset (ℤ × ℕ) :=
  ((pairTriples Y).val.map fun τ =>
      ((lam.rowLen τ.1 : ℤ) - lam.rowLen τ.2.1 + τ.2.2, τ.2.1 - τ.1),
    (pairTriples Y).val.map fun τ =>
      ((μ.rowLen τ.1 : ℤ) - μ.rowLen τ.2.1 - 1 - τ.2.2, τ.2.1 - τ.1 - 1))

example : mwArgs Y0 mu0 = pairArgs Y0 mu0 lam0 := by native_decide
example : mwArgs Y0e mu0 = pairArgs Y0e mu0 lam0 := by native_decide
example : mwArgs Y1 mu1 = pairArgs Y1 mu1 lam1 := by native_decide
example : mwArgs Y2 mu2 = pairArgs Y2 mu2 lam2 := by native_decide
example : mwArgs Y3 mu3 = pairArgs Y3 mu3 lam3 := by native_decide
example : mwArgs Y4 mu4 = pairArgs Y4 mu4 lam4 := by native_decide
example : mwArgs Y5 mu5 = pairArgs Y5 mu5 lam5 := by native_decide
example : mwArgs Y6 mu6 = pairArgs Y6 mu6 lam6 := by native_decide
example : mwArgs Y7 mu7 = pairArgs Y7 mu7 lam7 := by native_decide
example : mwArgs Y8 mu8 = pairArgs Y8 mu8 lam8 := by native_decide

example : mwArgs Y1 mu1 ≠ pairArgs Y1 mu1 lam2 := by native_decide

end MWTab.TestVectors
