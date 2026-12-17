import StanleyConj.MWFormula
import StanleyConj.MacdonaldExists
import Mathlib.Algebra.BigOperators.Field

/-!
# Our proof of the pair form of the Matveev–Wei coefficient

Proves `pair_form`, the pair form of Theorem 1.4 of Matveev–Wei for the Macdonald coefficient
`⟨J_μ J_ν, J_λ⟩_{q,t}` of a triple with Kostka number one, from results of Macdonald's book only,
and from it `mw_rule_of_macdonald`: the rule of `MWRule.lean` from results of Macdonald's book
only. The file states and proves the results of Sections 5 to 12 of the note `mw_rule.tex` (called
the note below), whose Theorem 2.13 is the pair form.

**Sources.**
* `mw_rule.tex` ("A Stanley diagram for the Macdonald Littlewood–Richardson coefficients with
  Kostka number one", version of 5 December 2026), ours and unpublished: Theorem 2.13
  (`thm:pair`), Proposition 2.7, Lemmas 5.1, 6.1, 6.3 to 6.5, 7.2, 8.1, 9.1, 9.2, 10.1, Theorem 7.3,
  Proposition 11.1, Lemmas 12.1 to 12.4, Example 7.4.
* K. Matveev and Y. Wei, *Factorization of certain Macdonald Littlewood–Richardson coefficients*,
  arXiv:2301.06500v1: Theorem 1.4, Proposition 1.6.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): the results listed
  under "Hypotheses" below.

Every definition and every theorem below is complete, with no `sorry` and no `axiom`.
`mwPairForm_of_pairForm` and `mw_rule_of_macdonald` are proved from `pair_form` and `mw_rule`.

Rows are numbered from `0`. A row `j` of the note is the row `j - 1` here. Differences of rows
such as `k - j` are the same in both numberings.

## Design

Every function of the note is a rational function in `X_1, …, X_n` that is evaluated only at
the points `X(β) = (q^{β_0}, q^{β_1} t^{-1}, …, q^{β_{n-1}} t^{-(n-1)})`, `β ∈ ℤ^n`
(`PairForm.ptX`). Here each such function is the function `β ↦ f(X(β))` on `Fin n → ℤ`. The
substitution `X ↦ q^α X` is `β ↦ β + α`, and the map `ι` of §9 is `β ↦ (-β_{n-1-j})_j`
(`PairForm.iotaVec`). An identity in the algebra `𝒪` of the note becomes an identity of functions
at every `β`, and the two are equivalent by Lemma 6.1. The class of functions of Lemma 6.1 is
`PairForm.IsDensityFn`: functions `F` with polynomials `A`, `B` such that `B(X(β)) ≠ 0` and
`F β · B(X(β)) = A(X(β))` for every `β`.

* `PairForm.Gfac e v j k β` is `G^{(e,v)}_{jk}` at `X(β)`, defined by its value
  `b(β_j - β_k + v - e - 1, k - j) · b(β_j - β_k - e - 1, k - j - 1)^{-1}` (Lemma 6.3), with
  `b = macB` and Lean's convention `0⁻¹ = 0`, which is the convention `b(-1, 0)^{-1} = 0` of the
  note. `PairForm.Gfac_eq_eval` says that this is the value of the rational function
  `G^{(e,v)}_{jk}`.
* `PairForm.PsiSet S` is `Ψ_S`, `PairForm.Ch χ κ` is `Ch(χ, κ)`, a finite set of lists of sets of
  rows, `PairForm.W L` is the weight `W_{(S_i)}` of a list `L = (S_1, …, S_p)`, and
  `PairForm.Wsum χ κ` is `W_{χ,κ}`.
* `SymFun.eCoeff P ν κ` is `d(ν; κ)`, the coefficient of `e_κ` in `P_ν`: the coefficient of the
  monomial `E^κ` in the preimage of `P_ν` under `E_i ↦ e_{i+1}` from `F[E_1, …, E_N]`, `N = |ν|`.
  That map is injective (`SymFun.toPoly_comp_eAlgHom` and Mathlib's `esymmAlgHom_injective`), and
  `P_ν` is in its image (`SymFun.mem_range_of_homogeneous`). `Function.invFun` picks the
  preimage.
* `PairForm.Phi P ν χ` is `Φ_{ν,χ}`, and `MWTab.R Y n` is `R_Y`.
* The coefficient `g^λ_{μν}` of `P_λ` in `P_μ P_ν` is `SymFun.macPCoeff macQ macT P (P μ * P ν) λ`
  (`MWFormula.lean`), read with the dual basis. It is the coefficient of `P_λ` in any finite
  expansion of `P_μ P_ν` in the `P_κ` (`SymFun.macPCoeff_eq_of_eq_sum`).
* The columns of the note are the columns of an `MWTab` (sets of natural numbers) with entries
  less than `n` (`MWTab.EntriesLT`), and the shape is given by the hypothesis `MWTab.HasShape`.

## Hypotheses: results of Macdonald's book

I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., 1995. Page numbers are those
of the printed book.

* `macdonald1995_vi_eq_6_24_iv_vertical_pieri`: (M3), VI (6.24)(iv), p. 340, with the coefficient `ψ'_{λ/μ}` in the form
  VI (6.13), p. 336 (equal to (6.23), p. 340, by the proof of (6.23)). For `r ≥ 1`, as in (6.24).
* `macdonald1995_vi_eq_6_24_i_horizontal_pieri`: (M4), VI (6.24)(i), pp. 340–341, with `φ_{λ/μ} = Π_{s ∈ C_{λ/μ}}
  b_λ(s) / b_μ(s)` and `b_σ(s)` of VI (6.20), p. 340. Here `g_r` is `SymFun.gFun macQ macT r`
  (`CauchyKernel.lean`), the `g_r` of VI (2.8), p. 311.
* `macdonald1995_vi_eq_4_9_one_row`: (M4), VI (4.9), p. 323: `P_{(r)} = (q;q)_r / (t;q)_r · g_r`, and
  `(q;q)_r / (t;q)_r = Π_{a<r} b(a, 0)^{-1}`.
* `macdonald1995_vi_eq_4_15_d1_eigenvalue`: VI (4.15), p. 324, for `r = 1`: `D_n^1 P_λ = (Σ_{i=1}^n q^{λ_i} t^{n-i}) P_λ` in
  `n` variables for `ℓ(λ) ≤ n`, with `D_n^1` of VI (3.4), (3.5), p. 315 (`macD n 1`,
  `MacdonaldOperator.lean`). Stated for the parameters `(q, t)` only. The same equation for
  `(q⁻¹, t⁻¹)`, which the proof of Lemma 5.1 needs, is the theorem `macD_toPoly_P_inv`, from
  `macdonald1995_vi_eq_4_15_d1_eigenvalue`, the naturality `map_macD` and VI (4.14)(iv) (`macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion`).
* `macdonald1995_vi_eq_6_19_norm_formula` (`MWFormula.lean`): VI (6.19), only for `mwPairForm_of_pairForm` and
  `mw_rule_of_macdonald`, since `matveev_wei_2301_06500v1_thm_1_4_pair_form` is stated for the Macdonald coefficient `macPair`.

(M1) and (M2) of the note are theorems here, from
`IsMacdonaldP` (VI (4.7)) and from Macdonald I (2.3), p. 20, which is also a theorem
(`macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero`, `macdonald1995_i_eq_2_3_e_transpose_coeff_self`): the
coefficient of `x^ρ` in `e_{σ'}(x_1, …, x_N)` is the number of lists in `Ch(ρ, σ')`, and the
argument of I (2.3) bounds it.

Lemma 5.1 is a result of the note, so it is a theorem (`mac_inversion_coeff`, with
`mac_inversion_reflPoly`), proved from `macdonald1995_vi_eq_4_15_d1_eigenvalue` and the following, as in the note's proof:
(a) `macD_reflPoly`, the conjugation `θ D θ^{-1} = t^{n-1} D̃` written for polynomials;
(b) `macD_toPoly_P_inv`, VI (4.15) at `(q⁻¹, t⁻¹)`;
(c) `coeff_toPoly_P_self`, `coeff_toPoly_P_eq_zero`, `expLE_toPoly_P`, the triangularity VI (4.7)
in `n` variables;
(d) `macdonald1995_vi_eq_3_10_eigenvalues_distinct`, `macEigen_inv_ne_of_length_le`, VI (3.10) for `n` variables and
partitions of length at most `n` (generalizing `macdonald1995_vi_sec_3_eigenvalues_distinct`, which is for `n = |λ|`),
and `macEigen_complDiagram`, the third display of the proof;
(e) VI (4.14)(iv): `IsMacdonaldP.macdonald1995_vi_eq_4_14_iv_inverse_parameters`, `macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion` (`Inversion.lean`, proved);
(f) `reflPoly_msymmPoly`, `domLE_complDiagram`, `complDiagram_inj`: `(x_1⋯x_n)^M m_ρ(1/x) =
m_{ρ^c}(x)`, and `ρ ◁ σ ⇒ ρ^c ◁ σ^c`.

## Statements

* Without Macdonald theory: Lemma 6.3 (`PairForm.Gfac_shift`, `PairForm.Gfac_eq_eval`), the
  remarks after Definition 6.2 (`PairForm.Wsum_append_zeros`, `PairForm.Ch_eq_empty_of_mem_gt`,
  `PairForm.Ch_eq_empty_of_length_lt`, `PairForm.W_eq_prod`), the invariances
  (`PairForm.Gfac_add_const`, `PairForm.Phi_add_const`, `PairForm.Gfac_iota`), Lemma 7.2
  (`MWTab.R_eq_prod`, `MWTab.R_rowVec_eq_pairProd`), the combinatorial parts of Lemmas 9.2 and
  10.1 and their identities for `R` (`PairForm.complement_colCond`, `…_shape`, `…_chi`,
  `PairForm.complement_R`, `PairForm.commonRows_colCond`, `…_shape`, `…_chi`,
  `PairForm.commonRows_R`), the bijection and the weights in the proof of Lemma 10.1
  (`PairForm.Ch_union_rows`, `PairForm.W_union_rows`), Lemma 12.1 (`PairForm.R_blocks`), the
  counting in Lemma 12.3 (`PairForm.Ch_eq_empty_blocks`) and in the proof of Lemma 12.4
  (`PairForm.lowBlocks_alpha_eq`), Proposition 2.7 (`matveev_wei_2301_06500v1_prop_1_6_card_inter_or_card_union`) and the case
  split of Proposition 11.1 (`PairForm.rect_cases`).
* The class of Lemma 6.1 and its closure properties (`PairForm.IsDensityFn.const`, `.add`,
  `.mul`, `.sum`, `.prod`, `.comp_add`, `.comp_iota`, `PairForm.isDensityFn_Gfac`,
  `PairForm.isDensityFn_Phi`, `PairForm.isDensityFn_R`, `PairForm.isDensityFn_rowsB`,
  `PairForm.isDensityFn_rowsC`), and Lemma 6.1 (`PairForm.IsDensityFn.eq_zero_of_eq_zero_on_D`).
* Macdonald I (2.3), (M1) (`SymFun.eq_sum_eCoeff`, `SymFun.eCoeff_eq_zero_of_not_domLE`,
  `SymFun.eCoeff_transpose_self`), (M2) (`SymFun.macdonald1995_vi_eq_4_10_p_eq_zero_few_variables`,
  `SymFun.linearIndependent_toPoly_P`, `SymFun.eq_sum_macPCoeff`), Lemma 6.4
  (`PairForm.PsiSet_rowVec_eq`, `PairForm.PsiSet_rowVec_eq_zero`, which use no hypothesis on
  Macdonald polynomials) and Lemma 6.5 (`PairForm.chains_coeff`, `PairForm.chains_g`,
  `PairForm.chains_zero`).
* Lemma 8.1 (`PairForm.Phi_eq_R_oneRow`).
* Lemma 5.1 and (a)–(f) above, the reflection facts `SymFun.coeff_reflPoly`,
  `SymFun.reflPoly_mul`, Lemma 9.1 (`PairForm.eCoeff_rect_eq_oneRow`, `PairForm.eCoeff_rect_add`)
  and the identity for `Φ` in Lemma 9.2 (`PairForm.complement_Phi`).
* The identity for `Φ` in Lemma 10.1 (`PairForm.commonRows_Phi`), Proposition 11.1
  (`PairForm.Phi_eq_R_rect`), Lemma 12.2 (`PairForm.macP_rect_mul`), Lemma 12.3
  (`PairForm.Phi_eq_zero_blocks`), Lemma 12.4 (`PairForm.Phi_blocks`), Theorem 7.3
  (`PairForm.Phi_eq_R`), Theorem 2.13 (`pair_form`).
* Example 7.4, at the end of the file: the decidable data are evaluated by `native_decide`. The
  identities in `ℚ(q,t)` `PairForm.Example44.weights`, `PairForm.Example44.psiBlocks_eq` and
  `PairForm.Example44.R_eq` are proved without Macdonald theory (the finite data there by
  `decide`). The only hypothesis of `PairForm.Example44.Phi_eq` is `IsMacdonaldP`, so Lemma 9.1
  (which uses `macdonald1995_vi_eq_4_15_d1_eigenvalue`) is not available, and `d((2,2); (3,1))` is computed from the
  orthogonality of `P_{(2,2)}` to `P_{(2,1,1)}` and to `P_{(1^4)}`
  (`PairForm.Example44.eCoeff_22_31`). The sets `Ch` there are evaluated by `decide`.

The reductions of Proposition 11.1 are: (b) with `U = [n]` from Lemmas 8.1 and 9.2, (b) with
`U ≠ [n]` from (b) with `U = [n]` and Lemma 10.1, (c) from (b) and Lemma 9.2. No statement below
is used to prove itself.

## Where the formal statements differ from the note

* The identities of `𝒪` are identities of functions of `β ∈ ℤ^n` (see Design).
* Lemma 5.1 is stated for polynomials: `(x_1⋯x_n)^M f(1/x)` is `SymFun.reflPoly n M f`, defined
  for polynomials with exponents at most `M`.
* Definition 2.4 asks for nonempty columns. Some statements here have the hypothesis `hne` for
  this, or a hypothesis that implies it (`0 < h`, or one entry per column). The others hold
  without it, and their docstrings say that the note assumes it. `pair_form` has no such
  hypothesis: empty columns change neither side, and its proof removes them.
* Lemma 6.4 and Lemma 6.5(c) need no hypothesis on Macdonald polynomials. The second part of
  Lemma 6.5(c) follows from the first by the definition of `Φ`.
* In the proof of Lemma 10.1, the bijection of sequences and the identity of weights are stated
  for any `χ` that vanishes on `I` and any list `κ`, with `m = κ.length`, so the sequences have
  exactly `m` sets (empty sets allowed).
* Lemma 12.2 is stated for any rectangle `(m_1^{h_1})` and any `ν⁰` with `ℓ(ν⁰) < h_1`, which is
  what its proof uses.
* Proposition 2.7 writes the intersection of the sets as the elements of their union that lie
  in every set.
-/

open YoungDiagram SymFun StanleyDiagram

noncomputable section

/-! ## Partitions -/

namespace YoungDiagram

/-- The partitions of `d`, as a finite set. -/
def partitionsOf (d : ℕ) : Finset YoungDiagram := (SymFun.finite_size_eq d).toFinset

/-- The rectangle `(m^h)`, with `h` rows of length `m`. The one-row partition `(m)` is
`rect m 1`. -/
def rect (m h : ℕ) : YoungDiagram := ofAntitone (fun _ : Fin h => m) fun _ _ _ => le_rfl

/-- The rows of `(m^h)`: `m` for the rows `r < h`, and `0` for the others. -/
theorem rowLen_rect (m h r : ℕ) : (rect m h).rowLen r = if r < h then m else 0 := by
  unfold rect
  split_ifs with hr
  · exact rowLen_ofAntitone (fun _ : Fin h => m) _ ⟨r, hr⟩
  · exact rowLen_eq_zero_of_length_le ((length_ofAntitone_le _ _).trans (not_lt.1 hr))

/-- The number of cells in the rows `i < k` is `μ_0 + ⋯ + μ_{k-1}`. -/
theorem card_cells_filter_fst_lt (μ : YoungDiagram) (k : ℕ) :
    (μ.cells.filter fun c => c.1 < k).card = ∑ i ∈ Finset.range k, μ.rowLen i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range k)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [μ.rowLen_eq_card]
    congr 1
    ext c
    have hi' := Finset.mem_range.1 hi
    simp only [Finset.mem_filter, YoungDiagram.row]
    constructor
    · rintro ⟨⟨hc, _⟩, rfl⟩
      exact ⟨hc, rfl⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨⟨hc, hi'⟩, rfl⟩
  · intro c hc
    exact Finset.mem_range.2 (Finset.mem_filter.1 hc).2

/-- The number of cells in the columns `j < k` is `μ'_0 + ⋯ + μ'_{k-1}`. -/
theorem card_cells_filter_snd_lt (μ : YoungDiagram) (k : ℕ) :
    (μ.cells.filter fun c => c.2 < k).card = ∑ i ∈ Finset.range k, μ.transpose.rowLen i := by
  rw [← card_cells_filter_fst_lt]
  refine Finset.card_bij (fun c _ => c.swap) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.swap_swap, Prod.fst_swap] at hc ⊢
    exact hc
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro c hc
    refine ⟨c.swap, ?_, Prod.swap_swap c⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
      Prod.snd_swap] at hc ⊢
    exact hc

/-- `|μ'| = |μ|`: transposing a Young diagram does not change its number of cells. -/
theorem size_transpose (μ : YoungDiagram) : μ.transpose.size = μ.size := by
  unfold size
  refine Finset.card_bij (fun c _ => c.swap) ?_ ?_ ?_
  · intro c hc
    simpa using hc
  · intro a _ b _ h
    exact Prod.swap_injective h
  · intro c hc
    exact ⟨c.swap, by simpa using hc, Prod.swap_swap c⟩

/-- If `κ' ≤ τ` in dominance order, `τ_i ≥ m` for `i < h` and `ℓ(τ) > h`, with `m ≥ 1`, then
`κ_0 + ⋯ + κ_{m-1} ≥ m h + 1`. A count of cells, with the dominance inequality for the first
`s = κ_m` rows; this is the case of Macdonald I (1.11) that Lemma 12.3 uses. -/
theorem sum_rowLen_ge_of_domLE {κ τ : YoungDiagram} {m h : ℕ} (hm : 1 ≤ m)
    (hdom : κ.transpose.DomLE τ) (hτl : h < τ.length) (hτr : ∀ i < h, m ≤ τ.rowLen i) :
    m * h + 1 ≤ ∑ i ∈ Finset.range m, κ.rowLen i := by
  set s := κ.rowLen m with hs
  have hX : (κ.cells.filter fun c => ¬ c.1 < m).card + m * s ≤
      (κ.cells.filter fun c => c.2 < s).card := by
    have hdisj : Disjoint (κ.cells.filter fun c => ¬ c.1 < m)
        (Finset.range m ×ˢ Finset.range s) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      exact (Finset.mem_filter.1 hc1).2 (Finset.mem_range.1 (Finset.mem_product.1 hc2).1)
    have hsub : (κ.cells.filter fun c => ¬ c.1 < m) ∪ (Finset.range m ×ˢ Finset.range s) ⊆
        κ.cells.filter fun c => c.2 < s := by
      intro c hc
      rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
        refine Finset.mem_filter.2 ⟨hc1, ?_⟩
        have h1 : c.2 < κ.rowLen c.1 := mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hc1)
        have h2 := κ.rowLen_anti m c.1 (by omega)
        omega
      · obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
        have hc1' := Finset.mem_range.1 hc1
        have hc2' := Finset.mem_range.1 hc2
        refine Finset.mem_filter.2 ⟨?_, hc2'⟩
        rw [YoungDiagram.mem_cells, ← Prod.mk.eta (p := c), mem_iff_lt_rowLen]
        have := κ.rowLen_anti c.1 m (by omega)
        omega
    have := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_range,
      Finset.card_range] at this
  have hZ : (τ.cells.filter fun c => c.1 < s).card ≤
      s * m + (τ.cells.filter fun c => ¬ c.2 < m).card := by
    have hsub : (τ.cells.filter fun c => c.1 < s) ⊆
        (Finset.range s ×ˢ Finset.range m) ∪ τ.cells.filter fun c => ¬ c.2 < m := by
      intro c hc
      obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
      by_cases hcm : c.2 < m
      · exact Finset.mem_union_left _
          (Finset.mem_product.2 ⟨Finset.mem_range.2 hc2, Finset.mem_range.2 hcm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc1, hcm⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rwa [Finset.card_product, Finset.card_range, Finset.card_range] at this
  have hτm : h * m + 1 ≤ (τ.cells.filter fun c => c.2 < m).card := by
    have hdisj : Disjoint (Finset.range h ×ˢ Finset.range m) {(h, 0)} := by
      rw [Finset.disjoint_singleton_right]
      intro hm'
      exact lt_irrefl h (Finset.mem_range.1 (Finset.mem_product.1 hm').1)
    have hsub : (Finset.range h ×ˢ Finset.range m) ∪ {(h, 0)} ⊆
        τ.cells.filter fun c => c.2 < m := by
      intro c hc
      rcases Finset.mem_union.1 hc with hc | hc
      · obtain ⟨hc1, hc2⟩ := Finset.mem_product.1 hc
        have hc1' := Finset.mem_range.1 hc1
        have hc2' := Finset.mem_range.1 hc2
        refine Finset.mem_filter.2 ⟨?_, hc2'⟩
        rw [YoungDiagram.mem_cells, ← Prod.mk.eta (p := c), mem_iff_lt_rowLen]
        have := hτr c.1 hc1'
        omega
      · rw [Finset.mem_singleton.1 hc]
        refine Finset.mem_filter.2 ⟨?_, by simp; omega⟩
        rw [YoungDiagram.mem_cells, mem_iff_lt_colLen]
        exact hτl
    have := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_singleton] at this
  have hdomS := hdom.2 s
  rw [← card_cells_filter_fst_lt τ s, ← card_cells_filter_snd_lt κ s] at hdomS
  have hsize : κ.size = τ.size := (size_transpose κ).symm.trans hdom.1
  have hκsplit := Finset.card_filter_add_card_filter_not (s := κ.cells) fun c => c.1 < m
  have hτsplit := Finset.card_filter_add_card_filter_not (s := τ.cells) fun c => c.2 < m
  rw [← card_cells_filter_fst_lt κ m]
  unfold size at hsize
  have e : s * m = m * s := Nat.mul_comm _ _
  have e' : h * m = m * h := Nat.mul_comm _ _
  omega

/-- The sum of the first `m` terms of `κ.rowLens` is `κ_0 + ⋯ + κ_{m-1}`. -/
theorem sum_take_rowLens (κ : YoungDiagram) (m : ℕ) :
    (κ.rowLens.take m).sum = ∑ i ∈ Finset.range m, κ.rowLen i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.take_succ, List.sum_append, ih, Finset.sum_range_succ]
    congr 1
    by_cases hm : m < κ.rowLens.length
    · rw [List.getElem?_eq_getElem hm]
      simp
    · rw [List.getElem?_eq_none (by omega)]
      simp only [Option.toList_none, List.sum_nil]
      rw [YoungDiagram.length_rowLens] at hm
      exact (rowLen_eq_zero_of_length_le (by unfold YoungDiagram.length; omega)).symm

/-- The partition `κ + (p^m)`: rows `κ_i + p` for `i < m` (rows from `0`), and no other rows. -/
def addRect (κ : YoungDiagram) (m p : ℕ) : YoungDiagram :=
  ofAntitone (fun i : Fin m => κ.rowLen i + p) fun i j hij => by
    have h1 := κ.rowLen_anti i j hij
    show κ.rowLen j + p ≤ κ.rowLen i + p
    omega

/-- The complement `σ^c = (M - σ_{n-1}, …, M - σ_0)` in the rectangle `(M^n)`, rows from `0`
(the note writes `(M - σ_n, …, M - σ_1)`). It is a partition with at most `n` rows. It is used for
partitions with `ℓ(σ) ≤ n` and `σ_0 ≤ M`. -/
def complDiagram (σ : YoungDiagram) (n M : ℕ) : YoungDiagram :=
  ofAntitone (fun i : Fin n => M - σ.rowLen (n - 1 - i)) fun i j hij => by
    have hij' : (i : ℕ) ≤ j := hij
    have h1 := σ.rowLen_anti (n - 1 - (j : ℕ)) (n - 1 - (i : ℕ)) (by omega)
    show M - σ.rowLen (n - 1 - j) ≤ M - σ.rowLen (n - 1 - i)
    omega

theorem sum_map_range' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem card_range_filter_lt (r m : ℕ) :
    ((Finset.range r).filter fun i => i < m).card = min r m := by
  have : (Finset.range r).filter (fun i => i < m) = Finset.range (min r m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

/-- `Σ_{c < σ_0} min(σ'_c, r) = σ_0 + ⋯ + σ_{r-1}`: both sides count the cells in the rows
`i < r`. -/
theorem sum_min_colLen (σ : YoungDiagram) (r : ℕ) :
    ∑ c ∈ Finset.range (σ.rowLen 0), min (σ.colLen c) r = ∑ i ∈ Finset.range r, σ.rowLen i := by
  have h1 : ∀ c, min (σ.colLen c) r = ∑ i ∈ Finset.range r, if i < σ.colLen c then 1 else 0 := by
    intro c
    rw [Finset.sum_boole, card_range_filter_lt, min_comm]
    simp
  have h2 : ∀ i ∈ Finset.range r, ∑ c ∈ Finset.range (σ.rowLen 0),
      (if i < σ.colLen c then 1 else 0) = σ.rowLen i := by
    intro i _
    have e : ∀ c, (i < σ.colLen c) ↔ c < σ.rowLen i := fun c => by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    simp only [e]
    rw [Finset.sum_boole, card_range_filter_lt]
    simp [σ.rowLen_anti 0 i (Nat.zero_le _)]
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  exact Finset.sum_congr rfl h2

/-- `Σ_{c < σ_0} σ'_c = |σ|`. -/
theorem sum_colLen (σ : YoungDiagram) :
    ∑ c ∈ Finset.range (σ.rowLen 0), σ.colLen c = σ.size := by
  rw [← size_transpose, size_eq_sum_rowLen, YoungDiagram.length, colLen_transpose]
  exact Finset.sum_congr rfl fun c _ => (rowLen_transpose σ c).symm

end YoungDiagram

/-! ## Elementary symmetric functions and the reflection `x ↦ 1/x` -/

namespace SymFun

variable {F : Type*} [Field F]

/-- `e_κ = e_{κ_1} e_{κ_2} ⋯`, the product over the nonzero rows of `κ` (Macdonald I §2). -/
def eProd (κ : YoungDiagram) : SymFun F := (κ.rowLens.map eFun).prod

/-- The exponent vector of `e_κ` in `F[E_1, …, E_N]` under `E_i ↦ e_{i+1}` (`eAlgHom N`,
variables from `0`): the exponent of `E_i` is the number of rows of `κ` of length `i + 1`. -/
def eMultVec (κ : YoungDiagram) (N : ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => κ.colLen i - κ.colLen (i + 1)

/-- `d(ν; κ)`, the coefficient of `e_κ` in `P_ν` (note, (M1)): the coefficient of the monomial
`eMultVec κ |ν|` in the preimage of `P ν` under `eAlgHom |ν|`. The map `eAlgHom N` is injective,
and every homogeneous element of degree `N` is in its image (`mem_range_of_homogeneous`), so for
`P` with `IsMacdonaldP` the preimage is unique and `P ν = Σ_{κ ⊢ |ν|} d(ν; κ) e_κ`
(`eq_sum_eCoeff`). -/
def eCoeff (P : YoungDiagram → SymFun F) (ν κ : YoungDiagram) : F :=
  MvPolynomial.coeff (eMultVec κ ν.size)
    (Function.invFun (eAlgHom ν.size : MvPolynomial (Fin ν.size) F → SymFun F) (P ν))

/-- The exponent vector `M - δ = (M - δ_0, …, M - δ_{n-1})`. -/
def reflExp (n M : ℕ) (δ : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => M - δ i

/-- Every monomial of `g` has all exponents at most `M`. -/
def ExpLE {n : ℕ} (M : ℕ) (g : MvPolynomial (Fin n) F) : Prop :=
  ∀ δ ∈ g.support, ∀ i, δ i ≤ M

/-- `(x_1 ⋯ x_n)^M g(1/x_1, …, 1/x_n)` for a polynomial `g` with `ExpLE M g`: the polynomial
whose coefficient of `x^{M-δ}` is the coefficient of `x^δ` in `g`. -/
def reflPoly (n M : ℕ) (g : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  ∑ δ ∈ g.support, MvPolynomial.monomial (reflExp n M δ) (MvPolynomial.coeff δ g)

end SymFun

/-! ## The Pieri formulas: strips and coefficients -/

namespace SymFun

open Classical in
/-- The partitions `λ ⊇ μ` such that `λ/μ` is a vertical `r`-strip: `|λ| = |μ| + r` and
`λ_i ≤ μ_i + 1` for every row `i`. -/
def vStrips (μ : YoungDiagram) (r : ℕ) : Finset YoungDiagram :=
  (partitionsOf (μ.size + r)).filter fun lam => μ ≤ lam ∧ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1

/-- `ψ'_{λ/μ}` in the form of Macdonald VI (6.13): the product over the rows `i < j` with
`λ_i = μ_i` and `λ_j = μ_j + 1` of
`(1 - q^{μ_i - μ_j} t^{j-i-1})(1 - q^{λ_i - λ_j} t^{j-i+1}) /
((1 - q^{μ_i - μ_j} t^{j-i})(1 - q^{λ_i - λ_j} t^{j-i}))`. Such a row `j` has `λ_j ≥ 1`, so
`j < ℓ(λ)`. For partitions with `i < j` the differences `μ_i - μ_j` and `λ_i - λ_j` are at least
`0`, so the subtraction in `ℕ` is exact. -/
def vPieriCoeff (μ lam : YoungDiagram) : QQt :=
  ∏ j ∈ Finset.range lam.length, ∏ i ∈ (Finset.range j).filter
      (fun i => lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1),
    ((1 - macQ ^ (μ.rowLen i - μ.rowLen j) * macT ^ (j - i - 1)) *
        (1 - macQ ^ (lam.rowLen i - lam.rowLen j) * macT ^ (j - i + 1))) /
      ((1 - macQ ^ (μ.rowLen i - μ.rowLen j) * macT ^ (j - i)) *
        (1 - macQ ^ (lam.rowLen i - lam.rowLen j) * macT ^ (j - i)))

open Classical in
/-- The partitions `λ ⊇ μ` such that `λ/μ` is a horizontal `r`-strip: `|λ| = |μ| + r` and
`λ_{i+1} ≤ μ_i` for every row `i`. -/
def hStrips (μ : YoungDiagram) (r : ℕ) : Finset YoungDiagram :=
  (partitionsOf (μ.size + r)).filter fun lam => μ ≤ lam ∧ ∀ i, lam.rowLen (i + 1) ≤ μ.rowLen i

/-- `b_σ(s)` of Macdonald VI (6.20): `b(a_σ(s), l_σ(s))` for `s ∈ σ`, and `1` otherwise. -/
def macBox (σ : YoungDiagram) (s : ℕ × ℕ) : QQt :=
  if s ∈ σ.cells then macB (σ.arm s) (σ.leg s) else 1

/-- `φ_{λ/μ}` of Macdonald VI (6.24)(i): the product of `b_λ(s) / b_μ(s)` over the cells `s` of
`λ` in a column that meets `λ/μ`. -/
def hPieriCoeff (μ lam : YoungDiagram) : QQt :=
  ∏ s ∈ lam.cells.filter (fun s => ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = s.2),
    macBox lam s / macBox μ s

end SymFun

/-! ## The hypotheses: results of Macdonald's book -/

/-- **Vertical Pieri formula** (note, (M3)): Macdonald VI (6.24)(iv), with the coefficient
`ψ'_{λ/μ}` of VI (6.13) (equal to VI (6.23)). For `r ≥ 1`,
`P_μ e_r = Σ_λ ψ'_{λ/μ} P_λ`, the sum over the `λ ⊇ μ` with `λ/μ` a vertical `r`-strip.
Checked against the book, pp. 336 and 340. Proved as `macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds` (`MacVPieri.lean`). -/
def macdonald1995_vi_eq_6_24_iv_vertical_pieri : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ (μ : YoungDiagram) (r : ℕ), 1 ≤ r →
    P μ * eFun r = ∑ lam ∈ vStrips μ r, vPieriCoeff μ lam • P lam

/-- **Horizontal Pieri formula** (note, (M4)): Macdonald VI (6.24)(i). For `r ≥ 1`,
`P_μ g_r = Σ_λ φ_{λ/μ} P_λ`, the sum over the `λ ⊇ μ` with `λ/μ` a horizontal `r`-strip, with
`φ_{λ/μ} = Π_{s ∈ C_{λ/μ}} b_λ(s) / b_μ(s)` (VI (6.20)) and `g_r = gFun macQ macT r` (VI (2.8)).
Checked against the book, pp. 311, 340, 341. Proved as `macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds`
(`MacPieriHolds.lean`). -/
def macdonald1995_vi_eq_6_24_i_horizontal_pieri : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ (μ : YoungDiagram) (r : ℕ), 1 ≤ r →
    P μ * gFun macQ macT r = ∑ lam ∈ hStrips μ r, hPieriCoeff μ lam • P lam

/-- **The one-row Macdonald function** (note, (M4)): Macdonald VI (4.9),
`P_{(r)} = (q;q)_r / (t;q)_r · g_r`, where `(q;q)_r / (t;q)_r = Π_{a<r} (1 - q^{a+1}) / (1 - q^a t)
= Π_{a<r} b(a, 0)^{-1}`. Checked against the book, p. 323. Proved as `macdonald1995_vi_eq_4_9_one_row_holds`
(`MacOneRow.lean`). -/
def macdonald1995_vi_eq_4_9_one_row : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ r : ℕ, P (rect r 1) = (∏ a ∈ Finset.range r, macB a 0)⁻¹ • gFun macQ macT r

/-- **The eigenvalue equation for `D_n^1`** (note, (M5)): Macdonald VI (4.15) for `r = 1`. In `n`
variables, for `ℓ(λ) ≤ n`, `D_n^1 P_λ = (Σ_{i=1}^n q^{λ_i} t^{n-i}) P_λ`, with `D_n^1` of
VI (3.4), (3.5) (`macD n 1`) and the eigenvalue `macEigen macQ macT n λ` of VI (3.10). Checked
against the book, pp. 315, 317, 324. Proved as `macdonald1995_vi_eq_4_15_d1_eigenvalue_holds` (`MacEigen.lean`). -/
def macdonald1995_vi_eq_4_15_d1_eigenvalue : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
  ∀ (n : ℕ) (lam : YoungDiagram), lam.length ≤ n →
    macD n 1 macQ macT (toPoly n (P lam)) = macEigen macQ macT n lam • toPoly n (P lam)

/-! ## (M1), (M2) and Macdonald I (2.3) as theorems -/

namespace SymFun

/-! ### Monomials of products of elementary symmetric polynomials

For an exponent vector `d` in `N` variables, `pSum d r = d_0 + ⋯ + d_{r-1}`. Every monomial `x^d` of
`e_{k_1} ⋯ e_{k_p}` has `pSum d r ≤ Σ_a min(k_a, r)` and `|d| = Σ_a k_a`, and the monomial
`x^{Σ_a ε_{[0, k_a)}}` has coefficient `1`. For `k_a = σ'_a` these give Macdonald I (2.3). -/

section ElemProd

variable {F : Type*} [Field F]

/-- The exponent vector of `x_0 ⋯ x_{k-1}` in `N` variables. -/
def indicVec (N k : ℕ) : Fin N →₀ ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < k), Finsupp.single i 1

/-- The partial sum `d_0 + ⋯ + d_{r-1}` of an exponent vector. -/
def pSum {N : ℕ} (d : Fin N →₀ ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < r), d i

theorem pSum_add {N : ℕ} (a b : Fin N →₀ ℕ) (r : ℕ) : pSum (a + b) r = pSum a r + pSum b r := by
  unfold pSum
  simp [Finset.sum_add_distrib]

theorem pSum_zero {N : ℕ} (r : ℕ) : pSum (0 : Fin N →₀ ℕ) r = 0 := by
  simp [pSum]

/-- The indicator vector `Σ_{i ∈ t} ε_i` of a set `t` of variables has the entry `1` at `j ∈ t`
and `0` at `j ∉ t`. -/
theorem sum_single_apply {N : ℕ} (t : Finset (Fin N)) (j : Fin N) :
    (∑ i ∈ t, Finsupp.single i 1 : Fin N →₀ ℕ) j = if j ∈ t then 1 else 0 := by
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply]

theorem pSum_sum_single {N : ℕ} (t : Finset (Fin N)) (r : ℕ) :
    pSum (∑ i ∈ t, Finsupp.single i 1 : Fin N →₀ ℕ) r =
      (t.filter fun i : Fin N => (i : ℕ) < r).card := by
  unfold pSum
  simp only [sum_single_apply]
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N => (i : ℕ) < m).card = m := by
  have e : (Finset.univ.filter fun i : Fin N => (i : ℕ) < m).map Fin.valEmbedding =
      Finset.range m := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← Finset.card_map, e, Finset.card_range]

theorem card_univ_filter_lt_le {N : ℕ} (r : ℕ) :
    (Finset.univ.filter fun i : Fin N => (i : ℕ) < r).card ≤ r := by
  rw [← Finset.card_map Fin.valEmbedding]
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_range r).le
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hx
  exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2

theorem card_filter_lt_le {N : ℕ} (t : Finset (Fin N)) (r : ℕ) :
    (t.filter fun i : Fin N => (i : ℕ) < r).card ≤ min t.card r := by
  refine le_min (Finset.card_filter_le _ _) ((Finset.card_le_card fun i hi => ?_).trans
    (card_univ_filter_lt_le (N := N) r))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.2

theorem pSum_indicVec {N k : ℕ} (hk : k ≤ N) (r : ℕ) : pSum (indicVec N k) r = min k r := by
  unfold indicVec
  rw [pSum_sum_single, Finset.filter_filter]
  rw [show (Finset.univ.filter fun i : Fin N => (i : ℕ) < k ∧ (i : ℕ) < r) =
      Finset.univ.filter fun i : Fin N => (i : ℕ) < min k r by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega]
  exact card_filter_val_lt (le_trans (min_le_left _ _) hk)

/-- A set of `k` rows with at least `min(k, r)` elements less than `r`, for every `r`, is
`{0, …, k - 1}`. -/
theorem eq_filter_lt_of_card {N k : ℕ} (hk : k ≤ N) {t : Finset (Fin N)} (ht : t.card = k)
    (h : ∀ r, min k r ≤ (t.filter fun i : Fin N => (i : ℕ) < r).card) :
    t = Finset.univ.filter fun i : Fin N => (i : ℕ) < k := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 := h ((i : ℕ) + 1)
    have hsub : (t.filter fun j : Fin N => (j : ℕ) < (i : ℕ) + 1) ⊆
        Finset.univ.filter fun j : Fin N => (j : ℕ) < (i : ℕ) + 1 := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj.2
    have hc : (Finset.univ.filter fun j : Fin N => (j : ℕ) < (i : ℕ) + 1).card = (i : ℕ) + 1 :=
      card_filter_val_lt (by omega)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; omega)
    have hi' : i ∈ Finset.univ.filter fun j : Fin N => (j : ℕ) < (i : ℕ) + 1 := by simp
    rw [← heq] at hi'
    exact (Finset.mem_filter.1 hi').1
  · rw [ht, card_filter_val_lt hk]

/-- If the coefficient of `x^d` in `e_k(x_1, …, x_N)` is nonzero, then `d` is the indicator
vector `Σ_{i ∈ t} ε_i` of a set `t` of `k` variables. -/
theorem coeff_esymm_ne_zero {N k : ℕ} {d : Fin N →₀ ℕ}
    (h : MvPolynomial.coeff d (MvPolynomial.esymm (Fin N) F k) ≠ 0) :
    ∃ t : Finset (Fin N), t.card = k ∧ d = ∑ i ∈ t, Finsupp.single i 1 := by
  rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum] at h
  obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with heq
  · exact ⟨t, (Finset.mem_powersetCard.1 ht).2, heq.symm⟩
  · exact absurd rfl hne

/-- For `k ≤ N`, the coefficient of the product `x_1 ⋯ x_k` of the first `k` variables in
`e_k(x_1, …, x_N)` is `1`. -/
theorem coeff_esymm_indicVec {N k : ℕ} (hk : k ≤ N) :
    MvPolynomial.coeff (indicVec N k) (MvPolynomial.esymm (Fin N) F k) = 1 := by
  rw [MvPolynomial.esymm_eq_sum_monomial, MvPolynomial.coeff_sum,
    Finset.sum_eq_single (Finset.univ.filter fun i : Fin N => (i : ℕ) < k)]
  · rw [MvPolynomial.coeff_monomial, if_pos (by rfl)]
  · intro t _ hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne
    ext j
    have := congrArg (fun d : Fin N →₀ ℕ => d j) heq
    simp only [indicVec, sum_single_apply] at this
    by_cases h1 : j ∈ t <;> by_cases h2 : j ∈ Finset.univ.filter fun i : Fin N => (i : ℕ) < k <;>
      simp_all
  · intro h
    exfalso
    exact h (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_filter_val_lt hk⟩)

open scoped Pointwise in
/-- Every monomial `x^d` of `e_{k_1} ⋯ e_{k_p}` has `d_0 + ⋯ + d_{r-1} ≤ Σ_a min(k_a, r)` and
`|d| = Σ_a k_a`. -/
theorem support_prod_esymm {N : ℕ} (ks : List ℕ) :
    ∀ d ∈ ((ks.map fun k => MvPolynomial.esymm (Fin N) F k).prod).support,
      (∀ r, pSum d r ≤ (ks.map fun k => min k r).sum) ∧ (∑ i, d i) = ks.sum := by
  induction ks with
  | nil =>
    intro d hd
    simp only [List.map_nil, List.prod_nil, MvPolynomial.mem_support_iff,
      MvPolynomial.coeff_one] at hd
    have hd0 : d = 0 := by
      by_contra h
      exact hd (if_neg (Ne.symm h))
    subst hd0
    simp [pSum_zero]
  | cons k ks ih =>
    intro d hd
    simp only [List.map_cons, List.prod_cons] at hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hd)
    obtain ⟨t, ht, rfl⟩ := coeff_esymm_ne_zero (MvPolynomial.mem_support_iff.1 hd₁)
    obtain ⟨h1, h2⟩ := ih d₂ hd₂
    refine ⟨fun r => ?_, ?_⟩
    · rw [pSum_add, pSum_sum_single]
      have := card_filter_lt_le t r
      rw [ht] at this
      simp only [List.map_cons, List.sum_cons]
      have := h1 r
      omega
    · simp only [Finsupp.add_apply, Finset.sum_add_distrib, List.sum_cons, h2, sum_single_apply,
        Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter, ht]

/-- `Σ_a ε_{[0, k_a)}`. -/
def topVec (N : ℕ) (ks : List ℕ) : Fin N →₀ ℕ := (ks.map (indicVec N)).sum

theorem pSum_topVec {N : ℕ} (ks : List ℕ) (hks : ∀ k ∈ ks, k ≤ N) (r : ℕ) :
    pSum (topVec N ks) r = (ks.map fun k => min k r).sum := by
  induction ks with
  | nil => simp [topVec, pSum_zero]
  | cons k ks ih =>
    simp only [topVec, List.map_cons, List.sum_cons] at ih ⊢
    rw [pSum_add, pSum_indicVec (hks k List.mem_cons_self),
      ih fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')]

theorem topVec_apply {N : ℕ} (ks : List ℕ) (i : Fin N) :
    topVec N ks i = (ks.map fun k => if (i : ℕ) < k then 1 else 0).sum := by
  induction ks with
  | nil => simp [topVec]
  | cons k ks ih =>
    simp only [topVec, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [ih, indicVec, sum_single_apply]
    simp

/-- The coefficient of `x^{Σ_a ε_{[0, k_a)}}` in `e_{k_1} ⋯ e_{k_p}` is `1` for `k_a ≤ N`. -/
theorem coeff_prod_esymm_topVec {N : ℕ} (ks : List ℕ) (hks : ∀ k ∈ ks, k ≤ N) :
    MvPolynomial.coeff (topVec N ks) ((ks.map fun k => MvPolynomial.esymm (Fin N) F k).prod) = 1 := by
  induction ks with
  | nil => simp [topVec]
  | cons k ks ih =>
    have hk := hks k List.mem_cons_self
    have hks' : ∀ k' ∈ ks, k' ≤ N := fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')
    have ih' := ih hks'
    simp only [topVec, List.map_cons, List.sum_cons, List.prod_cons] at ih' ⊢
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (indicVec N k, (ks.map (indicVec N)).sum)]
    · rw [coeff_esymm_indicVec hk, ih', one_mul]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      simp only at hab
      by_contra hprod
      have ha : MvPolynomial.coeff a (MvPolynomial.esymm (Fin N) F k) ≠ 0 :=
        left_ne_zero_of_mul hprod
      have hb := right_ne_zero_of_mul hprod
      obtain ⟨t, ht, rfl⟩ := coeff_esymm_ne_zero ha
      have hbound := (support_prod_esymm ks b (MvPolynomial.mem_support_iff.2 hb)).1
      have ht' : t = Finset.univ.filter fun i : Fin N => (i : ℕ) < k :=
        eq_filter_lt_of_card hk ht fun r => by
          have e := congrArg (fun d => pSum d r) hab
          simp only [pSum_add, pSum_sum_single, pSum_indicVec hk] at e
          have h1 := hbound r
          have h2 := pSum_topVec ks hks' r
          simp only [topVec] at h2
          omega
      apply hne
      have ha' : (∑ i ∈ t, Finsupp.single i 1 : Fin N →₀ ℕ) = indicVec N k := by
        rw [ht']
        rfl
      rw [ha'] at hab
      rw [Prod.mk.injEq]
      exact ⟨ha', add_left_cancel hab⟩
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)).elim

/-- `e_κ(x_1, …, x_N) = Π_a e_{κ_a}(x_1, …, x_N)`. -/
theorem toPoly_eProd [CharZero F] (N : ℕ) (κ : YoungDiagram) :
    toPoly N (eProd κ : SymFun F) =
      (κ.rowLens.map fun k => MvPolynomial.esymm (Fin N) F k).prod := by
  unfold eProd
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun k _ => toPoly_eFun N k)

theorem rowLens_transpose (σ : YoungDiagram) :
    σ.transpose.rowLens = (List.range (σ.rowLen 0)).map σ.colLen := by
  unfold YoungDiagram.rowLens
  rw [colLen_transpose]
  exact List.map_congr_left fun c _ => rowLen_transpose σ c

theorem topVec_rowLens_transpose {N : ℕ} (σ : YoungDiagram) :
    topVec N σ.transpose.rowLens = expVec σ N := by
  ext i
  rw [topVec_apply, rowLens_transpose, List.map_map, sum_map_range']
  simp only [Function.comp, expVec, Finsupp.coe_equivFunOnFinite_symm]
  have e : ∀ c, ((i : ℕ) < σ.colLen c) ↔ c < σ.rowLen i := fun c => by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  simp only [e]
  rw [Finset.sum_boole, card_range_filter_lt]
  simp [σ.rowLen_anti 0 i (Nat.zero_le _)]

theorem pSum_expVec {N : ℕ} {ρ : YoungDiagram} (hρ : ρ.length ≤ N) (r : ℕ) :
    pSum (expVec ρ N) r = ∑ i ∈ Finset.range r, ρ.rowLen i := by
  unfold pSum expVec
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  have e1 : ∑ i ∈ Finset.range r, ρ.rowLen i =
      ∑ i ∈ (Finset.range r).filter (· < N), ρ.rowLen i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · exact rowLen_eq_zero_of_length_le (by omega)
  rw [e1]
  refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi, i.isLt]
  · intro a _ b _ h
    exact Fin.ext h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    exact ⟨⟨x, hx.2⟩, by simp [hx.1], rfl⟩
  · intro i _
    rfl

end ElemProd

/-- **Macdonald I (2.3)**, first part: in `N` variables, for a partition `ρ` with `ℓ(ρ) ≤ N`, the
coefficient of `x^ρ` in `e_{σ'}` is `0` unless `ρ ≤ σ` in dominance order. Elementary (the proof
in the book: the coefficient counts the fillings of the columns of `σ` by increasing entries). -/
theorem macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero {F : Type*} [Field F] [CharZero F] {N : ℕ}
    (σ ρ : YoungDiagram) (hρ : ρ.length ≤ N) (h : ¬ ρ.DomLE σ) :
    MvPolynomial.coeff (expVec ρ N) (toPoly N (eProd σ.transpose : SymFun F)) = 0 := by
  by_contra hne
  apply h
  rw [toPoly_eProd] at hne
  obtain ⟨h1, h2⟩ := support_prod_esymm _ _ (MvPolynomial.mem_support_iff.2 hne)
  rw [rowLens_transpose, sum_map_range', sum_colLen] at h2
  refine ⟨?_, fun r => ?_⟩
  · rw [← h2, ← degree_eq_sum_univ, degree_expVec hρ]
  · have := h1 r
    rw [rowLens_transpose, List.map_map, sum_map_range', pSum_expVec hρ] at this
    simp only [Function.comp] at this
    rwa [sum_min_colLen] at this

/-- **Macdonald I (2.3)**, second part: in `N ≥ ℓ(σ)` variables, the coefficient of `x^σ` in
`e_{σ'}` is `1`. -/
theorem macdonald1995_i_eq_2_3_e_transpose_coeff_self {F : Type*} [Field F] [CharZero F] {N : ℕ}
    (σ : YoungDiagram) (hσ : σ.length ≤ N) :
    MvPolynomial.coeff (expVec σ N) (toPoly N (eProd σ.transpose : SymFun F)) = 1 := by
  rw [toPoly_eProd, ← topVec_rowLens_transpose σ]
  apply coeff_prod_esymm_topVec
  intro k hk
  rw [rowLens_transpose, List.mem_map] at hk
  obtain ⟨c, _, rfl⟩ := hk
  exact (σ.colLen_anti 0 c (Nat.zero_le _)).trans hσ

/-! ### The `e_κ` and unitriangular families -/

section M1

variable {F : Type*} [Field F]

/-- The product of the list `(f 0, …, f (n-1))` is `Π_{i < n} f i`. -/
theorem prod_map_range' {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

theorem isHomogeneous_pNat {m : ℕ} (hm : 0 < m) : IsHomogeneous (pNat m : SymFun F) m := by
  simp only [pNat, dif_pos hm, p]
  exact MvPolynomial.isWeightedHomogeneous_X F _ _

theorem isHomogeneous_neg_one_pow (a : ℕ) : IsHomogeneous ((-1 : SymFun F) ^ a) 0 := by
  have h : ((-1 : SymFun F)) ^ a = MvPolynomial.C ((-1 : F) ^ a) := by simp
  rw [h]
  exact MvPolynomial.isWeightedHomogeneous_C _ _

/-- `e_k` is homogeneous of degree `k`. -/
theorem isHomogeneous_eFun (k : ℕ) : IsHomogeneous (eFun k : SymFun F) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [eFun_zero]
      exact MvPolynomial.isWeightedHomogeneous_one F _
    · rw [eFun_eq hk.ne']
      have hsum : IsHomogeneous (∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : SymFun F) ^ a.1 * eFun a.1 * pNat a.2) k := by
        refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.1 ha
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.1 hmem
        have h := ((isHomogeneous_neg_one_pow (F := F) a.1).mul (ih a.1 hlt)).mul
          (isHomogeneous_pNat (F := F) (m := a.2) (by omega))
        rwa [zero_add, hadd] at h
      have h := (isHomogeneous_neg_one_pow (F := F) (k + 1)).mul hsum
      rw [zero_add] at h
      exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.smul_mem _ _ ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2 h))

theorem isHomogeneous_listProd_eFun (ks : List ℕ) :
    IsHomogeneous ((ks.map eFun).prod : SymFun F) ks.sum := by
  induction ks with
  | nil => exact MvPolynomial.isWeightedHomogeneous_one F _
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact (isHomogeneous_eFun k).mul ih

/-- The sum of the row lengths of `κ` is `|κ|`. -/
theorem sum_rowLens (κ : YoungDiagram) : κ.rowLens.sum = κ.size := by
  rw [size_eq_sum_rowLen, YoungDiagram.rowLens, sum_map_range']
  rfl

/-- `e_κ` is homogeneous of degree `|κ|`. -/
theorem isHomogeneous_eProd (κ : YoungDiagram) : IsHomogeneous (eProd κ : SymFun F) κ.size := by
  have h := isHomogeneous_listProd_eFun (F := F) κ.rowLens
  rwa [sum_rowLens] at h

/-- **Spanning by a unitriangular family.** If `b σ`, for the partitions `σ` of `d`, is
homogeneous of degree `d`, with `[m_σ] b σ = 1` and `[m_μ] b σ ≠ 0` only for `μ ≤ σ`, then every
homogeneous `f` of degree `d` is a combination of the `b σ`. By induction along dominance, every
`m_σ` is a combination of the `b τ`. -/
theorem exists_eq_sum_of_triangular [CharZero F] {d : ℕ} (b : YoungDiagram → SymFun F)
    (hb : ∀ σ, σ.size = d → IsHomogeneous (b σ) d)
    (hmon : ∀ σ, σ.size = d → monCoeff d σ (b σ) = 1)
    (htri : ∀ σ μ, σ.size = d → μ.length ≤ d → monCoeff d μ (b σ) ≠ 0 → μ.DomLE σ)
    {f : SymFun F} (hf : IsHomogeneous f d) :
    ∃ c : YoungDiagram → F, f = ∑ σ ∈ partitionsOf d, c σ • b σ := by
  classical
  have hmemP : ∀ σ : YoungDiagram, σ ∈ partitionsOf d ↔ σ.size = d := fun σ =>
    Set.Finite.mem_toFinset _
  set V := Submodule.span F (b '' ↑(partitionsOf d)) with hV
  have hbV : ∀ σ, σ.size = d → b σ ∈ V := fun σ hσ =>
    Submodule.subset_span ⟨σ, (hmemP σ).2 hσ, rfl⟩
  have hm : ∀ k, ∀ σ : YoungDiagram, σ.domMeasure = k → σ.size = d →
      (monomialSF σ : SymFun F) ∈ V := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro σ hk hσ
      set S := (finite_monSupport d (b σ)).toFinset with hS
      have hmemS : ∀ μ, μ ∈ S ↔ μ.length ≤ d ∧ monCoeff d μ (b σ) ≠ 0 :=
        fun μ => Set.Finite.mem_toFinset _
      have hσS : σ ∈ S :=
        (hmemS σ).2 ⟨hσ ▸ length_le_size σ, by rw [hmon σ hσ]; exact one_ne_zero⟩
      have hexp := eq_sum_monomialSF (hb σ hσ)
      rw [← Finset.add_sum_erase _ _ hσS, hmon σ hσ, one_smul] at hexp
      have hmσ : (monomialSF σ : SymFun F) =
          b σ - ∑ μ ∈ S.erase σ, monCoeff d μ (b σ) • monomialSF μ := by
        rw [eq_sub_iff_add_eq]
        exact hexp.symm
      rw [hmσ]
      refine V.sub_mem (hbV σ hσ) (V.sum_mem fun μ hμ => V.smul_mem _ ?_)
      obtain ⟨hμσ, hμS⟩ := Finset.mem_erase.1 hμ
      obtain ⟨hμl, hμc⟩ := (hmemS μ).1 hμS
      have hdom := htri σ μ hσ hμl hμc
      have hsize : μ.size = d := size_eq_of_monCoeff_ne_zero (hb σ hσ) hμl hμc
      exact ih _ (hk ▸ domMeasure_lt hdom hμσ) μ rfl hsize
  have hfV : f ∈ V := by
    rw [eq_sum_monomialSF hf]
    refine V.sum_mem fun μ hμ => V.smul_mem _ ?_
    have hμ' := (Set.Finite.mem_toFinset _).1 hμ
    exact hm _ μ rfl (size_eq_of_monCoeff_ne_zero hf hμ'.1 hμ'.2)
  obtain ⟨l, hl, hx⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 hfV
  refine ⟨l, ?_⟩
  rw [← hx, Finsupp.linearCombination_apply_of_mem_supported F hl]

/-- The rows of `κ` of length `y + 1` are the rows `r` with `κ'_{y+1} ≤ r < κ'_y`. -/
theorem filter_rowLen_eq (κ : YoungDiagram) (y : ℕ) :
    (Finset.range (κ.colLen 0)).filter (fun r => κ.rowLen r - 1 = y) =
      Finset.Ico (κ.colLen (y + 1)) (κ.colLen y) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  have e0 : r < κ.colLen 0 ↔ 0 < κ.rowLen r := by rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  have ey : r < κ.colLen y ↔ y < κ.rowLen r := by rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  have ey1 : r < κ.colLen (y + 1) ↔ y + 1 < κ.rowLen r := by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  rw [e0, ey, ← not_lt, ey1]
  omega

/-- `E^{eMultVec κ N} ↦ e_κ` under `E_i ↦ e_{i+1}`, for `κ_0 ≤ N`. -/
theorem eAlgHom_monomial_eMultVec {N : ℕ} (κ : YoungDiagram) (hκ : κ.rowLen 0 ≤ N) :
    eAlgHom N (MvPolynomial.monomial (eMultVec κ N) (1 : F)) = eProd κ := by
  rw [eAlgHom, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp only [eMultVec, Finsupp.coe_equivFunOnFinite_symm]
  rw [Fin.prod_univ_eq_prod_range (fun i => (eFun (i + 1) : SymFun F) ^
    (κ.colLen i - κ.colLen (i + 1))) N]
  unfold eProd YoungDiagram.rowLens
  rw [List.map_map, prod_map_range']
  have hmaps : ∀ r ∈ Finset.range (κ.colLen 0), κ.rowLen r - 1 ∈ Finset.range N := by
    intro r hr
    have hr' := Finset.mem_range.1 hr
    have h1 : 0 < κ.rowLen r := by rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]; exact hr'
    have h2 := κ.rowLen_anti 0 r (Nat.zero_le _)
    simp only [Finset.mem_range]
    omega
  have hR : ∏ r ∈ Finset.range (κ.colLen 0), (eFun ∘ κ.rowLen) r =
      ∏ y ∈ Finset.range N, (eFun (y + 1) : SymFun F) ^ (κ.colLen y - κ.colLen (y + 1)) := by
    rw [← Finset.prod_fiberwise_of_maps_to hmaps]
    refine Finset.prod_congr rfl fun y _ => ?_
    rw [filter_rowLen_eq, Finset.prod_congr rfl (g := fun _ => (eFun (y + 1) : SymFun F)),
      Finset.prod_const, Nat.card_Ico]
    intro r hr
    have hr' := Finset.mem_Ico.1 hr
    have h1 : y < κ.rowLen r := by rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]; exact hr'.2
    have h2 : ¬ y + 1 < κ.rowLen r := by
      rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]; omega
    simp only [Function.comp]
    congr 1
    omega
  rw [hR]

theorem colLen_eq_zero_of_ge {κ : YoungDiagram} {j : ℕ} (h : κ.rowLen 0 ≤ j) :
    κ.colLen j = 0 := by
  by_contra hne
  have : (0, j) ∈ κ := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
  rw [mem_iff_lt_rowLen] at this
  omega

/-- The multiplicities of the parts determine a partition. -/
theorem eq_of_eMultVec_eq {N : ℕ} {κ τ : YoungDiagram} (hκ : κ.rowLen 0 ≤ N)
    (hτ : τ.rowLen 0 ≤ N) (h : eMultVec κ N = eMultVec τ N) : κ = τ := by
  have hd : ∀ i < N, κ.colLen i - κ.colLen (i + 1) = τ.colLen i - τ.colLen (i + 1) := by
    intro i hi
    have := congrArg (fun d : Fin N →₀ ℕ => d ⟨i, hi⟩) h
    simpa [eMultVec] using this
  have hc : ∀ m j, N - j = m → κ.colLen j = τ.colLen j := by
    intro m
    induction m with
    | zero =>
      intro j hj
      rw [colLen_eq_zero_of_ge (by omega), colLen_eq_zero_of_ge (by omega)]
    | succ m ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 := hd j (by omega)
      have h3 := κ.colLen_anti j (j + 1) (Nat.le_succ j)
      have h4 := τ.colLen_anti j (j + 1) (Nat.le_succ j)
      omega
  ext ⟨i, j⟩
  show (i, j) ∈ κ ↔ (i, j) ∈ τ
  rw [mem_iff_lt_colLen, mem_iff_lt_colLen, hc _ j rfl]

/-- `E_i ↦ e_{i+1}` is injective (Mathlib's `esymmAlgHom_injective`). -/
theorem eAlgHom_injective [CharZero F] (N : ℕ) :
    Function.Injective (eAlgHom N : MvPolynomial (Fin N) F → SymFun F) := by
  intro g₁ g₂ h
  have h3 : ((MvPolynomial.symmetricSubalgebra (Fin N) F).val.comp
        (MvPolynomial.esymmAlgHom (Fin N) F N)) g₁ =
      ((MvPolynomial.symmetricSubalgebra (Fin N) F).val.comp
        (MvPolynomial.esymmAlgHom (Fin N) F N)) g₂ := by
    rw [← toPoly_comp_eAlgHom]
    simp only [AlgHom.comp_apply, h]
  simp only [AlgHom.comp_apply] at h3
  exact MvPolynomial.esymmAlgHom_injective (σ := Fin N) (R := F) (n := N) (by simp)
    (Subtype.val_injective h3)

theorem rowLen_zero_le_size (κ : YoungDiagram) : κ.rowLen 0 ≤ κ.size := by
  rw [← colLen_transpose, ← size_transpose]
  exact length_le_size _

end M1

/-- If `P_ν = Σ_{κ ⊢ |ν|} a_κ e_κ`, then `d(ν; κ) = a_κ`. -/
theorem eCoeff_eq_of_eq_sum {P : YoungDiagram → SymFun QQt} {ν : YoungDiagram}
    {a : YoungDiagram → QQt} (h : P ν = ∑ κ ∈ partitionsOf ν.size, a κ • eProd κ)
    {κ : YoungDiagram} (hκ : κ ∈ partitionsOf ν.size) : eCoeff P ν κ = a κ := by
  classical
  have hmemP : ∀ σ : YoungDiagram, σ ∈ partitionsOf ν.size ↔ σ.size = ν.size := fun σ =>
    Set.Finite.mem_toFinset _
  set g : MvPolynomial (Fin ν.size) QQt :=
    ∑ τ ∈ partitionsOf ν.size, MvPolynomial.monomial (eMultVec τ ν.size) (a τ) with hg
  have hgP : eAlgHom ν.size g = P ν := by
    rw [hg, map_sum, h]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [show MvPolynomial.monomial (eMultVec τ ν.size) (a τ) =
        a τ • MvPolynomial.monomial (eMultVec τ ν.size) (1 : QQt) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul,
      eAlgHom_monomial_eMultVec τ (by rw [← (hmemP τ).1 hτ]; exact rowLen_zero_le_size τ)]
  unfold eCoeff
  rw [← hgP, Function.leftInverse_invFun (eAlgHom_injective ν.size) g, hg,
    MvPolynomial.coeff_sum, Finset.sum_eq_single κ]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl]
  · intro τ hτ hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    exact hne (eq_of_eMultVec_eq (by rw [← (hmemP τ).1 hτ]; exact rowLen_zero_le_size τ)
      (by rw [← (hmemP κ).1 hκ]; exact rowLen_zero_le_size κ) heq)
  · intro h'
    exact absurd hκ h'

/-- The dominance order is antisymmetric: `μ ≤ ν` and `ν ≤ μ` imply `μ = ν`. -/
theorem domLE_antisymm {μ ν : YoungDiagram} (h1 : μ.DomLE ν) (h2 : ν.DomLE μ) : μ = ν := by
  by_contra hne
  exact lt_asymm (domMeasure_lt h1 hne) (domMeasure_lt h2 (Ne.symm hne))

/-- **(M1), expansion.** `P_ν = Σ_κ d(ν; κ) e_κ`, the sum over the partitions `κ` of `|ν|`.
From `IsMacdonaldP` (homogeneity) and the injectivity of `eAlgHom`. -/
theorem eq_sum_eCoeff {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν : YoungDiagram) :
    P ν = ∑ κ ∈ partitionsOf ν.size, eCoeff P ν κ • eProd κ := by
  classical
  set N := ν.size with hN
  have hmemP : ∀ σ : YoungDiagram, σ ∈ partitionsOf N ↔ σ.size = N := fun σ =>
    Set.Finite.mem_toFinset _
  obtain ⟨c, hc⟩ := exists_eq_sum_of_triangular (d := N) (fun σ => eProd σ.transpose)
    (fun σ hσ => by
      have h := isHomogeneous_eProd (F := QQt) σ.transpose
      rwa [size_transpose, hσ] at h)
    (fun σ hσ => by
      unfold monCoeff
      exact macdonald1995_i_eq_2_3_e_transpose_coeff_self σ (hσ ▸ length_le_size σ))
    (fun σ μ hσ hμ hne => by
      by_contra hdom
      exact hne (macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero σ μ hμ hdom))
    (hP.homogeneous ν)
  have hsum : P ν = ∑ κ ∈ partitionsOf N, c κ.transpose • eProd κ := by
    rw [hc]
    refine Finset.sum_nbij' (fun σ => σ.transpose) (fun σ => σ.transpose) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      show σ.transpose ∈ partitionsOf N
      rw [hmemP] at hσ ⊢
      rw [size_transpose, hσ]
    · intro σ hσ
      show σ.transpose ∈ partitionsOf N
      rw [hmemP] at hσ ⊢
      rw [size_transpose, hσ]
    · intro σ _
      exact transpose_transpose σ
    · intro σ _
      exact transpose_transpose σ
    · intro σ _
      rw [transpose_transpose]
  rw [hsum]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [eCoeff_eq_of_eq_sum hsum hκ]

/-- **(M1), triangularity.** For a partition `κ` of `|ν|`, `d(ν; κ) = 0` unless `κ' ≤ ν` in
dominance order. From VI (4.7)(a) and I (2.3). -/
theorem eCoeff_eq_zero_of_not_domLE {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {ν κ : YoungDiagram} (hκ : κ.size = ν.size)
    (h : ¬ κ.transpose.DomLE ν) : eCoeff P ν κ = 0 := by
  classical
  set N := ν.size with hN
  have hmemP : ∀ σ : YoungDiagram, σ ∈ partitionsOf N ↔ σ.size = N := fun σ =>
    Set.Finite.mem_toFinset _
  by_contra hne
  -- a partition `κ₁` with `d(ν; κ₁) ≠ 0`, `κ₁' ≰ ν` and `κ₁'` maximal for `domMeasure`
  set T := (partitionsOf N).filter (fun τ => eCoeff P ν τ ≠ 0 ∧ ¬ τ.transpose.DomLE ν) with hT
  have hκT : κ ∈ T := Finset.mem_filter.2 ⟨(hmemP κ).2 hκ, hne, h⟩
  obtain ⟨κ₁, hκ₁T, hmax⟩ := T.exists_max_image (fun τ => τ.transpose.domMeasure) ⟨κ, hκT⟩
  obtain ⟨hκ₁P, hκ₁c, hκ₁d⟩ := (Finset.mem_filter.1 hκ₁T)
  have hκ₁N : κ₁.size = N := (hmemP κ₁).1 hκ₁P
  set σ₁ := κ₁.transpose with hσ₁
  have hσ₁N : σ₁.size = N := by rw [hσ₁, size_transpose, hκ₁N]
  have hcoef : monCoeff N σ₁ (P ν) = eCoeff P ν κ₁ := by
    rw [eq_sum_eCoeff hP ν, monCoeff_sum, Finset.sum_eq_single κ₁]
    · rw [monCoeff_smul, monCoeff, hσ₁, ← transpose_transpose κ₁, transpose_transpose,
        show eProd κ₁ = eProd κ₁.transpose.transpose by rw [transpose_transpose],
        macdonald1995_i_eq_2_3_e_transpose_coeff_self _ (le_of_le_of_eq (length_le_size σ₁) hσ₁N), mul_one]
    · intro τ hτ hτne
      rw [monCoeff_smul]
      by_cases hτc : eCoeff P ν τ = 0
      · rw [hτc, zero_mul]
      · rw [monCoeff, show eProd τ = eProd τ.transpose.transpose by rw [transpose_transpose],
          macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero _ _ (le_of_le_of_eq (length_le_size σ₁) hσ₁N),
          mul_zero]
        intro hdom
        by_cases hτd : τ.transpose.DomLE ν
        · exact hκ₁d (hdom.trans hτd)
        · have hτT : τ ∈ T := Finset.mem_filter.2 ⟨hτ, hτc, hτd⟩
          have hle := hmax τ hτT
          have hne' : σ₁ ≠ τ.transpose := fun heq => hτne (by
            rw [← transpose_transpose τ, ← heq, hσ₁, transpose_transpose])
          exact absurd hle (not_le.2 (domMeasure_lt hdom hne'))
    · intro h'
      exact absurd hκ₁P h'
  have hdom : σ₁.DomLE ν := hP.triangular ν σ₁ (le_of_le_of_eq (length_le_size σ₁) hσ₁N)
    (by rw [hcoef]; exact hκ₁c)
  exact hκ₁d hdom

/-- **(M1), leading coefficient.** For a family `P` with `IsMacdonaldP`, the coefficient
`d(ν; ν')` of `e_{ν'}` in `P_ν` is `1`. -/
theorem eCoeff_transpose_self {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν : YoungDiagram) : eCoeff P ν ν.transpose = 1 := by
  classical
  set N := ν.size with hN
  have hmemP : ∀ σ : YoungDiagram, σ ∈ partitionsOf N ↔ σ.size = N := fun σ =>
    Set.Finite.mem_toFinset _
  have h1 := hP.monic ν
  rw [eq_sum_eCoeff hP ν, monCoeff_sum, Finset.sum_eq_single ν.transpose] at h1
  · rw [monCoeff_smul, monCoeff, macdonald1995_i_eq_2_3_e_transpose_coeff_self _ (length_le_size ν),
      mul_one] at h1
    exact h1
  · intro τ hτ hτne
    rw [monCoeff_smul]
    by_cases hτc : eCoeff P ν τ = 0
    · rw [hτc, zero_mul]
    · have hτN : τ.size = N := (hmemP τ).1 hτ
      rw [monCoeff, show eProd τ = eProd τ.transpose.transpose by rw [transpose_transpose],
        macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero _ _ (length_le_size ν), mul_zero]
      intro hdom
      have hτd : τ.transpose.DomLE ν := by
        by_contra hτd
        exact hτc (eCoeff_eq_zero_of_not_domLE hP hτN hτd)
      apply hτne
      rw [← transpose_transpose τ, domLE_antisymm hτd hdom]
  · intro h'
    exact absurd ((hmemP _).2 (size_transpose ν)) h'

/-! ### Fewer variables -/

section M2

variable {F : Type*} [Field F]

/-- `x_i ↦ x_i` for `i < n` and `x_i ↦ 0` for `i ≥ n`. -/
def killHom (n N : ℕ) : MvPolynomial (Fin N) F →ₐ[F] MvPolynomial (Fin n) F :=
  MvPolynomial.aeval fun i : Fin N => if h : (i : ℕ) < n then MvPolynomial.X ⟨i, h⟩ else 0

/-- `f(x_1, …, x_n)` is `f(x_1, …, x_N)` with `x_{n+1} = ⋯ = x_N = 0`. -/
theorem killHom_toPoly {n N : ℕ} (hn : n ≤ N) (f : SymFun F) :
    killHom n N (toPoly N f) = toPoly n f := by
  have h : (killHom n N).comp (toPoly N) = (toPoly n : SymFun F →ₐ[F] _) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, toPoly, MvPolynomial.aeval_X, MvPolynomial.psum, map_sum,
      map_pow, killHom]
    set g : Fin N → MvPolynomial (Fin n) F :=
      fun i => (if h : (i : ℕ) < n then MvPolynomial.X ⟨i, h⟩ else 0) ^ (k : ℕ) with hg
    have e1 : ∀ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) F) ^ (k : ℕ) =
        g (Fin.castLE hn j) := fun j => by simp [hg]
    rw [Finset.sum_congr rfl fun j _ => e1 j]
    have e2 : ∑ j : Fin n, g (Fin.castLE hn j) =
        ∑ i ∈ Finset.univ.map ⟨Fin.castLE hn, Fin.castLE_injective hn⟩, g i := by
      rw [Finset.sum_map]
      rfl
    rw [e2]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hin : ¬ (i : ℕ) < n := by
      intro hlt
      apply hi
      exact Finset.mem_map.2 ⟨⟨i, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    simp only [hg, dif_neg hin]
    exact zero_pow k.ne_zero
  exact congrArg (fun φ => φ f) h

/-- For `n ≤ N`, the coefficient of `x^d` in `p(x_1, …, x_n, 0, …, 0)` is the coefficient in `p`
of `x^d` with `d` extended by zeros to `N` variables. -/
theorem coeff_killHom {n N : ℕ} (hn : n ≤ N) (p : MvPolynomial (Fin N) F) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff d (killHom n N p) =
      MvPolynomial.coeff (d.mapDomain (Fin.castLE hn)) p := by
  have hinj := Fin.castLE_injective hn
  induction p using MvPolynomial.induction_on generalizing d with
  | C a =>
    rw [killHom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C]
    congr 1
    apply propext
    constructor
    · intro h
      rw [← h, Finsupp.mapDomain_zero]
    · intro h
      apply Finsupp.mapDomain_injective hinj
      rw [Finsupp.mapDomain_zero, h]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq]
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.coeff_mul_X']
    by_cases hi : (i : ℕ) < n
    · have hkill : killHom n N (MvPolynomial.X i) =
          (MvPolynomial.X ⟨i, hi⟩ : MvPolynomial (Fin n) F) := by
        simp [killHom, hi]
      have hci : Fin.castLE hn ⟨i, hi⟩ = i := Fin.ext rfl
      rw [hkill, MvPolynomial.coeff_mul_X']
      have hval : (d.mapDomain (Fin.castLE hn)) i = d ⟨i, hi⟩ :=
        Finsupp.mapDomain_apply hinj d ⟨i, hi⟩
      have hsupp : (⟨i, hi⟩ : Fin n) ∈ d.support ↔ i ∈ (d.mapDomain (Fin.castLE hn)).support := by
        rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, hval]
      by_cases hd : (⟨i, hi⟩ : Fin n) ∈ d.support
      · rw [if_pos hd, if_pos (hsupp.1 hd), ih]
        congr 1
        have hle : Finsupp.single (⟨i, hi⟩ : Fin n) 1 ≤ d := by
          intro j
          rw [Finsupp.single_apply]
          split_ifs with h
          · subst h
            exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hd)
          · exact Nat.zero_le _
        conv_rhs => rw [← tsub_add_cancel_of_le hle]
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hci, add_tsub_cancel_right]
      · rw [if_neg hd, if_neg (fun h => hd (hsupp.2 h))]
    · have hkill : killHom n N (MvPolynomial.X i) = (0 : MvPolynomial (Fin n) F) := by
        simp [killHom, hi]
      rw [hkill, mul_zero, MvPolynomial.coeff_zero, if_neg]
      rw [Finsupp.mem_support_iff, not_not]
      apply Finsupp.mapDomain_notin_range
      rintro ⟨j, rfl⟩
      exact hi j.isLt

theorem mapDomain_expVec {n N : ℕ} (hn : n ≤ N) {ρ : YoungDiagram} (hρ : ρ.length ≤ n) :
    (expVec ρ n).mapDomain (Fin.castLE hn) = expVec ρ N := by
  ext i
  by_cases hi : (i : ℕ) < n
  · have hci : Fin.castLE hn ⟨i, hi⟩ = i := Fin.ext rfl
    rw [← hci, Finsupp.mapDomain_apply (Fin.castLE_injective hn)]
    simp [expVec]
  · rw [Finsupp.mapDomain_notin_range]
    · simp only [expVec, Finsupp.coe_equivFunOnFinite_symm]
      exact (rowLen_eq_zero_of_length_le (by omega)).symm
    · rintro ⟨j, rfl⟩
      exact hi j.isLt

/-- The coefficient of `x^ρ` in `f(x_1, …, x_n)` does not depend on `n ≥ ℓ(ρ)`. -/
theorem coeff_toPoly_expVec_eq {n N : ℕ} {ρ : YoungDiagram} (hn : ρ.length ≤ n)
    (hN : ρ.length ≤ N) (f : SymFun F) :
    MvPolynomial.coeff (expVec ρ n) (toPoly n f) =
      MvPolynomial.coeff (expVec ρ N) (toPoly N f) := by
  rcases le_total n N with h | h
  · rw [← killHom_toPoly h, coeff_killHom h, mapDomain_expVec h hn]
  · rw [← killHom_toPoly h, coeff_killHom h, mapDomain_expVec h hN]

end M2

/-- `μ ≤ λ` in dominance order implies `ℓ(λ) ≤ ℓ(μ)`. -/
theorem length_le_of_domLE {μ lam : YoungDiagram} (h : μ.DomLE lam) :
    lam.length ≤ μ.length := by
  by_contra hlt
  push_neg at hlt
  have h1 := h.2 μ.length
  rw [← size_eq_sum_rowLen] at h1
  have h2 : 0 < lam.rowLen μ.length := by
    rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
    exact hlt
  have h3 : ∑ i ∈ Finset.range (μ.length + 1), lam.rowLen i ≤ lam.size := by
    rw [size_eq_sum_rowLen]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hlt)
  rw [Finset.sum_range_succ] at h3
  have := h.1
  omega

/-- Triangularity in `n` variables: the coefficient of `x^ρ` in `P_σ(x_1, …, x_n)`, for
`ℓ(ρ) ≤ n`, is nonzero only for `ρ ≤ σ`. -/
theorem domLE_of_coeff_toPoly_P_ne_zero {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {n : ℕ} {σ ρ : YoungDiagram} (hρ : ρ.length ≤ n)
    (h : MvPolynomial.coeff (expVec ρ n) (toPoly n (P σ)) ≠ 0) : ρ.DomLE σ := by
  by_cases hρσ : ρ.length ≤ σ.size
  · rw [coeff_toPoly_expVec_eq hρ hρσ] at h
    exact hP.triangular σ ρ hρσ h
  · exfalso
    apply h
    apply MvPolynomial.IsHomogeneous.coeff_eq_zero (isHomogeneous_toPoly n (hP.homogeneous σ))
    rw [degree_expVec hρ]
    have := length_le_size ρ
    omega

/-- The coefficient of `x^σ` in `P_σ(x_1, …, x_n)` is `1` for `ℓ(σ) ≤ n`. -/
theorem coeff_toPoly_P_self_of_length_le {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {n : ℕ} {σ : YoungDiagram} (hσ : σ.length ≤ n) :
    MvPolynomial.coeff (expVec σ n) (toPoly n (P σ)) = 1 := by
  rw [coeff_toPoly_expVec_eq hσ (length_le_size σ)]
  exact hP.monic σ

/-- **(M2), first part** (Macdonald VI (4.10)): in `n` variables, `P_λ = 0` if `ℓ(λ) > n`.
From VI (4.7)(a). -/
theorem macdonald1995_vi_eq_4_10_p_eq_zero_few_variables {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {n : ℕ} {lam : YoungDiagram} (h : n < lam.length) : toPoly n (P lam) = 0 := by
  apply toPoly_eq_zero_of_monCoeff
  intro μ hμ
  by_contra hne
  have := length_le_of_domLE (domLE_of_coeff_toPoly_P_ne_zero hP hμ hne)
  omega

/-- **(M2), second part** (Macdonald VI, proof of (4.15)): in `n` variables, the `P_λ` with
`ℓ(λ) ≤ n` are linearly independent over `ℚ(q,t)`. -/
theorem linearIndependent_toPoly_P {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (n : ℕ) :
    LinearIndependent QQt
      (fun lam : {lam : YoungDiagram // lam.length ≤ n} => toPoly n (P lam.1)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  set s' := s.filter fun j => g j ≠ 0 with hs'
  have hiS : i ∈ s' := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨i₀, hi₀, hmax⟩ := s'.exists_max_image (fun j => j.1.domMeasure) ⟨i, hiS⟩
  obtain ⟨hi₀s, hgi₀⟩ := Finset.mem_filter.1 hi₀
  have hc := congrArg (MvPolynomial.coeff (expVec i₀.1 n)) hsum
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single i₀] at hc
  · rw [MvPolynomial.coeff_smul, coeff_toPoly_P_self_of_length_le hP i₀.2, smul_eq_mul,
      mul_one] at hc
    exact hgi₀ hc
  · intro j hj hji₀
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · rw [mul_eq_zero]
      right
      by_contra hne
      have hdom := domLE_of_coeff_toPoly_P_ne_zero hP i₀.2 hne
      have hj' : j ∈ s' := Finset.mem_filter.2 ⟨hj, hgj⟩
      have hle := hmax j hj'
      have hne' : i₀.1 ≠ j.1 := fun h => hji₀ (Subtype.ext h).symm
      exact absurd hle (not_le.2 (domMeasure_lt hdom hne'))
  · intro h'
    exact absurd hi₀s h'

/-- **The `P_λ` are a basis** (Macdonald VI (4.7)(a)): a homogeneous `f` of degree `d` is
`Σ_τ g_τ P_τ`, the sum over the partitions `τ` of `d`, with `g_τ = macPCoeff macQ macT P f τ`.
This is the expansion `P_μ P_ν = Σ_τ g^τ_{μν} P_τ` of `mw_rule.tex`. -/
theorem eq_sum_macPCoeff {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {f : SymFun QQt} {d : ℕ} (hf : IsHomogeneous f d) :
    f = ∑ τ ∈ partitionsOf d, macPCoeff macQ macT P f τ • P τ := by
  obtain ⟨c, hc⟩ := exists_eq_sum_of_triangular (d := d) P
    (fun σ hσ => hσ ▸ hP.homogeneous σ) (fun σ hσ => hσ ▸ hP.monic σ)
    (fun σ μ hσ hμ hne => hP.triangular σ μ (hσ ▸ hμ) (hσ ▸ hne)) hf
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [macPCoeff_eq_of_eq_sum hP hc hτ]

/-! ## Ingredients of the proof of Lemma 5.1 -/

/-! ### The reflection `reflPoly` -/

section Refl6b5

variable {F : Type*} [Field F] {n : ℕ}

theorem reflExp_apply (M : ℕ) (δ : Fin n →₀ ℕ) (i : Fin n) : reflExp n M δ i = M - δ i := rfl

theorem reflExp_le (M : ℕ) (δ : Fin n →₀ ℕ) (i : Fin n) : reflExp n M δ i ≤ M := by
  rw [reflExp_apply]; omega

theorem reflExp_reflExp {M : ℕ} {δ : Fin n →₀ ℕ} (h : ∀ i, δ i ≤ M) :
    reflExp n M (reflExp n M δ) = δ := by
  ext i
  simp only [reflExp_apply]
  have := h i
  omega

theorem reflExp_mapDomain (M : ℕ) (σ : Equiv.Perm (Fin n)) (δ : Fin n →₀ ℕ) :
    reflExp n M (δ.mapDomain σ) = (reflExp n M δ).mapDomain σ := by
  ext i
  simp only [reflExp_apply, Finsupp.mapDomain_equiv_apply]

theorem reflPoly_eq_sum (M : ℕ) (g : MvPolynomial (Fin n) F) :
    reflPoly n M g =
      (AddMonoidAlgebra.coeff g).sum fun δ c => MvPolynomial.monomial (reflExp n M δ) c := rfl

theorem reflPoly_zero (M : ℕ) : reflPoly n M (0 : MvPolynomial (Fin n) F) = 0 := by
  simp [reflPoly]

theorem reflPoly_add (M : ℕ) (f g : MvPolynomial (Fin n) F) :
    reflPoly n M (f + g) = reflPoly n M f + reflPoly n M g := by
  simp only [reflPoly_eq_sum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)

theorem reflPoly_smul (M : ℕ) (c : F) (g : MvPolynomial (Fin n) F) :
    reflPoly n M (c • g) = c • reflPoly n M g := by
  simp only [reflPoly_eq_sum, AddMonoidAlgebra.coeff_smul]
  rw [Finsupp.sum_smul_index' (fun _ => map_zero _), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun δ _ => map_smul _ c _

theorem reflPoly_sum {ι : Type*} (M : ℕ) (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) :
    reflPoly n M (∑ i ∈ s, f i) = ∑ i ∈ s, reflPoly n M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflPoly_zero]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, reflPoly_add, ih]

theorem reflPoly_monomial (M : ℕ) (α : Fin n →₀ ℕ) (a : F) :
    reflPoly n M (MvPolynomial.monomial α a) = MvPolynomial.monomial (reflExp n M α) a := by
  rw [reflPoly_eq_sum]
  exact MvPolynomial.sum_monomial_eq (map_zero _)

theorem expLE_iff {M : ℕ} {g : MvPolynomial (Fin n) F} :
    ExpLE M g ↔ ∀ δ, MvPolynomial.coeff δ g ≠ 0 → ∀ i, δ i ≤ M := by
  simp only [ExpLE, MvPolynomial.mem_support_iff]

theorem expLE_mono {M M' : ℕ} {g : MvPolynomial (Fin n) F} (hg : ExpLE M g) (h : M ≤ M') :
    ExpLE M' g := fun δ hδ i => (hg δ hδ i).trans h

theorem expLE_zero (M : ℕ) : ExpLE M (0 : MvPolynomial (Fin n) F) := by
  intro δ hδ
  simp at hδ

theorem expLE_add {M : ℕ} {f g : MvPolynomial (Fin n) F} (hf : ExpLE M f) (hg : ExpLE M g) :
    ExpLE M (f + g) := by
  rw [expLE_iff] at *
  intro δ hδ
  rw [MvPolynomial.coeff_add] at hδ
  by_cases h : MvPolynomial.coeff δ f = 0
  · rw [h, zero_add] at hδ
    exact hg δ hδ
  · exact hf δ h

theorem expLE_smul {M : ℕ} (c : F) {g : MvPolynomial (Fin n) F} (hg : ExpLE M g) :
    ExpLE M (c • g) := by
  rw [expLE_iff] at *
  intro δ hδ
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hδ
  exact hg δ (right_ne_zero_of_mul hδ)

theorem expLE_sum {ι : Type*} {M : ℕ} (s : Finset ι) {f : ι → MvPolynomial (Fin n) F}
    (hf : ∀ i ∈ s, ExpLE M (f i)) : ExpLE M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expLE_zero M
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha]
    exact expLE_add (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `ExpLE A f` and `ExpLE B g` give `ExpLE (A + B) (f g)`. -/
theorem expLE_mul {A B : ℕ} {f g : MvPolynomial (Fin n) F} (hf : ExpLE A f) (hg : ExpLE B g) :
    ExpLE (A + B) (f * g) := by
  intro δ hδ i
  by_contra hlt
  apply MvPolynomial.mem_support_iff.1 hδ
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hsum : x.1 i + x.2 i = δ i := by rw [← hx]; rfl
  by_cases h1 : x.1 i ≤ A
  · have h2 : ¬ x.2 i ≤ B := by omega
    rw [MvPolynomial.notMem_support_iff.1 (fun h => h2 (hg _ h i)), mul_zero]
  · rw [MvPolynomial.notMem_support_iff.1 (fun h => h1 (hf _ h i)), zero_mul]

theorem expLE_shiftOp {M : ℕ} (u : F) (I : Finset (Fin n)) {g : MvPolynomial (Fin n) F}
    (hg : ExpLE M g) : ExpLE M (shiftOp u I g) := by
  rw [expLE_iff] at *
  intro δ hδ
  rw [coeff_shiftOp] at hδ
  exact hg δ (right_ne_zero_of_mul hδ)

theorem expLE_reflPoly (M : ℕ) (g : MvPolynomial (Fin n) F) : ExpLE M (reflPoly n M g) := by
  intro γ hγ i
  by_contra hlt
  apply MvPolynomial.mem_support_iff.1 hγ
  unfold reflPoly
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun δ _ => ?_
  rw [MvPolynomial.coeff_monomial, if_neg]
  intro h
  apply hlt
  rw [← h]
  exact reflExp_le M δ i

/-- For `ExpLE M g`, the coefficient of `x^γ` in `(x_1⋯x_n)^M g(1/x)` is the coefficient of
`x^{M-γ}` in `g` when every `γ_i ≤ M`, and `0` otherwise. -/
theorem coeff_reflPoly_of_expLE {M : ℕ} {g : MvPolynomial (Fin n) F} (hg : ExpLE M g)
    (γ : Fin n →₀ ℕ) :
    MvPolynomial.coeff γ (reflPoly n M g) =
      if ∀ i, γ i ≤ M then MvPolynomial.coeff (reflExp n M γ) g else 0 := by
  unfold reflPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hγ
  · rw [Finset.sum_eq_single (reflExp n M γ)]
    · rw [if_pos (reflExp_reflExp hγ)]
    · intro δ hδ hne
      rw [if_neg]
      intro h
      apply hne
      rw [← h, reflExp_reflExp (hg δ hδ)]
    · intro hnot
      rw [if_pos (reflExp_reflExp hγ)]
      exact MvPolynomial.notMem_support_iff.1 hnot
  · refine Finset.sum_eq_zero fun δ _ => ?_
    rw [if_neg]
    intro h
    apply hγ
    intro i
    rw [← h]
    exact reflExp_le M δ i

/-- For `ExpLE M₁ f` and `ExpLE M₂ g`, `(x_1⋯x_n)^{M₁+M₂} (f g)(1/x)` is the product of
`(x_1⋯x_n)^{M₁} f(1/x)` and `(x_1⋯x_n)^{M₂} g(1/x)`. -/
theorem reflPoly_mul_of_expLE {M₁ M₂ : ℕ} {f g : MvPolynomial (Fin n) F} (hf : ExpLE M₁ f)
    (hg : ExpLE M₂ g) : reflPoly n (M₁ + M₂) (f * g) = reflPoly n M₁ f * reflPoly n M₂ g := by
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul_sum]
  rw [reflPoly_sum]
  conv_rhs => rw [reflPoly, reflPoly, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [reflPoly_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, reflPoly_monomial]
  have e : reflExp n (M₁ + M₂) (α + β) = reflExp n M₁ α + reflExp n M₂ β := by
    ext i
    simp only [reflExp_apply, Finsupp.add_apply]
    have h1 := hf α hα i
    have h2 := hg β hβ i
    omega
  rw [e]

/-- `(x_1⋯x_n)^M (T_{u,x_I} g)(1/x) = u^{M|I|} T_{u⁻¹,x_I} ((x_1⋯x_n)^M g(1/x))`. -/
theorem reflPoly_shiftOp {M : ℕ} {u : F} (hu : u ≠ 0) (I : Finset (Fin n))
    {g : MvPolynomial (Fin n) F} (hg : ExpLE M g) :
    reflPoly n M (shiftOp u I g) = (u ^ (M * I.card)) • shiftOp u⁻¹ I (reflPoly n M g) := by
  ext γ
  rw [MvPolynomial.coeff_smul, coeff_shiftOp, coeff_reflPoly_of_expLE (expLE_shiftOp u I hg),
    coeff_reflPoly_of_expLE hg, smul_eq_mul]
  split_ifs with hγ
  · rw [coeff_shiftOp, ← mul_assoc]
    congr 1
    have hsum : ∑ i ∈ I, reflExp n M γ i + ∑ i ∈ I, γ i = M * I.card := by
      rw [← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun i _ =>
          show reflExp n M γ i + γ i = M from Nat.sub_add_cancel (hγ i),
        Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hsum, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu), mul_one]
  · simp

/-- A symmetric polynomial has the same coefficient at `x^d` and at the permuted monomial
`x^{d ∘ σ⁻¹}` (`d.mapDomain σ`), for every permutation `σ` of the variables. -/
theorem coeff_mapDomain_of_isSymmetric {p : MvPolynomial (Fin n) F} (hp : p.IsSymmetric)
    (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) :
    MvPolynomial.coeff (d.mapDomain σ) p = MvPolynomial.coeff d p := by
  conv_lhs => rw [← hp σ]
  exact MvPolynomial.coeff_rename_mapDomain σ σ.injective p d

theorem isSymmetric_of_coeff {p : MvPolynomial (Fin n) F}
    (h : ∀ (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ),
      MvPolynomial.coeff (d.mapDomain σ) p = MvPolynomial.coeff d p) : p.IsSymmetric := by
  intro σ
  ext e
  obtain ⟨d, rfl⟩ : ∃ d : Fin n →₀ ℕ, e = d.mapDomain σ :=
    ⟨e.mapDomain σ.symm, by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]⟩
  rw [MvPolynomial.coeff_rename_mapDomain σ σ.injective, h]

theorem isSymmetric_reflPoly {M : ℕ} {g : MvPolynomial (Fin n) F} (hg : g.IsSymmetric)
    (hgM : ExpLE M g) : (reflPoly n M g).IsSymmetric := by
  refine isSymmetric_of_coeff fun σ d => ?_
  rw [coeff_reflPoly_of_expLE hgM, coeff_reflPoly_of_expLE hgM, reflExp_mapDomain,
    coeff_mapDomain_of_isSymmetric hg]
  congr 1
  simp only [Finsupp.mapDomain_equiv_apply, eq_iff_iff]
  constructor
  · intro h i
    simpa using h (σ i)
  · intro h i
    exact h _

end Refl6b5

/-! ### `a_δ` and `D_n^r` under the reflection -/

section Vand6b5

variable {F : Type*} [Field F] {n : ℕ}

open MvPolynomial

theorem expLE_vandermondeProd : ExpLE (n - 1) (vandermondeProd n F) := by
  intro δ hδ i
  obtain ⟨w, hw⟩ := exists_perm_of_coeff_vandermondeProd_ne_zero (mem_support_iff.1 hδ)
  rw [hw i, rhoVec_apply]
  omega

theorem leibnizExp_mul_revPerm_eq_iff (σ : Equiv.Perm (Fin n)) {γ : Fin n →₀ ℕ}
    (hγ : ∀ i, γ i ≤ n - 1) :
    leibnizExp (σ * Fin.revPerm) = γ ↔ leibnizExp σ = reflExp n (n - 1) γ := by
  simp only [Finsupp.ext_iff, leibnizExp, Finsupp.coe_equivFunOnFinite_symm,
    reflExp_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.val_rev]
  constructor
  · intro h k
    have h1 := h k
    have h2 := (σ.symm k).isLt
    omega
  · intro h k
    have h1 := h k
    have h2 := (σ.symm k).isLt
    have h3 := hγ k
    omega

/-- `(x_1⋯x_n)^{n-1} a_δ(1/x) = sign(w_0) a_δ`, with `w_0 = Fin.revPerm` the reversal of
`Fin n`. -/
theorem reflPoly_vandermondeProd :
    reflPoly n (n - 1) (vandermondeProd n F) =
      (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : F)) • vandermondeProd n F := by
  ext γ
  rw [coeff_reflPoly_of_expLE expLE_vandermondeProd, coeff_smul, smul_eq_mul]
  split_ifs with hγ
  · rw [coeff_vandermondeProd, coeff_vandermondeProd, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun σ => ?_
    rw [show (Equiv.mulRight Fin.revPerm) σ = σ * Fin.revPerm from rfl]
    have hiff := leibnizExp_mul_revPerm_eq_iff σ hγ
    have hs : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : F) *
        ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : F) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    rw [Equiv.Perm.sign_mul]
    by_cases h : leibnizExp σ = reflExp n (n - 1) γ
    · rw [if_pos h, if_pos (hiff.2 h)]
      simp only [zsmul_eq_mul, mul_one, Units.val_mul, Int.cast_mul]
      linear_combination (-(((Equiv.Perm.sign σ : ℤ) : F))) * hs
    · rw [if_neg h, if_neg fun h' => h (hiff.1 h')]
      simp
  · have h0 : coeff γ (vandermondeProd n F) = 0 := by
      by_contra hne
      exact hγ (expLE_vandermondeProd γ (mem_support_iff.2 hne))
    rw [h0, mul_zero]

theorem expLE_macDNum {r M : ℕ} (q t : F) {g : MvPolynomial (Fin n) F} (hgM : ExpLE M g) :
    ExpLE (M + (n - 1)) (macDNum n r q t g) := by
  unfold macDNum
  refine expLE_sum _ fun I _ => ?_
  rw [add_comm]
  exact expLE_mul (expLE_shiftOp _ _ expLE_vandermondeProd) (expLE_shiftOp _ _ hgM)

/-- `D_n^r` (`macD`) does not raise the exponents of a symmetric polynomial: if every exponent
of every monomial of the symmetric polynomial `g` is at most `M`, the same holds for `D_n^r g`.
This makes the right side of `macD_reflPoly` meaningful. -/
theorem expLE_macD {r M : ℕ} {q t : F} {g : MvPolynomial (Fin n) F} (hg : g.IsSymmetric)
    (hgM : ExpLE M g) : ExpLE M (macD n r q t g) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    intro δ _ i
    exact i.elim0
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set D := macD (k + 1) r q t g with hDdef
  have hD := macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (r := r) (q := q) (t := t) hg
  have hDs : D.IsSymmetric := macdonald1995_vi_sec_3_macd_preserves_symmetric hg
  have hN := expLE_macDNum (r := r) q t hgM
  intro e hesupp i
  by_contra hlt
  push_neg at hlt
  set e' := e.mapDomain (Equiv.swap 0 i) with hedef
  have hed0 : e' 0 = e i := by
    rw [hedef, Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have heds : e' ∈ D.support := by
    rw [mem_support_iff, hedef, coeff_mapDomain_of_isSymmetric hDs]
    exact mem_support_iff.1 hesupp
  have hdegD : M + 1 ≤ degreeOf 0 D := by
    have := monomial_le_degreeOf 0 heds
    omega
  have hdega : k ≤ degreeOf 0 (vandermondeProd (k + 1) F) := by
    have h1 := monomial_le_degreeOf (0 : Fin (k + 1))
      (mem_support_iff.2 (coeff_rhoVec_vandermondeProd_ne_zero (n := k + 1) (F := F)))
    rw [rhoVec_apply] at h1
    simpa using h1
  have hDne : D ≠ 0 := by
    intro h0
    rw [h0] at heds
    simp at heds
  have hmul : degreeOf 0 (vandermondeProd (k + 1) F * D) =
      degreeOf 0 (vandermondeProd (k + 1) F) + degreeOf 0 D := by
    rw [← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, ← natDegree_finSuccEquiv, map_mul,
      Polynomial.natDegree_mul]
    · exact (map_ne_zero_iff _ (finSuccEquiv F k).injective).2 vandermondeProd_ne_zero
    · exact (map_ne_zero_iff _ (finSuccEquiv F k).injective).2 hDne
  have hdegN : degreeOf 0 (macDNum (k + 1) r q t g) ≤ M + k := by
    rw [degreeOf_le_iff]
    intro d hd
    have := hN d hd 0
    simpa using this
  rw [hD] at hmul
  omega

end Vand6b5

/-! ### Symmetric polynomials by partitions -/

section Sort6b5

variable {F : Type*} [Field F] {n : ℕ}

open MvPolynomial

/-- Every exponent vector is a rearrangement of the row vector of a partition with at most `n`
rows. -/
theorem exists_sort (d : Fin n →₀ ℕ) :
    ∃ (μ : YoungDiagram) (σ : Equiv.Perm (Fin n)), μ.length ≤ n ∧ d = (expVec μ n).mapDomain σ := by
  set σ := Tuple.sort (fun i => OrderDual.toDual (d i))
  have hanti : Antitone (fun i => d (σ i)) :=
    monotone_toDual_comp_iff.1 (Tuple.monotone_sort (fun i => OrderDual.toDual (d i)))
  refine ⟨YoungDiagram.ofAntitone (fun i => d (σ i)) hanti, σ,
    YoungDiagram.length_ofAntitone_le _ _, ?_⟩
  ext j
  obtain ⟨a, rfl⟩ := σ.surjective j
  rw [Finsupp.mapDomain_apply σ.injective, YoungDiagram.expVec_ofAntitone]
  simp

/-- A symmetric polynomial whose monomials `x^μ`, `μ` a partition, have `μ_0 ≤ M` has
`ExpLE M`. -/
theorem expLE_of_isSymmetric {M : ℕ} {p : MvPolynomial (Fin n) F} (hp : p.IsSymmetric)
    (h : ∀ μ : YoungDiagram, μ.length ≤ n → coeff (expVec μ n) p ≠ 0 → μ.rowLen 0 ≤ M) :
    ExpLE M p := by
  intro d hd i
  obtain ⟨μ, σ, hμ, rfl⟩ := exists_sort d
  rw [mem_support_iff, coeff_mapDomain_of_isSymmetric hp] at hd
  have h1 := h μ hμ hd
  rw [Finsupp.mapDomain_equiv_apply]
  exact (μ.rowLen_anti 0 _ (Nat.zero_le _)).trans h1

/-- A symmetric polynomial is the sum of `c_τ m_τ` over a finite set of partitions `τ` that
contains every `τ` with `ℓ(τ) ≤ n` and `c_τ ≠ 0`, with `c_τ` the coefficient of `x^τ`. -/
theorem eq_sum_msymmPoly {p : MvPolynomial (Fin n) F} (hp : p.IsSymmetric)
    (T : Finset YoungDiagram) (hT : ∀ τ ∈ T, τ.length ≤ n)
    (hT' : ∀ τ : YoungDiagram, τ.length ≤ n → coeff (expVec τ n) p ≠ 0 → τ ∈ T) :
    p = ∑ τ ∈ T, coeff (expVec τ n) p • (msymmPoly n τ : MvPolynomial (Fin n) F) := by
  classical
  ext d
  obtain ⟨μ, σ, hμ, rfl⟩ := exists_sort d
  rw [coeff_mapDomain_of_isSymmetric hp, coeff_sum]
  simp only [coeff_smul, coeff_msymmPoly, mapDomain_mem_orbit_iff, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  have horb : ∀ τ ∈ T, (expVec μ n ∈ orbit n τ ↔ μ = τ) := by
    intro τ hτ
    constructor
    · intro h
      exact eq_of_expVec_mem_orbit (hT τ hτ) hμ h
    · rintro rfl
      exact expVec_mem_orbit n μ
  rw [Finset.sum_congr rfl fun τ hτ => if_congr (horb τ hτ) rfl rfl]
  by_cases hμT : μ ∈ T
  · rw [Finset.sum_ite_eq]
    rw [if_pos hμT]
  · rw [Finset.sum_ite_eq, if_neg hμT]
    by_contra hne
    exact hμT (hT' μ hμ hne)

/-- `D_n^r` of a linear combination of symmetric polynomials. -/
theorem macD_sum_smul {ι : Type*} {r : ℕ} {q t : F} (s : Finset ι) (c : ι → F)
    (f : ι → MvPolynomial (Fin n) F) (hf : ∀ i ∈ s, (f i).IsSymmetric) :
    macD n r q t (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • macD n r q t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply macD_eq_of_mul_eq IsSymmetric.zero
    simp [macDNum]
  | @insert a s ha ih =>
    have hs : (∑ i ∈ s, c i • f i).IsSymmetric := by
      refine Finset.sum_induction _ IsSymmetric (fun _ _ => IsSymmetric.add) IsSymmetric.zero
        fun i hi => (hf i (Finset.mem_insert_of_mem hi)).smul _
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      macD_add ((hf _ (Finset.mem_insert_self _ _)).smul _) hs,
      macD_smul _ (hf _ (Finset.mem_insert_self _ _)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem macDNum_sub (r : ℕ) (q t : F) (f g : MvPolynomial (Fin n) F) :
    macDNum n r q t (f - g) = macDNum n r q t f - macDNum n r q t g := by
  unfold macDNum
  rw [← Finset.sum_sub_distrib]
  simp only [map_sub, mul_sub]

end Sort6b5

/-! ### The complement `σ^c` -/

section Compl6b5

variable {n : ℕ}

/-- Two partitions with at most `n` rows that agree in the rows `i < n` are equal. -/
theorem ext_of_rowLen_lt {μ ν : YoungDiagram} (hμ : μ.length ≤ n) (hν : ν.length ≤ n)
    (h : ∀ i < n, μ.rowLen i = ν.rowLen i) : μ = ν := by
  ext ⟨i, j⟩
  show (i, j) ∈ μ ↔ (i, j) ∈ ν
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  by_cases hi : i < n
  · rw [h i hi]
  · rw [rowLen_eq_zero_of_length_le (by omega), rowLen_eq_zero_of_length_le (by omega)]

theorem rowLen_complDiagram {σ : YoungDiagram} {M i : ℕ} (hi : i < n) :
    (complDiagram σ n M).rowLen i = M - σ.rowLen (n - 1 - i) :=
  rowLen_ofAntitone _ _ ⟨i, hi⟩

theorem length_complDiagram_le (σ : YoungDiagram) (M : ℕ) : (complDiagram σ n M).length ≤ n :=
  length_ofAntitone_le _ _

theorem rowLen_complDiagram_le (σ : YoungDiagram) (M i : ℕ) :
    (complDiagram σ n M).rowLen i ≤ M := by
  by_cases hi : i < n
  · rw [rowLen_complDiagram hi]; omega
  · rw [rowLen_eq_zero_of_length_le ((length_complDiagram_le σ M).trans (by omega))]
    exact Nat.zero_le _

theorem rowLen_le_of_rowLen_zero_le {σ : YoungDiagram} {M : ℕ} (hM : σ.rowLen 0 ≤ M) (i : ℕ) :
    σ.rowLen i ≤ M :=
  (σ.rowLen_anti 0 i (Nat.zero_le _)).trans hM

theorem complDiagram_complDiagram {σ : YoungDiagram} {M : ℕ} (hσ : σ.length ≤ n)
    (hM : σ.rowLen 0 ≤ M) : complDiagram (complDiagram σ n M) n M = σ := by
  refine ext_of_rowLen_lt (length_complDiagram_le _ _) hσ fun i hi => ?_
  rw [rowLen_complDiagram hi, rowLen_complDiagram (by omega),
    show n - 1 - (n - 1 - i) = i by omega]
  have := rowLen_le_of_rowLen_zero_le hM i
  omega

/-- For `ℓ(σ) ≤ n` and `σ_0 ≤ M`, the complement `σ^c` of `σ` in the rectangle `(M^n)` satisfies
`|σ^c| + |σ| = nM`. -/
theorem size_complDiagram {σ : YoungDiagram} {M : ℕ} (hσ : σ.length ≤ n)
    (hM : σ.rowLen 0 ≤ M) : (complDiagram σ n M).size + σ.size = n * M := by
  have hterm : ∀ i ∈ Finset.range n,
      (complDiagram σ n M).rowLen i + σ.rowLen (n - 1 - i) = M := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [rowLen_complDiagram hi]
    exact Nat.sub_add_cancel (rowLen_le_of_rowLen_zero_le hM _)
  rw [size_eq_sum_range (complDiagram σ n M) (length_complDiagram_le σ M),
    size_eq_sum_range σ hσ, ← Finset.sum_range_reflect (fun i => σ.rowLen i) n,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The partial sums of `σ^c`: for `k ≤ n`,
`(σ^c_0 + ⋯ + σ^c_{k-1}) + |σ| = kM + (σ_0 + ⋯ + σ_{n-k-1})`. -/
theorem sum_range_complDiagram {σ : YoungDiagram} {M : ℕ} (hσ : σ.length ≤ n)
    (hM : σ.rowLen 0 ≤ M) {k : ℕ} (hk : k ≤ n) :
    ∑ i ∈ Finset.range k, (complDiagram σ n M).rowLen i + σ.size =
      k * M + ∑ i ∈ Finset.range (n - k), σ.rowLen i := by
  have h1 : σ.size = ∑ i ∈ Finset.range (n - k), σ.rowLen i +
      ∑ i ∈ Finset.range k, σ.rowLen (n - 1 - i) := by
    have h2 := Finset.sum_range_add (fun i => σ.rowLen i) (n - k) k
    rw [Nat.sub_add_cancel hk] at h2
    rw [size_eq_sum_range σ hσ, h2]
    congr 1
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    show σ.rowLen (n - k + (k - 1 - i)) = σ.rowLen (n - 1 - i)
    congr 1
    omega
  have hterm : ∀ i ∈ Finset.range k,
      (complDiagram σ n M).rowLen i + σ.rowLen (n - 1 - i) = M := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [rowLen_complDiagram (show i < n by omega)]
    exact Nat.sub_add_cancel (rowLen_le_of_rowLen_zero_le hM _)
  rw [h1, ← add_assoc, add_comm _ (∑ i ∈ Finset.range (n - k), σ.rowLen i), add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl hterm,
    Finset.sum_const, Finset.card_range, smul_eq_mul, add_comm]

/-- The row vector of `σ^c` is the reversal of `M - (σ_0, …, σ_{n-1})`. -/
theorem expVec_complDiagram (σ : YoungDiagram) (M : ℕ) :
    expVec (complDiagram σ n M) n = (reflExp n M (expVec σ n)).mapDomain Fin.revPerm := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply, reflExp_apply]
  simp only [expVec, Finsupp.coe_equivFunOnFinite_symm, Fin.revPerm_symm,
    Fin.revPerm_apply, Fin.val_rev]
  rw [rowLen_complDiagram i.isLt]
  congr 2
  omega

theorem expLE_msymmPoly {F : Type*} [Field F] {M : ℕ} {ρ : YoungDiagram}
    (hM : ρ.rowLen 0 ≤ M) : ExpLE M (msymmPoly n ρ : MvPolynomial (Fin n) F) := by
  intro δ hδ i
  rw [MvPolynomial.mem_support_iff, coeff_msymmPoly] at hδ
  split_ifs at hδ with h
  · obtain ⟨σ, rfl⟩ := mem_orbit.1 h
    rw [Finsupp.mapDomain_equiv_apply]
    exact rowLen_le_of_rowLen_zero_le hM _
  · exact absurd rfl hδ

end Compl6b5

/-! ### Change of coefficients -/

section Map6b5

variable {F F' : Type*} [Field F] [Field F'] {n : ℕ}

open MvPolynomial

/-- A ring homomorphism `ι` applied to the coefficients commutes with `T_{u, x_I}`:
`ι(T_{u, x_I} p) = T_{ι(u), x_I} ι(p)`. -/
theorem map_shiftOp (ι : F →+* F') (u : F) (I : Finset (Fin n)) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.map ι (shiftOp u I p) = shiftOp (ι u) I (MvPolynomial.map ι p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show shiftOp u I (C a) = C a from (shiftOp u I).commutes a, map_C,
      show shiftOp (ι u) I (C (ι a)) = C (ι a) from (shiftOp (ι u) I).commutes (ι a)]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_X, map_mul, shiftOp_X, shiftOp_X]
    split_ifs <;> simp

theorem map_coeffs_vandermondeProd (ι : F →+* F') :
    MvPolynomial.map ι (vandermondeProd n F) = vandermondeProd n F' := by
  simp [vandermondeProd, map_prod]

/-- A ring homomorphism `ι` applied to the coefficients sends the numerator `a_δ D_n^r f`
(`macDNum`) at `(q, t)` to the numerator at `(ι q, ι t)` of `ι(f)`. -/
theorem map_macDNum (ι : F →+* F') (r : ℕ) (q t : F) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.map ι (macDNum n r q t f) = macDNum n r (ι q) (ι t) (MvPolynomial.map ι f) := by
  simp only [macDNum, map_sum, map_mul, map_shiftOp, map_coeffs_vandermondeProd]

theorem map_macEigen (ι : F →+* F') (q t : F) (d : ℕ) (lam : YoungDiagram) :
    ι (macEigen q t d lam) = macEigen (ι q) (ι t) d lam := by
  simp [macEigen, map_sum, map_mul, map_pow]

end Map6b5

/-- **(c) Triangularity in `n` variables** (Macdonald VI (4.7)(a)): for `ℓ(σ) ≤ n`, the
coefficient of `x^σ` in `P_σ(x_1, …, x_n)` is `1`. -/
theorem coeff_toPoly_P_self {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {n : ℕ} {σ : YoungDiagram} (hσ : σ.length ≤ n) :
    MvPolynomial.coeff (expVec σ n) (toPoly n (P σ)) = 1 :=
  coeff_toPoly_P_self_of_length_le hP hσ

/-- **(c) Triangularity in `n` variables**: for a partition `ρ` with `ℓ(ρ) ≤ n`, the coefficient of
`x^ρ` in `P_σ(x_1, …, x_n)` is `0` unless `ρ ≤ σ` in dominance order. -/
theorem coeff_toPoly_P_eq_zero {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {n : ℕ} {σ ρ : YoungDiagram} (hρ : ρ.length ≤ n) (h : ¬ ρ.DomLE σ) :
    MvPolynomial.coeff (expVec ρ n) (toPoly n (P σ)) = 0 := by
  by_contra hne
  exact h (domLE_of_coeff_toPoly_P_ne_zero hP hρ hne)

/-- **(c) Exponents**: every exponent of every monomial of `P_σ(x_1, …, x_n)` is at most `σ_0`
(the largest part). -/
theorem expLE_toPoly_P {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {n : ℕ} (σ : YoungDiagram) : ExpLE (σ.rowLen 0) (toPoly n (P σ)) := by
  refine expLE_of_isSymmetric (toPoly_isSymmetric n _) fun μ hμ hne => ?_
  have h1 := (domLE_of_coeff_toPoly_P_ne_zero hP hμ hne).2 1
  simpa using h1

/-- **(a) Conjugation of `D_n^1` (`macD n 1`) by `x ↦ 1/x`** (proof of Lemma 5.1). For
`q, t ≠ 0` and a symmetric `g` with exponents at most `M`, with `D̃ = D_n^1` at `(q⁻¹, t⁻¹)`:
`D̃ ((x_1⋯x_n)^M g(1/x)) = q^{-M} t^{1-n} (x_1⋯x_n)^M (D_n^1 g)(1/x)`. This is
`θ D θ^{-1} = t^{n-1} D̃` together with
`T_{q⁻¹, x_i} (x_1⋯x_n)^M = q^{-M} (x_1⋯x_n)^M T_{q⁻¹, x_i}`. -/
theorem macD_reflPoly {F : Type*} [Field F] {n M : ℕ} {q t : F} (hq : q ≠ 0) (ht : t ≠ 0)
    {g : MvPolynomial (Fin n) F} (hg : g.IsSymmetric) (hgM : ExpLE M g) :
    macD n 1 q⁻¹ t⁻¹ (reflPoly n M g) =
      ((q ^ M)⁻¹ * (t ^ (n - 1))⁻¹) • reflPoly n M (macD n 1 q t g) := by
  set ε : F := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : F) with hε
  have hs : ε * ε = 1 := by
    rw [hε, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  set D := macD n 1 q t g with hDdef
  have hD := macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (r := 1) (q := q) (t := t) hg
  have hDM : ExpLE M D := expLE_macD hg hgM
  apply macD_eq_of_mul_eq (isSymmetric_reflPoly hg hgM)
  have h1 : reflPoly n ((n - 1) + M) (MvPolynomial.vandermondeProd n F * D) =
      ε • MvPolynomial.vandermondeProd n F * reflPoly n M D := by
    rw [reflPoly_mul_of_expLE expLE_vandermondeProd hDM, reflPoly_vandermondeProd]
  have h2 : reflPoly n ((n - 1) + M) (macDNum n 1 q t g) =
      (t ^ (n - 1) * q ^ M * ε) • macDNum n 1 q⁻¹ t⁻¹ (reflPoly n M g) := by
    unfold macDNum
    rw [reflPoly_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    have hcard : I.card = 1 := (Finset.mem_powersetCard.1 hI).2
    rw [reflPoly_mul_of_expLE (expLE_shiftOp _ _ expLE_vandermondeProd) (expLE_shiftOp _ _ hgM),
      reflPoly_shiftOp ht I expLE_vandermondeProd, reflPoly_shiftOp hq I hgM,
      reflPoly_vandermondeProd, hcard, mul_one, mul_one, map_smul]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul]
    ring
  rw [hD] at h1
  rw [h1] at h2
  have hscal : (q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ * ε * (t ^ (n - 1) * q ^ M * ε) = 1 := by
    rw [show (q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ * ε * (t ^ (n - 1) * q ^ M * ε) =
        (ε * ε) * ((q ^ M)⁻¹ * q ^ M) * ((t ^ (n - 1))⁻¹ * t ^ (n - 1)) by ring, hs,
      inv_mul_cancel₀ (pow_ne_zero _ hq), inv_mul_cancel₀ (pow_ne_zero _ ht)]
    ring
  have hscal2 : (q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ * ε * ε = (q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ := by
    rw [mul_assoc _ ε ε, hs, mul_one]
  calc MvPolynomial.vandermondeProd n F * (((q ^ M)⁻¹ * (t ^ (n - 1))⁻¹) • reflPoly n M D)
      = ((q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ * ε) •
          (ε • MvPolynomial.vandermondeProd n F * reflPoly n M D) := by
        rw [smul_mul_assoc, smul_smul, hscal2, mul_smul_comm]
    _ = ((q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ * ε) •
          ((t ^ (n - 1) * q ^ M * ε) • macDNum n 1 q⁻¹ t⁻¹ (reflPoly n M g)) := by rw [h2]
    _ = macDNum n 1 q⁻¹ t⁻¹ (reflPoly n M g) := by rw [smul_smul, hscal, one_smul]

/-- **Naturality of `D_n^r`** (`macD n r`; the note's `D_n^1` is the case `r = 1`) under a
homomorphism of fields `ι` applied to the coefficients: for symmetric `f`,
`ι(D_n^r(q, t) f) = D_n^r(ι q, ι t) ι(f)`. -/
theorem map_macD {F F' : Type*} [Field F] [Field F'] (ι : F →+* F') {n r : ℕ} {q t : F}
    {f : MvPolynomial (Fin n) F} (hf : f.IsSymmetric) :
    MvPolynomial.map ι (macD n r q t f) = macD n r (ι q) (ι t) (MvPolynomial.map ι f) := by
  symm
  apply macD_eq_of_mul_eq (hf.map ι)
  rw [← map_coeffs_vandermondeProd ι, ← map_mul, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf, map_macDNum]

/-- **(b) VI (4.15) at `(q⁻¹, t⁻¹)`.** For `ℓ(λ) ≤ n`, with `D_n^1 = macD n 1`,
`D_n^1(q⁻¹, t⁻¹) P_λ = (Σ_{i=1}^n q^{-λ_i} t^{-(n-i)}) P_λ`. From `macdonald1995_vi_eq_4_15_d1_eigenvalue`, `map_macD` with
the inversion `ι` of `ℚ(q,t)` (`exists_inversion`), `toPoly_map` and VI (4.14)(iv)
(`macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion`). -/
theorem macD_toPoly_P_inv (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {n : ℕ} {lam : YoungDiagram} (hlam : lam.length ≤ n) :
    macD n 1 macQ⁻¹ macT⁻¹ (toPoly n (P lam)) =
      macEigen macQ⁻¹ macT⁻¹ n lam • toPoly n (P lam) := by
  obtain ⟨ι, hιq, hιt⟩ := exists_inversion
  have h := congrArg (MvPolynomial.map ι) (hE P hP n lam hlam)
  have hfix : MvPolynomial.map ι (toPoly n (P lam)) = toPoly n (P lam) := by
    rw [← toPoly_map, macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion ι hιq hιt hP]
  rw [map_macD ι (toPoly_isSymmetric n _), hfix, hιq, hιt, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.map_C, hfix, map_macEigen, hιq, hιt, ← MvPolynomial.smul_eq_C_mul] at h
  exact h

/-- **(d) Distinct eigenvalues** (Macdonald VI (3.10), p. 317, where they are called "visibly all
distinct") in `n` variables: for partitions `λ ≠ μ` of length at most `n`,
`Σ_{i=1}^n q^{λ_i} t^{n-i} ≠ Σ_{i=1}^n q^{μ_i} t^{n-i}`. This generalizes
`macdonald1995_vi_sec_3_eigenvalues_distinct`, which is the case `n = |λ| = |μ|`. -/
theorem macdonald1995_vi_eq_3_10_eigenvalues_distinct {n : ℕ} {lam μ : YoungDiagram} (hlam : lam.length ≤ n)
    (hμ : μ.length ≤ n) (hne : lam ≠ μ) : macEigen macQ macT n lam ≠ macEigen macQ macT n μ := by
  intro h
  apply hne
  have hP : eigenPoly n lam = eigenPoly n μ := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    rw [← macEigen_eq_algebraMap, ← macEigen_eq_algebraMap, h]
  have hrow : ∀ i : Fin n, lam.rowLen i = μ.rowLen i := by
    intro i
    have h1 := congrArg
      (MvPolynomial.coeff (Finsupp.single 0 (lam.rowLen i) + Finsupp.single 1 (n - 1 - i))) hP
    rw [coeff_eigenPoly, coeff_eigenPoly, if_pos rfl] at h1
    split_ifs at h1 with h2
    · exact h2.symm
    · exact absurd h1 one_ne_zero
  refine YoungDiagram.expVec_injOn (N := n) hlam hμ ?_
  ext i
  simp [expVec, hrow]

/-- **(d) Distinct eigenvalues at `(q⁻¹, t⁻¹)`**: for partitions `λ ≠ μ` of length at most `n`,
`Σ_{i=1}^n q^{-λ_i} t^{-(n-i)} ≠ Σ_{i=1}^n q^{-μ_i} t^{-(n-i)}`, by the inversion of
`ℚ(q,t)`. -/
theorem macEigen_inv_ne_of_length_le {n : ℕ} {lam μ : YoungDiagram} (hlam : lam.length ≤ n)
    (hμ : μ.length ≤ n) (hne : lam ≠ μ) :
    macEigen macQ⁻¹ macT⁻¹ n lam ≠ macEigen macQ⁻¹ macT⁻¹ n μ := by
  obtain ⟨ι, hιq, hιt⟩ := exists_inversion
  intro h
  apply macdonald1995_vi_eq_3_10_eigenvalues_distinct hlam hμ hne
  apply ι.injective
  rw [map_macEigen, map_macEigen, hιq, hιt, h]

/-- **The eigenvalue of `σ^c`** (third display of the proof of Lemma 5.1): for the largest
part `σ_0 ≤ M` (rows from `0`),
`q^{-M} t^{1-n} Σ_{i<n} q^{σ_i} t^{n-1-i} = Σ_{i<n} (q⁻¹)^{σ^c_i} (t⁻¹)^{n-1-i}`, for `q, t ≠ 0`
in any field. -/
theorem macEigen_complDiagram {F : Type*} [Field F] {q t : F} (hq : q ≠ 0) (ht : t ≠ 0)
    {n M : ℕ} {σ : YoungDiagram} (hM : σ.rowLen 0 ≤ M) :
    (q ^ M)⁻¹ * (t ^ (n - 1))⁻¹ * macEigen q t n σ = macEigen q⁻¹ t⁻¹ n (complDiagram σ n M) := by
  unfold macEigen
  rw [Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hj := j.isLt
  rw [rowLen_complDiagram hj, show n - 1 - (n - (j + 1)) = (j : ℕ) by omega,
    show n - (j + 1) = n - 1 - j by omega]
  have hσj := rowLen_le_of_rowLen_zero_le hM (n - 1 - j)
  have e1 : q ^ M = q ^ σ.rowLen (n - 1 - j) * q ^ (M - σ.rowLen (n - 1 - j)) := by
    rw [← pow_add]; congr 1; omega
  have e2 : t ^ (n - 1) = t ^ (j : ℕ) * t ^ (n - 1 - j) := by
    rw [← pow_add]; congr 1; omega
  rw [e1, e2, inv_pow, inv_pow]
  field_simp

/-- **(f) Reflection of a monomial symmetric polynomial**: in `n` variables, for `ρ_0 ≤ M`,
`(x_1⋯x_n)^M m_ρ(1/x) = m_{ρ^c}(x)`. The note also assumes `ℓ(ρ) ≤ n`. -/
theorem reflPoly_msymmPoly {F : Type*} [Field F] {n M : ℕ} {ρ : YoungDiagram}
    (hM : ρ.rowLen 0 ≤ M) :
    reflPoly n M (msymmPoly n ρ : MvPolynomial (Fin n) F) = msymmPoly n (complDiagram ρ n M) := by
  have hρle : ∀ i, expVec ρ n i ≤ M := fun i => rowLen_le_of_rowLen_zero_le hM _
  have hX : reflExp n M (expVec ρ n) ∈ orbit n (complDiagram ρ n M) := by
    rw [← mapDomain_mem_orbit_iff Fin.revPerm, ← expVec_complDiagram]
    exact expVec_mem_orbit n _
  have key : ∀ γ : Fin n →₀ ℕ, γ ∈ orbit n (complDiagram ρ n M) ↔
      (∀ i, γ i ≤ M) ∧ reflExp n M γ ∈ orbit n ρ := by
    intro γ
    constructor
    · intro h
      obtain ⟨τ, hτ⟩ := mem_orbit.1 h
      refine ⟨fun i => ?_, ?_⟩
      · rw [← hτ, Finsupp.mapDomain_equiv_apply, expVec_complDiagram,
          Finsupp.mapDomain_equiv_apply]
        exact reflExp_le _ _ _
      · rw [← hτ, reflExp_mapDomain, expVec_complDiagram, reflExp_mapDomain,
          reflExp_reflExp hρle]
        exact mapDomain_mem_orbit τ (mapDomain_mem_orbit _ (expVec_mem_orbit n ρ))
    · rintro ⟨h1, h2⟩
      obtain ⟨τ, hτ⟩ := mem_orbit.1 h2
      rw [← reflExp_reflExp h1, ← hτ, reflExp_mapDomain]
      exact mapDomain_mem_orbit τ hX
  ext γ
  rw [coeff_reflPoly_of_expLE (expLE_msymmPoly hM), coeff_msymmPoly, coeff_msymmPoly]
  by_cases h1 : ∀ i, γ i ≤ M
  · rw [if_pos h1]
    by_cases h2 : reflExp n M γ ∈ orbit n ρ
    · rw [if_pos h2, if_pos ((key γ).2 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg fun h => h2 ((key γ).1 h).2]
  · rw [if_neg h1, if_neg fun h => h1 ((key γ).1 h).1]

/-- **(f) Complement and dominance**: for partitions of length at most `n` with parts at most
`M`, `ρ ≤ σ` implies `ρ^c ≤ σ^c` in dominance order. -/
theorem domLE_complDiagram {n M : ℕ} {ρ σ : YoungDiagram} (hρ : ρ.length ≤ n)
    (hσ : σ.length ≤ n) (hρM : ρ.rowLen 0 ≤ M) (hσM : σ.rowLen 0 ≤ M) (h : ρ.DomLE σ) :
    (complDiagram ρ n M).DomLE (complDiagram σ n M) := by
  have hsize := h.1
  have e1 := size_complDiagram hρ hρM
  have e2 := size_complDiagram hσ hσM
  refine ⟨by omega, fun k => ?_⟩
  have key : ∀ k ≤ n, ∑ i ∈ Finset.range k, (complDiagram ρ n M).rowLen i ≤
      ∑ i ∈ Finset.range k, (complDiagram σ n M).rowLen i := by
    intro k hk
    have f1 := sum_range_complDiagram hρ hρM hk
    have f2 := sum_range_complDiagram hσ hσM hk
    have f3 := h.2 (n - k)
    omega
  by_cases hk : k ≤ n
  · exact key k hk
  · have hr : ∀ τ : YoungDiagram, τ.length ≤ n →
        ∑ i ∈ Finset.range k, τ.rowLen i = ∑ i ∈ Finset.range n, τ.rowLen i := by
      intro τ hτ
      rw [← Finset.sum_range_add_sum_Ico _ (show n ≤ k by omega),
        Finset.sum_eq_zero fun i hi => rowLen_eq_zero_of_length_le
          (hτ.trans (Finset.mem_Ico.1 hi).1), add_zero]
    rw [hr _ (length_complDiagram_le ρ M), hr _ (length_complDiagram_le σ M)]
    exact key n le_rfl

/-- **(f) The complement is injective** on the partitions of length at most `n` with parts at
most `M`. With `domLE_complDiagram` this gives `ρ ◁ σ ⇒ ρ^c ◁ σ^c`. -/
theorem complDiagram_inj {n M : ℕ} {ρ σ : YoungDiagram} (hρ : ρ.length ≤ n)
    (hσ : σ.length ≤ n) (hρM : ρ.rowLen 0 ≤ M) (hσM : σ.rowLen 0 ≤ M)
    (h : complDiagram ρ n M = complDiagram σ n M) : ρ = σ := by
  rw [← complDiagram_complDiagram hρ hρM, h, complDiagram_complDiagram hσ hσM]

/-- The coefficients of `reflPoly`: for `ExpLE M g`, the coefficient of `x^γ` in
`(x_1⋯x_n)^M g(1/x)` is the coefficient of `x^{M-γ}` in `g` when every `γ_i ≤ M`, and `0`
otherwise. -/
theorem coeff_reflPoly {F : Type*} [Field F] {n M : ℕ} {g : MvPolynomial (Fin n) F}
    (hg : ExpLE M g) (γ : Fin n →₀ ℕ) :
    MvPolynomial.coeff γ (reflPoly n M g) =
      if ∀ i, γ i ≤ M then MvPolynomial.coeff (reflExp n M γ) g else 0 :=
  coeff_reflPoly_of_expLE hg γ

/-- `reflPoly` is multiplicative: `(x_1⋯x_n)^{M₁+M₂} (f g)(1/x)` is the product of
`(x_1⋯x_n)^{M₁} f(1/x)` and `(x_1⋯x_n)^{M₂} g(1/x)`. Used in the proofs of Lemmas 9.1 and 9.2. -/
theorem reflPoly_mul {F : Type*} [Field F] {n M₁ M₂ : ℕ} {f g : MvPolynomial (Fin n) F}
    (hf : ExpLE M₁ f) (hg : ExpLE M₂ g) :
    reflPoly n (M₁ + M₂) (f * g) = reflPoly n M₁ f * reflPoly n M₂ g :=
  reflPoly_mul_of_expLE hf hg

/-- **Lemma 5.1 (inversion of the variables)**, polynomial form. For `ℓ(σ) ≤ n` and `σ_0 ≤ M`,
in `n` variables, `(x_1⋯x_n)^M P_σ(1/x) = P_{σ^c}(x)` with `σ^c = (M - σ_{n-1}, …, M - σ_0)`.
A result of the note, proved as in the note from `macdonald1995_vi_eq_4_15_d1_eigenvalue` and (a)–(f). -/
theorem mac_inversion_reflPoly (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {n M : ℕ} {σ : YoungDiagram} (hσ : σ.length ≤ n)
    (hM : σ.rowLen 0 ≤ M) :
    toPoly n (P (complDiagram σ n M)) = reflPoly n M (toPoly n (P σ)) := by
  classical
  set σc := complDiagram σ n M with hσc
  set g := toPoly n (P σ) with hgdef
  set f := reflPoly n M g with hfdef
  set Pc := toPoly n (P σc) with hPcdef
  have hgs : g.IsSymmetric := toPoly_isSymmetric n _
  have hgM : ExpLE M g := expLE_mono (expLE_toPoly_P hP σ) hM
  have hfs : f.IsSymmetric := isSymmetric_reflPoly hgs hgM
  have hPcs : Pc.IsSymmetric := toPoly_isSymmetric n _
  have hσcl : σc.length ≤ n := length_complDiagram_le σ M
  set e := macEigen macQ⁻¹ macT⁻¹ n σc with hedef
  have hDf : macD n 1 macQ⁻¹ macT⁻¹ f = e • f := by
    rw [hfdef, macD_reflPoly macQ_ne_zero macT_ne_zero hgs hgM, hE P hP n σ hσ, reflPoly_smul,
      smul_smul, macEigen_complDiagram macQ_ne_zero macT_ne_zero hM]
  have hDPc : macD n 1 macQ⁻¹ macT⁻¹ Pc = e • Pc := macD_toPoly_P_inv hE hP hσcl
  set h := Pc - f with hhdef
  have hhs : h.IsSymmetric := hPcs.sub hfs
  have hDh : macD n 1 macQ⁻¹ macT⁻¹ h = e • h := by
    apply macD_eq_of_mul_eq hhs
    rw [hhdef, smul_sub, mul_sub, ← hDPc, ← hDf, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hPcs,
      macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hfs, macDNum_sub]
  -- the monomials `x^τ` of `h`, `τ` a partition, have `τ ◁ σ^c`
  have hcoef : ∀ τ : YoungDiagram, τ.length ≤ n → MvPolynomial.coeff (expVec τ n) h ≠ 0 →
      τ.DomLE σc ∧ τ ≠ σc := by
    intro τ hτ hne
    have hdom : τ.DomLE σc := by
      rw [hhdef, MvPolynomial.coeff_sub] at hne
      by_cases h1 : MvPolynomial.coeff (expVec τ n) Pc = 0
      · rw [h1, zero_sub, neg_ne_zero, hfdef, coeff_reflPoly hgM] at hne
        split_ifs at hne with hτM
        · have hτ0 : τ.rowLen 0 ≤ M := by
            by_cases hn : 0 < n
            · exact hτM ⟨0, hn⟩
            · rw [rowLen_eq_zero_of_length_le (by omega)]
              exact Nat.zero_le _
          rw [← coeff_mapDomain_of_isSymmetric hgs Fin.revPerm, ← expVec_complDiagram] at hne
          have h2 := domLE_of_coeff_toPoly_P_ne_zero hP (length_complDiagram_le τ M) hne
          have h3 := domLE_complDiagram (length_complDiagram_le τ M) hσ
            (rowLen_complDiagram_le τ M 0) hM h2
          rwa [complDiagram_complDiagram hτ hτ0] at h3
        · exact absurd rfl hne
      · exact domLE_of_coeff_toPoly_P_ne_zero hP hτ h1
    refine ⟨hdom, ?_⟩
    rintro rfl
    apply hne
    rw [hhdef, MvPolynomial.coeff_sub, coeff_toPoly_P_self hP hσcl, hfdef, coeff_reflPoly hgM,
      if_pos (show ∀ i : Fin n, expVec σc n i ≤ M from fun i => rowLen_complDiagram_le σ M i),
      ← coeff_mapDomain_of_isSymmetric hgs Fin.revPerm, ← expVec_complDiagram,
      complDiagram_complDiagram hσ hM, coeff_toPoly_P_self hP hσ, sub_self]
  -- every coefficient `x^τ` of `h`, `τ` a partition, vanishes
  have hzero : ∀ τ : YoungDiagram, τ.length ≤ n → MvPolynomial.coeff (expVec τ n) h = 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨τ1, hτ1l, hτ1⟩ := hcon
    set T := (partitionsOf σc.size).filter
      (fun τ => τ.length ≤ n ∧ MvPolynomial.coeff (expVec τ n) h ≠ 0) with hT
    have hmemT : ∀ τ, τ ∈ T ↔ τ.length ≤ n ∧ MvPolynomial.coeff (expVec τ n) h ≠ 0 := by
      intro τ
      rw [hT, Finset.mem_filter]
      constructor
      · exact fun h' => h'.2
      · intro h'
        refine ⟨?_, h'⟩
        unfold partitionsOf
        rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
        exact (hcoef τ h'.1 h'.2).1.1
    obtain ⟨τ0, hτ0T, hmax⟩ := T.exists_max_image (fun τ => τ.domMeasure)
      ⟨τ1, (hmemT τ1).2 ⟨hτ1l, hτ1⟩⟩
    obtain ⟨hτ0l, hτ0c⟩ := (hmemT τ0).1 hτ0T
    have hexp := eq_sum_msymmPoly hhs T (fun τ hτ => ((hmemT τ).1 hτ).1)
      (fun τ hτl hτc => (hmemT τ).2 ⟨hτl, hτc⟩)
    have hc1 : MvPolynomial.coeff (expVec τ0 n) (macD n 1 macQ⁻¹ macT⁻¹ h) =
        MvPolynomial.coeff (expVec τ0 n) h * macEigen macQ⁻¹ macT⁻¹ n τ0 := by
      conv_lhs => rw [hexp]
      rw [macD_sum_smul T _ _ (fun τ _ => msymmPoly_isSymmetric n τ), MvPolynomial.coeff_sum,
        Finset.sum_eq_single τ0]
      · rw [MvPolynomial.coeff_smul, macdonald1995_vi_eq_3_10_macd_one_eigenvalue, smul_eq_mul]
        rfl
      · intro τ hτT hτne
        rw [MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hd : τ0.DomLE τ
        · exfalso
          exact absurd (hmax τ hτT) (not_le.2 (domMeasure_lt hd (Ne.symm hτne)))
        · rw [coeff_macD_msymmPoly_eq_zero_of_not_domLE ((hmemT τ).1 hτT).1 hτ0l hd, mul_zero]
      · intro h'
        exact absurd hτ0T h'
    have hc2 : MvPolynomial.coeff (expVec τ0 n) (macD n 1 macQ⁻¹ macT⁻¹ h) =
        e * MvPolynomial.coeff (expVec τ0 n) h := by
      rw [hDh, MvPolynomial.coeff_smul, smul_eq_mul]
    have heig : macEigen macQ⁻¹ macT⁻¹ n τ0 = e := by
      apply mul_left_cancel₀ hτ0c
      rw [← hc1, hc2, mul_comm]
    have hτ0eq : τ0 = σc := by
      by_contra hne
      exact macEigen_inv_ne_of_length_le hτ0l hσcl hne heig
    exact (hcoef τ0 hτ0l hτ0c).2 hτ0eq
  have hh0 : h = 0 := by
    rw [eq_sum_msymmPoly hhs ∅ (by simp) (fun τ hτ hne => absurd (hzero τ hτ) hne),
      Finset.sum_empty]
  rw [hhdef, sub_eq_zero] at hh0
  exact hh0

/-- **Lemma 5.1 (inversion of the variables)**, coefficient form. For `ℓ(σ) ≤ n` and
`σ_0 ≤ M`, and an exponent vector `γ`: if every `γ_i ≤ M`, the coefficient of `x^γ` in
`P_{σ^c}(x_1, …, x_n)` is the coefficient of `x^{M-γ}` in `P_σ(x_1, …, x_n)`; otherwise it is
`0`. A result of the note, from `mac_inversion_reflPoly`, `coeff_reflPoly` and
`expLE_toPoly_P`. -/
theorem mac_inversion_coeff (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {n M : ℕ} {σ : YoungDiagram} (hσ : σ.length ≤ n)
    (hM : σ.rowLen 0 ≤ M) (γ : Fin n →₀ ℕ) :
    MvPolynomial.coeff γ (toPoly n (P (complDiagram σ n M))) =
      if ∀ i, γ i ≤ M then MvPolynomial.coeff (reflExp n M γ) (toPoly n (P σ)) else 0 := by
  rw [mac_inversion_reflPoly hE hP hσ hM, coeff_reflPoly (expLE_mono (expLE_toPoly_P hP σ) hM)]

end SymFun

/-! ## Proposition 2.7 (Matveev–Wei, Proposition 1.6) -/

/-- **Proposition 2.7** (Matveev–Wei, arXiv:2301.06500v1, Proposition 1.6). Let `S` be a set of
`u ≥ 2` distinct sets with `h` elements each, such that `A \ B` has one element for all
`A ≠ B` in `S`. Then the intersection of the sets has `h - 1` elements, or their union has
`h + 1` elements. The intersection is written as the elements of the union that lie in every set.
-/
theorem matveev_wei_2301_06500v1_prop_1_6_card_inter_or_card_union {h : ℕ} (S : Finset (Finset ℕ)) (hS : 2 ≤ S.card)
    (hcard : ∀ A ∈ S, A.card = h) (hdiff : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ B).card = 1) :
    ((S.sup id).filter fun x => ∀ A ∈ S, x ∈ A).card = h - 1 ∨ (S.sup id).card = h + 1 := by
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.1 hS
  have hAB1 := hdiff A hA B hB hAB
  have hBA1 := hdiff B hB A hA hAB.symm
  have hcA := hcard A hA
  have hcB := hcard B hB
  have hK : (A ∩ B).card = h - 1 := by
    have := Finset.card_sdiff_add_card_inter A B
    omega
  have hU : (A ∪ B).card = h + 1 := by
    have := Finset.card_union_add_card_inter A B
    have := Finset.card_sdiff_add_card_inter A B
    omega
  have hh : 1 ≤ h := by
    have := Finset.card_le_card (Finset.sdiff_subset (s := A) (t := B))
    omega
  -- every set contains `A ∩ B` or lies in `A ∪ B`
  have key : ∀ C ∈ S, A ∩ B ⊆ C ∨ C ⊆ A ∪ B := by
    intro C hC
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2⟩ := hcon
    obtain ⟨y, hyK, hyC⟩ := Finset.not_subset.1 h1
    obtain ⟨x, hxC, hxU⟩ := Finset.not_subset.1 h2
    have hxA : x ∉ A := fun h => hxU (Finset.mem_union_left _ h)
    have hxB : x ∉ B := fun h => hxU (Finset.mem_union_right _ h)
    have hCA := hdiff C hC A hA (fun h => hxA (h ▸ hxC))
    have hCB := hdiff C hC B hB (fun h => hxB (h ▸ hxC))
    have hsub : C.erase x ⊆ A ∩ B := by
      intro z hz
      obtain ⟨hzx, hzC⟩ := Finset.mem_erase.1 hz
      rw [Finset.mem_inter]
      constructor
      · by_contra hzA
        exact hzx (MWTab.eq_of_mem_sdiff hCA hzC hzA hxC hxA)
      · by_contra hzB
        exact hzx (MWTab.eq_of_mem_sdiff hCB hzC hzB hxC hxB)
    have hce : (A ∩ B).card ≤ (C.erase x).card := by
      rw [Finset.card_erase_of_mem hxC, hcard C hC, hK]
    have heq := Finset.eq_of_subset_of_card_le hsub hce
    exact hyC (Finset.mem_of_mem_erase (heq ▸ hyK))
  by_cases hall : ∀ C ∈ S, A ∩ B ⊆ C
  · left
    rw [← hK]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨_, hx⟩
      exact ⟨hx A hA, hx B hB⟩
    · rintro ⟨hxA, hxB⟩
      refine ⟨Finset.mem_sup.2 ⟨A, hA, hxA⟩, fun C hC => hall C hC (Finset.mem_inter.2 ⟨hxA, hxB⟩)⟩
  by_cases hall' : ∀ C ∈ S, C ⊆ A ∪ B
  · right
    rw [← hU]
    congr 1
    apply le_antisymm
    · exact Finset.sup_le fun C hC => hall' C hC
    · exact Finset.union_subset (Finset.le_sup (f := id) hA) (Finset.le_sup (f := id) hB)
  -- otherwise a set `C ⊆ A ∪ B` without `A ∩ B` and a set `D ⊇ A ∩ B` not in `A ∪ B`
  -- differ in two elements
  exfalso
  push_neg at hall hall'
  obtain ⟨C, hC, hKC⟩ := hall
  obtain ⟨D, hD, hDU⟩ := hall'
  have hCU : C ⊆ A ∪ B := (key C hC).resolve_left hKC
  have hKD : A ∩ B ⊆ D := (key D hD).resolve_right hDU
  obtain ⟨y, hyK, hyC⟩ := Finset.not_subset.1 hKC
  obtain ⟨x, hxD, hxU⟩ := Finset.not_subset.1 hDU
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hAB1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hBA1
  have haA : a ∈ A := (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).1
  have haB : a ∉ B := (Finset.mem_sdiff.1 (ha ▸ Finset.mem_singleton_self a)).2
  have hbB : b ∈ B := (Finset.mem_sdiff.1 (hb ▸ Finset.mem_singleton_self b)).1
  have hbA : b ∉ A := (Finset.mem_sdiff.1 (hb ▸ Finset.mem_singleton_self b)).2
  have hyA := (Finset.mem_inter.1 hyK).1
  have hyB := (Finset.mem_inter.1 hyK).2
  have hCD : C ≠ D := fun h => hxU (hCU (h ▸ hxD))
  have hCD1 := hdiff C hC D hD hCD
  have hmemC : ∀ z ∈ A ∪ B, z ≠ y → z ∉ C → False := by
    intro z hz hzy hzC
    have hsub : C ⊆ ((A ∪ B).erase z).erase y := by
      intro w hw
      refine Finset.mem_erase.2 ⟨fun h => hyC (h ▸ hw), Finset.mem_erase.2 ⟨fun h => hzC (h ▸ hw), hCU hw⟩⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hzy.symm, Finset.mem_union_left _ hyA⟩),
      Finset.card_erase_of_mem hz, hU, hcard C hC] at h1
    omega
  have haC : a ∈ C := by
    by_contra h
    exact hmemC a (Finset.mem_union_left _ haA) (fun h => haB (h ▸ hyB)) h
  have hbC : b ∈ C := by
    by_contra h
    exact hmemC b (Finset.mem_union_right _ hbB) (fun h => hbA (h ▸ hyA)) h
  have hnotD : ∀ z ∈ A ∪ B, z ∉ A ∩ B → z ∉ D := by
    intro z hz hzK hzD
    have hxK : x ∉ A ∩ B := fun h => hxU (Finset.mem_union_left _ (Finset.mem_inter.1 h).1)
    have hzx : z ≠ x := fun h => hxU (h ▸ hz)
    have hsub : insert z (insert x (A ∩ B)) ⊆ D :=
      Finset.insert_subset hzD (Finset.insert_subset hxD hKD)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hzx, hzK]), Finset.card_insert_of_notMem hxK,
      hK, hcard D hD] at h1
    omega
  have haD := hnotD a (Finset.mem_union_left _ haA) (fun h => haB (Finset.mem_inter.1 h).2)
  have hbD := hnotD b (Finset.mem_union_right _ hbB) (fun h => hbA (Finset.mem_inter.1 h).1)
  have hab : a ≠ b := fun h => haB (h ▸ hbB)
  have hsub : ({a, b} : Finset ℕ) ⊆ C \ D := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_sdiff.2 ⟨haC, haD⟩
    · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_sdiff.2 ⟨hbC, hbD⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_pair hab, hCD1] at h1
  omega

/-! ## Functions on integer vectors, Pieri factors and chains (§6) -/

namespace PairForm

variable {n : ℕ}

/-- The point `X(β) = (q^{β_0}, q^{β_1} t^{-1}, …, q^{β_{n-1}} t^{-(n-1)})` of `ℚ(q,t)^n`, rows
from `0` (the note: `X(α) = (q^{α_1}, q^{α_2} t^{-1}, …, q^{α_n} t^{1-n})`). -/
def ptX (β : Fin n → ℤ) : Fin n → QQt := fun j => macQ ^ β j * macT ^ (-(j : ℤ))

/-- `z_{jk} = X_j / X_k` at `X(β)`. -/
def zRat (β : Fin n → ℤ) (j k : Fin n) : QQt := ptX β j / ptX β k

/-- `β ∈ D_M`, the set that Lemma 6.1 of the note calls `Γ_M`: `β_j - β_{j+1} ≥ M` for
consecutive rows, and `β_{n-1} ≥ 0`. -/
def InD (M : ℕ) (β : Fin n → ℤ) : Prop :=
  (∀ j k : Fin n, (k : ℕ) = j + 1 → (M : ℤ) ≤ β j - β k) ∧ ∀ j : Fin n, (j : ℕ) + 1 = n → 0 ≤ β j

/-- **The class of Lemma 6.1.** `F` is the function `β ↦ f(X(β))` of a fraction `f = A / B` of
polynomials over `ℚ(q,t)` whose denominator does not vanish at any `X(β)`: there are `A`, `B`
with `B(X(β)) ≠ 0` and `F β · B(X(β)) = A(X(β))` for every `β`. Every element of the algebra
`𝒪` of the note gives such a function. -/
def IsDensityFn (F : (Fin n → ℤ) → QQt) : Prop :=
  ∃ A B : MvPolynomial (Fin n) QQt, ∀ β : Fin n → ℤ,
    MvPolynomial.eval (ptX β) B ≠ 0 ∧
      F β * MvPolynomial.eval (ptX β) B = MvPolynomial.eval (ptX β) A

/-- The row lengths `(μ_0, …, μ_{n-1})` of a partition, as an integer vector. `X(rowVec n μ)` is
`X(μ)` of the note. -/
def rowVec (n : ℕ) (μ : YoungDiagram) : Fin n → ℤ := fun i => μ.rowLen i

/-- The map `ι` of §9 on integer vectors: `(ι β)_j = -β_{n-1-j}`. For `f` in `𝒪`,
`(ι f)(X(β)) = f(X(ι β))`, since the two points differ by the factor `t^{n-1}` and `f` is
invariant under scaling. -/
def iotaVec (β : Fin n → ℤ) : Fin n → ℤ := fun j => -β j.rev

/-- The indicator vector `ε_S`, with values in `ℕ`. -/
def indNat (S : Finset (Fin n)) : Fin n → ℕ := fun j => if j ∈ S then 1 else 0

/-- The indicator vector `ε_S`, with values in `ℤ`. -/
def indInt (S : Finset (Fin n)) : Fin n → ℤ := fun j => if j ∈ S then 1 else 0

/-- The rows of `I`, as a set of natural numbers (for columns of an `MWTab`). -/
def liftRows (I : Finset (Fin n)) : Finset ℕ := I.map Fin.valEmbedding

/-- **`G^{(e,v)}_{jk}` at `X(β)`** (Definition 6.2 and Lemma 6.3):
`b(β_j - β_k + v - e - 1, k - j) · b(β_j - β_k - e - 1, k - j - 1)^{-1}` with `b = macB`. Used for
`j < k`. At the argument `(-1, 0)`, `macB` is `0` and its inverse is `0`, which is the convention
`b(-1, 0)^{-1} = 0` of the note. -/
def Gfac (e v : ℤ) (j k : Fin n) (β : Fin n → ℤ) : QQt :=
  macB (β j - β k + v - e - 1) ((k : ℕ) - j) * (macB (β j - β k - e - 1) ((k : ℕ) - j - 1))⁻¹

/-- `Ψ_S = Π Ψ_{jk}` at `X(β)`, over the pairs `j < k` with `j ∉ S` and `k ∈ S`, where
`Ψ_{jk} = G^{(0,0)}_{jk}` (Definition 6.2). -/
def PsiSet (S : Finset (Fin n)) (β : Fin n → ℤ) : QQt :=
  ∏ k ∈ S, ∏ j ∈ Finset.univ.filter (fun j => j < k ∧ j ∉ S), Gfac 0 0 j k β

/-- A list `(S_1, …, S_p)` of sets of rows is in `Ch(χ, κ)` (Definition 6.2): `|S_i| = κ_i` for
every `i` (so `p` is the length of `κ`), and `Σ_i ε_{S_i} = χ`. -/
def IsChainOf (χ : Fin n → ℕ) (κ : List ℕ) (L : List (Finset (Fin n))) : Prop :=
  L.map Finset.card = κ ∧ ∀ j, (L.map fun S => indNat S j).sum = χ j

instance decIsChainOf (χ : Fin n → ℕ) (κ : List ℕ) : DecidablePred (IsChainOf χ κ) := fun _ => by
  unfold IsChainOf; infer_instance

/-- `Ch(χ, κ)` (Definition 6.2): the lists `(S_1, …, S_p)` of sets of rows with `p = κ.length`,
`|S_i| = κ_i` and `Σ_i ε_{S_i} = χ`, as a filter of the image of all functions
`Fin p → Finset (Fin n)` under `List.ofFn`. -/
def Ch (χ : Fin n → ℕ) (κ : List ℕ) : Finset (List (Finset (Fin n))) :=
  ((Finset.univ : Finset (Fin κ.length → Finset (Fin n))).image List.ofFn).filter
    (IsChainOf χ κ)

/-- **The weight `W_{(S_1, …, S_p)}` at `X(β)`** (Definition 6.2):
`W_{(S_1, S_2, …)}(X) = Ψ_{S_1}(X) · W_{(S_2, …)}(q^{ε_{S_1}} X)`, which unfolds to
`Π_i Ψ_{S_i}(q^{ε_{S_1} + ⋯ + ε_{S_{i-1}}} X)` (`W_eq_prod`). -/
def W : List (Finset (Fin n)) → (Fin n → ℤ) → QQt
  | [], _ => 1
  | S :: L, β => PsiSet S β * W L (β + indInt S)

/-- `W_{χ,κ} = Σ_{(S_i) ∈ Ch(χ, κ)} W_{(S_i)}` at `X(β)` (Definition 6.2). -/
def Wsum (χ : Fin n → ℕ) (κ : List ℕ) (β : Fin n → ℤ) : QQt := ∑ L ∈ Ch χ κ, W L β

/-- `Φ_{ν,χ} = Σ_κ d(ν; κ) W_{χ,κ}` at `X(β)` (Definition 6.2), the sum over the partitions `κ`
of `|ν|`, each written as the list of its nonzero rows. -/
def Phi (P : YoungDiagram → SymFun QQt) (ν : YoungDiagram) (χ : Fin n → ℕ) (β : Fin n → ℤ) :
    QQt :=
  ∑ κ ∈ partitionsOf ν.size, eCoeff P ν κ * Wsum χ κ.rowLens β

/-- The factor `B` of Lemma 10.1 at `X(β)`, which the note calls `F_I`: the product over the pairs
`j < k` with `j ∉ I`, `k ∈ I` of `Π_{e=0}^{m - χ_j - 1} G^{(e,0)}_{jk}`. -/
def rowsB (m : ℕ) (χ : Fin n → ℕ) (I : Finset (Fin n)) (β : Fin n → ℤ) : QQt :=
  ∏ k ∈ I, ∏ j ∈ Finset.univ.filter (fun j => j < k ∧ j ∉ I),
    ∏ e ∈ Finset.range (m - χ j), Gfac e 0 j k β

/-- The factor `C` of Lemma 10.1 at `X(β)`, which the note calls `F'_I`: the product over the
pairs `j < k` with `j ∈ I`, `k ∉ I` of `Π_{e=0}^{χ_k - 1} G^{(e,0)}_{jk}`. -/
def rowsC (χ : Fin n → ℕ) (I : Finset (Fin n)) (β : Fin n → ℤ) : QQt :=
  ∏ j ∈ I, ∏ k ∈ Finset.univ.filter (fun k => j < k ∧ k ∉ I),
    ∏ e ∈ Finset.range (χ k), Gfac e 0 j k β

end PairForm

/-! ## Multisets of columns (§2, §7, §9, §10, §12) -/

namespace MWTab

variable (Y : MWTab)

/-- Every entry of every column is less than `n`: the columns are subsets of `[n]`. -/
def EntriesLT (n : ℕ) : Prop := ∀ C ∈ Y.cols, ∀ x ∈ C, x < n

instance decEntriesLT (n : ℕ) : Decidable (Y.EntriesLT n) := by unfold EntriesLT; infer_instance

/-- `ν` is the shape `ν(𝒴)` of Definition 2.4: its row `r` has as many cells as there are columns
with more than `r` entries. -/
def HasShape (ν : YoungDiagram) : Prop :=
  ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length

/-- The content `χ(𝒴) ∈ ℕ^n` of Definition 2.4, rows from `0`. -/
def chiVec (n : ℕ) : Fin n → ℕ := fun j => Y.chi j

/-- **`R_𝒴` at `X(β)`** (Definition 7.1): `ψ^bl_𝒴 Π_{j<k} Π_{e=0}^{N_{jk}-1} G^{(e, N_{kj})}_{jk}`,
with `ψ^bl_𝒴 = psiBlocks macB`. -/
def R (n : ℕ) (β : Fin n → ℤ) : QQt :=
  Y.psiBlocks macB * ∏ k : Fin n, ∏ j ∈ Finset.univ.filter (· < k),
    ∏ e ∈ Finset.range (Y.N j k), PairForm.Gfac e (Y.N k j) j k β

/-- The complement `C^c = {n - 1 - x : x ∈ [n] \ C}` of §9, rows from `0` (the note:
`{n + 1 - x : x ∈ [n] \ C}`). -/
def complCol (n : ℕ) (C : Finset ℕ) : Finset ℕ := ((Finset.range n) \ C).image fun x => n - 1 - x

/-- `𝒴^c`, the multiset of the complements of the columns (§9). -/
def compl (n : ℕ) : MWTab := ⟨Y.cols.map (complCol n)⟩

/-- `𝒴^+`, the multiset of the sets `C ∪ I` (Lemma 10.1). -/
def addRows (I : Finset ℕ) : MWTab := ⟨Y.cols.map (· ∪ I)⟩

/-- The largest number of entries of a column, `h_1` of §12 (`0` if there is no column). -/
def topLen : ℕ := Y.lengths.sup id

/-- `𝒴^1`, the block of the columns of the largest size (§12). -/
def topBlock : MWTab := ⟨Y.block Y.topLen⟩

/-- `𝒴^0`, the multiset of the other columns (§12). -/
def lowBlocks : MWTab := ⟨Y.cols.filter fun C => C.card ≠ Y.topLen⟩

/-! ### Products over pairs of rows -/

/-- A product over the pairs `j < k` of `Fin n` is the product over `k < n` and `j < k` in
`ℕ`. -/
theorem prod_fin_filter_lt {M : Type*} [CommMonoid M] (n : ℕ) (F : ℕ → ℕ → M) :
    ∏ k : Fin n, ∏ j ∈ Finset.univ.filter (· < k), F j k =
      ∏ k ∈ Finset.range n, ∏ j ∈ Finset.range k, F j k := by
  rw [← Fin.prod_univ_eq_prod_range (fun k => ∏ j ∈ Finset.range k, F j k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  refine Finset.prod_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.2 hj
  · intro a _ b _ h
    exact Fin.ext h
  · intro x hx
    have hx' := Finset.mem_range.1 hx
    refine ⟨⟨x, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx'
  · intro j _
    rfl

/-- Two products over initial ranges agree when the factors from `c` on are `1`. -/
theorem prod_range_eq_of_eq_one {M : Type*} [CommMonoid M] {f : ℕ → M} {a b c : ℕ}
    (ha : c ≤ a) (hb : c ≤ b) (h : ∀ k, c ≤ k → f k = 1) :
    ∏ k ∈ Finset.range a, f k = ∏ k ∈ Finset.range b, f k := by
  rw [← Finset.prod_range_mul_prod_Ico f ha, ← Finset.prod_range_mul_prod_Ico f hb,
    Finset.prod_eq_one (fun k hk => h k (Finset.mem_Ico.1 hk).1),
    Finset.prod_eq_one (fun k hk => h k (Finset.mem_Ico.1 hk).1)]

/-- `N j k = 0` if `k ≥ n` or `k ≥ rows`, for columns with entries less than `n`. -/
theorem N_eq_zero_of_ge {n : ℕ} (hY : Y.EntriesLT n) {j k : ℕ} (hk : min n Y.rows ≤ k) :
    Y.N j k = 0 := by
  by_contra h
  have hpos := Nat.pos_of_ne_zero h
  have h1 := Y.lt_rows_of_N_pos hpos
  obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hpos
  rw [List.mem_filter, decide_eq_true_eq] at hC
  have h2 := hY C hC.1 k hC.2.1
  omega

/-- The product over the pairs `j < k` is unchanged by `(j, k) ↦ (n - 1 - k, n - 1 - j)`. -/
theorem prod_pairs_rev {M : Type*} [CommMonoid M] {n : ℕ} (F : Fin n → Fin n → M) :
    ∏ k : Fin n, ∏ j ∈ Finset.univ.filter (· < k), F j k =
      ∏ k : Fin n, ∏ j ∈ Finset.univ.filter (· < k), F k.rev j.rev := by
  simp only [Finset.prod_filter]
  rw [← Fintype.prod_prod_type' (fun (k j : Fin n) => if j < k then F j k else 1),
    ← Fintype.prod_prod_type' (fun (k j : Fin n) => if j < k then F k.rev j.rev else 1)]
  symm
  refine Fintype.prod_equiv
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)) _ _ ?_
  rintro ⟨k, j⟩
  simp [Fin.rev_lt_rev]

/-! ### Lists of columns and `psiBlocks` -/

theorem dedup_map_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (l : List α) (hg : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) :
    (l.map g).dedup = l.dedup.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih' := ih fun x hx y hy => hg x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    by_cases ha : a ∈ l
    · rw [List.map_cons, List.dedup_cons_of_mem (List.mem_map_of_mem (f := g) ha),
        List.dedup_cons_of_mem ha, ih']
    · have hga : g a ∉ l.map g := by
        intro hm
        obtain ⟨x, hx, hgx⟩ := List.mem_map.1 hm
        exact ha (hg x (List.mem_cons_of_mem _ hx) a List.mem_cons_self hgx ▸ hx)
      rw [List.map_cons, List.dedup_cons_of_notMem hga, List.dedup_cons_of_notMem ha, ih',
        List.map_cons]

theorem count_map_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (l : List α) (x : α) (hg : ∀ y ∈ l, g y = g x → y = x) :
    (l.map g).count (g x) = l.count x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih fun y hy => hg y (List.mem_cons_of_mem _ hy)]
    congr 1
    by_cases hax : a = x
    · simp [hax]
    · have : g a ≠ g x := fun h => hax (hg a List.mem_cons_self h)
      simp [hax, this]

section blockFactor

variable {G : Type*} [DivisionCommMonoid G]

/-- The factor of `psiBlocks` of one block, given as the list of its columns. -/
def blockFactor (b : ℤ → ℕ → G) (l : List (Finset ℕ)) : G :=
  ∏ a ∈ Finset.range l.length, b a 0 ^ (((l.dedup.filter fun S => a < l.count S).length : ℤ) - 1)

theorem psiBlocks_eq_prod_blockFactor (b : ℤ → ℕ → G) :
    Y.psiBlocks b = ∏ L ∈ Y.lengths, blockFactor b (Y.block L) := rfl

theorem blockFactor_map (b : ℤ → ℕ → G) (l : List (Finset ℕ)) {g : Finset ℕ → Finset ℕ}
    (hg : ∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) :
    blockFactor b (l.map g) = blockFactor b l := by
  unfold blockFactor
  rw [List.length_map, dedup_map_of_injOn l hg]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [List.filter_map, List.length_map]
  have e : l.dedup.filter ((fun S => decide (a < (l.map g).count S)) ∘ g) =
      l.dedup.filter fun S => decide (a < l.count S) := by
    refine List.filter_congr fun S hS => ?_
    simp only [Function.comp]
    rw [count_map_of_injOn l S fun y hy h => hg y hy S (List.mem_dedup.1 hS) h]
  rw [e]

/-- `psiBlocks` of columns that all have `h` elements. -/
theorem psiBlocks_of_card_eq (b : ℤ → ℕ → G) {h : ℕ} (hcard : ∀ C ∈ Y.cols, C.card = h) :
    Y.psiBlocks b = blockFactor b Y.cols := by
  rw [psiBlocks_eq_prod_blockFactor]
  by_cases hnil : Y.cols = []
  · have : Y.lengths = ∅ := by simp [lengths, hnil]
    rw [this, Finset.prod_empty, hnil]
    rfl
  · have hlen : Y.lengths = {h} := by
      ext L
      simp only [lengths, List.mem_toFinset, List.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨C, hC, rfl⟩
        exact hcard C hC
      · rintro rfl
        obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil _ hnil
        exact ⟨C, hC, hcard C hC⟩
    have hblock : Y.block h = Y.cols := by
      unfold block
      rw [List.filter_eq_self]
      intro C hC
      simp [hcard C hC]
    rw [hlen, Finset.prod_singleton, hblock]

/-- `psiBlocks` is unchanged when every column is replaced by its image under a map that is
injective on the columns, if all columns have the same number of elements before and after. -/
theorem psiBlocks_map (b : ℤ → ℕ → G) {h h' : ℕ} {g : Finset ℕ → Finset ℕ}
    (hcard : ∀ C ∈ Y.cols, C.card = h) (hcard' : ∀ C ∈ Y.cols, (g C).card = h')
    (hg : ∀ x ∈ Y.cols, ∀ y ∈ Y.cols, g x = g y → x = y) :
    (⟨Y.cols.map g⟩ : MWTab).psiBlocks b = Y.psiBlocks b := by
  have hcard'' : ∀ C ∈ (⟨Y.cols.map g⟩ : MWTab).cols, C.card = h' := by
    intro C hC
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hC
    exact hcard' D hD
  rw [psiBlocks_of_card_eq _ b hcard'', psiBlocks_of_card_eq _ b hcard]
  exact blockFactor_map b Y.cols hg

end blockFactor

/-! ### Columns with one element each -/

/-- For columns with one element each, the number of columns equal to `{k}` is `chi k`. -/
theorem count_singleton_eq_chi (h1 : ∀ C ∈ Y.cols, C.card = 1) (k : ℕ) :
    Y.cols.count {k} = Y.chi k := by
  unfold chi
  rw [List.count, List.countP_eq_length_filter]
  congr 1
  refine List.filter_congr fun C hC => ?_
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (h1 C hC)
  by_cases hx : x = k
  · subst hx; simp
  · have : ({x} : Finset ℕ) ≠ {k} := fun h => hx (Finset.singleton_inj.1 h)
    simp [this, Ne.symm hx]

/-- For columns with one element each and `j ≠ k`, `N j k = chi k`. -/
theorem N_singleton (h1 : ∀ C ∈ Y.cols, C.card = 1) {j k : ℕ} (hjk : j ≠ k) :
    Y.N j k = Y.chi k := by
  unfold N chi
  congr 1
  refine List.filter_congr fun C hC => ?_
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (h1 C hC)
  by_cases hx : k = x
  · subst hx; simp [hjk]
  · simp [hx]

theorem chi_le_length (k : ℕ) : Y.chi k ≤ Y.cols.length := List.length_filter_le _ _

/-- For columns with one element each, the number of classes with more than `a` columns is the
number of rows `k` with `chi k > a`. -/
theorem card_bigClasses_singleton {n : ℕ} (hY : Y.EntriesLT n)
    (h1 : ∀ C ∈ Y.cols, C.card = 1) (a : ℕ) :
    (Y.cols.dedup.filter fun S => a < Y.cols.count S).length =
      ((Finset.range n).filter fun k => a < Y.chi k).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _), List.toFinset_filter]
  have e : (Y.cols.dedup.toFinset.filter fun S => decide (a < Y.cols.count S) = true) =
      ((Finset.range n).filter fun k => a < Y.chi k).image fun k => ({k} : Finset ℕ) := by
    ext S
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_dedup, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hS, ha⟩
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (h1 S hS)
      refine ⟨x, ⟨hY _ hS x (Finset.mem_singleton_self x), ?_⟩, rfl⟩
      rwa [← Y.count_singleton_eq_chi h1]
    · rintro ⟨k, ⟨_, hk⟩, rfl⟩
      rw [Y.count_singleton_eq_chi h1]
      refine ⟨?_, hk⟩
      have hpos : 0 < Y.chi k := by omega
      unfold chi at hpos
      obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter, decide_eq_true_eq] at hC
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (h1 C hC.1)
      have hkx : k = x := by simpa [hx] using hC.2
      rw [hkx, ← hx]
      exact hC.1
  rw [e, Finset.card_image_of_injective _ Finset.singleton_injective]

/-- `psiBlocks` of columns with one element each:
`Π_{a<m} b(a, 0)^{-1} · Π_k Π_{x<chi k} b(x, 0)`, with `m` the number of columns. -/
theorem psiBlocks_singleton {n : ℕ} (hY : Y.EntriesLT n) (h1 : ∀ C ∈ Y.cols, C.card = 1) :
    Y.psiBlocks macB = (∏ a ∈ Finset.range Y.cols.length, macB a 0)⁻¹ *
      ∏ k ∈ Finset.range n, ∏ x ∈ Finset.range (Y.chi k), macB x 0 := by
  rw [psiBlocks_of_card_eq Y macB h1]
  unfold blockFactor
  have hb : ∀ a : ℕ, macB (a : ℤ) 0 ≠ 0 := fun a => macB_ne_zero (Or.inl (by omega))
  rw [Finset.prod_congr rfl fun a _ => by
    rw [Y.card_bigClasses_singleton hY h1 a, zpow_sub_one₀ (hb a), zpow_natCast]]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
  congr 1
  simp only [← Finset.prod_const]
  refine Finset.prod_comm' fun a k => ?_
  simp only [Finset.mem_range, Finset.mem_filter]
  have := Y.chi_le_length k
  constructor
  · rintro ⟨_, hk, hak⟩
    exact ⟨hak, hk⟩
  · rintro ⟨hak, hk⟩
    exact ⟨by omega, hk, hak⟩

/-- `blockFactor` of a list of equal columns is `1`: one class, so every exponent is `0`. -/
theorem blockFactor_of_forall_eq {G : Type*} [DivisionCommMonoid G] (b : ℤ → ℕ → G)
    (l : List (Finset ℕ)) (X : Finset ℕ) (h : ∀ S ∈ l, S = X) : blockFactor b l = 1 := by
  classical
  unfold blockFactor
  refine Finset.prod_eq_one fun a ha => ?_
  rw [Finset.mem_range] at ha
  have hcount : l.count X = l.length := List.count_eq_length.2 fun C hC => (h C hC).symm
  have hdd : l.dedup = [X] := by
    have hmem : ∀ S ∈ l.dedup, S = X := fun S hS => h S (List.mem_dedup.1 hS)
    have hnd := List.nodup_dedup l
    obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos (show 0 < l.length by omega)
    have hin : X ∈ l.dedup := by
      rw [List.mem_dedup, ← h C hC]
      exact hC
    rcases hl : l.dedup with _ | ⟨x, l'⟩
    · rw [hl] at hin
      exact absurd hin List.not_mem_nil
    · rw [hl] at hmem hnd
      have hx := hmem x List.mem_cons_self
      cases l' with
      | nil => rw [hx]
      | cons y l' =>
        have hy := hmem y (List.mem_cons_of_mem _ List.mem_cons_self)
        have hxl : x ∉ y :: l' := (List.nodup_cons.1 hnd).1
        have hxl' : x ∈ y :: l' := by
          rw [hx, ← hy]
          exact List.mem_cons_self
        exact absurd hxl' hxl
  rw [hdd]
  simp [hcount, ha]

/-- Columns with `c` elements each, `m` of them, have the shape `(m^c)`. -/
theorem hasShape_rect {m c : ℕ} (hcard : ∀ C ∈ Y.cols, C.card = c) (hm : Y.cols.length = m) :
    Y.HasShape (rect m c) := by
  intro r
  rw [rowLen_rect]
  split_ifs with hr
  · rw [List.filter_eq_self.2, hm]
    intro C hC
    simp [hcard C hC, hr]
  · rw [List.filter_eq_nil_iff.2]
    · rfl
    · intro C hC
      simp only [hcard C hC, decide_eq_true_eq]
      exact hr

/-! ### The blocks `𝒴^0` and `𝒴^1` -/

theorem length_filter_eq_add {α : Type*} (l : List α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] :
    (l.filter fun a => p a).length =
      ((l.filter fun a => ¬ q a).filter fun a => p a).length +
        ((l.filter fun a => q a).filter fun a => p a).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hp : p a <;> by_cases hq : q a <;> simp [List.filter_cons, hp, hq, ih] <;> omega

/-- The content of `𝒴` is the sum of the contents of its blocks `𝒴^0` (`lowBlocks`) and `𝒴^1`
(`topBlock`): `χ = χ^0 + χ^1`. -/
theorem chi_eq_low_add_top (x : ℕ) : Y.chi x = Y.lowBlocks.chi x + Y.topBlock.chi x :=
  length_filter_eq_add Y.cols (fun C => x ∈ C) (fun C => C.card = Y.topLen)

/-- The number `N_{jk}` of columns of `𝒴` that contain `k` and not `j` is the sum of the same
numbers for `𝒴^0` (`lowBlocks`) and `𝒴^1` (`topBlock`): `N_{jk} = N^0_{jk} + N^1_{jk}`. -/
theorem N_eq_low_add_top (j k : ℕ) : Y.N j k = Y.lowBlocks.N j k + Y.topBlock.N j k :=
  length_filter_eq_add Y.cols (fun C => k ∈ C ∧ j ∉ C) (fun C => C.card = Y.topLen)

theorem card_le_topLen {C : Finset ℕ} (hC : C ∈ Y.cols) : C.card ≤ Y.topLen :=
  Finset.le_sup (f := id) (List.mem_toFinset.2 (List.mem_map_of_mem hC))

theorem topLen_mem_lengths (h : Y.lengths.Nonempty) : Y.topLen ∈ Y.lengths := by
  obtain ⟨L, hL, hsup⟩ := Finset.exists_mem_eq_sup Y.lengths h id
  unfold topLen
  rw [hsup]
  exact hL

/-- Under the column condition every column of `𝒴^0` lies in every column of `𝒴^1`. -/
theorem low_subset_top (hC : Y.ColCond) {C D : Finset ℕ} (hCl : C ∈ Y.lowBlocks.cols)
    (hDt : D ∈ Y.topBlock.cols) : C ⊆ D := by
  simp only [lowBlocks, topBlock, block, List.mem_filter, decide_eq_true_eq] at hCl hDt
  have h1 := Y.card_le_topLen hCl.1
  have hlt : C.card < D.card := by omega
  rcases hC C hCl.1 D hDt.1 with h | h | ⟨h, _⟩
  · exact h
  · exact absurd (Finset.card_le_card h) (not_le.2 hlt)
  · omega

/-- Under the column condition, a row `x` with `χ^0_x > 0` (an entry of a column of `𝒴^0`) lies in
every column of `𝒴^1`. -/
theorem mem_top_of_low_chi_pos (hC : Y.ColCond) {x : ℕ} (h : 0 < Y.lowBlocks.chi x) :
    ∀ D ∈ Y.topBlock.cols, x ∈ D := by
  obtain ⟨C, hC'⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter, decide_eq_true_eq] at hC'
  exact fun D hD => Y.low_subset_top hC hC'.1 hD hC'.2

theorem not_mem_of_chi_eq_zero (Z : MWTab) {x : ℕ} (h : Z.chi x = 0) : ∀ C ∈ Z.cols, x ∉ C := by
  intro C hC hx
  unfold chi at h
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h
  simpa [hx] using h C hC

theorem N_eq_zero_of_forall_mem (Z : MWTab) {x : ℕ} (y : ℕ) (h : ∀ C ∈ Z.cols, x ∈ C) :
    Z.N x y = 0 := by
  unfold N
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro C hC
  simp [h C hC]

theorem N_eq_zero_of_forall_not_mem (Z : MWTab) (x : ℕ) {y : ℕ} (h : ∀ C ∈ Z.cols, y ∉ C) :
    Z.N x y = 0 := by
  unfold N
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro C hC
  simp [h C hC]

theorem N_eq_chi_of_forall_not_mem (Z : MWTab) {x : ℕ} (y : ℕ) (h : ∀ C ∈ Z.cols, x ∉ C) :
    Z.N x y = Z.chi y := by
  unfold N chi
  congr 1
  refine List.filter_congr fun C hC => ?_
  simp [h C hC]

/-- Under the column condition, for a row `x` with `χ^0_x > 0`, `χ^1_x` is the number `m_1` of
columns of `𝒴^1`. -/
theorem topBlock_chi_of_low_chi_pos (hC : Y.ColCond) {x : ℕ} (h : 0 < Y.lowBlocks.chi x) :
    Y.topBlock.chi x = (Y.block Y.topLen).length := by
  unfold chi
  rw [List.filter_eq_self.2]
  · rfl
  · intro D hD
    simpa using Y.mem_top_of_low_chi_pos hC h D hD

/-- For a nonempty multiset of columns, the factor `ψ^bl` (`psiBlocks b`) is multiplicative over
the blocks: `ψ^bl_𝒴 = ψ^bl_{𝒴^0} ψ^bl_{𝒴^1}`. -/
theorem psiBlocks_blocks {G : Type*} [DivisionCommMonoid G] (b : ℤ → ℕ → G)
    (h : Y.lengths.Nonempty) :
    Y.psiBlocks b = Y.lowBlocks.psiBlocks b * Y.topBlock.psiBlocks b := by
  have htop := Y.topLen_mem_lengths h
  have hlen : Y.lengths = insert Y.topLen Y.lowBlocks.lengths := by
    ext L
    simp only [lengths, lowBlocks, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩
      by_cases hCt : C.card = Y.topLen
      · exact Or.inl hCt
      · exact Or.inr ⟨C, ⟨hC, hCt⟩, rfl⟩
    · rintro (rfl | ⟨C, ⟨hC, _⟩, rfl⟩)
      · simpa [lengths] using htop
      · exact ⟨C, hC, rfl⟩
  have hnot : Y.topLen ∉ Y.lowBlocks.lengths := by
    simp [lengths, lowBlocks]
  have hlow : ∀ L ∈ Y.lowBlocks.lengths, Y.lowBlocks.block L = Y.block L := by
    intro L hL
    have hL' : L ≠ Y.topLen := fun h => hnot (h ▸ hL)
    simp only [block, lowBlocks, List.filter_filter]
    refine List.filter_congr fun C _ => ?_
    by_cases hC : C.card = L
    · simp [hC, hL']
    · simp [hC]
  have htoplen : Y.topBlock.lengths = {Y.topLen} := by
    ext L
    simp only [lengths, topBlock, block, List.mem_toFinset, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Finset.mem_singleton]
    constructor
    · rintro ⟨C, ⟨_, hC⟩, rfl⟩
      exact hC
    · rintro rfl
      simp only [lengths, List.mem_toFinset, List.mem_map] at htop
      obtain ⟨C, hC, hCt⟩ := htop
      exact ⟨C, ⟨hC, hCt⟩, hCt⟩
  have htopblock : Y.topBlock.block Y.topLen = Y.block Y.topLen := by
    simp only [block, topBlock, List.filter_filter]
    refine List.filter_congr fun C _ => ?_
    simp
  rw [psiBlocks_eq_prod_blockFactor, psiBlocks_eq_prod_blockFactor,
    psiBlocks_eq_prod_blockFactor, hlen, Finset.prod_insert hnot, htoplen, Finset.prod_singleton,
    htopblock, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun L hL => by rw [hlow L hL]

/-! ### The complement of a column -/

theorem mem_complCol {n : ℕ} {C : Finset ℕ} {x : ℕ} :
    x ∈ complCol n C ↔ x < n ∧ n - 1 - x ∉ C := by
  unfold complCol
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨hy, hyC⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [show n - 1 - (n - 1 - y) = y by omega]
  · rintro ⟨hx, hxC⟩
    exact ⟨n - 1 - x, ⟨by omega, hxC⟩, by omega⟩

theorem card_complCol {n : ℕ} {C : Finset ℕ} (hC : ∀ x ∈ C, x < n) :
    (complCol n C).card = n - C.card := by
  unfold complCol
  rw [Finset.card_image_of_injOn, Finset.card_sdiff_of_subset (fun x hx => Finset.mem_range.2 (hC x hx)),
    Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, Finset.mem_range] at ha hb
  simp only at hab
  omega

theorem complCol_complCol {n : ℕ} {C : Finset ℕ} (hC : ∀ x ∈ C, x < n) :
    complCol n (complCol n C) = C := by
  ext x
  rw [mem_complCol, mem_complCol]
  constructor
  · rintro ⟨hx, h⟩
    push_neg at h
    have := h (by omega)
    rwa [show n - 1 - (n - 1 - x) = x by omega] at this
  · intro hx
    have hxn := hC x hx
    refine ⟨hxn, fun ⟨_, h⟩ => h ?_⟩
    rwa [show n - 1 - (n - 1 - x) = x by omega]

theorem complCol_sdiff {n : ℕ} {C D : Finset ℕ} (hD : ∀ x ∈ D, x < n) :
    complCol n C \ complCol n D = (D \ C).image fun x => n - 1 - x := by
  ext x
  simp only [Finset.mem_sdiff, mem_complCol, Finset.mem_image]
  constructor
  · rintro ⟨⟨hx, hxC⟩, h⟩
    push_neg at h
    refine ⟨n - 1 - x, ⟨h hx, hxC⟩, by omega⟩
  · rintro ⟨y, ⟨hyD, hyC⟩, rfl⟩
    have hy := hD y hyD
    rw [show n - 1 - (n - 1 - y) = y by omega]
    exact ⟨⟨by omega, hyC⟩, fun h => h.2 hyD⟩

/-- The numbers `N` of `𝒴^c`: `N^c_{jk} = N_{n-1-k, n-1-j}`. -/
theorem N_compl {n : ℕ} (j k : Fin n) : (Y.compl n).N j k = Y.N k.rev j.rev := by
  unfold N compl
  simp only
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun C _ => ?_
  have hj := j.isLt
  have hk := k.isLt
  simp only [Function.comp, mem_complCol, Fin.val_rev, hj, hk, true_and, not_not]
  rw [show n - 1 - (j : ℕ) = n - ((j : ℕ) + 1) by omega,
    show n - 1 - (k : ℕ) = n - ((k : ℕ) + 1) by omega]
  by_cases h1 : n - ((j : ℕ) + 1) ∈ C <;> by_cases h2 : n - ((k : ℕ) + 1) ∈ C <;> simp [h1, h2]

/-- **Lemma 7.2.** For `β ∈ ℤ^n` and `λ = β + χ`,
`R_𝒴(X(β)) = ψ^bl_𝒴 Π_{j<k} Π_{i=0}^{N_{jk}-1} b(λ_j - λ_k + i, k - j) ·
b(β_j - β_k - 1 - i, k - j - 1)^{-1}`. -/
theorem R_eq_prod (n : ℕ) (β : Fin n → ℤ) :
    Y.R n β = Y.psiBlocks macB * ∏ k : Fin n, ∏ j ∈ Finset.univ.filter (· < k),
      ∏ i ∈ Finset.range (Y.N j k),
        macB (β j + (Y.chi j : ℤ) - (β k + (Y.chi k : ℤ)) + i) ((k : ℕ) - j) *
          (macB (β j - β k - 1 - i) ((k : ℕ) - j - 1))⁻¹ := by
  unfold R
  congr 1
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => ?_
  unfold PairForm.Gfac
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  · refine (Finset.prod_range_reflect _ _).symm.trans (Finset.prod_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have hc := Y.chi_add_N j k
    congr 1
    omega
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    ring

/-- **Lemma 7.2 for partitions**, in the notation of `MWRule.lean`: for columns with entries
less than `n` and `λ_j = μ_j + chi j`, `R_𝒴(X(μ)) = psiBlocks macB · pairProd μ λ macB`. -/
theorem R_rowVec_eq_pairProd {n : ℕ} (hY : Y.EntriesLT n) (μ lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) :
    Y.R n (PairForm.rowVec n μ) = Y.psiBlocks macB * Y.pairProd μ lam macB := by
  rw [R_eq_prod]
  congr 1
  unfold pairProd
  set F : ℕ → ℕ → QQt := fun j k => ∏ x ∈ Finset.range (Y.N j k),
    macB ((lam.rowLen j : ℤ) - lam.rowLen k + x) (k - j) /
      macB ((μ.rowLen j : ℤ) - μ.rowLen k - 1 - x) (k - j - 1) with hF
  have h1 : ∀ k : Fin n, ∀ j : Fin n,
      (∏ i ∈ Finset.range (Y.N j k),
        macB (PairForm.rowVec n μ j + (Y.chi j : ℤ) - (PairForm.rowVec n μ k + (Y.chi k : ℤ)) + i)
          ((k : ℕ) - j) *
        (macB (PairForm.rowVec n μ j - PairForm.rowVec n μ k - 1 - i) ((k : ℕ) - j - 1))⁻¹) =
        F j k := by
    intro k j
    rw [hF]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [PairForm.rowVec, hlam, div_eq_mul_inv]
    push_cast
    congr 2
  simp only [h1]
  rw [prod_fin_filter_lt n F]
  refine prod_range_eq_of_eq_one (c := min n Y.rows) (min_le_left _ _) (min_le_right _ _) ?_
  intro k hk
  refine Finset.prod_eq_one fun j _ => ?_
  rw [hF]
  simp only
  rw [Y.N_eq_zero_of_ge hY hk]
  rfl

end MWTab

namespace PairForm

open MWTab

variable {n : ℕ}

/-! ## Lemma 6.1 and the class of functions -/

/-! ### Polynomials vanishing on `X(D_M)` -/

/-- `a ↦ q^a` is injective on `ℤ`. -/
theorem macQ_zpow_injective : Function.Injective fun a : ℤ => (macQ : QQt) ^ a := by
  intro a b hab
  simp only at hab
  by_contra hne
  have h1 : (macQ : QQt) ^ (a - b) = 1 := by
    rw [zpow_sub₀ macQ_ne_zero, hab, div_self (zpow_ne_zero _ macQ_ne_zero)]
  have h2 := one_sub_macQ_zpow_mul_macT_pow_ne_zero (A := a - b) (n := 0)
    (Or.inl (sub_ne_zero.2 hne))
  rw [pow_zero, mul_one, h1, sub_self] at h2
  exact h2 rfl

/-- For `β' ∈ D_M` in `n` variables, `(b, β') ∈ D_M` in `n + 1` variables for all large `b`. -/
theorem exists_inD_cons {M : ℕ} {β' : Fin n → ℤ} (hβ' : InD M β') :
    ∃ B₀ : ℤ, ∀ b, B₀ ≤ b → InD M (Fin.cons b β' : Fin (n + 1) → ℤ) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, fun b hb => ⟨fun j k hjk => ?_, fun j _ => ?_⟩⟩
    · have := k.isLt
      omega
    · have hj : j = 0 := Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
      subst hj
      simpa using hb
  · set z : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩ with hz
    refine ⟨|β' z| + M, fun b hb => ⟨fun j k hjk => ?_, fun j hj => ?_⟩⟩
    · have hk0 : k ≠ 0 := by
        intro h
        subst h
        simp at hjk
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk0
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · have hk' : k' = z := Fin.ext (by simp at hjk; simp [hz, hjk])
        simp only [Fin.cons_zero, Fin.cons_succ, hk']
        have := le_abs_self (β' z)
        omega
      · simp only [Fin.cons_succ]
        exact hβ'.1 i k' (by simp at hjk; omega)
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp at hj
        omega
      · simp only [Fin.cons_succ]
        exact hβ'.2 i (by simp at hj; omega)

/-- A polynomial that vanishes at the points `(q^{β_j} c_j)_j`, `β ∈ D_M`, for nonzero
constants `c_j`, is `0`. By induction on `n`: for fixed `(β_1, …, β_{n-1}) ∈ D_M`, the polynomial
in the first variable has the roots `q^b c_0` for all large `b`. -/
theorem poly_eq_zero_of_eval_zero_on_D : ∀ {n : ℕ} (c : Fin n → QQt), (∀ j, c j ≠ 0) →
    ∀ (M : ℕ) (p : MvPolynomial (Fin n) QQt),
    (∀ β : Fin n → ℤ, InD M β → MvPolynomial.eval (fun j => macQ ^ β j * c j) p = 0) → p = 0
  | 0, c, _, M, p, h => by
    have h0 := h finZeroElim ⟨fun j => j.elim0, fun j => j.elim0⟩
    rw [MvPolynomial.eq_C_of_isEmpty p, MvPolynomial.eval_C] at h0
    rw [MvPolynomial.eq_C_of_isEmpty p, h0, map_zero]
  | n + 1, c, hc, M, p, h => by
    apply (MvPolynomial.finSuccEquiv QQt n).injective
    rw [map_zero]
    refine Polynomial.ext fun k => ?_
    rw [Polynomial.coeff_zero]
    refine poly_eq_zero_of_eval_zero_on_D (fun i => c i.succ) (fun i => hc _) M _
      fun β' hβ' => ?_
    set y : Fin n → QQt := fun j => macQ ^ β' j * c j.succ with hy
    have hroot : ∀ b : ℤ, InD M (Fin.cons b β' : Fin (n + 1) → ℤ) →
        (Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv QQt n p)).IsRoot
          (macQ ^ b * c 0) := by
      intro b hb
      rw [Polynomial.IsRoot.def, ← MvPolynomial.eval_eq_eval_mv_eval']
      have hx : (Fin.cons (macQ ^ b * c 0) y : Fin (n + 1) → QQt) =
          fun j => macQ ^ (Fin.cons b β' : Fin (n + 1) → ℤ) j * c j := by
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp
        · simp [hy]
      rw [hx]
      exact h _ hb
    obtain ⟨B₀, hB₀⟩ := exists_inD_cons hβ'
    have hpoly : Polynomial.map (MvPolynomial.eval y) (MvPolynomial.finSuccEquiv QQt n p) = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have hinj : Set.InjOn (fun b : ℤ => macQ ^ b * c 0) (Set.Ici B₀) := by
        intro a _ b _ hab
        exact macQ_zpow_injective (mul_right_cancel₀ (hc 0) hab)
      refine ((Set.Ici_infinite B₀).image hinj).mono ?_
      rintro _ ⟨b, hb, rfl⟩
      exact hroot b (hB₀ b hb)
    have := congrArg (fun g => Polynomial.coeff g k) hpoly
    simpa [Polynomial.coeff_map] using this

theorem ptX_ne_zero (β : Fin n → ℤ) (j : Fin n) : ptX β j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ macQ_ne_zero) (zpow_ne_zero _ macT_ne_zero)

/-- **Lemma 6.1 (density).** A function of the class `IsDensityFn` that vanishes on `D_M`
vanishes at every `β`. -/
theorem IsDensityFn.eq_zero_of_eq_zero_on_D {F : (Fin n → ℤ) → QQt} (hF : IsDensityFn F)
    (M : ℕ) (h0 : ∀ β, InD M β → F β = 0) (β : Fin n → ℤ) : F β = 0 := by
  obtain ⟨A, B, hAB⟩ := hF
  have hA : A = 0 := by
    refine poly_eq_zero_of_eval_zero_on_D (fun j => macT ^ (-(j : ℤ)))
      (fun j => zpow_ne_zero _ macT_ne_zero) M A fun β' hβ' => ?_
    have := (hAB β').2
    rw [h0 β' hβ', zero_mul] at this
    exact this.symm
  have h := (hAB β).2
  rw [hA, map_zero] at h
  exact (mul_eq_zero.1 h).resolve_right (hAB β).1

/-- Constant functions are in the class `IsDensityFn` of Lemma 6.1. -/
theorem IsDensityFn.const (c : QQt) : IsDensityFn (fun _ : Fin n → ℤ => c) :=
  ⟨MvPolynomial.C c, 1, fun β => ⟨by simp, by simp⟩⟩

/-- The class `IsDensityFn` is closed under sums. -/
theorem IsDensityFn.add {F G : (Fin n → ℤ) → QQt} (hF : IsDensityFn F) (hG : IsDensityFn G) :
    IsDensityFn (fun β => F β + G β) := by
  obtain ⟨A₁, B₁, h₁⟩ := hF
  obtain ⟨A₂, B₂, h₂⟩ := hG
  refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, fun β => ⟨?_, ?_⟩⟩
  · rw [map_mul]
    exact mul_ne_zero (h₁ β).1 (h₂ β).1
  · rw [map_mul, map_add, map_mul, map_mul, ← (h₁ β).2, ← (h₂ β).2]
    ring

/-- The class `IsDensityFn` is closed under products. -/
theorem IsDensityFn.mul {F G : (Fin n → ℤ) → QQt} (hF : IsDensityFn F) (hG : IsDensityFn G) :
    IsDensityFn (fun β => F β * G β) := by
  obtain ⟨A₁, B₁, h₁⟩ := hF
  obtain ⟨A₂, B₂, h₂⟩ := hG
  refine ⟨A₁ * A₂, B₁ * B₂, fun β => ⟨?_, ?_⟩⟩
  · rw [map_mul]
    exact mul_ne_zero (h₁ β).1 (h₂ β).1
  · rw [map_mul, map_mul, ← (h₁ β).2, ← (h₂ β).2]
    ring

/-- The class `IsDensityFn` is closed under finite sums. -/
theorem IsDensityFn.sum {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℤ) → QQt}
    (hF : ∀ i ∈ s, IsDensityFn (F i)) : IsDensityFn (fun β => ∑ i ∈ s, F i β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDensityFn.const (n := n) 0
  | insert _ _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact IsDensityFn.add (hF _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- The class `IsDensityFn` is closed under finite products. -/
theorem IsDensityFn.prod {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℤ) → QQt}
    (hF : ∀ i ∈ s, IsDensityFn (F i)) : IsDensityFn (fun β => ∏ i ∈ s, F i β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsDensityFn.const (n := n) 1
  | insert _ _ ha ih =>
    simp only [Finset.prod_insert ha]
    exact IsDensityFn.mul (hF _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- The value of a polynomial at `(q^{α_j} x_j)_j` is the value of a polynomial at `x`. -/
theorem exists_shift (α : Fin n → ℤ) (p : MvPolynomial (Fin n) QQt) :
    ∃ p' : MvPolynomial (Fin n) QQt, ∀ x : Fin n → QQt,
      MvPolynomial.eval x p' = MvPolynomial.eval (fun j => macQ ^ α j * x j) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨p₁, h₁⟩ := hp
    obtain ⟨p₂, h₂⟩ := hq
    exact ⟨p₁ + p₂, fun x => by simp only [map_add, h₁ x, h₂ x]⟩
  | mul_X p m hp =>
    obtain ⟨p', h'⟩ := hp
    exact ⟨p' * (MvPolynomial.C (macQ ^ α m) * MvPolynomial.X m), fun x => by
      simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, h' x]⟩

/-- The class `IsDensityFn` is stable under `X ↦ q^α X`, that is `β ↦ β + α`. -/
theorem IsDensityFn.comp_add {F : (Fin n → ℤ) → QQt} (hF : IsDensityFn F) (α : Fin n → ℤ) :
    IsDensityFn (fun β => F (β + α)) := by
  obtain ⟨A, B, h⟩ := hF
  obtain ⟨A', hA'⟩ := exists_shift α A
  obtain ⟨B', hB'⟩ := exists_shift α B
  have hpt : ∀ β : Fin n → ℤ, (fun j => macQ ^ α j * ptX β j) = ptX (β + α) := by
    intro β
    funext j
    simp only [ptX, Pi.add_apply, zpow_add₀ macQ_ne_zero]
    ring
  refine ⟨A', B', fun β => ?_⟩
  rw [hA', hB', hpt]
  exact h (β + α)

/-- The value of a polynomial at `(t^{1-n} x_{n-1-j}^{-1})_j`, times a power of `x_0 ⋯ x_{n-1}`,
is the value of a polynomial at `x`, for `x` with nonzero coordinates. -/
theorem exists_reflect (p : MvPolynomial (Fin n) QQt) :
    ∃ (D : ℕ) (p' : MvPolynomial (Fin n) QQt), ∀ x : Fin n → QQt, (∀ i, x i ≠ 0) →
      MvPolynomial.eval x p' =
        (∏ i, x i) ^ D * MvPolynomial.eval (fun j => macT ^ (1 - (n : ℤ)) * (x j.rev)⁻¹) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, MvPolynomial.C a, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨D₁, p₁, h₁⟩ := hp
    obtain ⟨D₂, p₂, h₂⟩ := hq
    refine ⟨D₁ + D₂, p₁ * (∏ i, MvPolynomial.X i) ^ D₂ + p₂ * (∏ i, MvPolynomial.X i) ^ D₁,
      fun x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X, h₁ x hx, h₂ x hx]
    ring
  | mul_X p m hp =>
    obtain ⟨D, p', h'⟩ := hp
    refine ⟨D + 1, p' * MvPolynomial.C (macT ^ (1 - (n : ℤ))) *
      ∏ i ∈ Finset.univ.erase m.rev, MvPolynomial.X i, fun x hx => ?_⟩
    simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, h' x hx]
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ m.rev)]
    have := hx m.rev
    field_simp
    ring

/-- The point `X(ι β)` of the reflected vector `ι β = (-β_{n-1-j})_j` has the coordinates
`X(ι β)_j = t^{1-n} X(β)_{n-1-j}^{-1}`. -/
theorem ptX_iotaVec (β : Fin n → ℤ) :
    ptX (iotaVec β) = fun j => macT ^ (1 - (n : ℤ)) * (ptX β j.rev)⁻¹ := by
  funext j
  have hj := j.isLt
  have hr : ((j.rev : ℕ) : ℤ) = (n : ℤ) - 1 - j := by
    simp only [Fin.val_rev]
    omega
  unfold ptX iotaVec
  rw [mul_inv, ← zpow_neg, ← zpow_neg, neg_neg, hr, mul_left_comm, ← zpow_add₀ macT_ne_zero]
  congr 2
  ring

/-- The class `IsDensityFn` is stable under `ι`, that is `β ↦ ι β`. -/
theorem IsDensityFn.comp_iota {F : (Fin n → ℤ) → QQt} (hF : IsDensityFn F) :
    IsDensityFn (fun β => F (iotaVec β)) := by
  obtain ⟨A, B, h⟩ := hF
  obtain ⟨DA, A', hA'⟩ := exists_reflect A
  obtain ⟨DB, B', hB'⟩ := exists_reflect B
  refine ⟨A' * (∏ i, MvPolynomial.X i) ^ DB, B' * (∏ i, MvPolynomial.X i) ^ DA, fun β => ?_⟩
  have hx : ∀ i, ptX β i ≠ 0 := ptX_ne_zero β
  have hP : (∏ i, ptX β i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx i
  simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_X, hA' _ hx, hB' _ hx, ← ptX_iotaVec]
  refine ⟨mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP) (h _).1) (pow_ne_zero _ hP), ?_⟩
  rw [← (h (iotaVec β)).2]
  ring

/-- `z_{jk}` at `X(β)` is `q^{β_j - β_k} t^{k-j}` for `j < k`. -/
theorem zRat_eq (β : Fin n → ℤ) {j k : Fin n} (hjk : j < k) :
    zRat β j k = macQ ^ (β j - β k) * macT ^ ((k : ℕ) - j) := by
  unfold zRat ptX
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  have hjk' : (j : ℕ) < k := hjk
  have e1 : (macT : QQt) ^ ((k : ℕ) - (j : ℕ)) = macT ^ (((k : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
    rw [← zpow_natCast]; congr 1; omega
  rw [e1, zpow_sub₀ hq, zpow_sub₀ ht, zpow_neg, zpow_neg]
  field_simp

/-- For `j < k`, `Gfac e v j k β` equals
`(1 - q^{v-e-1} t z)(1 - q^{-e} t^{-1} z) / ((1 - q^{v-e} z)(1 - q^{-e-1} z))` with
`z = z_{jk}` at `X(β)` (Lemma 6.3, values). -/
theorem Gfac_eq_zRat (e v : ℤ) {j k : Fin n} (hjk : j < k) (β : Fin n → ℤ) :
    Gfac e v j k β =
      ((1 - macQ ^ (v - e - 1) * macT * zRat β j k) * (1 - macQ ^ (-e) * macT⁻¹ * zRat β j k)) /
        ((1 - macQ ^ (v - e) * zRat β j k) * (1 - macQ ^ (-e - 1) * zRat β j k)) := by
  rw [zRat_eq β hjk]
  unfold Gfac macB
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  have hjk' : (j : ℕ) < k := hjk
  obtain ⟨d, hd⟩ : ∃ d, (k : ℕ) - j = d + 1 := ⟨(k : ℕ) - j - 1, by omega⟩
  rw [hd, Nat.add_sub_cancel]
  set D := β j - β k
  have e1 : macQ ^ (D + v - e - 1) * macT ^ (d + 1 + 1) =
      macQ ^ (v - e - 1) * macT * (macQ ^ D * macT ^ (d + 1)) := by
    rw [show D + v - e - 1 = (v - e - 1) + D by ring, zpow_add₀ hq]; ring
  have e2 : macQ ^ (D + v - e - 1 + 1) * macT ^ (d + 1) =
      macQ ^ (v - e) * (macQ ^ D * macT ^ (d + 1)) := by
    rw [show D + v - e - 1 + 1 = (v - e) + D by ring, zpow_add₀ hq]; ring
  have e3 : macQ ^ (D - e - 1) * macT ^ (d + 1) =
      macQ ^ (-e - 1) * (macQ ^ D * macT ^ (d + 1)) := by
    rw [show D - e - 1 = (-e - 1) + D by ring, zpow_add₀ hq]; ring
  have e4 : macQ ^ (D - e - 1 + 1) * macT ^ d =
      macQ ^ (-e) * macT⁻¹ * (macQ ^ D * macT ^ (d + 1)) := by
    have ht' : macT⁻¹ * macT ^ (d + 1) = macT ^ d := by
      rw [pow_succ, mul_comm, mul_assoc, mul_inv_cancel₀ ht, mul_one]
    rw [show D - e - 1 + 1 = (-e) + D by ring, zpow_add₀ hq, ← ht']; ring
  rw [e1, e2, e3, e4, inv_div, div_mul_div_comm]

/-- `G^{(e,v)}_{jk}` is in the class for `j < k`: with `A = (X_k - q^{v-e-1} t X_j)
(X_k - q^{-e} t^{-1} X_j)` and `B = (X_k - q^{v-e} X_j)(X_k - q^{-e-1} X_j)`, and `B(X(β)) ≠ 0`
because `X_j / X_k` at `X(β)` has the power `k - j ≥ 1` of `t`. -/
theorem isDensityFn_Gfac (e v : ℤ) {j k : Fin n} (hjk : j < k) :
    IsDensityFn (Gfac e v j k) := by
  refine ⟨(MvPolynomial.X k - MvPolynomial.C (macQ ^ (v - e - 1) * macT) * MvPolynomial.X j) *
      (MvPolynomial.X k - MvPolynomial.C (macQ ^ (-e) * macT⁻¹) * MvPolynomial.X j),
    (MvPolynomial.X k - MvPolynomial.C (macQ ^ (v - e)) * MvPolynomial.X j) *
      (MvPolynomial.X k - MvPolynomial.C (macQ ^ (-e - 1)) * MvPolynomial.X j), fun β => ?_⟩
  have hk := ptX_ne_zero β k
  have hz : zRat β j k = ptX β j / ptX β k := rfl
  have hjk' : (k : ℕ) - j ≠ 0 := by have : (j : ℕ) < k := hjk; omega
  have hfac : ∀ a : ℤ, 1 - macQ ^ a * zRat β j k ≠ 0 := by
    intro a
    rw [zRat_eq β hjk, ← mul_assoc, ← zpow_add₀ macQ_ne_zero]
    exact one_sub_macQ_zpow_mul_macT_pow_ne_zero (Or.inr hjk')
  have hev : ∀ c : QQt, MvPolynomial.eval (ptX β)
      (MvPolynomial.X k - MvPolynomial.C c * MvPolynomial.X j) = ptX β k * (1 - c * zRat β j k) := by
    intro c
    simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hz]
    field_simp
  rw [map_mul, map_mul, hev, hev, hev, hev]
  refine ⟨mul_ne_zero (mul_ne_zero hk (hfac _)) (mul_ne_zero hk (hfac _)), ?_⟩
  rw [Gfac_eq_zRat e v hjk β, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (hfac _) (hfac _))]
  ring

/-- For every set `S` of rows, the function `β ↦ Ψ_S(X(β))` is in the class `IsDensityFn` of
Lemma 6.1. -/
theorem isDensityFn_PsiSet (S : Finset (Fin n)) : IsDensityFn (PsiSet S) :=
  IsDensityFn.prod _ fun _ _ => IsDensityFn.prod _ fun _ hj =>
    isDensityFn_Gfac 0 0 (Finset.mem_filter.1 hj).2.1

/-- The weight `W_{(S_i)}` is in the class. -/
theorem isDensityFn_W (L : List (Finset (Fin n))) : IsDensityFn (W L) := by
  induction L with
  | nil => exact IsDensityFn.const 1
  | cons S L ih => exact IsDensityFn.mul (isDensityFn_PsiSet S) (ih.comp_add (indInt S))

/-- `Φ_{ν,χ}` is in the class `IsDensityFn`. -/
theorem isDensityFn_Phi (P : YoungDiagram → SymFun QQt) (ν : YoungDiagram) (χ : Fin n → ℕ) :
    IsDensityFn (Phi P ν χ) :=
  IsDensityFn.sum _ fun _ _ => IsDensityFn.mul (IsDensityFn.const _)
    (IsDensityFn.sum _ fun L _ => isDensityFn_W L)

/-- `R_𝒴` is in the class `IsDensityFn`. -/
theorem isDensityFn_R (Y : MWTab) : IsDensityFn (Y.R n) :=
  IsDensityFn.mul (IsDensityFn.const _) (IsDensityFn.prod _ fun _ _ =>
    IsDensityFn.prod _ fun _ hj => IsDensityFn.prod _ fun _ _ =>
      isDensityFn_Gfac _ _ (Finset.mem_filter.1 hj).2)

/-- The factor `B` of Lemma 10.1 is in the class `IsDensityFn`. -/
theorem isDensityFn_rowsB (m : ℕ) (χ : Fin n → ℕ) (I : Finset (Fin n)) :
    IsDensityFn (rowsB m χ I) :=
  IsDensityFn.prod _ fun _ _ => IsDensityFn.prod _ fun _ hj => IsDensityFn.prod _ fun _ _ =>
    isDensityFn_Gfac _ _ (Finset.mem_filter.1 hj).2.1

/-- The factor `C` of Lemma 10.1 is in the class `IsDensityFn`. -/
theorem isDensityFn_rowsC (χ : Fin n → ℕ) (I : Finset (Fin n)) : IsDensityFn (rowsC χ I) :=
  IsDensityFn.prod _ fun _ _ => IsDensityFn.prod _ fun _ hk => IsDensityFn.prod _ fun _ _ =>
    isDensityFn_Gfac _ _ (Finset.mem_filter.1 hk).2.1

/-! ## §6: Lemma 6.3, the remarks after Definition 6.2, invariances -/

/-- **Lemma 6.3, shifts.** `G^{(e,v)}_{jk}(q^α X) = G^{(e + α_k - α_j, v)}_{jk}(X)`. -/
theorem Gfac_shift (e v : ℤ) (j k : Fin n) (β α : Fin n → ℤ) :
    Gfac e v j k (β + α) = Gfac (e + α k - α j) v j k β := by
  unfold Gfac
  simp only [Pi.add_apply]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- **Lemma 6.3, values.** For `j < k`, `Gfac e v j k β` is the value at `X(β)` of the rational
function `G^{(e,v)}_{jk} = (1 - q^{v-e-1} t z)(1 - q^{-e} t^{-1} z) /
((1 - q^{v-e} z)(1 - q^{-e-1} z))`, `z = z_{jk} = X_j / X_k`. -/
theorem Gfac_eq_eval (e v : ℤ) {j k : Fin n} (hjk : j < k) (β : Fin n → ℤ) :
    Gfac e v j k β =
      ((1 - macQ ^ (v - e - 1) * macT * zRat β j k) * (1 - macQ ^ (-e) * macT⁻¹ * zRat β j k)) /
        ((1 - macQ ^ (v - e) * zRat β j k) * (1 - macQ ^ (-e - 1) * zRat β j k)) :=
  Gfac_eq_zRat e v hjk β

/-- Invariance of `G^{(e,v)}_{jk}` under `X ↦ q^c X` (§6: `f(cX) = f(X)` for `f ∈ 𝒪`). -/
theorem Gfac_add_const (e v : ℤ) (j k : Fin n) (β : Fin n → ℤ) (c : ℤ) :
    Gfac e v j k (β + fun _ => c) = Gfac e v j k β := by
  rw [Gfac_shift]
  simp

/-- `Ψ_S` is invariant under `X ↦ q^c X`. -/
theorem PsiSet_add_const (S : Finset (Fin n)) (β : Fin n → ℤ) (c : ℤ) :
    PsiSet S (β + fun _ => c) = PsiSet S β := by
  unfold PsiSet
  simp only [Gfac_add_const]

/-- The weight `W_{(S_i)}` is invariant under `X ↦ q^c X`. -/
theorem W_add_const (L : List (Finset (Fin n))) (β : Fin n → ℤ) (c : ℤ) :
    W L (β + fun _ => c) = W L β := by
  induction L generalizing β with
  | nil => rfl
  | cons S L ih =>
    simp only [W, PsiSet_add_const]
    rw [show β + (fun _ => c) + indInt S = (β + indInt S) + fun _ => c by abel, ih]

/-- Invariance of `Φ_{ν,χ}` under `X ↦ q^c X`. Used in the proof of Lemma 9.2. -/
theorem Phi_add_const (P : YoungDiagram → SymFun QQt) (ν : YoungDiagram) (χ : Fin n → ℕ)
    (β : Fin n → ℤ) (c : ℤ) : Phi P ν χ (β + fun _ => c) = Phi P ν χ β := by
  unfold Phi Wsum
  simp only [W_add_const]

/-- `ι` on the factors (§9): `ι z_{jk} = z_{n-1-k, n-1-j}`, rows from `0`, so
`G^{(e,v)}_{jk}(X(ι β)) = G^{(e,v)}_{n-1-k, n-1-j}(X(β))`. -/
theorem Gfac_iota (e v : ℤ) (j k : Fin n) (β : Fin n → ℤ) :
    Gfac e v j k (iotaVec β) = Gfac e v k.rev j.rev β := by
  unfold Gfac iotaVec
  have hj := j.isLt
  have hk := k.isLt
  have h1 : ((j.rev : ℕ) - (k.rev : ℕ)) = (k : ℕ) - j := by
    simp only [Fin.val_rev]; omega
  rw [h1]
  congr 1
  · congr 1; ring
  · congr 2; ring

/-- The recursive weight is the product of Definition 6.2:
`W_{(S_i)}(X) = Π_i Ψ_{S_i}(q^{ε_{S_1} + ⋯ + ε_{S_{i-1}}} X)`. -/
theorem W_eq_prod (L : List (Finset (Fin n))) (β : Fin n → ℤ) :
    W L β = ∏ i : Fin L.length,
      PsiSet (L.get i) (β + ∑ i' ∈ Finset.univ.filter (· < i), indInt (L.get i')) := by
  induction L generalizing β with
  | nil => simp [W]
  | cons S L ih =>
    rw [W, ih]
    erw [Fin.prod_univ_succ]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      rw [add_assoc]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      erw [Fin.sum_univ_succ]
      simp [Fin.succ_lt_succ_iff]

/-- Membership in `Ch(χ, κ)` is `IsChainOf χ κ`. -/
theorem mem_Ch {χ : Fin n → ℕ} {κ : List ℕ} {L : List (Finset (Fin n))} :
    L ∈ Ch χ κ ↔ IsChainOf χ κ L := by
  unfold Ch
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · exact fun h => h.2
  · intro h
    have hl : κ.length = L.length := by rw [← h.1, List.length_map]
    refine ⟨⟨fun i => L.get (i.cast hl), Finset.mem_univ _, ?_⟩, h⟩
    apply List.ext_get
    · simp [hl]
    · intro i h1 h2
      simp

/-- The weight of a list of `a` empty sets of rows is `1`: `W_{(∅, …, ∅)}(X(β)) = 1` for every
`β`. -/
theorem W_replicate_empty (a : ℕ) (β : Fin n → ℤ) : W (List.replicate a ∅) β = 1 := by
  induction a generalizing β with
  | zero => rfl
  | succ a ih =>
    rw [List.replicate_succ, W, ih]
    simp [PsiSet]

/-- Empty sets at the end of a sequence do not change its weight. -/
theorem W_append_replicate_empty (L : List (Finset (Fin n))) (a : ℕ) (β : Fin n → ℤ) :
    W (L ++ List.replicate a ∅) β = W L β := by
  induction L generalizing β with
  | nil => simpa [W] using W_replicate_empty a β
  | cons S L ih => rw [List.cons_append, W, W, ih]

/-- The sequences in `Ch(χ, κ + (0, …, 0))` are those of `Ch(χ, κ)` followed by empty sets. -/
theorem Ch_append_zeros (χ : Fin n → ℕ) (κ : List ℕ) (a : ℕ) :
    Ch χ (κ ++ List.replicate a 0) = (Ch χ κ).image (· ++ List.replicate a ∅) := by
  ext L'
  rw [Finset.mem_image]
  simp only [mem_Ch]
  constructor
  · rintro ⟨h1, h2⟩
    have hlen : L'.length = κ.length + a := by
      rw [← List.length_map (as := L') Finset.card, h1]; simp
    have htake : (L'.take κ.length).map Finset.card = κ := by
      rw [List.map_take, h1, List.take_left']
      rfl
    have hdrop : L'.drop κ.length = List.replicate a ∅ := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp [hlen], fun S hS => ?_⟩
      have h3 : (L'.drop κ.length).map Finset.card = List.replicate a 0 := by
        rw [List.map_drop, h1, List.drop_left']
        rfl
      have h4 : S.card ∈ List.replicate a 0 := h3 ▸ List.mem_map_of_mem hS
      exact Finset.card_eq_zero.1 (List.eq_of_mem_replicate h4)
    have hsplit : L' = L'.take κ.length ++ List.replicate a ∅ := by
      rw [← hdrop, List.take_append_drop]
    refine ⟨L'.take κ.length, ⟨htake, fun j => ?_⟩, hsplit.symm⟩
    have := h2 j
    rw [hsplit, List.map_append, List.sum_append] at this
    simpa [indNat] using this
  · rintro ⟨L, ⟨h1, h2⟩, rfl⟩
    refine ⟨by simp [h1], fun j => ?_⟩
    rw [List.map_append, List.sum_append, h2 j]
    simp [indNat]

/-- Remark after Definition 6.2: terms `κ_i = 0` can be added to `κ` without changing
`W_{χ,κ}`, since `Ψ_∅ = 1`. -/
theorem Wsum_append_zeros (χ : Fin n → ℕ) (κ : List ℕ) (a : ℕ) (β : Fin n → ℤ) :
    Wsum χ (κ ++ List.replicate a 0) β = Wsum χ κ β := by
  unfold Wsum
  rw [Ch_append_zeros, Finset.sum_image (fun L _ L' _ h => List.append_cancel_right h)]
  simp only [W_append_replicate_empty]

/-- Remark after Definition 6.2: `Ch(χ, κ)` is empty if some `κ_i` exceeds the number of nonzero
terms of `χ`. -/
theorem Ch_eq_empty_of_mem_gt (χ : Fin n → ℕ) (κ : List ℕ) (r : ℕ) (hr : r ∈ κ)
    (h : (Finset.univ.filter fun j => χ j ≠ 0).card < r) : Ch χ κ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨h1, h2⟩ := mem_Ch.1 hL
  rw [← h1, List.mem_map] at hr
  obtain ⟨S, hS, rfl⟩ := hr
  have hsub : S ⊆ Finset.univ.filter fun j => χ j ≠ 0 := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← h2 j]
    have h3 : indNat S j ≤ (L.map fun S => indNat S j).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hS)
    simp only [indNat] at h3 ⊢
    rw [if_pos hj] at h3
    omega
  exact absurd (Finset.card_le_card hsub) (not_le.2 h)

/-- Remark after Definition 6.2: `Ch(χ, κ)` is empty if some `χ_j` exceeds the number of terms of
`κ`. -/
theorem Ch_eq_empty_of_length_lt (χ : Fin n → ℕ) (κ : List ℕ) (j : Fin n)
    (h : κ.length < χ j) : Ch χ κ = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨h1, h2⟩ := mem_Ch.1 hL
  have hlen : L.length = κ.length := by rw [← h1, List.length_map]
  have h3 : (L.map fun S => indNat S j).sum ≤ (L.map fun S => indNat S j).length • 1 := by
    apply List.sum_le_card_nsmul
    intro x hx
    obtain ⟨S, _, rfl⟩ := List.mem_map.1 hx
    unfold indNat; split_ifs <;> simp
  rw [h2 j] at h3
  simp only [List.length_map, hlen, smul_eq_mul, mul_one] at h3
  omega

/-! ## §6: Lemmas 6.4 and 6.5 -/

/-! ### Products over pairs of rows, continued -/

theorem prod_mem_filter_eq {M : Type*} [CommMonoid M] (A : Finset (Fin n))
    (p : Fin n → Fin n → Prop) [DecidableRel p] (F : Fin n → Fin n → M) :
    ∏ k ∈ A, ∏ j ∈ Finset.univ.filter (p k), F j k =
      ∏ k, ∏ j, if k ∈ A ∧ p k j then F j k else 1 := by
  have e : ∀ g : Fin n → M, ∏ k ∈ A, g k = ∏ k, if k ∈ A then g k else 1 := fun g => by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [e]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Finset.prod_filter]
  by_cases hk : k ∈ A <;> simp [hk]

theorem prod_mem_filter_eq_swap {M : Type*} [CommMonoid M] (A : Finset (Fin n))
    (p : Fin n → Fin n → Prop) [DecidableRel p] (F : Fin n → Fin n → M) :
    ∏ j ∈ A, ∏ k ∈ Finset.univ.filter (p j), F j k =
      ∏ k, ∏ j, if j ∈ A ∧ p j k then F j k else 1 := by
  rw [prod_mem_filter_eq A p (fun k j => F j k), Finset.prod_comm]

/-! ### One strip -/

/-- The factor of a pair in Lemma 6.4: for `a, l ≥ 1`, `b(a - 1, l) b(a - 1, l - 1)^{-1}` is the
factor of (M3) with `μ_i - μ_j = a` and `j - i = l`. -/
theorem macB_ratio {a l : ℕ} (hl : 1 ≤ l) (ha : 1 ≤ a) :
    macB ((a : ℤ) - 1) l * (macB ((a : ℤ) - 1) (l - 1))⁻¹ =
      ((1 - macQ ^ a * macT ^ (l - 1)) * (1 - macQ ^ (a - 1) * macT ^ (l + 1))) /
        ((1 - macQ ^ a * macT ^ l) * (1 - macQ ^ (a - 1) * macT ^ l)) := by
  unfold macB
  have e1 : ((a : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) := by omega
  have e2 : ((a : ℤ) - 1 + 1) = ((a : ℕ) : ℤ) := by ring
  rw [e2, e1, zpow_natCast, zpow_natCast, show l - 1 + 1 = l by omega, inv_div,
    div_mul_div_comm]
  ring

/-- If `β + ε_S` is not antitone for an antitone `β`, a factor of `Ψ_S(X(β))` is
`b(-1, 1) b(-1, 0)^{-1} = 0`. -/
theorem PsiSet_eq_zero_of_not_antitone {β : Fin n → ℤ} (hβ : Antitone β) (S : Finset (Fin n))
    (hS : ¬ Antitone (β + indInt S)) : PsiSet S β = 0 := by
  classical
  simp only [Antitone, not_forall, not_le] at hS
  obtain ⟨a, b, hab, hlt⟩ := hS
  simp only [Pi.add_apply, indInt] at hlt
  have hβab := hβ hab
  have haS : a ∉ S := by
    intro h
    split_ifs at hlt <;> omega
  have hbS : b ∈ S := by
    by_contra h
    rw [if_neg haS, if_neg h] at hlt
    omega
  have heq : β a = β b := by
    rw [if_neg haS, if_pos hbS] at hlt
    omega
  have hab' : (a : ℕ) < b := by
    rcases (Nat.lt_or_ge (a : ℕ) b) with h | h
    · exact h
    · exfalso
      have : a = b := Fin.ext (le_antisymm hab h)
      exact haS (this ▸ hbS)
  -- the least row `c > a` in `S`, and the row `c - 1 ∉ S` above it
  have hex : ∃ c : ℕ, ∃ hc : c < n, (a : ℕ) < c ∧ (⟨c, hc⟩ : Fin n) ∈ S :=
    ⟨b, b.isLt, hab', hbS⟩
  set c := Nat.find hex with hcdef
  obtain ⟨hcn, hac, hcS⟩ := Nat.find_spec hex
  have hcb : c ≤ b := Nat.find_min' hex ⟨b.isLt, hab', hbS⟩
  set k : Fin n := ⟨c, hcn⟩ with hk
  set j : Fin n := ⟨c - 1, by omega⟩ with hj
  have hjS : j ∉ S := by
    by_cases hca : c - 1 = (a : ℕ)
    · have : j = a := Fin.ext hca
      rw [this]
      exact haS
    · intro hjS'
      have := Nat.find_min hex (show c - 1 < c by omega)
      exact this ⟨by omega, by omega, hjS'⟩
  have hjk : j < k := by
    show (j : ℕ) < k
    simp only [hj, hk]
    omega
  have hβjk : β j = β k := by
    have h1 := hβ (show a ≤ j from by show (a : ℕ) ≤ j; simp only [hj]; omega)
    have h2 := hβ (show j ≤ k from hjk.le)
    have h3 := hβ (show k ≤ b from by show (k : ℕ) ≤ b; simp only [hk]; omega)
    omega
  unfold PsiSet
  refine Finset.prod_eq_zero hcS (Finset.prod_eq_zero (i := j) ?_ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjk, hjS⟩
  · unfold Gfac
    have e : ((k : ℕ) - (j : ℕ) - 1) = 0 := by
      simp only [hj, hk]
      omega
    rw [e, hβjk]
    have hb0 : macB (β k - β k - 0 - 1) 0 = 0 := by
      unfold macB
      simp
    rw [hb0, inv_zero, mul_zero]

/-- `W_{(S_i)}(X(β)) = 0` for antitone `β` if `β + Σ_i ε_{S_i}` is not antitone (the first part
of Lemma 6.5(c)). -/
theorem W_eq_zero_of_not_antitone (L : List (Finset (Fin n))) : ∀ β : Fin n → ℤ, Antitone β →
    ¬ Antitone (β + fun j => ((L.map fun S => indNat S j).sum : ℤ)) → W L β = 0 := by
  induction L with
  | nil =>
    intro β hβ h
    exfalso
    apply h
    convert hβ using 1
    funext j
    simp
  | cons S L ih =>
    intro β hβ h
    rw [W]
    by_cases hS : Antitone (β + indInt S)
    · rw [ih (β + indInt S) hS, mul_zero]
      intro h'
      apply h
      have e : β + (fun j => (((S :: L).map fun S => indNat S j).sum : ℤ)) =
          β + indInt S + fun j => ((L.map fun S => indNat S j).sum : ℤ) := by
        funext j
        simp only [Pi.add_apply, List.map_cons, List.sum_cons, indInt, indNat]
        split_ifs <;> push_cast <;> ring
      rw [e]
      exact h'
    · rw [PsiSet_eq_zero_of_not_antitone hβ S hS, zero_mul]

/-- **Lemma 6.4 (one strip), first case.** Let `μ` be a partition and `S ⊆ [n]`. If `λ` is a
partition with `ℓ(λ) ≤ n` and `λ_i = μ_i + ε_S(i)` for `i < n` (so `λ = μ + ε_S`), then
`Ψ_S(X(μ)) = ψ'_{λ/μ}`. No hypothesis on Macdonald polynomials is used. The note also assumes
`ℓ(μ) ≤ n`. -/
theorem PsiSet_rowVec_eq (μ lam : YoungDiagram) (hlam : lam.length ≤ n)
    (S : Finset (Fin n)) (hS : ∀ i : Fin n, lam.rowLen i = μ.rowLen i + indNat S i) :
    PsiSet S (rowVec n μ) = vPieriCoeff μ lam := by
  classical
  set H : ℕ → ℕ → QQt := fun j k =>
    if lam.rowLen j = μ.rowLen j ∧ lam.rowLen k = μ.rowLen k + 1 then
      ((1 - macQ ^ (μ.rowLen j - μ.rowLen k) * macT ^ (k - j - 1)) *
        (1 - macQ ^ (lam.rowLen j - lam.rowLen k) * macT ^ (k - j + 1))) /
      ((1 - macQ ^ (μ.rowLen j - μ.rowLen k) * macT ^ (k - j)) *
        (1 - macQ ^ (lam.rowLen j - lam.rowLen k) * macT ^ (k - j)))
    else 1 with hH
  have hmemS : ∀ i : Fin n, i ∈ S ↔ lam.rowLen i = μ.rowLen i + 1 := by
    intro i
    have := hS i
    unfold indNat at this
    split_ifs at this with h <;> simp [h, this]
  have hnmemS : ∀ i : Fin n, i ∉ S ↔ lam.rowLen i = μ.rowLen i := by
    intro i
    have := hS i
    unfold indNat at this
    split_ifs at this with h <;> simp [h, this]
  -- both sides are the product of `H j k` over `j < k < n`
  have hL : PsiSet S (rowVec n μ) = ∏ k ∈ Finset.range n, ∏ j ∈ Finset.range k, H j k := by
    unfold PsiSet
    rw [prod_mem_filter_eq, ← prod_fin_filter_lt n H]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjk : j < k
    · simp only [hjk, true_and, if_true]
      rw [hH]
      simp only [← hmemS, ← hnmemS]
      by_cases hc : k ∈ S ∧ j ∉ S
      · rw [if_pos hc, if_pos hc.symm]
        have hk := (hmemS k).1 hc.1
        have hj := (hnmemS j).1 hc.2
        have hanti := lam.rowLen_anti j k hjk.le
        have hjk' : (j : ℕ) < k := hjk
        unfold Gfac rowVec
        have e : (μ.rowLen j : ℤ) - μ.rowLen k + 0 - 0 - 1 =
            ((μ.rowLen j - μ.rowLen k : ℕ) : ℤ) - 1 := by omega
        have e' : (μ.rowLen j : ℤ) - μ.rowLen k - 0 - 1 =
            ((μ.rowLen j - μ.rowLen k : ℕ) : ℤ) - 1 := by omega
        rw [e, e', macB_ratio (by omega) (by omega)]
        rw [show lam.rowLen j - lam.rowLen k = μ.rowLen j - μ.rowLen k - 1 by omega]
      · rw [if_neg hc, if_neg (fun h => hc h.symm)]
    · simp [hjk]
  have hR : vPieriCoeff μ lam = ∏ k ∈ Finset.range n, ∏ j ∈ Finset.range k, H j k := by
    unfold vPieriCoeff
    simp only [Finset.prod_filter]
    refine prod_range_eq_of_eq_one (c := lam.length) le_rfl hlam ?_
    intro k hk
    refine Finset.prod_eq_one fun j _ => ?_
    rw [if_neg]
    rintro ⟨_, h2⟩
    rw [rowLen_eq_zero_of_length_le hk] at h2
    omega
  rw [hL, hR]

/-- **Lemma 6.4 (one strip), second case.** If `μ + ε_S` is not a partition, then
`Ψ_S(X(μ)) = 0`. The note also assumes `ℓ(μ) ≤ n`. -/
theorem PsiSet_rowVec_eq_zero (μ : YoungDiagram) (S : Finset (Fin n))
    (hS : ¬ Antitone fun i : Fin n => μ.rowLen i + indNat S i) :
    PsiSet S (rowVec n μ) = 0 := by
  apply PsiSet_eq_zero_of_not_antitone
  · intro a b hab
    exact Nat.cast_le.2 (μ.rowLen_anti a b hab)
  · intro hanti
    apply hS
    intro a b hab
    have := hanti hab
    simp only [Pi.add_apply, rowVec, indInt, indNat] at this ⊢
    split_ifs at this ⊢ <;> omega

/-! ### Chains of vertical strips -/

/-- `macPCoeff` is linear in the symmetric function. -/
theorem macPCoeff_sum_smul {ι : Type*} (P : YoungDiagram → SymFun QQt) (s : Finset ι)
    (c : ι → QQt) (g : ι → SymFun QQt) (lam : YoungDiagram) :
    macPCoeff macQ macT P (∑ i ∈ s, c i • g i) lam =
      ∑ i ∈ s, c i * macPCoeff macQ macT P (g i) lam := by
  unfold macPCoeff
  rw [macForm_sum_smul_left, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]

open Classical in
/-- The coefficient of `P_τ` in `P_ρ` is `δ_{τρ}`. -/
theorem macPCoeff_P {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ρ τ : YoungDiagram) : macPCoeff macQ macT P (P ρ) τ = if τ = ρ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact macPCoeff_eq_of_eq_sum hP (s := {τ}) (a := fun _ => 1) (by simp)
      (Finset.mem_singleton_self τ)
  · unfold macPCoeff
    rw [hP.orthogonal ρ τ (Ne.symm h), zero_div]

/-- If `μ ⊆ λ`, then `μ_i ≤ λ_i` for every row `i`. -/
theorem rowLen_le_of_le' {μ lam : YoungDiagram} (h : μ ≤ lam) (i : ℕ) :
    μ.rowLen i ≤ lam.rowLen i := by
  by_contra hlt
  push_neg at hlt
  have h1 : (i, lam.rowLen i) ∈ μ := mem_iff_lt_rowLen.2 hlt
  have h2 := mem_iff_lt_rowLen.1 (h h1)
  omega

theorem length_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) : μ.length ≤ lam.length := by
  by_contra hlt
  push_neg at hlt
  have h1 : (lam.length, 0) ∈ μ := mem_iff_lt_colLen.2 hlt
  have h2 := mem_iff_lt_colLen.1 (h h1)
  exact lt_irrefl _ h2

/-- Two partitions with at most `n` rows and the same rows `i < n` are equal. -/
theorem eq_of_rowLen_fin_eq {μ lam : YoungDiagram} (hμ : μ.length ≤ n) (hlam : lam.length ≤ n)
    (h : ∀ i : Fin n, μ.rowLen i = lam.rowLen i) : μ = lam := by
  ext ⟨i, j⟩
  show (i, j) ∈ μ ↔ (i, j) ∈ lam
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  by_cases hi : i < n
  · have hh : μ.rowLen i = lam.rowLen i := h ⟨i, hi⟩
    rw [hh]
  · rw [rowLen_eq_zero_of_length_le (by omega), rowLen_eq_zero_of_length_le (by omega)]

/-- For `ℓ(μ) ≤ n`, `|μ| = μ_0 + ⋯ + μ_{n-1}`. -/
theorem size_eq_sum_fin {μ : YoungDiagram} (hμ : μ.length ≤ n) :
    μ.size = ∑ i : Fin n, μ.rowLen i := by
  rw [size_eq_sum_range μ hμ, Fin.sum_univ_eq_sum_range (fun i => μ.rowLen i) n]

/-- The number of elements of a set `S` of rows is the sum of its indicator vector:
`|S| = Σ_x ε_S(x)`. -/
theorem card_eq_sum_indNat (S : Finset (Fin n)) : S.card = ∑ x : Fin n, indNat S x := by
  unfold indNat
  rw [Finset.sum_boole]
  simp

/-- The coefficient of `P_τ` in `P_ρ e_{κ_1} ⋯ e_{κ_p}` is `0` unless `ρ ⊆ τ`. -/
theorem le_of_macPCoeff_ne_zero (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (κ : List ℕ) : ∀ ρ τ : YoungDiagram,
    macPCoeff macQ macT P (P ρ * (κ.map eFun).prod) τ ≠ 0 → ρ ≤ τ := by
  classical
  induction κ with
  | nil =>
    intro ρ τ h
    simp only [List.map_nil, List.prod_nil, mul_one] at h
    rw [macPCoeff_P hP] at h
    split_ifs at h with heq
    · rw [heq]
    · exact absurd rfl h
  | cons k κ ih =>
    intro ρ τ h
    simp only [List.map_cons, List.prod_cons] at h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [eFun_zero, one_mul] at h
      exact ih ρ τ h
    · rw [← mul_assoc, hV P hP ρ k hk, Finset.sum_mul] at h
      simp only [smul_mul_assoc] at h
      rw [macPCoeff_sum_smul] at h
      obtain ⟨lam', hlam', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact le_trans (Finset.mem_filter.1 hlam').2.1 (ih lam' τ (right_ne_zero_of_mul hne))

/-- `W_{χ,()} = 1` if `χ = 0`, and `0` otherwise. -/
theorem Wsum_nil (χ : Fin n → ℕ) (β : Fin n → ℤ) :
    Wsum χ [] β = if ∀ j, χ j = 0 then 1 else 0 := by
  classical
  unfold Wsum
  split_ifs with h
  · have : Ch χ [] = {[]} := by
      ext L
      rw [mem_Ch, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _⟩
        exact List.map_eq_nil_iff.1 h1
      · rintro rfl
        exact ⟨rfl, fun j => by simp [h j]⟩
    rw [this, Finset.sum_singleton]
    rfl
  · have : Ch χ [] = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro L hL
      obtain ⟨h1, h2⟩ := mem_Ch.1 hL
      rw [List.map_eq_nil_iff.1 h1] at h2
      exact h fun j => by simpa using (h2 j).symm
    rw [this, Finset.sum_empty]

/-- **The first set of a chain.** `W_{χ,(k,κ)}(X) = Σ_S Ψ_S(X) W_{χ-ε_S,κ}(q^{ε_S} X)`, the sum
over the sets `S` of `k` rows with `ε_S ≤ χ`. -/
theorem Wsum_cons (χ : Fin n → ℕ) (k : ℕ) (κ : List ℕ) (β : Fin n → ℤ) :
    Wsum χ (k :: κ) β = ∑ S ∈ (Finset.univ.powersetCard k).filter
      (fun S => ∀ j, indNat S j ≤ χ j),
      PsiSet S β * Wsum (fun j => χ j - indNat S j) κ (β + indInt S) := by
  classical
  unfold Wsum
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => x.1 :: x.2) (fun L _ => ⟨L.headI, L.tail⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, L'⟩ hx
    rw [Finset.mem_sigma] at hx
    dsimp only at hx ⊢
    obtain ⟨hS, hL'⟩ := hx
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨h1, h2⟩ := mem_Ch.1 hL'
    rw [mem_Ch]
    refine ⟨by simp [hS.1.2, h1], fun j => ?_⟩
    have h2j := h2 j
    have h3 := hS.2 j
    simp only [List.map_cons, List.sum_cons] at h2j ⊢
    omega
  · intro L hL
    obtain ⟨h1, h2⟩ := mem_Ch.1 hL
    cases L with
    | nil => simp at h1
    | cons S L' =>
      simp only [List.headI, List.tail]
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard, mem_Ch]
      dsimp only
      simp only [List.map_cons, List.cons.injEq] at h1
      refine ⟨⟨⟨Finset.subset_univ _, h1.1⟩, fun j => ?_⟩, h1.2, fun j => ?_⟩
      · have := h2 j
        simp only [List.map_cons, List.sum_cons] at this ⊢
        omega
      · have := h2 j
        simp only [List.map_cons, List.sum_cons] at this ⊢
        omega
  · rintro ⟨S, L'⟩ _
    rfl
  · intro L hL
    obtain ⟨h1, _⟩ := mem_Ch.1 hL
    cases L with
    | nil => simp at h1
    | cons S L' => rfl
  · rintro ⟨S, L'⟩ _
    rfl

theorem Wsum_cons_zero (χ : Fin n → ℕ) (κ : List ℕ) (β : Fin n → ℤ) :
    Wsum χ (0 :: κ) β = Wsum χ κ β := by
  classical
  rw [Wsum_cons, Finset.powersetCard_zero, Finset.filter_singleton, if_pos (by simp [indNat]),
    Finset.sum_singleton]
  have h1 : PsiSet (∅ : Finset (Fin n)) β = 1 := by simp [PsiSet]
  have h2 : (fun j => χ j - indNat (∅ : Finset (Fin n)) j) = χ := by funext j; simp [indNat]
  have h3 : β + indInt (∅ : Finset (Fin n)) = β := by funext j; simp [indInt]
  rw [h1, h2, h3, one_mul]

/-- The partition `μ + ε_S` when this is antitone, and `⊥` otherwise. -/
def addStrip (μ : YoungDiagram) (S : Finset (Fin n)) : YoungDiagram :=
  if h : Antitone (fun i : Fin n => μ.rowLen i + indNat S i) then YoungDiagram.ofAntitone _ h
  else ⊥

/-- If `μ + ε_S` is weakly decreasing on the rows `i < n`, then `addStrip μ S` has the rows
`μ_i + ε_S(i)` for `i < n`. -/
theorem rowLen_addStrip {μ : YoungDiagram} {S : Finset (Fin n)}
    (h : Antitone (fun i : Fin n => μ.rowLen i + indNat S i)) (i : Fin n) :
    (addStrip μ S).rowLen i = μ.rowLen i + indNat S i := by
  rw [addStrip, dif_pos h, rowLen_ofAntitone]

/-- `addStrip μ S` has at most `n` rows. -/
theorem length_addStrip_le (μ : YoungDiagram) (S : Finset (Fin n)) :
    (addStrip μ S).length ≤ n := by
  unfold addStrip
  split_ifs with h
  · exact length_ofAntitone_le _ _
  · show (⊥ : YoungDiagram).colLen 0 ≤ n
    have : (⊥ : YoungDiagram).colLen 0 = 0 := by
      by_contra hne
      have := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
      exact YoungDiagram.notMem_bot _ this
    omega

/-- For `ℓ(μ) ≤ n`, sum over the vertical `k`-strips `λ/μ` with `ℓ(λ) ≤ n` by choosing the
`k` rows `S` that gain a box. The new row lengths `μ + ε_S` must be weakly decreasing.
This reindexing works for summands in any additive commutative monoid. -/
theorem sum_vStrips_eq {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (hμ : μ.length ≤ n)
    (k : ℕ) (f : YoungDiagram → M) :
    ∑ lam ∈ (vStrips μ k).filter (fun lam => lam.length ≤ n), f lam =
      ∑ S ∈ (Finset.univ.powersetCard k).filter
        (fun S : Finset (Fin n) => Antitone fun i : Fin n => μ.rowLen i + indNat S i),
        f (addStrip μ S) := by
  classical
  have hmemV : ∀ lam, lam ∈ vStrips μ k ↔
      lam.size = μ.size + k ∧ μ ≤ lam ∧ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1 := by
    intro lam
    unfold vStrips
    rw [Finset.mem_filter]
    exact and_congr (Set.Finite.mem_toFinset _) Iff.rfl
  -- for `λ` in the strips, `λ_i = μ_i + ε_S(i)` with `S = {i : λ_i = μ_i + 1}`
  have hrow : ∀ lam, μ ≤ lam → (∀ i, lam.rowLen i ≤ μ.rowLen i + 1) → ∀ i : Fin n,
      lam.rowLen i = μ.rowLen i +
        indNat (Finset.univ.filter fun i : Fin n => lam.rowLen i = μ.rowLen i + 1) i := by
    intro lam h1 h2 i
    have a1 := rowLen_le_of_le' h1 i
    have a2 := h2 i
    unfold indNat
    by_cases h : lam.rowLen i = μ.rowLen i + 1
    · simp [h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, if_false]
      omega
  refine Finset.sum_nbij' (fun lam => Finset.univ.filter fun i : Fin n =>
    lam.rowLen i = μ.rowLen i + 1) (addStrip μ) ?_ ?_ ?_ ?_ ?_
  · intro lam hlam
    beta_reduce; rw [Finset.mem_filter] at hlam
    obtain ⟨hV', hl⟩ := hlam
    obtain ⟨hs, h1, h2⟩ := (hmemV lam).1 hV'
    have hr := hrow lam h1 h2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have e1 := size_eq_sum_fin hl
      have e2 := size_eq_sum_fin (n := n) hμ
      rw [Finset.sum_congr rfl fun i _ => hr i, Finset.sum_add_distrib, ← e2,
        ← card_eq_sum_indNat] at e1
      omega
    · intro a b hab
      beta_reduce
      rw [← hr a, ← hr b]
      exact lam.rowLen_anti a b hab
  · intro S hS
    beta_reduce; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨_, hcard⟩, hanti⟩ := hS
    rw [Finset.mem_filter]
    refine ⟨(hmemV _).2 ⟨?_, ?_, ?_⟩, length_addStrip_le μ S⟩
    · rw [size_eq_sum_fin (length_addStrip_le μ S), Finset.sum_congr rfl fun i _ =>
        rowLen_addStrip hanti i, Finset.sum_add_distrib, ← size_eq_sum_fin hμ,
        ← card_eq_sum_indNat, hcard]
    · intro x hx
      obtain ⟨i, j⟩ := x
      have hj : j < μ.rowLen i := mem_iff_lt_rowLen.1 hx
      have hi : i < n := by
        have : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) hx
        have := mem_iff_lt_colLen.1 this
        unfold YoungDiagram.length at hμ
        omega
      show (i, j) ∈ addStrip μ S
      rw [mem_iff_lt_rowLen]
      have := rowLen_addStrip hanti ⟨i, hi⟩
      simp only at this
      omega
    · intro i
      by_cases hi : i < n
      · have := rowLen_addStrip hanti ⟨i, hi⟩
        simp only at this
        unfold indNat at this
        split_ifs at this <;> omega
      · rw [rowLen_eq_zero_of_length_le ((length_addStrip_le μ S).trans (by omega))]
        omega
  · intro lam hlam
    beta_reduce; rw [Finset.mem_filter] at hlam
    obtain ⟨hV', hl⟩ := hlam
    obtain ⟨_, h1, h2⟩ := (hmemV lam).1 hV'
    have hr := hrow lam h1 h2
    have hanti : Antitone (fun i : Fin n => μ.rowLen i + indNat
        (Finset.univ.filter fun i : Fin n => lam.rowLen i = μ.rowLen i + 1) i) := by
      intro a b hab
      beta_reduce
      rw [← hr a, ← hr b]
      exact lam.rowLen_anti a b hab
    refine eq_of_rowLen_fin_eq (length_addStrip_le μ _) hl fun i => ?_
    rw [rowLen_addStrip hanti, ← hr i]
  · intro S hS
    beta_reduce; rw [Finset.mem_filter] at hS
    obtain ⟨_, hanti⟩ := hS
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rowLen_addStrip hanti]
    unfold indNat
    split_ifs with h <;> simp [h]
  · intro lam hlam
    beta_reduce; rw [Finset.mem_filter] at hlam
    obtain ⟨hV', hl⟩ := hlam
    obtain ⟨_, h1, h2⟩ := (hmemV lam).1 hV'
    have hr := hrow lam h1 h2
    have hanti : Antitone (fun i : Fin n => μ.rowLen i + indNat
        (Finset.univ.filter fun i : Fin n => lam.rowLen i = μ.rowLen i + 1) i) := by
      intro a b hab
      beta_reduce
      rw [← hr a, ← hr b]
      exact lam.rowLen_anti a b hab
    congr 1
    exact (eq_of_rowLen_fin_eq (length_addStrip_le μ _) hl fun i => by
      rw [rowLen_addStrip hanti, ← hr i]).symm

/-- **Lemma 6.5(a) (chains).** Let `μ`, `λ` be partitions with at most `n` rows and `κ` a list of
natural numbers. The coefficient of `P_λ` in `P_μ e_{κ_1} ⋯ e_{κ_p}` is `W_{λ-μ,κ}(X(μ))` if
`λ - μ ∈ ℕ^n`, and `0` otherwise. -/
theorem chains_coeff (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (μ lam : YoungDiagram) (hμ : μ.length ≤ n)
    (hlam : lam.length ≤ n) (κ : List ℕ) :
    macPCoeff macQ macT P (P μ * (κ.map eFun).prod) lam =
      if ∀ i : Fin n, μ.rowLen i ≤ lam.rowLen i then
        Wsum (fun i : Fin n => lam.rowLen i - μ.rowLen i) κ (rowVec n μ)
      else 0 := by
  classical
  induction κ generalizing μ with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    rw [macPCoeff_P hP, Wsum_nil]
    by_cases heq : lam = μ
    · subst heq
      simp
    · rw [if_neg heq]
      split_ifs with h1 h2
      · exfalso
        apply heq
        refine eq_of_rowLen_fin_eq hlam hμ fun i => ?_
        have a1 := h1 i
        have a2 := h2 i
        omega
      · rfl
      · rfl
  | cons k κ ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [eFun_zero, one_mul, ih μ hμ, Wsum_cons_zero]
    set χ : Fin n → ℕ := fun i => lam.rowLen i - μ.rowLen i with hχ
    rw [← mul_assoc, hV P hP μ k hk, Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [macPCoeff_sum_smul]
    -- only the strips with at most `n` rows contribute
    rw [← Finset.sum_filter_of_ne (p := fun lam' => lam'.length ≤ n) (fun lam' _ hne =>
      (length_le_of_le (le_of_macPCoeff_ne_zero hV hP κ lam' lam
        (right_ne_zero_of_mul hne))).trans hlam)]
    rw [Finset.sum_congr rfl fun lam' hlam' => by
      rw [ih lam' (Finset.mem_filter.1 hlam').2]]
    by_cases hle : ∀ i : Fin n, μ.rowLen i ≤ lam.rowLen i
    · rw [if_pos hle, Wsum_cons, sum_vStrips_eq μ hμ k]
      -- the terms of the two sums, indexed by the sets `S`
      have hterm : ∀ S ∈ (Finset.univ.powersetCard k).filter
          (fun S : Finset (Fin n) => Antitone fun i : Fin n => μ.rowLen i + indNat S i),
          vPieriCoeff μ (addStrip μ S) *
            (if ∀ i : Fin n, (addStrip μ S).rowLen i ≤ lam.rowLen i then
              Wsum (fun i : Fin n => lam.rowLen i - (addStrip μ S).rowLen i) κ
                (rowVec n (addStrip μ S)) else 0) =
          if ∀ j, indNat S j ≤ χ j then
            PsiSet S (rowVec n μ) * Wsum (fun j => χ j - indNat S j) κ (rowVec n μ + indInt S)
          else 0 := by
        intro S hS
        obtain ⟨_, hanti⟩ := Finset.mem_filter.1 hS
        have hrow := rowLen_addStrip hanti
        rw [← PsiSet_rowVec_eq μ (addStrip μ S) (length_addStrip_le μ S) S hrow]
        have hcond : (∀ i : Fin n, (addStrip μ S).rowLen i ≤ lam.rowLen i) ↔
            ∀ j, indNat S j ≤ χ j := by
          constructor
          · intro h j
            have := h j
            rw [hrow] at this
            simp only [hχ]
            omega
          · intro h i
            have := h i
            rw [hrow]
            simp only [hχ] at this
            have := hle i
            omega
        have hfun : (fun i : Fin n => lam.rowLen i - (addStrip μ S).rowLen i) =
            fun j => χ j - indNat S j := by
          funext j
          rw [hrow]
          simp only [hχ]
          omega
        have hvec : rowVec n (addStrip μ S) = rowVec n μ + indInt S := by
          funext j
          simp only [rowVec, Pi.add_apply, hrow, indInt, indNat]
          split_ifs <;> push_cast <;> ring
        by_cases hc : ∀ j, indNat S j ≤ χ j
        · rw [if_pos (hcond.2 hc), if_pos hc, hfun, hvec]
        · rw [if_neg (fun h => hc (hcond.1 h)), if_neg hc, mul_zero]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) =>
        Antitone fun i : Fin n => μ.rowLen i + indNat S i)]
      · congr 1
        rw [Finset.filter_filter, Finset.filter_filter]
        exact Finset.filter_congr fun S _ => and_comm
      · intro S _ hne
        by_contra hanti
        exact hne (by rw [PsiSet_rowVec_eq_zero μ S hanti, zero_mul])
    · rw [if_neg hle]
      refine Finset.sum_eq_zero fun lam' hlam' => ?_
      rw [if_neg, mul_zero]
      intro h
      apply hle
      intro i
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hlam').1).2.1
      exact (rowLen_le_of_le' h1 i).trans (h i)

/-- **Lemma 6.5(b) (chains).** For partitions `μ`, `ν`, `λ` with `ℓ(μ), ℓ(λ) ≤ n`:
`g^λ_{μν} = Φ_{ν,λ-μ}(X(μ))` if `λ - μ ∈ ℕ^n`, and `g^λ_{μν} = 0` otherwise. The note also
assumes `|λ| = |μ| + |ν|`. -/
theorem chains_g (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (μ ν lam : YoungDiagram) (hμ : μ.length ≤ n)
    (hlam : lam.length ≤ n) :
    macPCoeff macQ macT P (P μ * P ν) lam =
      if ∀ i : Fin n, μ.rowLen i ≤ lam.rowLen i then
        Phi P ν (fun i : Fin n => lam.rowLen i - μ.rowLen i) (rowVec n μ)
      else 0 := by
  rw [eq_sum_eCoeff hP ν, Finset.mul_sum]
  simp only [mul_smul_comm]
  rw [macPCoeff_sum_smul]
  simp only [eProd, chains_coeff hV hP μ lam hμ hlam]
  split_ifs
  · rfl
  · simp

/-- **Lemma 6.5(c) (chains).** If `χ ∈ ℕ^n` and `μ + χ` is not a partition, then
`W_{χ,κ}(X(μ)) = 0` for every `κ`, and `Φ_{ν,χ}(X(μ)) = 0` for every family `P` and every `ν`.
No hypothesis on Macdonald polynomials is used. The note also assumes `ℓ(μ) ≤ n`. -/
theorem chains_zero (μ : YoungDiagram) (χ : Fin n → ℕ)
    (hχ : ¬ Antitone fun i : Fin n => μ.rowLen i + χ i) :
    (∀ κ : List ℕ, Wsum χ κ (rowVec n μ) = 0) ∧
      ∀ (P : YoungDiagram → SymFun QQt) (ν : YoungDiagram), Phi P ν χ (rowVec n μ) = 0 := by
  have hW : ∀ κ : List ℕ, Wsum χ κ (rowVec n μ) = 0 := by
    intro κ
    unfold Wsum
    refine Finset.sum_eq_zero fun L hL => ?_
    obtain ⟨_, h2⟩ := mem_Ch.1 hL
    apply W_eq_zero_of_not_antitone L (rowVec n μ)
    · intro a b hab
      exact Nat.cast_le.2 (μ.rowLen_anti a b hab)
    · intro hanti
      apply hχ
      intro a b hab
      have := hanti hab
      simp only [Pi.add_apply, rowVec, h2] at this
      exact_mod_cast this
  refine ⟨hW, fun P ν => ?_⟩
  unfold Phi
  exact Finset.sum_eq_zero fun κ _ => by rw [hW, mul_zero]

/-! ## §8: one row -/

/-! ### `φ_{λ/μ}` for a horizontal strip -/

/-- `Σ_x χ_x = Σ_C |C|` for columns with entries less than `n`. -/
theorem sum_chi_fin (Z : MWTab) (hZ : Z.EntriesLT n) :
    ∑ x : Fin n, Z.chi x = (Z.cols.map Finset.card).sum := by
  unfold MWTab.chi
  rw [MWTab.sum_length_filter]
  congr 1
  refine List.map_congr_left fun C hC => ?_
  have : (Finset.univ.filter fun x : Fin n => decide ((x : ℕ) ∈ C) = true).map Fin.valEmbedding
      = C := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hZ C hC x hx⟩, hx, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this]

/-- A function on `Fin n` that decreases from each row to the next is antitone. -/
theorem antitone_of_succ_le {α : Type*} [Preorder α] (f : Fin n → α)
    (h : ∀ j k : Fin n, (k : ℕ) = j + 1 → f k ≤ f j) : Antitone f := by
  intro i j hij
  have key : ∀ d : ℕ, ∀ j : Fin n, (j : ℕ) = i + d → f j ≤ f i := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = i := Fin.ext (by omega)
      rw [this]
    | succ d ih =>
      intro j hj
      have hk : (i : ℕ) + d < n := by omega
      have h1 := ih ⟨(i : ℕ) + d, hk⟩ rfl
      have h2 := h ⟨(i : ℕ) + d, hk⟩ j (by simp only; omega)
      exact h2.trans h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ j from hij)
  exact key d j hd

/-- The cells of `λ` in the columns that meet a horizontal strip `λ/μ`: column `c` meets `λ/μ`
in row `k` for `μ_k ≤ c < λ_k`, and its cells in `λ` are the rows `0, …, k`. -/
theorem hPieri_cells {μ lam : YoungDiagram}
    (hstrip : ∀ i, lam.rowLen (i + 1) ≤ μ.rowLen i) (hlam : lam.length ≤ n) :
    lam.cells.filter (fun s => ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = s.2) =
      (Finset.range n).biUnion fun k =>
        Finset.range (k + 1) ×ˢ Finset.Ico (μ.rowLen k) (lam.rowLen k) := by
  ext ⟨i, c⟩
  simp only [Finset.mem_filter, mem_cells, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_product, Finset.mem_Ico, Prod.exists]
  constructor
  · rintro ⟨hic, k, c', hk, hk', rfl⟩
    rw [mem_iff_lt_rowLen] at hic hk hk'
    refine ⟨k, ?_, ?_, not_lt.1 hk', hk⟩
    · by_contra hkn
      rw [rowLen_eq_zero_of_length_le (by omega)] at hk
      omega
    · by_contra hik
      have h1 := lam.rowLen_anti (k + 1) i (by omega)
      have h2 := hstrip k
      omega
  · rintro ⟨k, _, hik, hmc, hcl⟩
    refine ⟨?_, k, c, ?_, ?_, rfl⟩
    · rw [mem_iff_lt_rowLen]
      exact lt_of_lt_of_le hcl (lam.rowLen_anti i k (by omega))
    · rw [mem_iff_lt_rowLen]; exact hcl
    · rw [mem_iff_lt_rowLen]; omega

/-- `∏_{a ≤ c < b} f(c) = ∏_{x < b - a} f(b - 1 - x)`. -/
theorem prod_Ico_reflect {M : Type*} [CommMonoid M] (f : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    ∏ c ∈ Finset.Ico a b, f c = ∏ x ∈ Finset.range (b - a), f (b - 1 - x) := by
  rw [Finset.prod_Ico_eq_prod_range, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hx
  congr 1
  omega

/-- For a horizontal strip `λ/μ`, the factor of `φ_{λ/μ}` of the cells of `λ` in the columns
`μ_k ≤ c < λ_k` is `Π_{x<λ_k-μ_k} b(x, 0) ·
Π_{j<k} Π_{x<λ_k-μ_k} b(λ_j - λ_k + x, k - j) b(μ_j - μ_k - 1 - x, k - j - 1)^{-1}`. -/
theorem hPieri_column {μ lam : YoungDiagram} (hle : ∀ i, μ.rowLen i ≤ lam.rowLen i)
    (hstrip : ∀ i, lam.rowLen (i + 1) ≤ μ.rowLen i) (k : ℕ) :
    ∏ s ∈ Finset.range (k + 1) ×ˢ Finset.Ico (μ.rowLen k) (lam.rowLen k),
        macBox lam s / macBox μ s =
      (∏ x ∈ Finset.range (lam.rowLen k - μ.rowLen k), macB (x : ℤ) 0) *
        ∏ j ∈ Finset.range k, ∏ x ∈ Finset.range (lam.rowLen k - μ.rowLen k),
          macB ((lam.rowLen j : ℤ) - lam.rowLen k + x) (k - j) *
            (macB ((μ.rowLen j : ℤ) - μ.rowLen k - 1 - x) (k - j - 1))⁻¹ := by
  rw [Finset.prod_product, Finset.prod_range_succ, mul_comm]
  have hkk := hle k
  have hk1 := hstrip k
  congr 1
  · have e : ∀ c ∈ Finset.Ico (μ.rowLen k) (lam.rowLen k),
        macBox lam (k, c) / macBox μ (k, c) = macB ((lam.rowLen k - c - 1 : ℕ) : ℤ) 0 := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      have hcl : (k, c) ∈ lam := mem_iff_lt_rowLen.2 hc.2
      have hcm : (k, c) ∉ μ := fun h => by rw [mem_iff_lt_rowLen] at h; omega
      have hcl' : (k + 1, c) ∉ lam := fun h => by
        rw [mem_iff_lt_rowLen] at h; omega
      have hcol : lam.colLen c = k + 1 := by
        have h1 := mem_iff_lt_colLen.1 hcl
        have h2 : ¬ k + 1 < lam.colLen c := fun h => hcl' (mem_iff_lt_colLen.2 h)
        omega
      unfold macBox
      rw [if_pos ((mem_cells _).2 hcl), if_neg (fun h => hcm ((mem_cells _).1 h)), div_one]
      unfold arm leg
      simp only [hcol]
      congr 1
      omega
    rw [Finset.prod_congr rfl e, prod_Ico_reflect _ hkk]
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Finset.mem_range] at hx
    congr 1
    omega
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjk : lam.rowLen k ≤ μ.rowLen j := by
      have := lam.rowLen_anti (j + 1) k (by omega)
      have := hstrip j
      omega
    have hjl := hle j
    have e : ∀ c ∈ Finset.Ico (μ.rowLen k) (lam.rowLen k),
        macBox lam (j, c) / macBox μ (j, c) =
          macB ((lam.rowLen j - c - 1 : ℕ) : ℤ) (k - j) /
            macB ((μ.rowLen j - c - 1 : ℕ) : ℤ) (k - j - 1) := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      have hcl : (j, c) ∈ lam := mem_iff_lt_rowLen.2 (by omega)
      have hcm : (j, c) ∈ μ := mem_iff_lt_rowLen.2 (by omega)
      have hkl : (k, c) ∈ lam := mem_iff_lt_rowLen.2 hc.2
      have hkm : (k, c) ∉ μ := fun h => by rw [mem_iff_lt_rowLen] at h; omega
      have hkl' : (k + 1, c) ∉ lam := fun h => by
        rw [mem_iff_lt_rowLen] at h; omega
      have hcolL : lam.colLen c = k + 1 := by
        have h1 := mem_iff_lt_colLen.1 hkl
        have h2 : ¬ k + 1 < lam.colLen c := fun h => hkl' (mem_iff_lt_colLen.2 h)
        omega
      have hcolM : μ.colLen c = k := by
        have h1 : (k - 1, c) ∈ μ := mem_iff_lt_rowLen.2 (by
          have := hstrip (k - 1)
          rw [show k - 1 + 1 = k by omega] at this
          omega)
        have h1' := mem_iff_lt_colLen.1 h1
        have h2 : ¬ k < μ.colLen c := fun h => hkm (mem_iff_lt_colLen.2 h)
        omega
      unfold macBox
      rw [if_pos ((mem_cells _).2 hcl), if_pos ((mem_cells _).2 hcm)]
      unfold arm leg
      simp only [hcolL, hcolM]
      congr 2
      omega
    rw [Finset.prod_congr rfl e, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, div_eq_mul_inv]
    congr 1
    · rw [prod_Ico_reflect _ hkk]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      congr 1
      omega
    · congr 1
      rw [Finset.prod_Ico_eq_prod_range]
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      congr 1
      omega

/-- **`φ_{λ/μ}` for a horizontal strip**, as a product over the rows: for `μ ⊆ λ` with
`λ_{i+1} ≤ μ_i` for every `i` and `ℓ(λ) ≤ n`, `φ_{λ/μ} = Π_{k<n} (Π_{x<λ_k-μ_k} b(x, 0) ·
Π_{j<k} Π_{x<λ_k-μ_k} b(λ_j - λ_k + x, k - j) b(μ_j - μ_k - 1 - x, k - j - 1)^{-1})`. -/
theorem hPieriCoeff_eq {μ lam : YoungDiagram} (hle : ∀ i, μ.rowLen i ≤ lam.rowLen i)
    (hstrip : ∀ i, lam.rowLen (i + 1) ≤ μ.rowLen i) (hlam : lam.length ≤ n) :
    hPieriCoeff μ lam = ∏ k ∈ Finset.range n,
      ((∏ x ∈ Finset.range (lam.rowLen k - μ.rowLen k), macB (x : ℤ) 0) *
        ∏ j ∈ Finset.range k, ∏ x ∈ Finset.range (lam.rowLen k - μ.rowLen k),
          macB ((lam.rowLen j : ℤ) - lam.rowLen k + x) (k - j) *
            (macB ((μ.rowLen j : ℤ) - μ.rowLen k - 1 - x) (k - j - 1))⁻¹) := by
  unfold hPieriCoeff
  rw [hPieri_cells hstrip hlam, Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun k _ => hPieri_column hle hstrip k
  · intro k _ k' _ hkk'
    refine Finset.disjoint_left.2 fun s hs hs' => ?_
    rw [Finset.mem_product, Finset.mem_Ico] at hs hs'
    rcases Nat.lt_or_gt_of_ne hkk' with h | h
    · have := lam.rowLen_anti (k + 1) k' (by omega)
      have := hstrip k
      omega
    · have := lam.rowLen_anti (k' + 1) k (by omega)
      have := hstrip k'
      omega

/-- **Lemma 8.1 (one row).** For columns with one element each, entries less than `n` and shape
`ν`: `Φ_{ν,χ(𝒴)}(X(β)) = R_𝒴(X(β))` for every `β ∈ ℤ^n`. This is Theorem 7.3 in this case. From
`macdonald1995_vi_eq_6_24_i_horizontal_pieri`, `macdonald1995_vi_eq_4_9_one_row`, Lemma 6.5(b) (`macdonald1995_vi_eq_6_24_iv_vertical_pieri`), Lemma 7.2 and Lemma 6.1
on `D_m`. -/
theorem Phi_eq_R_oneRow (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hY : Y.EntriesLT n) (h1 : ∀ C ∈ Y.cols, C.card = 1) (ν : YoungDiagram)
    (hnu : Y.HasShape ν) (β : Fin n → ℤ) :
    Phi P ν (Y.chiVec n) β = Y.R n β := by
  classical
  set m := Y.cols.length with hm
  have hν : ν = rect m 1 := by
    have hr := hasShape_rect Y h1 rfl
    ext ⟨i, j⟩
    show (i, j) ∈ ν ↔ (i, j) ∈ rect m 1
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hnu i, hr i]
  subst hν
  have hchi0 : ∀ k, n ≤ k → Y.chi k = 0 := by
    intro k hk
    unfold MWTab.chi
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro C hC hkC
    have := hY C hC k (of_decide_eq_true hkC)
    omega
  by_cases hm0 : m = 0
  · have hnil : Y.cols = [] := List.length_eq_zero_iff.1 (hm.symm.trans hm0)
    have hbot : rect m 1 = ⊥ := by
      ext ⟨i, j⟩
      show (i, j) ∈ rect m 1 ↔ (i, j) ∈ (⊥ : YoungDiagram)
      rw [mem_iff_lt_rowLen, rowLen_rect, hm0]
      simp
    rw [hbot]
    have hsize : (⊥ : YoungDiagram).size = 0 := by simp [YoungDiagram.size]
    have hpart : partitionsOf (⊥ : YoungDiagram).size = {⊥} := by
      ext σ
      rw [hsize, Finset.mem_singleton]
      unfold partitionsOf
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      constructor
      · intro h
        unfold YoungDiagram.size at h
        ext c
        rw [Finset.card_eq_zero.1 h]
        simp
      · rintro rfl
        exact hsize
    have hrl : (⊥ : YoungDiagram).rowLens = [] := by
      rw [← List.length_eq_zero_iff, length_rowLens]
      by_contra h
      have := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h)
      simp at this
    unfold Phi
    rw [hpart, Finset.sum_singleton, hrl, Wsum_nil, if_pos fun j => by
      show Y.chi j = 0
      simp [MWTab.chi, hnil]]
    have hbotc : eCoeff P ⊥ ⊥ = 1 := by
      have := eCoeff_transpose_self hP ⊥
      rwa [show (⊥ : YoungDiagram).transpose = ⊥ by ext c; simp] at this
    rw [hbotc, mul_one]
    simp [MWTab.R, MWTab.psiBlocks, MWTab.lengths, MWTab.N, hnil]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
  have hF := (isDensityFn_Phi P (rect m 1) (Y.chiVec n)).add
    ((IsDensityFn.const (-1)).mul (isDensityFn_R (n := n) Y))
  have key := hF.eq_zero_of_eq_zero_on_D m ?_ β
  · linear_combination key
  intro β hβ
  show _ + _ = (0 : QQt)
  suffices h : Phi P (rect m 1) (Y.chiVec n) β = Y.R n β by rw [h]; ring
  have hchim : ∀ k, Y.chi k ≤ m := Y.chi_le_length
  have hβanti : Antitone β := antitone_of_succ_le β fun j k hk => by
    have := hβ.1 j k hk
    omega
  have hβnn : ∀ i, 0 ≤ β i := by
    intro i
    have hn : 0 < n := Fin.pos i
    have h0 := hβ.2 ⟨n - 1, by omega⟩ (by simp only; omega)
    exact h0.trans (hβanti (show (i : ℕ) ≤ n - 1 by omega))
  set μ := ofAntitone (fun i : Fin n => (β i).toNat)
    (fun i j hij => Int.toNat_le_toNat (hβanti hij)) with hμdef
  have hlanti : Antitone fun i : Fin n => (β i).toNat + Y.chi i :=
    antitone_of_succ_le _ fun j k hk => by
      have := hβ.1 j k hk
      have := hchim k
      have := hβnn j
      have := hβnn k
      omega
  set lam := ofAntitone (fun i : Fin n => (β i).toNat + Y.chi i) hlanti with hlamdef
  have hμlen : μ.length ≤ n := length_ofAntitone_le _ _
  have hlamlen : lam.length ≤ n := length_ofAntitone_le _ _
  have hμrow : ∀ i : Fin n, μ.rowLen i = (β i).toNat := rowLen_ofAntitone _ _
  have hlamrow : ∀ i : Fin n, lam.rowLen i = (β i).toNat + Y.chi i := rowLen_ofAntitone _ _
  have hrow : ∀ k, lam.rowLen k = μ.rowLen k + Y.chi k := by
    intro k
    by_cases hk : k < n
    · rw [show k = ((⟨k, hk⟩ : Fin n) : ℕ) from rfl, hlamrow, hμrow]
    · rw [rowLen_eq_zero_of_length_le (by omega), rowLen_eq_zero_of_length_le (by omega),
        hchi0 k (by omega)]
  have hβμ : ∀ i : Fin n, β i = μ.rowLen i := by
    intro i
    rw [hμrow, Int.toNat_of_nonneg (hβnn i)]
  have hle : ∀ i, μ.rowLen i ≤ lam.rowLen i := fun i => by rw [hrow]; omega
  have hstrip : ∀ i, lam.rowLen (i + 1) ≤ μ.rowLen i := by
    intro i
    by_cases hi : i + 1 < n
    · have := hβ.1 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
      have e1 := hβμ ⟨i, by omega⟩
      have e2 := hβμ ⟨i + 1, hi⟩
      have := hchim (i + 1)
      simp only at e1 e2
      rw [hrow]
      omega
    · rw [rowLen_eq_zero_of_length_le (by omega)]
      exact Nat.zero_le _
  have hsum1 : (Y.cols.map Finset.card).sum = m := by
    rw [List.map_congr_left h1]
    simp [hm]
  have hlamsize : lam.size = μ.size + m := by
    rw [size_eq_sum_fin hlamlen, size_eq_sum_fin hμlen, ← hsum1, ← sum_chi_fin Y hY,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hrow i
  have hmem : lam ∈ hStrips μ m := by
    unfold hStrips
    rw [Finset.mem_filter]
    refine ⟨?_, ?_, hstrip⟩
    · unfold partitionsOf
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hlamsize]
    · rintro ⟨i, j⟩ hc
      have hc' : (i, j) ∈ μ := hc
      show (i, j) ∈ lam
      rw [mem_iff_lt_rowLen] at hc' ⊢
      exact lt_of_lt_of_le hc' (hle _)
  have hprod : P μ * P (rect m 1) = ∑ κ ∈ hStrips μ m,
      ((∏ a ∈ Finset.range m, macB a 0)⁻¹ * hPieriCoeff μ κ) • P κ := by
    rw [hP1 P hP m, mul_smul_comm, hH P hP μ m hm1, Finset.smul_sum]
    simp only [smul_smul]
  have hcoef := macPCoeff_eq_of_eq_sum hP hprod hmem
  rw [chains_g hV hP μ (rect m 1) lam hμlen hlamlen,
    if_pos fun i : Fin n => hle i] at hcoef
  have e1 : (fun i : Fin n => lam.rowLen i - μ.rowLen i) = Y.chiVec n := by
    funext i
    rw [hrow]
    simp [MWTab.chiVec]
  have e2 : rowVec n μ = β := funext fun i => (hβμ i).symm
  rw [e1, e2] at hcoef
  rw [hcoef, hPieriCoeff_eq hle hstrip hlamlen, R_eq_prod, Y.psiBlocks_singleton hY h1,
    Finset.prod_mul_distrib, mul_assoc, ← hm]
  congr 2
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [hrow, Nat.add_sub_cancel_left]
  · set H : ℕ → ℕ → QQt := fun j k => ∏ x ∈ Finset.range (Y.chi k),
      macB ((lam.rowLen j : ℤ) - lam.rowLen k + x) (k - j) *
        (macB ((μ.rowLen j : ℤ) - μ.rowLen k - 1 - x) (k - j - 1))⁻¹ with hHdef
    have hl : ∏ k ∈ Finset.range n, ∏ j ∈ Finset.range k,
        ∏ x ∈ Finset.range (lam.rowLen k - μ.rowLen k),
          macB ((lam.rowLen j : ℤ) - lam.rowLen k + x) (k - j) *
            (macB ((μ.rowLen j : ℤ) - μ.rowLen k - 1 - x) (k - j - 1))⁻¹ =
        ∏ k ∈ Finset.range n, ∏ j ∈ Finset.range k, H j k := by
      refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j _ => ?_
      rw [hHdef]
      simp only
      rw [hrow k, Nat.add_sub_cancel_left]
    rw [hl, ← prod_fin_filter_lt n H]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hjk : (j : ℕ) ≠ k := Fin.val_ne_of_ne (ne_of_lt hj.2)
    rw [hHdef]
    simp only
    rw [Y.N_singleton h1 hjk]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [hβμ j, hβμ k, hrow j, hrow k]
    push_cast
    congr 2

/-! ## §9: complement -/

/-! ### Elementary symmetric polynomials in `N` variables -/

section Rect6b5

variable {F : Type*} [Field F]

open MvPolynomial

theorem expLE_monomial {N M : ℕ} {α : Fin N →₀ ℕ} (hα : ∀ i, α i ≤ M) (a : F) :
    ExpLE M (monomial α a) := by
  intro δ hδ i
  rw [mem_support_iff, coeff_monomial] at hδ
  split_ifs at hδ with h
  · rw [← h]; exact hα i
  · exact absurd rfl hδ

theorem sum_single_one_apply {N : ℕ} (t : Finset (Fin N)) (j : Fin N) :
    (∑ i ∈ t, Finsupp.single i 1 : Fin N →₀ ℕ) j = if j ∈ t then 1 else 0 := by
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem expLE_esymm (N r : ℕ) : ExpLE 1 (esymm (Fin N) F r) := by
  rw [esymm_eq_sum_monomial]
  refine expLE_sum _ fun t _ => expLE_monomial (fun j => ?_) _
  rw [sum_single_one_apply]
  split_ifs <;> omega

/-- `(x_1⋯x_N) e_r(1/x) = e_{N-r}(x)` in `N` variables, for `r ≤ N`. -/
theorem reflPoly_esymm {N r : ℕ} (hr : r ≤ N) :
    reflPoly N 1 (esymm (Fin N) F r) = esymm (Fin N) F (N - r) := by
  classical
  rw [esymm_eq_sum_monomial, esymm_eq_sum_monomial, reflPoly_sum]
  simp only [reflPoly_monomial]
  refine Finset.sum_nbij' (fun t => tᶜ) (fun t => tᶜ) (fun t ht => ?_) (fun t ht => ?_)
    (fun t _ => compl_compl t) (fun t _ => compl_compl t) (fun t _ => ?_)
  · rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, ht.2]
  · rw [Finset.mem_powersetCard] at ht ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, ht.2]
    omega
  · have e : reflExp N 1 (∑ i ∈ t, Finsupp.single i 1) = ∑ i ∈ tᶜ, Finsupp.single i 1 := by
      ext j
      rw [reflExp_apply, sum_single_one_apply, sum_single_one_apply]
      by_cases hj : j ∈ t
      · simp [hj]
      · simp [hj]
    rw [e]

theorem expLE_one_mvPoly {N : ℕ} : ExpLE 0 (1 : MvPolynomial (Fin N) F) := by
  rw [← C_1, ← monomial_zero']
  exact expLE_monomial (fun i => by simp) _

theorem expLE_prod {ι : Type*} {N : ℕ} (s : Finset ι) {f : ι → MvPolynomial (Fin N) F}
    (hf : ∀ i ∈ s, ExpLE 1 (f i)) : ExpLE s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expLE_one_mvPoly
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact expLE_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem reflPoly_prod {ι : Type*} {N : ℕ} (s : Finset ι) {f : ι → MvPolynomial (Fin N) F}
    (hf : ∀ i ∈ s, ExpLE 1 (f i)) :
    reflPoly N s.card (∏ i ∈ s, f i) = ∏ i ∈ s, reflPoly N 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    rw [← C_1, ← monomial_zero', reflPoly_monomial,
      show reflExp N 0 0 = 0 by ext i; simp [reflExp_apply]]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, ExpLE 1 (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_comm, reflPoly_mul (hf a (Finset.mem_insert_self a s)) (expLE_prod s hs), ih hs]

/-- `e_κ` in `N` variables is `Π_{i<L} e_{κ_i}` for every `L ≥ ℓ(κ)`. -/
theorem toPoly_eProd_eq_prod [CharZero F] (N : ℕ) (κ : YoungDiagram) {L : ℕ}
    (hL : κ.length ≤ L) :
    toPoly N (eProd κ : SymFun F) = ∏ i ∈ Finset.range L, esymm (Fin N) F (κ.rowLen i) := by
  rw [toPoly_eProd, YoungDiagram.rowLens, List.map_map, prod_map_range']
  refine prod_range_eq_of_eq_one (c := κ.colLen 0) le_rfl hL fun i hi => ?_
  simp only [Function.comp]
  rw [rowLen_eq_zero_of_length_le hi, esymm_zero]

/-- `e_κ = 0` in `N` variables if `κ_0 > N`. -/
theorem toPoly_eProd_eq_zero [CharZero F] {N : ℕ} {κ : YoungDiagram} (hκ : N < κ.rowLen 0) :
    toPoly N (eProd κ : SymFun F) = 0 := by
  have hl : 0 < κ.length := by
    by_contra h0
    rw [rowLen_eq_zero_of_length_le (by omega)] at hκ
    omega
  rw [toPoly_eProd_eq_prod N κ le_rfl]
  refine Finset.prod_eq_zero (Finset.mem_range.2 hl) ?_
  rw [esymm_eq_sum_monomial, Finset.powersetCard_eq_empty.2 (by simpa using hκ),
    Finset.sum_empty]

/-- `(x_1⋯x_N)^m e_κ(1/x) = e_{κ̃}(x)` in `N` variables, for `ℓ(κ) ≤ m` and `κ_0 ≤ N`, with
`κ̃ = complDiagram κ m N`. -/
theorem reflPoly_toPoly_eProd [CharZero F] {N m : ℕ} {κ : YoungDiagram} (hκl : κ.length ≤ m)
    (hκ0 : κ.rowLen 0 ≤ N) :
    reflPoly N m (toPoly N (eProd κ : SymFun F)) =
      toPoly N (eProd (complDiagram κ m N) : SymFun F) := by
  rw [toPoly_eProd_eq_prod N κ hκl, toPoly_eProd_eq_prod N _ (length_complDiagram_le κ N)]
  have hprod := reflPoly_prod (Finset.range m) (f := fun i => esymm (Fin N) F (κ.rowLen i))
    fun i _ => expLE_esymm N _
  rw [Finset.card_range] at hprod
  rw [hprod, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [reflPoly_esymm (rowLen_le_of_rowLen_zero_le hκ0 _), rowLen_complDiagram (by omega)]

end Rect6b5

/-- In `N` variables, the `e_ρ` with `ρ_0 ≤ N` are linearly independent. -/
theorem eq_zero_of_sum_toPoly_eProd {N : ℕ} (S : Finset YoungDiagram)
    (hS : ∀ ρ ∈ S, ρ.rowLen 0 ≤ N) (a : YoungDiagram → QQt)
    (h : ∑ ρ ∈ S, a ρ • toPoly N (eProd ρ : SymFun QQt) = 0) : ∀ ρ ∈ S, a ρ = 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨ρ1, hρ1S, hρ1⟩ := hcon
  set T := S.filter fun ρ => a ρ ≠ 0 with hT
  obtain ⟨ρ0, hρ0T, hmax⟩ := T.exists_max_image (fun ρ => ρ.transpose.domMeasure)
    ⟨ρ1, Finset.mem_filter.2 ⟨hρ1S, hρ1⟩⟩
  obtain ⟨hρ0S, hρ0⟩ := Finset.mem_filter.1 hρ0T
  have hl0 : ρ0.transpose.length ≤ N := by
    unfold YoungDiagram.length
    rw [colLen_transpose]
    exact hS ρ0 hρ0S
  have hc := congrArg (MvPolynomial.coeff (expVec ρ0.transpose N)) h
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_zero, Finset.sum_eq_single ρ0] at hc
  · rw [MvPolynomial.coeff_smul,
      show eProd ρ0 = eProd ρ0.transpose.transpose by rw [transpose_transpose],
      macdonald1995_i_eq_2_3_e_transpose_coeff_self _ hl0, smul_eq_mul, mul_one] at hc
    exact hρ0 hc
  · intro ρ hρS hρne
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases ha : a ρ = 0
    · rw [ha, zero_mul]
    · rw [show eProd ρ = eProd ρ.transpose.transpose by rw [transpose_transpose],
        macdonald1995_i_eq_2_3_e_transpose_coeff_eq_zero _ _ hl0, mul_zero]
      intro hdom
      have hρT : ρ ∈ T := Finset.mem_filter.2 ⟨hρS, ha⟩
      have hne' : ρ0.transpose ≠ ρ.transpose := fun heq => hρne (by
        rw [← transpose_transpose ρ, ← heq, transpose_transpose])
      exact absurd (hmax ρ hρT) (not_le.2 (domMeasure_lt hdom hne'))
  · intro h'
    exact absurd hρ0S h'

/-- `P_ν = Σ_κ d(ν; κ) e_κ` in `N` variables. -/
theorem toPoly_P_eq_sum_eCoeff {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (N : ℕ) (ν : YoungDiagram) :
    toPoly N (P ν) = ∑ κ ∈ partitionsOf ν.size, eCoeff P ν κ • toPoly N (eProd κ : SymFun QQt) := by
  conv_lhs => rw [eq_sum_eCoeff hP ν]
  rw [map_sum]
  simp only [map_smul]

/-- `σ` lies in `partitionsOf d` if and only if `|σ| = d`. -/
theorem mem_partitionsOf {d : ℕ} {σ : YoungDiagram} : σ ∈ partitionsOf d ↔ σ.size = d := by
  unfold partitionsOf
  rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq]

/-- Comparison of coefficients in the basis `P_τ(x_1, …, x_n)`, `ℓ(τ) ≤ n`: if
`Σ_{τ ∈ s} a_τ P_τ(x_1, …, x_n) = Σ_{τ ∈ s'} b_τ P_τ(x_1, …, x_n)` with all `ℓ(τ) ≤ n`, then
`a_ρ = b_ρ` for `ρ ∈ s ∩ s'`. -/
theorem coeff_eq_of_sum_toPoly_P_eq {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (s s' : Finset YoungDiagram) (hs : ∀ τ ∈ s, τ.length ≤ n)
    (hs' : ∀ τ ∈ s', τ.length ≤ n) (a b : YoungDiagram → QQt)
    (h : ∑ τ ∈ s, a τ • toPoly n (P τ) = ∑ τ ∈ s', b τ • toPoly n (P τ)) {ρ : YoungDiagram}
    (hρ : ρ ∈ s) (hρ' : ρ ∈ s') : a ρ = b ρ := by
  classical
  set U := s ∪ s' with hU
  set c : YoungDiagram → QQt := fun τ => (if τ ∈ s then a τ else 0) - (if τ ∈ s' then b τ else 0)
    with hc
  have hsum : ∑ τ ∈ U, c τ • toPoly n (P τ) = 0 := by
    simp only [hc, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left,
      Finset.inter_eq_right.2 Finset.subset_union_right, h, sub_self]
  have hUl : ∀ τ ∈ U, τ.length ≤ n := by
    intro τ hτ
    rcases Finset.mem_union.1 hτ with h1 | h1
    · exact hs τ h1
    · exact hs' τ h1
  have hli := linearIndependent_toPoly_P hP n
  have hsub : ∑ x ∈ U.subtype (fun τ => τ.length ≤ n), c x.1 • toPoly n (P x.1) = 0 := by
    rw [Finset.sum_subtype_eq_sum_filter (fun τ => c τ • toPoly n (P τ)),
      Finset.filter_true_of_mem hUl, hsum]
  have hρU : (⟨ρ, hs ρ hρ⟩ : {τ : YoungDiagram // τ.length ≤ n}) ∈
      U.subtype (fun τ : YoungDiagram => τ.length ≤ n) := by
    rw [Finset.mem_subtype]
    exact Finset.mem_union_left _ hρ
  have h0 := linearIndependent_iff'.1 hli _ (fun x => c x.1) hsub _ hρU
  simp only [hc, if_pos hρ, if_pos hρ'] at h0
  exact sub_eq_zero.1 h0

/-- **Lemma 9.1 (rectangles in `h + 1` variables), first statement.** Let `m, h ≥ 1` and `κ` a
partition of `mh` with at most `m` rows and `κ_0 ≤ h + 1`, and `κ̃ = (h+1-κ_{m-1}, …, h+1-κ_0)`
(`complDiagram κ m (h+1)`), a partition of `m`. Then `d((m^h); κ) = d((m); κ̃)`. From
Lemma 5.1 (hence `macdonald1995_vi_eq_4_15_d1_eigenvalue`). -/
theorem eCoeff_rect_eq_oneRow (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) (κ : YoungDiagram)
    (hκl : κ.length ≤ m) (hκs : κ.size = m * h) (hκ1 : κ.rowLen 0 ≤ h + 1) :
    eCoeff P (rect m h) κ = eCoeff P (rect m 1) (complDiagram κ m (h + 1)) := by
  classical
  set N := h + 1 with hN
  have hrectl : (rect m h).length ≤ N := (length_ofAntitone_le _ _).trans (by omega)
  have hrect0 : (rect m h).rowLen 0 ≤ m := by rw [rowLen_rect]; split_ifs <;> omega
  have hrect : complDiagram (rect m h) N m = rect m 1 := by
    refine ext_of_rowLen_lt (n := N) (length_complDiagram_le _ _)
      ((length_ofAntitone_le _ _).trans (by omega)) fun i hi => ?_
    rw [rowLen_complDiagram hi, rowLen_rect, rowLen_rect]
    split_ifs <;> omega
  have hinv := mac_inversion_reflPoly hE hP hrectl hrect0
  rw [hrect] at hinv
  have hsizeR : (rect m h).size = m * h := by
    rw [size_eq_sum_fin (n := h) (show (rect m h).length ≤ h from length_ofAntitone_le _ _)]
    simp [rowLen_rect, Finset.sum_const, Finset.card_univ, mul_comm]
  have hsize1 : (rect m 1).size = m := by
    rw [size_eq_sum_fin (n := 1) (show (rect m 1).length ≤ 1 from length_ofAntitone_le _ _),
      Fin.sum_univ_one]
    simp [rowLen_rect]
  set T := (partitionsOf m).filter (fun ρ => ρ.rowLen 0 ≤ N) with hT
  set Q := (partitionsOf (m * h)).filter (fun κ => κ.length ≤ m ∧ κ.rowLen 0 ≤ N) with hQ
  have hTmem : ∀ ρ, ρ ∈ T ↔ ρ.size = m ∧ ρ.rowLen 0 ≤ N := by
    intro ρ; rw [hT, Finset.mem_filter, mem_partitionsOf]
  have hQmem : ∀ κ, κ ∈ Q ↔ κ.size = m * h ∧ κ.length ≤ m ∧ κ.rowLen 0 ≤ N := by
    intro κ; rw [hQ, Finset.mem_filter, mem_partitionsOf]
  have hTl : ∀ ρ ∈ T, ρ.length ≤ m := fun ρ hρ =>
    ((hTmem ρ).1 hρ).1 ▸ length_le_size ρ
  -- the expansion of `P_{(m^h)}` in `N` variables, indexed by `T` through `ρ ↦ ρ̃`
  have hA : toPoly N (P (rect m h)) = ∑ ρ ∈ T, eCoeff P (rect m h) (complDiagram ρ m N) •
      toPoly N (eProd (complDiagram ρ m N) : SymFun QQt) := by
    rw [toPoly_P_eq_sum_eCoeff hP N, hsizeR]
    rw [← Finset.sum_subset (show Q ⊆ partitionsOf (m * h) from Finset.filter_subset _ _)]
    · refine Finset.sum_nbij' (fun ρ => complDiagram ρ m N) (fun ρ => complDiagram ρ m N)
        (fun κ hκ => ?_) (fun ρ hρ => ?_) (fun κ hκ => ?_) (fun ρ hρ => ?_) (fun κ hκ => ?_)
      · obtain ⟨h1, h2, h3⟩ := (hQmem κ).1 hκ
        have := size_complDiagram h2 h3
        refine (hTmem _).2 ⟨?_, rowLen_complDiagram_le κ N 0⟩
        rw [h1] at this
        have e : m * N = m * h + m := by rw [hN]; ring
        linarith
      · obtain ⟨h1, h3⟩ := (hTmem ρ).1 hρ
        have h2 := hTl ρ hρ
        have := size_complDiagram h2 h3
        refine (hQmem _).2 ⟨?_, length_complDiagram_le ρ N, rowLen_complDiagram_le ρ N 0⟩
        rw [h1] at this
        have e : m * N = m * h + m := by rw [hN]; ring
        linarith
      · obtain ⟨_, h2, h3⟩ := (hQmem κ).1 hκ
        exact complDiagram_complDiagram h2 h3
      · obtain ⟨_, h3⟩ := (hTmem ρ).1 hρ
        exact complDiagram_complDiagram (hTl ρ hρ) h3
      · obtain ⟨_, h2, h3⟩ := (hQmem κ).1 hκ
        rw [complDiagram_complDiagram h2 h3]
    · intro κ hκ hκQ
      rw [mem_partitionsOf] at hκ
      by_cases hl : κ.length ≤ m
      · have h0 : N < κ.rowLen 0 := by
          by_contra hle
          exact hκQ ((hQmem κ).2 ⟨hκ, hl, not_lt.1 hle⟩)
        rw [toPoly_eProd_eq_zero h0, smul_zero]
      · rw [eCoeff_eq_zero_of_not_domLE hP (by rw [hκ, hsizeR]), zero_smul]
        intro hdom
        apply hl
        have := hdom.2 1
        simp only [Finset.sum_range_one] at this
        rw [rowLen_transpose] at this
        unfold YoungDiagram.length
        exact this.trans hrect0
  -- the expansion of `P_{(m)}` in `N` variables, over `T`
  have hC : toPoly N (P (rect m 1)) = ∑ ρ ∈ T, eCoeff P (rect m 1) ρ •
      toPoly N (eProd ρ : SymFun QQt) := by
    rw [toPoly_P_eq_sum_eCoeff hP N, hsize1]
    refine (Finset.sum_subset (Finset.filter_subset _ (partitionsOf m)) fun ρ hρ hρT => ?_).symm
    have h0 : N < ρ.rowLen 0 := by
      by_contra hle
      exact hρT ((hTmem ρ).2 ⟨mem_partitionsOf.1 hρ, not_lt.1 hle⟩)
    rw [toPoly_eProd_eq_zero h0, smul_zero]
  rw [hA, reflPoly_sum, hC] at hinv
  simp only [reflPoly_smul] at hinv
  have hB : ∀ ρ ∈ T, reflPoly N m (toPoly N (eProd (complDiagram ρ m N) : SymFun QQt)) =
      toPoly N (eProd ρ : SymFun QQt) := by
    intro ρ hρ
    obtain ⟨_, h3⟩ := (hTmem ρ).1 hρ
    rw [reflPoly_toPoly_eProd (length_complDiagram_le ρ N) (rowLen_complDiagram_le ρ N 0),
      complDiagram_complDiagram (hTl ρ hρ) h3]
  have hR : ∑ ρ ∈ T, eCoeff P (rect m h) (complDiagram ρ m N) •
        reflPoly N m (toPoly N (eProd (complDiagram ρ m N) : SymFun QQt)) =
      ∑ ρ ∈ T, eCoeff P (rect m h) (complDiagram ρ m N) • toPoly N (eProd ρ : SymFun QQt) :=
    Finset.sum_congr rfl fun ρ hρ => by rw [hB ρ hρ]
  rw [hR] at hinv
  have hdiff : ∑ ρ ∈ T, (eCoeff P (rect m 1) ρ - eCoeff P (rect m h) (complDiagram ρ m N)) •
      toPoly N (eProd ρ : SymFun QQt) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact hinv
  have hall := eq_zero_of_sum_toPoly_eProd T (fun ρ hρ => ((hTmem ρ).1 hρ).2) _ hdiff
  have hκT : complDiagram κ m N ∈ T := by
    have := size_complDiagram hκl hκ1
    refine (hTmem _).2 ⟨?_, rowLen_complDiagram_le κ N 0⟩
    rw [hκs] at this
    have e : m * N = m * h + m := by rw [hN]; ring
    linarith
  have h1 := hall (complDiagram κ m N) hκT
  rw [complDiagram_complDiagram hκl hκ1, sub_eq_zero] at h1
  exact h1.symm

/-- **Lemma 9.1, second statement.** Under the hypotheses of the first,
`d((m^{h+p}); κ + (p^m)) = d((m^h); κ)` for every `p ≥ 0`. -/
theorem eCoeff_rect_add (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {m h : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) (κ : YoungDiagram)
    (hκl : κ.length ≤ m) (hκs : κ.size = m * h) (hκ1 : κ.rowLen 0 ≤ h + 1) (p : ℕ) :
    eCoeff P (rect m (h + p)) (addRect κ m p) = eCoeff P (rect m h) κ := by
  have hrow : ∀ i < m, (addRect κ m p).rowLen i = κ.rowLen i + p := fun i hi =>
    rowLen_ofAntitone _ _ ⟨i, hi⟩
  have hl : (addRect κ m p).length ≤ m := length_ofAntitone_le _ _
  have hs : (addRect κ m p).size = m * (h + p) := by
    rw [size_eq_sum_range _ hl, Finset.sum_congr rfl fun i hi => hrow i (Finset.mem_range.1 hi),
      Finset.sum_add_distrib, ← size_eq_sum_range κ hκl, hκs, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
    ring
  have h0 : (addRect κ m p).rowLen 0 ≤ h + p + 1 := by
    rw [hrow 0 (by omega)]
    omega
  rw [eCoeff_rect_eq_oneRow hE hP hm (by omega) (addRect κ m p) hl hs h0,
    eCoeff_rect_eq_oneRow hE hP hm hh κ hκl hκs hκ1]
  congr 1
  refine ext_of_rowLen_lt (n := m) (length_complDiagram_le _ _) (length_complDiagram_le _ _)
    fun i hi => ?_
  rw [rowLen_complDiagram hi, rowLen_complDiagram hi, hrow _ (by omega)]
  omega

/-- **Lemma 9.2 (complement), column condition.** For columns that are subsets of `[n]` with the
column condition, `𝒴^c` satisfies the column condition. -/
theorem complement_colCond (Y : MWTab) (hY : Y.EntriesLT n) (hC : Y.ColCond) :
    (Y.compl n).ColCond := by
  intro C' hC' D' hD'
  obtain ⟨C, hCm, rfl⟩ := List.mem_map.1 hC'
  obtain ⟨D, hDm, rfl⟩ := List.mem_map.1 hD'
  have hCn := hY C hCm
  have hDn := hY D hDm
  rcases hC C hCm D hDm with h | h | ⟨hcard, h1⟩
  · right; left
    intro x hx
    rw [mem_complCol] at hx ⊢
    exact ⟨hx.1, fun h' => hx.2 (h h')⟩
  · left
    intro x hx
    rw [mem_complCol] at hx ⊢
    exact ⟨hx.1, fun h' => hx.2 (h h')⟩
  · right; right
    refine ⟨by rw [card_complCol hCn, card_complCol hDn, hcard], ?_⟩
    rw [complCol_sdiff hDn, Finset.card_image_of_injOn]
    · have e1 := Finset.card_sdiff_add_card_inter C D
      have e2 := Finset.card_sdiff_add_card_inter D C
      rw [Finset.inter_comm] at e2
      omega
    · intro a ha b hb hab
      have ha' := hDn a (Finset.mem_sdiff.1 ha).1
      have hb' := hDn b (Finset.mem_sdiff.1 hb).1
      simp only at hab
      omega

/-- **Lemma 9.2 (complement), shape.** For `m` columns with `h` elements each and entries less
than `n`, the shape of `𝒴^c` is `(m^{n-h})`. The note also assumes `0 < h < n`. -/
theorem complement_shape (Y : MWTab) {m h : ℕ} (hY : Y.EntriesLT n)
    (hcard : ∀ C ∈ Y.cols, C.card = h) (hm : Y.cols.length = m) :
    (Y.compl n).HasShape (rect m (n - h)) := by
  apply hasShape_rect
  · intro C' hC'
    obtain ⟨C, hCm, rfl⟩ := List.mem_map.1 hC'
    rw [card_complCol (hY C hCm), hcard C hCm]
  · simp [MWTab.compl, hm]

/-- **Lemma 9.2 (complement), content.** The content of `𝒴^c` is
`χ^c = (m - χ_{n-1}, …, m - χ_0)` for `m` columns, rows from `0`. The note also assumes, in
Sections 7 to 12, that the columns are subsets of `[n]`. -/
theorem complement_chi (Y : MWTab) {m : ℕ} (hm : Y.cols.length = m)
    (j : Fin n) : (Y.compl n).chi j = m - Y.chi j.rev := by
  unfold MWTab.chi MWTab.compl
  simp only
  rw [List.filter_map, List.length_map]
  have hj := j.isLt
  have e : (Y.cols.filter ((fun C => decide ((j : ℕ) ∈ C)) ∘ complCol n)) =
      Y.cols.filter fun C => !decide ((j.rev : ℕ) ∈ C) := by
    refine List.filter_congr fun C _ => ?_
    simp only [Function.comp, mem_complCol, Fin.val_rev, Bool.not_eq_true', decide_not]
    simp only [hj, true_and]
    rw [show n - 1 - (j : ℕ) = n - ((j : ℕ) + 1) by omega]
    simp
  rw [e, ← hm, List.length_eq_length_filter_add (fun C => decide ((j.rev : ℕ) ∈ C)) (l := Y.cols)]
  exact (Nat.add_sub_cancel_left ..).symm

/-- **Lemma 9.2 (complement), identity for `Φ`.** For `m` columns with `h` elements each,
`0 < h < n`, with entries less than `n` (`Y.EntriesLT n`) and content `χ` (`Y.chiVec n`), and
`𝒴^c = Y.compl n` the complementary columns, `Φ_{(m^h),χ}(β) = Φ_{(m^{n-h}),χ^c}(ι β)` for every
`β ∈ ℤ^n` (`ι β = iotaVec β`). The note also assumes the column condition. From Lemma 5.1,
Lemma 6.5(b), `Phi_add_const` and Lemma 6.1 on `D_m`. -/
theorem complement_Phi (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (Y : MWTab) {m h : ℕ} (hY : Y.EntriesLT n)
    (hcard : ∀ C ∈ Y.cols, C.card = h) (hm : Y.cols.length = m) (hh : 0 < h) (hhn : h < n)
    (β : Fin n → ℤ) :
    Phi P (rect m h) (Y.chiVec n) β =
      Phi P (rect m (n - h)) ((Y.compl n).chiVec n) (iotaVec β) := by
  classical
  have hF := (isDensityFn_Phi P (rect m h) (Y.chiVec n)).add
    ((IsDensityFn.const (-1)).mul
      (isDensityFn_Phi P (rect m (n - h)) ((Y.compl n).chiVec n)).comp_iota)
  have key := hF.eq_zero_of_eq_zero_on_D m ?_ β
  · linear_combination key
  intro β hβ
  show _ + _ = (0 : QQt)
  suffices hs : Phi P (rect m h) (Y.chiVec n) β =
      Phi P (rect m (n - h)) ((Y.compl n).chiVec n) (iotaVec β) by rw [hs]; ring
  have hn : 0 < n := by omega
  have hchi0 : ∀ k, n ≤ k → Y.chi k = 0 := by
    intro k hk
    unfold MWTab.chi
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro C hC hkC
    have := hY C hC k (of_decide_eq_true hkC)
    omega
  have hchim : ∀ k, Y.chi k ≤ m := fun k => hm ▸ Y.chi_le_length k
  have hβanti : Antitone β := antitone_of_succ_le β fun j k hk => by
    have := hβ.1 j k hk
    omega
  have hβnn : ∀ i, 0 ≤ β i := by
    intro i
    have h0 := hβ.2 ⟨n - 1, by omega⟩ (by simp only; omega)
    exact h0.trans (hβanti (show (i : ℕ) ≤ n - 1 by omega))
  set μ := ofAntitone (fun i : Fin n => (β i).toNat)
    (fun i j hij => Int.toNat_le_toNat (hβanti hij)) with hμdef
  have hlanti : Antitone fun i : Fin n => (β i).toNat + Y.chi i :=
    antitone_of_succ_le _ fun j k hk => by
      have := hβ.1 j k hk
      have := hchim k
      have := hβnn j
      have := hβnn k
      omega
  set lam := ofAntitone (fun i : Fin n => (β i).toNat + Y.chi i) hlanti with hlamdef
  have hμlen : μ.length ≤ n := length_ofAntitone_le _ _
  have hlamlen : lam.length ≤ n := length_ofAntitone_le _ _
  have hμrow : ∀ i : Fin n, μ.rowLen i = (β i).toNat := rowLen_ofAntitone _ _
  have hlamrow : ∀ i : Fin n, lam.rowLen i = (β i).toNat + Y.chi i := rowLen_ofAntitone _ _
  have hrow : ∀ k, lam.rowLen k = μ.rowLen k + Y.chi k := by
    intro k
    by_cases hk : k < n
    · rw [show k = ((⟨k, hk⟩ : Fin n) : ℕ) from rfl, hlamrow, hμrow]
    · rw [rowLen_eq_zero_of_length_le (by omega), rowLen_eq_zero_of_length_le (by omega),
        hchi0 k (by omega)]
  have hβμ : ∀ i : Fin n, β i = μ.rowLen i := by
    intro i
    rw [hμrow, Int.toNat_of_nonneg (hβnn i)]
  have hle : ∀ i, μ.rowLen i ≤ lam.rowLen i := fun i => by rw [hrow]; omega
  set A := μ.rowLen 0 with hA
  have hμA : ∀ i, μ.rowLen i ≤ A := fun i => μ.rowLen_anti 0 i (Nat.zero_le _)
  have hlam0 : lam.rowLen 0 ≤ A + m := by
    rw [hrow]
    have := hchim 0
    omega
  set ν := rect m h with hν
  set νb := rect m (n - h) with hνb
  set μb := complDiagram μ n A with hμb
  set lamh := complDiagram lam n (A + m) with hlamh
  have hν0 : ν.rowLen 0 = m := by rw [hν, rowLen_rect, if_pos hh]
  have hνl : ν.length ≤ n := (length_ofAntitone_le _ _).trans hhn.le
  have hνsize : ν.size = m * h := by
    rw [size_eq_sum_fin (n := h) (show (rect m h).length ≤ h from length_ofAntitone_le _ _)]
    simp [rowLen_rect, Finset.sum_const, Finset.card_univ, mul_comm]
  have hνbsize : νb.size = m * (n - h) := by
    rw [size_eq_sum_fin (n := n - h)
      (show (rect m (n - h)).length ≤ n - h from length_ofAntitone_le _ _)]
    simp [rowLen_rect, Finset.sum_const, Finset.card_univ, mul_comm]
  have hνc : complDiagram ν n m = νb := by
    refine ext_of_rowLen_lt (n := n) (length_complDiagram_le _ _)
      ((length_ofAntitone_le _ _).trans (by omega)) fun i hi => ?_
    rw [rowLen_complDiagram hi, hν, hνb, rowLen_rect, rowLen_rect]
    split_ifs <;> omega
  have hsumchi : ∑ x : Fin n, Y.chi x = m * h := by
    rw [sum_chi_fin Y hY, List.map_congr_left hcard, List.map_const', List.sum_replicate, hm,
      smul_eq_mul]
  have hlamsize : lam.size = μ.size + m * h := by
    rw [size_eq_sum_fin hlamlen, size_eq_sum_fin hμlen, ← hsumchi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hrow i
  have hμbsize := size_complDiagram hμlen (le_refl A)
  have hlamhsize := size_complDiagram hlamlen hlam0
  have hsizeb : lamh.size = μb.size + νb.size := by
    rw [hνbsize]
    have e1 : n * (A + m) = n * A + n * m := mul_add n A m
    have e2 : m * (n - h) + m * h = n * m := by
      rw [← mul_add, Nat.sub_add_cancel hhn.le, mul_comm]
    linarith
  -- `g^λ_{μν} = Φ_{ν,χ}(X(μ))`
  have hg1 : macPCoeff macQ macT P (P μ * P ν) lam = Phi P ν (Y.chiVec n) β := by
    rw [chains_g hV hP μ ν lam hμlen hlamlen,
      if_pos fun i : Fin n => hle i]
    have e1 : (fun i : Fin n => lam.rowLen i - μ.rowLen i) = Y.chiVec n := by
      funext i
      rw [hrow]
      simp [MWTab.chiVec]
    have e2 : rowVec n μ = β := funext fun i => (hβμ i).symm
    rw [e1, e2]
  -- `g^{λ̂}_{μ̄ ν̄} = Φ_{ν̄,χ^c}(X(ι β))`
  have hrowb : ∀ j : Fin n, μb.rowLen j = A - μ.rowLen (n - 1 - j) :=
    fun j => rowLen_complDiagram j.isLt
  have hrowh : ∀ j : Fin n, lamh.rowLen j = A + m - lam.rowLen (n - 1 - j) :=
    fun j => rowLen_complDiagram j.isLt
  have hleb : ∀ j : Fin n, μb.rowLen j ≤ lamh.rowLen j := by
    intro j
    rw [hrowb, hrowh, hrow]
    have := hμA (n - 1 - j)
    have := hchim (n - 1 - j)
    omega
  have hdiffb : (fun j : Fin n => lamh.rowLen j - μb.rowLen j) = (Y.compl n).chiVec n := by
    funext j
    show _ = (Y.compl n).chi j
    rw [complement_chi Y hm, hrowb, hrowh, hrow, Fin.val_rev,
      show n - (↑j + 1) = n - 1 - ↑j by omega]
    have := hμA (n - 1 - j)
    have := hchim (n - 1 - j)
    omega
  have hrowvecb : rowVec n μb = iotaVec β + fun _ => (A : ℤ) := by
    funext j
    simp only [rowVec, iotaVec, Pi.add_apply]
    rw [hrowb, hβμ j.rev, Fin.val_rev, show n - (↑j + 1) = n - 1 - ↑j by omega]
    have := hμA (n - 1 - j)
    omega
  have hg2 : macPCoeff macQ macT P (P μb * P νb) lamh =
      Phi P νb ((Y.compl n).chiVec n) (iotaVec β) := by
    rw [chains_g hV hP μb νb lamh (length_complDiagram_le μ A)
      (length_complDiagram_le lam (A + m)), if_pos hleb, hdiffb, hrowvecb, Phi_add_const]
  rw [← hg1, ← hg2]
  -- the bound `τ_0 ≤ A + m` for `g^τ_{μν} ≠ 0`
  have hbound : ∀ τ : YoungDiagram, τ.length ≤ n → τ.size = μ.size + ν.size →
      macPCoeff macQ macT P (P μ * P ν) τ ≠ 0 → τ.rowLen 0 ≤ A + m := by
    intro τ hτ _ hne
    by_contra hlt
    push_neg at hlt
    apply hne
    rw [chains_g hV hP μ ν τ hμlen hτ]
    split_ifs with hle'
    · unfold Phi
      refine Finset.sum_eq_zero fun κ hκ => ?_
      by_cases hd : eCoeff P ν κ = 0
      · rw [hd, zero_mul]
      · have hκl : κ.length ≤ m := by
          have hdom : κ.transpose.DomLE ν := by
            by_contra hnd
            exact hd (eCoeff_eq_zero_of_not_domLE hP (mem_partitionsOf.1 hκ) hnd)
          have := hdom.2 1
          simp only [Finset.sum_range_one] at this
          rw [rowLen_transpose, hν0] at this
          exact this
        unfold Wsum
        rw [Ch_eq_empty_of_length_lt _ κ.rowLens ⟨0, hn⟩ ?_, Finset.sum_empty, mul_zero]
        rw [YoungDiagram.length_rowLens]
        show κ.colLen 0 < τ.rowLen 0 - μ.rowLen 0
        unfold YoungDiagram.length at hκl
        omega
    · rfl
  -- the expansions in `n` variables
  have hhom : SymFun.IsHomogeneous (P μ * P ν) (μ.size + ν.size) :=
    MvPolynomial.IsWeightedHomogeneous.mul (hP.homogeneous μ) (hP.homogeneous ν)
  have hhom' : SymFun.IsHomogeneous (P μb * P νb) (μb.size + νb.size) :=
    MvPolynomial.IsWeightedHomogeneous.mul (hP.homogeneous μb) (hP.homogeneous νb)
  have hT1 : toPoly n (P μ * P ν) = ∑ τ ∈ partitionsOf (μ.size + ν.size),
      macPCoeff macQ macT P (P μ * P ν) τ • toPoly n (P τ) := by
    conv_lhs => rw [eq_sum_macPCoeff hP hhom]
    rw [map_sum]
    simp only [map_smul]
  have hT2 : toPoly n (P μb * P νb) = ∑ τ ∈ partitionsOf (μb.size + νb.size),
      macPCoeff macQ macT P (P μb * P νb) τ • toPoly n (P τ) := by
    conv_lhs => rw [eq_sum_macPCoeff hP hhom']
    rw [map_sum]
    simp only [map_smul]
  have hrefl : reflPoly n (A + m) (toPoly n (P μ * P ν)) = toPoly n (P μb * P νb) := by
    rw [map_mul, map_mul, reflPoly_mul (expLE_toPoly_P hP μ)
      (expLE_mono (expLE_toPoly_P hP ν) hν0.le), ← mac_inversion_reflPoly hE hP hμlen le_rfl,
      ← mac_inversion_reflPoly hE hP hνl hν0.le, hνc]
  set T2 := (partitionsOf (μ.size + ν.size)).filter
    (fun τ => τ.length ≤ n ∧ τ.rowLen 0 ≤ A + m) with hT2def
  have hT2mem : ∀ τ, τ ∈ T2 ↔ τ.size = μ.size + ν.size ∧ τ.length ≤ n ∧ τ.rowLen 0 ≤ A + m := by
    intro τ
    rw [hT2def, Finset.mem_filter, mem_partitionsOf]
  have hS : toPoly n (P μb * P νb) = ∑ τ ∈ T2.image (fun τ => complDiagram τ n (A + m)),
      macPCoeff macQ macT P (P μ * P ν) (complDiagram τ n (A + m)) • toPoly n (P τ) := by
    rw [← hrefl, hT1, reflPoly_sum]
    simp only [reflPoly_smul]
    rw [← Finset.sum_subset (Finset.filter_subset _ _ : T2 ⊆ partitionsOf (μ.size + ν.size))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun τ hτ => ?_
        obtain ⟨_, h2, h3⟩ := (hT2mem τ).1 hτ
        rw [complDiagram_complDiagram h2 h3, mac_inversion_reflPoly hE hP h2 h3]
      · intro τ1 hτ1 τ2 hτ2 heq
        obtain ⟨_, h12, h13⟩ := (hT2mem τ1).1 hτ1
        obtain ⟨_, h22, h23⟩ := (hT2mem τ2).1 hτ2
        exact complDiagram_inj h12 h22 h13 h23 heq
    · intro τ hτ hτT
      rw [mem_partitionsOf] at hτ
      by_cases hl : τ.length ≤ n
      · have hg0 : macPCoeff macQ macT P (P μ * P ν) τ = 0 := by
          by_contra hne
          exact hτT ((hT2mem τ).2 ⟨hτ, hl, hbound τ hl hτ hne⟩)
        rw [hg0, zero_smul]
      · rw [macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hP (not_le.1 hl), reflPoly_zero, smul_zero]
  set S1 := (partitionsOf (μb.size + νb.size)).filter (fun τ => τ.length ≤ n) with hS1def
  have hT2' : toPoly n (P μb * P νb) = ∑ τ ∈ S1,
      macPCoeff macQ macT P (P μb * P νb) τ • toPoly n (P τ) := by
    rw [hT2]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun τ _ hτS => ?_).symm
    have hl : n < τ.length := by
      by_contra hle'
      exact hτS (Finset.mem_filter.2 ⟨by assumption, not_lt.1 hle'⟩)
    rw [macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hP hl, smul_zero]
  have hlamT2 : lam ∈ T2 := (hT2mem lam).2 ⟨by rw [hνsize]; exact hlamsize, hlamlen, hlam0⟩
  have hc := coeff_eq_of_sum_toPoly_P_eq hP S1 (T2.image fun τ => complDiagram τ n (A + m))
    (fun τ hτ => (Finset.mem_filter.1 hτ).2)
    (fun τ hτ => by
      obtain ⟨τ', _, rfl⟩ := Finset.mem_image.1 hτ
      exact length_complDiagram_le τ' (A + m))
    _ _ (hT2'.symm.trans hS) (ρ := lamh)
    (Finset.mem_filter.2 ⟨mem_partitionsOf.2 hsizeb, length_complDiagram_le lam (A + m)⟩)
    (Finset.mem_image.2 ⟨lam, hlamT2, rfl⟩)
  rw [hc, complDiagram_complDiagram hlamlen hlam0]

/-- **Lemma 9.2 (complement), identity for `R`.** For columns with `h` elements each and entries
less than `n`, `R_𝒴(X(β)) = R_{𝒴^c}(X(ι β))` for every `β ∈ ℤ^n`, that is `R_𝒴 = ι R_{𝒴^c}`. The
note also assumes `0 < h < n` and that `𝒴` satisfies the column condition. -/
theorem complement_R (Y : MWTab) {h : ℕ} (hY : Y.EntriesLT n)
    (hcard : ∀ C ∈ Y.cols, C.card = h) (β : Fin n → ℤ) :
    Y.R n β = (Y.compl n).R n (iotaVec β) := by
  unfold MWTab.R
  have hpsi : (Y.compl n).psiBlocks macB = Y.psiBlocks macB :=
    psiBlocks_map Y macB (h' := n - h) hcard
      (fun C hC => by rw [card_complCol (hY C hC), hcard C hC])
      (fun x hx y hy hxy => by rw [← complCol_complCol (hY x hx), hxy, complCol_complCol (hY y hy)])
  rw [hpsi]
  congr 1
  simp only [Gfac_iota, N_compl]
  exact prod_pairs_rev (fun j k => ∏ e ∈ Finset.range (Y.N j k), Gfac e (Y.N k j) j k β)

/-! ## §10: common rows -/

/-! ### Rows as natural numbers -/

theorem mem_liftRows {I : Finset (Fin n)} {x : ℕ} : x ∈ liftRows I ↔ ∃ i ∈ I, (i : ℕ) = x := by
  unfold liftRows
  simp [Finset.mem_map]

theorem val_mem_liftRows {I : Finset (Fin n)} {j : Fin n} : (j : ℕ) ∈ liftRows I ↔ j ∈ I := by
  rw [mem_liftRows]
  constructor
  · rintro ⟨i, hi, h⟩
    rwa [← Fin.ext h]
  · intro hj
    exact ⟨j, hj, rfl⟩

theorem card_liftRows (I : Finset (Fin n)) : (liftRows I).card = I.card := Finset.card_map _

theorem disjoint_liftRows {U I : Finset (Fin n)} (hUI : Disjoint U I) {C : Finset ℕ}
    (hC : C ⊆ liftRows U) : Disjoint C (liftRows I) := by
  rw [Finset.disjoint_left]
  intro x hxC hxI
  obtain ⟨u, hu, rfl⟩ := mem_liftRows.1 (hC hxC)
  rw [val_mem_liftRows] at hxI
  exact Finset.disjoint_left.1 hUI hu hxI

/-- **Lemma 10.1 (common rows), column condition.** If the columns are subsets of `U` with the
column condition and `I` is disjoint from `U`, then `𝒴^+` satisfies the column condition. -/
theorem commonRows_colCond (Y : MWTab) (U I : Finset (Fin n)) (hUI : Disjoint U I)
    (hcols : ∀ C ∈ Y.cols, C ⊆ liftRows U) (hC : Y.ColCond) :
    (Y.addRows (liftRows I)).ColCond := by
  intro C' hC' D' hD'
  obtain ⟨C, hCm, rfl⟩ := List.mem_map.1 hC'
  obtain ⟨D, hDm, rfl⟩ := List.mem_map.1 hD'
  have hCd := disjoint_liftRows hUI (hcols C hCm)
  have hDd := disjoint_liftRows hUI (hcols D hDm)
  rcases hC C hCm D hDm with h | h | ⟨hcard, h1⟩
  · left; exact Finset.union_subset_union h (Finset.Subset.refl _)
  · right; left; exact Finset.union_subset_union h (Finset.Subset.refl _)
  · right; right
    refine ⟨by rw [Finset.card_union_of_disjoint hCd, Finset.card_union_of_disjoint hDd, hcard], ?_⟩
    have e : (C ∪ liftRows I) \ (D ∪ liftRows I) = C \ D := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hnot⟩
        · exact ⟨hx, fun h => hnot (Or.inl h)⟩
        · exact absurd (Or.inr hx) hnot
      · rintro ⟨hx, hnx⟩
        exact ⟨Or.inl hx, fun h => h.elim hnx (Finset.disjoint_left.1 hCd hx)⟩
    rw [e, h1]

/-- **Lemma 10.1 (common rows), shape.** For `m` columns with `h` elements each, contained in `U`,
and `I` disjoint from `U`, the shape of `𝒴^+` is `(m^{h+p})` with `p = |I|`. -/
theorem commonRows_shape (Y : MWTab) {m h : ℕ} (U I : Finset (Fin n)) (hUI : Disjoint U I)
    (hcols : ∀ C ∈ Y.cols, C ⊆ liftRows U ∧ C.card = h) (hm : Y.cols.length = m) :
    (Y.addRows (liftRows I)).HasShape (rect m (h + I.card)) := by
  apply hasShape_rect
  · intro C' hC'
    obtain ⟨C, hCm, rfl⟩ := List.mem_map.1 hC'
    rw [Finset.card_union_of_disjoint (disjoint_liftRows hUI (hcols C hCm).1), (hcols C hCm).2,
      card_liftRows]
  · simp [MWTab.addRows, hm]

/-- **Lemma 10.1 (common rows), content.** For `m` columns contained in `U` and `I` disjoint from
`U`, the content of `𝒴^+` is `χ^+ = χ + m ε_I`. -/
theorem commonRows_chi (Y : MWTab) {m : ℕ} (U I : Finset (Fin n)) (hUI : Disjoint U I)
    (hcols : ∀ C ∈ Y.cols, C ⊆ liftRows U) (hm : Y.cols.length = m) (j : Fin n) :
    (Y.addRows (liftRows I)).chi j = Y.chi j + m * indNat I j := by
  unfold MWTab.chi MWTab.addRows
  simp only
  rw [List.filter_map, List.length_map]
  by_cases hj : j ∈ I
  · have h1 : Y.cols.filter ((fun C => decide ((j : ℕ) ∈ C)) ∘ (· ∪ liftRows I)) = Y.cols := by
      rw [List.filter_eq_self]
      intro C _
      simp [val_mem_liftRows.2 hj]
    have h2 : Y.cols.filter (fun C => decide ((j : ℕ) ∈ C)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro C hC
      simp only [decide_eq_true_eq]
      exact fun h => Finset.disjoint_left.1 (disjoint_liftRows hUI (hcols C hC)) h
        (val_mem_liftRows.2 hj)
    rw [h1, h2, hm]
    simp [indNat, hj]
  · have h1 : Y.cols.filter ((fun C => decide ((j : ℕ) ∈ C)) ∘ (· ∪ liftRows I)) =
        Y.cols.filter (fun C => decide ((j : ℕ) ∈ C)) := by
      refine List.filter_congr fun C _ => ?_
      simp [val_mem_liftRows, hj]
    rw [h1]
    simp [indNat, hj]

/-! ### The weights of Lemma 10.1 -/

/-- `W_{(S_1, …, S_p, S)}(X) = W_{(S_1, …, S_p)}(X) Ψ_S(q^{ε_{S_1} + ⋯ + ε_{S_p}} X)`. -/
theorem W_append_single (L : List (Finset (Fin n))) (S : Finset (Fin n)) (β : Fin n → ℤ) :
    W (L ++ [S]) β = W L β * PsiSet S (β + fun j => ((L.map fun T => indNat T j).sum : ℤ)) := by
  induction L generalizing β with
  | nil =>
    simp only [List.nil_append, W, List.map_nil, List.sum_nil, Nat.cast_zero, mul_one, one_mul]
    congr 1
    funext j
    simp
  | cons T L ih =>
    rw [List.cons_append, W, W, ih, mul_assoc]
    congr 3
    funext j
    simp only [Pi.add_apply, List.map_cons, List.sum_cons, indInt, indNat]
    split_ifs <;> push_cast <;> ring

theorem sum_indNat_union (L : List (Finset (Fin n))) (I : Finset (Fin n))
    (hL : ∀ S ∈ L, Disjoint S I) (j : Fin n) :
    ((L.map (· ∪ I)).map fun T => indNat T j).sum =
      (L.map fun T => indNat T j).sum + L.length * indNat I j := by
  induction L with
  | nil => simp
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih fun T hT => hL T (List.mem_cons_of_mem _ hT)]
    have hS := hL S List.mem_cons_self
    have e : indNat (S ∪ I) j = indNat S j + indNat I j := by
      unfold indNat
      by_cases h1 : j ∈ S
      · have h2 : j ∉ I := Finset.disjoint_left.1 hS h1
        simp [h1, h2]
      · by_cases h2 : j ∈ I <;> simp [h1, h2]
    rw [e]
    ring

theorem sum_indNat_le_length (L : List (Finset (Fin n))) (j : Fin n) :
    (L.map fun T => indNat T j).sum ≤ L.length := by
  have h := List.sum_le_card_nsmul (L.map fun T => indNat T j) 1 (by
    intro x hx
    obtain ⟨S, _, rfl⟩ := List.mem_map.1 hx
    unfold indNat; split_ifs <;> simp)
  simpa using h

/-- `C` for the content `χ_0 + ε_S` is `C` for `χ_0` times the factors `G^{(χ_0(k), 0)}_{jk}`
with `k ∈ S`. -/
theorem rowsC_add (χ₀ : Fin n → ℕ) (S I : Finset (Fin n)) (β : Fin n → ℤ) :
    rowsC (fun j => χ₀ j + indNat S j) I β = rowsC χ₀ I β *
      ∏ j ∈ I, ∏ k ∈ Finset.univ.filter (fun k => j < k ∧ k ∉ I),
        (if k ∈ S then Gfac (χ₀ k) 0 j k β else 1) := by
  unfold rowsC
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold indNat
  by_cases hk : k ∈ S
  · simp only [hk, if_true]
    rw [Finset.prod_range_succ]
  · simp [hk]

/-- `B` for `m_0 + 1` sets and the content `χ_0 + ε_S` is `B` for `m_0` and `χ_0` times the
factors `G^{(m_0 - χ_0(j), 0)}_{jk}` with `j ∉ S`. -/
theorem rowsB_add (m₀ : ℕ) (χ₀ : Fin n → ℕ) (hle : ∀ j, χ₀ j ≤ m₀) (S I : Finset (Fin n))
    (β : Fin n → ℤ) :
    rowsB (m₀ + 1) (fun j => χ₀ j + indNat S j) I β = rowsB m₀ χ₀ I β *
      ∏ k ∈ I, ∏ j ∈ Finset.univ.filter (fun j => j < k ∧ j ∉ I),
        (if j ∉ S then Gfac ((m₀ - χ₀ j : ℕ) : ℤ) 0 j k β else 1) := by
  unfold rowsB
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold indNat
  have := hle j
  by_cases hj : j ∈ S
  · simp only [hj, if_true, not_true_eq_false, if_false, mul_one]
    rw [show m₀ + 1 - (χ₀ j + 1) = m₀ - χ₀ j by omega]
  · simp only [hj, if_false, not_false_eq_true, if_true, add_zero]
    rw [show m₀ + 1 - χ₀ j = (m₀ - χ₀ j) + 1 by omega, Finset.prod_range_succ]

/-- Let `χ₀` vanish on `I` with `χ₀(x) ≤ m₀` for every `x`, and let `S` be disjoint from `I`.
Then the product of the `G^{(χ₀(k),0)}_{jk}(X(β))` over `j ∈ I`, `k ∉ I`, `j < k`, `k ∈ S`, times
`Ψ_{S ∪ I}(X(β + χ₀ + m₀ ε_I))`, equals the product of the `G^{(m₀ - χ₀(j),0)}_{jk}(X(β))` over
`k ∈ I`, `j ∉ I`, `j < k`, `j ∉ S`, times `Ψ_S(X(β + χ₀))`. It is the step of `W_union_rows` that
appends one set. -/
theorem step_identity (χ₀ : Fin n → ℕ) (m₀ : ℕ) (S I : Finset (Fin n)) (hSI : Disjoint S I)
    (hI0 : ∀ x ∈ I, χ₀ x = 0) (hle : ∀ x, χ₀ x ≤ m₀) (β : Fin n → ℤ) :
    (∏ j ∈ I, ∏ k ∈ Finset.univ.filter (fun k => j < k ∧ k ∉ I),
        (if k ∈ S then Gfac (χ₀ k) 0 j k β else 1)) *
      PsiSet (S ∪ I) (β + fun j => ((χ₀ j + m₀ * indNat I j : ℕ) : ℤ)) =
    (∏ k ∈ I, ∏ j ∈ Finset.univ.filter (fun j => j < k ∧ j ∉ I),
        (if j ∉ S then Gfac ((m₀ - χ₀ j : ℕ) : ℤ) 0 j k β else 1)) *
      PsiSet S (β + fun j => (χ₀ j : ℤ)) := by
  unfold PsiSet
  rw [prod_mem_filter_eq_swap, prod_mem_filter_eq, prod_mem_filter_eq, prod_mem_filter_eq,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Gfac_shift]
  have hd : ∀ x, x ∈ S → x ∉ I := fun x hx hxI => Finset.disjoint_left.1 hSI hx hxI
  by_cases hjk : j < k
  swap
  · simp [hjk]
  have hk0 := hle k
  have hj0 := hle j
  by_cases hkI : k ∈ I
  · have hkS : k ∉ S := fun h => hd k h hkI
    have hk0' := hI0 k hkI
    by_cases hjI : j ∈ I
    · simp [hjk, hkI, hkS, hjI]
    · by_cases hjS : j ∈ S
      · simp [hjk, hkI, hkS, hjI, hjS]
      · simp only [hjk, hkI, hkS, hjI, hjS, Finset.mem_union, indNat, true_and, and_true,
          or_true, true_or, not_false_eq_true, not_true_eq_false, false_and, and_false,
          if_true, if_false, or_false, mul_one, one_mul]
        congr 1
        omega
  · by_cases hjI : j ∈ I
    · have hjS : j ∉ S := fun h => hd j h hjI
      have hj0' := hI0 j hjI
      by_cases hkS : k ∈ S
      · simp only [hjk, hkI, hkS, hjI, hjS, Finset.mem_union, indNat, true_and, and_true,
          or_true, true_or, not_false_eq_true, not_true_eq_false, false_and, and_false,
          if_true, if_false, or_false, mul_one, one_mul]
        congr 1
        omega
      · simp [hjk, hkI, hkS, hjI, hjS]
    · by_cases hkS : k ∈ S
      · by_cases hjS : j ∈ S
        · simp [hjk, hkI, hkS, hjI, hjS]
        · simp only [hjk, hkI, hkS, hjI, hjS, Finset.mem_union, indNat, true_and, and_true,
            or_true, true_or, not_false_eq_true, not_true_eq_false, false_and, and_false,
            if_true, if_false, or_false, false_or, mul_one, one_mul, mul_zero, add_zero]
      · simp [hjk, hkI, hkS, hjI]

/-- `C · W_{(S_i ∪ I)} = B · W_{(S_i)}` for any list of sets disjoint from `I`, with the
content and the number of sets of the list. By induction on the list, from the end. -/
theorem W_union_aux (I : Finset (Fin n)) (β : Fin n → ℤ) (L : List (Finset (Fin n)))
    (hL : ∀ S ∈ L, Disjoint S I) :
    rowsC (fun j => (L.map fun S => indNat S j).sum) I β * W (L.map (· ∪ I)) β =
      rowsB L.length (fun j => (L.map fun S => indNat S j).sum) I β * W L β := by
  induction L using List.reverseRecOn with
  | nil => simp [rowsC, rowsB, W]
  | append_singleton L₀ S ih =>
    have hL₀ : ∀ T ∈ L₀, Disjoint T I := fun T hT => hL T (List.mem_append_left _ hT)
    have hSI : Disjoint S I := hL S (List.mem_append_right _ (List.mem_singleton_self _))
    have hI0 : ∀ x ∈ I, (L₀.map fun S => indNat S x).sum = 0 := by
      intro x hx
      apply List.sum_eq_zero
      intro a ha
      obtain ⟨T, hT, rfl⟩ := List.mem_map.1 ha
      have : x ∉ T := fun h => Finset.disjoint_left.1 (hL₀ T hT) h hx
      simp [indNat, this]
    have hle : ∀ x, (L₀.map fun S => indNat S x).sum ≤ L₀.length :=
      fun x => sum_indNat_le_length L₀ x
    have hchi : (fun j => ((L₀ ++ [S]).map fun S => indNat S j).sum) =
        fun j => (L₀.map fun S => indNat S j).sum + indNat S j := by
      funext j
      simp [List.sum_append]
    have hchiU : (fun j => ((((L₀.map (· ∪ I)).map fun T => indNat T j).sum : ℕ) : ℤ)) =
        fun j => (((L₀.map fun S => indNat S j).sum + L₀.length * indNat I j : ℕ) : ℤ) := by
      funext j
      rw [sum_indNat_union L₀ I hL₀ j]
    rw [hchi, List.map_append, List.map_singleton, W_append_single, W_append_single,
      List.length_append, List.length_singleton, rowsC_add, rowsB_add _ _ hle, hchiU,
      mul_mul_mul_comm, ih hL₀, step_identity _ _ S I hSI hI0 hle β]
    ring

/-- The sets of a sequence in `Ch(χ, κ)` are disjoint from the rows where `χ` vanishes. -/
theorem disjoint_of_mem_Ch {χ : Fin n → ℕ} {I : Finset (Fin n)} (hχ : ∀ j ∈ I, χ j = 0)
    {κ : List ℕ} {L : List (Finset (Fin n))} (hL : L ∈ Ch χ κ) : ∀ S ∈ L, Disjoint S I := by
  obtain ⟨_, h2⟩ := mem_Ch.1 hL
  intro S hS
  rw [Finset.disjoint_left]
  intro j hjS hjI
  have h3 : indNat S j ≤ (L.map fun S => indNat S j).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hS)
  rw [h2 j, hχ j hjI] at h3
  simp [indNat, hjS] at h3

/-- A list of terms `0` or `1` whose sum is its length has all terms `1`. -/
theorem all_one_of_sum_eq_length (l : List ℕ) (h1 : ∀ a ∈ l, a ≤ 1) (h : l.sum = l.length) :
    ∀ a ∈ l, a = 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hb := h1 b List.mem_cons_self
    have hl : l.sum ≤ l.length := by
      have := List.sum_le_card_nsmul l 1 fun a ha => h1 a (List.mem_cons_of_mem _ ha)
      simpa using this
    simp only [List.sum_cons, List.length_cons] at h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · exact ih (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) (by omega) a ha

/-- **Proof of Lemma 10.1, the bijection.** For `χ` vanishing on `I` and a list `κ` with
`m = κ.length` terms (zeros allowed), `(S_i) ↦ (S_i ∪ I)` is a bijection from `Ch(χ, κ)` onto
`Ch(χ + m ε_I, κ + (|I|, …, |I|))`. -/
theorem Ch_union_rows (χ : Fin n → ℕ) (I : Finset (Fin n)) (hχ : ∀ j ∈ I, χ j = 0)
    (κ : List ℕ) :
    (Ch χ κ).image (List.map (· ∪ I)) =
        Ch (fun j => χ j + κ.length * indNat I j) (κ.map (· + I.card)) ∧
      Set.InjOn (List.map (· ∪ I)) (Ch χ κ) := by
  have hdisj : ∀ L ∈ Ch χ κ, ∀ S ∈ L, Disjoint S I := fun L hL => disjoint_of_mem_Ch hχ hL
  have hinj : Set.InjOn (List.map (· ∪ I)) (Ch χ κ) := by
    intro L₁ h₁ L₂ h₂ heq
    have e : ∀ L ∈ Ch χ κ, (L.map (· ∪ I)).map (· \ I) = L := by
      intro L hL
      rw [List.map_map]
      conv_rhs => rw [← List.map_id L]
      refine List.map_congr_left fun S hS => ?_
      exact Finset.union_sdiff_cancel_right (hdisj L hL S hS)
    rw [← e L₁ h₁, ← e L₂ h₂, heq]
  refine ⟨?_, hinj⟩
  ext L'
  rw [Finset.mem_image, mem_Ch]
  constructor
  · rintro ⟨L, hL, rfl⟩
    have hd := hdisj L hL
    obtain ⟨h1, h2⟩ := mem_Ch.1 hL
    have hlen : L.length = κ.length := by rw [← h1, List.length_map]
    refine ⟨?_, fun j => ?_⟩
    · rw [List.map_map, ← h1, List.map_map]
      refine List.map_congr_left fun S hS => ?_
      simp only [Function.comp]
      rw [Finset.card_union_of_disjoint (hd S hS)]
    · rw [sum_indNat_union L I hd j, h2 j, hlen]
  · rintro ⟨h1, h2⟩
    have hlen : L'.length = κ.length := by
      rw [← List.length_map (as := L') Finset.card, h1, List.length_map]
    -- every set of the sequence contains `I`
    have hsub : ∀ S ∈ L', I ⊆ S := by
      intro S hS x hx
      have hsum := h2 x
      simp only [hχ x hx, zero_add] at hsum
      have hone := all_one_of_sum_eq_length (L'.map fun S => indNat S x)
        (by
          intro a ha
          obtain ⟨T, _, rfl⟩ := List.mem_map.1 ha
          unfold indNat; split_ifs <;> simp)
        (by rw [hsum, List.length_map, hlen]; simp [indNat, hx])
        (indNat S x) (List.mem_map_of_mem hS)
      by_contra hxS
      simp [indNat, hxS] at hone
    refine ⟨L'.map (· \ I), ?_, ?_⟩
    · rw [mem_Ch]
      refine ⟨?_, fun j => ?_⟩
      · have e : L'.map (Finset.card ∘ (· \ I)) = (L'.map Finset.card).map (· - I.card) := by
          rw [List.map_map]
          refine List.map_congr_left fun S hS => ?_
          simp [Finset.card_sdiff_of_subset (hsub S hS)]
        rw [List.map_map, e, h1, List.map_map]
        conv_rhs => rw [← List.map_id κ]
        refine List.map_congr_left fun a _ => ?_
        simp
      · rw [List.map_map]
        by_cases hj : j ∈ I
        · rw [hχ j hj]
          apply List.sum_eq_zero
          intro a ha
          obtain ⟨S, _, rfl⟩ := List.mem_map.1 ha
          simp [indNat, hj]
        · have e : L'.map ((fun S => indNat S j) ∘ (· \ I)) = L'.map fun S => indNat S j :=
            List.map_congr_left fun S _ => by simp [indNat, hj]
          rw [e, h2 j]
          simp [indNat, hj]
    · rw [List.map_map]
      conv_rhs => rw [← List.map_id L']
      refine List.map_congr_left fun S hS => ?_
      exact Finset.sdiff_union_of_subset (hsub S hS)

/-- **Proof of Lemma 10.1, the weights.** For `χ` vanishing on `I`, a list `κ` with `m = κ.length`
terms and `(S_1, …, S_m) ∈ Ch(χ, κ)`: `C · W_{(S_i ∪ I)} = B · W_{(S_i)}`. The sequences have
exactly `m` sets, which the counts "each once" of the note use. -/
theorem W_union_rows (χ : Fin n → ℕ) (I : Finset (Fin n)) (hχ : ∀ j ∈ I, χ j = 0)
    (κ : List ℕ) {L : List (Finset (Fin n))} (hL : L ∈ Ch χ κ) (β : Fin n → ℤ) :
    rowsC χ I β * W (L.map (· ∪ I)) β = rowsB κ.length χ I β * W L β := by
  obtain ⟨h1, h2⟩ := mem_Ch.1 hL
  have hlen : L.length = κ.length := by rw [← h1, List.length_map]
  have hχL : χ = fun j => (L.map fun S => indNat S j).sum := funext fun j => (h2 j).symm
  have hdisj := disjoint_of_mem_Ch hχ hL
  rw [← hlen, hχL]
  exact W_union_aux I β L hdisj

/-! ### Rectangles and rows -/

/-- For a family `P` with `IsMacdonaldP` and `χ = 0`, `Φ_{∅,χ} = 1` at every `X(β)`, where
`∅ = (0^k)` is the empty partition. -/
theorem Phi_rect_zero {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (k : ℕ)
    (χ : Fin n → ℕ) (hχ : ∀ j, χ j = 0) (β : Fin n → ℤ) : Phi P (rect 0 k) χ β = 1 := by
  have hbot : rect 0 k = ⊥ := by
    ext ⟨i, j⟩
    show (i, j) ∈ rect 0 k ↔ (i, j) ∈ (⊥ : YoungDiagram)
    rw [mem_iff_lt_rowLen, rowLen_rect]
    simp
  rw [hbot]
  have hsize : (⊥ : YoungDiagram).size = 0 := by simp [YoungDiagram.size]
  have hpart : partitionsOf (⊥ : YoungDiagram).size = {⊥} := by
    ext σ
    rw [hsize, Finset.mem_singleton, mem_partitionsOf]
    constructor
    · intro h
      unfold YoungDiagram.size at h
      ext c
      rw [Finset.card_eq_zero.1 h]
      simp
    · rintro rfl
      exact hsize
  have hrl : (⊥ : YoungDiagram).rowLens = [] := by
    rw [← List.length_eq_zero_iff, length_rowLens]
    by_contra h
    have := mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero h)
    simp at this
  unfold Phi
  rw [hpart, Finset.sum_singleton, hrl, Wsum_nil, if_pos hχ]
  have hbotc : eCoeff P ⊥ ⊥ = 1 := by
    have := eCoeff_transpose_self hP ⊥
    rwa [show (⊥ : YoungDiagram).transpose = ⊥ by ext c; simp] at this
  rw [hbotc, mul_one]

/-- The rows `κ_0, …, κ_{m-1}` with zeros: `κ.rowLens` followed by `m - ℓ(κ)` zeros. -/
theorem map_range_rowLen {κ : YoungDiagram} {m : ℕ} (hκ : κ.length ≤ m) :
    (List.range m).map κ.rowLen = κ.rowLens ++ List.replicate (m - κ.length) 0 := by
  have e : m = κ.length + (m - κ.length) := by omega
  conv_lhs => rw [e, List.range_add, List.map_append]
  congr 1
  rw [List.map_map, List.eq_replicate_iff]
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 ha
  exact rowLen_eq_zero_of_length_le (by simp only [Function.comp]; omega)

/-- The rows of `κ + (p^m)`, `p ≥ 1`. -/
theorem rowLens_addRect (κ : YoungDiagram) {m p : ℕ} (hp : 1 ≤ p) :
    (addRect κ m p).rowLens = ((List.range m).map κ.rowLen).map (· + p) := by
  have hrow : ∀ i < m, (addRect κ m p).rowLen i = κ.rowLen i + p := fun i hi =>
    rowLen_ofAntitone _ _ ⟨i, hi⟩
  have hl : (addRect κ m p).length ≤ m := length_ofAntitone_le _ _
  have hcol : (addRect κ m p).colLen 0 = m := by
    have h1 : ∀ i, (i, 0) ∈ addRect κ m p ↔ i < m := by
      intro i
      rw [mem_iff_lt_rowLen]
      constructor
      · intro h
        by_contra hi
        rw [rowLen_eq_zero_of_length_le (hl.trans (not_lt.1 hi))] at h
        omega
      · intro hi
        rw [hrow i hi]
        omega
    have a1 := h1 ((addRect κ m p).colLen 0)
    have a2 := h1 m
    rw [mem_iff_lt_colLen] at a1 a2
    simp only [lt_self_iff_false, false_iff, iff_false, not_lt] at a1 a2
    omega
  rw [YoungDiagram.rowLens, hcol, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp only [Function.comp]
  exact hrow i hi

/-- Under `InD M`, rows of `β` decrease by at least `M` from a row to any later row. -/
theorem inD_sub_ge {M : ℕ} {β : Fin n → ℤ} (hβ : InD M β) {j k : Fin n} (hjk : j < k) :
    (M : ℤ) ≤ β j - β k := by
  have hanti : Antitone β := antitone_of_succ_le β fun a b hab => by
    have := hβ.1 a b hab
    omega
  have hk : 0 < (k : ℕ) := by
    have : (j : ℕ) < k := hjk
    omega
  set k' : Fin n := ⟨(k : ℕ) - 1, by omega⟩ with hk'
  have h1 := hβ.1 k' k (by simp only [hk']; omega)
  have h2 := hanti (show j ≤ k' from by
    show (j : ℕ) ≤ (k : ℕ) - 1
    have : (j : ℕ) < k := hjk
    omega)
  omega

/-- `d((m^h); κ) ≠ 0` implies `ℓ(κ) ≤ m`, by (M1). -/
theorem eCoeff_rect_length_le {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {m h : ℕ} {κ : YoungDiagram} (hκs : κ.size = (rect m h).size)
    (hd : eCoeff P (rect m h) κ ≠ 0) : κ.length ≤ m := by
  have hdom : κ.transpose.DomLE (rect m h) := by
    by_contra hnd
    exact hd (eCoeff_eq_zero_of_not_domLE hP hκs hnd)
  have := hdom.2 1
  simp only [Finset.sum_range_one] at this
  rw [rowLen_transpose] at this
  unfold YoungDiagram.length
  refine this.trans ?_
  rw [rowLen_rect]
  split_ifs <;> omega

theorem rowLen_zero_mem_rowLens {κ : YoungDiagram} (h : 0 < κ.rowLen 0) :
    κ.rowLen 0 ∈ κ.rowLens := by
  rw [YoungDiagram.rowLens]
  refine List.mem_map.2 ⟨0, List.mem_range.2 ?_, rfl⟩
  rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  exact h

/-- `|(m^h)| = m h`. -/
theorem size_rect (m h : ℕ) : (rect m h).size = m * h := by
  rw [size_eq_sum_fin (n := h) (show (rect m h).length ≤ h from length_ofAntitone_le _ _)]
  simp [rowLen_rect, Finset.sum_const, Finset.card_univ, mul_comm]

/-- **Lemma 10.1 (common rows), identity for `Φ`.** Let `𝒴` be `m` nonempty columns with `h`
elements each, subsets of a set `U` with `h + 1` elements, with content `χ`, and let `I` be
disjoint from `U` with `p ≥ 1` elements. Then `C · Φ_{(m^{h+p}),χ^+} = B · Φ_{(m^h),χ}`. The note
also assumes that `𝒴` satisfies the column condition. From (M1), Lemma 9.1 (second statement),
`Ch_union_rows`, `W_union_rows` and `Wsum_append_zeros`. -/
theorem commonRows_Phi (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (Y : MWTab) {m h : ℕ} (U I : Finset (Fin n))
    (hne : ∀ C ∈ Y.cols, C.Nonempty) (hU : U.card = h + 1) (hI : 1 ≤ I.card)
    (hUI : Disjoint U I) (hcols : ∀ C ∈ Y.cols, C ⊆ liftRows U ∧ C.card = h)
    (hm : Y.cols.length = m) (β : Fin n → ℤ) :
    rowsC (Y.chiVec n) I β *
        Phi P (rect m (h + I.card)) ((Y.addRows (liftRows I)).chiVec n) β =
      rowsB m (Y.chiVec n) I β * Phi P (rect m h) (Y.chiVec n) β := by
  classical
  set p := I.card with hp
  set χ := Y.chiVec n with hχdef
  set χp := (Y.addRows (liftRows I)).chiVec n with hχpdef
  have hχI : ∀ j ∈ I, χ j = 0 := by
    intro j hj
    show Y.chi j = 0
    unfold MWTab.chi
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro C hC hjC
    exact Finset.disjoint_left.1 (disjoint_liftRows hUI (hcols C hC).1) (of_decide_eq_true hjC)
      (val_mem_liftRows.2 hj)
  have hχp : ∀ j, χp j = χ j + m * indNat I j := fun j =>
    commonRows_chi Y U I hUI (fun C hC => (hcols C hC).1) hm j
  have hχU : ∀ j, χ j ≠ 0 → j ∈ U := by
    intro j hj
    have hpos : 0 < Y.chi j := Nat.pos_of_ne_zero hj
    unfold MWTab.chi at hpos
    obtain ⟨C, hC'⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter, decide_eq_true_eq] at hC'
    exact val_mem_liftRows.1 ((hcols C hC'.1).1 hC'.2)
  have hsupp : (Finset.univ.filter fun j => χ j ≠ 0).card ≤ h + 1 := by
    rw [← hU]
    exact Finset.card_le_card fun j hj => hχU j (Finset.mem_filter.1 hj).2
  by_cases hm0 : m = 0
  · have hnil : Y.cols = [] := List.length_eq_zero_iff.1 (hm.trans hm0)
    have hχ0 : ∀ j, χ j = 0 := fun j => by
      show Y.chi j = 0
      simp [MWTab.chi, hnil]
    have hχp0 : ∀ j, χp j = 0 := fun j => by rw [hχp, hχ0, hm0]; simp
    subst hm0
    rw [Phi_rect_zero hP _ _ hχp0, Phi_rect_zero hP _ _ hχ0]
    simp [rowsC, rowsB, hχ0]
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
  have hh1 : 1 ≤ h := by
    obtain ⟨C, hC'⟩ := List.exists_mem_of_length_pos (show 0 < Y.cols.length by omega)
    have := (hne C hC').card_pos
    rw [(hcols C hC').2] at this
    omega
  set K := (partitionsOf (m * h)).filter (fun κ => κ.length ≤ m ∧ κ.rowLen 0 ≤ h + 1) with hK
  have hKmem : ∀ κ, κ ∈ K ↔ κ.size = m * h ∧ κ.length ≤ m ∧ κ.rowLen 0 ≤ h + 1 := by
    intro κ
    rw [hK, Finset.mem_filter, mem_partitionsOf]
  -- the right side, over `K`
  have hRHS : Phi P (rect m h) χ β = ∑ κ ∈ K, eCoeff P (rect m h) κ * Wsum χ κ.rowLens β := by
    unfold Phi
    rw [size_rect]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun κ hκ hκK => ?_).symm
    rw [mem_partitionsOf] at hκ
    by_cases hl : κ.length ≤ m
    · have h0 : h + 1 < κ.rowLen 0 := by
        by_contra hle
        exact hκK ((hKmem κ).2 ⟨hκ, hl, not_lt.1 hle⟩)
      unfold Wsum
      rw [Ch_eq_empty_of_mem_gt χ κ.rowLens (κ.rowLen 0) (rowLen_zero_mem_rowLens (by omega))
        (by omega), Finset.sum_empty, mul_zero]
    · by_contra hne'
      exact hl (eCoeff_rect_length_le hP (by rw [hκ, size_rect]) (left_ne_zero_of_mul hne'))
  -- the left side, over `K`
  have hinj : Set.InjOn (fun κ => addRect κ m p) K := by
    intro κ₁ h₁ κ₂ h₂ heq
    obtain ⟨_, hl₁, _⟩ := (hKmem κ₁).1 h₁
    obtain ⟨_, hl₂, _⟩ := (hKmem κ₂).1 h₂
    refine ext_of_rowLen_lt (n := m) hl₁ hl₂ fun i hi => ?_
    have := congrArg (fun σ : YoungDiagram => σ.rowLen i) heq
    simp only at this
    rw [show (addRect κ₁ m p).rowLen i = κ₁.rowLen i + p from rowLen_ofAntitone _ _ ⟨i, hi⟩,
      show (addRect κ₂ m p).rowLen i = κ₂.rowLen i + p from rowLen_ofAntitone _ _ ⟨i, hi⟩]
      at this
    omega
  have hLHS : Phi P (rect m (h + p)) χp β = ∑ κ ∈ K,
      eCoeff P (rect m (h + p)) (addRect κ m p) * Wsum χp (addRect κ m p).rowLens β := by
    unfold Phi
    rw [size_rect, ← Finset.sum_image (f := fun κ => eCoeff P (rect m (h + p)) κ *
      Wsum χp κ.rowLens β) hinj]
    refine (Finset.sum_subset ?_ fun κp hκp hnot => ?_).symm
    · intro κp hκp
      obtain ⟨κ, hκK, rfl⟩ := Finset.mem_image.1 hκp
      obtain ⟨h1, h2, _⟩ := (hKmem κ).1 hκK
      rw [mem_partitionsOf, size_eq_sum_range _ (show (addRect κ m p).length ≤ m from
          length_ofAntitone_le _ _),
        Finset.sum_congr rfl fun i hi =>
          (show (addRect κ m p).rowLen i = κ.rowLen i + p from
            rowLen_ofAntitone _ _ ⟨i, Finset.mem_range.1 hi⟩),
        Finset.sum_add_distrib, ← size_eq_sum_range κ h2, h1, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      ring
    · rw [mem_partitionsOf] at hκp
      by_contra hne'
      obtain ⟨hd, hW⟩ := mul_ne_zero_iff.1 hne'
      have hl := eCoeff_rect_length_le hP (by rw [hκp, size_rect]) hd
      obtain ⟨L, hL⟩ : (Ch χp κp.rowLens).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hW
        unfold Wsum
        rw [h0, Finset.sum_empty]
      obtain ⟨h1, h2⟩ := mem_Ch.1 hL
      have hLlen : L.length = κp.length := by
        rw [← List.length_map (as := L) Finset.card, h1, length_rowLens]
        rfl
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < I.card by omega)
      have hχpx : χp x = m := by rw [hχp, hχI x hx]; simp [indNat, hx]
      have hle1 := sum_indNat_le_length L x
      rw [h2 x, hχpx] at hle1
      have hLm : L.length = m := by omega
      -- every set of the chain contains `I`
      have hIS : ∀ S ∈ L, I ⊆ S := by
        intro S hS y hy
        have hχpy : χp y = m := by rw [hχp, hχI y hy]; simp [indNat, hy]
        have hall := all_one_of_sum_eq_length (L.map fun T => indNat T y)
          (fun a ha => by
            obtain ⟨T, _, rfl⟩ := List.mem_map.1 ha
            unfold indNat; split_ifs <;> simp)
          (by rw [List.length_map, h2 y, hχpy, hLm])
        have := hall (indNat S y) (List.mem_map.2 ⟨S, hS, rfl⟩)
        by_contra hyS
        simp [indNat, hyS] at this
      -- every set of the chain lies in `U ∪ I`
      have hSU : ∀ S ∈ L, S ⊆ U ∪ I := by
        intro S hS y hy
        have h3 : indNat S y ≤ (L.map fun T => indNat T y).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨S, hS, rfl⟩)
        rw [h2 y, hχp] at h3
        simp only [indNat, hy, if_true] at h3
        by_cases hyI : y ∈ I
        · exact Finset.mem_union_right _ hyI
        · simp only [hyI, if_false, mul_zero, add_zero] at h3
          exact Finset.mem_union_left _ (hχU y (by omega))
      have hbounds : ∀ r ∈ κp.rowLens, p ≤ r ∧ r ≤ h + 1 + p := by
        intro r hr
        rw [← h1] at hr
        obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hr
        refine ⟨Finset.card_le_card (hIS S hS), ?_⟩
        have := Finset.card_le_card (hSU S hS)
        rw [Finset.card_union_of_disjoint hUI, hU] at this
        exact this
      have hrowp : ∀ i < m, p ≤ κp.rowLen i := by
        intro i hi
        refine (hbounds _ (List.mem_map.2 ⟨i, List.mem_range.2 ?_, rfl⟩)).1
        have : κp.length = m := by omega
        unfold YoungDiagram.length at this
        omega
      have hrow0 : κp.rowLen 0 ≤ h + 1 + p := by
        by_cases h0 : κp.rowLen 0 = 0
        · omega
        · exact (hbounds _ (rowLen_zero_mem_rowLens (Nat.pos_of_ne_zero h0))).2
      set κ := ofAntitone (fun i : Fin m => κp.rowLen i - p) (fun i j hij => by
        have := κp.rowLen_anti i j hij
        show κp.rowLen j - p ≤ κp.rowLen i - p
        omega) with hκdef
      have hκrow : ∀ i < m, κ.rowLen i = κp.rowLen i - p := fun i hi =>
        rowLen_ofAntitone _ _ ⟨i, hi⟩
      have hκl : κ.length ≤ m := length_ofAntitone_le _ _
      have hκs : κ.size = m * h := by
        have e1 := size_eq_sum_range κp hl
        have e2 := size_eq_sum_range κ hκl
        have e3 : ∑ i ∈ Finset.range m, κ.rowLen i + m * p =
            ∑ i ∈ Finset.range m, κp.rowLen i := by
          rw [show m * p = ∑ _i ∈ Finset.range m, p by simp, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [hκrow i hi]
          have := hrowp i hi
          omega
        rw [hκp] at e1
        have e4 : m * (h + p) = m * h + m * p := by ring
        omega
      have hκ0 : κ.rowLen 0 ≤ h + 1 := by
        rw [hκrow 0 hm1]
        omega
      apply hnot
      refine Finset.mem_image.2 ⟨κ, (hKmem κ).2 ⟨hκs, hκl, hκ0⟩, ?_⟩
      refine ext_of_rowLen_lt (n := m) (length_ofAntitone_le _ _) hl fun i hi => ?_
      rw [show (addRect κ m p).rowLen i = κ.rowLen i + p from rowLen_ofAntitone _ _ ⟨i, hi⟩,
        hκrow i hi]
      have := hrowp i hi
      omega
  -- termwise
  rw [hLHS, hRHS, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ hκK => ?_
  obtain ⟨hκs, hκl, hκ0⟩ := (hKmem κ).1 hκK
  rw [eCoeff_rect_add hE hP hm1 hh1 κ hκl hκs hκ0 p, mul_left_comm, mul_left_comm _ (eCoeff _ _ _)]
  congr 1
  set κpad := (List.range m).map κ.rowLen with hκpad
  have hlen : κpad.length = m := by simp [hκpad]
  have hχp' : χp = fun j => χ j + κpad.length * indNat I j := funext fun j => by
    rw [hχp, hlen]
  obtain ⟨himg, hinj'⟩ := Ch_union_rows χ I hχI κpad
  have hWp : Wsum χp (addRect κ m p).rowLens β =
      ∑ L ∈ Ch χ κpad, W (L.map (· ∪ I)) β := by
    unfold Wsum
    rw [rowLens_addRect κ hI, ← hκpad, hχp', ← himg, Finset.sum_image hinj']
  rw [hWp, Finset.mul_sum, show Wsum χ κ.rowLens β = Wsum χ κpad β by
    rw [hκpad, map_range_rowLen hκl, Wsum_append_zeros], Wsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  rw [W_union_rows χ I hχI κpad hL β, hlen]

/-! ### The numbers `N` of `𝒴^+` -/

theorem N_addRows_of_mem_left (Y : MWTab) {I : Finset (Fin n)} {j : Fin n} (k : Fin n)
    (hj : j ∈ I) : (Y.addRows (liftRows I)).N j k = 0 := by
  unfold MWTab.N MWTab.addRows
  simp only
  rw [List.filter_map, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro C _
  simp [val_mem_liftRows.2 hj]

theorem N_addRows_of_not_mem (Y : MWTab) {I : Finset (Fin n)} {j k : Fin n} (hj : j ∉ I)
    (hk : k ∉ I) : (Y.addRows (liftRows I)).N j k = Y.N j k := by
  unfold MWTab.N MWTab.addRows
  simp only
  rw [List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr fun C _ => ?_
  simp [val_mem_liftRows, hj, hk]

theorem N_addRows_of_mem_right (Y : MWTab) {I : Finset (Fin n)} {j k : Fin n} (hj : j ∉ I)
    (hk : k ∈ I) : (Y.addRows (liftRows I)).N j k = Y.cols.length - Y.chi j := by
  unfold MWTab.N MWTab.addRows MWTab.chi
  simp only
  rw [List.filter_map, List.length_map]
  have e : Y.cols.filter ((fun C => decide ((k : ℕ) ∈ C ∧ (j : ℕ) ∉ C)) ∘ (· ∪ liftRows I)) =
      Y.cols.filter fun C => !decide ((j : ℕ) ∈ C) := by
    refine List.filter_congr fun C _ => ?_
    simp [val_mem_liftRows, hj, hk]
  rw [e, List.length_eq_length_filter_add (fun C => decide ((j : ℕ) ∈ C)) (l := Y.cols)]
  exact (Nat.add_sub_cancel_left ..).symm

theorem N_of_mem_right (Y : MWTab) {I : Finset (Fin n)}
    (hd : ∀ C ∈ Y.cols, Disjoint C (liftRows I)) (j : Fin n) {k : Fin n} (hk : k ∈ I) :
    Y.N j k = 0 := by
  unfold MWTab.N
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro C hC
  simp only [decide_eq_true_eq, not_and, not_not]
  intro hkC
  exact absurd (val_mem_liftRows.2 hk) (Finset.disjoint_left.1 (hd C hC) hkC)

theorem N_of_mem_left (Y : MWTab) {I : Finset (Fin n)}
    (hd : ∀ C ∈ Y.cols, Disjoint C (liftRows I)) {j : Fin n} (k : Fin n) (hj : j ∈ I) :
    Y.N j k = Y.chi k := by
  unfold MWTab.N MWTab.chi
  congr 1
  refine List.filter_congr fun C hC => ?_
  have : (j : ℕ) ∉ C := fun h => Finset.disjoint_left.1 (hd C hC) h (val_mem_liftRows.2 hj)
  simp [this]

/-- **Lemma 10.1 (common rows), identity for `R`.** For `m` columns with `h` elements each,
subsets of `U`, and `I` disjoint from `U`: `C · R_{𝒴^+} = B · R_𝒴`. The note also assumes that the
columns are nonempty (Sections 7 to 12), and in Lemma 10.1 that `U` has `h + 1` elements, that `I`
has at least one element and that `𝒴` satisfies the column condition. -/
theorem commonRows_R (Y : MWTab) {m h : ℕ} (U I : Finset (Fin n))
    (hUI : Disjoint U I) (hcols : ∀ C ∈ Y.cols, C ⊆ liftRows U ∧ C.card = h)
    (hm : Y.cols.length = m) (β : Fin n → ℤ) :
    rowsC (Y.chiVec n) I β * (Y.addRows (liftRows I)).R n β =
      rowsB m (Y.chiVec n) I β * Y.R n β := by
  have hd : ∀ C ∈ Y.cols, Disjoint C (liftRows I) := fun C hC =>
    disjoint_liftRows hUI (hcols C hC).1
  unfold MWTab.R
  have hpsi : (Y.addRows (liftRows I)).psiBlocks macB = Y.psiBlocks macB :=
    psiBlocks_map Y macB (h := h) (h' := h + I.card) (fun C hC => (hcols C hC).2)
      (fun C hC => by rw [Finset.card_union_of_disjoint (hd C hC), (hcols C hC).2, card_liftRows])
      (fun x hx y hy hxy => by
        rw [← Finset.union_sdiff_cancel_right (hd x hx), hxy,
          Finset.union_sdiff_cancel_right (hd y hy)])
  rw [hpsi, mul_left_comm, mul_left_comm (rowsB _ _ _ _)]
  congr 1
  unfold rowsC rowsB
  rw [prod_mem_filter_eq_swap I, prod_mem_filter_eq I]
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hjk : j < k
  swap
  · simp [hjk]
  by_cases hjI : j ∈ I <;> by_cases hkI : k ∈ I
  · simp [hjk, hjI, hkI, N_addRows_of_mem_left Y k hjI, N_of_mem_right Y hd j hkI]
  · simp [hjk, hjI, hkI, N_addRows_of_mem_left Y k hjI, N_of_mem_left Y hd k hjI,
      N_of_mem_right Y hd k hjI, chiVec]
  · simp [hjk, hjI, hkI, N_addRows_of_mem_right Y hjI hkI, N_addRows_of_mem_left Y j hkI,
      N_of_mem_right Y hd j hkI, chiVec, hm]
  · simp [hjk, hjI, hkI, N_addRows_of_not_mem Y hjI hkI, N_addRows_of_not_mem Y hkI hjI]

/-! ## §11: rectangles -/

/-- A set of natural numbers less than `n` is `liftRows U` for a set `U` of rows. -/
theorem exists_liftRows_eq {T : Finset ℕ} (hT : ∀ x ∈ T, x < n) :
    ∃ U : Finset (Fin n), liftRows U = T := by
  refine ⟨Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ T, ?_⟩
  ext x
  rw [mem_liftRows]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro hx
    exact ⟨⟨x, hT x hx⟩, by simpa using hx, rfl⟩

/-- **The case split of Proposition 11.1.** For columns with `h < n` elements each, subsets of
`[n]`, with the column condition: either all columns lie in a set `U ⊆ [n]` with `h + 1`
elements (case (b)), or all columns contain a common set `K` with `h - 1` elements (case (c), by
Proposition 2.7). The note also assumes, in Sections 7 to 12, that the columns are nonempty. -/
theorem rect_cases (Y : MWTab) {h : ℕ} (hY : Y.EntriesLT n)
    (hC : Y.ColCond) (hcard : ∀ C ∈ Y.cols, C.card = h) (hhn : h < n) :
    (∃ U : Finset (Fin n), U.card = h + 1 ∧ ∀ C ∈ Y.cols, C ⊆ liftRows U) ∨
      (∃ K : Finset ℕ, K.card = h - 1 ∧ ∀ C ∈ Y.cols, K ⊆ C) := by
  set S := Y.cols.toFinset with hSdef
  have hcardS : ∀ A ∈ S, A.card = h := fun A hA => hcard A (List.mem_toFinset.1 hA)
  have hsupn : ∀ x ∈ S.sup id, x < n := by
    intro x hx
    obtain ⟨C, hCS, hxC⟩ := Finset.mem_sup.1 hx
    exact hY C (List.mem_toFinset.1 hCS) x hxC
  have hsupC : ∀ C ∈ Y.cols, C ⊆ S.sup id := fun C hC' =>
    Finset.le_sup (f := id) (List.mem_toFinset.2 hC')
  by_cases hS : 2 ≤ S.card
  · have hdiffS : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ B).card = 1 := by
      intro A hA B hB hAB
      rcases hC A (List.mem_toFinset.1 hA) B (List.mem_toFinset.1 hB) with h1 | h1 | ⟨_, h1⟩
      · exact absurd (Finset.eq_of_subset_of_card_le h1 (by rw [hcardS A hA, hcardS B hB])) hAB
      · exact absurd (Finset.eq_of_subset_of_card_le h1 (by rw [hcardS A hA, hcardS B hB])).symm
          hAB
      · exact h1
    rcases matveev_wei_2301_06500v1_prop_1_6_card_inter_or_card_union S hS hcardS hdiffS with hK | hU
    · right
      refine ⟨_, hK, fun C hC' x hx => ?_⟩
      exact (Finset.mem_filter.1 hx).2 C (List.mem_toFinset.2 hC')
    · left
      obtain ⟨U, hU'⟩ := exists_liftRows_eq hsupn
      refine ⟨U, ?_, fun C hC' => ?_⟩
      · rw [← card_liftRows, hU', hU]
      · rw [hU']
        exact hsupC C hC'
  · -- at most one distinct column: enlarge the union of the columns to `h + 1` rows
    left
    push_neg at hS
    have hsub_card : (S.sup id).card ≤ h := by
      rcases S.eq_empty_or_nonempty with hS0 | ⟨C₀, hC₀⟩
      · rw [hS0]
        simp
      · have hsub : S.sup id ⊆ C₀ := Finset.sup_le (f := id) fun C hC => by
          rw [Finset.card_le_one.1 (by omega) C hC C₀ hC₀]; exact Finset.Subset.refl _
        exact (Finset.card_le_card hsub).trans (hcardS C₀ hC₀).le
    have hrange : S.sup id ⊆ Finset.range n := fun x hx => Finset.mem_range.2 (hsupn x hx)
    obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq (n := h + 1) hrange (by omega)
      (by rw [Finset.card_range]; omega)
    obtain ⟨U, hU'⟩ := exists_liftRows_eq (T := T) fun x hx => Finset.mem_range.1 (hT2 hx)
    refine ⟨U, ?_, fun C hC' => ?_⟩
    · rw [← card_liftRows, hU', hT3]
    · rw [hU']
      exact (hsupC C hC').trans hT1

/-! ### The cases of Proposition 11.1 -/

/-- The transpose of the rectangle `(m^h)` is `(h^m)`. -/
theorem transpose_rect (m h : ℕ) : (rect m h).transpose = rect h m := by
  ext ⟨i, j⟩
  show (i, j) ∈ (rect m h).transpose ↔ (i, j) ∈ rect h m
  rw [mem_transpose]
  show (j, i) ∈ rect m h ↔ (i, j) ∈ rect h m
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_rect, rowLen_rect]
  split_ifs <;> omega

/-- `d((m^h); κ) ≠ 0` only for `κ = (h^m)` and for `κ_0 > h`. -/
theorem eCoeff_rect_ne_zero {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {m h : ℕ} {κ : YoungDiagram} (hκs : κ.size = (rect m h).size)
    (hd : eCoeff P (rect m h) κ ≠ 0) : κ = rect h m ∨ h < κ.rowLen 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hne, hle⟩ := hcon
  apply hne
  have hdom : κ.transpose.DomLE (rect m h) := by
    by_contra hnd
    exact hd (eCoeff_eq_zero_of_not_domLE hP hκs hnd)
  have hl : κ.transpose.length ≤ h := by
    unfold YoungDiagram.length
    rw [colLen_transpose]
    exact hle
  have h0 : κ.transpose.rowLen 0 ≤ m := by
    have := hdom.2 1
    simp only [Finset.sum_range_one, rowLen_rect] at this
    split_ifs at this <;> omega
  have hsum : ∑ i ∈ Finset.range h, κ.transpose.rowLen i = ∑ _i ∈ Finset.range h, m := by
    rw [← size_eq_sum_range _ hl, size_transpose, hκs, size_rect, Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_comm]
  have hrows := (Finset.sum_eq_sum_iff_of_le fun i _ =>
    (κ.transpose.rowLen_anti 0 i (Nat.zero_le _)).trans h0).1 hsum
  have hκt : κ.transpose = rect m h := by
    refine ext_of_rowLen_lt (n := h) hl (length_ofAntitone_le _ _) fun i hi => ?_
    rw [hrows i (Finset.mem_range.2 hi), rowLen_rect, if_pos hi]
  rw [← transpose_transpose κ, hκt, transpose_rect]

theorem PsiSet_univ (β : Fin n → ℤ) : PsiSet Finset.univ β = 1 := by
  unfold PsiSet
  refine Finset.prod_eq_one fun k _ => ?_
  rw [show Finset.univ.filter (fun j => j < k ∧ j ∉ (Finset.univ : Finset (Fin n))) = ∅ by
    ext j; simp, Finset.prod_empty]

theorem W_replicate_univ (m : ℕ) : ∀ β : Fin n → ℤ,
    W (List.replicate m (Finset.univ : Finset (Fin n))) β = 1 := by
  induction m with
  | zero => intro β; rfl
  | succ m ih =>
    intro β
    rw [List.replicate_succ, W, PsiSet_univ, ih, one_mul]

/-- `W_{χ,(n^m)} = 1` if `χ = (m, …, m)` and `0` otherwise, in `n` variables. -/
theorem Wsum_replicate_univ (χ : Fin n → ℕ) (m : ℕ) (β : Fin n → ℤ) :
    Wsum χ (List.replicate m n) β = if ∀ j, χ j = m then 1 else 0 := by
  classical
  have hCh : Ch χ (List.replicate m n) ⊆ {List.replicate m Finset.univ} := by
    intro L hL
    obtain ⟨h1, _⟩ := mem_Ch.1 hL
    rw [Finset.mem_singleton, List.eq_replicate_iff]
    have hlen : L.length = m := by
      rw [← List.length_map (as := L) Finset.card, h1, List.length_replicate]
    refine ⟨hlen, fun S hS => ?_⟩
    have hcard : S.card = n := by
      have : S.card ∈ List.replicate m n := by rw [← h1]; exact List.mem_map.2 ⟨S, hS, rfl⟩
      exact List.eq_of_mem_replicate this
    exact Finset.eq_univ_of_card S (by rw [hcard, Fintype.card_fin])
  unfold Wsum
  split_ifs with hχ
  · have hmem : List.replicate m Finset.univ ∈ Ch χ (List.replicate m n) := by
      rw [mem_Ch]
      refine ⟨by simp, fun j => ?_⟩
      simp [indNat, hχ j]
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hmem, fun L hL => Finset.mem_singleton.1 (hCh hL)⟩,
      Finset.sum_singleton, W_replicate_univ]
  · refine Finset.sum_eq_zero fun L hL => ?_
    exfalso
    apply hχ
    intro j
    have hL' := Finset.mem_singleton.1 (hCh hL)
    obtain ⟨_, h2⟩ := mem_Ch.1 hL
    rw [← h2 j, hL']
    simp [indNat]

theorem rowLens_rect {N m : ℕ} (hN : 1 ≤ N) : (rect N m).rowLens = List.replicate m N := by
  have hcol : (rect N m).colLen 0 = m := by
    have h1 : ∀ i, (i, 0) ∈ rect N m ↔ i < m := by
      intro i
      rw [mem_iff_lt_rowLen, rowLen_rect]
      split_ifs <;> omega
    have a1 := h1 ((rect N m).colLen 0)
    have a2 := h1 m
    rw [mem_iff_lt_colLen] at a1 a2
    simp only [lt_self_iff_false, false_iff, iff_false, not_lt] at a1 a2
    omega
  rw [YoungDiagram.rowLens, hcol, List.eq_replicate_iff]
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [rowLen_rect, if_pos (List.mem_range.1 hi)]

/-- `G^{(e,0)}_{jk} ≠ 0` at `X(β)` when `β_j - β_k > e`. -/
theorem Gfac_ne_zero {e : ℤ} {j k : Fin n} {β : Fin n → ℤ} (h : e < β j - β k) :
    Gfac e 0 j k β ≠ 0 := by
  unfold Gfac
  refine mul_ne_zero (macB_ne_zero (Or.inl (by omega))) (inv_ne_zero
    (macB_ne_zero (Or.inl (by omega))))

/-- The factor `B` of Lemma 10.1 does not vanish on `D_{m+1}`. -/
theorem rowsB_ne_zero {m : ℕ} {χ : Fin n → ℕ} {I : Finset (Fin n)} {β : Fin n → ℤ}
    (hβ : InD (m + 1) β) : rowsB m χ I β ≠ 0 := by
  unfold rowsB
  refine Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    Finset.prod_ne_zero_iff.2 fun e hem => Gfac_ne_zero ?_
  rw [Finset.mem_filter] at hj
  rw [Finset.mem_range] at hem
  have := inD_sub_ge hβ hj.2.1
  push_cast at this
  omega

theorem entriesLT_compl (Y : MWTab) : (Y.compl n).EntriesLT n := by
  intro C' hC' x hx
  obtain ⟨C, _, rfl⟩ := List.mem_map.1 hC'
  exact (mem_complCol.1 hx).1

/-- **Proposition 11.1 (b), `U = [n]`.** For `m` columns with `h` elements each, `0 < h`,
`h + 1 = n` and entries less than `n`: `Φ_{(m^h),χ}(X(β)) = R_𝒴(X(β))` for every `β`. The
columns of `𝒴^c` have one element, and Lemma 8.1 for `𝒴^c` with Lemma 9.2 gives the identity.
The note also assumes the column condition, a hypothesis of Theorem 7.3. -/
theorem Phi_eq_R_rect_top (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) {m h : ℕ} (hY : Y.EntriesLT n)
    (hcard : ∀ C ∈ Y.cols, C.card = h) (hm : Y.cols.length = m) (hh : 0 < h) (hhn : h + 1 = n)
    (β : Fin n → ℤ) :
    Phi P (rect m h) (Y.chiVec n) β = Y.R n β := by
  have hc1 : ∀ C ∈ (Y.compl n).cols, C.card = 1 := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
    rw [card_complCol (hY C hC), hcard C hC]
    omega
  rw [complement_Phi hV hE hP Y hY hcard hm hh (by omega) β,
    complement_R Y hY hcard β]
  exact Phi_eq_R_oneRow hV hH hP1 hP (Y.compl n) (entriesLT_compl Y) hc1 _
    (complement_shape Y hY hcard hm) (iotaVec β)

/-- **Proposition 11.1 (b).** For `m` columns with `h` elements each, `0 < h < n`, entries less
than `n`, all contained in a set `U` of `h + 1` rows: `Φ_{(m^h),χ}(X(β)) = R_𝒴(X(β))` for every
`β`. For `U = [n]` this is `Phi_eq_R_rect_top`; otherwise it follows from `Phi_eq_R_rect_top` for
`𝒴^+` with `I = [n] ∖ U`, Lemma 10.1 and Lemma 6.1 on `D_{m+1}`, where the factor `B` does not
vanish. The note also assumes the column condition, a hypothesis of Theorem 7.3. -/
theorem Phi_eq_R_rect_sub (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) {m h : ℕ} (hY : Y.EntriesLT n)
    (hcard : ∀ C ∈ Y.cols, C.card = h) (hm : Y.cols.length = m) (hh : 0 < h) (hhn : h < n)
    (U : Finset (Fin n)) (hU : U.card = h + 1) (hcolsU : ∀ C ∈ Y.cols, C ⊆ liftRows U)
    (β : Fin n → ℤ) :
    Phi P (rect m h) (Y.chiVec n) β = Y.R n β := by
  classical
  by_cases htop : h + 1 = n
  · exact Phi_eq_R_rect_top hV hH hP1 hE hP Y hY hcard hm hh htop β
  set I := Finset.univ \ U with hIdef
  have hUI : Disjoint U I := Finset.disjoint_sdiff
  have hIcard : I.card = n - (h + 1) := by
    rw [hIdef, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
  have hI1 : 1 ≤ I.card := by omega
  have hcols : ∀ C ∈ Y.cols, C ⊆ liftRows U ∧ C.card = h := fun C hC' =>
    ⟨hcolsU C hC', hcard C hC'⟩
  have hne : ∀ C ∈ Y.cols, C.Nonempty := fun C hC' =>
    Finset.card_pos.1 (by rw [hcard C hC']; exact hh)
  -- `𝒴^+` has columns with `n - 1` elements
  set Yp := Y.addRows (liftRows I) with hYp
  have hYpY : Yp.EntriesLT n := by
    intro C' hC' x hx
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
    rcases Finset.mem_union.1 hx with h1 | h1
    · exact hY C hC x h1
    · obtain ⟨i, _, rfl⟩ := mem_liftRows.1 h1
      exact i.isLt
  have hYpcard : ∀ C ∈ Yp.cols, C.card = h + I.card := by
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
    rw [Finset.card_union_of_disjoint (disjoint_liftRows hUI (hcolsU C hC)), hcard C hC,
      card_liftRows]
  have hYpm : Yp.cols.length = m := by simp [hYp, MWTab.addRows, hm]
  have hYp_eq : ∀ β', Phi P (rect m (h + I.card)) (Yp.chiVec n) β' = Yp.R n β' := fun β' =>
    Phi_eq_R_rect_top hV hH hP1 hE hP Yp hYpY hYpcard hYpm (by omega) (by omega) β'
  have hmul : ∀ β', rowsB m (Y.chiVec n) I β' *
      (Phi P (rect m h) (Y.chiVec n) β' - Y.R n β') = 0 := by
    intro β'
    rw [mul_sub, ← commonRows_Phi hE hP Y U I hne hU hI1 hUI hcols hm β',
      ← commonRows_R Y U I hUI hcols hm β', hYp_eq β', sub_self]
  have hF := (isDensityFn_Phi P (rect m h) (Y.chiVec n)).add
    ((IsDensityFn.const (-1)).mul (isDensityFn_R (n := n) Y))
  have key := hF.eq_zero_of_eq_zero_on_D (m + 1) (fun β' hβ' => by
    have h1 := hmul β'
    rw [mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (rowsB_ne_zero hβ')
    · show Phi P (rect m h) (Y.chiVec n) β' + -1 * Y.R n β' = 0
      linear_combination h1) β
  linear_combination key

/-- **Proposition 11.1 (a).** For `n ≥ 1` and `m` columns with `n` elements each and entries less
than `n` (so every column is `[n]`): `Φ_{(m^n),χ}(X(β)) = R_𝒴(X(β))` for every `β`. The proof
shows that both sides are `1`. -/
theorem Phi_eq_R_rect_full {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) {m : ℕ} (hY : Y.EntriesLT n) (hcard : ∀ C ∈ Y.cols, C.card = n)
    (hm : Y.cols.length = m) (hn : 1 ≤ n) (β : Fin n → ℤ) :
    Phi P (rect m n) (Y.chiVec n) β = Y.R n β := by
  classical
  have hfull : ∀ C ∈ Y.cols, C = Finset.range n := fun C hC =>
    Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_range.2 (hY C hC x hx))
      (by rw [Finset.card_range, hcard C hC])
  have hχ : ∀ j : Fin n, Y.chiVec n j = m := by
    intro j
    show Y.chi j = m
    unfold MWTab.chi
    rw [List.filter_eq_self.2, hm]
    intro C hC
    rw [hfull C hC]
    simp
  -- `Φ = 1`
  have hΦ : Phi P (rect m n) (Y.chiVec n) β = 1 := by
    unfold Phi
    rw [Finset.sum_eq_single (rect n m)]
    · have hd1 : eCoeff P (rect m n) (rect n m) = 1 := by
        have := eCoeff_transpose_self hP (rect m n)
        rwa [transpose_rect] at this
      rw [hd1, one_mul, rowLens_rect hn, Wsum_replicate_univ, if_pos hχ]
    · intro κ hκ hne
      by_cases hd : eCoeff P (rect m n) κ = 0
      · rw [hd, zero_mul]
      · rcases eCoeff_rect_ne_zero hP (mem_partitionsOf.1 hκ) hd with h1 | h1
        · exact absurd h1 hne
        · unfold Wsum
          rw [Ch_eq_empty_of_mem_gt _ κ.rowLens (κ.rowLen 0) (rowLen_zero_mem_rowLens (by omega))
            (lt_of_le_of_lt (le_trans (Finset.card_le_univ _) (by simp)) h1),
            Finset.sum_empty, mul_zero]
    · intro h
      exfalso
      apply h
      rw [mem_partitionsOf, size_rect, size_rect, mul_comm]
  -- `R = 1`
  have hR : Y.R n β = 1 := by
    unfold MWTab.R
    have hN : ∀ j k : ℕ, j < n → Y.N j k = 0 := fun j k hj =>
      N_eq_zero_of_forall_mem Y k fun C hC => by rw [hfull C hC]; exact Finset.mem_range.2 hj
    rw [Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun j _ => by
      rw [hN j k j.isLt, Finset.prod_range_zero], mul_one]
    rw [psiBlocks_of_card_eq Y macB hcard]
    exact MWTab.blockFactor_of_forall_eq macB Y.cols (Finset.range n) hfull
  rw [hΦ, hR]

/-- **Proposition 11.1 (rectangles).** For nonempty columns with `h` elements each, entries less
than `n`, the column condition and shape `ν`: `Φ_{ν,χ(𝒴)}(X(β)) = R_𝒴(X(β))` for every `β`. This is
Theorem 7.3 in this case. The cases: (a) `h = n` by (M1); (b) from Lemma 8.1, Lemma 9.2 and
Lemma 10.1; (c) from (b) and Lemma 9.2. -/
theorem Phi_eq_R_rect (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) {h : ℕ} (hY : Y.EntriesLT n) (hne : ∀ C ∈ Y.cols, C.Nonempty) (hC : Y.ColCond)
    (hcard : ∀ C ∈ Y.cols, C.card = h) (ν : YoungDiagram) (hnu : Y.HasShape ν)
    (β : Fin n → ℤ) :
    Phi P ν (Y.chiVec n) β = Y.R n β := by
  classical
  set m := Y.cols.length with hm
  have hν : ν = rect m h := by
    have hr := hasShape_rect Y hcard rfl
    ext ⟨i, j⟩
    show (i, j) ∈ ν ↔ (i, j) ∈ rect m h
    rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, hnu i, hr i]
  by_cases hm0 : m = 0
  · have hnil : Y.cols = [] := List.length_eq_zero_iff.1 (hm.symm.trans hm0)
    exact Phi_eq_R_oneRow hV hH hP1 hP Y hY
      (fun C hC => by rw [hnil] at hC; exact absurd hC List.not_mem_nil) ν hnu β
  subst hν
  obtain ⟨C0, hC0⟩ := List.exists_mem_of_length_pos (show 0 < Y.cols.length by omega)
  have hh : 0 < h := by rw [← hcard C0 hC0]; exact (hne C0 hC0).card_pos
  have hhn : h ≤ n := by
    rw [← hcard C0 hC0]
    calc C0.card ≤ (Finset.range n).card :=
          Finset.card_le_card fun x hx => Finset.mem_range.2 (hY C0 hC0 x hx)
      _ = n := Finset.card_range n
  rcases Nat.lt_or_eq_of_le hhn with hlt | heq
  · rcases rect_cases Y hY hC hcard hlt with ⟨U, hU, hcolsU⟩ | ⟨K, hK, hKC⟩
    · exact Phi_eq_R_rect_sub hV hH hP1 hE hP Y hY hcard rfl hh hlt U hU hcolsU β
    · -- case (c): `𝒴^c` lies in a set of `n - h + 1` rows
      have hKn : ∀ x ∈ K, x < n := fun x hx => hY C0 hC0 x (hKC C0 hC0 hx)
      set U' := Finset.univ.filter (fun j : Fin n => (j.rev : ℕ) ∉ K) with hU'
      have hKcard : (Finset.univ.filter (fun j : Fin n => (j.rev : ℕ) ∈ K)).card = K.card := by
        refine Finset.card_bij (fun j _ => (j.rev : ℕ)) (fun j hj => (Finset.mem_filter.1 hj).2)
          (fun a _ b _ hab => Fin.rev_injective (Fin.ext hab)) (fun x hx => ?_)
        refine ⟨Fin.rev ⟨x, hKn x hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using hx
        · simp
      have hU'card : U'.card = (n - h) + 1 := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun j : Fin n => (j.rev : ℕ) ∈ K)
        rw [hKcard, Finset.card_univ, Fintype.card_fin] at this
        rw [hU']
        omega
      have hcolsU' : ∀ C' ∈ (Y.compl n).cols, C' ⊆ liftRows U' := by
        intro C' hC' y hy
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
        obtain ⟨hyn, hyC⟩ := mem_complCol.1 hy
        refine mem_liftRows.2 ⟨⟨y, hyn⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        simp only [Fin.val_rev]
        intro hK'
        apply hyC
        rw [show n - 1 - y = n - (y + 1) by omega]
        exact hKC C hC hK'
      have hcc : ∀ C' ∈ (Y.compl n).cols, C'.card = n - h := by
        intro C' hC'
        obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
        rw [card_complCol (hY C hC), hcard C hC]
      have hcm : (Y.compl n).cols.length = m := by simp [MWTab.compl, hm]
      rw [complement_Phi hV hE hP Y hY hcard rfl hh hlt β,
        complement_R Y hY hcard β]
      exact Phi_eq_R_rect_sub hV hH hP1 hE hP (Y.compl n) (entriesLT_compl Y)
        hcc hcm (by omega) (by omega) U' hU'card hcolsU' (iotaVec β)
  · subst heq
    exact Phi_eq_R_rect_full hP Y hY hcard rfl hh β

/-! ## §12: several blocks

`𝒴^1 = Y.topBlock` is the block of the columns of the largest size `h_1 = Y.topLen`, with
`m_1 = (Y.block Y.topLen).length` columns, and `𝒴^0 = Y.lowBlocks` is the multiset of the other
columns. "At least two blocks" is `2 ≤ Y.lengths.card`. -/

/-- **Lemma 12.1.** Under the column condition and with at least two blocks,
`R_𝒴(X) = R_{𝒴^0}(X) R_{𝒴^1}(q^{χ^0} X)` at every `X = X(β)`. The note also assumes, in Sections 7
to 12, that the columns are nonempty subsets of `[n]`. -/
theorem R_blocks (Y : MWTab)
    (hC : Y.ColCond) (h2 : 2 ≤ Y.lengths.card) (β : Fin n → ℤ) :
    Y.R n β =
      Y.lowBlocks.R n β * Y.topBlock.R n (β + fun j : Fin n => (Y.lowBlocks.chi j : ℤ)) := by
  have hlen : Y.lengths.Nonempty := Finset.card_pos.1 (by omega)
  unfold MWTab.R
  rw [Y.psiBlocks_blocks macB hlen, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Gfac_shift]
  rw [Y.N_eq_low_add_top j k, Y.N_eq_low_add_top k j]
  by_cases ha : Y.lowBlocks.chi j = 0 <;> by_cases hb : Y.lowBlocks.chi k = 0
  · -- `j, k ∉ E^0`
    rw [N_eq_zero_of_forall_not_mem _ _ (not_mem_of_chi_eq_zero _ hb),
      N_eq_zero_of_forall_not_mem _ _ (not_mem_of_chi_eq_zero _ ha), ha, hb]
    simp
  · -- `j ∉ E^0`, `k ∈ E^0`
    rw [N_eq_chi_of_forall_not_mem _ _ (not_mem_of_chi_eq_zero _ ha),
      N_eq_zero_of_forall_not_mem _ _ (not_mem_of_chi_eq_zero _ ha),
      N_eq_zero_of_forall_mem _ _ (Y.mem_top_of_low_chi_pos hC (Nat.pos_of_ne_zero hb)), ha,
      Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    congr 1
    push_cast
    ring
  · -- `j ∈ E^0`, `k ∉ E^0`
    rw [N_eq_zero_of_forall_not_mem _ _ (not_mem_of_chi_eq_zero _ hb),
      N_eq_zero_of_forall_mem _ _ (Y.mem_top_of_low_chi_pos hC (Nat.pos_of_ne_zero ha))]
    simp
  · -- `j, k ∈ E^0`
    rw [N_eq_zero_of_forall_mem _ _ (Y.mem_top_of_low_chi_pos hC (Nat.pos_of_ne_zero ha)),
      N_eq_zero_of_forall_mem _ _ (Y.mem_top_of_low_chi_pos hC (Nat.pos_of_ne_zero hb))]
    simp

/-- `g^τ_{ρ ν} ≠ 0` implies `ρ ⊆ τ` (from (M1) and `macdonald1995_vi_eq_6_24_iv_vertical_pieri`). -/
theorem le_of_macPCoeff_P_ne_zero (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (ρ ν τ : YoungDiagram)
    (h : macPCoeff macQ macT P (P ρ * P ν) τ ≠ 0) : ρ ≤ τ := by
  rw [eq_sum_eCoeff hP ν, Finset.mul_sum] at h
  simp only [mul_smul_comm] at h
  rw [macPCoeff_sum_smul] at h
  obtain ⟨κ, _, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact le_of_macPCoeff_ne_zero hV hP κ.rowLens ρ τ (right_ne_zero_of_mul hκ)

/-- **Lemma 12.2.** Let `ν^0` be a partition with `ℓ(ν^0) < h_1` and `ν = (m_1^{h_1}) + ν^0`
(row by row). Then `P_{(m_1^{h_1})} P_{ν^0} = P_ν + Σ_τ c_τ P_τ`, the sum over partitions `τ` of
`|ν|` with `ℓ(τ) > h_1` and `τ_i ≥ m_1` for `i < h_1`. From (M1) and `macdonald1995_vi_eq_6_24_iv_vertical_pieri`. -/
theorem macP_rect_mul (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {m₁ h₁ : ℕ} (ν₀ ν : YoungDiagram) (hν₀ : ν₀.length < h₁)
    (hν : ∀ i, ν.rowLen i = (if i < h₁ then m₁ else 0) + ν₀.rowLen i) :
    ∃ (s : Finset YoungDiagram) (c : YoungDiagram → QQt),
      (∀ τ ∈ s, τ.size = ν.size ∧ h₁ < τ.length ∧ ∀ i < h₁, m₁ ≤ τ.rowLen i) ∧
        P (rect m₁ h₁) * P ν₀ = P ν + ∑ τ ∈ s, c τ • P τ := by
  classical
  have hh1 : 1 ≤ h₁ := by omega
  have hνl : ν.length ≤ h₁ := by
    by_contra hlt
    push_neg at hlt
    have h1 : 0 < ν.rowLen h₁ := by
      rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
      exact hlt
    rw [hν, if_neg (lt_irrefl _), rowLen_eq_zero_of_length_le hν₀.le] at h1
    omega
  have hsize : ν.size = (rect m₁ h₁).size + ν₀.size := by
    rw [size_eq_sum_range ν hνl, size_eq_sum_range ν₀ hν₀.le, size_rect,
      Finset.sum_congr rfl fun i hi => by rw [hν, if_pos (Finset.mem_range.1 hi)],
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  set g : YoungDiagram → QQt := fun τ => macPCoeff macQ macT P (P (rect m₁ h₁) * P ν₀) τ
    with hgdef
  have hhom : SymFun.IsHomogeneous (P (rect m₁ h₁) * P ν₀) ((rect m₁ h₁).size + ν₀.size) :=
    MvPolynomial.IsWeightedHomogeneous.mul (hP.homogeneous _) (hP.homogeneous _)
  have hexp := eq_sum_macPCoeff hP hhom
  -- the coefficients for `ℓ(τ) ≤ h₁`, from the chains in `h₁` variables
  have hK2 : ∀ τ : YoungDiagram, τ.length ≤ h₁ → g τ = if τ = ν then 1 else 0 := by
    intro τ hτ
    have hiff : ((∀ i : Fin h₁, ν₀.rowLen i ≤ τ.rowLen i) ∧
        ∀ j : Fin h₁, τ.rowLen j - ν₀.rowLen j = m₁) ↔ τ = ν := by
      constructor
      · rintro ⟨a, b⟩
        refine ext_of_rowLen_lt (n := h₁) hτ hνl fun i hi => ?_
        have h1 := a ⟨i, hi⟩
        have h2 := b ⟨i, hi⟩
        simp only at h1 h2
        rw [hν, if_pos hi]
        omega
      · rintro rfl
        refine ⟨fun i => ?_, fun j => ?_⟩
        · rw [hν]; omega
        · rw [hν, if_pos j.isLt]; omega
    simp only [hgdef]
    rw [mul_comm, eq_sum_eCoeff hP (rect m₁ h₁), Finset.mul_sum]
    simp only [mul_smul_comm]
    rw [macPCoeff_sum_smul, Finset.sum_eq_single (rect h₁ m₁)]
    · have hd1 : eCoeff P (rect m₁ h₁) (rect h₁ m₁) = 1 := by
        have := eCoeff_transpose_self hP (rect m₁ h₁)
        rwa [transpose_rect] at this
      rw [hd1, one_mul, eProd, chains_coeff (n := h₁) hV hP ν₀ τ hν₀.le hτ, rowLens_rect hh1,
        Wsum_replicate_univ]
      by_cases hτν : τ = ν
      · obtain ⟨a, b⟩ := hiff.2 hτν
        rw [if_pos hτν, if_pos a, if_pos b]
      · rw [if_neg hτν]
        split_ifs with a b
        · exact absurd (hiff.1 ⟨a, b⟩) hτν
        · rfl
        · rfl
    · intro κ hκ hne
      by_cases hd : eCoeff P (rect m₁ h₁) κ = 0
      · rw [hd, zero_mul]
      · rcases eCoeff_rect_ne_zero hP (mem_partitionsOf.1 hκ) hd with h1 | h1
        · exact absurd h1 hne
        · rw [eProd, chains_coeff (n := h₁) hV hP ν₀ τ hν₀.le hτ]
          split_ifs
          · unfold Wsum
            rw [Ch_eq_empty_of_mem_gt _ κ.rowLens (κ.rowLen 0)
              (rowLen_zero_mem_rowLens (by omega))
              (lt_of_le_of_lt (le_trans (Finset.card_le_univ _) (by simp)) h1),
              Finset.sum_empty, mul_zero]
          · rw [mul_zero]
    · intro h
      exfalso
      apply h
      rw [mem_partitionsOf, size_rect, size_rect, mul_comm]
  set s := (partitionsOf ((rect m₁ h₁).size + ν₀.size)).filter (fun τ => τ ≠ ν ∧ g τ ≠ 0)
    with hs
  refine ⟨s, g, fun τ hτ => ?_, ?_⟩
  · obtain ⟨hτp, hτν, hgτ⟩ := Finset.mem_filter.1 hτ
    refine ⟨by rw [mem_partitionsOf.1 hτp, hsize], ?_, fun i hi => ?_⟩
    · by_contra hle
      push_neg at hle
      exact hgτ (by rw [hK2 τ hle, if_neg hτν])
    · have := rowLen_le_of_le' (le_of_macPCoeff_P_ne_zero hV hP _ _ τ hgτ) i
      rwa [rowLen_rect, if_pos hi] at this
  · conv_lhs => rw [hexp]
    have hνmem : ν ∈ partitionsOf ((rect m₁ h₁).size + ν₀.size) := mem_partitionsOf.2 hsize
    rw [← Finset.add_sum_erase _ _ hνmem]
    have hgν : g ν = 1 := by rw [hK2 ν hνl, if_pos rfl]
    rw [show macPCoeff macQ macT P (P (rect m₁ h₁) * P ν₀) ν = g ν from rfl, hgν, one_smul]
    congr 1
    refine (Finset.sum_subset (fun τ hτ => ?_) fun τ hτ hτs => ?_).symm
    · obtain ⟨hτp, hτν, _⟩ := Finset.mem_filter.1 hτ
      exact Finset.mem_erase.2 ⟨hτν, hτp⟩
    · obtain ⟨hτν, hτp⟩ := Finset.mem_erase.1 hτ
      have hg0 : g τ = 0 := by
        by_contra hg
        exact hτs (Finset.mem_filter.2 ⟨hτp, hτν, hg⟩)
      rw [show macPCoeff macQ macT P (P (rect m₁ h₁) * P ν₀) τ = g τ from rfl, hg0, zero_smul]

theorem sum_map_sum_fin {M : Type*} [AddCommMonoid M] (L : List (Finset (Fin n)))
    (f : Finset (Fin n) → Fin n → M) :
    (L.map fun S => ∑ x : Fin n, f S x).sum = ∑ x : Fin n, (L.map fun S => f S x).sum := by
  induction L with
  | nil => simp
  | cons S L ih => simp [ih, Finset.sum_add_distrib]

/-- **Lemma 12.3, first statement.** Let the columns have entries less than `n`, satisfy the column
condition and form at least two blocks, and let `τ` be a partition with `ℓ(τ) > h_1` and
`τ_i ≥ m_1` for `i < h_1`. Then `Ch(χ, κ) = ∅` for every partition `κ` with `κ' ≤ τ`. The note
also assumes that `τ` is a partition of `|ν|`, and in Sections 7 to 12 that the columns are
nonempty. -/
theorem Ch_eq_empty_blocks (Y : MWTab) (hY : Y.EntriesLT n)
    (hC : Y.ColCond) (h2 : 2 ≤ Y.lengths.card)
    (τ : YoungDiagram) (hτl : Y.topLen < τ.length)
    (hτr : ∀ i < Y.topLen, (Y.block Y.topLen).length ≤ τ.rowLen i) (κ : YoungDiagram)
    (hκ : κ.transpose.DomLE τ) : Ch (Y.chiVec n) κ.rowLens = ∅ := by
  set m₁ := (Y.block Y.topLen).length with hm₁
  have hlen : Y.lengths.Nonempty := Finset.card_pos.1 (by omega)
  have htop := Y.topLen_mem_lengths hlen
  have hm1 : 1 ≤ m₁ := by
    simp only [lengths, List.mem_toFinset, List.mem_map] at htop
    obtain ⟨C, hC', hCt⟩ := htop
    apply List.length_pos_iff.2
    intro hnil
    have : C ∈ Y.block Y.topLen := List.mem_filter.2 ⟨hC', by simpa using hCt⟩
    rw [hnil] at this
    exact List.not_mem_nil this
  -- `κ_0 + ⋯ + κ_{m_1 - 1} ≥ m_1 h_1 + 1`
  have hrows := YoungDiagram.sum_rowLen_ge_of_domLE hm1 hκ hτl hτr
  rw [Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨h1, h2'⟩ := mem_Ch.1 hL
  -- the sizes of the first `m_1` sets
  have htake : ((L.take m₁).map Finset.card).sum = ∑ i ∈ Finset.range m₁, κ.rowLen i := by
    rw [List.map_take, h1, YoungDiagram.sum_take_rowLens]
  -- the total size is `m_1 h_1 + |χ^0|`
  have htot : (L.map Finset.card).sum =
      m₁ * Y.topLen + ∑ x : Fin n, Y.lowBlocks.chi x := by
    have e1 : (L.map Finset.card).sum = ∑ x : Fin n, Y.chi x := by
      rw [List.map_congr_left fun S _ => card_eq_sum_indNat S, sum_map_sum_fin]
      exact Finset.sum_congr rfl fun x _ => h2' x
    have e2 : ∑ x : Fin n, Y.topBlock.chi x = m₁ * Y.topLen := by
      rw [sum_chi_fin Y.topBlock (fun C hC => hY C (List.mem_filter.1 hC).1)]
      have : Y.topBlock.cols.map Finset.card = List.replicate m₁ Y.topLen := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp [topBlock, hm₁], fun a ha => ?_⟩
        obtain ⟨C, hC', rfl⟩ := List.mem_map.1 ha
        simpa [topBlock, block] using (List.mem_filter.1 hC').2
      rw [this, List.sum_replicate, smul_eq_mul]
    rw [e1, show ∑ x : Fin n, Y.chi x = ∑ x : Fin n, (Y.lowBlocks.chi x + Y.topBlock.chi x) from
      Finset.sum_congr rfl fun x _ => Y.chi_eq_low_add_top x, Finset.sum_add_distrib, e2]
    ring
  -- a row `x ∈ E^0` lies in `m_1 + χ^0_x` sets, so in at least `χ^0_x` of the later sets
  have hdrop : ∑ x : Fin n, Y.lowBlocks.chi x ≤ ((L.drop m₁).map Finset.card).sum := by
    rw [List.map_congr_left fun S _ => card_eq_sum_indNat S, sum_map_sum_fin]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h0 : Y.lowBlocks.chi x = 0
    · omega
    · have e1 := h2' x
      rw [← List.take_append_drop m₁ L, List.map_append, List.sum_append] at e1
      have e2 := sum_indNat_le_length (L.take m₁) x
      have e3 : (L.take m₁).length ≤ m₁ := List.length_take_le _ _
      have e4 := Y.chi_eq_low_add_top x
      have e5 := Y.topBlock_chi_of_low_chi_pos hC (Nat.pos_of_ne_zero h0)
      simp only [chiVec] at e1
      omega
  have hsplit : (L.map Finset.card).sum =
      ((L.take m₁).map Finset.card).sum + ((L.drop m₁).map Finset.card).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

/-- **Lemma 12.3, second statement.** For a family `P` with `IsMacdonaldP`, under the hypotheses of
the first statement (`Ch_eq_empty_blocks`), `Φ_{τ,χ}(X(β)) = 0` for every `β`. From the first
statement and (M1). The note also assumes that `τ` is a partition of `|ν|`, and in Sections 7 to
12 that the columns are nonempty. -/
theorem Phi_eq_zero_blocks {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) (hY : Y.EntriesLT n) (hC : Y.ColCond)
    (h2 : 2 ≤ Y.lengths.card) (τ : YoungDiagram)
    (hτl : Y.topLen < τ.length)
    (hτr : ∀ i < Y.topLen, (Y.block Y.topLen).length ≤ τ.rowLen i) (β : Fin n → ℤ) :
    Phi P τ (Y.chiVec n) β = 0 := by
  unfold Phi
  refine Finset.sum_eq_zero fun κ hκ => ?_
  by_cases hd : eCoeff P τ κ = 0
  · rw [hd, zero_mul]
  · have hdom : κ.transpose.DomLE τ := by
      by_contra hnd
      exact hd (eCoeff_eq_zero_of_not_domLE hP (mem_partitionsOf.1 hκ) hnd)
    unfold Wsum
    rw [Ch_eq_empty_blocks Y hY hC h2 τ hτl hτr κ hdom, Finset.sum_empty, mul_zero]

/-- **Proof of Lemma 12.4, the counting `α = χ^0`.** If `α + γ = χ` with `γ_x ≤ m_1` for every
`x` and `|α| = |ν^0|`, then `α = χ^0`, under the column condition. The note also assumes that the
columns are nonempty subsets of `[n]` (Sections 7 to 12) and that `𝒴` has at least two blocks
(Section 12). -/
theorem lowBlocks_alpha_eq (Y : MWTab)
    (hC : Y.ColCond) (α γ : Fin n → ℕ)
    (hsum : ∀ x, α x + γ x = Y.chi x) (hγ : ∀ x, γ x ≤ (Y.block Y.topLen).length)
    (hα : ∑ x, α x = ∑ x : Fin n, Y.lowBlocks.chi x) : α = Y.lowBlocks.chiVec n := by
  have hle : ∀ x : Fin n, Y.lowBlocks.chi x ≤ α x := by
    intro x
    by_cases h0 : Y.lowBlocks.chi x = 0
    · omega
    · have e1 := Y.chi_eq_low_add_top x
      have e2 := Y.topBlock_chi_of_low_chi_pos hC (Nat.pos_of_ne_zero h0)
      have e3 := hsum x
      have e4 := hγ x
      omega
  have heq := (Finset.sum_eq_sum_iff_of_le fun x _ => hle x).1 hα.symm
  funext x
  exact (heq x (Finset.mem_univ _)).symm

/-- `macPCoeff` is additive in the symmetric function. -/
theorem macPCoeff_add (P : YoungDiagram → SymFun QQt) (f g : SymFun QQt) (lam : YoungDiagram) :
    macPCoeff macQ macT P (f + g) lam =
      macPCoeff macQ macT P f lam + macPCoeff macQ macT P g lam := by
  unfold macPCoeff macForm
  rw [diagForm_comm, diagForm_add_right, diagForm_comm _ (P lam) f, diagForm_comm _ (P lam) g,
    add_div]

/-- For nonempty columns of shape `ν`, `χ_j ≤ |ν|` for every row `j`. -/
theorem chi_le_size_of_hasShape (Y : MWTab) (hne : ∀ C ∈ Y.cols, C.Nonempty) {ν : YoungDiagram}
    (hnu : Y.HasShape ν) (j : ℕ) : Y.chi j ≤ ν.size := by
  refine (Y.chi_le_length j).trans ?_
  have h0 : ν.rowLen 0 = Y.cols.length := by
    rw [hnu 0, List.filter_eq_self.2]
    intro C hC
    simpa using (hne C hC).card_pos
  rw [← h0]
  exact rowLen_zero_le_size ν

/-- **Lemma 12.4.** For nonempty columns with entries less than `n`, the column condition, at
least two blocks, shape `ν`, and `𝒴^0` of shape `ν^0`:
`Φ_{ν,χ}(X) = Φ_{ν^0,χ^0}(X) Φ_{ν^1,χ^1}(q^{χ^0} X)` at every `X = X(β)`, with
`ν^1 = (m_1^{h_1})`. From Lemmas 12.2, 12.3, 6.5(b), `lowBlocks_alpha_eq` and Lemma 6.1 on
`D_{|ν|}`. -/
theorem Phi_blocks (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (Y : MWTab) (hY : Y.EntriesLT n)
    (hne : ∀ C ∈ Y.cols, C.Nonempty) (hC : Y.ColCond) (h2 : 2 ≤ Y.lengths.card)
    (ν ν₀ : YoungDiagram) (hnu : Y.HasShape ν) (hnu₀ : Y.lowBlocks.HasShape ν₀)
    (β : Fin n → ℤ) :
    Phi P ν (Y.chiVec n) β =
      Phi P ν₀ (Y.lowBlocks.chiVec n) β *
        Phi P (rect (Y.block Y.topLen).length Y.topLen) (Y.topBlock.chiVec n)
          (β + fun j : Fin n => (Y.lowBlocks.chi j : ℤ)) := by
  classical
  set m₁ := (Y.block Y.topLen).length with hm₁
  set h₁ := Y.topLen with hh₁
  set χ0 : Fin n → ℤ := fun j : Fin n => (Y.lowBlocks.chi j : ℤ) with hχ0
  have hlen : Y.lengths.Nonempty := Finset.card_pos.1 (by omega)
  have hchi0 : ∀ (Z : MWTab), (∀ C ∈ Z.cols, C ∈ Y.cols) → ∀ k, n ≤ k → Z.chi k = 0 := by
    intro Z hZ k hk
    unfold MWTab.chi
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro C hC hkC
    have := hY C (hZ C hC) k (of_decide_eq_true hkC)
    omega
  have hlowsub : ∀ C ∈ Y.lowBlocks.cols, C ∈ Y.cols := fun C hC => (List.mem_filter.1 hC).1
  have htopcard : ∀ C ∈ Y.topBlock.cols, C.card = h₁ := fun C hC => by
    simpa [topBlock, block] using (List.mem_filter.1 hC).2
  have htopshape : Y.topBlock.HasShape (rect m₁ h₁) := hasShape_rect Y.topBlock htopcard rfl
  -- `ν = (m_1^{h_1}) + ν^0` row by row, and `ℓ(ν^0) < h_1`
  have hνrow : ∀ i, ν.rowLen i = (if i < h₁ then m₁ else 0) + ν₀.rowLen i := by
    intro i
    rw [hnu i, hnu₀ i, length_filter_eq_add Y.cols (fun C => i < C.card)
      (fun C => C.card = Y.topLen), add_comm]
    have := htopshape i
    rw [rowLen_rect] at this
    rw [this]
    rfl
  have hν₀ : ν₀.length < h₁ := by
    have hpos : 0 < h₁ := by
      have := Y.topLen_mem_lengths hlen
      simp only [lengths, List.mem_toFinset, List.mem_map] at this
      obtain ⟨C, hC', hCt⟩ := this
      have h3 := (hne C hC').card_pos
      rw [hCt] at h3
      exact h3
    by_contra hle
    push_neg at hle
    have h1 : 0 < ν₀.rowLen (h₁ - 1) := by
      rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
      unfold YoungDiagram.length at hle
      omega
    rw [hnu₀] at h1
    obtain ⟨C, hC'⟩ := List.exists_mem_of_length_pos h1
    rw [List.mem_filter, decide_eq_true_eq] at hC'
    have hCl := List.mem_filter.1 hC'.1
    have := Y.card_le_topLen hCl.1
    simp only [decide_eq_true_eq] at hCl
    omega
  obtain ⟨s, c, hs, hmul⟩ := macP_rect_mul hV hP ν₀ ν hν₀ hνrow
  -- density on `D_{|ν|}`
  set M := ν.size with hM
  have hF := (isDensityFn_Phi P ν (Y.chiVec n)).add ((IsDensityFn.const (-1)).mul
    ((isDensityFn_Phi P ν₀ (Y.lowBlocks.chiVec n)).mul
      ((isDensityFn_Phi P (rect m₁ h₁) (Y.topBlock.chiVec n)).comp_add χ0)))
  have key := hF.eq_zero_of_eq_zero_on_D M ?_ β
  · linear_combination key
  intro β hβ
  show _ + _ = (0 : QQt)
  suffices hs' : Phi P ν (Y.chiVec n) β = Phi P ν₀ (Y.lowBlocks.chiVec n) β *
      Phi P (rect m₁ h₁) (Y.topBlock.chiVec n) (β + χ0) by rw [hs']; ring
  have hchiM : ∀ k, Y.chi k ≤ M := chi_le_size_of_hasShape Y hne hnu
  have hlowchi : ∀ k, Y.lowBlocks.chi k ≤ Y.chi k := fun k => by
    rw [Y.chi_eq_low_add_top k]; omega
  have hβanti : Antitone β := antitone_of_succ_le β fun j k hk => by
    have := hβ.1 j k hk
    omega
  have hβnn : ∀ i, 0 ≤ β i := by
    intro i
    have hn : 0 < n := Fin.pos i
    have h0 := hβ.2 ⟨n - 1, by omega⟩ (by simp only; omega)
    exact h0.trans (hβanti (show (i : ℕ) ≤ n - 1 by omega))
  set μ := ofAntitone (fun i : Fin n => (β i).toNat)
    (fun i j hij => Int.toNat_le_toNat (hβanti hij)) with hμdef
  have hanti_of : ∀ f : ℕ → ℕ, (∀ k, f k ≤ M) →
      Antitone fun i : Fin n => (β i).toNat + f i := fun f hf =>
    antitone_of_succ_le _ fun j k hk => by
      have := hβ.1 j k hk
      have := hf k
      have := hβnn j
      have := hβnn k
      omega
  set lam := ofAntitone (fun i : Fin n => (β i).toNat + Y.chi i) (hanti_of _ hchiM)
    with hlamdef
  set ρ0 := ofAntitone (fun i : Fin n => (β i).toNat + Y.lowBlocks.chi i)
    (hanti_of _ fun k => (hlowchi k).trans (hchiM k)) with hρ0def
  have hμlen : μ.length ≤ n := length_ofAntitone_le _ _
  have hlamlen : lam.length ≤ n := length_ofAntitone_le _ _
  have hρ0len : ρ0.length ≤ n := length_ofAntitone_le _ _
  have hμrow : ∀ i : Fin n, μ.rowLen i = (β i).toNat := rowLen_ofAntitone _ _
  have hβμ : ∀ i : Fin n, β i = μ.rowLen i := fun i => by
    rw [hμrow, Int.toNat_of_nonneg (hβnn i)]
  have hrowof : ∀ (Z : MWTab) (σ : YoungDiagram), (∀ C ∈ Z.cols, C ∈ Y.cols) →
      σ.length ≤ n → (∀ i : Fin n, σ.rowLen i = (β i).toNat + Z.chi i) →
        ∀ k, σ.rowLen k = μ.rowLen k + Z.chi k := by
    intro Z σ hZ hσ hσrow k
    by_cases hk : k < n
    · rw [show k = ((⟨k, hk⟩ : Fin n) : ℕ) from rfl, hσrow, hμrow]
    · rw [rowLen_eq_zero_of_length_le (by omega), rowLen_eq_zero_of_length_le (by omega),
        hchi0 Z hZ k (by omega)]
  have hlamrow : ∀ k, lam.rowLen k = μ.rowLen k + Y.chi k :=
    hrowof Y lam (fun C hC => hC) hlamlen (fun i => rowLen_ofAntitone _ _ i)
  have hρ0row : ∀ k, ρ0.rowLen k = μ.rowLen k + Y.lowBlocks.chi k :=
    hrowof Y.lowBlocks ρ0 hlowsub hρ0len (fun i => rowLen_ofAntitone _ _ i)
  have hlamρ0 : ∀ k, lam.rowLen k = ρ0.rowLen k + Y.topBlock.chi k := fun k => by
    rw [hlamrow, hρ0row, Y.chi_eq_low_add_top k, add_assoc]
  have hρ0size : ρ0.size = μ.size + ν₀.size := Y.lowBlocks.size_lam_eq μ ν₀ ρ0 hρ0row hnu₀
  -- the coefficient of `P_λ` in `P_μ P_{(m_1^{h_1})} P_{ν^0}`, first way (Lemma 12.2, 12.3)
  have e1 : (fun i : Fin n => lam.rowLen i - μ.rowLen i) = Y.chiVec n := by
    funext i; rw [hlamrow]; simp [MWTab.chiVec]
  have e2 : rowVec n μ = β := funext fun i => (hβμ i).symm
  have hfirst : macPCoeff macQ macT P (P μ * (P (rect m₁ h₁) * P ν₀)) lam =
      Phi P ν (Y.chiVec n) β := by
    rw [hmul, mul_add, Finset.mul_sum]
    simp only [mul_smul_comm]
    rw [macPCoeff_add, macPCoeff_sum_smul, Finset.sum_eq_zero, add_zero]
    · rw [chains_g hV hP μ ν lam hμlen hlamlen, if_pos fun i : Fin n => by
        rw [hlamrow]; omega, e1, e2]
    · intro τ hτ
      obtain ⟨-, hτl, hτr⟩ := hs τ hτ
      rw [chains_g hV hP μ τ lam hμlen hlamlen]
      split_ifs
      · rw [e1, Phi_eq_zero_blocks hP Y hY hC h2 τ hτl hτr, mul_zero]
      · rw [mul_zero]
  -- second way: only `ρ = μ + χ^0` contributes
  have hhom : SymFun.IsHomogeneous (P μ * P ν₀) (μ.size + ν₀.size) :=
    MvPolynomial.IsWeightedHomogeneous.mul (hP.homogeneous _) (hP.homogeneous _)
  have hsecond : macPCoeff macQ macT P (P μ * (P (rect m₁ h₁) * P ν₀)) lam =
      macPCoeff macQ macT P (P μ * P ν₀) ρ0 *
        macPCoeff macQ macT P (P ρ0 * P (rect m₁ h₁)) lam := by
    rw [show P μ * (P (rect m₁ h₁) * P ν₀) = (P μ * P ν₀) * P (rect m₁ h₁) by ring]
    conv_lhs => rw [eq_sum_macPCoeff hP hhom]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [macPCoeff_sum_smul, Finset.sum_eq_single ρ0]
    · intro ρ hρ hρne
      by_contra hne'
      obtain ⟨hg1, hg2⟩ := mul_ne_zero_iff.1 hne'
      have hρs := mem_partitionsOf.1 hρ
      have hρlam := le_of_macPCoeff_P_ne_zero hV hP ρ _ lam hg2
      have hρlen : ρ.length ≤ n := (length_le_of_le hρlam).trans hlamlen
      rw [chains_g hV hP μ ν₀ ρ hμlen hρlen] at hg1
      split_ifs at hg1 with hμρ
      swap
      · exact hg1 rfl
      rw [chains_g hV hP ρ (rect m₁ h₁) lam hρlen hlamlen] at hg2
      split_ifs at hg2 with hρl
      swap
      · exact hg2 rfl
      -- `γ = λ - ρ` has entries at most `m_1`
      unfold Phi at hg2
      obtain ⟨κ, hκ, hκne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg2
      obtain ⟨hd, hW⟩ := mul_ne_zero_iff.1 hκne
      have hκl := eCoeff_rect_length_le hP (mem_partitionsOf.1 hκ) hd
      obtain ⟨L, hL⟩ :
          (Ch (fun i : Fin n => lam.rowLen i - ρ.rowLen i) κ.rowLens).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        apply hW
        unfold Wsum
        rw [h0, Finset.sum_empty]
      obtain ⟨hL1, hL2⟩ := mem_Ch.1 hL
      have hLlen : L.length = κ.length := by
        rw [← List.length_map (as := L) Finset.card, hL1, length_rowLens]
        rfl
      have hγ : ∀ x : Fin n, lam.rowLen x - ρ.rowLen x ≤ m₁ := by
        intro x
        have h3 := hL2 x
        simp only at h3
        rw [← h3]
        exact (sum_indNat_le_length L x).trans (by omega)
      have hα := lowBlocks_alpha_eq Y hC (fun i : Fin n => ρ.rowLen i - μ.rowLen i)
        (fun i : Fin n => lam.rowLen i - ρ.rowLen i)
        (fun x => by
          have a1 := hμρ x
          have a2 := hρl x
          show ρ.rowLen x - μ.rowLen x + (lam.rowLen x - ρ.rowLen x) = Y.chi x
          rw [hlamrow] at a2 ⊢
          omega)
        hγ (by
          show ∑ x : Fin n, (ρ.rowLen x - μ.rowLen x) = ∑ x : Fin n, Y.lowBlocks.chi x
          have e1 := size_eq_sum_fin hρlen
          have e2 := size_eq_sum_fin hμlen
          have e3 := size_eq_sum_fin hρ0len
          have e4 : ∑ i : Fin n, ρ0.rowLen i = ∑ i : Fin n, (μ.rowLen i + Y.lowBlocks.chi i) :=
            Finset.sum_congr rfl fun i _ => hρ0row i
          rw [Finset.sum_add_distrib] at e4
          have e5 : ∑ i : Fin n, (ρ.rowLen i - μ.rowLen i) + ∑ i : Fin n, μ.rowLen i =
              ∑ i : Fin n, ρ.rowLen i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hμρ i)
          omega)
      apply hρne
      refine ext_of_rowLen_lt (n := n) hρlen hρ0len fun i hi => ?_
      have := congrFun hα ⟨i, hi⟩
      simp only [MWTab.chiVec] at this
      rw [hρ0row]
      have := hμρ ⟨i, hi⟩
      simp only at this
      omega
    · intro h
      exact absurd (mem_partitionsOf.2 hρ0size) h
  rw [← hfirst, hsecond]
  -- evaluate the two coefficients by Lemma 6.5(b)
  rw [chains_g hV hP μ ν₀ ρ0 hμlen hρ0len, if_pos fun i : Fin n => by
      rw [hρ0row]; omega,
    chains_g hV hP ρ0 (rect m₁ h₁) lam hρ0len hlamlen, if_pos fun i : Fin n => by
      rw [hlamρ0]; omega]
  have f1 : (fun i : Fin n => ρ0.rowLen i - μ.rowLen i) = Y.lowBlocks.chiVec n := by
    funext i; rw [hρ0row]; simp [MWTab.chiVec]
  have f2 : (fun i : Fin n => lam.rowLen i - ρ0.rowLen i) = Y.topBlock.chiVec n := by
    funext i; rw [hlamρ0]; simp [MWTab.chiVec]
  have f3 : rowVec n ρ0 = β + χ0 := by
    funext i
    simp only [rowVec, Pi.add_apply, hχ0]
    rw [hρ0row, hβμ i]
    push_cast
    ring
  rw [f1, e2, f2, f3]

/-! ## Theorem 7.3 -/

/-! ### The induction on blocks -/

/-- Every multiset of columns has a shape. -/
theorem exists_hasShape (Z : MWTab) : ∃ ν : YoungDiagram, Z.HasShape ν := by
  classical
  have hanti : Antitone
      (fun i : Fin Z.topLen => (Z.cols.filter fun C => (i : ℕ) < C.card).length) := by
    intro i j hij
    simp only [← List.countP_eq_length_filter]
    refine List.countP_mono_left fun C _ hC => ?_
    simp only [decide_eq_true_eq] at hC ⊢
    exact lt_of_le_of_lt (show (i : ℕ) ≤ j from hij) hC
  refine ⟨ofAntitone (fun i : Fin Z.topLen => (Z.cols.filter fun C => (i : ℕ) < C.card).length)
    hanti, fun r => ?_⟩
  · by_cases hr : r < Z.topLen
    · exact rowLen_ofAntitone _ _ ⟨r, hr⟩
    · rw [rowLen_eq_zero_of_length_le ((length_ofAntitone_le _ _).trans (not_lt.1 hr))]
      symm
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro C hC
      have := Z.card_le_topLen hC
      simp only [decide_eq_true_eq, not_lt]
      omega

/-- `𝒴^0` has one block less than `𝒴`. -/
theorem card_lengths_lowBlocks (Y : MWTab) (h : Y.lengths.Nonempty) :
    Y.lowBlocks.lengths.card + 1 = Y.lengths.card := by
  have htop := Y.topLen_mem_lengths h
  have hlen : Y.lengths = insert Y.topLen Y.lowBlocks.lengths := by
    ext L
    simp only [lengths, lowBlocks, Finset.mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨C, hC, rfl⟩
      by_cases hCt : C.card = Y.topLen
      · exact Or.inl hCt
      · exact Or.inr ⟨C, ⟨hC, hCt⟩, rfl⟩
    · rintro (rfl | ⟨C, ⟨hC, _⟩, rfl⟩)
      · simpa [lengths] using htop
      · exact ⟨C, hC, rfl⟩
  have hnot : Y.topLen ∉ Y.lowBlocks.lengths := by
    simp [lengths, lowBlocks]
  rw [hlen, Finset.card_insert_of_notMem hnot]

/-- **Theorem 7.3.** For a multiset `𝒴` of nonempty subsets of `[n]` with the column condition,
shape `ν` and content `χ`: `Φ_{ν,χ} = R_𝒴`. By induction on the number of blocks:
Proposition 11.1 for one block, Lemmas 12.4 and 12.1 for more. -/
theorem Phi_eq_R (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) (hY : Y.EntriesLT n) (hne : ∀ C ∈ Y.cols, C.Nonempty) (hC : Y.ColCond)
    (ν : YoungDiagram) (hnu : Y.HasShape ν) (β : Fin n → ℤ) :
    Phi P ν (Y.chiVec n) β = Y.R n β := by
  suffices key : ∀ k : ℕ, ∀ Z : MWTab, Z.lengths.card = k → Z.EntriesLT n →
      (∀ C ∈ Z.cols, C.Nonempty) → Z.ColCond → ∀ ν' : YoungDiagram, Z.HasShape ν' →
        ∀ β', Phi P ν' (Z.chiVec n) β' = Z.R n β' from
    key _ Y rfl hY hne hC ν hnu β
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Z hZk hZ hZne hZC ν' hZν β'
    -- no column: Lemma 8.1 with no column, where `Φ = R = 1`
    by_cases h0 : k = 0
    · have hnil : Z.cols = [] := by
        rw [h0, Finset.card_eq_zero] at hZk
        rcases hZc : Z.cols with _ | ⟨C, l⟩
        · rfl
        · exfalso
          have : C.card ∈ Z.lengths := by
            simp [lengths, hZc]
          rw [hZk] at this
          exact Finset.notMem_empty _ this
      exact Phi_eq_R_oneRow hV hH hP1 hP Z hZ
        (fun C hC => by rw [hnil] at hC; exact absurd hC List.not_mem_nil) ν' hZν β'
    -- one block: Proposition 11.1
    by_cases h1 : k = 1
    · obtain ⟨L, hL⟩ := Finset.card_eq_one.1 (hZk.trans h1)
      have hcard : ∀ C ∈ Z.cols, C.card = L := by
        intro C hC
        have : C.card ∈ Z.lengths := by
          simp only [lengths, List.mem_toFinset, List.mem_map]
          exact ⟨C, hC, rfl⟩
        rw [hL] at this
        exact Finset.mem_singleton.1 this
      exact Phi_eq_R_rect hV hH hP1 hE hP Z hZ hZne hZC hcard ν' hZν β'
    -- at least two blocks: Lemmas 12.4 and 12.1
    have h2 : 2 ≤ Z.lengths.card := by omega
    have hlen : Z.lengths.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨ν₀, hν₀⟩ := exists_hasShape Z.lowBlocks
    have hlowsub : ∀ C ∈ Z.lowBlocks.cols, C ∈ Z.cols := fun C hC => (List.mem_filter.1 hC).1
    have htopsub : ∀ C ∈ Z.topBlock.cols, C ∈ Z.cols := fun C hC => (List.mem_filter.1 hC).1
    have htopcard : ∀ C ∈ Z.topBlock.cols, C.card = Z.topLen := fun C hC => by
      simpa [topBlock, block] using (List.mem_filter.1 hC).2
    have hlowR := ih (k - 1) (by omega) Z.lowBlocks
      (by have := card_lengths_lowBlocks Z hlen; omega)
      (fun C hC => hZ C (hlowsub C hC)) (fun C hC => hZne C (hlowsub C hC))
      (fun C hC D hD => hZC C (hlowsub C hC) D (hlowsub D hD)) ν₀ hν₀ β'
    have htopR := Phi_eq_R_rect hV hH hP1 hE hP Z.topBlock (fun C hC => hZ C (htopsub C hC))
      (fun C hC => hZne C (htopsub C hC))
      (fun C hC D hD => hZC C (htopsub C hC) D (htopsub D hD)) htopcard _
      (hasShape_rect Z.topBlock htopcard rfl) (β' + fun j : Fin n => (Z.lowBlocks.chi j : ℤ))
    rw [Phi_blocks hV hP Z hZ hZne hZC h2 ν' ν₀ hZν hν₀ β', R_blocks Z hZC h2 β',
      hlowR]
    congr 1

end PairForm

/-! ## Theorem 2.13 and its consequences -/

namespace MWTab

/-- `psiBlocks` does not change when the empty columns are removed: the block of empty columns
has one class. -/
theorem psiBlocks_filter_nonempty {G : Type*} [DivisionCommMonoid G] (b : ℤ → ℕ → G)
    (Y : MWTab) : (⟨Y.cols.filter fun C => C.Nonempty⟩ : MWTab).psiBlocks b = Y.psiBlocks b := by
  classical
  set Y' : MWTab := ⟨Y.cols.filter fun C => C.Nonempty⟩ with hY'
  rw [psiBlocks_eq_prod_blockFactor, psiBlocks_eq_prod_blockFactor]
  have hsub : Y'.lengths ⊆ Y.lengths := by
    intro L hL
    simp only [lengths, List.mem_toFinset, List.mem_map, hY', List.mem_filter] at hL ⊢
    obtain ⟨C, ⟨hC, _⟩, rfl⟩ := hL
    exact ⟨C, hC, rfl⟩
  have hblock : ∀ L ∈ Y'.lengths, Y'.block L = Y.block L := by
    intro L hL
    have hL0 : L ≠ 0 := by
      simp only [lengths, List.mem_toFinset, List.mem_map, hY', List.mem_filter,
        decide_eq_true_eq] at hL
      obtain ⟨C, ⟨_, hCne⟩, rfl⟩ := hL
      exact (Finset.card_pos.2 hCne).ne'
    simp only [block, hY', List.filter_filter]
    refine List.filter_congr fun C _ => ?_
    by_cases hC : C.card = L
    · have : C.Nonempty := Finset.card_pos.1 (by omega)
      simp [hC, this]
    · simp [hC]
  rw [Finset.prod_congr rfl fun L hL => by rw [hblock L hL]]
  refine Finset.prod_subset hsub fun L hL hL' => ?_
  apply blockFactor_of_forall_eq b _ ∅
  intro S hS
  obtain ⟨hSY, hSL⟩ := List.mem_filter.1 hS
  simp only [decide_eq_true_eq] at hSL
  by_contra hne
  apply hL'
  simp only [lengths, List.mem_toFinset, List.mem_map, hY', List.mem_filter, decide_eq_true_eq]
  exact ⟨S, ⟨hSY, Finset.nonempty_iff_ne_empty.2 hne⟩, hSL⟩

end MWTab

/-- **Theorem 2.13 (the pair form), from results of Macdonald.** Let `μ`, `ν`, `λ` be partitions and
let the columns of `Y` satisfy the column condition, with shape `ν` and content `λ - μ`. Then the
coefficient of `P_λ` in `P_μ P_ν` is `ψ^bl_Y Π_{j<k} Π_{x<N j k} b(λ_j - λ_k + x, k - j) /
b(μ_j - μ_k - 1 - x, k - j - 1)` (`psiBlocks macB * pairProd μ λ macB`), with `x / b(-1, 0) = 0`
in Lean, the convention `b(-1, 0)^{-1} = 0` of the note. No semistandard hypothesis, no row gaps,
and empty columns are allowed. Proof: with `n = ℓ(λ)`, after removing the empty columns,
from Theorem 7.3 at `X(μ)`, Lemma 6.5(b) and Lemma 7.2. -/
theorem pair_form (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue)
    (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    macPCoeff macQ macT P (P μ * P ν) lam = Y.psiBlocks macB * Y.pairProd μ lam macB := by
  classical
  set n := lam.length with hn
  set Y' : MWTab := ⟨Y.cols.filter fun C => C.Nonempty⟩ with hY'
  have hsubY : ∀ C ∈ Y'.cols, C ∈ Y.cols := fun C hC => (List.mem_filter.1 hC).1
  have hchi : ∀ j, Y'.chi j = Y.chi j := by
    intro j
    unfold MWTab.chi
    simp only [hY', List.filter_filter]
    congr 1
    refine List.filter_congr fun C _ => ?_
    by_cases hj : j ∈ C
    · have : C.Nonempty := ⟨j, hj⟩
      simp [hj, this]
    · simp [hj]
  have hN : ∀ j k, Y'.N j k = Y.N j k := by
    intro j k
    unfold MWTab.N
    simp only [hY', List.filter_filter]
    congr 1
    refine List.filter_congr fun C _ => ?_
    by_cases hk : k ∈ C
    · have : C.Nonempty := ⟨k, hk⟩
      simp [hk, this]
    · simp [hk]
  -- the rows of the columns are rows of `λ`
  have hYn : Y.EntriesLT n := by
    intro C hC x hx
    have hpos : 0 < Y.chi x :=
      List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨hC, by simpa using hx⟩))
    have h1 : (x, 0) ∈ lam := by rw [mem_iff_lt_rowLen, hlam]; omega
    rw [mem_iff_lt_colLen] at h1
    exact h1
  have hY'n : Y'.EntriesLT n := fun C hC => hYn C (hsubY C hC)
  have hY'ne : ∀ C ∈ Y'.cols, C.Nonempty := fun C hC => by
    simpa using (List.mem_filter.1 hC).2
  have hY'C : Y'.ColCond := fun C hC' D hD' => hC C (hsubY C hC') D (hsubY D hD')
  have hY'nu : Y'.HasShape ν := by
    intro r
    rw [hnu r]
    simp only [hY', List.filter_filter]
    congr 1
    refine List.filter_congr fun C _ => ?_
    by_cases hr : r < C.card
    · have : C.Nonempty := Finset.card_pos.1 (by omega)
      simp [hr, this]
    · simp [hr]
  have hR : Y'.R n (PairForm.rowVec n μ) = Y.R n (PairForm.rowVec n μ) := by
    unfold MWTab.R
    rw [MWTab.psiBlocks_filter_nonempty]
    simp only [hN]
  have hμlam : ∀ i, μ.rowLen i ≤ lam.rowLen i := fun i => by rw [hlam]; omega
  have hμlen : μ.length ≤ n := by
    by_contra hlt
    push_neg at hlt
    have h1 : (n, 0) ∈ μ := mem_iff_lt_colLen.2 hlt
    rw [mem_iff_lt_rowLen] at h1
    have h2 : (n, 0) ∈ lam := mem_iff_lt_rowLen.2 (lt_of_lt_of_le h1 (hμlam n))
    rw [mem_iff_lt_colLen] at h2
    exact lt_irrefl _ h2
  -- Lemma 6.5(b), Theorem 7.3 for the nonempty columns, Lemma 7.2
  rw [PairForm.chains_g hV hP μ ν lam hμlen le_rfl,
    if_pos fun i : Fin n => hμlam i]
  have e1 : (fun i : Fin n => lam.rowLen i - μ.rowLen i) = Y'.chiVec n := by
    funext i
    rw [hlam]
    simp [MWTab.chiVec, hchi]
  rw [e1, PairForm.Phi_eq_R hV hH hP1 hE hP Y' hY'n hY'ne hY'C ν hY'nu, hR,
    Y.R_rowVec_eq_pairProd hYn μ lam hlam]

/-- **`matveev_wei_2301_06500v1_thm_1_4_pair_form` from `pair_form` and `macdonald1995_vi_eq_6_19_norm_formula`.** For a triple as in `matveev_wei_2301_06500v1_thm_1_4_pair_form`:
`macPair = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_{q,t}`, `⟨P_μ P_ν, P_λ⟩_{q,t} = macPCoeff · ⟨P_λ, P_λ⟩_{q,t}`,
`c_λ ⟨P_λ, P_λ⟩_{q,t} = c'_λ` (`macdonald1995_vi_eq_6_19_norm_formula`), and `macPCoeff = psiBlocks macB · pairProd`
(`pair_form`). The semistandard hypothesis and the row gaps of `matveev_wei_2301_06500v1_thm_1_4_pair_form` are not used. The
proof is that of `mwPairForm_of_mwFormula` with `pair_form` in place of the three hypotheses. -/
theorem mwPairForm_of_pairForm (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri)
    (hP1 : macdonald1995_vi_eq_4_9_one_row) (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) (hN : macdonald1995_vi_eq_6_19_norm_formula) : matveev_wei_2301_06500v1_thm_1_4_pair_form := by
  intro P hP Y μ ν lam _ hC hlam hnu _
  have hF := pair_form hV hH hP1 hE P hP Y hC μ ν lam hlam hnu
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

/-- **The rule for the Macdonald coefficient from results of Macdonald only.** Let `P` be a family with
`IsMacdonaldP`. For the columns of a semistandard tableau of shape `ν` (`hnu`) and content
`λ - μ` (`hlam`) that satisfy the column condition and the row gaps
`μ_j - μ_{j+1} ≥ N j (j+1)`, the diagram `D` of the rule has weight `0` and
`⟨J_μ J_ν, J_λ⟩_{q,t} = [D]` with Macdonald hooks. The hypotheses are `macdonald1995_vi_eq_6_24_iv_vertical_pieri`,
`macdonald1995_vi_eq_6_24_i_horizontal_pieri`, `macdonald1995_vi_eq_4_9_one_row`, `macdonald1995_vi_eq_4_15_d1_eigenvalue` and `macdonald1995_vi_eq_6_19_norm_formula`. -/
theorem mw_rule_of_macdonald (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri)
    (hP1 : macdonald1995_vi_eq_4_9_one_row) (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P) (Y : MWTab)
    (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) :=
  mw_rule (mwPairForm_of_pairForm hV hH hP1 hE hN) P hP Y hss hC μ ν lam hlam hnu hgap

end

/-! ## Example 7.4

`n = 3` and `𝒴 = {{1, 2}, {1, 3}}` in the note, which is `{{0, 1}, {0, 2}}` here, with shape
`(2, 2)` and content `χ = (2, 1, 1)`. The decidable data (`Ch`, `N`, the classes, the column
condition, the complement) are evaluated. The identities in `ℚ(q,t)` for the weights of the three
chains, `ψ^bl` and `R_𝒴` are proved. The identity for `Φ_{(2,2),χ}` is proved from
`d((2,2); (3,1)) = -(1-q)(1+t)/(1-qt)`, which is computed from the orthogonality of `P_{(2,2)}`
to `P_{(2,1,1)}` and to `P_{(1^4)}`. -/

namespace PairForm.Example44

/-- The columns `{0, 1}`, `{0, 2}`. -/
def Y : MWTab := ⟨[{0, 1}, {0, 2}]⟩

/-- The content `(2, 1, 1)`. -/
def χ : Fin 3 → ℕ := ![2, 1, 1]

example : Y.chiVec 3 = χ := by native_decide

example : Y.ColCond ∧ Y.EntriesLT 3 := by native_decide

example : Y.N 1 2 = 1 ∧ Y.N 2 1 = 1 ∧ Y.N 0 1 = 0 ∧ Y.N 0 2 = 0 ∧ Y.N 1 0 = 1 ∧ Y.N 2 0 = 1 := by
  native_decide

example : Y.lengths = {2} ∧ (Y.bigClasses 2 0).length = 2 ∧ (Y.bigClasses 2 1).length = 0 := by
  native_decide

example : Ch χ [2, 2] = {[{0, 1}, {0, 2}], [{0, 2}, {0, 1}]} := by native_decide

example : Ch χ [3, 1] = {[{0, 1, 2}, {0}]} := by native_decide

example : Ch χ [4] = ∅ := by native_decide

example : Ch χ [2, 1, 1] ≠ ∅ := by native_decide

example : (Y.compl 3).cols = [{0}, {1}] := by native_decide

/-- The weights of the chains of Example 7.4: `W_{({0,1},{0,2})} = G^{(-1,0)}_{12}`,
`W_{({0,2},{0,1})} = G^{(0,0)}_{12}` and `W_{({0,1,2},{0})} = 1` (rows from `0`). -/
theorem weights (β : Fin 3 → ℤ) :
    W [{0, 1}, {0, 2}] β = Gfac (-1) 0 1 2 β ∧ W [{0, 2}, {0, 1}] β = Gfac 0 0 1 2 β ∧
      W [{0, 1, 2}, {0}] β = 1 := by
  have f1 : ∀ k : Fin 3, k ∈ ({0, 1} : Finset (Fin 3)) →
      Finset.univ.filter (fun j => j < k ∧ j ∉ ({0, 1} : Finset (Fin 3))) = ∅ := by decide
  have f2 : Finset.univ.filter (fun j : Fin 3 => j < 2 ∧ j ∉ ({0, 2} : Finset (Fin 3))) = {1} := by
    decide
  have f3 : Finset.univ.filter (fun j : Fin 3 => j < 0 ∧ j ∉ ({0, 2} : Finset (Fin 3))) = ∅ := by
    decide
  have f4 : ∀ k : Fin 3, k ∈ ({0, 1, 2} : Finset (Fin 3)) →
      Finset.univ.filter (fun j => j < k ∧ j ∉ ({0, 1, 2} : Finset (Fin 3))) = ∅ := by decide
  have f5 : Finset.univ.filter (fun j : Fin 3 => j < 0 ∧ j ∉ ({0} : Finset (Fin 3))) = ∅ := by
    decide
  have p01 : ∀ β' : Fin 3 → ℤ, PsiSet {0, 1} β' = 1 := by
    intro β'
    unfold PsiSet
    exact Finset.prod_eq_one fun k hk => by rw [f1 k hk, Finset.prod_empty]
  have p02 : ∀ β' : Fin 3 → ℤ, PsiSet {0, 2} β' = Gfac 0 0 1 2 β' := by
    intro β'
    unfold PsiSet
    rw [Finset.prod_insert (by decide), Finset.prod_singleton, f3, f2, Finset.prod_empty,
      Finset.prod_singleton, one_mul]
  have p012 : ∀ β' : Fin 3 → ℤ, PsiSet {0, 1, 2} β' = 1 := by
    intro β'
    unfold PsiSet
    exact Finset.prod_eq_one fun k hk => by rw [f4 k hk, Finset.prod_empty]
  have p0 : ∀ β' : Fin 3 → ℤ, PsiSet {0} β' = 1 := by
    intro β'
    unfold PsiSet
    rw [Finset.prod_singleton, f5, Finset.prod_empty]
  refine ⟨?_, ?_, ?_⟩
  · simp only [W, p01, p02, mul_one, one_mul]
    rw [Gfac_shift]
    congr 1
  · simp only [W, p01, p02, mul_one]
  · simp only [W, p012, p0, mul_one]

/-- `ψ^bl_𝒴 = b(0, 0) / b(1, 0)`: one block with two classes of one column. -/
theorem psiBlocks_eq : Y.psiBlocks macB = macB 0 0 * (macB 1 0)⁻¹ := by
  have h1 : Y.lengths = {2} := by decide
  have h2 : (Y.block 2).length = 2 := by decide
  have h3 : (Y.bigClasses 2 0).length = 2 := by decide
  have h4 : (Y.bigClasses 2 1).length = 0 := by decide
  unfold MWTab.psiBlocks
  rw [h1, Finset.prod_singleton, h2, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, h3, h4]
  norm_num

/-- `R_𝒴 = b(0, 0) b(1, 0)^{-1} G^{(0,1)}_{12}` (rows from `0`). -/
theorem R_eq (β : Fin 3 → ℤ) : Y.R 3 β = macB 0 0 * (macB 1 0)⁻¹ * Gfac 0 1 1 2 β := by
  unfold MWTab.R
  rw [psiBlocks_eq]
  congr 1
  have hN01 : Y.N 0 1 = 0 := by decide
  have hN02 : Y.N 0 2 = 0 := by decide
  have hN12 : Y.N 1 2 = 1 := by decide
  have hN21 : Y.N 2 1 = 1 := by decide
  have f0 : (Finset.univ.filter fun j : Fin 3 => j < 0) = ∅ := by decide
  have f1 : (Finset.univ.filter fun j : Fin 3 => j < 1) = {0} := by decide
  have f2 : (Finset.univ.filter fun j : Fin 3 => j < 2) = {0, 1} := by decide
  rw [Fin.prod_univ_three, f0, f1, f2]
  simp [hN01, hN02, hN12, hN21]

/-! ### The coefficient `d((2,2); (3,1))`

The expansions of `e_κ` for `|κ| = 4` in power sums, and the elimination that gives
`d((2,2); (3,1)) = -(1-q)(1+t)/(1-qt)` from the orthogonality of `P_{(2,2)}` to `P_{(2,1,1)}` and
to `P_{(1^4)}`. -/

section Coeff22

open MvPolynomial

/-- Newton's identity `k e_k = (-1)^{k+1} Σ_{a < k} (-1)^a e_a p_{k-a}`. -/
theorem natCast_mul_eFun (k : ℕ) (hk : k ≠ 0) :
    ((k : ℕ) : SymFun QQt) * eFun k = (-1) ^ (k + 1) *
      ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
        (-1) ^ a.1 * eFun a.1 * pNat a.2 := by
  rw [eFun_eq hk, smul_eq_C_mul, ← mul_assoc, ← map_natCast (C : QQt →+* SymFun QQt), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hk), map_one, one_mul]

theorem pNat_one : (pNat 1 : SymFun QQt) = p 1 := by rw [pNat, dif_pos one_pos]; rfl
theorem pNat_two : (pNat 2 : SymFun QQt) = p 2 := by rw [pNat, dif_pos (by norm_num)]; rfl
theorem pNat_three : (pNat 3 : SymFun QQt) = p 3 := by rw [pNat, dif_pos (by norm_num)]; rfl
theorem pNat_four : (pNat 4 : SymFun QQt) = p 4 := by rw [pNat, dif_pos (by norm_num)]; rfl

theorem eFun_one' : (eFun 1 : SymFun QQt) = p 1 := by
  have h := natCast_mul_eFun 1 one_ne_zero
  rw [show (Finset.HasAntidiagonal.antidiagonal 1).filter (fun a : ℕ × ℕ => a.1 < 1) = {(0, 1)} by decide,
    Finset.sum_singleton, eFun_zero, pNat_one] at h
  simp only [Nat.cast_one, one_mul, pow_zero, mul_one] at h
  rw [h]
  norm_num

theorem eFun_two' : (2 : SymFun QQt) * eFun 2 = p 1 * p 1 - p 2 := by
  have h := natCast_mul_eFun 2 two_ne_zero
  rw [show (Finset.HasAntidiagonal.antidiagonal 2).filter (fun a : ℕ × ℕ => a.1 < 2) = {(0, 2), (1, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, eFun_zero, eFun_one', pNat_two,
    pNat_one] at h
  rw [show ((2 : ℕ) : SymFun QQt) = 2 by norm_num] at h
  rw [h]
  ring

theorem eFun_three' : (6 : SymFun QQt) * eFun 3 = p 1 ^ 3 - 3 * p 1 * p 2 + 2 * p 3 := by
  have h := natCast_mul_eFun 3 (by norm_num)
  rw [show (Finset.HasAntidiagonal.antidiagonal 3).filter (fun a : ℕ × ℕ => a.1 < 3) =
      {(0, 3), (1, 2), (2, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, eFun_zero,
    eFun_one', pNat_three, pNat_two, pNat_one] at h
  rw [show ((3 : ℕ) : SymFun QQt) = 3 by norm_num] at h
  linear_combination 2 * h + (p 1 : SymFun QQt) * eFun_two'

theorem eFun_four' : (24 : SymFun QQt) * eFun 4 =
    p 1 ^ 4 - 6 * p 1 ^ 2 * p 2 + 3 * p 2 ^ 2 + 8 * p 1 * p 3 - 6 * p 4 := by
  have h := natCast_mul_eFun 4 (by norm_num)
  rw [show (Finset.HasAntidiagonal.antidiagonal 4).filter (fun a : ℕ × ℕ => a.1 < 4) =
      {(0, 4), (1, 3), (2, 2), (3, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, eFun_zero, eFun_one', pNat_four, pNat_three, pNat_two, pNat_one] at h
  rw [show ((4 : ℕ) : SymFun QQt) = 4 by norm_num] at h
  linear_combination 6 * h + (-3 * (p 2 : SymFun QQt)) * eFun_two' + (p 1 : SymFun QQt) * eFun_three'

theorem one_add_macQ_mul_macT_ne_zero : (1 + macQ * macT : QQt) ≠ 0 := by
  intro h0
  have hp : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    simpa [macQ, macT] using h0
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) hp
  simp at this

/-- The power-sum type `(1^4)`, the first of the five power-sum types of degree `4`. -/
noncomputable def ρ0 : PowType := Finsupp.single 1 4
/-- The power-sum type `(2,1,1)`. -/
noncomputable def ρ1 : PowType := Finsupp.single 1 2 + Finsupp.single 2 1
/-- The power-sum type `(2,2)`. -/
noncomputable def ρ2 : PowType := Finsupp.single 2 2
/-- The power-sum type `(3,1)`. -/
noncomputable def ρ3 : PowType := Finsupp.single 1 1 + Finsupp.single 3 1
/-- The power-sum type `(4)`. -/
noncomputable def ρ4 : PowType := Finsupp.single 4 1

theorem p1_pow_four : (p 1 ^ 4 : SymFun QQt) = monomial ρ0 1 := by
  rw [p, X_pow_eq_monomial]; rfl
theorem p1_sq_p2 : (p 1 ^ 2 * p 2 : SymFun QQt) = monomial ρ1 1 := by
  rw [p, p, X_pow_eq_monomial, X, monomial_mul, one_mul]; rfl
theorem p2_sq : (p 2 ^ 2 : SymFun QQt) = monomial ρ2 1 := by
  rw [p, X_pow_eq_monomial]; rfl
theorem p1_p3 : (p 1 * p 3 : SymFun QQt) = monomial ρ3 1 := by
  rw [p, p, X, X, monomial_mul, one_mul]; rfl
theorem p4_eq : (p 4 : SymFun QQt) = monomial ρ4 1 := by
  rw [p, X]; rfl

theorem ρ_one : ρ0 1 = 4 ∧ ρ1 1 = 2 ∧ ρ2 1 = 0 ∧ ρ3 1 = 1 ∧ ρ4 1 = 0 := by
  simp [ρ0, ρ1, ρ2, ρ3, ρ4, Finsupp.single_apply]

theorem ρ_two : ρ2 2 = 2 ∧ ρ4 2 = 0 := by
  simp [ρ2, ρ4, Finsupp.single_apply]

theorem ρ_ne : ρ0 ≠ ρ1 ∧ ρ0 ≠ ρ2 ∧ ρ0 ≠ ρ3 ∧ ρ0 ≠ ρ4 ∧ ρ1 ≠ ρ2 ∧ ρ1 ≠ ρ3 ∧ ρ1 ≠ ρ4 ∧
    ρ2 ≠ ρ3 ∧ ρ2 ≠ ρ4 ∧ ρ3 ≠ ρ4 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := ρ_one
  obtain ⟨h22, h42⟩ := ρ_two
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  all_goals first
    | (have := congrArg (fun f : PowType => f 1) h; simp only [h0, h1, h2, h3, h4] at this;
       omega)
    | (have := congrArg (fun f : PowType => f 2) h; simp only [h22, h42] at this; omega)

/-- `V a_0 … a_4 = a_0 p_1^4 + a_1 p_1^2 p_2 + a_2 p_2^2 + a_3 p_1 p_3 + a_4 p_4`. -/
noncomputable def V (a0 a1 a2 a3 a4 : QQt) : SymFun QQt :=
  C a0 * monomial ρ0 1 + C a1 * monomial ρ1 1 + C a2 * monomial ρ2 1 + C a3 * monomial ρ3 1 +
    C a4 * monomial ρ4 1

/-- The Macdonald form on the span of the five power-sum products of degree `4`. -/
theorem macForm_V (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : QQt) :
    macForm macQ macT (V a0 a1 a2 a3 a4) (V b0 b1 b2 b3 b4) =
      a0 * b0 * macWeight macQ macT ρ0 + a1 * b1 * macWeight macQ macT ρ1 +
        a2 * b2 * macWeight macQ macT ρ2 + a3 * b3 * macWeight macQ macT ρ3 +
          a4 * b4 * macWeight macQ macT ρ4 := by
  classical
  obtain ⟨n01, n02, n03, n04, n12, n13, n14, n23, n24, n34⟩ := ρ_ne
  have hsupp : (V a0 a1 a2 a3 a4).support ⊆ {ρ0, ρ1, ρ2, ρ3, ρ4} := by
    intro σ hσ
    by_contra hσS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσS
    obtain ⟨s0, s1, s2, s3, s4⟩ := hσS
    apply mem_support_iff.1 hσ
    simp [V, coeff_add, coeff_C_mul, coeff_monomial, Ne.symm s0, Ne.symm s1, Ne.symm s2,
      Ne.symm s3, Ne.symm s4]
  unfold macForm
  rw [diagForm_eq_sum_of_subset _ hsupp, Finset.sum_insert (by simp [n01, n02, n03, n04]),
    Finset.sum_insert (by simp [n12, n13, n14]), Finset.sum_insert (by simp [n23, n24]),
    Finset.sum_insert (by simp [n34]), Finset.sum_singleton]
  simp [V, coeff_add, coeff_C_mul, coeff_monomial, n01, n02, n03, n04, n12, n13, n14, n23, n24,
    n34, Ne.symm n01, Ne.symm n02, Ne.symm n03, Ne.symm n04, Ne.symm n12, Ne.symm n13,
    Ne.symm n14, Ne.symm n23, Ne.symm n24, Ne.symm n34]
  ring

theorem support_ρ_sub (ρ : PowType) (hρ : ρ = ρ0 ∨ ρ = ρ1 ∨ ρ = ρ2 ∨ ρ = ρ3 ∨ ρ = ρ4) :
    ρ.support ⊆ ({1, 2, 3, 4} : Finset ℕ+) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  rcases hρ with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [ρ0, ρ1, ρ2, ρ3, ρ4, Finsupp.add_apply, Finsupp.single_apply] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push_neg at hne
      obtain ⟨a, b, c, d⟩ := hne
      simp [Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d] at hk

/-- The weights `z_ρ Π_k ((1-q^k)/(1-t^k))^{ρ_k}` of the five power-sum types of degree `4`. -/
theorem macWeight_ρ :
    macWeight macQ macT ρ0 = 24 * ((1 - macQ) / (1 - macT)) ^ 4 ∧
    macWeight macQ macT ρ1 = 4 * (((1 - macQ) / (1 - macT)) ^ 2 * ((1 - macQ ^ 2) / (1 - macT ^ 2))) ∧
    macWeight macQ macT ρ2 = 8 * ((1 - macQ ^ 2) / (1 - macT ^ 2)) ^ 2 ∧
    macWeight macQ macT ρ3 = 3 * ((1 - macQ) / (1 - macT) * ((1 - macQ ^ 3) / (1 - macT ^ 3))) ∧
    macWeight macQ macT ρ4 = 4 * ((1 - macQ ^ 4) / (1 - macT ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [macWeight_eq_prod _ _ _ (support_ρ_sub _ (by simp))]
    simp only [ρ0, ρ1, ρ2, ρ3, ρ4, Finsupp.add_apply, Finsupp.single_apply]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [Nat.factorial]
    try ring

theorem V_add (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : QQt) :
    V a0 a1 a2 a3 a4 + V b0 b1 b2 b3 b4 = V (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) := by
  unfold V
  simp only [map_add]
  ring

theorem C_mul_V (c a0 a1 a2 a3 a4 : QQt) :
    C c * V a0 a1 a2 a3 a4 = V (c * a0) (c * a1) (c * a2) (c * a3) (c * a4) := by
  unfold V
  simp only [map_mul]
  ring

theorem eq_C_inv_mul {k : ℕ} (hk : (k : QQt) ≠ 0) {f g : SymFun QQt}
    (h : (k : SymFun QQt) * f = g) : f = C (k : QQt)⁻¹ * g := by
  rw [← h, ← mul_assoc, show ((k : ℕ) : SymFun QQt) = C (k : QQt) from (map_natCast C k).symm,
    ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]

/-- The partition `(3, 1)`. -/
def p31 : YoungDiagram := ofRowLens [3, 1] (by decide)

/-- The partition `(2, 1, 1)`. -/
def p211 : YoungDiagram := ofRowLens [2, 1, 1] (by decide)

/-- `4 e_{(2,2)} = p_1^4 - 2 p_1^2 p_2 + p_2^2`. -/
theorem eProd_rect22 : (eProd (rect 2 2) : SymFun QQt) =
    V ((4 : ℕ) : QQt)⁻¹ (((4 : ℕ) : QQt)⁻¹ * -2) ((4 : ℕ) : QQt)⁻¹ 0 0 := by
  have h : ((4 : ℕ) : SymFun QQt) * eProd (rect 2 2) = V 1 (-2) 1 0 0 := by
    rw [eProd, rowLens_rect (by norm_num : 1 ≤ 2)]
    simp only [List.replicate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    unfold V
    simp only [map_one, map_zero, map_neg, map_ofNat, one_mul, zero_mul, add_zero]
    rw [← p1_pow_four, ← p1_sq_p2, ← p2_sq]
    push_cast
    linear_combination (2 * eFun 2 + p 1 * p 1 - p 2 : SymFun QQt) * eFun_two'
  rw [eq_C_inv_mul (by norm_num) h, C_mul_V]
  simp only [mul_one, mul_zero]

/-- `6 e_{(3,1)} = p_1^4 - 3 p_1^2 p_2 + 2 p_1 p_3`. -/
theorem eProd_p31 : (eProd p31 : SymFun QQt) =
    V ((6 : ℕ) : QQt)⁻¹ (((6 : ℕ) : QQt)⁻¹ * -3) 0 (((6 : ℕ) : QQt)⁻¹ * 2) 0 := by
  have h : ((6 : ℕ) : SymFun QQt) * eProd p31 = V 1 (-3) 0 2 0 := by
    rw [eProd, show p31.rowLens = [3, 1] from rowLens_ofRowLens_eq_self (by decide)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, eFun_one']
    unfold V
    simp only [map_one, map_zero, map_neg, map_ofNat, one_mul, zero_mul, add_zero]
    rw [← p1_pow_four, ← p1_sq_p2, ← p1_p3]
    push_cast
    linear_combination (p 1 : SymFun QQt) * eFun_three'
  rw [eq_C_inv_mul (by norm_num) h, C_mul_V]
  simp only [mul_one, mul_zero]

/-- `24 e_{(4)} = p_1^4 - 6 p_1^2 p_2 + 3 p_2^2 + 8 p_1 p_3 - 6 p_4`. -/
theorem eProd_rect41 : (eProd (rect 4 1) : SymFun QQt) =
    V ((24 : ℕ) : QQt)⁻¹ (((24 : ℕ) : QQt)⁻¹ * -6) (((24 : ℕ) : QQt)⁻¹ * 3)
      (((24 : ℕ) : QQt)⁻¹ * 8) (((24 : ℕ) : QQt)⁻¹ * -6) := by
  have h : ((24 : ℕ) : SymFun QQt) * eProd (rect 4 1) = V 1 (-6) 3 8 (-6) := by
    rw [eProd, rowLens_rect (by norm_num : 1 ≤ 4)]
    simp only [List.replicate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    unfold V
    simp only [map_one, map_zero, map_neg, map_ofNat, one_mul, zero_mul, add_zero]
    rw [← p1_pow_four, ← p1_sq_p2, ← p2_sq, ← p1_p3, ← p4_eq]
    push_cast
    linear_combination eFun_four'
  rw [eq_C_inv_mul (by norm_num) h, C_mul_V]
  simp only [mul_one]

theorem p31_rows : p31.rowLen 0 = 3 ∧ p31.rowLen 1 = 1 ∧ p31.length = 2 := by
  refine ⟨rowLen_ofRowLens (w := [3, 1]) ⟨0, by decide⟩, rowLen_ofRowLens (w := [3, 1]) ⟨1, by decide⟩,
    ?_⟩
  rw [YoungDiagram.length, ← length_rowLens,
    show p31.rowLens = [3, 1] from rowLens_ofRowLens_eq_self (by decide)]
  rfl

theorem p31_size : p31.size = 4 := by
  obtain ⟨h0, h1, hl⟩ := p31_rows
  rw [size_eq_sum_range p31 (show p31.colLen 0 ≤ 2 from hl.le), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, h0, h1]

theorem p211_transpose : p211.transpose = p31 := YoungDiagram.ext (by decide)

theorem p211_rows : p211.length = 3 ∧ p211.rowLen 1 = 1 := by
  refine ⟨?_, rowLen_ofRowLens (w := [2, 1, 1]) ⟨1, by decide⟩⟩
  rw [YoungDiagram.length, ← length_rowLens,
    show p211.rowLens = [2, 1, 1] from rowLens_ofRowLens_eq_self (by decide)]
  rfl

/-- A partition of `4` with first row at least `3` is `(3, 1)` or `(4)`. -/
theorem eq_p31_or_rect41 (κ : YoungDiagram) (hs : κ.size = 4) (h3 : 3 ≤ κ.rowLen 0) :
    κ = p31 ∨ κ = rect 4 1 := by
  have hl : κ.length ≤ 4 := hs ▸ length_le_size κ
  have hsum := size_eq_sum_range κ (show κ.colLen 0 ≤ 4 from hl)
  rw [hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hsum
  have a1 := κ.rowLen_anti 1 2 (by norm_num)
  have a2 := κ.rowLen_anti 2 3 (by norm_num)
  obtain ⟨p0, p1, pl⟩ := p31_rows
  by_cases h4 : κ.rowLen 0 = 4
  · right
    refine ext_of_rowLen_lt (n := 4) hl ((length_ofAntitone_le _ _).trans (by norm_num))
      fun i hi => ?_
    rw [rowLen_rect]
    interval_cases i <;> simp <;> omega
  · left
    refine ext_of_rowLen_lt (n := 4) hl (pl.le.trans (by norm_num)) fun i hi => ?_
    interval_cases i
    · omega
    · omega
    · rw [rowLen_eq_zero_of_length_le (show p31.length ≤ 2 from pl.le)]; omega
    · rw [rowLen_eq_zero_of_length_le (show p31.length ≤ 3 by omega)]; omega

theorem rect22_ne : rect 2 2 ≠ p31 ∧ rect 2 2 ≠ rect 4 1 ∧ p31 ≠ rect 4 1 ∧ rect 2 2 ≠ rect 1 4 ∧
    rect 2 2 ≠ p211 := by
  obtain ⟨p0, _, _⟩ := p31_rows
  obtain ⟨_, q1⟩ := p211_rows
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun σ : YoungDiagram => σ.rowLen 0) h
    simp only [rowLen_rect, p0] at this
    norm_num at this
  · have := congrArg (fun σ : YoungDiagram => σ.rowLen 0) h
    simp only [rowLen_rect] at this
    norm_num at this
  · have := congrArg (fun σ : YoungDiagram => σ.rowLen 0) h
    simp only [rowLen_rect, p0] at this
    norm_num at this
  · have := congrArg (fun σ : YoungDiagram => σ.rowLen 0) h
    simp only [rowLen_rect] at this
    norm_num at this
  · have := congrArg (fun σ : YoungDiagram => σ.rowLen 1) h
    simp only [rowLen_rect, q1] at this
    norm_num at this

/-- If `a D(w) = N(w)` and `W_i = w_i E` for `i ≤ 4`, then `a D(W) = N(W)`, where
`D(w) = A(w)^2 - (w_0/36 + w_1/4 + w_3/9) S(w)` and
`N(w) = (w_0/24 + w_1/4) S(w) - (w_0 + 12 w_1 + 3 w_2)/96 · A(w)`, with
`A(w) = w_0/144 + w_1/8 + w_3/9` and `S(w) = (w_0 + 36 w_1 + 9 w_2 + 64 w_3 + 36 w_4)/576`. -/
theorem quad_scale (a w0 w1 w2 w3 w4 E W0 W1 W2 W3 W4 : QQt) (h0 : w0 * E = W0)
    (h1 : w1 * E = W1) (h2 : w2 * E = W2) (h3 : w3 * E = W3) (h4 : w4 * E = W4)
    (key : a * ((w0 / 144 + w1 / 8 + w3 / 9) ^ 2 - (w0 / 36 + w1 / 4 + w3 / 9) *
      ((w0 + 36 * w1 + 9 * w2 + 64 * w3 + 36 * w4) / 576)) =
      (w0 / 24 + w1 / 4) * ((w0 + 36 * w1 + 9 * w2 + 64 * w3 + 36 * w4) / 576) -
        (w0 + 12 * w1 + 3 * w2) / 96 * (w0 / 144 + w1 / 8 + w3 / 9)) :
    a * ((W0 / 144 + W1 / 8 + W3 / 9) ^ 2 - (W0 / 36 + W1 / 4 + W3 / 9) *
      ((W0 + 36 * W1 + 9 * W2 + 64 * W3 + 36 * W4) / 576)) =
      (W0 / 24 + W1 / 4) * ((W0 + 36 * W1 + 9 * W2 + 64 * W3 + 36 * W4) / 576) -
        (W0 + 12 * W1 + 3 * W2) / 96 * (W0 / 144 + W1 / 8 + W3 / 9) := by
  subst h0 h1 h2 h3 h4
  linear_combination E ^ 2 * key

/-- The factorization of the quadratic form `D` at the polynomials `W_i`. -/
theorem D_poly (q t W0 W1 W2 W3 W4 : QQt)
    (hW0 : W0 = 24 * (1 - q) ^ 4 * (1 + t) ^ 2 * (1 + t ^ 2) * (1 + t + t ^ 2))
    (hW1 : W1 = 4 * (1 - q) ^ 2 * (1 - q ^ 2) * (1 + t + t ^ 2) * (1 - t ^ 4))
    (hW2 : W2 = 8 * (1 - q ^ 2) ^ 2 * (1 - t) * (1 - t ^ 3) * (1 + t ^ 2))
    (hW3 : W3 = 3 * (1 - q) * (1 - q ^ 3) * (1 - t ^ 2) * (1 - t ^ 4))
    (hW4 : W4 = 4 * (1 - q ^ 4) * (1 - t) * (1 - t ^ 2) * (1 - t ^ 3)) :
    (W0 / 144 + W1 / 8 + W3 / 9) ^ 2 - (W0 / 36 + W1 / 4 + W3 / 9) *
      ((W0 + 36 * W1 + 9 * W2 + 64 * W3 + 36 * W4) / 576) =
      -((1 - q) ^ 3 * (1 - q * t) ^ 3 * (1 + q * t) * (1 - q * t ^ 2) *
        (1 + t + t ^ 2) * (1 - t ^ 4)) := by
  subst hW0 hW1 hW2 hW3 hW4
  ring

/-- The factorization of the quadratic form `N` at the polynomials `W_i`. -/
theorem N_poly (q t W0 W1 W2 W3 W4 : QQt)
    (hW0 : W0 = 24 * (1 - q) ^ 4 * (1 + t) ^ 2 * (1 + t ^ 2) * (1 + t + t ^ 2))
    (hW1 : W1 = 4 * (1 - q) ^ 2 * (1 - q ^ 2) * (1 + t + t ^ 2) * (1 - t ^ 4))
    (hW2 : W2 = 8 * (1 - q ^ 2) ^ 2 * (1 - t) * (1 - t ^ 3) * (1 + t ^ 2))
    (hW3 : W3 = 3 * (1 - q) * (1 - q ^ 3) * (1 - t ^ 2) * (1 - t ^ 4))
    (hW4 : W4 = 4 * (1 - q ^ 4) * (1 - t) * (1 - t ^ 2) * (1 - t ^ 3)) :
    (W0 / 24 + W1 / 4) * ((W0 + 36 * W1 + 9 * W2 + 64 * W3 + 36 * W4) / 576) -
      (W0 + 12 * W1 + 3 * W2) / 96 * (W0 / 144 + W1 / 8 + W3 / 9) =
      (1 - q) ^ 4 * (1 - q * t) ^ 2 * (1 + q * t) * (1 - q * t ^ 2) * (1 + t) *
        (1 + t + t ^ 2) * (1 - t ^ 4) := by
  subst hW0 hW1 hW2 hW3 hW4
  ring

/-- The elimination for `d((2,2); (3,1))`. Let `u_k (1 - t^k) = 1 - q^k` for `1 ≤ k ≤ 4`, let
`1 - q`, `1 ± qt`, `1 - qt^2`, `1 - t^3`, `1 - t^4` be nonzero, and let `a D(w) = N(w)` (the forms
of `quad_scale`) at `w = (24 u_1^4, 4 u_1^2 u_2, 8 u_2^2, 3 u_1 u_3, 4 u_4)`, the weights of the
power-sum types `(1^4)`, `(2,1,1)`, `(2,2)`, `(3,1)`, `(4)`. Then `a = -(1-q)(1+t)/(1-qt)`. -/
theorem alg_22_31 (q t a u1 u2 u3 u4 : QQt) (hu1 : u1 * (1 - t) = 1 - q)
    (hu2 : u2 * (1 - t ^ 2) = 1 - q ^ 2) (hu3 : u3 * (1 - t ^ 3) = 1 - q ^ 3)
    (hu4 : u4 * (1 - t ^ 4) = 1 - q ^ 4) (hq1 : 1 - q ≠ 0) (hqt : 1 - q * t ≠ 0)
    (hqt' : 1 + q * t ≠ 0) (hqt2 : 1 - q * t ^ 2 ≠ 0) (ht3 : 1 - t ^ 3 ≠ 0)
    (ht4 : 1 - t ^ 4 ≠ 0)
    (key : a * ((24 * u1 ^ 4 / 144 + 4 * (u1 ^ 2 * u2) / 8 + 3 * (u1 * u3) / 9) ^ 2 -
      (24 * u1 ^ 4 / 36 + 4 * (u1 ^ 2 * u2) / 4 + 3 * (u1 * u3) / 9) *
      ((24 * u1 ^ 4 + 36 * (4 * (u1 ^ 2 * u2)) + 9 * (8 * u2 ^ 2) + 64 * (3 * (u1 * u3)) +
        36 * (4 * u4)) / 576)) =
      (24 * u1 ^ 4 / 24 + 4 * (u1 ^ 2 * u2) / 4) *
        ((24 * u1 ^ 4 + 36 * (4 * (u1 ^ 2 * u2)) + 9 * (8 * u2 ^ 2) + 64 * (3 * (u1 * u3)) +
          36 * (4 * u4)) / 576) -
        (24 * u1 ^ 4 + 12 * (4 * (u1 ^ 2 * u2)) + 3 * (8 * u2 ^ 2)) / 96 *
          (24 * u1 ^ 4 / 144 + 4 * (u1 ^ 2 * u2) / 8 + 3 * (u1 * u3) / 9)) :
    a = -((1 - q) * (1 + t) / (1 - q * t)) := by
  obtain ⟨W0, hW0⟩ : ∃ W : QQt, W = 24 * (1 - q) ^ 4 * (1 + t) ^ 2 * (1 + t ^ 2) * (1 + t + t ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨W1, hW1⟩ : ∃ W : QQt, W = 4 * (1 - q) ^ 2 * (1 - q ^ 2) * (1 + t + t ^ 2) * (1 - t ^ 4) :=
    ⟨_, rfl⟩
  obtain ⟨W2, hW2⟩ : ∃ W : QQt, W = 8 * (1 - q ^ 2) ^ 2 * (1 - t) * (1 - t ^ 3) * (1 + t ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨W3, hW3⟩ : ∃ W : QQt, W = 3 * (1 - q) * (1 - q ^ 3) * (1 - t ^ 2) * (1 - t ^ 4) :=
    ⟨_, rfl⟩
  obtain ⟨W4, hW4⟩ : ∃ W : QQt, W = 4 * (1 - q ^ 4) * (1 - t) * (1 - t ^ 2) * (1 - t ^ 3) :=
    ⟨_, rfl⟩
  have e0 : 24 * u1 ^ 4 * ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 - t ^ 4)) = W0 := by
    calc _ = 24 * (u1 * (1 - t)) ^ 4 * ((1 + t) ^ 2 * (1 + t ^ 2) * (1 + t + t ^ 2)) := by ring
      _ = _ := by rw [hu1, hW0]; ring
  have e1 : 4 * (u1 ^ 2 * u2) * ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 - t ^ 4)) = W1 := by
    calc _ = 4 * (u1 * (1 - t)) ^ 2 * (u2 * (1 - t ^ 2)) * ((1 + t + t ^ 2) * (1 - t ^ 4)) := by
          ring
      _ = _ := by rw [hu1, hu2, hW1]; ring
  have e2 : 8 * u2 ^ 2 * ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 - t ^ 4)) = W2 := by
    calc _ = 8 * (u2 * (1 - t ^ 2)) ^ 2 * ((1 - t) * (1 - t ^ 3) * (1 + t ^ 2)) := by ring
      _ = _ := by rw [hu2, hW2]; ring
  have e3 : 3 * (u1 * u3) * ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 - t ^ 4)) = W3 := by
    calc _ = 3 * (u1 * (1 - t)) * (u3 * (1 - t ^ 3)) * ((1 - t ^ 2) * (1 - t ^ 4)) := by ring
      _ = _ := by rw [hu1, hu3, hW3]; ring
  have e4 : 4 * u4 * ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 - t ^ 4)) = W4 := by
    calc _ = 4 * (u4 * (1 - t ^ 4)) * ((1 - t) * (1 - t ^ 2) * (1 - t ^ 3)) := by ring
      _ = _ := by rw [hu4, hW4]; ring
  have key2 := quad_scale a (24 * u1 ^ 4) (4 * (u1 ^ 2 * u2)) (8 * u2 ^ 2) (3 * (u1 * u3))
    (4 * u4) _ W0 W1 W2 W3 W4 e0 e1 e2 e3 e4 key
  rw [D_poly q t W0 W1 W2 W3 W4 hW0 hW1 hW2 hW3 hW4,
    N_poly q t W0 W1 W2 W3 W4 hW0 hW1 hW2 hW3 hW4] at key2
  have htt : 1 + t + t ^ 2 ≠ 0 := fun h => ht3 (by linear_combination (1 - t) * h)
  have hP : (1 - q) ^ 3 * (1 - q * t) ^ 2 * (1 + q * t) * (1 - q * t ^ 2) * (1 + t + t ^ 2) *
      (1 - t ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq1)
      (pow_ne_zero _ hqt)) hqt') hqt2) htt) ht4
  rw [← neg_div, eq_div_iff hqt]
  apply mul_right_cancel₀ hP
  linear_combination -key2

/-- `d((2,2); (3,1)) = -(1-q)(1+t)/(1-qt)`, from the orthogonality of `P_{(2,2)}` to `P_{(2,1,1)}`
and `P_{(1^4)}` in degree `4`. -/
theorem eCoeff_22_31 {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    eCoeff P (rect 2 2) p31 = -((1 - macQ) * (1 + macT) / (1 - macQ * macT)) := by
  classical
  obtain ⟨p0, p1, pl⟩ := p31_rows
  obtain ⟨n1, n2, n3, n4, n5⟩ := rect22_ne
  obtain ⟨ql, _⟩ := p211_rows
  set a := eCoeff P (rect 2 2) p31 with ha
  set b := eCoeff P (rect 2 2) (rect 4 1) with hb
  set c := eCoeff P p211 (rect 4 1) with hc
  have hT3sub : ({rect 2 2, p31, rect 4 1} : Finset YoungDiagram) ⊆ partitionsOf 4 := by
    intro κ hκ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
    rw [mem_partitionsOf]
    rcases hκ with rfl | rfl | rfl
    · exact size_rect 2 2
    · exact p31_size
    · exact size_rect 4 1
  -- `P_{(2,2)} = e_{22} + a e_{31} + b e_4`
  have hP22 : P (rect 2 2) = eProd (rect 2 2) + a • eProd p31 + b • eProd (rect 4 1) := by
    rw [eq_sum_eCoeff hP (rect 2 2), size_rect,
      ← Finset.sum_subset hT3sub fun κ hκ hκT => ?_]
    · rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]),
        Finset.sum_singleton]
      have hd1 : eCoeff P (rect 2 2) (rect 2 2) = 1 := by
        have := eCoeff_transpose_self hP (rect 2 2)
        rwa [transpose_rect] at this
      rw [hd1, one_smul, add_assoc]
    · by_contra hd
      have hd' : eCoeff P (rect 2 2) κ ≠ 0 := fun h0 => hd (by rw [h0, zero_smul])
      rcases eCoeff_rect_ne_zero hP (by rw [mem_partitionsOf.1 hκ, size_rect]) hd' with h | h
      · exact hκT (by simp [h])
      · rcases eq_p31_or_rect41 κ (mem_partitionsOf.1 hκ) (by omega) with h' | h' <;>
          exact hκT (by simp [h'])
  -- `P_{(2,1,1)} = e_{31} + c e_4`
  have hP211 : P p211 = eProd p31 + c • eProd (rect 4 1) := by
    have hsub : ({p31, rect 4 1} : Finset YoungDiagram) ⊆ partitionsOf p211.size := by
      rw [show p211.size = 4 by rw [← size_transpose, p211_transpose, p31_size]]
      exact fun κ hκ => hT3sub (by simp at hκ ⊢; tauto)
    rw [eq_sum_eCoeff hP p211, ← Finset.sum_subset hsub fun κ hκ hκT => ?_]
    · rw [Finset.sum_insert (by simp [n3]), Finset.sum_singleton]
      have hd1 : eCoeff P p211 p31 = 1 := by
        have := eCoeff_transpose_self hP p211
        rwa [p211_transpose] at this
      rw [hd1, one_smul]
    · have hκs : κ.size = 4 := by
        rw [mem_partitionsOf.1 hκ, ← size_transpose, p211_transpose, p31_size]
      by_contra hd
      have hd' : eCoeff P p211 κ ≠ 0 := fun h0 => hd (by rw [h0, zero_smul])
      have hdom : κ.transpose.DomLE p211 := by
        by_contra hnd
        exact hd' (eCoeff_eq_zero_of_not_domLE hP (mem_partitionsOf.1 hκ) hnd)
      have h3 := length_le_of_domLE hdom
      rw [ql, YoungDiagram.length, colLen_transpose] at h3
      rcases eq_p31_or_rect41 κ hκs h3 with h' | h' <;> exact hκT (by simp [h'])
  -- `P_{(1^4)} = e_4`
  have hP1111 : P (rect 1 4) = eProd (rect 4 1) := by
    have hsub : ({rect 4 1} : Finset YoungDiagram) ⊆ partitionsOf (rect 1 4).size := by
      rw [size_rect]
      exact fun κ hκ => hT3sub (by simp at hκ ⊢; tauto)
    rw [eq_sum_eCoeff hP (rect 1 4), ← Finset.sum_subset hsub fun κ hκ hκT => ?_]
    · rw [Finset.sum_singleton]
      have hd1 : eCoeff P (rect 1 4) (rect 4 1) = 1 := by
        have := eCoeff_transpose_self hP (rect 1 4)
        rwa [transpose_rect] at this
      rw [hd1, one_smul]
    · have hκs : κ.size = 4 := by rw [mem_partitionsOf.1 hκ, size_rect]
      by_contra hd
      have hd' : eCoeff P (rect 1 4) κ ≠ 0 := fun h0 => hd (by rw [h0, zero_smul])
      rcases eCoeff_rect_ne_zero hP (by rw [hκs, size_rect]) hd' with h | h
      · rw [h] at hκT
        exact hκT (Finset.mem_singleton_self _)
      · rcases eq_p31_or_rect41 κ hκs (by omega) with h' | h'
        · rw [h', p0] at h
          omega
        · exact hκT (by simp [h'])
  -- the two orthogonality relations, in the coordinates of `V`
  have o1 := hP.orthogonal (rect 2 2) (rect 1 4) n4
  have o2 := hP.orthogonal (rect 2 2) p211 n5
  rw [hP22, hP1111, eProd_rect22, eProd_p31, eProd_rect41] at o1
  rw [hP22, hP211, eProd_rect22, eProd_p31, eProd_rect41] at o2
  simp only [smul_eq_C_mul, C_mul_V, V_add, macForm_V] at o1 o2
  obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := macWeight_ρ
  set w0 := macWeight macQ macT ρ0
  set w1 := macWeight macQ macT ρ1
  set w2 := macWeight macQ macT ρ2
  set w3 := macWeight macQ macT ρ3
  set w4 := macWeight macQ macT ρ4
  push_cast at o1 o2
  -- eliminate `b` and `c`
  have key : a * ((w0 / 144 + w1 / 8 + w3 / 9) ^ 2 - (w0 / 36 + w1 / 4 + w3 / 9) *
      ((w0 + 36 * w1 + 9 * w2 + 64 * w3 + 36 * w4) / 576)) =
      (w0 / 24 + w1 / 4) * ((w0 + 36 * w1 + 9 * w2 + 64 * w3 + 36 * w4) / 576) -
        (w0 + 12 * w1 + 3 * w2) / 96 * (w0 / 144 + w1 / 8 + w3 / 9) := by
    linear_combination ((w0 / 144 + w1 / 8 + w3 / 9) +
      c * ((w0 + 36 * w1 + 9 * w2 + 64 * w3 + 36 * w4) / 576)) * o1 -
      ((w0 + 36 * w1 + 9 * w2 + 64 * w3 + 36 * w4) / 576) * o2
  -- the nonvanishing factors
  have hq1 : (1 - macQ : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := 0) (Or.inl one_ne_zero)
  have ht1 : (1 - macT : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)
  have ht2 : (1 - macT ^ 2 : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 2) (Or.inr two_ne_zero)
  have ht3 : (1 - macT ^ 3 : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 3) (Or.inr (by norm_num))
  have ht4 : (1 - macT ^ 4 : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 4) (Or.inr (by norm_num))
  have hqt : (1 - macQ * macT : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := 1) (Or.inl one_ne_zero)
  have hqt2 : (1 - macQ * macT ^ 2 : QQt) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := 2) (Or.inl one_ne_zero)
  rw [hw0, hw1, hw2, hw3, hw4] at key
  exact alg_22_31 macQ macT a _ _ _ _ (div_mul_cancel₀ _ ht1) (div_mul_cancel₀ _ ht2)
    (div_mul_cancel₀ _ ht3) (div_mul_cancel₀ _ ht4) hq1 hqt one_add_macQ_mul_macT_ne_zero hqt2 ht3
    ht4 key

set_option maxRecDepth 10000 in
theorem Ch_22 : Ch χ [2, 2] = {[{0, 1}, {0, 2}], [{0, 2}, {0, 1}]} := by decide

set_option maxRecDepth 10000 in
theorem Ch_31 : Ch χ [3, 1] = {[{0, 1, 2}, {0}]} := by decide

set_option maxRecDepth 10000 in
theorem Ch_4 : Ch χ [4] = ∅ := by decide

end Coeff22

/-- `Φ_{(2,2),χ} = G^{(-1,0)}_{12} + G^{(0,0)}_{12} - (1-q)(1+t)/(1-qt)`, from
`d((2,2); (2,2)) = 1` and `d((2,2); (3,1)) = d((2); (2)) = -(1-q)(1+t)/(1-qt)`. -/
theorem Phi_eq {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (β : Fin 3 → ℤ) :
    Phi P (rect 2 2) χ β =
      Gfac (-1) 0 1 2 β + Gfac 0 0 1 2 β - (1 - macQ) * (1 + macT) / (1 - macQ * macT) := by
  classical
  obtain ⟨n1, n2, n3, _, _⟩ := rect22_ne
  have hT3sub : ({rect 2 2, p31, rect 4 1} : Finset YoungDiagram) ⊆ partitionsOf 4 := by
    intro κ hκ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
    rw [mem_partitionsOf]
    rcases hκ with rfl | rfl | rfl
    · exact size_rect 2 2
    · exact p31_size
    · exact size_rect 4 1
  unfold Phi
  rw [size_rect, ← Finset.sum_subset hT3sub fun κ hκ hκT => ?_]
  · rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]),
      Finset.sum_singleton]
    have hd1 : eCoeff P (rect 2 2) (rect 2 2) = 1 := by
      have := eCoeff_transpose_self hP (rect 2 2)
      rwa [transpose_rect] at this
    have r22 : (rect 2 2).rowLens = [2, 2] := by rw [rowLens_rect (by norm_num)]; rfl
    have r31 : p31.rowLens = [3, 1] := rowLens_ofRowLens_eq_self (by decide)
    have r4 : (rect 4 1).rowLens = [4] := by rw [rowLens_rect (by norm_num)]; rfl
    obtain ⟨w1, w2, w3⟩ := weights β
    unfold Wsum
    rw [hd1, eCoeff_22_31 hP, r22, r31, r4, Ch_22, Ch_31, Ch_4, Finset.sum_pair (by decide),
      Finset.sum_singleton, Finset.sum_empty, w1, w2, w3]
    ring
  · by_contra hd
    have hd' : eCoeff P (rect 2 2) κ ≠ 0 := fun h0 => hd (by rw [h0, zero_mul])
    rcases eCoeff_rect_ne_zero hP (by rw [mem_partitionsOf.1 hκ, size_rect]) hd' with h | h
    · exact hκT (by simp [h])
    · rcases eq_p31_or_rect41 κ (mem_partitionsOf.1 hκ) (by omega) with h' | h' <;>
        exact hκT (by simp [h'])

end PairForm.Example44
