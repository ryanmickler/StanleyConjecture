import StanleyConj.MacPieriHolds
import StanleyConj.WindowRows
import StanleyConj.WindowDDefs

/-!
# The first-column expansion of the integral Macdonald polynomial

This module writes (−1)^{|μ|} J_μ as a finite linear combination of products of
one elementary symmetric function with a product of at most μ′₂ functions g_m.
This is the first step of the computation of the integral Macdonald pairing
G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}: the flow graph has one block of intermediate vertices
for each factor g_m, and the coefficients of this expansion are the input
weights of the flow sums (`MacdonaldFlow.inputCoeff`). The expansion depends
only on μ and the Macdonald family P.

## Notation

* P is a family of Macdonald polynomials P_ρ(q, t) over ℚ(q, t)
  (`SymFun.IsMacdonaldP macQ macT P`), J_μ := c_μ P_μ is the integral form, and
  c_μ is the product of the lower hooks 1 − q^a t^{l+1} over the cells of μ, with
  arm a and leg l.
* ℓ(μ) = μ′₁ is the number of rows of μ, and μ′₂ is the length of its second
  column (`μ.colLen 1`, since Lean numbers columns from zero).
* τ (`MacdonaldFlow.remainder μ`) is the Young diagram obtained from μ by
  deleting its first column. Then |τ| = |μ| − ℓ(μ) and τ has μ′₂ rows.
* e_m is the elementary symmetric function and g_m = g_m(q, t) is the function
  of Macdonald VI (2.8). For a partition κ with rows κ_1, κ_2, …, put
  g_κ := g_{κ_1} g_{κ_2} ⋯ (`MacdonaldFlow.horizontal`).
* The set of words W_{R,s} (`MacdonaldFlow.words R s`) consists of the
  partitions κ with |κ| ≤ R and ℓ(κ) ≤ s.

## Main results

* `MacdonaldFlow.horizontal_expansion`: if |τ| ≤ R and ℓ(τ) ≤ s, then
  P_τ = ∑_{κ ∈ W_{R,s}} a_{τ,κ} g_κ, with a_{τ,κ} given by
  `MacdonaldFlow.horizontalCoeff`. The proof applies the duality ϖ
  (`MacCongruence.varpi`) to the expansion of P_{τ′} in products of elementary
  symmetric functions.
* `MacdonaldFlow.first_expansion`: if μ is nonempty, then
  P_μ = ∑_{κ ∈ W_{R,s}} f_{μ,κ} e_{|μ|−|κ|} g_κ whenever R ≥ |μ| − ℓ(μ) and
  s ≥ μ′₂. The coefficients f_{μ,κ} (`MacdonaldFlow.firstCoeff`), computed with
  any recursion bound a > |μ| − ℓ(μ), are defined by solving the vertical Pieri
  formula for P_τ e_{ℓ(μ)}. In that product P_μ has
  coefficient 1 (`MacdonaldFlow.restore_coeff`), and every other diagram that
  occurs has the same size as μ, more rows and second column at most μ′₂
  (`MacdonaldFlow.otherPieriTerms_bounds`).
* `MacdonaldFlow.input_expansion`: if μ is nonempty, then
  (−1)^{|μ|} J_μ = ∑_{κ ∈ W_{R,s}} w_{μ,κ} e_{|μ|−|κ|} g_κ with R = |μ| − ℓ(μ),
  s = μ′₂ and w_{μ,κ} = (−1)^{|μ|} c_μ f_{μ,κ} (`MacdonaldFlow.inputCoeff`).

## Sources

The recursion is that of the note `bdd_first_column.md`, §1, Theorem, (1), and
§2, (3), on the unpushed branch `codex/bdd-circular-lattice` (commit
`8ee4644`). There the expansion is stated with a height parameter z replacing
t^{m−s}, where m is the height of the first column. Lean uses the actual
height and expands the small factors in products of the g_m. The note
`bdd_triple_kernel.md`, §1, (2), on the same branch (commit `f8eca6e`) uses the
dual expansion of (−1)^{|μ|} J_{μ′}(t, q). The note
`notes/inprogress/macdonald_flow_polytope/three_computations.md`, §2,
describes the expansion on this branch. The library inputs are Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), I (2.3), p. 20,
VI (2.8), p. 311, and VI (6.24)(iv), pp. 340–341, through
`SymFun.eq_sum_eCoeff`, `MacDual.varpi_eFun`, `MacDual.varpi_macP` and
`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow

/-- The Young diagram τ obtained from μ by deleting its first column. Column j of
τ is column j + 1 of μ. -/
def remainder (μ : YoungDiagram) : YoungDiagram :=
  (UnionCorr.Window.removeRow μ.transpose 0).transpose

/-- Column j of τ has the length of column j + 1 of μ. -/
theorem colLen_remainder (μ : YoungDiagram) (j : ℕ) :
    (remainder μ).colLen j = μ.colLen (j + 1) := by
  simp [remainder, UnionCorr.Window.RowsAux.rowLen_removeRow]

/-- Row i of τ has length one less than row i of μ, truncated at zero. -/
theorem rowLen_remainder (μ : YoungDiagram) (i : ℕ) :
    (remainder μ).rowLen i = μ.rowLen i - 1 := by
  apply rowLen_eq_of_iff
  intro j
  rw [mem_iff_lt_colLen, colLen_remainder, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  omega

/-- |τ| + ℓ(μ) = |μ|. Thus |τ| = |μ| − ℓ(μ) is the number R of intermediate
vertices of the flow graph. -/
theorem size_remainder (μ : YoungDiagram) :
    (remainder μ).size + μ.length = μ.size := by
  have hl : (remainder μ).length ≤ μ.length := by
    rw [YoungDiagram.length, colLen_remainder]
    exact μ.colLen_anti _ _ (by decide)
  have h := MacNorm.sum_range_extend (remainder μ) id rfl hl
  simp only [id_eq] at h
  rw [size_eq_sum_rowLen, size_eq_sum_rowLen μ, ← h]
  conv_lhs => rhs; rw [show μ.length = ∑ _i ∈ range μ.length, 1 by simp]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hp : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (mem_range.mp hi))
  rw [rowLen_remainder]
  omega

/-- μ/τ is a vertical strip of size ℓ(μ), so P_μ occurs in the vertical Pieri
expansion of P_τ e_{ℓ(μ)}. -/
theorem mem_restore (μ : YoungDiagram) : μ ∈ vStrips (remainder μ) μ.length := by
  classical
  rw [vStrips, mem_filter, PairForm.mem_partitionsOf]
  refine ⟨(size_remainder μ).symm, ?_, fun i => by rw [rowLen_remainder]; omega⟩
  rintro ⟨i, j⟩ h
  rw [mem_iff_lt_rowLen, rowLen_remainder] at h
  exact mem_iff_lt_rowLen.mpr (by omega)

/-- The vertical Pieri coefficient of P_μ in P_τ e_{ℓ(μ)} is 1. Every row of τ
that grows lies below every row that does not, so the product defining the
coefficient is empty. -/
theorem restore_coeff (μ : YoungDiagram) : vPieriCoeff (remainder μ) μ = 1 := by
  unfold vPieriCoeff
  refine prod_eq_one fun j hj => ?_
  apply prod_eq_one
  intro i hi
  have hp : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr
    ((mem_range.mp (mem_filter.mp hi).1).trans (mem_range.mp hj)))
  have he := (mem_filter.mp hi).2.1
  rw [rowLen_remainder] at he
  omega

open Classical in
/-- The Young diagrams ρ ≠ μ such that ρ/τ is a vertical strip of size ℓ(μ):
the other terms of the vertical Pieri expansion of P_τ e_{ℓ(μ)}. -/
def otherPieriTerms (μ : YoungDiagram) := (vStrips (remainder μ) μ.length).erase μ

/-- Every term ρ ≠ μ of the vertical Pieri expansion of P_τ e_{ℓ(μ)}
(`MacdonaldFlow.otherPieriTerms μ`) has |ρ| = |μ|, more rows than μ, and second
column no longer than that of μ. -/
theorem otherPieriTerms_bounds {μ ρ : YoungDiagram} (h : ρ ∈ otherPieriTerms μ) :
    ρ.size = μ.size ∧ μ.length < ρ.length ∧ ρ.colLen 1 ≤ μ.colLen 1 := by
  classical
  unfold otherPieriTerms at h
  obtain ⟨hne, hm⟩ := mem_erase.mp h
  rw [vStrips, mem_filter, PairForm.mem_partitionsOf, size_remainder] at hm
  have hb (i : ℕ) := hm.2.2 i
  simp only [rowLen_remainder] at hb
  refine ⟨hm.1, ?_, ?_⟩
  · by_contra! hl
    have hle : ρ ≤ μ := by
      rintro ⟨i, j⟩ hj
      have hi := (mem_iff_lt_colLen.mp hj).trans_le (ρ.colLen_anti 0 j (Nat.zero_le _))
      have hp : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (hi.trans_le hl))
      rw [mem_iff_lt_rowLen] at hj ⊢
      have := hb i
      omega
    exact hne (YoungDiagram.ext (eq_of_subset_of_card_le hle hm.1.ge))
  · by_contra! hgt
    have hp := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt)
    have hn : ¬ 1 < μ.rowLen (μ.colLen 1) := fun h =>
      (lt_irrefl _) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h))
    have := hb (μ.colLen 1)
    omega

open Classical in
/-- The set W_{R,s} of partitions κ with |κ| ≤ R and at most s rows. A row of
length m stands for a factor g_m and corresponds to a block of m intermediate
vertices of the flow graph. Since |κ| ≤ R, all words use the same graph. -/
def words (R s : ℕ) : Finset YoungDiagram :=
  ((range (R + 1)).biUnion partitionsOf).filter fun κ => κ.length ≤ s

/-- κ ∈ W_{R,s} if and only if |κ| ≤ R and κ has at most s rows. -/
theorem mem_words {R s : ℕ} {κ : YoungDiagram} :
    κ ∈ words R s ↔ κ.size ≤ R ∧ κ.length ≤ s := by
  classical
  simp [words, PairForm.mem_partitionsOf]

/-- The product g_{w_1} g_{w_2} ⋯ of the functions g_m(q, t) of Macdonald VI (2.8)
over a list w of parts. -/
def horizontal (w : List ℕ) : SymFun QQt := (w.map (gFun macQ macT)).prod

/-- The duality ϖ sends e_{w_1} e_{w_2} ⋯ to (−t)^{−(w_1 + w_2 + ⋯)} g_{w_1} g_{w_2} ⋯. -/
private theorem varpi_list (w : List ℕ) :
    varpi ((w.map eFun).prod : SymFun QQt) =
      ((-macT) ^ w.sum)⁻¹ • horizontal w := by
  induction w with
  | nil => simp [horizontal]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, MacDual.varpi_eFun, ih,
      ← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      List.sum_cons, pow_add, mul_inv]
    simp [horizontal]

/-- The coefficient a_{τ,κ} of g_κ in P_τ. If |κ| = |τ|, it is σ(d)/b_τ, where d is
the coefficient of e_κ in P_{τ′}, σ is the automorphism of ℚ(q, t) with
q ↦ t⁻¹ and t ↦ q⁻¹ (`MacCongruence.dualAut`), and b_τ = c_τ/c′_τ
(`MacDual.bNorm`). Otherwise it is zero. -/
def horizontalCoeff (P : YoungDiagram → SymFun QQt) (τ κ : YoungDiagram) : QQt :=
  if κ.size = τ.size then dualAut (eCoeff P τ.transpose κ) / MacDual.bNorm τ else 0

variable {P : YoungDiagram → SymFun QQt}

/-- If a_{τ,κ} ≠ 0, then |κ| = |τ| and κ has at most as many rows as τ. -/
theorem horizontalCoeff_support (hP : IsMacdonaldP macQ macT P) {τ κ : YoungDiagram}
    (h : horizontalCoeff P τ κ ≠ 0) : κ.size = τ.size ∧ κ.length ≤ τ.length := by
  by_cases he : κ.size = τ.size
  · refine ⟨he, ?_⟩
    have hd : κ.transpose.DomLE τ.transpose := by
      by_contra hn
      have hz := eCoeff_eq_zero_of_not_domLE hP (he.trans (size_transpose' τ).symm) hn
      exact h (by simp [horizontalCoeff, hz])
    simpa only [sum_range_one, rowLen_transpose, YoungDiagram.length] using hd.2 1
  · exact (h (by simp [horizontalCoeff, he])).elim

/-- If |τ| ≤ R and τ has at most s rows, then P_τ = ∑_{κ ∈ W_{R,s}} a_{τ,κ} g_κ.
The proof applies the duality ϖ to the expansion of P_{τ′} in products of
elementary symmetric functions and uses that this expansion is triangular. -/
theorem horizontal_expansion (hP : IsMacdonaldP macQ macT P) (τ : YoungDiagram)
    {R s : ℕ} (hR : τ.size ≤ R) (hs : τ.length ≤ s) :
    P τ = ∑ κ ∈ words R s, horizontalCoeff P τ κ • horizontal κ.rowLens := by
  classical
  have hv := congrArg varpi (eq_sum_eCoeff hP τ.transpose)
  rw [MacDual.varpi_macP hP, transpose_transpose, size_transpose', map_sum] at hv
  let b := ((-macT) ^ τ.size)⁻¹ * MacDual.bNorm τ
  have hb : b ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero _
    (neg_ne_zero.mpr macT_ne_zero))) (MacDual.bNorm_ne_zero _)
  have hp : P τ = ∑ κ ∈ partitionsOf τ.size,
      horizontalCoeff P τ κ • horizontal κ.rowLens := by
    calc
      _ = b⁻¹ • (b • P τ) := by rw [inv_smul_smul₀ hb]
      _ = _ := by
        rw [show b • P τ = _ from hv, smul_sum]
        refine sum_congr rfl fun κ hκ => ?_
        have hk := PairForm.mem_partitionsOf.mp hκ
        rw [varpi_smul, eProd, varpi_list, sum_rowLens, hk, smul_smul, smul_smul,
          horizontalCoeff, ite_eq_left hk]
        congr 1
        have ht := pow_ne_zero τ.size (neg_ne_zero.mpr macT_ne_zero)
        have hn := MacDual.bNorm_ne_zero τ
        unfold b
        field_simp
  rw [hp]
  apply sum_congr_of_eq_on_inter
  · intro κ _ hk
    have hz : horizontalCoeff P τ κ = 0 := by
      by_contra hn
      obtain ⟨he, hl⟩ := horizontalCoeff_support hP hn
      exact hk (mem_words.mpr ⟨he.le.trans hR, hl.trans hs⟩)
    rw [hz, zero_smul]
  · intro κ _ hk
    have hz : horizontalCoeff P τ κ = 0 := by
      by_contra hn
      exact hk (PairForm.mem_partitionsOf.mpr (horizontalCoeff_support hP hn).1)
    rw [hz, zero_smul]
  · exact fun _ _ _ => rfl

/-- The coefficient f_{μ,κ} of e_{|μ|−|κ|} g_κ in P_μ, defined by recursion with a
natural number bound a. For a = 0 it is zero. Otherwise it is a_{τ,κ} minus
the sum, over the terms ρ ≠ μ of the vertical Pieri expansion of P_τ e_{ℓ(μ)}
(`MacdonaldFlow.otherPieriTerms μ`), of the vertical Pieri coefficient of P_ρ
times the coefficient for ρ with bound a − 1. Each such
ρ has fewer cells outside its first column than μ, so any bound
a > |μ| − ℓ(μ) gives the expansion of `MacdonaldFlow.first_expansion`. -/
def firstCoeff (P : YoungDiagram → SymFun QQt) : ℕ → YoungDiagram → YoungDiagram → QQt
  | 0, _, _ => 0
  | a + 1, μ, κ => horizontalCoeff P (remainder μ) κ -
      ∑ ρ ∈ otherPieriTerms μ, vPieriCoeff (remainder μ) ρ * firstCoeff P a ρ κ

/-- The product e_{k−|κ|} g_κ, with one factor g_m for each row of κ, of length m.
In the Pieri weight (`MacdonaldFlow.pieriWeight`) the factor e_{k−|κ|} is
applied first. The rows of κ also give the blocks of intermediate vertices. -/
def mixedWord (k : ℕ) (κ : YoungDiagram) : SymFun QQt :=
  eFun (k - κ.size) * horizontal κ.rowLens

/-- If |μ| − ℓ(μ) ≤ R and μ′₂ ≤ s, then
P_τ e_{ℓ(μ)} = ∑_{κ ∈ W_{R,s}} a_{τ,κ} e_{|μ|−|κ|} g_κ. -/
private theorem leading_expansion (hP : IsMacdonaldP macQ macT P) (μ : YoungDiagram)
    {R s : ℕ} (hR : μ.size - μ.length ≤ R) (hs : μ.colLen 1 ≤ s) :
    P (remainder μ) * eFun μ.length =
      ∑ κ ∈ words R s, horizontalCoeff P (remainder μ) κ • mixedWord μ.size κ := by
  have he := size_remainder μ
  have hl : (remainder μ).length ≤ s := by
    rw [YoungDiagram.length, colLen_remainder]
    exact hs
  rw [horizontal_expansion hP _ (show (remainder μ).size ≤ R by omega) hl, sum_mul]
  refine sum_congr rfl fun κ _ => ?_
  by_cases hz : horizontalCoeff P (remainder μ) κ = 0
  · simp [hz]
  have hk := (horizontalCoeff_support hP hz).1
  rw [smul_mul_assoc, mixedWord, show μ.size - κ.size = μ.length by omega, mul_comm]

/-- The first-column expansion of the monic polynomial. If μ is nonempty,
a > |μ| − ℓ(μ), R ≥ |μ| − ℓ(μ) and s ≥ μ′₂, then
P_μ = ∑_{κ ∈ W_{R,s}} f_{μ,κ} e_{|μ|−|κ|} g_κ, where f_{μ,κ} is computed with
bound a. The proof is by induction on a, using the vertical Pieri formula for
P_τ e_{ℓ(μ)}. -/
theorem first_expansion (hP : IsMacdonaldP macQ macT P) (a : ℕ) (μ : YoungDiagram)
    {R s : ℕ} (hm : 0 < μ.length) (ha : μ.size - μ.length < a)
    (hR : μ.size - μ.length ≤ R) (hs : μ.colLen 1 ≤ s) :
    P μ = ∑ κ ∈ words R s, firstCoeff P a μ κ • mixedWord μ.size κ := by
  classical
  induction a generalizing μ with
  | zero => omega
  | succ a ih =>
    have hv := macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP (remainder μ) μ.length hm
    rw [← sum_erase_add _ _ (mem_restore μ), restore_coeff, one_smul] at hv
    have hsub : ∑ ρ ∈ otherPieriTerms μ, vPieriCoeff (remainder μ) ρ • P ρ =
        ∑ κ ∈ words R s, (∑ ρ ∈ otherPieriTerms μ, vPieriCoeff (remainder μ) ρ * firstCoeff P a ρ κ) •
          mixedWord μ.size κ := by
      simp only [sum_smul]
      rw [sum_comm (s := words R s)]
      refine sum_congr rfl fun ρ hρ => ?_
      obtain ⟨he, hl, hc⟩ := otherPieriTerms_bounds hρ
      have hle := ρ.length_le_size
      rw [ih ρ (by omega) (by omega) (by omega) (hc.trans hs), he, smul_sum]
      simp only [smul_smul]
    unfold otherPieriTerms at hsub
    rw [leading_expansion hP μ hR hs, hsub] at hv
    simp only [firstCoeff, sub_smul, sum_sub_distrib]
    unfold otherPieriTerms
    rw [hv, add_sub_cancel_left]

/-- The input weight w_{μ,κ} := (−1)^{|μ|} c_μ f_{μ,κ}, the coefficient of
e_{|μ|−|κ|} g_κ in (−1)^{|μ|} J_μ. Here c_μ is the product of the lower hooks
of μ (`SymFun.macC`), which converts P_μ to J_μ, and f_{μ,κ} is computed with
bound |μ| − ℓ(μ) + 1. The sign matches the reversed hooks of the endpoint
factor. -/
def inputCoeff (P : YoungDiagram → SymFun QQt) (μ κ : YoungDiagram) : QQt :=
  (-1) ^ μ.size * macC macQ macT μ * firstCoeff P (μ.size - μ.length + 1) μ κ

/-- The first-column expansion. If P is a Macdonald family and μ is nonempty,
then (−1)^{|μ|} J_μ = ∑_{κ ∈ W_{R,s}} w_{μ,κ} e_{|μ|−|κ|} g_κ with R = |μ| − ℓ(μ)
and s = μ′₂. The bounds on κ make every term use the flow graph with R
intermediate vertices and s levels. This is the expansion (1) of the note
`bdd_first_column.md`, §1, on the unpushed branch `codex/bdd-circular-lattice`
(commit `8ee4644`), at the actual height of the first column and with the
small factors expanded in products of the g_m. -/
theorem input_expansion (hP : IsMacdonaldP macQ macT P) {μ : YoungDiagram} (hm : 0 < μ.length) :
    ((-1 : QQt) ^ μ.size) • macJ macQ macT P μ =
      ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ • mixedWord μ.size κ := by
  rw [macJ, first_expansion hP _ μ hm (Nat.lt_succ_self _) le_rfl le_rfl, smul_sum, smul_sum]
  simp only [smul_smul, inputCoeff, mul_assoc]

end MacdonaldFlow
