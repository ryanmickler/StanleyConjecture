import StanleyConj.MacPieriHolds
import StanleyConj.WindowRows
import StanleyConj.WindowDDefs

/-!
# The signed first-column expansion for the flow kernel

We implement the recursion of *The first column as a polynomial parameter*,
`8ee4644:notes/bdd_first_column.md`, §§1–2, (1)–(3), at the actual height
of the diagram. We solve vertical Pieri for the monic P before multiplying
by its integral factor. This incorporates the hook ratios in (3) without
introducing a separate height variable.

In the original parameters the small factors are products of g functions.
Under Macdonald duality they correspond to the elementary words of
`f8eca6e:notes/bdd_triple_kernel.md`, §1, (2). The inputs below only use
the first diagram. They do not depend on either endpoint diagram.

The library supplies Macdonald, *Symmetric Functions and Hall Polynomials*,
2nd ed. (1995), I (2.3), p. 20, VI (2.8), p. 311, and VI (6.24)(iv),
pp. 340–341, through `eq_sum_eCoeff`, `MacDual.varpi_eFun`,
`MacDual.varpi_macP` and `macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow

/-- Removing the first column shifts all later columns to the left. -/
def remainder (μ : YoungDiagram) : YoungDiagram :=
  (UnionCorr.Window.removeRow μ.transpose 0).transpose

/-- Column j of the remainder is column j+1 of the original diagram. -/
theorem colLen_remainder (μ : YoungDiagram) (j : ℕ) :
    (remainder μ).colLen j = μ.colLen (j + 1) := by
  simp [remainder, UnionCorr.Window.RowsAux.rowLen_removeRow]

/-- Each nonempty row loses exactly one cell. -/
theorem rowLen_remainder (μ : YoungDiagram) (i : ℕ) :
    (remainder μ).rowLen i = μ.rowLen i - 1 := by
  apply rowLen_eq_of_iff
  intro j
  rw [mem_iff_lt_colLen, colLen_remainder, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  omega

/-- The size of the remainder is the number of intermediate vertices. -/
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

/-- The leading vertical strip restores the deleted first column. -/
theorem mem_restore (μ : YoungDiagram) : μ ∈ vStrips (remainder μ) μ.length := by
  classical
  rw [vStrips, mem_filter, PairForm.mem_partitionsOf]
  refine ⟨(size_remainder μ).symm, ?_, fun i => by rw [rowLen_remainder]; omega⟩
  rintro ⟨i, j⟩ h
  rw [mem_iff_lt_rowLen, rowLen_remainder] at h
  exact mem_iff_lt_rowLen.mpr (by omega)

/-- All rows growing in the leading strip precede the unchanged rows.
The indexing sets in the Pieri product are therefore empty. -/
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
/-- The other vertical-strip outputs in the triangular recursion. -/
def skipped (μ : YoungDiagram) := (vStrips (remainder μ) μ.length).erase μ

/-- A nonleading output has the same size, a strictly longer first column,
and a second column no longer than the original one. -/
theorem skipped_bounds {μ ρ : YoungDiagram} (h : ρ ∈ skipped μ) :
    ρ.size = μ.size ∧ μ.length < ρ.length ∧ ρ.colLen 1 ≤ μ.colLen 1 := by
  classical
  unfold skipped at h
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
/-- The partitions κ with at most s rows and at most R cells. Read
`κ.rowLens` as the ordered list of horizontal degrees. Each row uses one
block and its length is the number of intermediate positions in that
block. The unused positions allow all words to share one graph. -/
def words (R s : ℕ) : Finset YoungDiagram :=
  ((range (R + 1)).biUnion partitionsOf).filter fun κ => κ.length ≤ s

/-- The two bounds defining the set of words. -/
theorem mem_words {R s : ℕ} {κ : YoungDiagram} :
    κ ∈ words R s ↔ κ.size ≤ R ∧ κ.length ≤ s := by
  classical
  simp [words, PairForm.mem_partitionsOf]

/-- The product of horizontal Pieri generators indexed by a list of parts. -/
def horizontal (w : List ℕ) : SymFun QQt := (w.map (gFun macQ macT)).prod

/-- Macdonald duality sends an elementary product to a horizontal word
times the scalar determined by its total degree. -/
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

/-- Expansion coefficient of P in horizontal products, computed by duality
from the elementary coefficients of the conjugate shape. -/
def horizontalCoeff (P : YoungDiagram → SymFun QQt) (τ κ : YoungDiagram) : QQt :=
  if κ.size = τ.size then dualAut (eCoeff P τ.transpose κ) / MacDual.bNorm τ else 0

variable {P : YoungDiagram → SymFun QQt}

/-- Nonzero horizontal coefficients have the required degree and at most
as many factors as there are rows of the input. -/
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

/-- Expansion of a monic P as a sum of horizontal words in any sufficiently
large rectangle of word indices. This uses only elementary triangularity and
duality, with both scalar powers of −t cancelling. -/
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

/-- Coefficient of the mixed word indexed by κ when solving vertical Pieri
for the monic function P indexed by μ. The natural number is a recursion
bound. Each skipped output has fewer cells outside the first column,
so any bound strictly greater than `μ.size − μ.length` suffices in
`first_expansion`. The initial term expands the diagram left after
deleting the first column. -/
def firstCoeff (P : YoungDiagram → SymFun QQt) : ℕ → YoungDiagram → YoungDiagram → QQt
  | 0, _, _ => 0
  | a + 1, μ, κ => horizontalCoeff P (remainder μ) κ -
      ∑ ρ ∈ skipped μ, vPieriCoeff (remainder μ) ρ * firstCoeff P a ρ κ

/-- For a first input of size k and a word κ of size at most k, use the
vertical generator e of degree k − |κ| and one horizontal g generator
for each row of κ. The vertical strip is applied first in `pieriWeight`.
The row lengths also prescribe the blocks of the difference word. -/
def mixedWord (k : ℕ) (κ : YoungDiagram) : SymFun QQt :=
  eFun (k - κ.size) * horizontal κ.rowLens

/-- Multiplying the remainder by the first column produces the horizontal
word contribution to the triangular recursion. -/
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

/-- The first-column expansion of P at the actual height. The auxiliary
bound a strictly exceeds the size outside the first column. -/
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
    have hsub : ∑ ρ ∈ skipped μ, vPieriCoeff (remainder μ) ρ • P ρ =
        ∑ κ ∈ words R s, (∑ ρ ∈ skipped μ, vPieriCoeff (remainder μ) ρ * firstCoeff P a ρ κ) •
          mixedWord μ.size κ := by
      simp only [sum_smul]
      rw [sum_comm (s := words R s)]
      refine sum_congr rfl fun ρ hρ => ?_
      obtain ⟨he, hl, hc⟩ := skipped_bounds hρ
      have hle := ρ.length_le_size
      rw [ih ρ (by omega) (by omega) (by omega) (hc.trans hs), he, smul_sum]
      simp only [smul_smul]
    unfold skipped at hsub
    rw [leading_expansion hP μ hR hs, hsub] at hv
    simp only [firstCoeff, sub_smul, sum_sub_distrib]
    unfold skipped
    rw [hv, add_sub_cancel_left]

/-- The coefficient of `mixedWord μ.size κ` in the expansion of
`(−1)^|μ| J_μ`. Multiplying `firstCoeff` by the lower hook product
`macC` converts the monic P to the integral form J. The sign accounts
for the reversed hook convention in the endpoint calculation. Only the
first input enters these coefficients. -/
def inputCoeff (P : YoungDiagram → SymFun QQt) (μ κ : YoungDiagram) : QQt :=
  (-1) ^ μ.size * macC macQ macT μ * firstCoeff P (μ.size - μ.length + 1) μ κ

/-- For a nonempty μ, expand its signed integral Macdonald function as a
sum over `words (μ.size − μ.length) (μ.colLen 1)`. Vertical Pieri gives
a triangular recursion with leading coefficient one, and Macdonald
duality supplies the horizontal words. The two bounds ensure each
summand fits the same flow graph. This is the first-column expansion of
`8ee4644:notes/bdd_first_column.md`, §§1–2, at the actual height of μ. -/
theorem input_expansion (hP : IsMacdonaldP macQ macT P) {μ : YoungDiagram} (hm : 0 < μ.length) :
    ((-1 : QQt) ^ μ.size) • macJ macQ macT P μ =
      ∑ κ ∈ words (μ.size - μ.length) (μ.colLen 1), inputCoeff P μ κ • mixedWord μ.size κ := by
  rw [macJ, first_expansion hP _ μ hm (Nat.lt_succ_self _) le_rfl le_rfl, smul_sum, smul_sum]
  simp only [smul_smul, inputCoeff, mul_assoc]

end MacdonaldFlow
