import StanleyConj.GenKTT
import StanleyConj.UnionMacWeyl

/-!
# The signed monomial under row selection in Geometric KTT

Claim K normalizes the Macdonald coefficient by the signed monomial `macClaimKFactor`. Its
sign is `(-1)^|λ|`, its exponent of `q` is the sum of the arm lengths of the two inputs, and
its exponent of `t` is the size of the output plus the sum of its leg lengths. We select
arbitrary finite sets of rows of the three diagrams and compare this monomial with the
product of those of the selected and the complementary triples.

The two agree up to the factor `t^Δ`, where `Δ` counts the pairs of cells of an output
column with one cell in a selected row and the other in a complementary row. This is used
for equation (2) of `notes/geometric_ktt/gktt_weights.md`, §§1 and 6. Rows and columns are
numbered from zero.
-/

open Finset SymFun

namespace UnionCorr.KTT

noncomputable section

/-- The exponent Δ in equation (2) counts pairs of cells in the same column of `ρ`,
one in a selected row and the other in a complementary row. -/
def columnOverlap (ρ : YoungDiagram) (K : Finset ℕ) : ℕ :=
  ∑ j ∈ Finset.range (ρ.rowLen 0), (subRows ρ K).colLen j * (subRowsCompl ρ K).colLen j

/-- The height of column `j` counts entries greater than `j` in the multiset of row
lengths. Allowing trailing zeros makes this count independent of the padding. -/
private theorem colLen_ofRowLens_eq_sum (w : List ℕ) (hw : w.SortedGE) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw).colLen j =
      ((w : Multiset ℕ).map fun n => if j < n then 1 else 0).sum := by
  have h : (YoungDiagram.ofRowLens w hw).length ≤ w.length := by
    by_contra! hlt
    have hm : (w.length, 0) ∈ YoungDiagram.ofRowLens w hw :=
      YoungDiagram.mem_iff_lt_colLen.mpr hlt
    exact (lt_irrefl w.length) (YoungDiagram.mem_ofRowLens.mp hm).choose
  have hget : univ.val.map w.get = (w : Multiset ℕ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  rw [← KnopTopPart.colLenF_ydFun h j, KnopTopPart.colLenF,
    sum_eq_multiset_sum, ← hget, Multiset.map_map]
  simp only [KnopInterp.ydFun, Function.comp_apply, YoungDiagram.rowLen_ofRowLens,
    Fin.getElem_fin, List.get_eq_getElem]

/-- The height of column `j` of the selected diagram is the number of elements of `K` among
the first `ρ.colLen j` row indices. The set `K` may contain indices of empty rows. -/
theorem colLen_subRows (ρ : YoungDiagram) (K : Finset ℕ) (j : ℕ) :
    (subRows ρ K).colLen j = (range (ρ.colLen j) ∩ K).card := by
  rw [subRows, colLen_ofRowLens_eq_sum, Multiset.sort_eq, Multiset.map_map,
    inter_comm, ← filter_mem_eq_inter, card_filter, sum_eq_multiset_sum]
  simp only [Function.comp_apply, mem_range, TanChar.lt_rowLen_iff]

/-- In every column the heights of the selected and the complementary diagrams add to the
height of `ρ`. -/
theorem colLen_subRows_add (ρ : YoungDiagram) (K : Finset ℕ) (j : ℕ) :
    (subRows ρ K).colLen j + (subRowsCompl ρ K).colLen j = ρ.colLen j := by
  have h := range_subset_range.mpr (ρ.colLen_anti 0 j (Nat.zero_le j))
  rw [subRowsCompl, colLen_subRows, colLen_subRows, ← inter_sdiff_assoc,
    inter_eq_left.mpr h, add_comm, card_sdiff_add_card_inter, card_range]

/-- Selecting rows cannot increase the width of the diagram. -/
theorem rowLen_zero_subRows_le (ρ : YoungDiagram) (K : Finset ℕ) :
    (subRows ρ K).rowLen 0 ≤ ρ.rowLen 0 := by
  apply le_of_forall_lt
  intro j hj
  rw [TanChar.lt_rowLen_iff] at hj ⊢
  rw [← colLen_subRows_add ρ K j]
  exact lt_of_lt_of_le hj (Nat.le_add_right _ _)

/-- The sum of column heights up to any bound on the width counts all cells. -/
private theorem size_eq_sum_colLen (ρ : YoungDiagram) {N : ℕ} (h : ρ.rowLen 0 ≤ N) :
    ρ.size = ∑ j ∈ range N, ρ.colLen j := by
  simpa only [YoungDiagram.size_transpose, YoungDiagram.rowLen_transpose] using
    ρ.transpose.size_eq_sum_range (n := N) (by rwa [YoungDiagram.colLen_transpose])

/-- The selected and complementary rows partition the cells of `ρ`. -/
theorem size_subRows_add (ρ : YoungDiagram) (K : Finset ℕ) :
    (subRows ρ K).size + (subRowsCompl ρ K).size = ρ.size := by
  rw [size_eq_sum_colLen _ (rowLen_zero_subRows_le ρ K),
    size_eq_sum_colLen (subRowsCompl ρ K) (rowLen_zero_subRows_le ρ _),
    ← ρ.sum_colLen, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => colLen_subRows_add ρ K j

/-- Each cell in column `j` has `j` cells to its left. Counting these pairs gives
the sum of the arm lengths, with zero columns allowed up to the bound `N`. -/
private theorem armSum_eq_sum_colLen (ρ : YoungDiagram) {N : ℕ} (h : ρ.rowLen 0 ≤ N) :
    armSum ρ = ∑ j ∈ range N, j * ρ.colLen j := by
  rw [armSum, MacCongruence.sum_arm_eq_nPart_transpose, MacCongruence.nPart]
  have hN : ρ.transpose.length ≤ N := by
    rwa [YoungDiagram.length, YoungDiagram.colLen_transpose]
  rw [MacCongruence.sum_range_length_eq ρ.transpose (· * ·) (fun j => Nat.mul_zero j) hN]
  simp only [YoungDiagram.rowLen_transpose]

/-- The exponent of `q` contributed by one input adds under any row selection. -/
theorem armSum_subRows_add (ρ : YoungDiagram) (K : Finset ℕ) :
    armSum (subRows ρ K) + armSum (subRowsCompl ρ K) = armSum ρ := by
  rw [armSum_eq_sum_colLen _ (rowLen_zero_subRows_le ρ K),
    armSum_eq_sum_colLen (subRowsCompl ρ K) (rowLen_zero_subRows_le ρ _),
    armSum_eq_sum_colLen ρ le_rfl, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← mul_add, colLen_subRows_add]

/-- The sum of leg lengths counts unordered pairs of cells in each column.
Columns of height zero contribute nothing up to the bound `N`. -/
private theorem legSum_eq_sum_choose_colLen (ρ : YoungDiagram) {N : ℕ} (h : ρ.rowLen 0 ≤ N) :
    legSum ρ = ∑ j ∈ range N, (ρ.colLen j).choose 2 := by
  have hN : ρ.transpose.length ≤ N := by
    rwa [YoungDiagram.length, YoungDiagram.colLen_transpose]
  have hp := MacCongruence.nPart_transpose ρ.transpose
  rw [YoungDiagram.transpose_transpose] at hp
  rw [legSum, MacCongruence.sum_leg_eq_nPart, hp,
    MacCongruence.sum_range_length_eq ρ.transpose (fun _ n => n.choose 2) (by simp) hN]
  simp only [YoungDiagram.rowLen_transpose]

/-- A column of height `a + b` has `a * b` pairs meeting both sets of rows. -/
private theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  simp only [Nat.choose_two_right, ← sum_range_id]
  rw [sum_range_add, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  ac_rfl

/-- The difference between the parent leg sum and the two child leg sums is Δ,
as in the proof of equation (2) in §6 of `gktt_weights.md`. -/
theorem legSum_subRows_split (ρ : YoungDiagram) (K : Finset ℕ) :
    legSum ρ = legSum (subRows ρ K) + legSum (subRowsCompl ρ K) + columnOverlap ρ K := by
  rw [legSum_eq_sum_choose_colLen ρ le_rfl,
    legSum_eq_sum_choose_colLen _ (rowLen_zero_subRows_le ρ K),
    legSum_eq_sum_choose_colLen (subRowsCompl ρ K) (rowLen_zero_subRows_le ρ _),
    columnOverlap, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [← colLen_subRows_add ρ K j, choose_two_add]

/-- The signed monomial of Claim K factors with the extra power `t^Δ` of equation (2)
in §1 of `gktt_weights.md`. This identity holds for all row sets, without a Horn,
size or support hypothesis. -/
theorem macClaimKFactor_split (μ ν lam : YoungDiagram) (I J K : Finset ℕ) :
    macClaimKFactor μ ν lam =
      macT ^ columnOverlap lam K *
        macClaimKFactor (subRows μ I) (subRows ν J) (subRows lam K) *
        macClaimKFactor (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K) := by
  simp only [macClaimKFactor, macMono_eq]
  rw [← size_subRows_add lam K, ← armSum_subRows_add μ I, ← armSum_subRows_add ν J,
    legSum_subRows_split lam K]
  simp only [pow_add]
  ac_rfl

end

end UnionCorr.KTT
