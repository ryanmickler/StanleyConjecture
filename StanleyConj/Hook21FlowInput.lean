import StanleyConj.Hook21FlowWeights
import StanleyConj.UnionStairWeights
import StanleyConj.UnionFKHaiman

/-!
# First-column coefficients of (2,1^k)

This module takes the hook μ = (2,1^k), of size k + 2, as the first input; the
project's main convention takes ν = (2,1^k). We compute the first-column coefficients
w_{μ,κ} (`MacdonaldFlow.inputCoeff`) of μ for its two words, the empty word ∅ and the
one-box word (1), by the column form of the vertical Pieri rule. Removing the first
column of μ leaves (1). Besides μ, the only vertical (k+1)-strip over (1) is the
column (1^{k+2}). Its Pieri coefficient ψ′_{(1^{k+2})/(1)} is a cell product with one
factor. It equals the coefficient ψ′_{(1^{k+2})/(1^{k+1})} of the double Pieri rule,
which Mickler computes as a telescoping product. The comparison of the two orders of
the Pieri steps is ours.

**Notation.** H_k := (q − 1) ∏_{i=1}^{k} (tⁱ − 1) (`hookScalar`), and b_τ := c_τ/c′_τ is
the norm quotient of τ (`MacDual.bNorm`).

**Sources.** `notes/hook_family/double_pieri.md`, (2)–(3), where k is the size of the
hook: k there is k + 2 here. Mickler, *Macdonald Littlewood–Richardson coefficients
via congruences*, unpublished manuscript `hidden_structure_2/wall_factorization_2.tex`,
version of 7 December 2026 (uncommitted, Git blob `0c766efe5fd62ec886e7a796b6f7aebf3c27cf9e`),
`prop:doublepieri`, where the hook (2,1^k) is the second input.
-/

noncomputable section
open Finset YoungDiagram SymFun UnionCorr Hook21 Hook21Mac MacCongruence
open UnionCorr.StairTC.WeightsAux

namespace MacdonaldFlow.Hook

/-- The hook (2,1^k) has k + 1 rows, exactly one cell outside its first column, and a
second column of height one. -/
theorem hook_parameters (k : ℕ) :
    (hook21 k).length = k+1 ∧ (hook21 k).size - (hook21 k).length = 1 ∧
    (hook21 k).colLen 1 = 1 := by
  simp [YoungDiagram.length,colLen_hook21,hook21_size_eq]

/-- Removing the first column of (2,1^k) leaves the one-box diagram (1). -/
theorem remainder_hook (k : ℕ) : remainder (hook21 k) = rect 1 1 := by
  apply eq_oneBox_of_size_one
  have := size_remainder (hook21 k)
  rw [hook21_size_eq,(hook_parameters k).1] at this
  omega

/-- A partition of zero has no cells. -/
private theorem empty_of_size {μ : YoungDiagram} (h : μ.size = 0) : μ = ⊥ :=
  YoungDiagram.ext (card_eq_zero.mp h)

open Classical in
/-- For R = s = 1 the words are the empty word ∅ and the one-box word (1), the
partitions of size at most one with at most one row. -/
theorem words_one : words 1 1 = {⊥, rect 1 1} := by
  classical
  ext κ
  rw [mem_words,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hs,_⟩
    rcases Nat.eq_zero_or_pos κ.size with h|h
    · exact Or.inl (empty_of_size h)
    · exact Or.inr (eq_oneBox_of_size_one (by omega))
  · rintro (rfl|rfl)
    · simp [length_empty,size_bot']
    · simp [oneBox_data.1,oneBox_data.2.1]

/-- The vertical (k+1)-strips over (1) are (2,1^k) and the column (1^{k+2}). So the
column (1^{k+2}) is the only other term of the vertical Pieri expansion; it gives the
column correction. -/
theorem other_hook (k : ℕ) :
    otherPieriTerms (hook21 k) = {rect 1 (k+2)} := by
  classical
  ext ρ
  rw [mem_singleton]
  constructor
  · intro h
    obtain ⟨hs,hl,_⟩ := otherPieriTerms_bounds h
    rw [hook21_size_eq] at hs
    rw [(hook_parameters k).1] at hl
    have he : ρ.length = k+2 := by have := length_le_size ρ; omega
    have hz : (remainder ρ).size = 0 := by have := size_remainder ρ; omega
    have h0 := rowLen_remainder ρ 0
    rw [empty_of_size hz] at h0
    have hh : (⊥ : YoungDiagram).rowLen 0 = 0 :=
      YoungDiagram.rowLen_eq_zero_of_length_le (by rw [length_empty])
    rw [hh] at h0
    exact (eq_rect_one_of_rowLen_zero_le_one (by omega : ρ.rowLen 0 ≤ 1)).trans (by rw [he])
  · rintro rfl
    rw [otherPieriTerms,mem_erase,remainder_hook,(hook_parameters k).1,
      vStrips,mem_filter,PairForm.mem_partitionsOf,PairForm.size_rect,oneBox_data.1]
    refine ⟨(hook21_ne_rect_one k).symm,by omega,?_,?_⟩
    · intro c hc
      rw [mem_rect_one_iff] at hc ⊢
      omega
    · intro i
      rw [rowLen_rect,rowLen_rect]
      split_ifs <;> omega

/-- The vertical Pieri coefficient ψ′_{(1^{k+2})/(1)} equals
ψ′_{(1^{k+2})/(1^{k+1})} (`UnionCorr.Hook21Mac.cKM`), the coefficient of the correction
term of the double Pieri rule. In the cell form of ψ′ (Macdonald, VI (6.23),
`UnionCorr.Hook21Mac.macdonald1995_vi_eq_6_23_psi_prime_cell_form`), the cell (0, 0)
of (1) is the only cell that lies in a column of the strip and not in a row of the
strip, so the product has one factor. -/
theorem column_correction (k : ℕ) :
    vPieriCoeff (rect 1 1) (rect 1 (k+2)) = cKM k := by
  have hle : rect 1 1 ≤ rect 1 (k+2) := by
    intro c hc
    rw [mem_rect_one_iff] at hc ⊢
    omega
  have hv (i : ℕ) : (rect 1 (k+2)).rowLen i ≤ (rect 1 1).rowLen i + 1 := by
    rw [rowLen_rect,rowLen_rect]
    split_ifs <;> omega
  have hf : colNotRow (rect 1 1) (rect 1 (k+2)) = {(0,0)} := by
    ext ⟨i,j⟩
    simp only [colNotRow,mem_filter,YoungDiagram.mem_cells,mem_rect_one_iff,mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hi,rfl⟩,_,hh⟩
      by_cases he : i = 0
      · exact ⟨he,rfl⟩
      · exact (hh ⟨(i,0),⟨hi,rfl⟩,fun h => by have := h.1; simp at this; omega,rfl⟩).elim
    · rintro ⟨rfl,rfl⟩
      refine ⟨⟨by omega,rfl⟩,⟨(1,0),⟨by omega,rfl⟩,by simp,rfl⟩,?_⟩
      rintro ⟨x,hx,hn,he⟩
      exact hn ⟨by omega,hx.2⟩
  have h (d : ℕ) : (0,0) ∈ rect 1 (d+1) := by simp [mem_rect_one_iff]
  rw [macdonald1995_vi_eq_6_23_psi_prime_cell_form hle hv,psiBox,hf,prod_singleton,
    MacDual.macBox_eq (h (k+1)), MacDual.macBox_eq (h 0), cKM_eq]
  simp [YoungDiagram.arm,YoungDiagram.leg,rowLen_rect,colLen_zero_rect_one,MacDual.bN]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- For a Macdonald family P and every partition τ, the coefficient a_{τ,τ} of g_τ in
P_τ is 1/b_τ. The proof uses the triangularity of P_{τ′} in the elementary basis. -/
theorem horizontal_self {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (τ : YoungDiagram) : horizontalCoeff P τ τ = 1 / MacDual.bNorm τ := by
  have h := eCoeff_transpose_self hP τ.transpose
  rw [transpose_transpose] at h
  simp [horizontalCoeff,h]

/-- The norm quotient of the one-box diagram is b_{(1)} = (1 − t)/(1 − q). -/
theorem bNorm_oneBox : MacDual.bNorm (rect 1 1) = (1-macT) / (1-macQ) := by
  have h : (rect 1 1).cells = {(0,0)} := by
    ext ⟨i,j⟩
    simp [mem_rect_one_iff]
  simp [MacDual.bNorm,macC,h,macLower,macUpper,YoungDiagram.arm,YoungDiagram.leg,
    rowLen_rect,colLen_zero_rect_one]

/-- The common scalar H_k := (q − 1) ∏_{i=1}^{k} (tⁱ − 1) of the two hook words. -/
def hookScalar (k : ℕ) : QQt := (macQ - 1) * ∏ i ∈ range k, (macT^(i+1) - 1)

/-- H_k = (q − 1) · (−1)^k · ∏_{i=1}^{k} (1 − tⁱ). The factors tⁱ − 1 of H_k are
reversed lower hooks. The product of the ordinary lower hooks 1 − tⁱ of the cells of
the first column other than (0, 0) is `UnionCorr.Hook21Mac.hookTail`. -/
theorem hookScalar_eq (k : ℕ) : hookScalar k = (macQ-1)*((-1)^k * hookTail k) := by
  rw [hookScalar,hookTail]
  simp_rw [show ∀ i : ℕ, macT^(i+1) - 1 = -(1-macT^(i+1)) from fun i => by ring]
  rw [prod_neg,card_range]

/-- For a Macdonald family P, the first-column coefficients of μ = (2,1^k) are

  w_{μ,(1)} = H_k (q t^{k+1} − 1),   w_{μ,∅} = −H_k (t^{k+2} − 1).

They include the sign (−1)^{|μ|} of the first-column expansion. The coefficient of the
empty word comes from the column correction (1^{k+2}). -/
theorem input_hook {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (k : ℕ) :
    inputCoeff P (hook21 k) (rect 1 1) = hookScalar k * (macQ * macT^(k+1)-1) ∧
    inputCoeff P (hook21 k) ⊥ = -(hookScalar k * (macT^(k+2)-1)) := by
  classical
  have he : remainder (rect 1 (k+2)) = ⊥ := by
    apply empty_of_size
    have h := size_remainder (rect 1 (k+2))
    rw [YoungDiagram.length, colLen_zero_rect_one,PairForm.size_rect] at h
    omega
  have hb : MacDual.bNorm ⊥ = 1 := by simp [MacDual.bNorm,macC]
  have ht : 1 - macT ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)
  have hp : 1 - macQ * macT^(k+1) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := k+1) (Or.inl one_ne_zero)
  have hz : horizontalCoeff P ⊥ (rect 1 1) = 0 := by
    simp [horizontalCoeff,size_bot',oneBox_data.1]
  have hy : horizontalCoeff P (rect 1 1) ⊥ = 0 := by
    simp [horizontalCoeff,size_bot',oneBox_data.1]
  simp only [inputCoeff,(hook_parameters k).2.1]
  simp only [hook21_size_eq,macC_hook21,hookScalar_eq,
    firstCoeff,other_hook,remainder_hook,sum_singleton,he,mul_zero,sum_const_zero,sub_zero,
    column_correction,horizontal_self hP,hb,bNorm_oneBox,hz,hy,cKM_eq]
  constructor <;> field_simp <;> ring

end MacdonaldFlow.Hook
