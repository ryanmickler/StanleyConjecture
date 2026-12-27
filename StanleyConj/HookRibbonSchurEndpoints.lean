import StanleyConj.HookRibbonSkew
import StanleyConj.MacdonaldFlowCone
import StanleyConj.SchurLittlewoodRichardson
import StanleyConj.SchurPieri

/-!
# Hook support from Schur Pieri

Combinatorial part of HookRibbonEndpoints and HookRibbonDilation. The
pair-coordinate lemma is named mem_hookShape_pair to distinguish it from
HookRibbonBalance.mem_hookShape.

The Pieri step uses Macdonald, *Symmetric Functions and Hall Polynomials*,
2nd edition (1995), I (5.17), via `SchurFacts`. For the tableau count
and conjugation see `SchurLittlewoodRichardson`, in particular Stanley,
*Enumerative Combinatorics*, Vol. 2 (1999), Theorem A1.3.3, p. 432.
-/

namespace SymFun.HookRibbon.Dilation
/-- Upper left endpoint cells, using French coordinates (row, column). -/
def starts (μ lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  (skewCells μ lam).filter fun c =>
    (c.1+1,c.2) ∉ skewCells μ lam ∧ (c.2 = 0 ∨ (c.1,c.2-1) ∉ skewCells μ lam)
end SymFun.HookRibbon.Dilation

noncomputable section
namespace SymFun.HookRibbon
open YoungDiagram Finset SchurFacts MacdonaldFlow UnionCorr Window
variable {μ ν lam : YoungDiagram} {r l : ℕ}

/-- A hook is the union of its bottom row and its first column. -/
theorem mem_hookShape_pair {i j : ℕ} :
    (i,j) ∈ hookShape r l ↔ (i = 0 ∧ j ≤ r) ∨ (j = 0 ∧ i ≤ l) := by
  rw [← mem_cells]
  simp only [hookShape, mem_filter, mem_product, mem_range]
  omega

/-- The corner contributes one box in addition to the arm and leg. -/
theorem size_hookShape (r l : ℕ) : (hookShape r l).size = r+l+1 := by
  have he : (hookShape r l).cells =
      ({0} ×ˢ range (r+1)) ∪ (Icc 1 l ×ˢ {0}) := by
    ext ⟨i,j⟩
    rw [mem_cells, mem_hookShape_pair]
    simp only [mem_union, mem_product, mem_range, mem_singleton, mem_Icc]
    omega
  have hd : Disjoint ({0} ×ˢ range (r+1)) (Icc 1 l ×ˢ ({0} : Finset ℕ)) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩
    simp only [mem_product, mem_singleton, mem_range, mem_Icc]
    omega
  rw [YoungDiagram.size, he, card_union_of_disjoint hd]
  simp only [card_product, card_range, card_singleton, Nat.card_Icc]
  omega

/-- Transposition interchanges the arm and leg parameters. -/
theorem transpose_hookShape (r l : ℕ) : (hookShape r l).transpose = hookShape l r := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  rw [mem_transpose]
  simp only [Prod.swap_prod_mk, mem_hookShape_pair, or_comm]

/-- The hook occurs when a vertical l-strip is added to the row of length r+1. -/
theorem hookShape_mem_vStrips (r l : ℕ) :
    hookShape r l ∈ vStrips (rect (r+1) 1) l := by
  rw [mem_vStrips_iff, size_hookShape, PairForm.size_rect]
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨i,j⟩ hij
    rw [mem_iff_lt_rowLen, rowLen_rect] at hij
    rw [mem_hookShape_pair]
    split at hij <;> omega
  · intro i
    by_contra! he
    have hh := mem_iff_lt_rowLen.mpr he
    rw [mem_hookShape_pair, rowLen_rect] at hh
    split at hh <;> omega

/-- The Hall form takes a sum of Schur products to the sum of their coefficients. -/
private theorem hall_sum (s : Finset YoungDiagram) (f : YoungDiagram → SymFun ℚ)
    (g : SymFun ℚ) : hallForm (∑ i ∈ s, f i) g = ∑ i ∈ s, hallForm (f i) g := by
  simpa only [one_smul, one_mul] using hallForm_sum_smul_left s (fun _ => 1) f g

open Classical

/-- Schur multiplication by a row has coefficient one on horizontal
strips and zero elsewhere. We use conjugation to apply vertical Pieri. -/
theorem lrCoeff_row (ρ lam : YoungDiagram) (d : ℕ) :
    lrCoeff ρ (rect d 1) lam =
      if lam.transpose ∈ vStrips ρ.transpose d then 1 else 0 := by
  rw [← lrCoeff_transpose, PairForm.transpose_rect, lrCoeff_eq_hallForm,
    macdonald1995_i_eq_5_17_schur_pieri_column, hall_sum]
  simp [macdonald1995_i_eq_4_8_schur_orthonormal]

/-- Associativity computes the same Schur coefficient by expanding
the row times the column, or by adding the column to μ first. -/
theorem row_column_sum (μ lam : YoungDiagram) (r l : ℕ) :
    (∑ θ ∈ vStrips (rect (r+1) 1) l, lrCoeff μ θ lam) =
      ∑ ρ ∈ vStrips μ l, lrCoeff ρ (rect (r+1) 1) lam := by
  simp_rw [lrCoeff_eq_hallForm]
  rw [← hall_sum, ← mul_sum, ← macdonald1995_i_eq_5_17_schur_pieri_column,
    mul_comm (schur (rect (r+1) 1) : SymFun ℚ), ← mul_assoc,
    macdonald1995_i_eq_5_17_schur_pieri_column, sum_mul, hall_sum]

/-- Schur support for the hook implies a vertical l-strip followed by
a horizontal (r+1)-strip. The hook contributes a positive summand in the
Pieri expansion of the row times the column. Reassociating gives the path. -/
theorem exists_hook_strip_path (hs : SchurSupported μ (hookShape r l) lam) :
    ∃ ρ ∈ vStrips μ l, lam.transpose ∈ vStrips ρ.transpose (r+1) := by
  have h : 0 < ∑ θ ∈ vStrips (rect (r+1) 1) l, lrCoeff μ θ lam := by
    refine sum_pos' (fun θ _ => ?_) ⟨_, hookShape_mem_vStrips r l, hs⟩
    rw [lrCoeff_eq_card_tableaux]
    positivity
  rw [row_column_sum] at h
  obtain ⟨ρ,hρ,hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  rw [lrCoeff_row] at hne
  exact ⟨ρ,hρ,by by_contra hn; simp [hn] at hne⟩

/-- On a vertical then horizontal Pieri path, each lower end of a
vertical edge already belongs to the intermediate vertical strip. -/
theorem lower_mem {ρ : YoungDiagram} {i j : ℕ}
    (ht : lam.transpose ∈ vStrips ρ.transpose (r+1))
    (hc : (i,j) ∈ skewCells μ lam) (hy : (i+1,j) ∈ skewCells μ lam) :
    (i,j) ∈ skewCells μ ρ := by
  have hv := ((mem_vStrips_iff _ _ _).mp ht).2.2 j
  rw [rowLen_transpose, rowLen_transpose] at hv
  have ht' := mem_iff_lt_colLen.mp (mem_sdiff.mp hy).1
  exact mem_sdiff.mpr ⟨mem_iff_lt_colLen.mpr (by omega), (mem_sdiff.mp hc).2⟩

/-- The leg bounds the number of vertical edges, including adjacent
edges in a single column. -/
theorem vertical_le_leg (hs : SchurSupported μ (hookShape r l) lam) :
    skewVEdges μ lam ≤ l := by
  obtain ⟨ρ,hρ,ht⟩ := exists_hook_strip_path hs
  obtain ⟨hsz,hle,_⟩ := (mem_vStrips_iff _ _ _).mp hρ
  have he : (skewCells μ ρ).card = l := by
    rw [skewCells, card_sdiff_of_subset (cells_subset_iff.mpr hle)]
    change ρ.size - μ.size = l
    omega
  rw [← he]
  apply card_le_card
  rintro ⟨i,j⟩ h
  exact lower_mem ht (mem_filter.mp h).1 (mem_filter.mp h).2

/-- The lower edge of a skew square would put two cells of the same
row into the first, vertical strip. -/
theorem noSquare_of_hook (hs : SchurSupported μ (hookShape r l) lam) :
    NoSquare μ lam := by
  obtain ⟨ρ,hρ,ht⟩ := exists_hook_strip_path hs
  rintro ⟨i,j⟩ hc hx hy hxy
  have hm := (mem_sdiff.mp hc).2
  have hr := (mem_sdiff.mp (lower_mem (i := i) (j := j+1) ht hx hxy)).1
  have hb := ((mem_vStrips_iff _ _ _).mp hρ).2.2 i
  rw [mem_cells, mem_iff_lt_rowLen] at hm hr
  omega

/-- Transposition sends each horizontal edge to a vertical one. -/
theorem horizontal_eq_vertical_transpose (μ lam : YoungDiagram) :
    skewHEdges μ lam = skewVEdges μ.transpose lam.transpose := by
  apply card_nbij' Prod.swap Prod.swap
  · rintro ⟨i,j⟩
    simp [skewCells, mem_transpose]
  · rintro ⟨i,j⟩
    simp [skewCells, mem_transpose]
  · exact fun _ _ => Prod.swap_swap _
  · exact fun _ _ => Prod.swap_swap _

/-- The arm bounds the horizontal edges by transposing the Pieri path. -/
theorem horizontal_le_arm (hs : SchurSupported μ (hookShape r l) lam) :
    skewHEdges μ lam ≤ r := by
  have ht : SchurSupported μ.transpose (hookShape l r) lam.transpose := by
    rw [SchurSupported, ← transpose_hookShape, lrCoeff_transpose]
    exact hs
  exact (horizontal_eq_vertical_transpose μ lam).le.trans (vertical_le_leg ht)
namespace Dilation

/-- In the absence of a square no cell can have both a left neighbour
and an upper neighbour. The two missing edges characterize a start. -/
theorem card_starts (hn : NoSquare μ lam) :
    (starts μ lam).card + skewHEdges μ lam + skewVEdges μ lam = (skewCells μ lam).card := by
  let S := skewCells μ lam
  let U := fun c : ℕ × ℕ => (c.1+1,c.2) ∈ S
  let L := fun c : ℕ × ℕ => 0 < c.2 ∧ (c.1,c.2-1) ∈ S
  have hd : ∀ c ∈ S, L c → ¬U c := by
    rintro ⟨i,_|j⟩ hc hl hu
    · exact Nat.not_lt_zero _ hl.1
    have hx : (i,j) ∈ skewCells μ lam := hl.2
    have hz : (i+1,j+1) ∈ skewCells μ lam := hu
    have hy : (i+1,j) ∈ skewCells μ lam := by
      refine mem_sdiff.mpr ⟨lam.up_left_mem le_rfl (Nat.le_succ _) (mem_sdiff.mp hz).1, ?_⟩
      exact fun hy => (mem_sdiff.mp hx).2 (μ.up_left_mem (Nat.le_succ _) le_rfl hy)
    exact hn (i,j) hx hc hy hz
  have he : (S.filter L).card = skewHEdges μ lam := by
    apply card_nbij' (fun c => (c.1,c.2-1)) (fun c => (c.1,c.2+1))
    · rintro ⟨i,_|j⟩ hc
      · exact False.elim (Nat.not_lt_zero _ (mem_filter.mp hc).2.1)
      exact mem_filter.mpr ⟨(mem_filter.mp hc).2.2,(mem_filter.mp hc).1⟩
    · rintro ⟨i,j⟩ hc
      exact mem_filter.mpr ⟨(mem_filter.mp hc).2,Nat.succ_pos j,(mem_filter.mp hc).1⟩
    · rintro ⟨i,j⟩ hc
      exact Prod.ext rfl (Nat.sub_add_cancel (mem_filter.mp hc).2.1)
    · rintro ⟨i,j⟩ _
      rfl
  have hstart : starts μ lam = (S.filter (fun c => ¬ U c)).filter fun c => ¬ L c := by
    ext ⟨i,_|j⟩ <;> simp [starts, S, U, L, and_assoc]
  have hleft : (S.filter (fun c => ¬ U c)).filter L = S.filter L := by
    ext c
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hd c h.1 h.2⟩,h.2⟩⟩
  have h₁ := card_filter_add_card_filter_not (s := S.filter (fun c => ¬ U c)) L
  have h₂ := card_filter_add_card_filter_not (s := S) U
  rw [hleft, he, ← hstart] at h₁
  change (starts μ lam).card + skewHEdges μ lam + (S.filter U).card = S.card
  omega

end Dilation
end SymFun.HookRibbon
