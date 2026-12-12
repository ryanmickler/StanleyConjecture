import StanleyConj.AlexanderssonMicklerRectangle
import StanleyConj.JackWindowDiagram

/-!
# Jack coefficients for the union with a rectangle

P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=22), Corollary 3.6,
p. 22 and Figure 26, p. 23, express the coefficient for the union as an
exterior hook ratio times a rectangular coefficient. We prove this first,
following R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=11), Corollary 2.11,
p. 11. The window identity is proved by vertical Pieri in `JackWindow`.

The inner calculation is W. Cai and N. Jing, *Jack vertex operators and
realization of Jack functions*, [arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13),
Theorem 4.7, pp. 13–14, in the two diagram forms proved in
`AlexanderssonMicklerRectangle`. Extending the two diagrams gives the strong
Stanley result for the union. No containment of either original input in the
rectangle is required.
-/

noncomputable section
open YoungDiagram Finset
namespace SymFun.AlexanderssonMickler
open JackWindow
local notation "K" => RatFunc ℚ
variable {μ : YoungDiagram} {r s : ℕ} {P : YoungDiagram → SymFun K}

namespace RectangularUnion

/-- The row of the first missing cell in the last column of the rectangle.
When the rectangle is already contained in `μ`, the window is empty. -/
def rowStart (μ : YoungDiagram) (r : ℕ) : ℕ := μ.colLen (r - 1)

/-- The column of the first missing cell in the last row of the rectangle. -/
def colStart (μ : YoungDiagram) (s : ℕ) : ℕ := μ.rowLen (s - 1)

/-- Width of the rectangle left after deleting the common initial columns. -/
def width (μ : YoungDiagram) (r s : ℕ) : ℕ := r - colStart μ s

/-- Height of the rectangle left after deleting the common initial rows. -/
def height (μ : YoungDiagram) (r s : ℕ) : ℕ := s - rowStart μ r

/-- The partition called `μ₂` in Corollary 3.6, translated to the origin. -/
def inner (μ : YoungDiagram) (r s : ℕ) : YoungDiagram :=
  crop (rowStart μ r) (colStart μ s) μ

/-- The second input `σ̄` is the rotated complement of the intersection
`σ = μ ⊓ rect r s` in the original rectangle. -/
def complement (μ : YoungDiagram) (r s : ℕ) : YoungDiagram :=
  (μ ⊓ rect r s).complDiagram s r

/-- Coordinates of a cell in the rectangle, with the row index first. -/
private theorem in_rect {i j : ℕ} : (i,j) ∈ rect r s ↔ i < s ∧ j < r := by
  rw [mem_iff_lt_rowLen, rowLen_rect]
  split <;> omega

/-- Every cell of the skew diagram lies inside the indicated rectangle. -/
theorem covers (μ : YoungDiagram) (r s : ℕ) :
    Covers (rowStart μ r) (colStart μ s) μ (μ ⊔ rect r s) := by
  rintro ⟨i,j⟩ hc
  obtain ⟨hm, ho⟩ := mem_filter.mp hc
  rcases YoungDiagram.mem_sup.mp hm with h | h
  · exact h
  obtain ⟨hi,hj⟩ := in_rect.mp h
  rcases ho with hx | hy
  · have he : (i, r - 1) ∈ μ := mem_iff_lt_colLen.mpr hx
    exact μ.up_left_mem le_rfl (by omega) he
  · have he : (s - 1, j) ∈ μ := mem_iff_lt_rowLen.mpr hy
    exact μ.up_left_mem (by omega) le_rfl he

/-- If the skew shape is nonempty its bounding rectangle is sharp. Its
first row meets the last column, its first column meets the last row, and
the far corner is also missing from `μ`. -/
theorem window_endpoints (h : ¬ rect r s ≤ μ) :
    (rowStart μ r, r - 1) ∈ (rect r s).cells \ μ.cells ∧
    (s - 1, colStart μ s) ∈ (rect r s).cells \ μ.cells ∧
    (s - 1, r - 1) ∈ (rect r s).cells \ μ.cells := by
  have hpos : 0 < r ∧ 0 < s := by
    by_contra hn
    apply h
    rintro ⟨i,j⟩ hc
    have := in_rect.mp hc
    omega
  have hn : (s - 1, r - 1) ∉ μ := by
    intro hm
    apply h
    rintro ⟨i,j⟩ hc
    obtain ⟨hi,hj⟩ := in_rect.mp hc
    exact μ.up_left_mem (by omega) (by omega) hm
  have ha := mt mem_iff_lt_colLen.mpr hn
  have hb := mt mem_iff_lt_rowLen.mpr hn
  simp only [mem_sdiff, mem_cells, in_rect, rowStart, colStart]
  exact ⟨⟨⟨by omega, by omega⟩, fun he => lt_irrefl _ (mem_iff_lt_colLen.mp he)⟩,
    ⟨⟨by omega, by omega⟩, fun he => lt_irrefl _ (mem_iff_lt_rowLen.mp he)⟩,
    ⟨by omega, by omega⟩, hn⟩

/-- Beyond the two offsets, every retained cell of the input lies in the
original rectangle. This also handles zero dimensions and an empty skew shape. -/
private theorem retained {i j : ℕ} (hi : rowStart μ r ≤ i) (hj : colStart μ s ≤ j)
    (hc : (i,j) ∈ μ) : (i,j) ∈ rect r s := by
  apply in_rect.mpr
  constructor
  · by_contra! hs
    have hm := μ.up_left_mem (show s - 1 ≤ i by omega) le_rfl hc
    exact (not_lt.mpr hj) (mem_iff_lt_rowLen.mp hm)
  · by_contra! hr
    have hm := μ.up_left_mem le_rfl (show r - 1 ≤ j by omega) hc
    exact (not_lt.mpr hi) (mem_iff_lt_colLen.mp hm)

/-- The output inside the window is exactly the translated rectangle. -/
theorem crop_union (μ : YoungDiagram) (r s : ℕ) :
    crop (rowStart μ r) (colStart μ s) (μ ⊔ rect r s) =
      rect (width μ r s) (height μ r s) := by
  ext ⟨i,j⟩
  rw [mem_cells, mem_cells, mem_crop, shift, YoungDiagram.mem_sup]
  dsimp only
  have he : (rowStart μ r + i, colStart μ s + j) ∈ μ →
      (rowStart μ r + i, colStart μ s + j) ∈ rect r s :=
    retained (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  rw [or_iff_right_of_imp he, in_rect, in_rect, width, height]
  omega

/-- The translated first input fits in the smaller rectangle. -/
theorem inner_le (μ : YoungDiagram) (r s : ℕ) :
    inner μ r s ≤ rect (width μ r s) (height μ r s) := by
  rw [← crop_union, inner]
  exact crop_mono _ _ le_sup_left

/-- Intersecting with the original rectangle truncates each of its rows. -/
private theorem intersection_row {i : ℕ} (hi : i < s) (μ : YoungDiagram) (r : ℕ) :
    (μ ⊓ rect r s).rowLen i = min (μ.rowLen i) r := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, YoungDiagram.mem_inf, in_rect, mem_iff_lt_rowLen, lt_min_iff]
  simp [hi]

/-- The rotated complement is unchanged when the common rows and columns
are discarded. This identifies the second input required by Cai–Jing. -/
theorem complement_inner (μ : YoungDiagram) (r s : ℕ) :
    complement μ r s = (inner μ r s).complDiagram (height μ r s) (width μ r s) := by
  unfold complement height
  apply ext_of_rowLen_lt (length_complDiagram_le _ _)
    ((length_complDiagram_le _ _).trans (Nat.sub_le s (rowStart μ r)))
  intro i hi
  rw [rowLen_complDiagram hi, intersection_row (show s - 1 - i < s by omega)]
  by_cases ht : i < s - rowStart μ r
  · rw [rowLen_complDiagram ht, inner, row_crop,
      show rowStart μ r + (s - rowStart μ r - 1 - i) = s - 1 - i by omega]
    have := μ.rowLen_anti (s - 1 - i) (s - 1) (Nat.sub_le _ _)
    unfold width colStart
    omega
  · rw [rowLen_eq_zero_of_length_le ((length_complDiagram_le _ _).trans (le_of_not_gt ht))]
    have hr : s - 1 - i < μ.colLen (r - 1) := by unfold rowStart at ht; omega
    have : r - 1 < μ.rowLen (s - 1 - i) := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hr)
    omega

/-- The active exterior cells are precisely the strips left of the window
and below it in French notation. The corner belongs to neither strip. -/
def strips (μ : YoungDiagram) (r s : ℕ) : Finset (ℕ × ℕ) :=
  (exterior (rowStart μ r) (colStart μ s) μ).filter fun c =>
    (rowStart μ r ≤ c.1 ∧ c.1 < s ∧ c.2 < colStart μ s) ∨
    (c.1 < rowStart μ r ∧ colStart μ s ≤ c.2 ∧ c.2 < r)

/-- The factor `F` of P. Alexandersson and R. Mickler, *New cases of the
Strong Stanley Conjecture*, [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=22),
Corollary 3.6, p. 22. Each cell left of the window contributes a lower-hook
ratio, each cell below an upper-hook ratio. The numerator uses `μ` and the
denominator uses `μ ⊔ rect r s`. -/
def factor (μ : YoungDiagram) (r s : ℕ) : K :=
  ∏ c ∈ strips μ r s, jackHook jackAlpha (exteriorState (rowStart μ r) c) μ c /
    jackHook jackAlpha (exteriorState (rowStart μ r) c) (μ ⊔ rect r s) c

/-- Rows of the input beyond the height of the rectangle are unchanged. -/
private theorem row_beyond {i : ℕ} (hi : s ≤ i) :
    μ.rowLen i = (μ ⊔ rect r s).rowLen i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, YoungDiagram.mem_sup, in_rect]
  simp [not_lt.mpr hi]

/-- Columns of the input beyond the width of the rectangle are unchanged. -/
private theorem col_beyond {j : ℕ} (hj : r ≤ j) :
    μ.colLen j = (μ ⊔ rect r s).colLen j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, YoungDiagram.mem_sup, in_rect]
  simp [not_lt.mpr hj]

/-- Outside the two strips the row and column lengths are unchanged.
Both choices of hook therefore cancel, including in the corner. -/
theorem factor_eq_exteriorFactor (μ : YoungDiagram) (r s : ℕ) :
    factor μ r s = exteriorFactor (rowStart μ r) (colStart μ s) μ (μ ⊔ rect r s) := by
  have h := covers μ r s
  have hle : μ ≤ μ ⊔ rect r s := le_sup_left
  rw [factor, exteriorFactor, exteriorProduct, exteriorProduct,
    ← h.exterior_eq hle, ← prod_div_distrib]
  refine prod_subset (filter_subset _ _) ?_
  rintro ⟨i,j⟩ hc hn
  have ho : i < rowStart μ r ∨ j < colStart μ s := (mem_filter.mp hc).2
  have hx : ¬ ((rowStart μ r ≤ i ∧ i < s ∧ j < colStart μ s) ∨
      (i < rowStart μ r ∧ colStart μ s ≤ j ∧ j < r)) :=
    fun he => hn (mem_filter.mpr ⟨hc, he⟩)
  have hr : μ.rowLen i = (μ ⊔ rect r s).rowLen i := by
    by_cases hi : i < rowStart μ r
    · exact h.row_eq hle hi
    · exact row_beyond (by omega)
  have ht : μ.colLen j = (μ ⊔ rect r s).colLen j := by
    by_cases hj : j < colStart μ s
    · exact h.col_eq hle hj
    · exact col_beyond (by omega)
  cases exteriorState (rowStart μ r) (i,j)
  · change jackUpper jackAlpha μ (i,j) / jackUpper jackAlpha (μ ⊔ rect r s) (i,j) = 1
    have he : jackUpper jackAlpha μ (i,j) = jackUpper jackAlpha (μ ⊔ rect r s) (i,j) := by
      simp only [jackUpper, arm, leg, hr, ht]
    rw [he, div_self (jackUpper_alpha_ne_zero _ _)]
  · change jackLower jackAlpha μ (i,j) / jackLower jackAlpha (μ ⊔ rect r s) (i,j) = 1
    have he : jackLower jackAlpha μ (i,j) = jackLower jackAlpha (μ ⊔ rect r s) (i,j) := by
      simp only [jackLower, arm, leg, hr, ht]
    rw [he, div_self (jackLower_alpha_ne_zero _ _)]

end RectangularUnion

open RectangularUnion

/-- P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=22), Corollary 3.6,
p. 22. For any partition `μ`, the Jack coefficient of its union with the
rectangle, with second input the rotated complement of the intersection,
is the two-strip factor times the coefficient in the smaller rectangle.

This proof applies the window identity before evaluating the inner coefficient,
as in R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=11), Corollary 2.11,
p. 11. The second input remains the same by `RectangularUnion.complement_inner`. -/
theorem alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union
    (hP : IsJackP jackAlpha P) (μ : YoungDiagram) (r s : ℕ) :
    jackPair jackAlpha P μ (complement μ r s) (μ ⊔ rect r s) /
        jackNorm jackAlpha (μ ⊔ rect r s) =
      factor μ r s * (jackPair jackAlpha P (inner μ r s) (complement μ r s)
        (rect (width μ r s) (height μ r s)) /
          jackNorm jackAlpha (rect (width μ r s) (height μ r s))) := by
  rw [coefficient_crop hP le_sup_left (covers μ r s), crop_union, factor_eq_exteriorFactor]
  rfl

/-- For arbitrary `ν`, the only nonzero pairing with output `μ ⊔ rect r s`
has second input the rotated complement of the intersection. This consequence
of windowing uses the support direction of W. Cai and N. Jing, *Jack vertex
operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
p. 13, on the smaller rectangle with the inputs exchanged. -/
theorem jackPair_union_ne_zero_iff (hP : IsJackP jackAlpha P) (μ ν : YoungDiagram) (r s : ℕ) :
    jackPair jackAlpha P μ ν (μ ⊔ rect r s) ≠ 0 ↔ ν = complement μ r s := by
  have hf : flippedExterior (rowStart μ r) (colStart μ s) (μ ⊔ rect r s) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun c _ => ?_
    cases exteriorState (rowStart μ r) c
    · exact jackLower_alpha_ne_zero _ _
    · exact jackUpper_alpha_ne_zero _ _
  have he := (CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing hP
    (width μ r s) (height μ r s) ν (inner μ r s)).1
  rw [jackPair, mul_comm, ← jackPair, and_iff_right (inner_le μ r s)] at he
  rw [pairing_crop hP le_sup_left (covers μ r s), crop_union, mul_ne_zero_iff,
    and_iff_right (mul_ne_zero (exteriorProduct_ne _ _ _) hf), complement_inner]
  exact he

/-- Both hook quotients in the inner rectangle give the same union coefficient
after multiplication by `factor`. This implements the two choices in Figure 26
of P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=23), p. 23, by
applying Corollary 2.8 and equation (21), pp. 14–15, inside Corollary 3.6. -/
theorem rectangularUnion_coefficients (hP : IsJackP jackAlpha P) (μ : YoungDiagram) (r s : ℕ) :
    let τ := inner μ r s
    let ν := complement μ r s
    let k := width μ r s
    let l := height μ r s
    let g := jackPair jackAlpha P μ ν (μ ⊔ rect r s) / jackNorm jackAlpha (μ ⊔ rect r s)
    g = factor μ r s * (jackC jackAlpha τ * jackCU jackAlpha ν /
        rectangularDenominator k l τ) ∧
    g = factor μ r s * (jackCU jackAlpha τ * jackC jackAlpha ν /
        rectangularDenominator k l ν) := by
  dsimp only
  rw [alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union hP, complement_inner,
    alexandersson_mickler_2309_13870v3_cor_2_8_rectangular_coefficient hP (inner_le μ r s)]
  exact ⟨rfl, congrArg (factor μ r s * ·)
    (alexandersson_mickler_2309_13870v3_eq_21_rectangular_coefficients (inner_le μ r s))⟩

/-- Extend the rectangular assignment of Theorem 1.6 inside the window.
The first input receives lower hooks there and the second receives upper
hooks. Outside the window the first input and the union have equal states,
as in Figure 26 of P. Alexandersson and R. Mickler, *New cases of the Strong
Stanley Conjecture*, [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=23),
p. 23. -/
def rectangularUnionDiagram (μ : YoungDiagram) (r s : ℕ) :
    StanleyDiagram μ (complement μ r s) (μ ⊔ rect r s) :=
  extendDiagram (rowStart μ r) (colStart μ s) μ (complement μ r s) (μ ⊔ rect r s)
    (fun _ => .L) (fun _ => .U) (rectangularState (height μ r s) (inner μ r s))

/-- The second choice in Figure 26 of P. Alexandersson and R. Mickler,
*New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=23), p. 23.
Exchange the two local input assignments and reflect the second input in
the output window. Keep the original exterior assignment. -/
def swappedRectangularUnionDiagram (μ : YoungDiagram) (r s : ℕ) :
    StanleyDiagram μ (complement μ r s) (μ ⊔ rect r s) :=
  extendDiagram (rowStart μ r) (colStart μ s) μ (complement μ r s) (μ ⊔ rect r s)
    (fun _ => .U) (fun _ => .L) (rectangularState (height μ r s) (complement μ r s))

/-- P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.7,
p. 4 and Corollary 3.4, p. 21. For every `μ` and rectangle, the integral
Jack pairing for their union and the complementary second input is the
value of an explicit weight-zero Stanley diagram. We use the window
assignment from Corollary 3.6 and Figure 26, pp. 22–23. The local pairing
is Theorem 1.6, proved here from Cai–Jing. -/
theorem alexandersson_mickler_2309_13870v3_thm_1_7_rectangular_union
    (hP : IsJackP jackAlpha P) (μ : YoungDiagram) (r s : ℕ) :
    jackPair jackAlpha P μ (complement μ r s) (μ ⊔ rect r s) =
        StanleyDiagram.value (jackHook jackAlpha) (rectangularUnionDiagram μ r s) ∧
      StanleyDiagram.weight (rectangularUnionDiagram μ r s) = 0 := by
  unfold rectangularUnionDiagram
  apply extend_pairing hP le_sup_left (covers μ r s)
  rw [crop_union, complement_inner]
  exact alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram hP (inner_le μ r s)

/-- The alternative assignment from Figure 26 gives the same union pairing
and also has weight zero. The swap takes place only inside the window, since
the exterior factors do not depend on the choice of rectangular diagram. -/
theorem jackPair_eq_swappedRectangularUnionDiagram
    (hP : IsJackP jackAlpha P) (μ : YoungDiagram) (r s : ℕ) :
    jackPair jackAlpha P μ (complement μ r s) (μ ⊔ rect r s) =
        StanleyDiagram.value (jackHook jackAlpha) (swappedRectangularUnionDiagram μ r s) ∧
      StanleyDiagram.weight (swappedRectangularUnionDiagram μ r s) = 0 := by
  unfold swappedRectangularUnionDiagram
  apply extend_pairing hP le_sup_left (covers μ r s)
  rw [crop_union, complement_inner]
  exact jackPair_eq_swappedRectangularDiagram hP (inner_le μ r s)

end SymFun.AlexanderssonMickler
