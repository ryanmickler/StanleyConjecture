import StanleyConj.CaiJingRectangle
import StanleyConj.MaxFillCancel

/-!
# The two Stanley diagrams for a rectangle

P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4, assign hooks to the three diagrams in a rectangular
pairing. We recover that assignment from the product in
`SymFun.CaiJing.jackPair_compl_rect`. Reflecting the first input in the rows
and the second in the columns partitions the output rectangle.

The paper writes cells as (column, row). Here `(i,j)` means (row, column).
`StanleyDiagram.value` flips output states, so we store the denominator states
of Corollary 2.8, equation (19), pp. 14–15. Exchanging the inputs then gives
both expressions for the coefficient in equation (21), p. 15.
-/

noncomputable section
open YoungDiagram Finset
namespace SymFun.AlexanderssonMickler

open Jack613Aux
local notation "K" => RatFunc ℚ
variable {P : YoungDiagram → SymFun K} {r s : ℕ} {μ ν : YoungDiagram}

/-- The state stored at output cell `(i,j)` is lower if its row reflection
belongs to the first input and upper otherwise. Its flip gives the hook in
P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), equation (6),
p. 4. The stored state itself gives the denominator in equation (19), p. 14. -/
def rectangularState (s : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) : HookState :=
  if (s - 1 - c.1, c.2) ∈ μ.cells then .L else .U

/-- The rectangular diagram assigns lower hooks to `μ`, upper hooks to `ν`,
and the reflected states to the rectangle of width `r` and height `s`.
For complementary inputs this is the assignment in P. Alexandersson and
R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4, with the output flip built into `StanleyDiagram.value`. -/
def rectangularDiagram (r s : ℕ) (μ ν : YoungDiagram) : StanleyDiagram μ ν (rect r s) :=
  (fun _ => .L, fun _ => .U, fun c => rectangularState s μ c)

/-- Reflect the row index in a rectangle of height `s`. -/
private def reflectRow (s : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (s - 1 - c.1, c.2)

/-- Reflect the column index in a rectangle of width `r`. -/
private def reflectCol (r : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (c.1, r - 1 - c.2)

/-- The row and column bounds on a zero-based cell of the rectangle. -/
private theorem mem_rect {i j : ℕ} :
    (i, j) ∈ (rect r s).cells ↔ i < s ∧ j < r := by
  rw [mem_cells, mem_iff_lt_rowLen, rowLen_rect]
  split <;> omega

/-- The rotated complement lies inside the rectangle, including when one
dimension is zero. -/
private theorem compl_le_rect (μ : YoungDiagram) (r s : ℕ) :
    μ.complDiagram s r ≤ rect r s := by
  rintro ⟨i, j⟩ hc
  change (i, j) ∈ (rect r s).cells
  exact mem_rect.mpr ⟨(MacCongruence.lt_length_of_mem hc).trans_le
    (length_complDiagram_le μ r), (mem_iff_lt_rowLen.mp hc).trans_le
    (rowLen_complDiagram_le μ r i)⟩

/-- A reflection of the rectangle identifies a subdiagram with the cells
whose reflections lie in that subdiagram. Injectivity lets us reindex both
the cardinality and the hook product. -/
private theorem reflection_image (hμ : μ ≤ rect r s) (f : ℕ × ℕ → ℕ × ℕ)
    (hf : ∀ c ∈ (rect r s).cells, f c ∈ (rect r s).cells ∧ f (f c) = c) :
    (rect r s).cells.filter (fun c => f c ∈ μ.cells) = μ.cells.image f ∧
      Set.InjOn f ↑μ.cells := by
  have hinv : Set.LeftInvOn f f ↑μ.cells := fun c hc => (hf c (hμ hc)).2
  refine ⟨?_, hinv.injOn⟩
  ext c
  rw [mem_filter, mem_image]
  constructor
  · exact fun ⟨hc, hm⟩ => ⟨f c, hm, (hf c hc).2⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hf a (hμ ha)).1, by rwa [(hf a (hμ ha)).2]⟩

/-- The output cells in state `L` are exactly the row reflection of `μ`. -/
private theorem lower_cells (hμ : μ ≤ rect r s) :
    (rect r s).cells.filter (fun c => rectangularState s μ c = .L) =
        μ.cells.image (reflectRow s) ∧ Set.InjOn (reflectRow s) ↑μ.cells := by
  have hr (c : ℕ × ℕ) (hc : c ∈ (rect r s).cells) :
      reflectRow s c ∈ (rect r s).cells ∧ reflectRow s (reflectRow s c) = c := by
    obtain ⟨i, j⟩ := c
    obtain ⟨hi, hj⟩ := mem_rect.mp hc
    exact ⟨mem_rect.mpr ⟨show s - 1 - i < s by omega, hj⟩,
      Prod.ext (show s - 1 - (s - 1 - i) = i by omega) rfl⟩
  simpa [rectangularState, reflectRow] using reflection_image hμ (reflectRow s) hr

/-- The remaining output cells are the column reflection of the rotated
complement. This identifies the positions contributing lower hooks to the pairing. -/
private theorem upper_cells (μ : YoungDiagram) (r s : ℕ) :
    (rect r s).cells.filter (fun c => ¬ rectangularState s μ c = .L) =
        (μ.complDiagram s r).cells.image (reflectCol r) ∧
      Set.InjOn (reflectCol r) ↑(μ.complDiagram s r).cells := by
  have hr (c : ℕ × ℕ) (hc : c ∈ (rect r s).cells) :
      reflectCol r c ∈ (rect r s).cells ∧ reflectCol r (reflectCol r c) = c := by
    obtain ⟨i, j⟩ := c
    obtain ⟨hi, hj⟩ := mem_rect.mp hc
    exact ⟨mem_rect.mpr ⟨hi, show r - 1 - j < r by omega⟩,
      Prod.ext rfl (show r - 1 - (r - 1 - j) = j by omega)⟩
  obtain ⟨he, hinj⟩ := reflection_image (compl_le_rect μ r s) (reflectCol r) hr
  refine ⟨Eq.trans (filter_congr ?_) he, hinj⟩
  rintro ⟨i, j⟩ hc
  obtain ⟨hi, hj⟩ := mem_rect.mp hc
  simp [rectangularState, reflectCol, mem_cells, mem_iff_lt_rowLen, rowLen_complDiagram hi]
  omega

/-- For any `μ` inside the rectangle, the diagram has weight zero. Row reflection
matches its lower input states with its lower output states. The second input
is unrestricted since all of its states are upper. -/
theorem weight_rectangularDiagram (hμ : μ ≤ rect r s) (ν : YoungDiagram) :
    StanleyDiagram.weight (rectangularDiagram r s μ ν) = 0 := by
  obtain ⟨he, hinj⟩ := lower_cells hμ
  unfold StanleyDiagram.weight rectangularDiagram
  dsimp only
  rw [MaxFill.numL_coe (rectangularState s μ), he, card_image_iff.mpr hinj]
  simp [StanleyDiagram.numL]

/-! ## The hook product of the diagram -/

/-- The arm and leg in the rectangle are the distances to its two far edges. -/
private theorem rect_arm_leg {i j : ℕ} (hi : i < s) (hj : j < r) :
    (rect r s).arm (i, j) = r - 1 - j ∧ (rect r s).leg (i, j) = s - i - 1 := by
  have hc : (rect r s).colLen j = s := by
    rw [← rowLen_transpose, PairForm.transpose_rect, rowLen_rect, if_pos hj]
  simp only [arm, leg, rowLen_rect, if_pos hi, hc, Nat.sub_right_comm r j 1, and_self]

/-- The upper hooks on the row reflection of `μ` give Cai–Jing's first
rectangular product. Within each column the reflected legs run in reverse order. -/
private theorem upper_product (hμ : μ ≤ rect r s) :
    ∏ c ∈ (rect r s).cells with rectangularState s μ c = .L, jackUpper jackAlpha (rect r s) c =
      CaiJing.h₁ r μ := by
  obtain ⟨he, hinj⟩ := lower_cells hμ
  rw [he, prod_image hinj, CaiJing.h₁_by_index]
  refine prod_congr rfl ?_
  rintro ⟨i, j⟩ hc
  obtain ⟨hi, hj⟩ := mem_rect.mp (show (i, j) ∈ (rect r s).cells from hμ hc)
  obtain ⟨ha, hl⟩ := rect_arm_leg (show s - 1 - i < s by omega) hj
  simp only [reflectRow, jackUpper, ha, hl, show s - (s - 1 - i) - 1 = i by omega, hU]

/-- The lower hooks on the column reflection of the complement give Cai–Jing's
second rectangular product. The arm of a reflected cell equals its original column. -/
private theorem lower_product (μ : YoungDiagram) (r s : ℕ) :
    ∏ c ∈ (rect r s).cells with ¬ rectangularState s μ c = .L, jackLower jackAlpha (rect r s) c =
      CaiJing.h₂ s (μ.complDiagram s r) := by
  obtain ⟨he, hinj⟩ := upper_cells μ r s
  rw [he, prod_image hinj, CaiJing.h₂]
  refine prod_congr rfl ?_
  rintro ⟨i, j⟩ hc
  obtain ⟨hi, hj⟩ := mem_rect.mp (show (i, j) ∈ (rect r s).cells from compl_le_rect μ r s hc)
  obtain ⟨ha, hl⟩ := rect_arm_leg hi (show r - 1 - j < r by omega)
  simp only [reflectCol, jackLower, ha, hl, show r - 1 - (r - 1 - j) = j by omega, hL]

/-- After the output flip, the product over the rectangle is exactly the
product of the two additional factors in W. Cai and N. Jing, *Jack vertex
operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
p. 13. The two reflections identify the cells contributing each factor. -/
theorem rectangularState_product (hμ : μ ≤ rect r s) :
    ∏ c ∈ (rect r s).cells, jackHook jackAlpha (rectangularState s μ c).flip (rect r s) c =
      CaiJing.h₁ r μ * CaiJing.h₂ s (μ.complDiagram s r) := by
  rw [← upper_product hμ, ← lower_product μ r s, ← prod_ite]
  refine prod_congr rfl fun c _ => ?_
  cases rectangularState s μ c <;> simp [jackHook]

/-- For complementary inputs the value of the rectangular diagram is the
four-factor product of Cai–Jing. This identity uses only hook products. -/
theorem value_rectangularDiagram (hμ : μ ≤ rect r s) :
    StanleyDiagram.value (jackHook jackAlpha) (rectangularDiagram r s μ (μ.complDiagram s r)) =
      jackC jackAlpha μ * jackCU jackAlpha (μ.complDiagram s r) *
        CaiJing.h₁ r μ * CaiJing.h₂ s (μ.complDiagram s r) := by
  unfold StanleyDiagram.value rectangularDiagram
  dsimp only
  rw [prod_coe_sort μ.cells (jackHook jackAlpha .L μ),
    prod_coe_sort (μ.complDiagram s r).cells (jackHook jackAlpha .U (μ.complDiagram s r)),
    prod_coe_sort (rect r s).cells (fun c =>
      jackHook jackAlpha (rectangularState s μ c).flip (rect r s) c),
    rectangularState_product hμ, ← mul_assoc]
  rfl

/-- P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4. If `μ` lies in the rectangle, its pairing with the
rotated complement is the value of the explicit rectangular Stanley diagram
for every monic Jack family over `ℚ(α)`. We also prove that the diagram has
weight zero in the library's convention. -/
theorem alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram
    (hP : IsJackP jackAlpha P) (hμ : μ ≤ rect r s) :
    jackPair jackAlpha P μ (μ.complDiagram s r) (rect r s) =
      StanleyDiagram.value (jackHook jackAlpha) (rectangularDiagram r s μ (μ.complDiagram s r)) ∧
    StanleyDiagram.weight (rectangularDiagram r s μ (μ.complDiagram s r)) = 0 := by
  refine ⟨?_, weight_rectangularDiagram hμ _⟩
  have he := CaiJing.jackPair_compl_rect hP (compl_le_rect μ r s)
  rw [CaiJing.complDiagram_complDiagram_of_le_rect hμ] at he
  exact he.trans (value_rectangularDiagram hμ).symm

/-- The second rectangular diagram has the same ordered inputs. Now `ν`
determines the reflected region, and the two input states are exchanged,
as in P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=15), equation (21),
p. 15 and Figure 14, p. 16. -/
def swappedRectangularDiagram (r s : ℕ) (μ ν : YoungDiagram) : StanleyDiagram μ ν (rect r s) :=
  (fun _ => .U, fun _ => .L, fun c => rectangularState s ν c)

/-- The swapped diagram has weight zero whenever the second input lies in
the rectangle. Swapping the two input counts preserves their sum. -/
theorem weight_swappedRectangularDiagram (hν : ν ≤ rect r s) (μ : YoungDiagram) :
    StanleyDiagram.weight (swappedRectangularDiagram r s μ ν) = 0 := by
  have hw := weight_rectangularDiagram hν μ
  unfold StanleyDiagram.weight rectangularDiagram at hw
  unfold StanleyDiagram.weight swappedRectangularDiagram
  dsimp only at hw ⊢
  rwa [add_comm] at hw

/-- Exchanging the inputs gives a second weight-zero diagram for precisely the
same pairing. Complementation in the rectangle is an involution, so Theorem 1.6
with the inputs exchanged applies to the original triple. -/
theorem jackPair_eq_swappedRectangularDiagram
    (hP : IsJackP jackAlpha P) (hμ : μ ≤ rect r s) :
    jackPair jackAlpha P μ (μ.complDiagram s r) (rect r s) =
      StanleyDiagram.value (jackHook jackAlpha)
        (swappedRectangularDiagram r s μ (μ.complDiagram s r)) ∧
    StanleyDiagram.weight (swappedRectangularDiagram r s μ (μ.complDiagram s r)) = 0 := by
  have hc := compl_le_rect μ r s
  refine ⟨?_, weight_swappedRectangularDiagram hc μ⟩
  have he := (alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram hP hc).1
  rw [CaiJing.complDiagram_complDiagram_of_le_rect hμ] at he
  rw [jackPair, mul_comm, ← jackPair, he]
  unfold StanleyDiagram.value rectangularDiagram swappedRectangularDiagram
  dsimp only
  rw [mul_comm (∏ c : (μ.complDiagram s r).cells,
    jackHook jackAlpha .L (μ.complDiagram s r) c)]

/-! ## The two expressions for the Jack coefficient -/

/-- The unflipped output product in the denominator of P. Alexandersson and
R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=14), Corollary 2.8,
equation (19), p. 14. It uses lower hooks on the row reflection of `μ`. -/
def rectangularDenominator (r s : ℕ) (μ : YoungDiagram) : K :=
  ∏ c ∈ (rect r s).cells, jackHook jackAlpha (rectangularState s μ c) (rect r s) c

/-- The norm supplies both hooks at each output cell. One is the denominator
hook, and the other is the hook contributed to the pairing. -/
private theorem norm_split (r s : ℕ) (μ : YoungDiagram) :
    jackNorm jackAlpha (rect r s) = rectangularDenominator r s μ *
      ∏ c ∈ (rect r s).cells, jackHook jackAlpha (rectangularState s μ c).flip (rect r s) c := by
  rw [jackNorm, rectangularDenominator, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  cases rectangularState s μ c <;> simp [jackHook, mul_comm]

/-- P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=14), Corollary 2.8,
equation (19), pp. 14–15. For `μ` in the rectangle and any monic Jack family
over `ℚ(α)`, dividing the pairing by the rectangular norm gives the coefficient
of the integral Jack function indexed by the rectangle. Its denominator uses
the unflipped diagram states. -/
theorem alexandersson_mickler_2309_13870v3_cor_2_8_rectangular_coefficient
    (hP : IsJackP jackAlpha P) (hμ : μ ≤ rect r s) :
    jackPair jackAlpha P μ (μ.complDiagram s r) (rect r s) / jackNorm jackAlpha (rect r s) =
      jackC jackAlpha μ * jackCU jackAlpha (μ.complDiagram s r) /
        rectangularDenominator r s μ := by
  have he := (alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram hP hμ).1
  rw [he, value_rectangularDiagram hμ, mul_assoc (jackC jackAlpha μ * _),
    ← rectangularState_product hμ, norm_split r s μ]
  apply mul_div_mul_right
  refine prod_ne_zero_iff.mpr fun c _ => ?_
  cases rectangularState s μ c
  · exact jackLower_alpha_ne_zero _ _
  · exact jackUpper_alpha_ne_zero _ _

/-- P. Alexandersson and R. Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=15), equation (21),
p. 15. For a diagram contained in a rectangle, exchanging it with its rotated
complement gives equal hook quotients. We use the existence of the Jack family
to obtain an identity in `ℚ(α)` with no family parameter. -/
theorem alexandersson_mickler_2309_13870v3_eq_21_rectangular_coefficients (hμ : μ ≤ rect r s) :
    jackC jackAlpha μ * jackCU jackAlpha (μ.complDiagram s r) / rectangularDenominator r s μ =
      jackCU jackAlpha μ * jackC jackAlpha (μ.complDiagram s r) /
        rectangularDenominator r s (μ.complDiagram s r) := by
  obtain ⟨P, hP, _⟩ := macdonald1995_vi_sec_10_jack_exists_unique
  have he := alexandersson_mickler_2309_13870v3_cor_2_8_rectangular_coefficient hP
    (compl_le_rect μ r s)
  rw [CaiJing.complDiagram_complDiagram_of_le_rect hμ, jackPair, mul_comm, ← jackPair,
    alexandersson_mickler_2309_13870v3_cor_2_8_rectangular_coefficient hP hμ,
    mul_comm (jackC jackAlpha (μ.complDiagram s r))] at he
  exact he

end SymFun.AlexanderssonMickler
