import StanleyConj.Jack613
import StanleyConj.JackStanleyPieriProof
import StanleyConj.PieriInduction
import StanleyConj.Conjectures

/-!
# Translation of a Jack pairing inside a rectangular window

R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=10), Theorem 2.10,
equation (25), pp. 10–11, relates a Jack coefficient to the one in the window.
Here the window retains the cells in rows at least `a` and columns at least `b`.
The two diagrams must agree outside it. We prove this case directly by vertical
Pieri induction, tracking the ratios contributed by the common rows.
-/

noncomputable section
open YoungDiagram Finset
namespace SymFun.JackWindow
open Jack613Aux
local notation "K" => RatFunc ℚ

variable {a b k : ℕ} {μ ν ρ τ lam : YoungDiagram} {P : YoungDiagram → SymFun K}

/-- Return a cell of the translated diagram to its original coordinates. -/
def shift (a b : ℕ) (c : ℕ × ℕ) : ℕ × ℕ := (a + c.1, b + c.2)

/-- Translation by the window offset is injective. -/
theorem shift_injective (a b : ℕ) : Function.Injective (shift a b) := by
  rintro ⟨i, j⟩ ⟨x, y⟩ h
  simpa [shift] using h

/-- Discard the first `a` rows and `b` columns and move the remaining cells
to the origin. -/
def crop (a b : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.preimage (shift a b) (shift_injective a b).injOn
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨x, y⟩ hxy h
    rw [mem_coe, mem_preimage] at h ⊢
    obtain ⟨hx, hy⟩ := Prod.mk_le_mk.mp hxy
    exact μ.up_left_mem (Nat.add_le_add_left hx a) (Nat.add_le_add_left hy b) h

/-- Membership after translation is membership at the original position. -/
@[simp] theorem mem_crop {c : ℕ × ℕ} : c ∈ crop a b μ ↔ shift a b c ∈ μ :=
  mem_preimage (hf := (shift_injective a b).injOn)

/-- Cropping preserves containment. -/
theorem crop_mono (a b : ℕ) (h : μ ≤ lam) : crop a b μ ≤ crop a b lam :=
  fun _ hc => mem_crop.mpr (h (mem_crop.mp hc))

/-- Row lengths after removing the common rows and columns. -/
theorem row_crop (a b : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (crop a b μ).rowLen i = μ.rowLen (a + i) - b := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, mem_crop, shift, mem_iff_lt_rowLen]
  dsimp only
  omega

/-- Column lengths after removing the common rows and columns. -/
theorem col_crop (a b : ℕ) (μ : YoungDiagram) (j : ℕ) :
    (crop a b μ).colLen j = μ.colLen (b + j) - a := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, mem_crop, shift, mem_iff_lt_colLen]
  dsimp only
  omega

/-- The exterior consists of the discarded cells of the diagram. -/
def exterior (a b : ℕ) (μ : YoungDiagram) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun c => c.1 < a ∨ c.2 < b

/-- The skew diagram is inside the window if all exterior cells of the
outer diagram are already in the inner diagram. -/
def Covers (a b : ℕ) (μ lam : YoungDiagram) : Prop :=
  exterior a b lam ⊆ μ.cells

/-- In an interval covered by a window every intermediate pair is covered. -/
theorem Covers.sub (h : Covers a b μ lam) (h₁ : μ ≤ ρ) (h₂ : τ ≤ lam) :
    Covers a b ρ τ := by
  intro c hc
  obtain ⟨ht, ho⟩ := mem_filter.mp hc
  exact h₁ (h (mem_filter.mpr ⟨h₂ ht, ho⟩))

/-- A covered pair has the same exterior. -/
theorem Covers.exterior_eq (h : Covers a b μ lam) (hle : μ ≤ lam) :
    exterior a b μ = exterior a b lam := by
  ext c
  simp only [exterior, mem_filter]
  exact ⟨fun ⟨hc, ho⟩ => ⟨hle hc, ho⟩, fun ⟨hc, ho⟩ => ⟨h (mem_filter.mpr ⟨hc, ho⟩), ho⟩⟩

/-- A diagram splits into its exterior and the image of its crop. -/
theorem cells_split (a b : ℕ) (μ : YoungDiagram) :
    μ.cells = exterior a b μ ∪ (crop a b μ).cells.image (shift a b) := by
  ext ⟨i,j⟩
  rw [mem_union, exterior, mem_filter, mem_image]
  constructor
  · intro hc
    by_cases ho : i < a ∨ j < b
    · exact Or.inl ⟨hc, ho⟩
    · have he : shift a b (i - a, j - b) = (i,j) :=
        Prod.ext (show a + (i - a) = i by omega) (show b + (j - b) = j by omega)
      exact Or.inr ⟨_, mem_crop.mpr (he.symm ▸ hc), he⟩
  · rintro (⟨hc, _⟩ | ⟨c, hc, he⟩)
    · exact hc
    · rw [← he]
      exact mem_crop.mp hc

/-- No retained cell is exterior. -/
theorem disjoint_shift (a b : ℕ) (μ : YoungDiagram) :
    Disjoint (exterior a b μ) ((crop a b μ).cells.image (shift a b)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨c, _, rfl⟩ := mem_image.mp hy
  have := (mem_filter.mp hx).2
  simp [shift] at this

/-- Count the exterior once and the retained diagram once. -/
theorem size_split (a b : ℕ) (μ : YoungDiagram) :
    μ.size = (exterior a b μ).card + (crop a b μ).size := by
  rw [size, cells_split a b μ, card_union_of_disjoint (disjoint_shift a b μ),
    card_image_of_injective _ (shift_injective a b)]
  rfl

/-- Factor a product into exterior and translated interior factors. -/
theorem prod_split {M : Type*} [CommMonoid M] (a b : ℕ) (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c = (∏ c ∈ exterior a b μ, f c) *
      ∏ c ∈ (crop a b μ).cells, f (shift a b c) := by
  rw [cells_split a b μ, prod_union (disjoint_shift a b μ), prod_image (shift_injective a b).injOn]

/-- For a covered pair, agreement after cropping implies equality. -/
theorem Covers.eq_of_crop_eq (h : Covers a b μ lam) (hle : μ ≤ lam)
    (he : crop a b μ = crop a b lam) : μ = lam := by
  apply YoungDiagram.ext
  rw [cells_split a b μ, h.exterior_eq hle, he, ← cells_split]

/-- The common discarded rows have equal lengths. -/
theorem Covers.row_eq (h : Covers a b μ lam) (hle : μ ≤ lam) {i : ℕ} (hi : i < a) :
    μ.rowLen i = lam.rowLen i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen]
  exact ⟨fun hc => hle hc, fun hc => h (mem_filter.mpr ⟨hc, Or.inl hi⟩)⟩

/-- The common discarded columns have equal lengths. -/
theorem Covers.col_eq (h : Covers a b μ lam) (hle : μ ≤ lam) {j : ℕ} (hj : j < b) :
    μ.colLen j = lam.colLen j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen]
  exact ⟨fun hc => hle hc, fun hc => h (mem_filter.mpr ⟨hc, Or.inr hj⟩)⟩

/-- Filling the exterior of a covered interval gives a preimage for every
diagram between the two crops. -/
private theorem lift_between (hle : μ ≤ lam)
    (hl : crop a b μ ≤ ρ) (hu : ρ ≤ crop a b lam) :
    ∃ τ, μ ≤ τ ∧ τ ≤ lam ∧ crop a b τ = ρ := by
  let S := lam.cells.filter fun c => c.1 < a ∨ c.2 < b ∨ (c.1 - a, c.2 - b) ∈ ρ.cells
  have hs : IsLowerSet (S : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ ⟨x,y⟩ hxy hc
    obtain ⟨hx,hy⟩ := Prod.mk_le_mk.mp hxy
    obtain ⟨hm, ho⟩ := mem_filter.mp hc
    refine mem_filter.mpr ⟨lam.up_left_mem hx hy hm, ?_⟩
    rcases ho with hi | hj | hi
    · exact Or.inl (hx.trans_lt hi)
    · exact Or.inr (Or.inl (hy.trans_lt hj))
    · exact Or.inr (Or.inr (ρ.up_left_mem (Nat.sub_le_sub_right hx a)
        (Nat.sub_le_sub_right hy b) hi))
  let τ : YoungDiagram := ⟨S, hs⟩
  refine ⟨τ, ?_, fun _ hc => (mem_filter.mp hc).1, ?_⟩
  · rintro ⟨i,j⟩ hc
    refine mem_filter.mpr ⟨hle hc, ?_⟩
    by_cases hi : i < a
    · exact Or.inl hi
    by_cases hj : j < b
    · exact Or.inr (Or.inl hj)
    refine Or.inr (Or.inr (hl (mem_crop.mpr ?_)))
    change (a + (i - a), b + (j - b)) ∈ μ
    rwa [Nat.add_sub_of_le (le_of_not_gt hi), Nat.add_sub_of_le (le_of_not_gt hj)]
  · ext ⟨i,j⟩
    rw [mem_cells, mem_crop]
    change shift a b (i,j) ∈ S ↔ (i,j) ∈ ρ
    have hm : (i,j) ∈ ρ → shift a b (i,j) ∈ lam := fun hc => mem_crop.mp (hu hc)
    simp only [S, mem_filter, shift, mem_cells, Nat.add_sub_cancel_left,
      Nat.not_lt.mpr (Nat.le_add_right a i), Nat.not_lt.mpr (Nat.le_add_right b j),
      false_or]
    exact ⟨And.right, fun hc => ⟨hm hc, hc⟩⟩

/-- Two diagrams in a covered interval agree if their translated cells agree. -/
private theorem crop_inj (h : Covers a b μ lam) (hu : μ ≤ ρ) (hv : ρ ≤ lam)
    (hw : μ ≤ τ) (hx : τ ≤ lam) (he : crop a b ρ = crop a b τ) : ρ = τ := by
  apply YoungDiagram.ext
  rw [cells_split a b ρ, cells_split a b τ, (h.sub hu le_rfl).exterior_eq hv,
    (h.sub hw le_rfl).exterior_eq hx, he]

/-- Cropping common rows and columns preserves and reflects vertical strips
of a given size. Any row which grows has already reached the window. -/
private theorem strip_iff (h : Covers a b μ ρ) (hle : μ ≤ ρ) :
    ρ ∈ vStrips μ k ↔ crop a b ρ ∈ vStrips (crop a b μ) k := by
  have hs : ρ.size = μ.size + k ↔ (crop a b ρ).size = (crop a b μ).size + k := by
    rw [size_split a b ρ, size_split a b μ, h.exterior_eq hle]
    omega
  rw [SchurFacts.mem_vStrips_iff, SchurFacts.mem_vStrips_iff, hs, and_iff_right hle,
    and_iff_right (crop_mono a b hle)]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hg i
    rw [row_crop, row_crop]
    specialize hg (a + i)
    omega
  · intro hg i
    by_cases hi : i < a
    · rw [h.row_eq hle hi]
      omega
    by_cases hj : μ.rowLen i < b
    · by_contra! hn
      have hm : (i, μ.rowLen i) ∈ ρ := mem_iff_lt_rowLen.mpr (by omega)
      exact lt_irrefl _ (mem_iff_lt_rowLen.mp (h (mem_filter.mpr ⟨hm, Or.inr hj⟩)))
    specialize hg (i - a)
    rw [row_crop, row_crop, Nat.add_sub_of_le (le_of_not_gt hi)] at hg
    omega

/-! ## Vertical Pieri in the window -/

/-- The two hook parameters are unchanged at each retained position. -/
theorem hooks_shift (a b : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.arm (shift a b c) = (crop a b μ).arm c ∧
    μ.leg (shift a b c) = (crop a b μ).leg c := by
  simp only [arm, leg, shift, row_crop, col_crop, Nat.sub_sub, and_self]

/-- Either choice of Jack hook at a retained cell has its translated value. -/
theorem hook_shift (a b : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) (u : HookState) :
    jackHook jackAlpha u μ (shift a b c) = jackHook jackAlpha u (crop a b μ) c := by
  obtain ⟨ha, hl⟩ := hooks_shift a b μ c
  cases u <;> simp only [jackHook, jackUpper, jackLower, ha, hl]

/-- Translation also preserves the cell ratio, including its value off the diagram. -/
private theorem box_shift (a b : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) :
    jackBox jackAlpha μ (shift a b c) = jackBox jackAlpha (crop a b μ) c := by
  obtain ⟨ha, hl⟩ := hooks_shift a b μ c
  simp only [jackBox, mem_cells, mem_crop, jackUpper, jackLower, ha, hl]

/-- A retained cell contributes the same Pieri factor before and after translation.
Its row and column meet the skew shape exactly when the corresponding lengths grow. -/
private theorem cf_shift {c : ℕ × ℕ} (hc : c ∈ (crop a b ρ).cells) (μ : YoungDiagram) :
    cf μ ρ (shift a b c) = cf (crop a b μ) (crop a b ρ) c := by
  obtain ⟨i, j⟩ := c
  have hm : (a + i, b + j) ∈ ρ := mem_crop.mp hc
  have hr := mem_iff_lt_rowLen.mp hm
  have ht := mem_iff_lt_colLen.mp hm
  have he : shift a b (i, j) ∈ colNotRow μ ρ ↔
      (i, j) ∈ colNotRow (crop a b μ) (crop a b ρ) := by
    simp only [shift, mem_colNotRow, row_crop, col_crop]
    omega
  simp only [cf, he, box_shift]

/-- The Pieri product padded by factors of one over the full outer diagram. -/
private theorem pieri_cf (μ ρ : YoungDiagram) :
    jackVPieriCoeff jackAlpha μ ρ = ∏ c ∈ ρ.cells, cf μ ρ c := by
  unfold cf
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr
    (show colNotRow μ ρ ⊆ ρ.cells from filter_subset _ _)]
  rfl

/-- A discarded row contributes the lower-to-upper hook ratio. A discarded
column beyond those rows contributes one. -/
private def rowBox (a : ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) : K :=
  if c.1 < a then jackBox jackAlpha μ c else 1

/-- The product of cell ratios along the discarded rows. -/
private def rowRatio (a b : ℕ) (μ : YoungDiagram) : K :=
  ∏ c ∈ exterior a b μ, rowBox a μ c

/-- The common-row correction is nonzero at the formal parameter. -/
private theorem rowRatio_ne (a b : ℕ) (μ : YoungDiagram) : rowRatio a b μ ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun c _ => ?_
  unfold rowBox
  split
  · exact JackLimit.jackBox_ne_zero _ _
  · exact one_ne_zero

/-- At an exterior cell only a change of column height in a common row
can affect vertical Pieri. The correction is a quotient at the endpoints. -/
private theorem cf_out (h : Covers a b μ ρ) (hle : μ ≤ ρ) {c : ℕ × ℕ}
    (hc : c ∈ exterior a b ρ) : cf μ ρ c = rowBox a ρ c / rowBox a μ c := by
  obtain ⟨i,j⟩ := c
  have hμ : (i,j) ∈ μ := h hc
  have hm := mem_iff_lt_rowLen.mp hμ
  obtain ⟨ht, ho⟩ := mem_filter.mp hc
  have hr := mem_iff_lt_rowLen.mp (show (i,j) ∈ ρ from ht)
  by_cases hi : i < a
  · have he := h.row_eq hle hi
    by_cases hj : μ.colLen j < ρ.colLen j
    · have hx := (mem_colNotRow (σ := μ) (τ := ρ) i j).mpr ⟨hr, hj, by omega⟩
      simp only [cf, if_pos hx, rowBox, if_pos hi]
    · have hcol : μ.colLen j = ρ.colLen j := by
        apply le_antisymm _ (le_of_not_gt hj)
        by_contra! hn
        have hx : (ρ.colLen j, j) ∈ μ := mem_iff_lt_colLen.mpr hn
        exact lt_irrefl _ (mem_iff_lt_colLen.mp (hle hx))
      have hb : jackBox jackAlpha ρ (i,j) = jackBox jackAlpha μ (i,j) := by
        rw [jackBox_of_lt ρ hr, jackBox_of_lt μ hm, he, hcol]
      simp [cf, mem_colNotRow, hj, rowBox, hi, hb, div_self (JackLimit.jackBox_ne_zero _ _)]
  · have hj : j < b := Or.resolve_left ho hi
    simp [cf, mem_colNotRow, h.col_eq hle hj, rowBox, hi]

/-- The strip coefficient in the large diagram differs from the translated
one by the ratio of the two common-row corrections. -/
private theorem pieri_crop (h : Covers a b μ ρ) (hle : μ ≤ ρ) :
    jackVPieriCoeff jackAlpha μ ρ * rowRatio a b μ =
      jackVPieriCoeff jackAlpha (crop a b μ) (crop a b ρ) * rowRatio a b ρ := by
  have hout : ∏ c ∈ exterior a b ρ, cf μ ρ c = rowRatio a b ρ / rowRatio a b μ := by
    rw [rowRatio, rowRatio, h.exterior_eq hle, ← prod_div_distrib]
    exact prod_congr rfl fun _ hc => cf_out h hle hc
  have hin : ∏ c ∈ (crop a b ρ).cells, cf μ ρ (shift a b c) =
      ∏ c ∈ (crop a b ρ).cells, cf (crop a b μ) (crop a b ρ) c :=
    prod_congr rfl fun _ hc => cf_shift hc μ
  rw [pieri_cf, prod_split a b ρ, hout, hin, mul_comm (_ / _), mul_assoc,
    div_mul_cancel₀ _ (rowRatio_ne _ _ _), pieri_cf]

/-! ## Monic coefficients -/

open scoped Classical

/-- The coefficient of the monic output, obtained by dividing the monic
pairing by the squared norm of the output. -/
private def monic (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) : K :=
  jackForm jackAlpha (P μ * P ν) (P lam) * jackC jackAlpha lam / jackCU jackAlpha lam

/-- The upper-hook product never vanishes over the rational function field. -/
theorem upper_ne (μ : YoungDiagram) : jackCU jackAlpha μ ≠ 0 :=
  prod_ne_zero_iff.mpr fun c _ => jackUpper_alpha_ne_zero μ c

/-- Multiplication by the empty diagram gives the identity matrix. -/
private theorem monic_bot (hP : IsJackP jackAlpha P) (μ lam : YoungDiagram) :
    monic P μ ⊥ lam = if μ = lam then 1 else 0 := by
  have hbot : P ⊥ = 1 := by
    have he := eq_rect_one_of_rowLen_zero_le_one (μ := ⊥) (by rw [MacPieri.rowLen_bot]; decide)
    rw [he, SchurFacts.length_bot, macdonald1995_vi_sec_10_jack_p_one_column_eq_e hP, eFun_zero]
  rw [monic, hbot, mul_one]
  split
  · subst μ
    rw [jackForm_P_self hP, div_mul_cancel₀ _ (jackC_alpha_ne_zero _), div_self (upper_ne _)]
  · rename_i h
    rw [hP.orthogonal _ _ h, zero_mul, zero_div]

/-- Associativity lets us apply vertical Pieri to either input when computing
the monic coefficient of a fixed output. -/
private theorem transfer (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram) (hk : 1 ≤ k) :
    ∑ τ ∈ vStrips ν k, jackVPieriCoeff jackAlpha ν τ * monic P μ τ lam =
      ∑ ρ ∈ vStrips μ k, jackVPieriCoeff jackAlpha μ ρ * monic P ρ ν lam := by
  have he (x y : YoungDiagram) :
      ∑ z ∈ vStrips y k, jackVPieriCoeff jackAlpha y z * monic P x z lam =
      jackForm jackAlpha (P x * (P y * eFun k)) (P lam) * jackC jackAlpha lam /
        jackCU jackAlpha lam := by
    rw [knop_sahi1996_thm_6_3_jack_vertical_pieri_holds P hP y k hk, mul_sum]
    simp only [mul_smul_comm, monic, jackForm, diagForm_sum_smul_left, sum_mul,
      Finset.sum_div, mul_div_assoc, mul_assoc]
  rw [he, mul_left_comm, ← he]
  exact sum_congr rfl fun ρ _ => by rw [monic, monic, mul_comm (P ν)]

/-- An equality of families of coefficients follows from its empty case and
the equality of all vertical Pieri sums, using dominance for the other terms. -/
private theorem pieri_ext (S : YoungDiagram → Prop) (f g : YoungDiagram → YoungDiagram → K)
    (hb : ∀ μ, S μ → f μ ⊥ = g μ ⊥)
    (hs : ∀ ν k, 1 ≤ k → (∀ μ, S μ → f μ ν = g μ ν) → ∀ μ, S μ →
      ∑ τ ∈ vStrips ν k, jackVPieriCoeff jackAlpha ν τ * f μ τ =
      ∑ τ ∈ vStrips ν k, jackVPieriCoeff jackAlpha ν τ * g μ τ) :
    ∀ ν μ, S μ → f μ ν = g μ ν := by
  classical
  refine verticalPieri_induction (fun ν => ∀ μ, S μ → f μ ν = g μ ν) hb ?_
  intro σ k n hk hkn _ hn hbase hrest μ hm
  let I₀ := initSeg n k
  have h₀ : I₀ ∈ MacPieri.strips n k σ :=
    MacPieri.mem_strips.mpr ⟨card_initSeg hkn, MacPieri.anti_initSeg σ k⟩
  have he := hs σ k hk hbase μ hm
  rw [sum_vStrips_by_rows σ k n hn, sum_vStrips_by_rows σ k n hn,
    ← add_sum_erase _ _ h₀, ← add_sum_erase _ _ h₀] at he
  have hu : jackVPieriCoeff jackAlpha σ (PairForm.addStrip σ I₀) ≠ 0 :=
    prod_ne_zero_iff.mpr fun c _ =>
      div_ne_zero (JackLimit.jackBox_ne_zero _ c) (JackLimit.jackBox_ne_zero _ c)
  have hr : ∀ I ∈ (MacPieri.strips n k σ).erase I₀,
      jackVPieriCoeff jackAlpha σ (PairForm.addStrip σ I) * f μ (PairForm.addStrip σ I) =
      jackVPieriCoeff jackAlpha σ (PairForm.addStrip σ I) * g μ (PairForm.addStrip σ I) :=
    fun I hi => by rw [hrest I hi μ hm]
  rw [sum_congr rfl hr] at he
  exact mul_left_cancel₀ hu (add_right_cancel he)

/-- A nonzero coefficient requires the first input to be contained in the
output. Every vertical Pieri step enlarges that input. -/
private theorem monic_zero (hP : IsJackP jackAlpha P) (hn : ¬ μ ≤ lam) (ν : YoungDiagram) :
    monic P μ ν lam = 0 := by
  refine pieri_ext (fun ρ => ¬ ρ ≤ lam) (fun ρ τ => monic P ρ τ lam)
    (fun _ _ => 0) ?_ ?_ ν μ hn
  · intro ρ hρ
    rw [monic_bot hP, if_neg (fun he => hρ (le_of_eq he))]
  · intro σ k hk ih ρ hρ
    rw [transfer hP _ _ _ hk]
    simp only [mul_zero, sum_const_zero]
    refine sum_eq_zero fun τ hτ => ?_
    have hle := ((SchurFacts.mem_vStrips_iff _ _ _).mp hτ).2.1
    rw [ih τ (fun h => hρ (hle.trans h)), mul_zero]

/-- It suffices to keep the vertical strips contained in the output. -/
private theorem transfer_inside (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram)
    (hk : 1 ≤ k) (x : K) :
    ∑ τ ∈ vStrips ν k, jackVPieriCoeff jackAlpha ν τ * (monic P μ τ lam * x) =
      ∑ ρ ∈ (vStrips μ k).filter (fun ρ => ρ ≤ lam),
        jackVPieriCoeff jackAlpha μ ρ * monic P ρ ν lam * x := by
  simp only [← mul_assoc, ← sum_mul, transfer hP μ ν lam hk]
  congr 1
  symm
  refine sum_subset (filter_subset _ _) fun ρ hρ hn => ?_
  have h : ¬ ρ ≤ lam := fun he => hn (mem_filter.mpr ⟨hρ, he⟩)
  rw [monic_zero hP h, mul_zero]

/-- Along a chain of vertical strips the row corrections cancel at all
intermediate diagrams. Only the two endpoint products remain. -/
private theorem monic_crop (hP : IsJackP jackAlpha P) (h : Covers a b μ lam)
    (hle : μ ≤ lam) (ν : YoungDiagram) :
    monic P μ ν lam * rowRatio a b μ =
      monic P (crop a b μ) ν (crop a b lam) * rowRatio a b lam := by
  classical
  refine pieri_ext (fun ρ => ρ ≤ lam ∧ Covers a b ρ lam)
    (fun ρ τ => monic P ρ τ lam * rowRatio a b ρ)
    (fun ρ τ => monic P (crop a b ρ) τ (crop a b lam) * rowRatio a b lam)
    ?_ ?_ ν μ ⟨hle, h⟩
  · rintro ρ ⟨hr, hc⟩
    rw [monic_bot hP, monic_bot hP]
    by_cases he : ρ = lam
    · subst ρ
      simp
    · rw [if_neg he, if_neg (fun hx => he (hc.eq_of_crop_eq hr hx)), zero_mul, zero_mul]
  · rintro σ k hk ih δ ⟨hd, hc⟩
    rw [transfer_inside hP _ _ _ hk, transfer_inside hP _ _ _ hk]
    have sub {ρ : YoungDiagram} (hr : ρ ∈ (vStrips δ k).filter (fun ρ => ρ ≤ lam)) :
        δ ≤ ρ ∧ ρ ≤ lam :=
      ⟨((SchurFacts.mem_vStrips_iff _ _ _).mp (mem_filter.mp hr).1).2.1, (mem_filter.mp hr).2⟩
    refine sum_bij (fun ρ _ => crop a b ρ) ?_ ?_ ?_ ?_
    · intro ρ hr
      obtain ⟨hdρ, hρ⟩ := sub hr
      exact mem_filter.mpr ⟨(strip_iff (hc.sub le_rfl hρ) hdρ).mp (mem_filter.mp hr).1,
        crop_mono a b hρ⟩
    · intro ρ hr τ ht he
      exact crop_inj hc (sub hr).1 (sub hr).2 (sub ht).1 (sub ht).2 he
    · intro τ ht
      obtain ⟨hv, ht'⟩ := mem_filter.mp ht
      have hl := ((SchurFacts.mem_vStrips_iff _ _ _).mp hv).2.1
      obtain ⟨ρ, hdρ, hρ, he⟩ := lift_between hd hl ht'
      refine ⟨ρ, mem_filter.mpr ⟨?_, hρ⟩, he⟩
      rw [strip_iff (hc.sub le_rfl hρ) hdρ, he]
      exact hv
    · intro ρ hr
      obtain ⟨hdρ, hρ⟩ := sub hr
      have hi := ih ρ ⟨hρ, hc.sub hdρ le_rfl⟩
      have hp := pieri_crop (hc.sub le_rfl hρ) hdρ
      rw [mul_right_comm, hp, mul_right_comm, mul_assoc, hi, mul_assoc]

/-! ## Exterior hooks and locality -/

/-- In the discarded rows use upper hooks. In the remaining discarded columns
use lower hooks. In the common corner either choice cancels in the ratio. -/
def exteriorState (a : ℕ) (c : ℕ × ℕ) : HookState := if c.1 < a then .U else .L

/-- The exterior product on one side of the coefficient formula. -/
def exteriorProduct (a b : ℕ) (μ : YoungDiagram) : K :=
  ∏ c ∈ exterior a b μ, jackHook jackAlpha (exteriorState a c) μ c

/-- The exterior hook ratio of R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=10), Theorem 2.10,
equation (25), p. 10, for a window obtained by discarding initial rows and columns.
For a covered pair the two products are over the same positions. -/
def exteriorFactor (a b : ℕ) (μ lam : YoungDiagram) : K :=
  exteriorProduct a b μ / exteriorProduct a b lam

/-- The numerator and denominator exterior products are nonzero over `ℚ(α)`. -/
theorem exteriorProduct_ne (a b : ℕ) (μ : YoungDiagram) : exteriorProduct a b μ ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun c _ => ?_
  cases exteriorState a c
  · exact jackUpper_alpha_ne_zero _ _
  · exact jackLower_alpha_ne_zero _ _

/-- The row correction converts the exterior upper hooks to lower hooks.
Thus the lower-hook product splits into the correction, exterior and crop. -/
private theorem lower_split (a b : ℕ) (μ : YoungDiagram) :
    jackC jackAlpha μ = rowRatio a b μ * exteriorProduct a b μ * jackC jackAlpha (crop a b μ) := by
  rw [jackC, prod_split a b μ, rowRatio, exteriorProduct, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun c hc => ?_
    have hm := (mem_filter.mp hc).1
    unfold rowBox exteriorState
    split
    · rw [jackBox, if_pos hm]
      exact (div_mul_cancel₀ _ (jackUpper_alpha_ne_zero μ c)).symm
    · exact (one_mul _).symm
  · exact prod_congr rfl fun c _ => hook_shift a b μ c .L

/-- The squared norm of any integral Jack function is nonzero since both
hooks at every cell are nonzero. -/
theorem norm_ne (μ : YoungDiagram) : jackNorm jackAlpha μ ≠ 0 :=
  prod_ne_zero_iff.mpr fun c _ =>
    mul_ne_zero (jackUpper_alpha_ne_zero μ c) (jackLower_alpha_ne_zero μ c)

/-- Conversion from the coefficient of the monic product to the coefficient
of the integral Jack product. -/
private theorem coefficient_monic (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) :
    jackPair jackAlpha P μ ν lam / jackNorm jackAlpha lam =
      monic P μ ν lam * jackC jackAlpha μ * jackC jackAlpha ν / jackC jackAlpha lam := by
  have hn : jackNorm jackAlpha lam = jackCU jackAlpha lam * jackC jackAlpha lam :=
    prod_mul_distrib
  rw [hn]
  simp only [jackPair, jackJ, monic, jackForm]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, diagForm_smul_right,
    diagForm_comm, diagForm_smul_right, diagForm_comm]
  field_simp [jackC_alpha_ne_zero, upper_ne]

/-- Locality for a rectangular window obtained by deleting the first `a` rows
and `b` columns, assuming `μ ≤ lam` and no skew cell is deleted. For every
second input, the integral Jack coefficient equals the exterior hook ratio
times the coefficient in the translated window.

This is the indicated case of R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=10), Theorem 2.10,
equation (25), pp. 10–11. Here the cancellation is proved by vertical Pieri
induction instead of applying a skew Jack translation formula. -/
theorem coefficient_crop (hP : IsJackP jackAlpha P) (hle : μ ≤ lam)
    (h : Covers a b μ lam) (ν : YoungDiagram) :
    jackPair jackAlpha P μ ν lam / jackNorm jackAlpha lam = exteriorFactor a b μ lam *
      (jackPair jackAlpha P (crop a b μ) ν (crop a b lam) / jackNorm jackAlpha (crop a b lam)) := by
  have hm := (eq_div_iff (rowRatio_ne a b μ)).mpr (monic_crop hP h hle ν)
  rw [coefficient_monic, coefficient_monic, hm, lower_split a b μ, lower_split a b lam,
    exteriorFactor]
  field_simp [rowRatio_ne, exteriorProduct_ne, jackC_alpha_ne_zero]

end SymFun.JackWindow
