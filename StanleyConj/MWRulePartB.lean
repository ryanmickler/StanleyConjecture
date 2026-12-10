import StanleyConj.MWRulePartA

/-!
# Part B of the rule of Matveev–Wei

Part B of the rule of `StanleyConj/MWRule.lean` (`PartBLam`, `PartBMu`, `PartBNu`) names cells of
`λ` and of `ν`, which are in state U, and cells of `μ`, which it puts back in state L. This file
shows that the product of `hL / hU` over the cells of `λ` named by Part B and the cells of `μ`
put back by Part B, divided by the product over the cells of `ν` named by Part B, is the factor
`ψ` of Matveev–Wei, written as `psiBlocks b`, the product over the blocks defined in
`MWRule.lean`. It also shows that the numbers of these cells add up as the weight requires.
Rows and columns are numbered from `0`. Below, `m r` is `μ.rowLen r`, `l r` is `lam.rowLen r`,
`Y.N j k` is the number of columns of `Y` that contain `k` and not `j`, `Y.chi j` is the number of
columns that contain `j`, and `len L` is the number `(Y.block L).length` of columns with `L`
entries.

**Sources.**
* `matveev_wei_notes.md` (`stanley/hidden_structure_2/`, notes of 5 December 2026), §10.4,
  Step 5. Ours. Below, "note §n" means `matveev_wei_notes.md` §n.
* `mw_rule.tex` (version of 5 December 2026), Lemma 3.4 and the proof of Theorem 2.11. Ours.
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Proposition 1.6 and Section 3 (the value of `ψ` on
  a block, used in note §10.4, Step 5).

* (B0) `MWTab.count_block_le_N`: if `k ∈ S` and `j ∉ S`, the number of columns equal to `S` in
  the block of length `L` is at most `N j k`.
* (B1) `MWTab.nodup_bigClasses`, `MWTab.mem_block_of_mem_bigClasses`,
  `MWTab.card_sdiff_bigClasses`, `MWTab.card_sdiff_classPairs`: the classes of a block with more
  than `a` columns are pairwise different columns of the block, and any two of them differ in
  one entry.
* (B2) `MWTab.length_classPairs`, `MWTab.card_entries`: there are `s - 1` pairs of consecutive
  classes and `s - 1` entries `p ∈ S \ R`, where `s` is the length of `bigClasses L a`.
* (B3) `MWTab.length_eq_of_mem_sdiff`: an entry `p ∈ S \ R` of a pair of consecutive classes
  determines the length `L` of the block.
* (B4) `MWTab.sum_length_bigClasses`: `Σ_{a < len L} (length of bigClasses L a) = len L`.
* `MWTab.BI`, `MWTab.NI`, `MWTab.BlamI`, `MWTab.BmuI`: the index sets of Part B, as filters of
  products of ranges. `MWTab.prod_BI`, `MWTab.prod_NI` (and `MWTab.sum_BI`, `MWTab.sum_NI`):
  products over them as products over the blocks.
* (B5) `MWTab.cell_of_BlamI`, (B6) `MWTab.lt_N_of_BmuI`, `MWTab.cell_of_BmuI`, (B7)
  `MWTab.one_le_of_bigClasses_eq_nil`, `MWTab.rowLen_pred_eq`, `MWTab.cell_of_NI`: the cells named
  by Part B, with arm `a` and leg `0`.
* `MWTab.prod_BlamI`, `MWTab.prod_BmuI`, `MWTab.prod_NI_cells` and the three `card_…` lemmas: the
  bijections `(L, a, p) ↦ (p, l p - 1 - a)`, `(L, a, p) ↦ (p, m p - 1 - a)` and
  `(L, a) ↦ (L - 1, ν_{L-1} - 1 - a)` onto the cells of Part B.
* The statements used in `MWRuleSpec.lean`: (i) `MWTab.partB_prod_div_eq_psiBlocks`,
  (ii) `MWTab.card_partBLam_add_card_partBMu`, (iii) `MWTab.mem_cells_partAMu_of_partBMu`,
  (iv) `MWTab.leg_eq_zero_of_partBLam`.
-/

open YoungDiagram

namespace MWTab

variable (Y : MWTab)

/-! ## Lists: blocks and classes -/

/-- The block of length `L` has at most as many columns as the tableau. -/
theorem length_block_le (L : ℕ) : (Y.block L).length ≤ Y.cols.length :=
  List.length_filter_le _ _

/-- A column of the block of length `L` is a column with `L` entries. -/
theorem mem_cols_of_mem_block {L : ℕ} {S : Finset ℕ} (h : S ∈ Y.block L) :
    S ∈ Y.cols ∧ S.card = L := by
  unfold block at h
  simpa using h

/-- **(B0)** If `k ∈ S` and `j ∉ S`, the number of columns equal to `S` in the block of length
`L` is at most `N j k`: every such column contains `k` and not `j`. -/
theorem count_block_le_N (L : ℕ) {S : Finset ℕ} {j k : ℕ} (hk : k ∈ S) (hj : j ∉ S) :
    (Y.block L).count S ≤ Y.N j k := by
  unfold block N
  rw [List.count_eq_countP, List.countP_filter, List.countP_eq_length_filter]
  refine (List.monotone_filter_right Y.cols fun C h => ?_).length_le
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  obtain ⟨rfl, -⟩ := h
  exact ⟨hk, hj⟩

/-- **(B1)** `bigClasses L a` has no duplicates. -/
theorem nodup_bigClasses (L a : ℕ) : (Y.bigClasses L a).Nodup :=
  (List.nodup_dedup _).filter _

/-- **(B1)** A member of `bigClasses L a` is a column of the block of length `L`. -/
theorem mem_block_of_mem_bigClasses {L a : ℕ} {S : Finset ℕ} (h : S ∈ Y.bigClasses L a) :
    S ∈ Y.block L :=
  List.mem_dedup.1 (List.mem_filter.1 h).1

/-- A member `S` of `bigClasses L a` has more than `a` columns in the block of length `L`. -/
theorem lt_count_of_mem_bigClasses {L a : ℕ} {S : Finset ℕ} (h : S ∈ Y.bigClasses L a) :
    a < (Y.block L).count S := by
  have := (List.mem_filter.1 h).2
  simpa using this

/-- **(B1)** Under the column condition, two different members `A`, `B` of `bigClasses L a`
satisfy `#(A \ B) = 1`: they are columns with the same number of entries. -/
theorem card_sdiff_bigClasses (hC : Y.ColCond) {L a : ℕ} {A B : Finset ℕ}
    (hA : A ∈ Y.bigClasses L a) (hB : B ∈ Y.bigClasses L a) (hAB : A ≠ B) : (A \ B).card = 1 := by
  obtain ⟨hAc, hAL⟩ := Y.mem_cols_of_mem_block (Y.mem_block_of_mem_bigClasses hA)
  obtain ⟨hBc, hBL⟩ := Y.mem_cols_of_mem_block (Y.mem_block_of_mem_bigClasses hB)
  rcases hC A hAc B hBc with h | h | ⟨-, h⟩
  · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)) hAB
  · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)).symm hAB
  · exact h

/-- The two members of a pair of consecutive classes are classes. -/
theorem mem_bigClasses_of_mem_classPairs {L a : ℕ} {SR : Finset ℕ × Finset ℕ}
    (h : SR ∈ Y.classPairs L a) : SR.1 ∈ Y.bigClasses L a ∧ SR.2 ∈ Y.bigClasses L a := by
  obtain ⟨S, R⟩ := SR
  have := List.of_mem_zip h
  exact ⟨this.1, List.mem_of_mem_tail this.2⟩

/-- The two members of a pair of consecutive classes are columns of the block of length `L`. -/
theorem mem_block_of_mem_classPairs {L a : ℕ} {SR : Finset ℕ × Finset ℕ}
    (h : SR ∈ Y.classPairs L a) : SR.1 ∈ Y.block L ∧ SR.2 ∈ Y.block L :=
  ⟨Y.mem_block_of_mem_bigClasses (Y.mem_bigClasses_of_mem_classPairs h).1,
    Y.mem_block_of_mem_bigClasses (Y.mem_bigClasses_of_mem_classPairs h).2⟩

/-- The two members of a pair of consecutive classes are different. -/
theorem fst_ne_snd_of_mem_classPairs {L a : ℕ} {SR : Finset ℕ × Finset ℕ}
    (h : SR ∈ Y.classPairs L a) : SR.1 ≠ SR.2 := by
  unfold classPairs at h
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 h
  have hl : n + 1 < (Y.bigClasses L a).length := by simp at hn; omega
  simp only [List.getElem_zip, List.getElem_tail]
  intro he
  have := (Y.nodup_bigClasses L a).getElem_inj_iff.1 he
  omega

/-- **(B1)** Under the column condition, a pair `(S, R)` of consecutive classes has
`#(S \ R) = 1`. -/
theorem card_sdiff_classPairs (hC : Y.ColCond) {L a : ℕ} {SR : Finset ℕ × Finset ℕ}
    (h : SR ∈ Y.classPairs L a) : (SR.1 \ SR.2).card = 1 :=
  Y.card_sdiff_bigClasses hC (Y.mem_bigClasses_of_mem_classPairs h).1
    (Y.mem_bigClasses_of_mem_classPairs h).2 (Y.fst_ne_snd_of_mem_classPairs h)

/-- **(B2)** There are `s - 1` pairs of consecutive classes, where `s` is the length of
`bigClasses L a` (truncated subtraction). -/
theorem length_classPairs (L a : ℕ) :
    (Y.classPairs L a).length = (Y.bigClasses L a).length - 1 := by
  simp only [classPairs, List.length_zip, List.length_tail]
  omega

lemma map_fst_zip_sublist {α β : Type*} (l₁ : List α) (l₂ : List β) :
    List.Sublist ((l₁.zip l₂).map Prod.fst) l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simpa using (ih l₂).cons₂ a

/-- The pairs of consecutive classes are pairwise different. -/
theorem nodup_classPairs (L a : ℕ) : (Y.classPairs L a).Nodup :=
  List.Nodup.of_map Prod.fst (List.Nodup.sublist (map_fst_zip_sublist _ _)
    (Y.nodup_bigClasses L a))

/-- The entry of `S` that is not in `R`, for a pair `(S, R)` with `#(S \ R) = 1`. -/
def classEntry (SR : Finset ℕ × Finset ℕ) : ℕ := (SR.1 \ SR.2).sup id

lemma classEntry_spec {SR : Finset ℕ × Finset ℕ} (h : (SR.1 \ SR.2).card = 1) {p : ℕ} :
    p ∈ SR.1 \ SR.2 ↔ classEntry SR = p := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h
  rw [classEntry, hq, Finset.sup_singleton, Finset.mem_singleton, id, eq_comm]

/-- The entries `p < rows` with `p ∈ S \ R` for a pair `(S, R)` of consecutive classes in
`bigClasses L a`. -/
def entries (L a : ℕ) : Finset ℕ :=
  (Finset.range Y.rows).filter fun p => ∃ SR ∈ Y.classPairs L a, p ∈ SR.1 \ SR.2

/-- **(B2)** Under the column condition, there are `s - 1` entries `p ∈ S \ R` for the pairs
`(S, R)` of consecutive classes, where `s` is the length of `bigClasses L a`. The map
`(S, R) ↦ p` is injective by (D) `classPair_eq_of_mem_sdiff`. -/
theorem card_entries (hC : Y.ColCond) (L a : ℕ) :
    (Y.entries L a).card = (Y.bigClasses L a).length - 1 := by
  rw [← Y.length_classPairs, ← List.toFinset_card_of_nodup (Y.nodup_classPairs L a)]
  symm
  refine Finset.card_nbij classEntry ?_ ?_ ?_
  · intro SR hSR
    rw [Finset.mem_coe, List.mem_toFinset] at hSR
    have hp := (classEntry_spec (Y.card_sdiff_classPairs hC hSR)).2 rfl
    rw [Finset.mem_coe, entries, Finset.mem_filter, Finset.mem_range]
    exact ⟨Y.lt_rows_of_mem (Y.mem_cols_of_mem_block (Y.mem_block_of_mem_classPairs hSR).1).1
      (Finset.mem_sdiff.1 hp).1, SR, hSR, hp⟩
  · intro SR hSR SR' hSR' he
    rw [Finset.mem_coe, List.mem_toFinset] at hSR hSR'
    have hp := (classEntry_spec (Y.card_sdiff_classPairs hC hSR)).2 rfl
    have hp' := (classEntry_spec (Y.card_sdiff_classPairs hC hSR')).2 he.symm
    exact classPair_eq_of_mem_sdiff _ (Y.nodup_bigClasses L a)
      (fun A hA B hB hAB => Y.card_sdiff_bigClasses hC hA hB hAB) hSR hSR' hp hp'
  · intro p hp
    rw [Finset.mem_coe, entries, Finset.mem_filter] at hp
    obtain ⟨-, SR, hSR, hpS⟩ := hp
    exact ⟨SR, Finset.mem_coe.2 (List.mem_toFinset.2 hSR),
      (classEntry_spec (Y.card_sdiff_classPairs hC hSR)).1 hpS⟩

/-- Under the column condition, a column with fewer entries than another column is a subset of
it. -/
theorem subset_of_card_lt (hC : Y.ColCond) {C D : Finset ℕ} (hCm : C ∈ Y.cols) (hDm : D ∈ Y.cols)
    (h : C.card < D.card) : C ⊆ D := by
  rcases hC C hCm D hDm with h1 | h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (Finset.card_le_card h1) (by omega)
  · omega

/-- **(B3) Two blocks.** Under the column condition, if `p ∈ S \ R` for a pair `(S, R)` of
consecutive classes of the block of length `L` and `p ∈ S' \ R'` for a pair `(S', R')` of the
block of length `L'`, then `L = L'`. -/
theorem length_eq_of_mem_sdiff (hC : Y.ColCond) {L a L' a' p : ℕ}
    {SR SR' : Finset ℕ × Finset ℕ} (hSR : SR ∈ Y.classPairs L a) (hp : p ∈ SR.1 \ SR.2)
    (hSR' : SR' ∈ Y.classPairs L' a') (hp' : p ∈ SR'.1 \ SR'.2) : L = L' := by
  obtain ⟨h1, h2⟩ := Y.mem_block_of_mem_classPairs hSR
  obtain ⟨h1', h2'⟩ := Y.mem_block_of_mem_classPairs hSR'
  obtain ⟨c1, e1⟩ := Y.mem_cols_of_mem_block h1
  obtain ⟨c2, e2⟩ := Y.mem_cols_of_mem_block h2
  obtain ⟨c1', e1'⟩ := Y.mem_cols_of_mem_block h1'
  obtain ⟨c2', e2'⟩ := Y.mem_cols_of_mem_block h2'
  rw [Finset.mem_sdiff] at hp hp'
  rcases lt_trichotomy L L' with h | h | h
  · exact absurd (Y.subset_of_card_lt hC c1 c2' (by omega) hp.1) hp'.2
  · exact h
  · exact absurd (Y.subset_of_card_lt hC c1' c2 (by omega) hp'.1) hp.2

/-- **(B4)** `Σ_{a < len L} (length of bigClasses L a) = len L`: both sides count the pairs
`(S, a)` with `S` a class of the block and `a` less than its number of columns. -/
theorem sum_length_bigClasses (L : ℕ) :
    ∑ a ∈ Finset.range (Y.block L).length, (Y.bigClasses L a).length = (Y.block L).length := by
  simp only [bigClasses]
  rw [sum_length_filter (Y.block L).dedup (Finset.range (Y.block L).length)
    (fun a S => decide (a < (Y.block L).count S))]
  conv_rhs => rw [← List.sum_map_count_dedup_eq_length (Y.block L)]
  congr 1
  apply List.map_congr_left
  intro S _
  have hle : (Y.block L).count S ≤ (Y.block L).length := List.count_le_length
  have e : ((Finset.range (Y.block L).length).filter fun a =>
      decide (a < (Y.block L).count S) = true) = Finset.range ((Y.block L).count S) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    omega
  rw [e, Finset.card_range]

/-! ## Index sets -/

/-- The triples `(L, a, p)` of Part B: `L` is a column length that occurs, `a < len L`, and
`p ∈ S \ R` for a pair `(S, R)` of consecutive classes in `bigClasses L a`. As a filter of
`lengths ×ˢ range (number of columns) ×ˢ range rows`. -/
def BI : Finset (ℕ × ℕ × ℕ) :=
  (Y.lengths ×ˢ Finset.range Y.cols.length ×ˢ Finset.range Y.rows).filter fun τ =>
    τ.2.1 < (Y.block τ.1).length ∧ ∃ SR ∈ Y.classPairs τ.1 τ.2.1, τ.2.2 ∈ SR.1 \ SR.2

/-- The pairs `(L, a)` with `L` a column length that occurs, `a < len L`, and no class of the
block of length `L` with more than `a` columns. -/
def NI : Finset (ℕ × ℕ) :=
  (Y.lengths ×ˢ Finset.range Y.cols.length).filter fun τ =>
    τ.2 < (Y.block τ.1).length ∧ Y.bigClasses τ.1 τ.2 = []

/-- The triples `(L, a, p)` of `BI` with `a < l p - l (p+1)`. -/
def BlamI (lam : YoungDiagram) : Finset (ℕ × ℕ × ℕ) :=
  Y.BI.filter fun τ => (τ.2.1 : ℤ) < (lam.rowLen τ.2.2 : ℤ) - lam.rowLen (τ.2.2 + 1)

/-- The triples `(L, a, p)` of `BI` with `l p - l (p+1) ≤ a`. -/
def BmuI (lam : YoungDiagram) : Finset (ℕ × ℕ × ℕ) :=
  Y.BI.filter fun τ => ¬ ((τ.2.1 : ℤ) < (lam.rowLen τ.2.2 : ℤ) - lam.rowLen (τ.2.2 + 1))

variable {Y}

/-- Membership in `BI` is the conjunction of its conditions. -/
theorem mem_BI {L a p : ℕ} :
    (L, a, p) ∈ Y.BI ↔ L ∈ Y.lengths ∧ a < (Y.block L).length ∧
      ∃ SR ∈ Y.classPairs L a, p ∈ SR.1 \ SR.2 := by
  simp only [BI, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hL, -, -⟩, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, ha, SR, hSR, hp⟩
    refine ⟨⟨hL, lt_of_lt_of_le ha (Y.length_block_le L), ?_⟩, ha, SR, hSR, hp⟩
    exact Y.lt_rows_of_mem (Y.mem_cols_of_mem_block (Y.mem_block_of_mem_classPairs hSR).1).1
      (Finset.mem_sdiff.1 hp).1

/-- Membership in `NI` is the conjunction of its conditions. -/
theorem mem_NI {L a : ℕ} :
    (L, a) ∈ Y.NI ↔ L ∈ Y.lengths ∧ a < (Y.block L).length ∧ Y.bigClasses L a = [] := by
  simp only [NI, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hL, -⟩, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, ha, h⟩
    exact ⟨⟨hL, lt_of_lt_of_le ha (Y.length_block_le L)⟩, ha, h⟩

variable {lam : YoungDiagram} in
/-- `(L, a, p) ∈ BlamI` if and only if `(L, a, p) ∈ BI` and `a < l p - l (p+1)`. -/
theorem mem_BlamI {L a p : ℕ} :
    (L, a, p) ∈ Y.BlamI lam ↔ (L, a, p) ∈ Y.BI ∧
      (a : ℤ) < (lam.rowLen p : ℤ) - lam.rowLen (p + 1) :=
  Finset.mem_filter

variable {lam : YoungDiagram} in
/-- `(L, a, p) ∈ BmuI` if and only if `(L, a, p) ∈ BI` and `l p - l (p+1) ≤ a`. -/
theorem mem_BmuI {L a p : ℕ} :
    (L, a, p) ∈ Y.BmuI lam ↔ (L, a, p) ∈ Y.BI ∧
      ¬ ((a : ℤ) < (lam.rowLen p : ℤ) - lam.rowLen (p + 1)) :=
  Finset.mem_filter

variable (Y)

/-- A product over `BI` of a function of `a` is the product over the blocks and `a < len L` of
that function to the power `s - 1`, where `s` is the length of `bigClasses L a` (truncated
subtraction), by (B2). -/
@[to_additive /-- A sum over `BI` of a function of `a` is the sum over the blocks and `a < len L`
of `s - 1` times that function, where `s` is the length of `bigClasses L a`. -/]
theorem prod_BI {M : Type*} [CommMonoid M] (hC : Y.ColCond) (f : ℕ → M) :
    ∏ τ ∈ Y.BI, f τ.2.1 =
      ∏ L ∈ Y.lengths, ∏ a ∈ Finset.range (Y.block L).length,
        f a ^ ((Y.bigClasses L a).length - 1) := by
  rw [BI, Finset.prod_filter]
  simp only [Finset.prod_product]
  refine Finset.prod_congr rfl fun L _ => ?_
  rw [← Finset.prod_subset (Finset.range_subset_range.2 (Y.length_block_le L))]
  · refine Finset.prod_congr rfl fun a ha => ?_
    rw [← Y.card_entries hC L a, ← Finset.prod_const, entries, Finset.prod_filter]
    exact Finset.prod_congr rfl fun p _ =>
      if_congr (and_iff_right (Finset.mem_range.1 ha)) rfl rfl
  · intro a _ ha
    exact Finset.prod_eq_one fun p _ => if_neg fun h => ha (Finset.mem_range.2 h.1)

/-- A product over `NI` of a function of `a` is the product over the blocks and `a < len L` of
that function when `bigClasses L a` is empty and `1` otherwise. -/
@[to_additive /-- A sum over `NI` of a function of `a` is the sum over the blocks and `a < len L`
of that function when `bigClasses L a` is empty and `0` otherwise. -/]
theorem prod_NI {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ τ ∈ Y.NI, f τ.2 =
      ∏ L ∈ Y.lengths, ∏ a ∈ Finset.range (Y.block L).length,
        if Y.bigClasses L a = [] then f a else 1 := by
  rw [NI, Finset.prod_filter, Finset.prod_product]
  refine Finset.prod_congr rfl fun L _ => ?_
  rw [← Finset.prod_subset (Finset.range_subset_range.2 (Y.length_block_le L))]
  · exact Finset.prod_congr rfl fun a ha =>
      if_congr (and_iff_right (Finset.mem_range.1 ha)) rfl rfl
  · intro a _ ha
    exact if_neg fun h => ha (Finset.mem_range.2 h.1)

/-! ## The cells of Part B -/

/-- A cell `(p, σ_p - 1 - a)` with `σ_{p+1} ≤ σ_p - 1 - a` is a cell of `σ` with arm `a` and
leg `0`. -/
theorem cell_facts (σ : YoungDiagram) {p a : ℕ} (h : a + σ.rowLen (p + 1) < σ.rowLen p) :
    (p, σ.rowLen p - 1 - a) ∈ σ.cells ∧ σ.arm (p, σ.rowLen p - 1 - a) = a ∧
      σ.leg (p, σ.rowLen p - 1 - a) = 0 := by
  have h1 : (p, σ.rowLen p - 1 - a) ∈ σ := mem_iff_lt_rowLen.2 (by omega)
  have h2 : p < σ.colLen (σ.rowLen p - 1 - a) := mem_iff_lt_colLen.1 h1
  have h3 : ¬ p + 1 < σ.colLen (σ.rowLen p - 1 - a) := fun h' => by
    have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h')
    omega
  refine ⟨(mem_cells _).2 h1, ?_, ?_⟩
  · show σ.rowLen p - (σ.rowLen p - 1 - a) - 1 = a
    omega
  · show σ.colLen (σ.rowLen p - 1 - a) - p - 1 = 0
    omega

variable {Y}

/-- **(B5)** For `(L, a, p) ∈ BlamI`, `(p, l p - 1 - a)` is a cell of `λ` with arm `a` and leg
`0`, since `l (p+1) ≤ l p - 1 - a < l p`. No hypothesis is needed. -/
theorem cell_of_BlamI {lam : YoungDiagram} {L a p : ℕ} (h : (L, a, p) ∈ Y.BlamI lam) :
    (p, lam.rowLen p - 1 - a) ∈ lam.cells ∧ lam.arm (p, lam.rowLen p - 1 - a) = a ∧
      lam.leg (p, lam.rowLen p - 1 - a) = 0 := by
  rw [mem_BlamI] at h
  exact cell_facts lam (by have := h.2; omega)

/-- **(B6)** Let `(S, R)` be a pair of consecutive classes in `bigClasses L a`, `p ∈ S \ R`,
and `l p - l (p+1) ≤ a`. Under the column condition, `λ_j = μ_j + chi j` and the row gaps,
`a < N p (p+1)`. -/
theorem lt_N_of_BmuI (hC : Y.ColCond) {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {L a p : ℕ}
    {SR : Finset ℕ × Finset ℕ} (hSR : SR ∈ Y.classPairs L a) (hp : p ∈ SR.1 \ SR.2)
    (hle : ¬ ((a : ℤ) < (lam.rowLen p : ℤ) - lam.rowLen (p + 1))) : a < Y.N p (p + 1) := by
  obtain ⟨hS, hR⟩ := Y.mem_bigClasses_of_mem_classPairs hSR
  have hSa := Y.lt_count_of_mem_bigClasses hS
  have hRa := Y.lt_count_of_mem_bigClasses hR
  rw [Finset.mem_sdiff] at hp
  by_cases h1 : p + 1 ∈ SR.1
  · have h2 : p + 1 ∈ SR.2 := by
      by_contra h2
      have := eq_of_mem_sdiff (Y.card_sdiff_classPairs hC hSR) h1 h2 hp.1 hp.2
      omega
    have := Y.count_block_le_N L h2 hp.2
    omega
  · exfalso
    have := Y.count_block_le_N L hp.1 h1
    have := Y.rowLen_succ_add_N_le μ lam hlam hgap p
    omega

/-- **(B6), cells.** For `(L, a, p) ∈ BmuI`, under the column condition, `λ_j = μ_j + chi j` and
the row gaps: `a < N p (p+1)`, `a < m p`, and `(p, m p - 1 - a)` is a cell of `μ` with arm `a`
and leg `0`. -/
theorem cell_of_BmuI (hC : Y.ColCond) {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {L a p : ℕ}
    (h : (L, a, p) ∈ Y.BmuI lam) :
    a < Y.N p (p + 1) ∧ a < μ.rowLen p ∧
      (p, μ.rowLen p - 1 - a) ∈ μ.cells ∧ μ.arm (p, μ.rowLen p - 1 - a) = a ∧
      μ.leg (p, μ.rowLen p - 1 - a) = 0 := by
  rw [mem_BmuI, mem_BI] at h
  obtain ⟨⟨-, -, SR, hSR, hp⟩, hle⟩ := h
  have h1 := lt_N_of_BmuI hC hlam hgap hSR hp hle
  have h2 := hgap p
  exact ⟨h1, by omega, cell_facts μ (by omega)⟩

/-- **(B7)** If `a < len L` and no class of the block of length `L` has more than `a` columns,
then `1 ≤ L`. The block of length `0` consists of empty columns, so it has the single class
`∅`, with `len 0` columns. -/
theorem one_le_of_bigClasses_eq_nil {L a : ℕ} (ha : a < (Y.block L).length)
    (h : Y.bigClasses L a = []) : 1 ≤ L := by
  by_contra h0
  obtain rfl : L = 0 := by omega
  obtain ⟨S, hS⟩ := List.exists_mem_of_length_pos (by omega : 0 < (Y.block 0).length)
  have hall : ∀ C ∈ Y.block 0, S = C := by
    intro C hC
    have e1 := (Y.mem_cols_of_mem_block hS).2
    have e2 := (Y.mem_cols_of_mem_block hC).2
    rw [Finset.card_eq_zero] at e1 e2
    rw [e1, e2]
  have hcount : (Y.block 0).count S = (Y.block 0).length := List.count_eq_length.2 hall
  have hmem : S ∈ Y.bigClasses 0 a :=
    List.mem_filter.2 ⟨List.mem_dedup.2 hS, decide_eq_true (by omega)⟩
  rw [h] at hmem
  exact List.not_mem_nil hmem

/-- **(B7)** From `ν_r = #{columns with more than r entries}`: for `1 ≤ L`,
`ν_{L-1} = len L + ν_L`. -/
theorem rowLen_pred_eq {ν : YoungDiagram}
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) {L : ℕ} (hL : 1 ≤ L) :
    ν.rowLen (L - 1) = (Y.block L).length + ν.rowLen L := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel, hnu, hnu, block]
  have := length_filter_add_eq Y.cols (fun C => decide (L < C.card)) (fun _ => false)
    (fun C => decide (C.card = L + 1)) (fun C => decide (L + 1 < C.card)) (fun C _ => by
      simp only [decide_eq_true_eq, Bool.false_eq_true, if_false]
      split_ifs <;> omega)
  rw [List.filter_false, List.length_nil, add_zero] at this
  exact this

/-- **(B7), cells.** For `(L, a) ∈ NI`, from `ν_r = #{columns with more than r entries}`:
`1 ≤ L`, and `(L - 1, ν_{L-1} - 1 - a)` is a cell of `ν` with arm `a` and leg `0`. -/
theorem cell_of_NI {ν : YoungDiagram}
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) {L a : ℕ}
    (h : (L, a) ∈ Y.NI) :
    1 ≤ L ∧ a < ν.rowLen (L - 1) ∧
      (L - 1, ν.rowLen (L - 1) - 1 - a) ∈ ν.cells ∧ ν.arm (L - 1, ν.rowLen (L - 1) - 1 - a) = a ∧
      ν.leg (L - 1, ν.rowLen (L - 1) - 1 - a) = 0 := by
  rw [mem_NI] at h
  obtain ⟨-, ha, hnil⟩ := h
  have hL := one_le_of_bigClasses_eq_nil ha hnil
  have e := rowLen_pred_eq hnu hL
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [Nat.add_sub_cancel] at e ⊢
  exact ⟨hL, by omega, cell_facts ν (by omega)⟩

/-! ## The three bijections -/

section Bijections

variable {μ ν lam : YoungDiagram}

lemma cellBlam_mem {τ : ℕ × ℕ × ℕ} (h : τ ∈ Y.BlamI lam) :
    (τ.2.2, lam.rowLen τ.2.2 - 1 - τ.2.1) ∈ lam.cells.filter (Y.PartBLam lam) := by
  obtain ⟨L, a, p⟩ := τ
  have hc := (cell_of_BlamI h).1
  rw [mem_BlamI, mem_BI] at h
  obtain ⟨⟨hL, ha, SR, hSR, hp⟩, hlt⟩ := h
  exact Finset.mem_filter.2 ⟨hc, L, hL, a, Finset.mem_range.2 ha, SR, hSR, p, hp, hlt, rfl⟩

lemma cellBlam_injOn (hC : Y.ColCond) :
    Set.InjOn (fun τ : ℕ × ℕ × ℕ => (τ.2.2, lam.rowLen τ.2.2 - 1 - τ.2.1))
      (Y.BlamI lam : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨L, a, p⟩ h ⟨L', a', p'⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [Finset.mem_coe, mem_BlamI, mem_BI] at h h'
  obtain ⟨⟨-, -, SR, hSR, hp⟩, hlt⟩ := h
  obtain ⟨⟨-, -, SR', hSR', hp'⟩, hlt'⟩ := h'
  obtain rfl : a = a' := by omega
  rw [Y.length_eq_of_mem_sdiff hC hSR hp hSR' hp']

lemma cellBlam_surjOn :
    Set.SurjOn (fun τ : ℕ × ℕ × ℕ => (τ.2.2, lam.rowLen τ.2.2 - 1 - τ.2.1))
      (Y.BlamI lam : Set (ℕ × ℕ × ℕ)) (lam.cells.filter (Y.PartBLam lam) : Set (ℕ × ℕ)) := by
  intro c hc
  rw [Finset.mem_coe, Finset.mem_filter] at hc
  obtain ⟨-, L, hL, a, ha, SR, hSR, p, hp, hlt, rfl⟩ := hc
  refine ⟨(L, a, p), ?_, rfl⟩
  rw [Finset.mem_coe, mem_BlamI, mem_BI]
  exact ⟨⟨hL, Finset.mem_range.1 ha, SR, hSR, hp⟩, hlt⟩

lemma cellBmu_mem (hC : Y.ColCond) (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {τ : ℕ × ℕ × ℕ}
    (h : τ ∈ Y.BmuI lam) :
    (τ.2.2, μ.rowLen τ.2.2 - 1 - τ.2.1) ∈ μ.cells.filter (Y.PartBMu μ lam) := by
  obtain ⟨L, a, p⟩ := τ
  have hc := (cell_of_BmuI hC hlam hgap h).2.2.1
  rw [mem_BmuI, mem_BI] at h
  obtain ⟨⟨hL, ha, SR, hSR, hp⟩, hle⟩ := h
  exact Finset.mem_filter.2 ⟨hc, L, hL, a, Finset.mem_range.2 ha, SR, hSR, p, hp, hle, rfl⟩

lemma cellBmu_injOn (hC : Y.ColCond) (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    Set.InjOn (fun τ : ℕ × ℕ × ℕ => (τ.2.2, μ.rowLen τ.2.2 - 1 - τ.2.1))
      (Y.BmuI lam : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨L, a, p⟩ h ⟨L', a', p'⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have f := (cell_of_BmuI hC hlam hgap (Finset.mem_coe.1 h)).2.1
  have f' := (cell_of_BmuI hC hlam hgap (Finset.mem_coe.1 h')).2.1
  rw [Finset.mem_coe, mem_BmuI, mem_BI] at h h'
  obtain ⟨⟨-, -, SR, hSR, hp⟩, -⟩ := h
  obtain ⟨⟨-, -, SR', hSR', hp'⟩, -⟩ := h'
  obtain rfl : a = a' := by omega
  rw [Y.length_eq_of_mem_sdiff hC hSR hp hSR' hp']

lemma cellBmu_surjOn :
    Set.SurjOn (fun τ : ℕ × ℕ × ℕ => (τ.2.2, μ.rowLen τ.2.2 - 1 - τ.2.1))
      (Y.BmuI lam : Set (ℕ × ℕ × ℕ)) (μ.cells.filter (Y.PartBMu μ lam) : Set (ℕ × ℕ)) := by
  intro c hc
  rw [Finset.mem_coe, Finset.mem_filter] at hc
  obtain ⟨-, L, hL, a, ha, SR, hSR, p, hp, hle, rfl⟩ := hc
  refine ⟨(L, a, p), ?_, rfl⟩
  rw [Finset.mem_coe, mem_BmuI, mem_BI]
  exact ⟨⟨hL, Finset.mem_range.1 ha, SR, hSR, hp⟩, hle⟩

lemma cellNu_mem (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    {τ : ℕ × ℕ} (h : τ ∈ Y.NI) :
    (τ.1 - 1, ν.rowLen (τ.1 - 1) - 1 - τ.2) ∈ ν.cells.filter (Y.PartBNu ν) := by
  obtain ⟨L, a⟩ := τ
  have hc := (cell_of_NI hnu h).2.2.1
  rw [mem_NI] at h
  obtain ⟨hL, ha, hnil⟩ := h
  exact Finset.mem_filter.2 ⟨hc, L, hL, a, Finset.mem_range.2 ha, hnil, rfl⟩

lemma cellNu_injOn (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    Set.InjOn (fun τ : ℕ × ℕ => (τ.1 - 1, ν.rowLen (τ.1 - 1) - 1 - τ.2))
      (Y.NI : Set (ℕ × ℕ)) := by
  rintro ⟨L, a⟩ h ⟨L', a'⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨f1, f2, -⟩ := cell_of_NI hnu (Finset.mem_coe.1 h)
  obtain ⟨f1', f2', -⟩ := cell_of_NI hnu (Finset.mem_coe.1 h')
  obtain rfl : L = L' := by omega
  simp only [Prod.mk.injEq, true_and]
  omega

lemma cellNu_surjOn :
    Set.SurjOn (fun τ : ℕ × ℕ => (τ.1 - 1, ν.rowLen (τ.1 - 1) - 1 - τ.2))
      (Y.NI : Set (ℕ × ℕ)) (ν.cells.filter (Y.PartBNu ν) : Set (ℕ × ℕ)) := by
  intro c hc
  rw [Finset.mem_coe, Finset.mem_filter] at hc
  obtain ⟨-, L, hL, a, ha, hnil, rfl⟩ := hc
  refine ⟨(L, a), ?_, rfl⟩
  rw [Finset.mem_coe, mem_NI]
  exact ⟨hL, Finset.mem_range.1 ha, hnil⟩

variable {G : Type*} [CommGroup G]

/-- The product of `hL / hU` over the cells of `λ` named by Part B is the product of `b(a, 0)`
over `BlamI`. Uses the column condition (for injectivity, by (B3)). -/
theorem prod_BlamI (hU hL : ℕ → ℕ → G) (b : ℤ → ℕ → G) (hb : ∀ a l : ℕ, b a l = hL a l / hU a l)
    (hC : Y.ColCond) :
    ∏ c ∈ lam.cells.filter (Y.PartBLam lam),
        hL (lam.arm c) (lam.leg c) / hU (lam.arm c) (lam.leg c) =
      ∏ τ ∈ Y.BlamI lam, b τ.2.1 0 := by
  symm
  refine Finset.prod_nbij (fun τ => (τ.2.2, lam.rowLen τ.2.2 - 1 - τ.2.1))
    (fun _ h => cellBlam_mem h) (cellBlam_injOn hC) cellBlam_surjOn ?_
  rintro ⟨L, a, p⟩ h
  obtain ⟨-, harm, hleg⟩ := cell_of_BlamI h
  dsimp only
  rw [← hb, harm, hleg]

/-- The number of cells of `λ` named by Part B is the number of triples of `BlamI`. -/
theorem card_BlamI (hC : Y.ColCond) :
    (Y.BlamI lam).card = (lam.cells.filter (Y.PartBLam lam)).card :=
  Finset.card_nbij (fun τ => (τ.2.2, lam.rowLen τ.2.2 - 1 - τ.2.1))
    (fun _ h => cellBlam_mem h) (cellBlam_injOn hC) cellBlam_surjOn

/-- The product of `hL / hU` over the cells of `μ` put back by Part B is the product of
`b(a, 0)` over `BmuI`. Uses the column condition, `λ_j = μ_j + chi j` and the row gaps. -/
theorem prod_BmuI (hU hL : ℕ → ℕ → G) (b : ℤ → ℕ → G) (hb : ∀ a l : ℕ, b a l = hL a l / hU a l)
    (hC : Y.ColCond) (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    ∏ c ∈ μ.cells.filter (Y.PartBMu μ lam),
        hL (μ.arm c) (μ.leg c) / hU (μ.arm c) (μ.leg c) =
      ∏ τ ∈ Y.BmuI lam, b τ.2.1 0 := by
  symm
  refine Finset.prod_nbij (fun τ => (τ.2.2, μ.rowLen τ.2.2 - 1 - τ.2.1))
    (fun _ h => cellBmu_mem hC hlam hgap h) (cellBmu_injOn hC hlam hgap) cellBmu_surjOn ?_
  rintro ⟨L, a, p⟩ h
  obtain ⟨-, -, -, harm, hleg⟩ := cell_of_BmuI hC hlam hgap h
  dsimp only
  rw [← hb, harm, hleg]

/-- The number of cells of `μ` put back by Part B is the number of triples of `BmuI`. -/
theorem card_BmuI (hC : Y.ColCond) (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    (Y.BmuI lam).card = (μ.cells.filter (Y.PartBMu μ lam)).card :=
  Finset.card_nbij (fun τ => (τ.2.2, μ.rowLen τ.2.2 - 1 - τ.2.1))
    (fun _ h => cellBmu_mem hC hlam hgap h) (cellBmu_injOn hC hlam hgap) cellBmu_surjOn

/-- The product of `hL / hU` over the cells of `ν` named by Part B is the product of `b(a, 0)`
over `NI`. Uses `ν_r = #{columns with more than r entries}`. -/
theorem prod_NI_cells (hU hL : ℕ → ℕ → G) (b : ℤ → ℕ → G)
    (hb : ∀ a l : ℕ, b a l = hL a l / hU a l)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    ∏ c ∈ ν.cells.filter (Y.PartBNu ν), hL (ν.arm c) (ν.leg c) / hU (ν.arm c) (ν.leg c) =
      ∏ τ ∈ Y.NI, b τ.2 0 := by
  symm
  refine Finset.prod_nbij (fun τ => (τ.1 - 1, ν.rowLen (τ.1 - 1) - 1 - τ.2))
    (fun _ h => cellNu_mem hnu h) (cellNu_injOn hnu) cellNu_surjOn ?_
  rintro ⟨L, a⟩ h
  obtain ⟨-, -, -, harm, hleg⟩ := cell_of_NI hnu h
  dsimp only
  rw [← hb, harm, hleg]

/-- The number of cells of `ν` named by Part B is the number of pairs of `NI`. -/
theorem card_NI_cells (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    Y.NI.card = (ν.cells.filter (Y.PartBNu ν)).card :=
  Finset.card_nbij (fun τ => (τ.1 - 1, ν.rowLen (τ.1 - 1) - 1 - τ.2))
    (fun _ h => cellNu_mem hnu h) (cellNu_injOn hnu) cellNu_surjOn

end Bijections

/-! ## The statements used in `MWRuleSpec.lean` -/

variable (Y)

/-- **(i) Part B gives `ψ`** (note §10.4, Step 5, and `mw_rule.tex`, proof of Theorem 2.11). For
hooks `hU`, `hL` in a commutative group, as functions of (arm, leg), and `b` with
`b(a, l) = hL(a, l) / hU(a, l)` for natural `a`: the product of `hL / hU` over the cells of `λ`
named by Part B, times the product over the cells of `μ` put back by Part B, divided by the
product over the cells of `ν` named by Part B, is `psiBlocks b`. Uses the column condition,
`λ_j = μ_j + chi j`, `ν_r = #{columns with more than r entries}` and the row gaps. -/
theorem partB_prod_div_eq_psiBlocks {G : Type*} [CommGroup G] (hU hL : ℕ → ℕ → G)
    (b : ℤ → ℕ → G) (hb : ∀ a l : ℕ, b a l = hL a l / hU a l) (hC : Y.ColCond)
    (μ ν lam : YoungDiagram) (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    (∏ c ∈ lam.cells.filter (Y.PartBLam lam),
        hL (lam.arm c) (lam.leg c) / hU (lam.arm c) (lam.leg c)) *
      (∏ c ∈ μ.cells.filter (Y.PartBMu μ lam),
        hL (μ.arm c) (μ.leg c) / hU (μ.arm c) (μ.leg c)) /
      (∏ c ∈ ν.cells.filter (Y.PartBNu ν),
        hL (ν.arm c) (ν.leg c) / hU (ν.arm c) (ν.leg c)) =
      Y.psiBlocks b := by
  rw [prod_BlamI hU hL b hb hC, prod_BmuI hU hL b hb hC hlam hgap, prod_NI_cells hU hL b hb hnu,
    BlamI, BmuI, Finset.prod_filter_mul_prod_filter_not, Y.prod_BI hC (fun a : ℕ => b a 0),
    Y.prod_NI (fun a : ℕ => b a 0), ← Finset.prod_div_distrib, psiBlocks]
  refine Finset.prod_congr rfl fun L _ => ?_
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [h, List.length_nil]
    simp
  · have := List.length_pos_iff.2 h
    rw [div_one, ← zpow_natCast, Nat.cast_sub this, Nat.cast_one]

/-- **(ii) Part B has as many cells of `λ` and `μ` as of `ν`**: the number of cells of `λ` named
by Part B plus the number of cells of `μ` put back by Part B is the number of cells of `ν` named
by Part B (`mw_rule.tex`, proof of Theorem 2.11, from (B2), (B4) and the three bijections). Uses
the column condition, `λ_j = μ_j + chi j`, `ν_r = #{columns with more than r entries}` and the
row gaps. -/
theorem card_partBLam_add_card_partBMu (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    (lam.cells.filter (Y.PartBLam lam)).card + (μ.cells.filter (Y.PartBMu μ lam)).card =
      (ν.cells.filter (Y.PartBNu ν)).card := by
  rw [← card_BlamI hC, ← card_BmuI hC hlam hgap, ← card_NI_cells hnu, BlamI, BmuI,
    Finset.card_filter_add_card_filter_not, Finset.card_eq_sum_ones,
    Finset.card_eq_sum_ones, Y.sum_BI hC (fun _ => 1), Y.sum_NI (fun _ => 1)]
  refine Finset.sum_congr rfl fun L _ => ?_
  have h4 := Y.sum_length_bigClasses L
  have e : ∑ a ∈ Finset.range (Y.block L).length, ((Y.bigClasses L a).length - 1 + 1) =
      ∑ a ∈ Finset.range (Y.block L).length,
        ((Y.bigClasses L a).length + if Y.bigClasses L a = [] then 1 else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [h, List.length_nil]
    · have := List.length_pos_iff.2 h
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h4, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one] at e
  simp only [smul_eq_mul, mul_one]
  omega

/-- **(iii)** A cell of `μ` put back by Part B is a cell of `μ` in Part A (it is named by the
pair `(p, p+1)`, which has no exception), by (B6) and `partAMu_of_gap`. Uses the column
condition, `λ_j = μ_j + chi j` and the row gaps. -/
theorem mem_cells_partAMu_of_partBMu (hC : Y.ColCond) {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {c : ℕ × ℕ}
    (hc : Y.PartBMu μ lam c) : c ∈ μ.cells ∧ Y.PartAMu μ lam c := by
  obtain ⟨L, -, a, -, SR, hSR, p, hp, hle, rfl⟩ := hc
  have h1 := Y.lt_N_of_BmuI hC hlam hgap hSR hp hle
  have h2 := hgap p
  have h3 := hlam p
  have h4 := hlam (p + 1)
  have h5 := Y.chi_add_N p (p + 1)
  obtain ⟨hm, hA, -⟩ := Y.partAMu_of_gap μ lam hgap (p := p) (c := μ.rowLen p - 1 - a)
    (by omega) (by omega)
  exact ⟨hm, hA⟩

/-- **(iv)** A cell of `λ` named by Part B has leg `0`. No hypothesis is needed. With
`one_le_leg_of_partALam`, no cell of `λ` is in Part A and named by Part B. -/
theorem leg_eq_zero_of_partBLam {lam : YoungDiagram} {c : ℕ × ℕ} (hc : Y.PartBLam lam c) :
    lam.leg c = 0 := by
  obtain ⟨L, -, a, -, SR, -, p, -, hlt, rfl⟩ := hc
  exact (cell_facts lam (by omega)).2.2

end MWTab
