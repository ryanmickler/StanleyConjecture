import StanleyConj.MWPsiTab

/-!
# The box identity

For a semistandard tableau whose columns satisfy the column condition, the factors of the box
`s = (r, c)` in the ψ-weight `psiTab` (`MWPsiTab.lean`) multiply to `b(p_s, 0) / b(p'_s, 0)`.
This is the step from equation (13.1) to equation (13.2) in the proof of Lemma 13.1 of
`mw_rule.tex`, with rows and columns numbered from `0`. It is used by `MWTab.psiTab_eq_psiBlocks`
(`MWPsiMain.lean`). Here `p_s` (`boxP`) is the number
of columns `c' > c` with `|C_{c'}| = |C_c|` and `Y(r, c') = Y(r, c)`, and `p'_s` (`boxP'`) is the
number of columns `c' > c` with `|C_{c'}| = |C_c|` and `Y(r, c')` less than the entry of `C_c` in
row `r + 1` (all such columns when `r` is the last row of `C_c`). In particular every leg that
occurs in `psiTab` is `0`.

**Sources.** `mw_rule.tex` (version of 5 December 2026), proof of Lemma 13.1. Ours.

Proof in `mw_rule.tex`. Let `y_0 < … < y_{d-1}` be the entries of column `c` and `y_d := ∞`. The box
`s` occurs in (13.1) for the value `i` exactly when `i` is an entry of row `r` with
`y_r < i < y_{r+1}`: a column `c''` with `Y(r, c'') = i` lies to the right of `c`, contains `i`
while `C_c` does not, so by the column condition (Proposition 2.6) it is `C_c` with one entry
`x ≤ y_r` replaced by `i`. For these `i` the leg of `s` is `0` in both shapes, and its arms are
the numbers of columns to the right of `c` with entry `< i` and `≤ i` in row `r`. Columns of
blocks further right are subsets of `C_c` (Lemma 3.1(a)) and have entry `≥ y_{r+1}` in row `r`.
The arms telescope from `p_s` to `p'_s`; if no such `i` exists, `p_s = p'_s`.

Two facts used: for a semistandard tableau the box `(r, c)` of the shape of the entries `< i`
is in column `c` of the tableau, and the row of `Y` that contains `i` is determined by the
entries of the columns.

The lemmas of the proof are in the namespace `MWTab.PsiBox`.
* Entries of a column: `colEntry_mem`, `colEntry_strictMono`, `exists_colEntry_eq`, and
  `colEntry_lt_iff` (the entry in row `r` is `< i` iff more than `r` entries are `< i`).
* The shape of the entries `< i`: `lt_shapeLt_iff` (the box `(r, c)` is in it iff
  `r < |C_c|` and `Y(r, c) < i`), `armLt_eq_card`, `legLt_eq_zero`.
* When the box occurs: `exists_col_of_shapeLt_lt` (a column `c'' > c` of the block of `c` has
  `Y(r, c'') = i`, and `i < y_{r+1}`).
* `psiTab_eq_prod_psiFactor` writes `psiTab` as a product over `(i, r, c)`, and
  `prod_psiFactor` is the identity for one box. The proof telescopes over all `i` with
  `y_r < i < y_{r+1}` (`y_{r+1} := rows` in the last row), with `g(j) = b(sameCount j r c, 0)`,
  where `sameCount j r c` is the number of columns `c' > c` of the block of `c` with
  `Y(r, c') < j`. So the case where no `i` occurs needs no separate argument.
-/

open YoungDiagram SymFun StanleyDiagram

namespace MWTab.PsiBox

open MWTab

/-! ### Entries of a column -/

/-- For `r < |C|`, the entry of `C` in row `r` is an element of `C`. -/
theorem colEntry_mem {C : Finset ℕ} {r : ℕ} (hr : r < C.card) : colEntry C r ∈ C := by
  have hl : r < (C.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hr
  unfold colEntry
  rw [List.getD_eq_getElem _ _ hl]
  exact (Finset.mem_sort _).1 (List.getElem_mem hl)

/-- The entries of a column increase strictly down the column. -/
theorem colEntry_strictMono {C : Finset ℕ} {r r' : ℕ} (hrr' : r < r') (hr' : r' < C.card) :
    colEntry C r < colEntry C r' := by
  have hl' : r' < (C.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hr'
  have hl : r < (C.sort (· ≤ ·)).length := lt_trans hrr' hl'
  unfold colEntry
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl']
  exact List.pairwise_iff_getElem.1 (Finset.sortedLT_sort C).pairwise r r' hl hl' hrr'

/-- The entries of a column increase weakly down the column. -/
theorem colEntry_mono {C : Finset ℕ} {r r' : ℕ} (hrr' : r ≤ r') (hr' : r' < C.card) :
    colEntry C r ≤ colEntry C r' := by
  rcases hrr'.lt_or_eq with h | h
  · exact (colEntry_strictMono h hr').le
  · rw [h]

/-- Every element of `C` is the entry of `C` in some row `k < |C|`. -/
theorem exists_colEntry_eq {C : Finset ℕ} {z : ℕ} (hz : z ∈ C) :
    ∃ k < C.card, colEntry C k = z := by
  have hz' : z ∈ C.sort (· ≤ ·) := (Finset.mem_sort _).2 hz
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.1 hz'
  refine ⟨k, by rwa [Finset.length_sort] at hk, ?_⟩
  unfold colEntry
  rw [List.getD_eq_getElem _ _ hk, hkz]

/-- For `r < |C|`, the entry of `C` in row `r` is `< i` iff more than `r` elements of `C` are
`< i`. -/
theorem colEntry_lt_iff {C : Finset ℕ} {r : ℕ} (hr : r < C.card) (i : ℕ) :
    colEntry C r < i ↔ r < (C.filter (· < i)).card := by
  constructor
  · intro h
    have hsub : (Finset.range (r + 1)).image (colEntry C) ⊆ C.filter (· < i) := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      have hk' : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      exact Finset.mem_filter.2 ⟨colEntry_mem (lt_of_le_of_lt hk' hr),
        lt_of_le_of_lt (colEntry_mono hk' hr) h⟩
    have hinj : Set.InjOn (colEntry C) (Finset.range (r + 1) : Set ℕ) := by
      intro k hk k' hk' hkk'
      simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact absurd hkk' (colEntry_strictMono h1 (by omega)).ne
      · exact absurd hkk' (colEntry_strictMono h1 (by omega)).ne'
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    omega
  · intro h
    by_contra hge
    rw [not_lt] at hge
    have hsub : C.filter (· < i) ⊆ (Finset.range r).image (colEntry C) := by
      intro z hz
      obtain ⟨hzC, hzi⟩ := Finset.mem_filter.1 hz
      obtain ⟨k, hk, rfl⟩ := exists_colEntry_eq hzC
      refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 ?_, rfl⟩
      by_contra hkr
      exact absurd (lt_of_lt_of_le hzi hge) (not_lt.2 (colEntry_mono (not_lt.1 hkr) hk))
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega

/-- An integer strictly between the entries of `C` in rows `r` and `r + 1` (greater than the
entry in row `r` if `r` is the last row) is not an element of `C`. -/
theorem not_mem_of_between {C : Finset ℕ} {r i : ℕ} (hr : r < C.card) (h1 : colEntry C r < i)
    (h2 : r + 1 < C.card → i < colEntry C (r + 1)) : i ∉ C := by
  intro hi
  obtain ⟨k, hk, rfl⟩ := exists_colEntry_eq hi
  rcases le_or_gt k r with hkr | hkr
  · exact absurd h1 (not_lt.2 (colEntry_mono hkr hr))
  · exact absurd (h2 (by omega)) (not_lt.2 (colEntry_mono (show r + 1 ≤ k by omega) hk))

/-- Telescoping: `Π_{a ≤ i < U} g(i) / g(i + 1) = g(a) / g(U)` for `a ≤ U`. -/
theorem prod_Ico_div_succ {G : Type*} [CommGroup G] (g : ℕ → G) {a U : ℕ} (h : a ≤ U) :
    ∏ i ∈ Finset.Ico a U, g i / g (i + 1) = g a / g U := by
  induction U, h using Nat.le_induction with
  | base => simp
  | succ U hU ih => rw [Finset.prod_Ico_succ_top hU, ih, div_mul_div_cancel]

/-! ### Columns of the tableau and the shape of the entries `< i` -/

variable (Y : MWTab)

/-- For `c` less than the number of columns, the column of index `c` is one of the columns of
`Y`. -/
theorem col_mem_cols_of_lt {c : ℕ} (hc : c < Y.cols.length) : Y.col c ∈ Y.cols := by
  rw [col, List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc

/-- A column with more than `r` entries has an index less than the number of columns. -/
theorem lt_length_of_lt_card {r c : ℕ} (h : r < (Y.col c).card) : c < Y.cols.length := by
  by_contra hc
  rw [col, List.getD_eq_default _ _ (not_lt.1 hc)] at h
  simp at h

/-- A column has at most `rows` entries. -/
theorem card_col_le_rows (c : ℕ) : (Y.col c).card ≤ Y.rows := by
  by_cases hc : c < Y.cols.length
  · have : Y.col c ⊆ Finset.range Y.rows := fun z hz =>
      Finset.mem_range.2 (Y.lt_rows_of_mem (col_mem_cols_of_lt Y hc) hz)
    simpa using Finset.card_le_card this
  · rw [col, List.getD_eq_default _ _ (not_lt.1 hc)]; simp

/-- Every entry of the tableau is `< rows`. -/
theorem colEntry_lt_rows {r c : ℕ} (h : r < (Y.col c).card) : colEntry (Y.col c) r < Y.rows :=
  Y.lt_rows_of_mem (col_mem_cols_of_lt Y (lt_length_of_lt_card Y h)) (colEntry_mem h)

/-- `shapeLt i r` is the number of column indices `c'` with `r < |C_{c'}|` and `Y(r, c') < i`. -/
theorem shapeLt_eq_card (i r : ℕ) :
    Y.shapeLt i r = ((Finset.range Y.cols.length).filter fun c' =>
      r < (Y.col c').card ∧ colEntry (Y.col c') r < i).card := by
  have h := Y.length_filter_take (fun C => decide (r < C.card ∧ colEntry C r < i)) (by simp)
    Y.cols.length
  rw [List.take_of_length_le le_rfl] at h
  rw [shapeLt, h]
  congr 1
  ext c'
  simp

/-- `shapeLt i r` is at most the number of columns. -/
theorem shapeLt_le_length (i r : ℕ) : Y.shapeLt i r ≤ Y.cols.length := by
  rw [shapeLt]; exact List.length_filter_le _ _

variable {Y}

/-- In a semistandard tableau, if `r < |C_{c''}|` and `Y(r, c'') < i`, then the same holds for
every column `c' ≤ c''`. -/
theorem shape_mem_of_le (hss : Y.Semistandard) {i r c' c'' : ℕ} (hle : c' ≤ c'')
    (h : r < (Y.col c'').card ∧ colEntry (Y.col c'') r < i) :
    r < (Y.col c').card ∧ colEntry (Y.col c') r < i := by
  rcases hle.lt_or_eq with hlt | heq
  · obtain ⟨h1, h2⟩ := hss.col_le hlt
    exact ⟨lt_of_lt_of_le h.1 h1, lt_of_le_of_lt (h2 r h.1) h.2⟩
  · rw [heq]; exact h

/-- **Box positions.** In a semistandard tableau, the box `(r, c)` is in the shape of the entries
`< i` (`c < shapeLt i r`) iff `r < |C_c|` and `Y(r, c) < i`. -/
theorem lt_shapeLt_iff (hss : Y.Semistandard) (i r c : ℕ) :
    c < Y.shapeLt i r ↔ r < (Y.col c).card ∧ colEntry (Y.col c) r < i := by
  rw [shapeLt_eq_card]
  constructor
  · intro h
    by_contra hP
    have hsub : ((Finset.range Y.cols.length).filter fun c' =>
        r < (Y.col c').card ∧ colEntry (Y.col c') r < i) ⊆ Finset.range c := by
      intro c' hc'
      rw [Finset.mem_filter] at hc'
      rw [Finset.mem_range]
      by_contra hcc'
      exact hP (shape_mem_of_le hss (not_lt.1 hcc') hc'.2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hP
    have hc : c < Y.cols.length := lt_length_of_lt_card Y hP.1
    have hsub : Finset.range (c + 1) ⊆ ((Finset.range Y.cols.length).filter fun c' =>
        r < (Y.col c').card ∧ colEntry (Y.col c') r < i) := by
      intro c' hc'
      have hc'c : c' ≤ c := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc')
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_lt hc'c hc),
        shape_mem_of_le hss hc'c hP⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega

/-- **Arms.** In a semistandard tableau, if the box `(r, c)` is in the shape of the entries
`< i`, its arm there is the number of columns `c' > c` with `r < |C_{c'}|` and
`Y(r, c') < i`. -/
theorem armLt_eq_card (hss : Y.Semistandard) {i r c : ℕ}
    (hP : r < (Y.col c).card ∧ colEntry (Y.col c) r < i) :
    Y.armLt i r c = (((Finset.range Y.cols.length).filter fun c' =>
      c < c' ∧ r < (Y.col c').card ∧ colEntry (Y.col c') r < i).card : ℤ) := by
  have hcm : c < Y.shapeLt i r := (lt_shapeLt_iff hss i r c).2 hP
  have hset : ((Finset.range Y.cols.length).filter fun c' =>
      c < c' ∧ r < (Y.col c').card ∧ colEntry (Y.col c') r < i) =
        Finset.Ioo c (Y.shapeLt i r) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
    rw [← lt_shapeLt_iff hss i r c']
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨lt_of_lt_of_le h2 (shapeLt_le_length Y i r), h1, h2⟩
  rw [hset, Nat.card_Ioo, armLt]
  omega

/-- **Legs.** In a semistandard tableau, the leg of the box `(r, c)` in the shape of the entries
`< j` is `0` when `j ≤ y_{r+1}`, the entry of `C_c` in row `r + 1` (for every `j` when `r` is
the last row of `C_c`). -/
theorem legLt_eq_zero (hss : Y.Semistandard) {j r c : ℕ}
    (hj : r + 1 < (Y.col c).card → j ≤ colEntry (Y.col c) (r + 1)) : Y.legLt j r c = 0 := by
  rw [legLt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro r' - ⟨hrr', hc⟩
  rw [lt_shapeLt_iff hss] at hc
  have h1 : r + 1 < (Y.col c).card := by omega
  have := colEntry_mono (show r + 1 ≤ r' by omega) hc.1
  have := hj h1
  omega

/-- **When the box occurs** (mw_rule.tex, proof of Lemma 13.1). Let the tableau be semistandard
with the column condition, `r < |C_c|`, `y_r := Y(r, c) < i`, `i ∉ C_c`, and let row `r` contain
`i` (`shapeLt i r < shapeLt (i + 1) r`). Then a column `c'' > c` with `|C_{c''}| = |C_c|` has
`Y(r, c'') = i`, and `i < y_{r+1}` if `r + 1 < |C_c|`. By the column condition `C_{c''}` is `C_c`
with an entry `x` replaced by `i`, and `C_{c''}` has exactly `r` elements `< i`. -/
theorem exists_col_of_shapeLt_lt (hss : Y.Semistandard) (hC : Y.ColCond) {i r c : ℕ}
    (hr : r < (Y.col c).card) (hyi : colEntry (Y.col c) r < i) (hi : i ∉ Y.col c)
    (hlt : Y.shapeLt i r < Y.shapeLt (i + 1) r) :
    ∃ c'', c < c'' ∧ c'' < Y.cols.length ∧ (Y.col c'').card = (Y.col c).card ∧
      colEntry (Y.col c'') r = i ∧
      (r + 1 < (Y.col c).card → i < colEntry (Y.col c) (r + 1)) := by
  obtain ⟨c'', hc''⟩ : ∃ c'', c'' = Y.shapeLt i r := ⟨_, rfl⟩
  have h1 := (lt_shapeLt_iff hss (i + 1) r c'').1 (hc'' ▸ hlt)
  have h2 : ¬ (r < (Y.col c'').card ∧ colEntry (Y.col c'') r < i) := fun h =>
    lt_irrefl c'' (by have := (lt_shapeLt_iff hss i r c'').2 h; rwa [← hc''] at this)
  have hent : colEntry (Y.col c'') r = i := by
    have := h1.2
    have : ¬ colEntry (Y.col c'') r < i := fun h => h2 ⟨h1.1, h⟩
    omega
  have hcc'' : c < c'' := by
    by_contra hle
    exact h2 (shape_mem_of_le hss (not_lt.1 hle) ⟨hr, hyi⟩)
  have hc''n : c'' < Y.cols.length := lt_length_of_lt_card Y h1.1
  have hcn : c < Y.cols.length := lt_length_of_lt_card Y hr
  have hiC'' : i ∈ Y.col c'' := hent ▸ colEntry_mem h1.1
  have hcard_le : (Y.col c'').card ≤ (Y.col c).card := (hss.col_le hcc'').1
  have hCm := col_mem_cols_of_lt Y hcn
  have hC''m := col_mem_cols_of_lt Y hc''n
  rcases hC _ hCm _ hC''m with h | h | ⟨hcard, hdiff⟩
  · exact absurd ((Finset.eq_of_subset_of_card_le h hcard_le) ▸ hiC'') hi
  · exact absurd (h hiC'') hi
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hdiff
    have hxmem : x ∈ Y.col c \ Y.col c'' := by rw [hx]; exact Finset.mem_singleton_self x
    obtain ⟨hxC, hxC''⟩ := Finset.mem_sdiff.1 hxmem
    have hD := Y.eq_insert_erase_of_colCond hC hCm hC''m hxC hi hiC'' hxC''
    refine ⟨c'', hcc'', hc''n, hcard.symm, hent, fun hr1 => ?_⟩
    by_contra hge
    rw [not_lt] at hge
    have hne : colEntry (Y.col c) (r + 1) ≠ i := fun he => hi (he ▸ colEntry_mem hr1)
    have hlt1 : colEntry (Y.col c) (r + 1) < i := lt_of_le_of_ne hge hne
    rw [colEntry_lt_iff hr1] at hlt1
    have hnot : ¬ r < ((Y.col c'').filter (· < i)).card := by
      rw [← colEntry_lt_iff h1.1]; omega
    have hcnt : ((Y.col c).filter (· < i)).card - 1 ≤ ((Y.col c'').filter (· < i)).card := by
      rw [hD]
      calc ((Y.col c).filter (· < i)).card - 1
          ≤ (((Y.col c).filter (· < i)).erase x).card := Finset.pred_card_le_card_erase
        _ = (((Y.col c).erase x).filter (· < i)).card := by rw [Finset.filter_erase]
        _ ≤ ((insert i ((Y.col c).erase x)).filter (· < i)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    omega

/-! ### The factors of `psiTab`, box by box -/

variable (Y)

/-- The factor of `psiTab` for the value `i` and the box `(r, c)`: the factor of (13.1) when row
`r` contains `i` and `(r, c)` is a box of the shape of the entries `< i`, and `1` otherwise. -/
def psiFactor {G : Type*} [DivisionCommMonoid G] (b : ℤ → ℕ → G) (i r c : ℕ) : G :=
  if Y.shapeLt i r < Y.shapeLt (i + 1) r ∧ c < Y.shapeLt i r then
    (if i ∈ Y.col c then 1
      else b (Y.armLt i r c) (Y.legLt i r c) / b (Y.armLt (i + 1) r c) (Y.legLt (i + 1) r c))
  else 1

/-- `psiTab` as a product of `psiFactor` over `i < rows`, `r < rows` and the column indices `c`. -/
theorem psiTab_eq_prod_psiFactor {G : Type*} [DivisionCommMonoid G] (b : ℤ → ℕ → G) :
    Y.psiTab b = ∏ i ∈ Finset.range Y.rows, ∏ r ∈ Finset.range Y.rows,
      ∏ c ∈ Finset.range Y.cols.length, psiFactor Y b i r c := by
  unfold psiTab
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
  by_cases h : Y.shapeLt i r < Y.shapeLt (i + 1) r
  · rw [if_pos h, ← Finset.prod_subset (f := fun c => psiFactor Y b i r c)
      (Finset.range_subset_range.2 (shapeLt_le_length Y i r))
      (fun c _ hc => by
        show psiFactor Y b i r c = 1
        rw [psiFactor, if_neg (fun h' => hc (Finset.mem_range.2 h'.2))])]
    exact Finset.prod_congr rfl fun c hc => by
      rw [psiFactor, if_pos (And.intro h (Finset.mem_range.1 hc))]
  · rw [if_neg h]
    exact (Finset.prod_eq_one fun c _ => by rw [psiFactor, if_neg (fun h' => h h'.1)]).symm

variable {Y}

/-- The number of columns `c' > c` with `|C_{c'}| = |C_c|` and `Y(r, c') < j`. For
`j = y_r + 1` it is `p_s`, and for `j = y_{r+1}` (`j = rows` in the last row) it is `p'_s`. -/
def sameCount (Y : MWTab) (j r c : ℕ) : ℕ :=
  ((Finset.range Y.cols.length).filter fun c' =>
    c < c' ∧ (Y.col c').card = (Y.col c).card ∧ colEntry (Y.col c') r < j).card

/-- **The box identity for one box** `s = (r, c)`: the product over `i < rows` of its factors in
`psiTab` is `b(p_s, 0) / b(p'_s, 0)`. With `U := y_{r+1}` (`U := rows` in the last row), only
the values `y_r < i < U` contribute. For them the factor is `g(i) / g(i + 1)` with
`g(j) = b(sameCount j r c, 0)`: when row `r` contains `i` the legs are `0` and columns of later
blocks have entry `> i` in row `r`, and otherwise `sameCount` does not change from `i` to
`i + 1`. The product telescopes to `g(y_r + 1) / g(U)`. -/
theorem prod_psiFactor {G : Type*} [CommGroup G] (hss : Y.Semistandard) (hC : Y.ColCond)
    (b : ℤ → ℕ → G) {r c : ℕ} (hr : r < (Y.col c).card) :
    ∏ i ∈ Finset.range Y.rows, psiFactor Y b i r c = b (Y.boxP r c) 0 / b (Y.boxP' r c) 0 := by
  obtain ⟨U, hU⟩ : ∃ U, (r + 1 < (Y.col c).card ∧ U = colEntry (Y.col c) (r + 1)) ∨
      (¬ r + 1 < (Y.col c).card ∧ U = Y.rows) := by
    by_cases h : r + 1 < (Y.col c).card
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have hUle : U ≤ Y.rows := by
    rcases hU with ⟨h, rfl⟩ | ⟨-, rfl⟩
    · exact (colEntry_lt_rows Y h).le
    · exact le_rfl
  have haU : colEntry (Y.col c) r + 1 ≤ U := by
    rcases hU with ⟨h, rfl⟩ | ⟨-, rfl⟩
    · exact colEntry_strictMono (Nat.lt_succ_self r) h
    · exact colEntry_lt_rows Y hr
  have hltU : ∀ i < U, r + 1 < (Y.col c).card → i < colEntry (Y.col c) (r + 1) := by
    intro i hi h
    rcases hU with ⟨-, rfl⟩ | ⟨h', -⟩
    · exact hi
    · exact absurd h h'
  -- Only the values `y_r < i < U` contribute.
  have h1 : ∏ i ∈ Finset.range Y.rows, psiFactor Y b i r c =
      ∏ i ∈ Finset.Ico (colEntry (Y.col c) r + 1) U, psiFactor Y b i r c := by
    refine (Finset.prod_subset (fun i hi => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hUle)) fun i hi hi' => ?_).symm
    rw [psiFactor]
    split_ifs with h h'
    · rfl
    · exfalso
      have hP := (lt_shapeLt_iff hss i r c).1 h.2
      obtain ⟨-, -, -, -, -, hiy⟩ := exists_col_of_shapeLt_lt hss hC hr hP.2 h' h.1
      apply hi'
      refine Finset.mem_Ico.2 ⟨hP.2, ?_⟩
      rcases hU with ⟨hd, rfl⟩ | ⟨-, rfl⟩
      · exact hiy hd
      · exact Finset.mem_range.1 hi
    · rfl
  -- For `y_r < i < U` the factor is `g i / g (i + 1)`.
  have h2 : ∏ i ∈ Finset.Ico (colEntry (Y.col c) r + 1) U, psiFactor Y b i r c =
      ∏ i ∈ Finset.Ico (colEntry (Y.col c) r + 1) U,
        b (sameCount Y i r c) 0 / b (sameCount Y (i + 1) r c) 0 := by
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hai, hiU⟩ := Finset.mem_Ico.1 hi
    have hyi : colEntry (Y.col c) r < i := hai
    have hiy := hltU i hiU
    have hinC : i ∉ Y.col c := not_mem_of_between hr hyi hiy
    by_cases hlt : Y.shapeLt i r < Y.shapeLt (i + 1) r
    · have hci : c < Y.shapeLt i r := (lt_shapeLt_iff hss i r c).2 ⟨hr, hyi⟩
      rw [psiFactor, if_pos (And.intro hlt hci), if_neg hinC,
        legLt_eq_zero hss (fun h => (hiy h).le), legLt_eq_zero hss (fun h => hiy h)]
      obtain ⟨c'', hcc'', -, hcard'', hent'', -⟩ :=
        exists_col_of_shapeLt_lt hss hC hr hyi hinC hlt
      -- A column `c' > c` of a later block lies to the right of `c''`, and `C_{c'} ⊆ C_c`.
      have hkey : ∀ c', c < c' → r < (Y.col c').card → (Y.col c').card ≠ (Y.col c).card →
          i < colEntry (Y.col c') r := by
        intro c' hcc' hrc' hne
        have hle := (hss.col_le hcc').1
        have hlt' : (Y.col c').card < (Y.col c).card := lt_of_le_of_ne hle hne
        have hc''c' : c'' < c' := by
          by_contra hh
          rcases (not_lt.1 hh).lt_or_eq with h | h
          · have := (hss.col_le h).1; omega
          · rw [h] at hlt'; omega
        have h3 := (hss.col_le hc''c').2 r hrc'
        rw [hent''] at h3
        have hsub := Y.subset_of_card_lt hC (col_mem_cols_of_lt Y (lt_length_of_lt_card Y hrc'))
          (col_mem_cols_of_lt Y (lt_length_of_lt_card Y hr)) hlt'
        have hmem := hsub (colEntry_mem hrc')
        rcases h3.lt_or_eq with h | h
        · exact h
        · exact absurd (h ▸ hmem) hinC
      have harm : ∀ j, colEntry (Y.col c) r < j → j ≤ i + 1 →
          Y.armLt j r c = (sameCount Y j r c : ℤ) := by
        intro j hj hji
        have hfilt : ((Finset.range Y.cols.length).filter fun c' =>
            c < c' ∧ r < (Y.col c').card ∧ colEntry (Y.col c') r < j) =
            (Finset.range Y.cols.length).filter fun c' =>
              c < c' ∧ (Y.col c').card = (Y.col c).card ∧ colEntry (Y.col c') r < j := by
          refine Finset.filter_congr fun c' _ => ?_
          constructor
          · rintro ⟨hcc', hrc', hent⟩
            refine ⟨hcc', ?_, hent⟩
            by_contra hne
            have := hkey c' hcc' hrc' hne
            omega
          · rintro ⟨hcc', hcard, hent⟩
            exact ⟨hcc', by omega, hent⟩
        rw [armLt_eq_card hss ⟨hr, hj⟩, hfilt, sameCount]
      rw [harm i hyi (Nat.le_succ i), harm (i + 1) (by omega) le_rfl]
    · rw [psiFactor, if_neg (fun h => hlt h.1)]
      have hsame : sameCount Y i r c = sameCount Y (i + 1) r c := by
        unfold sameCount
        congr 1
        refine Finset.filter_congr fun c' _ => ?_
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          by_contra hge
          have hrc' : r < (Y.col c').card := by omega
          have hA : ¬ c' < Y.shapeLt i r := fun h => by
            rw [lt_shapeLt_iff hss] at h; omega
          have hB : c' < Y.shapeLt (i + 1) r := (lt_shapeLt_iff hss _ _ _).2 ⟨hrc', h3⟩
          omega
      rw [hsame, div_self']
  -- The two ends of the telescoping product are `p_s` and `p'_s`.
  have hP : sameCount Y (colEntry (Y.col c) r + 1) r c = Y.boxP r c := by
    unfold sameCount boxP
    congr 1
    refine Finset.filter_congr fun c' _ => ?_
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := (hss.col_le h1).2 r (by omega)
      exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  have hP' : sameCount Y U r c = Y.boxP' r c := by
    unfold sameCount boxP'
    congr 1
    refine Finset.filter_congr fun c' _ => ?_
    rcases hU with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun _ => h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3 hd⟩
    · constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2, fun h => absurd h hd⟩
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2, colEntry_lt_rows Y (by omega)⟩
  rw [h1, h2]
  exact (prod_Ico_div_succ (fun j => b (sameCount Y j r c) 0) haU).trans (by rw [hP, hP'])

end MWTab.PsiBox

/-- **The box identity** (mw_rule.tex, equation (13.2)). For a semistandard tableau with the
column condition, `psiTab b = Π_c Π_{r < |C_c|} b(p_s, 0) / b(p'_s, 0)` with `s = (r, c)`, in every
commutative group. -/
theorem MWTab.psiTab_eq_prod_boxes {G : Type*} [CommGroup G] {Y : MWTab} (hss : Y.Semistandard)
    (hC : Y.ColCond) (b : ℤ → ℕ → G) :
    Y.psiTab b = ∏ c ∈ Finset.range Y.cols.length, ∏ r ∈ Finset.range (Y.col c).card,
      b (Y.boxP r c) 0 / b (Y.boxP' r c) 0 := by
  open MWTab.PsiBox in
  rw [psiTab_eq_prod_psiFactor]
  calc _ = ∏ i ∈ Finset.range Y.rows, ∏ c ∈ Finset.range Y.cols.length,
          ∏ r ∈ Finset.range Y.rows, psiFactor Y b i r c :=
        Finset.prod_congr rfl fun i _ => Finset.prod_comm
    _ = ∏ c ∈ Finset.range Y.cols.length, ∏ i ∈ Finset.range Y.rows,
          ∏ r ∈ Finset.range Y.rows, psiFactor Y b i r c := Finset.prod_comm
    _ = ∏ c ∈ Finset.range Y.cols.length, ∏ r ∈ Finset.range Y.rows,
          ∏ i ∈ Finset.range Y.rows, psiFactor Y b i r c :=
        Finset.prod_congr rfl fun c _ => Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun c _ => by
      -- Rows `r ≥ |C_c|` contribute `1`, and `|C_c| ≤ rows`.
      have hone : ∀ r ∈ Finset.range Y.rows, r ∉ Finset.range (Y.col c).card →
          ∏ i ∈ Finset.range Y.rows, psiFactor Y b i r c = 1 := fun r _ hr =>
        Finset.prod_eq_one fun i _ => by
          rw [psiFactor, if_neg]
          rintro ⟨-, h⟩
          exact hr (Finset.mem_range.2 ((lt_shapeLt_iff hss i r c).1 h).1)
      rw [← Finset.prod_subset (Finset.range_subset_range.2 (card_col_le_rows Y c)) hone]
      exact Finset.prod_congr rfl fun r hr => prod_psiFactor hss hC b (Finset.mem_range.1 hr)
