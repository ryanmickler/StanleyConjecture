import StanleyConj.MWPsiTab

/-!
# The column identity

For a column `c` of a semistandard tableau with the column condition, the product over its boxes
`s` of `b(p_s, 0) / b(p'_s, 0)` is `b(E, 0) / b(M, 0)`, where `M = colM c` is the number of
columns of the block of `c` to the right of `c` and `E = colE c` the number of them equal to
`C_c` (`p_s`, `p'_s` as in `MWPsiTab.lean`). This is the step after equation (13.2) in the proof
of Lemma 13.1 of `mw_rule.tex`, with rows and columns numbered from `0`. It is used by
`MWTab.psiTab_eq_psiBlocks` (`MWPsiMain.lean`).

**Sources.**
* `mw_rule.tex` (version of 5 December 2026), proof of Lemma 13.1. Ours.
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Proposition 1.6 (`mw_rule.tex` Proposition 2.7).

Proof in `mw_rule.tex`. Let `d = |C_c|` and let `y_0 < ⋯ < y_{d-1}` be the entries of `C_c`.
Let `c'` be one of the `M - E` columns of the block to the right of `c` that differ from `C_c`.
By Lemma 3.1(b), `C_{c'}` is `C_c` with its entry `y_ρ` in row `ρ` replaced by a larger integer
`y`, and `y` lies in row `r₀ ≥ ρ` of `C_{c'}`. So `c'` is counted in `p_{(r,c)}` for `r < ρ`
and `r > r₀`, and in `p'_{(r,c)}` for `r < ρ` and `r ≥ r₀`. By the column condition
(Proposition 2.6) any two classes of the block differ in one element, and by Proposition 2.7
(`matveev_wei_2301_06500v1_prop_1_6_card_inter_or_card_union`) either the intersection of the
classes has `d - 1` elements (then `ρ` is the same for all `c'`, `p_{(ρ,c)} = E`,
`p'_{(r,c)} = p_{(r+1,c)}` for `ρ ≤ r < d - 1`, and `p'_{(d-1,c)} = M`), or their
union has `d + 1` elements (then `r₀` is the same for all `c'`, `p_{(r,c)} = p'_{(r,c)}` for
`r ≠ r₀`, `p_{(r₀,c)} = E` and `p'_{(r₀,c)} = M`). In both cases, and when `E = M`, the product
telescopes to `b(E, 0) / b(M, 0)`.
-/

open YoungDiagram SymFun StanleyDiagram

/-! ### Entries of a column and the exchange of one entry

The entry `colEntry S r` in row `r` of a column `S` is described by the number
`#{w ∈ S | w < z}` of elements of `S` less than `z`, written `(S.filter (· < z)).card`:
for `r < |S|`, `colEntry S r < z` exactly when `r < #{w ∈ S | w < z}` (`colEntry_lt_iff`). For the
column `S' = (S \ {x}) ∪ {y}` with `x ∈ S`, `y ∉ S`, these numbers for `S'` and `S` differ by
`[y < z] - [x < z]` (`card_filter_insert_erase`). With `ρ = #{w ∈ S | w < x}` (the row of `x` in
`S`) and `k = #{w ∈ S | w < y}` (so `y` is in row `k - 1` of `S'`), this gives the conditions of
`mw_rule.tex` for `c'` to be counted in `p_{(r,c)}` and in `p'_{(r,c)}`
(`colEntry_insert_erase_eq_iff`, `colEntry_insert_erase_lt_iff`). -/

namespace MWTab.PsiColumn

/-- For `r < |S|`, `colEntry S r` is the value at `r` of the order embedding
`Fin |S| ↪o ℕ` with image `S`. -/
theorem colEntry_eq_orderEmb {S : Finset ℕ} {r : ℕ} (hr : r < S.card) :
    colEntry S r = S.orderEmbOfFin rfl ⟨r, hr⟩ := by
  rw [Finset.orderEmbOfFin_apply, colEntry,
    List.getD_eq_getElem _ _ (by rw [Finset.length_sort]; exact hr)]
  rfl

/-- For `r < |S|`, `colEntry S r ∈ S`. -/
theorem colEntry_mem {S : Finset ℕ} {r : ℕ} (hr : r < S.card) : colEntry S r ∈ S := by
  rw [colEntry_eq_orderEmb hr]
  exact Finset.orderEmbOfFin_mem S rfl _

/-- For `r < |S|`: `colEntry S r < z` if and only if `r < #{w ∈ S | w < z}`. -/
theorem colEntry_lt_iff {S : Finset ℕ} {r : ℕ} (hr : r < S.card) (z : ℕ) :
    colEntry S r < z ↔ r < (S.filter (· < z)).card := by
  set e := S.orderEmbOfFin rfl
  rw [colEntry_eq_orderEmb hr]
  constructor
  · intro h
    have hsub : (Finset.Iic (⟨r, hr⟩ : Fin S.card)).map e.toEmbedding ⊆ S.filter (· < z) := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hw
      rw [Finset.mem_Iic] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.orderEmbOfFin_mem S rfl i, lt_of_le_of_lt (e.monotone hi) h⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Fin.card_Iic] at this
    exact this
  · intro h
    by_contra hle
    push_neg at hle
    have hsub : S.filter (· < z) ⊆ (Finset.Iio (⟨r, hr⟩ : Fin S.card)).map e.toEmbedding := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hw' : w ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hw.1
      obtain ⟨i, rfl⟩ := hw'
      refine Finset.mem_map.2 ⟨i, ?_, rfl⟩
      rw [Finset.mem_Iio]
      exact e.lt_iff_lt.1 (lt_of_lt_of_le hw.2 hle)
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Fin.card_Iio] at this
    simp only at this
    omega

/-- `#{w ∈ S | w < z + 1} = #{w ∈ S | w < z} + [z ∈ S]`. -/
theorem card_filter_lt_succ (S : Finset ℕ) (z : ℕ) :
    (S.filter (· < z + 1)).card = (S.filter (· < z)).card + if z ∈ S then 1 else 0 := by
  by_cases hz : z ∈ S
  · have h : S.filter (· < z + 1) = insert z (S.filter (· < z)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hwz with h | h
        · exact Or.inr ⟨hw, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hw, hwz⟩)
        · exact ⟨hz, Nat.lt_succ_self _⟩
        · exact ⟨hw, by omega⟩
    rw [h, Finset.card_insert_of_notMem (by simp), if_pos hz]
  · rw [if_neg hz, add_zero]
    congr 1
    apply Finset.filter_congr
    intro w hw
    have : w ≠ z := fun h => hz (h ▸ hw)
    omega

/-- For `x ∈ C` and `y ∉ C`, with `C' = (C \ {x}) ∪ {y}`:
`#{w ∈ C' | w < z} + [x < z] = #{w ∈ C | w < z} + [y < z]`. -/
theorem card_filter_insert_erase {C : Finset ℕ} {x y : ℕ} (hx : x ∈ C) (hy : y ∉ C) (z : ℕ) :
    ((insert y (C.erase x)).filter (· < z)).card + (if x < z then 1 else 0) =
      (C.filter (· < z)).card + (if y < z then 1 else 0) := by
  have hy' : y ∉ (C.filter (· < z)).erase x :=
    fun h => hy (Finset.mem_filter.1 (Finset.mem_of_mem_erase h)).1
  rw [Finset.filter_insert, Finset.filter_erase]
  by_cases hxz : x < z
  · have hxm : x ∈ C.filter (· < z) := Finset.mem_filter.2 ⟨hx, hxz⟩
    have h1 := Finset.card_erase_add_one hxm
    by_cases hyz : y < z
    · rw [if_pos hyz, if_pos hxz, if_pos hyz, Finset.card_insert_of_notMem hy']
      omega
    · rw [if_neg hyz, if_pos hxz, if_neg hyz]
      omega
  · have hxm : x ∉ C.filter (· < z) := fun h => hxz (Finset.mem_filter.1 h).2
    rw [Finset.erase_eq_of_notMem hxm] at hy' ⊢
    by_cases hyz : y < z
    · rw [if_pos hyz, if_neg hxz, if_pos hyz, Finset.card_insert_of_notMem hy']
    · rw [if_neg hyz, if_neg hxz, if_neg hyz]

/-- For `r < |S|`, exactly `r` elements of `S` are less than `colEntry S r`. -/
theorem card_filter_colEntry {S : Finset ℕ} {r : ℕ} (hr : r < S.card) :
    (S.filter (· < colEntry S r)).card = r := by
  have h1 := colEntry_lt_iff hr (colEntry S r)
  have h2 := colEntry_lt_iff hr (colEntry S r + 1)
  have h3 := card_filter_lt_succ S (colEntry S r)
  rw [if_pos (colEntry_mem hr)] at h3
  simp only [lt_irrefl, false_iff, not_lt, Nat.lt_succ_self, true_iff] at h1 h2
  omega

/-- For `r < |S|`: `a < colEntry S r` if and only if `#{w ∈ S | w < a + 1} ≤ r`. -/
theorem lt_colEntry_iff {S : Finset ℕ} {r : ℕ} (hr : r < S.card) (a : ℕ) :
    a < colEntry S r ↔ (S.filter (· < a + 1)).card ≤ r := by
  have h := colEntry_lt_iff hr (a + 1)
  omega

/-- The entries of a column increase from row to row. -/
theorem colEntry_lt_colEntry {S : Finset ℕ} {r s : ℕ} (hrs : r < s) (hs : s < S.card) :
    colEntry S r < colEntry S s := by
  rw [colEntry_lt_iff (lt_trans hrs hs), card_filter_colEntry hs]
  exact hrs

/-- For `x ∈ C` and `y ∉ C`, `(C \ {x}) ∪ {y}` has as many elements as `C`. -/
theorem card_insert_erase {C : Finset ℕ} {x y : ℕ} (hx : x ∈ C) (hy : y ∉ C) :
    (insert y (C.erase x)).card = C.card := by
  rw [Finset.card_insert_of_notMem (fun h => hy (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hx]

/-- For `x ∈ C` and `x < y`: `#{w ∈ C | w < x} < #{w ∈ C | w < y}`. -/
theorem card_filter_lt_lt {C : Finset ℕ} {x y : ℕ} (hx : x ∈ C) (hxy : x < y) :
    (C.filter (· < x)).card < (C.filter (· < y)).card := by
  have h1 := card_filter_lt_succ C x
  rw [if_pos hx] at h1
  have h2 : C.filter (· < x + 1) ⊆ C.filter (· < y) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, by omega⟩
  have := Finset.card_le_card h2
  omega

/-- The condition for `p_{(r,c)}`. Let `C' = (C \ {x}) ∪ {y}` with `x ∈ C`, `y ∉ C`, `x < y`,
and `r < |C|`. Then `C'` and `C` have the same entry in row `r` if and only if
`r < ρ` or `k ≤ r`, where `ρ = #{w ∈ C | w < x}` and `k = #{w ∈ C | w < y}`. -/
theorem colEntry_insert_erase_eq_iff {C : Finset ℕ} {x y : ℕ} (hx : x ∈ C) (hy : y ∉ C)
    (hxy : x < y) {r : ℕ} (hr : r < C.card) :
    colEntry (insert y (C.erase x)) r = colEntry C r ↔
      r < (C.filter (· < x)).card ∨ (C.filter (· < y)).card ≤ r := by
  have hr' : r < (insert y (C.erase x)).card := by rw [card_insert_erase hx hy]; exact hr
  have e1 := card_filter_insert_erase hx hy (colEntry C r)
  have e2 := card_filter_insert_erase hx hy (colEntry C r + 1)
  have hv := card_filter_colEntry hr
  have hv1 := card_filter_lt_succ C (colEntry C r)
  have hx1 := card_filter_lt_succ C x
  have hy1 := card_filter_lt_succ C y
  rw [if_pos (colEntry_mem hr)] at hv1
  rw [if_pos hx] at hx1
  rw [if_neg hy] at hy1
  have ia := lt_colEntry_iff hr x
  have ib := colEntry_lt_iff hr x
  have ic := lt_colEntry_iff hr y
  have id := colEntry_lt_iff hr y
  have hρk := card_filter_lt_lt hx hxy
  have f1 := colEntry_lt_iff hr' (colEntry C r)
  have f2 := colEntry_lt_iff hr' (colEntry C r + 1)
  have key : colEntry (insert y (C.erase x)) r = colEntry C r ↔
      (colEntry (insert y (C.erase x)) r < colEntry C r + 1 ∧
        ¬ colEntry (insert y (C.erase x)) r < colEntry C r) := by omega
  rw [key, f1, f2]
  split_ifs at e1 e2 <;> omega

/-- The condition for `p'_{(r,c)}`. Let `C' = (C \ {x}) ∪ {y}` with `x ∈ C`, `y ∉ C`, and
`r + 1 < |C|`. Then the entry of `C'` in row `r` is less than the entry of `C` in row `r + 1`
if and only if `r < ρ` or `k ≤ r + 1`, where `ρ = #{w ∈ C | w < x}` and
`k = #{w ∈ C | w < y}`. -/
theorem colEntry_insert_erase_lt_iff {C : Finset ℕ} {x y : ℕ} (hx : x ∈ C) (hy : y ∉ C)
    {r : ℕ} (hr : r + 1 < C.card) :
    colEntry (insert y (C.erase x)) r < colEntry C (r + 1) ↔
      r < (C.filter (· < x)).card ∨ (C.filter (· < y)).card ≤ r + 1 := by
  have hr' : r < (insert y (C.erase x)).card := by rw [card_insert_erase hx hy]; omega
  rw [colEntry_lt_iff hr']
  have e1 := card_filter_insert_erase hx hy (colEntry C (r + 1))
  have hv := card_filter_colEntry hr
  have hx1 := card_filter_lt_succ C x
  have hy1 := card_filter_lt_succ C y
  rw [if_pos hx] at hx1
  rw [if_neg hy] at hy1
  have ia := lt_colEntry_iff hr x
  have ic := lt_colEntry_iff hr y
  split_ifs at e1 <;> omega

/-- The telescoping product of the first case (the intersection of the classes has `d - 1`
elements). If `f r = g r` for `r < ρ`, `f ρ = E`, `g r = f (r + 1)` for `ρ ≤ r < d - 1` and
`g (d - 1) = M`, then `Π_{r < d} B(f r) / B(g r) = B(E) / B(M)`. -/
theorem prod_div_telescope {G : Type*} [CommGroup G] (B : ℕ → G) (f g : ℕ → ℕ) {d ρ E M : ℕ}
    (hρ : ρ < d) (h1 : ∀ r < ρ, f r = g r) (h2 : f ρ = E)
    (h3 : ∀ r, ρ ≤ r → r + 1 < d → g r = f (r + 1)) (h4 : g (d - 1) = M) :
    ∏ r ∈ Finset.range d, B (f r) / B (g r) = B E / B M := by
  obtain ⟨m, rfl⟩ : ∃ m, d = ρ + (m + 1) := ⟨d - ρ - 1, by omega⟩
  rw [Finset.prod_range_add,
    Finset.prod_eq_one (fun r hr => by rw [h1 r (Finset.mem_range.1 hr), div_self']), one_mul,
    Finset.prod_range_succ]
  have h5 : ∏ i ∈ Finset.range m, B (f (ρ + i)) / B (g (ρ + i)) =
      ∏ i ∈ Finset.range m, B (f (ρ + i)) / B (f (ρ + (i + 1))) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [h3 (ρ + i) (by omega) (by omega)]
    rfl
  have h6 : g (ρ + m) = M := by rw [← h4, show ρ + (m + 1) - 1 = ρ + m by omega]
  rw [h5, Finset.prod_range_div' (fun i => B (f (ρ + i))) m, h6, add_zero, h2,
    div_mul_div_cancel]

/-- The product of the second case (the union of the classes has `d + 1` elements). If
`f r = g r` for `r < d`, `r ≠ r₀`, and `f r₀ = E`, `g r₀ = M`, then
`Π_{r < d} B(f r) / B(g r) = B(E) / B(M)`. -/
theorem prod_div_single {G : Type*} [CommGroup G] (B : ℕ → G) (f g : ℕ → ℕ) {d r₀ E M : ℕ}
    (hr₀ : r₀ < d) (h1 : ∀ r < d, r ≠ r₀ → f r = g r) (h2 : f r₀ = E) (h3 : g r₀ = M) :
    ∏ r ∈ Finset.range d, B (f r) / B (g r) = B E / B M := by
  rw [Finset.prod_eq_single_of_mem r₀ (Finset.mem_range.2 hr₀), h2, h3]
  intro r hr hne
  rw [h1 r (Finset.mem_range.1 hr) hne, div_self']

/-- A column of index less than the number of columns is one of the columns. -/
theorem col_mem_cols_of_lt (Y : MWTab) {w : ℕ} (hw : w < Y.cols.length) : Y.col w ∈ Y.cols := by
  rw [col, List.getD_eq_getElem _ _ hw]
  exact List.getElem_mem hw

/-- **Lemma 3.1(b) of `mw_rule.tex`**, for two columns with the same number of entries. For
`c < c'` with `|C_{c'}| = |C_c|`, either `C_{c'} = C_c`, or `C_{c'}` is `C_c` with an entry `x`
replaced by an integer `y > x` (column condition, `eq_insert_erase_of_colCond`, and
semistandardness, `Semistandard.lt_of_col_eq_insert_erase`). -/
theorem col_eq_or_exchange {Y : MWTab} (hss : Y.Semistandard) (hC : Y.ColCond) {c c' : ℕ}
    (hcc' : c < c') (hcard : (Y.col c').card = (Y.col c).card) :
    Y.col c' = Y.col c ∨ ∃ x y, x ∈ Y.col c ∧ y ∉ Y.col c ∧ x < y ∧
      Y.col c' = insert y ((Y.col c).erase x) := by
  by_cases heq : Y.col c' = Y.col c
  · exact Or.inl heq
  right
  obtain ⟨x, hxC, hxC'⟩ : ∃ x ∈ Y.col c, x ∉ Y.col c' := by
    by_contra h
    push_neg at h
    exact heq (Finset.eq_of_subset_of_card_le h (le_of_eq hcard)).symm
  obtain ⟨y, hyC', hyC⟩ : ∃ y ∈ Y.col c', y ∉ Y.col c := by
    by_contra h
    push_neg at h
    exact heq (Finset.eq_of_subset_of_card_le h (le_of_eq hcard.symm))
  have h := Y.eq_insert_erase_of_colCond hC (Y.col_mem_cols hxC) (Y.col_mem_cols hyC') hxC hyC
    hyC' hxC'
  exact ⟨x, y, hxC, hyC, hss.lt_of_col_eq_insert_erase hcc' hxC hyC h, h⟩

/-- `p_{(r,c)}` as a count over the set `T` of columns of the block of `c` to the right of `c`. -/
theorem boxP_eq (Y : MWTab) (r c : ℕ) {T : Finset ℕ}
    (hT : T = (Finset.range Y.cols.length).filter
      fun c' => c < c' ∧ (Y.col c').card = (Y.col c).card) :
    Y.boxP r c = (T.filter fun c' => colEntry (Y.col c') r = colEntry (Y.col c) r).card := by
  rw [hT, Finset.filter_filter, boxP]
  congr 1
  apply Finset.filter_congr
  intro c' _
  exact and_assoc.symm

/-- `p'_{(r,c)}` as a count over the set `T` of columns of the block of `c` to the right of
`c`. -/
theorem boxP'_eq (Y : MWTab) (r c : ℕ) {T : Finset ℕ}
    (hT : T = (Finset.range Y.cols.length).filter
      fun c' => c < c' ∧ (Y.col c').card = (Y.col c).card) :
    Y.boxP' r c = (T.filter fun c' =>
      r + 1 < (Y.col c).card → colEntry (Y.col c') r < colEntry (Y.col c) (r + 1)).card := by
  rw [hT, Finset.filter_filter, boxP']
  congr 1
  apply Finset.filter_congr
  intro c' _
  exact and_assoc.symm

/-- `E` as a count over the set `T` of columns of the block of `c` to the right of `c`. -/
theorem colE_eq (Y : MWTab) (c : ℕ) {T : Finset ℕ}
    (hT : T = (Finset.range Y.cols.length).filter
      fun c' => c < c' ∧ (Y.col c').card = (Y.col c).card) :
    Y.colE c = (T.filter fun c' => Y.col c' = Y.col c).card := by
  rw [hT, Finset.filter_filter, colE]
  congr 1
  apply Finset.filter_congr
  intro c' _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by rw [h2]⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, h2⟩

end MWTab.PsiColumn

/-- **The column identity** (mw_rule.tex, proof of Lemma 13.1). For a semistandard tableau with the
column condition and a column `c`,
`Π_{r < |C_c|} b(p_{(r,c)}, 0) / b(p'_{(r,c)}, 0) = b(E, 0) / b(M, 0)`, in every commutative
group. -/
theorem MWTab.prod_boxes_column {G : Type*} [CommGroup G] {Y : MWTab} (hss : Y.Semistandard)
    (hC : Y.ColCond) (b : ℤ → ℕ → G) {c : ℕ} (hc : c < Y.cols.length) :
    ∏ r ∈ Finset.range (Y.col c).card, b (Y.boxP r c) 0 / b (Y.boxP' r c) 0 =
      b (Y.colE c) 0 / b (Y.colM c) 0 := by
  -- `T`: the columns of the block of `c` to the right of `c`, so `M = |T|`.
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range Y.cols.length).filter
      (fun c' => c < c' ∧ (Y.col c').card = (Y.col c).card) := ⟨_, rfl⟩
  have hM : Y.colM c = T.card := by rw [hT]; rfl
  have memT : ∀ c' ∈ T, c' < Y.cols.length ∧ c < c' ∧ (Y.col c').card = (Y.col c).card := by
    intro c' h
    rw [hT, Finset.mem_filter, Finset.mem_range] at h
    exact ⟨h.1, h.2⟩
  have hcls : ∀ c' ∈ T, Y.col c' = Y.col c ∨ ∃ x y, x ∈ Y.col c ∧ y ∉ Y.col c ∧ x < y ∧
      Y.col c' = insert y ((Y.col c).erase x) :=
    fun c' h => PsiColumn.col_eq_or_exchange hss hC (memT c' h).2.1 (memT c' h).2.2
  -- The two conditions for a column equal to `C_c`.
  have hEqP : ∀ r c', Y.col c' = Y.col c → colEntry (Y.col c') r = colEntry (Y.col c) r :=
    fun r c' h => by rw [h]
  have hEqP' : ∀ r c', Y.col c' = Y.col c →
      (r + 1 < (Y.col c).card → colEntry (Y.col c') r < colEntry (Y.col c) (r + 1)) :=
    fun r c' h hr => by rw [h]; exact PsiColumn.colEntry_lt_colEntry (Nat.lt_succ_self r) hr
  -- The two conditions for a column equal to `C_c` with `x` replaced by `y`.
  have hExP : ∀ r c' x y, x ∈ Y.col c → y ∉ Y.col c → x < y →
      Y.col c' = insert y ((Y.col c).erase x) → r < (Y.col c).card →
      (colEntry (Y.col c') r = colEntry (Y.col c) r ↔
        r < ((Y.col c).filter (· < x)).card ∨ ((Y.col c).filter (· < y)).card ≤ r) := by
    intro r c' x y hx hy hxy he hr
    rw [he]
    exact PsiColumn.colEntry_insert_erase_eq_iff hx hy hxy hr
  have hExP' : ∀ r c' x y, x ∈ Y.col c → y ∉ Y.col c →
      Y.col c' = insert y ((Y.col c).erase x) →
      ((r + 1 < (Y.col c).card → colEntry (Y.col c') r < colEntry (Y.col c) (r + 1)) ↔
        (r + 1 < (Y.col c).card →
          r < ((Y.col c).filter (· < x)).card ∨ ((Y.col c).filter (· < y)).card ≤ r + 1)) := by
    intro r c' x y hx hy he
    rw [he]
    exact imp_congr_right fun h => PsiColumn.colEntry_insert_erase_lt_iff hx hy h
  have hExNe : ∀ c' x y, y ∉ Y.col c → Y.col c' = insert y ((Y.col c).erase x) →
      Y.col c' ≠ Y.col c := by
    intro c' x y hy he heq
    apply hy
    rw [← heq, he]
    exact Finset.mem_insert_self _ _
  have hExk : ∀ x y, x ∈ Y.col c → x < y →
      ((Y.col c).filter (· < x)).card < ((Y.col c).filter (· < y)).card ∧
        ((Y.col c).filter (· < y)).card ≤ (Y.col c).card :=
    fun x y hx hxy => ⟨PsiColumn.card_filter_lt_lt hx hxy, Finset.card_filter_le _ _⟩
  by_cases hall : ∀ c' ∈ T, Y.col c' = Y.col c
  · -- Every column of the block to the right of `c` equals `C_c`, and `E = M`.
    have hE : Y.colE c = Y.colM c := by
      rw [PsiColumn.colE_eq Y c hT, hM, Finset.filter_true_of_mem hall]
    rw [hE, div_self']
    apply Finset.prod_eq_one
    intro r _
    rw [PsiColumn.boxP_eq Y r c hT, PsiColumn.boxP'_eq Y r c hT,
      Finset.filter_true_of_mem (fun c' h => hEqP r c' (hall c' h)),
      Finset.filter_true_of_mem (fun c' h => hEqP' r c' (hall c' h)), div_self']
  push_neg at hall
  obtain ⟨c1, hc1T, hc1ne⟩ := hall
  obtain ⟨x1, y1, hx1, hy1, hxy1, he1⟩ := (hcls c1 hc1T).resolve_left hc1ne
  have hd : 1 ≤ (Y.col c).card := Finset.card_pos.2 ⟨x1, hx1⟩
  -- `S`: the classes of the block at `c` and to its right.
  obtain ⟨S, hS⟩ : ∃ S : Finset (Finset ℕ), S = insert (Y.col c) (T.image Y.col) := ⟨_, rfl⟩
  have hCS : Y.col c ∈ S := by rw [hS]; exact Finset.mem_insert_self _ _
  have hTS : ∀ c' ∈ T, Y.col c' ∈ S := fun c' h => by
    rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
  have hSm : ∀ A ∈ S, A ∈ Y.cols ∧ A.card = (Y.col c).card := by
    intro A hA
    rw [hS] at hA
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact ⟨PsiColumn.col_mem_cols_of_lt Y hc, rfl⟩
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hA
      exact ⟨PsiColumn.col_mem_cols_of_lt Y (memT c' hc').1, (memT c' hc').2.2⟩
  have h2 : 2 ≤ S.card :=
    Finset.one_lt_card.2 ⟨Y.col c, hCS, Y.col c1, hTS c1 hc1T, fun h => hc1ne h.symm⟩
  have hdiff : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ B).card = 1 := by
    intro A hA B hB hAB
    obtain ⟨hAm, hAc⟩ := hSm A hA
    obtain ⟨hBm, hBc⟩ := hSm B hB
    rcases hC A hAm B hBm with h | h | ⟨_, h⟩
    · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)) hAB
    · exact absurd (Finset.eq_of_subset_of_card_le h (by omega)).symm hAB
    · exact h
  rcases matveev_wei_2301_06500v1_prop_1_6_card_inter_or_card_union S h2 (fun A hA => (hSm A hA).2) hdiff with hK | hU
  · -- The intersection of the classes has `d - 1` elements: every column of `T` other than
    -- `C_c` is `C_c` with the same entry `x0` replaced.
    have hKC : (S.sup id).filter (fun z => ∀ A ∈ S, z ∈ A) ⊆ Y.col c :=
      fun z hz => (Finset.mem_filter.1 hz).2 _ hCS
    have hCK : (Y.col c \ (S.sup id).filter (fun z => ∀ A ∈ S, z ∈ A)).card = 1 := by
      rw [Finset.card_sdiff_of_subset hKC, hK]
      omega
    obtain ⟨x0, hx0⟩ := Finset.card_eq_one.1 hCK
    have hxeq : ∀ c' ∈ T, ∀ x y, x ∈ Y.col c → y ∉ Y.col c →
        Y.col c' = insert y ((Y.col c).erase x) → x = x0 := by
      intro c' hc' x y hx hy he
      have hxK : x ∉ (S.sup id).filter (fun z => ∀ A ∈ S, z ∈ A) := by
        intro hxK
        have hx' := (Finset.mem_filter.1 hxK).2 (Y.col c') (hTS c' hc')
        rw [he] at hx'
        rcases Finset.mem_insert.1 hx' with h | h
        · exact hy (h ▸ hx)
        · exact Finset.notMem_erase x _ h
      have hmem : x ∈ Y.col c \ (S.sup id).filter (fun z => ∀ A ∈ S, z ∈ A) :=
        Finset.mem_sdiff.2 ⟨hx, hxK⟩
      rw [hx0] at hmem
      exact Finset.mem_singleton.1 hmem
    obtain rfl := hxeq c1 hc1T x1 y1 hx1 hy1 he1
    -- `x1` is in row `ρ = #{w ∈ C_c | w < x1}` of `C_c`.
    have hρd : ((Y.col c).filter (· < x1)).card < (Y.col c).card := by
      have := hExk x1 y1 hx1 hxy1
      omega
    refine PsiColumn.prod_div_telescope (fun m : ℕ => b m 0) (fun r => Y.boxP r c)
      (fun r => Y.boxP' r c) (E := Y.colE c) (M := Y.colM c) hρd ?_ ?_ ?_ ?_
    · -- `p_{(r,c)} = p'_{(r,c)}` for `r < ρ`.
      intro r hr
      rw [PsiColumn.boxP_eq Y r c hT, PsiColumn.boxP'_eq Y r c hT]
      congr 1
      apply Finset.filter_congr
      intro c' hc'
      rcases hcls c' hc' with heq | ⟨x, y, hx, hy, hxy, he⟩
      · exact ⟨fun _ => hEqP' r c' heq, fun _ => hEqP r c' heq⟩
      · obtain rfl := hxeq c' hc' x y hx hy he
        have hk := hExk x y hx hxy
        rw [hExP r c' x y hx hy hxy he (by omega), hExP' r c' x y hx hy he]
        omega
    · -- `p_{(ρ,c)} = E`.
      rw [PsiColumn.boxP_eq Y _ c hT, PsiColumn.colE_eq Y c hT]
      congr 1
      apply Finset.filter_congr
      intro c' hc'
      rcases hcls c' hc' with heq | ⟨x, y, hx, hy, hxy, he⟩
      · exact ⟨fun _ => heq, fun _ => hEqP _ c' heq⟩
      · obtain rfl := hxeq c' hc' x y hx hy he
        have hk := hExk x y hx hxy
        rw [hExP _ c' x y hx hy hxy he hρd]
        constructor
        · intro h
          omega
        · intro h
          exact absurd h (hExNe c' x y hy he)
    · -- `p'_{(r,c)} = p_{(r+1,c)}` for `ρ ≤ r < d - 1`.
      intro r hr1 hr2
      rw [PsiColumn.boxP'_eq Y r c hT, PsiColumn.boxP_eq Y (r + 1) c hT]
      congr 1
      apply Finset.filter_congr
      intro c' hc'
      rcases hcls c' hc' with heq | ⟨x, y, hx, hy, hxy, he⟩
      · exact ⟨fun _ => hEqP _ c' heq, fun _ => hEqP' r c' heq⟩
      · obtain rfl := hxeq c' hc' x y hx hy he
        have hk := hExk x y hx hxy
        rw [hExP (r + 1) c' x y hx hy hxy he hr2, hExP' r c' x y hx hy he]
        omega
    · -- `p'_{(d-1,c)} = M`.
      rw [PsiColumn.boxP'_eq Y _ c hT, hM]
      congr 1
      apply Finset.filter_true_of_mem
      intro c' _ h
      omega
  · -- The union of the classes has `d + 1` elements: every column of `T` other than `C_c` is
    -- `C_c` with an entry replaced by the same integer `y0`.
    have hCU : Y.col c ⊆ S.sup id := fun z hz => Finset.mem_sup.2 ⟨Y.col c, hCS, hz⟩
    have hUC : (S.sup id \ Y.col c).card = 1 := by
      rw [Finset.card_sdiff_of_subset hCU, hU]
      omega
    obtain ⟨y0, hy0⟩ := Finset.card_eq_one.1 hUC
    have hyeq : ∀ c' ∈ T, ∀ x y, y ∉ Y.col c →
        Y.col c' = insert y ((Y.col c).erase x) → y = y0 := by
      intro c' hc' x y hy he
      have hyU : y ∈ S.sup id :=
        Finset.mem_sup.2 ⟨Y.col c', hTS c' hc', by rw [he]; exact Finset.mem_insert_self _ _⟩
      have hmem : y ∈ S.sup id \ Y.col c := Finset.mem_sdiff.2 ⟨hyU, hy⟩
      rw [hy0] at hmem
      exact Finset.mem_singleton.1 hmem
    obtain rfl := hyeq c1 hc1T x1 y1 hy1 he1
    -- `y1` is in row `r₀ = k - 1` of the other columns, with `k = #{w ∈ C_c | w < y1}`.
    have hk1 := hExk x1 y1 hx1 hxy1
    refine PsiColumn.prod_div_single (fun m : ℕ => b m 0) (fun r => Y.boxP r c)
      (fun r => Y.boxP' r c) (r₀ := ((Y.col c).filter (· < y1)).card - 1) (E := Y.colE c)
      (M := Y.colM c) (by omega) ?_ ?_ ?_
    · -- `p_{(r,c)} = p'_{(r,c)}` for `r ≠ r₀`.
      intro r hr hne
      rw [PsiColumn.boxP_eq Y r c hT, PsiColumn.boxP'_eq Y r c hT]
      congr 1
      apply Finset.filter_congr
      intro c' hc'
      rcases hcls c' hc' with heq | ⟨x, y, hx, hy, hxy, he⟩
      · exact ⟨fun _ => hEqP' r c' heq, fun _ => hEqP r c' heq⟩
      · obtain rfl := hyeq c' hc' x y hy he
        have hk := hExk x y hx hxy
        rw [hExP r c' x y hx hy hxy he hr, hExP' r c' x y hx hy he]
        omega
    · -- `p_{(r₀,c)} = E`.
      rw [PsiColumn.boxP_eq Y _ c hT, PsiColumn.colE_eq Y c hT]
      congr 1
      apply Finset.filter_congr
      intro c' hc'
      rcases hcls c' hc' with heq | ⟨x, y, hx, hy, hxy, he⟩
      · exact ⟨fun _ => heq, fun _ => hEqP _ c' heq⟩
      · obtain rfl := hyeq c' hc' x y hy he
        have hk := hExk x y hx hxy
        rw [hExP _ c' x y hx hy hxy he (by omega)]
        constructor
        · intro h
          omega
        · intro h
          exact absurd h (hExNe c' x y hy he)
    · -- `p'_{(r₀,c)} = M`.
      rw [PsiColumn.boxP'_eq Y _ c hT, hM]
      congr 1
      apply Finset.filter_true_of_mem
      intro c' hc'
      rcases hcls c' hc' with heq | ⟨x, y, hx, hy, hxy, he⟩
      · exact hEqP' _ c' heq
      · obtain rfl := hyeq c' hc' x y hy he
        have hk := hExk x y hx hxy
        rw [hExP' _ c' x y hx hy he]
        intro _
        omega
