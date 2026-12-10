import StanleyConj.MWPsiBox
import StanleyConj.MWPsiColumn

/-!
# Lemma 13.1 and Theorem 1.4 of Matveev–Wei as printed

This file shows that the ψ-weight `psiTab` of a semistandard tableau with the column condition is
the product over blocks `psiBlocks`, from the box identity (`MWPsiBox.lean`) and the column
identity (`MWPsiColumn.lean`). With the pair form `pair_form` of the Macdonald coefficient, this
gives Theorem 1.4 of Matveev–Wei as printed, with the ψ-weight as the first factor.

**Sources.**
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Theorem 1.4.
* `mw_rule.tex` (version of 5 December 2026), Lemma 13.1 (the ψ-weight as a product over blocks)
  and Theorem 2.13 (`pair_form`). Ours.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.24)(iv),
  (6.24)(i), (4.9) and (4.15), the four results that `pair_form` uses.

* `MWTab.prod_columns_eq_psiBlocks` (end of the proof of Lemma 13.1 of `mw_rule.tex`): over the
  columns of a block with `m` columns, `M` runs through `0, …, m - 1`, and over the columns of a
  class with `e` columns, `E` runs through `0, …, e - 1`, so `Π_c b(E, 0) / b(M, 0)` is
  `psiBlocks b`. No hypothesis on the tableau is needed.
* `MWTab.psiTab_eq_psiBlocks`: Lemma 13.1 from equation (13.1) on, from the box identity, the
  column identity and the block product.
* `matveev_wei_2301_06500v1_thm_1_4_as_printed_of_macdonald_pieri_rules`: Theorem 1.4 of
  Matveev–Wei as printed, from `pair_form`, `MWTab.mwProd_eq_pairProd` and
  `MWTab.psiTab_eq_psiBlocks`. For `b = macB` in `ℚ(q,t)` the identity is used through the units
  (`macBUnit`).
-/

open YoungDiagram SymFun StanleyDiagram

namespace MWTab.PsiMain

open Finset

/-- For a finite set `F` of naturals, `c ↦ #{c' ∈ F : c < c'}` is a bijection from `F` onto
`range #F`, so `Π_{c ∈ F} h(#{c' ∈ F : c < c'}) = Π_{a < #F} h(a)`. -/
theorem prod_card_filter_gt {G : Type*} [CommMonoid G] (F : Finset ℕ) (h : ℕ → G) :
    ∏ c ∈ F, h (F.filter (c < ·)).card = ∏ a ∈ range F.card, h a := by
  have hlt : ∀ c ∈ F, (F.filter (c < ·)).card < F.card := fun c hc =>
    card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).2 ⟨c, hc, by simp⟩)
  have key : ∀ c₁ ∈ F, ∀ c₂ ∈ F, c₁ < c₂ →
      (F.filter (c₂ < ·)).card < (F.filter (c₁ < ·)).card := by
    intro c₁ _ c₂ hc₂ h12
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨c₂, by simp [hc₂, h12], by simp⟩
    · intro x hx
      simp only [mem_filter] at hx ⊢
      exact ⟨hx.1, h12.trans hx.2⟩
  have hinj : ∀ c₁ ∈ F, ∀ c₂ ∈ F,
      (F.filter (c₁ < ·)).card = (F.filter (c₂ < ·)).card → c₁ = c₂ := by
    intro c₁ h₁ c₂ h₂ heq
    rcases lt_trichotomy c₁ c₂ with h | h | h
    · exact absurd heq (key c₁ h₁ c₂ h₂ h).ne'
    · exact h
    · exact absurd heq (key c₂ h₂ c₁ h₁ h).ne
  have himage : F.image (fun c => (F.filter (c < ·)).card) = range F.card := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
      exact mem_range.2 (hlt c hc)
    · rw [card_range, card_image_of_injOn hinj]
  rw [← himage, prod_image hinj]

/-- For a function `K` on `range n`, with `m(c) = #{c' < n : c < c', K c' = K c}`:
`Π_{c < n} h(m(c)) = Π_k Π_{a < #{c < n : K c = k}} h(a)`, over the values `k` of `K`. -/
theorem prod_rank {G : Type*} [CommMonoid G] {β : Type*} [DecidableEq β] (n : ℕ) (K : ℕ → β)
    (h : ℕ → G) :
    ∏ c ∈ range n, h ((range n).filter fun c' => c < c' ∧ K c' = K c).card =
      ∏ k ∈ (range n).image K, ∏ a ∈ range ((range n).filter fun c => K c = k).card, h a := by
  rw [← prod_fiberwise_of_maps_to (g := K) (t := (range n).image K)
    (fun c hc => mem_image_of_mem K hc)]
  refine prod_congr rfl fun k _ => ?_
  rw [← prod_card_filter_gt]
  refine prod_congr rfl fun c hc => ?_
  rw [mem_filter] at hc
  congr 2
  rw [filter_filter]
  refine filter_congr fun c' _ => ?_
  rw [hc.2]
  exact and_comm

/-- The number of indices `c` of a list whose entry satisfies `p` is `countP p`. -/
theorem card_filter_getD {α : Type*} (l : List α) (d : α) (p : α → Prop) [DecidablePred p] :
    ((range l.length).filter fun c => p (l.getD c d)).card = l.countP (fun x => decide (p x)) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [card_filter, List.length_cons, sum_range_succ', List.countP_cons, ← ih, card_filter]
    simp

/-- Over `range m`, the terms with `a < e` give the product over `range e`, when `e ≤ m`. -/
theorem prod_range_ite_lt {G : Type*} [CommMonoid G] (h : ℕ → G) {e m : ℕ} (hle : e ≤ m) :
    ∏ a ∈ range m, (if a < e then h a else 1) = ∏ a ∈ range e, h a := by
  rw [← prod_filter]
  congr 1
  ext a
  simp only [mem_filter, mem_range]
  omega

/-- The columns `C_c`, for `c` less than the number of columns, are the elements of the list of
columns. -/
theorem image_col (Y : MWTab) : (range Y.cols.length).image Y.col = Y.cols.toFinset := by
  ext S
  simp only [mem_image, mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [col, List.getD_eq_getElem _ _ hc]
    exact List.getElem_mem hc
  · intro hS
    obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 hS
    exact ⟨c, hc, by rw [col, List.getD_eq_getElem _ _ hc]⟩

/-- The lengths `|C_c|`, for `c` less than the number of columns, are the column lengths that
occur. -/
theorem image_card_col (Y : MWTab) :
    (range Y.cols.length).image (fun c => (Y.col c).card) = Y.lengths := by
  rw [show (fun c => (Y.col c).card) = Finset.card ∘ Y.col from rfl, ← image_image, image_col]
  ext L
  simp [lengths]

/-- The number of columns of length `L` is the number of columns of the block of length `L`. -/
theorem card_filter_card_col (Y : MWTab) (L : ℕ) :
    ((range Y.cols.length).filter fun c => (Y.col c).card = L).card = (Y.block L).length := by
  rw [block, ← List.countP_eq_length_filter]
  exact card_filter_getD Y.cols ∅ (fun C => C.card = L)

/-- For a set `S` with `L` elements, the number of columns equal to `S` is the number of times
`S` occurs in the block of length `L`. -/
theorem card_filter_col (Y : MWTab) {L : ℕ} {S : Finset ℕ} (hS : S.card = L) :
    ((range Y.cols.length).filter fun c => Y.col c = S).card = (Y.block L).count S := by
  rw [block, List.count_filter (by simpa using hS)]
  exact card_filter_getD Y.cols ∅ (fun C => C = S)

/-- `bigClasses L a` has as many elements as the set of classes of the block of length `L` with
more than `a` columns. -/
theorem card_bigClasses (Y : MWTab) (L a : ℕ) :
    ((Y.block L).toFinset.filter fun S => a < (Y.block L).count S).card =
      (Y.bigClasses L a).length := by
  rw [bigClasses, ← List.toFinset_card_of_nodup ((List.nodup_dedup _).filter _),
    List.toFinset_filter]
  have e : (Y.block L).dedup.toFinset = (Y.block L).toFinset := by
    ext S
    simp [List.mem_dedup]
  rw [e]
  simp only [decide_eq_true_eq]

/-- Over the columns of a block with `m` columns, `M` takes each value `0, …, m - 1` once:
`Π_c h(M_c) = Π_L Π_{a < |block L|} h(a)`. -/
theorem prod_colM {G : Type*} [CommMonoid G] (Y : MWTab) (h : ℕ → G) :
    ∏ c ∈ range Y.cols.length, h (Y.colM c) =
      ∏ L ∈ Y.lengths, ∏ a ∈ range (Y.block L).length, h a := by
  unfold colM
  rw [prod_rank Y.cols.length (fun c => (Y.col c).card) h, image_card_col]
  exact prod_congr rfl fun L _ => by rw [card_filter_card_col]

/-- Over the columns of a class with `e` columns, `E` takes each value `0, …, e - 1` once:
`Π_c h(E_c) = Π_L Π_{a < |block L|} h(a)^{s_a}`, with `s_a` the length of `bigClasses L a`. -/
theorem prod_colE {G : Type*} [CommMonoid G] (Y : MWTab) (h : ℕ → G) :
    ∏ c ∈ range Y.cols.length, h (Y.colE c) =
      ∏ L ∈ Y.lengths, ∏ a ∈ range (Y.block L).length, h a ^ (Y.bigClasses L a).length := by
  unfold colE
  rw [prod_rank Y.cols.length Y.col h, image_col,
    ← prod_fiberwise_of_maps_to (g := Finset.card) (t := Y.lengths)
      (fun S hS => List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_toFinset.1 hS)))]
  refine prod_congr rfl fun L _ => ?_
  have e1 : Y.cols.toFinset.filter (fun S => S.card = L) = (Y.block L).toFinset := by
    rw [block, List.toFinset_filter]
    simp
  rw [e1]
  calc _ = ∏ S ∈ (Y.block L).toFinset, ∏ a ∈ range (Y.block L).length,
          (if a < (Y.block L).count S then h a else 1) := by
        refine prod_congr rfl fun S hS => ?_
        have hSL : S.card = L := by
          have := (List.mem_filter.1 (List.mem_toFinset.1 hS)).2
          simpa using this
        rw [card_filter_col Y hSL, prod_range_ite_lt h List.count_le_length]
    _ = ∏ a ∈ range (Y.block L).length, ∏ S ∈ (Y.block L).toFinset,
          (if a < (Y.block L).count S then h a else 1) := prod_comm
    _ = _ := prod_congr rfl fun a _ => by rw [← prod_filter, prod_const, card_bigClasses]

end MWTab.PsiMain

open MWTab.PsiMain in
/-- **The block product** (end of the proof of Lemma 13.1 of mw_rule.tex).
`Π_c b(E, 0) / b(M, 0) = psiBlocks b` for every tableau, in every commutative group. -/
theorem MWTab.prod_columns_eq_psiBlocks {G : Type*} [CommGroup G] (Y : MWTab) (b : ℤ → ℕ → G) :
    ∏ c ∈ Finset.range Y.cols.length, b (Y.colE c) 0 / b (Y.colM c) 0 = Y.psiBlocks b := by
  rw [Finset.prod_div_distrib, prod_colE Y (fun a : ℕ => b a 0), prod_colM Y (fun a : ℕ => b a 0),
    psiBlocks, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun L _ => ?_
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [zpow_sub_one, zpow_natCast, div_eq_mul_inv]

/-- **mw_rule.tex, Lemma 13.1, from equation (13.1) on.** For a semistandard tableau whose
columns satisfy the column condition, the ψ-weight of the tableau is the product over blocks:
`psiTab b = psiBlocks b`, for every commutative group `G` and every `b`. -/
theorem MWTab.psiTab_eq_psiBlocks {G : Type*} [CommGroup G] {Y : MWTab} (hss : Y.Semistandard)
    (hC : Y.ColCond) (b : ℤ → ℕ → G) : Y.psiTab b = Y.psiBlocks b := by
  rw [MWTab.psiTab_eq_prod_boxes hss hC b, ← Y.prod_columns_eq_psiBlocks b]
  exact Finset.prod_congr rfl fun c hc => MWTab.prod_boxes_column hss hC b (Finset.mem_range.1 hc)

namespace MWTab.PsiMain

/-- The value in `ℚ(q,t)` of `psiTab macBUnit` is `psiTab macB`: every argument `(A, l)` of `b`
in `psiTab` has `A ≥ 0`. -/
theorem val_psiTab_macBUnit (Y : MWTab) :
    ((Y.psiTab macBUnit : QQtˣ) : QQt) = Y.psiTab macB := by
  unfold MWTab.psiTab
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  split_ifs with hlt
  · rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    split_ifs
    · exact Units.val_one
    · rw [Units.val_div_eq_div_val, val_macBUnit (macB_ne_zero (Or.inl ?_)),
        val_macBUnit (macB_ne_zero (Or.inl ?_))]
      · unfold MWTab.armLt
        omega
      · unfold MWTab.armLt
        omega
  · exact Units.val_one

end MWTab.PsiMain

/-- **Matveev–Wei, arXiv:2301.06500v1, Theorem 1.4, as printed.** Let the columns of `Y` be those
of a semistandard tableau of shape `ν` (`hnu`) and content `λ - μ` (`hlam`) that satisfy the
column condition. Then the coefficient of `P_λ` in `P_μ P_ν` is `psiTab macB · mwProd Y μ`, the
ψ-weight of the tableau times the product of their formula (1.4).
The printed hypothesis `K_{ν,λ-μ} = 1` is replaced by the column condition of their
Proposition 1.3 (in the symmetric form of `MWTab.ColCond`), which that proposition shows to be
equivalent to it. Proposition 1.3 is not used here. The four results of Macdonald's book that
`pair_form` uses are hypotheses: VI (6.24)(iv), VI (6.24)(i), VI (4.9) and VI (4.15) for `r = 1`.
Proof: `pair_form`, `MWTab.mwProd_eq_pairProd` and `MWTab.psiTab_eq_psiBlocks`. -/
theorem matveev_wei_2301_06500v1_thm_1_4_as_printed_of_macdonald_pieri_rules (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) (hH : macdonald1995_vi_eq_6_24_i_horizontal_pieri) (hP1 : macdonald1995_vi_eq_4_9_one_row)
    (hE : macdonald1995_vi_eq_4_15_d1_eigenvalue) (P : YoungDiagram → SymFun QQt) (hP : IsMacdonaldP macQ macT P)
    (Y : MWTab) (hss : Y.Semistandard) (hC : Y.ColCond) (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    macPCoeff macQ macT P (P μ * P ν) lam = Y.psiTab macB * Y.mwProd μ := by
  rw [pair_form hV hH hP1 hE P hP Y hC μ ν lam hlam hnu, Y.mwProd_eq_pairProd hss hC μ lam hlam,
    ← MWTab.PsiMain.val_psiTab_macBUnit, MWTab.psiTab_eq_psiBlocks hss hC,
    MWTab.val_psiBlocks_macBUnit]
