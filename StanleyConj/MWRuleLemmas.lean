import StanleyConj.MWRule

/-!
# Small lemmas for the rule of Matveev–Wei

Elementary lemmas on the tableau `Y` and on the value and weight of a Stanley diagram, used for
the rule of `StanleyConj/MWRule.lean` in `MWRulePartA.lean`, `MWRulePartB.lean` and
`MWRuleSpec.lean`. Rows and columns are numbered from `0`. For the columns of a tableau `Y`,
`Y.N j k` is the number of columns that contain `k` and not `j`, and `Y.chi j` is the number of
columns that contain `j`.

**Sources.**
* `matveev_wei_notes.md` (`stanley/hidden_structure_2/`, notes of 5 December 2026), §10.1 to
  §10.4. Ours. Below, "note §n" means `matveev_wei_notes.md` §n.
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Proposition 1.3, for the column condition
  `MWTab.ColCond` (defined in `MWRule.lean`) that (X), (T1) and (T2) assume.

* (V) `StanleyDiagram.weight_ofPreds`, `StanleyDiagram.value_ofPreds`: the weight and the value
  of the diagram whose cells in state U are given by three predicates, relative to the diagram
  with every cell in state L (note §10.1, last bullet). `MWTab.ruleDiagram_eq_ofPreds`: the
  diagram of the rule is of this form.
* (S) `MWTab.size_lam_eq`: `|λ| = |μ| + |ν|`.
* (C1) `MWTab.chi_add_N`: `chi k + N k j = chi j + N j k`.
* (C2) `MWTab.rowLen_succ_add_N_le`: `λ_{j+1} + N (j+1) j ≤ λ_j`, from the row gaps.
* (X) `MWTab.eq_insert_erase_of_colCond`: if a column `C` contains `x` and not `y`, and a column
  `D` contains `y` and not `x`, then `D` is `C` with `x` replaced by `y`.
* (T1) `MWTab.N_le_N_succ_add` and (T2) `MWTab.N_succ_le_N_add`: the two inequalities of note
  §10.4, Step 3. Both are instances of `MWTab.N_le_N_add_chi_sub`.
* (D) `MWTab.classEntry_inj`: for a list of pairwise different sets, any two different members of
  which differ in one element, the element `p_i` of `S_i \ S_{i+1}` determines `i`.
  `MWTab.classPair_eq_of_mem_sdiff` is the same statement for the pairs of consecutive members.
-/

open YoungDiagram StanleyDiagram

/-! ## (V) Value and weight relative to the diagram with every cell in state L -/

namespace StanleyDiagram

/-- The diagram for `(μ, ν; λ)` in which a cell of `μ`, `ν`, `λ` is in state U exactly when it
satisfies `Pμ`, `Pν`, `Plam`, and every other cell is in state L. -/
def ofPreds (μ ν lam : YoungDiagram) (Pμ Pν Plam : ℕ × ℕ → Prop) [DecidablePred Pμ]
    [DecidablePred Pν] [DecidablePred Plam] : StanleyDiagram μ ν lam :=
  (fun c => if Pμ c.1 then .U else .L, fun c => if Pν c.1 then .U else .L,
    fun c => if Plam c.1 then .U else .L)

/-- The state function with state U exactly at the cells that satisfy `P` has
`#{c ∈ X : P c}` cells in state U. -/
lemma numU_ite {X : Finset (ℕ × ℕ)} (P : ℕ × ℕ → Prop) [DecidablePred P] :
    numU (fun c : X => if P c.1 then HookState.U else HookState.L) = (X.filter P).card := by
  unfold numU
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_coe_sort X]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : P c.1 <;> simp [h]

/-- **(V), weight.** The weight of `ofPreds μ ν lam Pμ Pν Plam` is
`|μ| + |ν| - |λ| + #{c ∈ λ : Plam c} - #{c ∈ μ : Pμ c} - #{c ∈ ν : Pν c}`. -/
theorem weight_ofPreds (μ ν lam : YoungDiagram) (Pμ Pν Plam : ℕ × ℕ → Prop) [DecidablePred Pμ]
    [DecidablePred Pν] [DecidablePred Plam] :
    weight (ofPreds μ ν lam Pμ Pν Plam) =
      ((μ.size : ℤ) + ν.size - lam.size) + (lam.cells.filter Plam).card -
        (μ.cells.filter Pμ).card - (ν.cells.filter Pν).card := by
  have h1 := numU_add_numL (ofPreds μ ν lam Pμ Pν Plam).1
  have h2 := numU_add_numL (ofPreds μ ν lam Pμ Pν Plam).2.1
  have h3 := numU_add_numL (ofPreds μ ν lam Pμ Pν Plam).2.2
  simp only [ofPreds, numU_ite] at h1 h2 h3
  simp only [weight, ofPreds, YoungDiagram.size]
  omega

lemma hookOf_ite {G : Type*} (hU hL : ℕ → ℕ → G) (P : Prop) [Decidable P] (σ : YoungDiagram)
    (c : ℕ × ℕ) :
    hookOf hU hL (if P then HookState.U else HookState.L) σ c =
      if P then hU (σ.arm c) (σ.leg c) else hL (σ.arm c) (σ.leg c) := by
  split_ifs <;> rfl

lemma hookOf_flip_ite {G : Type*} (hU hL : ℕ → ℕ → G) (P : Prop) [Decidable P]
    (σ : YoungDiagram) (c : ℕ × ℕ) :
    hookOf hU hL (if P then HookState.U else HookState.L).flip σ c =
      if P then hL (σ.arm c) (σ.leg c) else hU (σ.arm c) (σ.leg c) := by
  split_ifs <;> rfl

variable {G : Type*} [CommGroup G]

lemma prod_ite_eq_div (X : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (f g : ℕ × ℕ → G) :
    ∏ c : X, (if P c.1 then f c.1 else g c.1) = (∏ c ∈ X, g c) / ∏ c ∈ X.filter P, g c / f c := by
  rw [Finset.prod_coe_sort X (fun c => if P c then f c else g c), Finset.prod_filter,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases h : P c <;> simp [h]

lemma prod_ite_eq_mul (X : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (f g : ℕ × ℕ → G) :
    ∏ c : X, (if P c.1 then f c.1 else g c.1) = (∏ c ∈ X, g c) * ∏ c ∈ X.filter P, f c / g c := by
  rw [Finset.prod_coe_sort X (fun c => if P c then f c else g c), Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases h : P c <;> simp [h]

/-- **(V), value.** For hooks `hU`, `hL` in a commutative group, as functions of (arm, leg), the
value of `ofPreds μ ν lam Pμ Pν Plam` is the value `Π_μ hL · Π_ν hL · Π_λ hU` of the diagram with
every cell in state L, times the product of `b = hL / hU` over the cells of `λ` in state U,
divided by the product of `b` over the cells of `μ` and of `ν` in state U. -/
theorem value_ofPreds (hU hL : ℕ → ℕ → G) (μ ν lam : YoungDiagram) (Pμ Pν Plam : ℕ × ℕ → Prop)
    [DecidablePred Pμ] [DecidablePred Pν] [DecidablePred Plam] :
    value (hookOf hU hL) (ofPreds μ ν lam Pμ Pν Plam) =
      (∏ c ∈ μ.cells, hL (μ.arm c) (μ.leg c)) * (∏ c ∈ ν.cells, hL (ν.arm c) (ν.leg c)) *
        (∏ c ∈ lam.cells, hU (lam.arm c) (lam.leg c)) *
        ((∏ c ∈ lam.cells.filter Plam, hL (lam.arm c) (lam.leg c) / hU (lam.arm c) (lam.leg c)) /
          ((∏ c ∈ μ.cells.filter Pμ, hL (μ.arm c) (μ.leg c) / hU (μ.arm c) (μ.leg c)) *
            (∏ c ∈ ν.cells.filter Pν, hL (ν.arm c) (ν.leg c) / hU (ν.arm c) (ν.leg c)))) := by
  simp only [value, ofPreds, hookOf_ite, hookOf_flip_ite]
  rw [prod_ite_eq_div μ.cells Pμ (fun c => hU (μ.arm c) (μ.leg c))
      (fun c => hL (μ.arm c) (μ.leg c)),
    prod_ite_eq_div ν.cells Pν (fun c => hU (ν.arm c) (ν.leg c))
      (fun c => hL (ν.arm c) (ν.leg c)),
    prod_ite_eq_mul lam.cells Plam (fun c => hL (lam.arm c) (lam.leg c))
      (fun c => hU (lam.arm c) (lam.leg c))]
  simp only [div_eq_mul_inv, mul_inv]
  ac_rfl

end StanleyDiagram

namespace MWTab

/-- The diagram of the rule is `ofPreds` of the predicates of the rule: a cell of `μ` is in
state U when it is in Part A and is not put back by Part B, a cell of `ν` when Part B names it,
and a cell of `λ` when it is in Part A or is named by Part B. -/
theorem ruleDiagram_eq_ofPreds (Y : MWTab) (μ ν lam : YoungDiagram) :
    Y.ruleDiagram μ ν lam =
      ofPreds μ ν lam (fun c => Y.PartAMu μ lam c ∧ ¬ Y.PartBMu μ lam c) (Y.PartBNu ν)
        (fun c => Y.PartALam μ lam c ∨ Y.PartBLam lam c) :=
  rfl

/-! ## Counting columns -/

lemma length_filter_cons {α : Type*} (p : α → Bool) (a : α) (l : List α) :
    ((a :: l).filter p).length = (l.filter p).length + if p a then 1 else 0 := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_cons]

/-- One count of columns is at most the sum of two others when this holds column by column. -/
lemma length_filter_le_add {α : Type*} (l : List α) (p r s : α → Bool)
    (h : ∀ a ∈ l, (if p a then 1 else 0) ≤ (if r a then 1 else 0) + if s a then 1 else 0) :
    (l.filter p).length ≤ (l.filter r).length + (l.filter s).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [length_filter_cons p, length_filter_cons r, length_filter_cons s]
    omega

/-- A sum of two counts of columns is at most the sum of two others when this holds column by
column. -/
lemma length_filter_add_le {α : Type*} (l : List α) (p q r s : α → Bool)
    (h : ∀ a ∈ l, (if p a then 1 else 0) + (if q a then 1 else 0) ≤
      (if r a then 1 else 0) + if s a then 1 else 0) :
    (l.filter p).length + (l.filter q).length ≤ (l.filter r).length + (l.filter s).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [length_filter_cons p, length_filter_cons q, length_filter_cons r, length_filter_cons s]
    omega

/-- A sum of two counts of columns equals the sum of two others when this holds column by
column. -/
lemma length_filter_add_eq {α : Type*} (l : List α) (p q r s : α → Bool)
    (h : ∀ a ∈ l, (if p a then 1 else 0) + (if q a then 1 else 0) =
      (if r a then 1 else 0) + if s a then 1 else 0) :
    (l.filter p).length + (l.filter q).length = (l.filter r).length + (l.filter s).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [length_filter_cons p, length_filter_cons q, length_filter_cons r, length_filter_cons s]
    omega

/-- A sum over `i ∈ s` of counts of columns, column by column. -/
lemma sum_length_filter {α ι : Type*} (l : List α) (s : Finset ι) (p : ι → α → Bool) :
    ∑ i ∈ s, (l.filter (p i)).length = (l.map fun a => (s.filter fun i => p i a).card).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [length_filter_cons, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons,
      Finset.card_filter]
    exact add_comm _ _

/-! ## (S) Sizes -/

end MWTab

namespace YoungDiagram

/-- `|μ| = μ_0 + ⋯ + μ_{n-1}` for every `n` at least the length of `μ`. -/
theorem size_eq_sum_range (μ : YoungDiagram) {n : ℕ} (hn : μ.colLen 0 ≤ n) :
    μ.size = ∑ i ∈ Finset.range n, μ.rowLen i := by
  classical
  unfold size
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range n)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [μ.rowLen_eq_card]
    rfl
  · intro c hc
    rw [Finset.mem_coe, Finset.mem_range]
    have h : (c.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le c.2) (Finset.mem_coe.1 hc)
    rw [mem_iff_lt_colLen] at h
    omega

end YoungDiagram

namespace MWTab

variable (Y : MWTab)

/-- **(S)** `|λ| = |μ| + |ν|`, when `λ_j = μ_j + chi j` for every row `j` and `ν_r` is the number
of columns with more than `r` entries for every `r`. Both `Σ_j chi j` and `Σ_r ν_r` count the
entries of all columns. -/
theorem size_lam_eq (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length) :
    lam.size = μ.size + ν.size := by
  set n := lam.colLen 0 with hn
  have hent : ∀ C ∈ Y.cols, C ⊆ Finset.range n := by
    intro C hC i hi
    rw [Finset.mem_range, hn, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, hlam]
    have : 0 < Y.chi i :=
      List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨hC, by simpa using hi⟩))
    omega
  have hμn : μ.colLen 0 ≤ n := by
    by_contra h
    push_neg at h
    have h1 : (n, 0) ∈ μ := mem_iff_lt_colLen.2 h
    rw [mem_iff_lt_rowLen] at h1
    have h2 : (n, 0) ∈ lam := by rw [mem_iff_lt_rowLen, hlam]; omega
    rw [mem_iff_lt_colLen] at h2
    exact lt_irrefl _ h2
  have hνn : ν.colLen 0 ≤ n := by
    by_contra h
    push_neg at h
    have h1 : (n, 0) ∈ ν := mem_iff_lt_colLen.2 h
    rw [mem_iff_lt_rowLen, hnu] at h1
    obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos h1
    rw [List.mem_filter, decide_eq_true_eq] at hC
    have := Finset.card_le_card (hent C hC.1)
    rw [Finset.card_range] at this
    omega
  rw [size_eq_sum_range lam le_rfl, size_eq_sum_range μ hμn, size_eq_sum_range ν hνn]
  simp only [hlam, hnu, Finset.sum_add_distrib]
  congr 1
  simp only [chi]
  rw [sum_length_filter, sum_length_filter]
  congr 1
  apply List.map_congr_left
  intro C hC
  have e1 : ((Finset.range n).filter fun i => decide (i ∈ C) = true) = C := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.1 (hent C hC h), h⟩⟩
  have e2 : ((Finset.range n).filter fun r => decide (r < C.card) = true) =
      Finset.range C.card := by
    have := Finset.card_le_card (hent C hC)
    rw [Finset.card_range] at this
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    omega
  rw [e1, e2, Finset.card_range]

/-! ## (C1), (C2) -/

/-- **(C1)** `chi k + N k j = chi j + N j k`. Both sides are the number of columns that contain
`j` or `k`. -/
theorem chi_add_N (j k : ℕ) : Y.chi k + Y.N k j = Y.chi j + Y.N j k := by
  unfold chi N
  apply length_filter_add_eq
  intro C _
  by_cases hj : j ∈ C <;> by_cases hk : k ∈ C <;> simp [hj, hk]

/-- **(C2)** From the row gaps `μ_{j+1} + N j (j+1) ≤ μ_j` and `λ_j = μ_j + chi j`:
`λ_{j+1} + N (j+1) j ≤ λ_j`. -/
theorem rowLen_succ_add_N_le (μ lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) (j : ℕ) :
    lam.rowLen (j + 1) + Y.N (j + 1) j ≤ lam.rowLen j := by
  have h1 := Y.chi_add_N j (j + 1)
  have h2 := hgap j
  rw [hlam, hlam]
  omega

/-! ## (X) Exchange -/

/-- If `X \ Z` has exactly one element, then any two elements of `X` that are not in `Z` are
equal. -/
lemma eq_of_mem_sdiff {X Z : Finset ℕ} (h : (X \ Z).card = 1) {a b : ℕ} (ha : a ∈ X)
    (ha' : a ∉ Z) (hb : b ∈ X) (hb' : b ∉ Z) : a = b :=
  Finset.card_le_one.1 h.le a (Finset.mem_sdiff.2 ⟨ha, ha'⟩) b (Finset.mem_sdiff.2 ⟨hb, hb'⟩)

/-- **(X) Exchange** (note §10.4, Step 3, the remark). Under the column condition, if a column `C`
contains `x` and not `y`, and a column `D` contains `y` and not `x`, then `D` is `C` with `x`
replaced by `y`. -/
theorem eq_insert_erase_of_colCond (hC : Y.ColCond) {C D : Finset ℕ} (hCm : C ∈ Y.cols)
    (hDm : D ∈ Y.cols) {x y : ℕ} (hxC : x ∈ C) (hyC : y ∉ C) (hyD : y ∈ D) (hxD : x ∉ D) :
    D = insert y (C.erase x) := by
  rcases hC C hCm D hDm with h | h | ⟨hcard, h1⟩
  · exact absurd (h hxC) hxD
  · exact absurd (h hyD) hyC
  · have h2 : (D \ C).card = 1 := by
      have e1 := Finset.card_sdiff_add_card_inter C D
      have e2 := Finset.card_sdiff_add_card_inter D C
      rw [Finset.inter_comm] at e2
      omega
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hzy : z = y
      · exact Or.inl hzy
      · refine Or.inr ⟨fun hzx => hxD (hzx ▸ hz), ?_⟩
        by_contra hzC
        exact hzy (eq_of_mem_sdiff h2 hz hzC hyD hyC)
    · rintro (rfl | ⟨hzx, hzC⟩)
      · exact hyD
      · by_contra hzD
        exact hzx (eq_of_mem_sdiff h1 hzC hzD hxC hxD)

/-! ## (T1), (T2) -/

/-- Under the column condition, for rows `x ≠ y` and a third row `z`:
`N x z ≤ N y z + (chi y - chi x)`, with truncated subtraction. (T1) is the case `x = j`,
`y = k + 1`, `z = k`, and (T2) the case `x = j`, `y = k`, `z = k + 1` (note §10.4, Step 3). -/
theorem N_le_N_add_chi_sub (hC : Y.ColCond) {x y z : ℕ} (hzx : z ≠ x) (hzy : z ≠ y) :
    Y.N x z ≤ Y.N y z + (Y.chi y - Y.chi x) := by
  have c1 := Y.chi_add_N x y
  have base : Y.N x z ≤ Y.N y z + Y.N x y := by
    unfold N
    apply length_filter_le_add
    intro C _
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> by_cases hz : z ∈ C <;> simp [hx, hy, hz]
  by_cases hA : Y.N x y = 0
  · omega
  by_cases hB : Y.N y x = 0
  · omega
  obtain ⟨D0, hD0m, hyD0, hxD0⟩ : ∃ D ∈ Y.cols, y ∈ D ∧ x ∉ D := by
    obtain ⟨D, hD⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hA)
    simp only [List.mem_filter, decide_eq_true_eq] at hD
    exact ⟨D, hD.1, hD.2⟩
  obtain ⟨C0, hC0m, hxC0, hyC0⟩ : ∃ C ∈ Y.cols, x ∈ C ∧ y ∉ C := by
    obtain ⟨C, hC'⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hB)
    simp only [List.mem_filter, decide_eq_true_eq] at hC'
    exact ⟨C, hC'.1, hC'.2⟩
  -- The columns with `y` and not `x` contain `z` exactly when `C0` does.
  have hD : ∀ D ∈ Y.cols, y ∈ D → x ∉ D → (z ∈ D ↔ z ∈ C0) := by
    intro D hDm hyD hxD
    rw [Y.eq_insert_erase_of_colCond hC hC0m hDm hxC0 hyC0 hyD hxD]
    simp [hzy, hzx]
  -- The columns with `x` and not `y` contain `z` exactly when `C0` does.
  have hC' : ∀ C ∈ Y.cols, x ∈ C → y ∉ C → (z ∈ C ↔ z ∈ C0) := by
    intro C hCm hxC hyC
    rw [← hD D0 hD0m hyD0 hxD0, Y.eq_insert_erase_of_colCond hC hCm hD0m hxC hyC hyD0 hxD0]
    simp [hzy, hzx]
  by_cases hz0 : z ∈ C0
  · have key : Y.N x z + Y.N y x ≤ Y.N y z + Y.N x y := by
      unfold N
      apply length_filter_add_le
      intro C hCm
      have hCz : x ∈ C → y ∉ C → z ∈ C := fun hx hy => (hC' C hCm hx hy).2 hz0
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> by_cases hz : z ∈ C <;>
        simp [hx, hy, hz] at hCz ⊢
    omega
  · have key : Y.N x z ≤ Y.N y z + 0 := by
      unfold N
      rw [← List.length_nil (α := Finset ℕ), ← List.filter_false Y.cols]
      apply length_filter_le_add
      intro C hCm
      have hDz : y ∈ C → x ∉ C → z ∉ C := fun hy hx hz => hz0 ((hD C hCm hy hx).1 hz)
      by_cases hx : x ∈ C <;> by_cases hy : y ∈ C <;> by_cases hz : z ∈ C <;>
        simp [hx, hy, hz] at hDz ⊢
    omega

/-- **(T1)** For rows `j < k`, under the column condition:
`N j k ≤ N (k+1) k + (chi (k+1) - chi j)`, with truncated subtraction (note §10.4, Step 3,
where `N (k+1) k` is written `B_{k,k+1}`). -/
theorem N_le_N_succ_add (hC : Y.ColCond) {j k : ℕ} (hjk : j < k) :
    Y.N j k ≤ Y.N (k + 1) k + (Y.chi (k + 1) - Y.chi j) :=
  Y.N_le_N_add_chi_sub hC (by omega) (by omega)

/-- **(T2)** For rows `j < k`, under the column condition:
`N j (k+1) ≤ N k (k+1) + (chi k - chi j)`, with truncated subtraction. In the notation of the
note, `N_{k,k+1} ≥ N_{j,k+1} - max(0, χ_k - χ_j)` (note §10.4, Step 3). -/
theorem N_succ_le_N_add (hC : Y.ColCond) {j k : ℕ} (hjk : j < k) :
    Y.N j (k + 1) ≤ Y.N k (k + 1) + (Y.chi k - Y.chi j) :=
  Y.N_le_N_add_chi_sub hC (by omega) (by omega)

/-! ## (D) Distinct entries -/

/-- **(D) Distinct entries.** Let `S` be a list of pairwise different finite sets, any two
different members `A`, `B` of which satisfy `#(A \ B) = 1`. If `p ∈ S_i \ S_{i+1}` and
`p ∈ S_{i'} \ S_{i'+1}`, then `i = i'`.

Proof with the four sets `S_i`, `S_{i+1}`, `S_{i'}`, `S_{i'+1}`: if `i ≠ i'`, let `u` be
the element of `S_{i+1} \ S_i` and `w` the element of `S_{i+1} \ S_{i'}`. Then `w ≠ u`, since
otherwise `S_{i'} = S_i`. So `w ∈ S_i`, then `w ∈ S_{i'+1}`, and then `S_{i'+1} = S_{i+1}`. -/
theorem classEntry_inj (S : List (Finset ℕ)) (hnd : S.Nodup)
    (hS : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ B).card = 1)
    {i i' : ℕ} (hi : i + 1 < S.length) (hi' : i' + 1 < S.length) {p : ℕ}
    (hp : p ∈ S[i]'(by omega) \ S[i + 1]) (hp' : p ∈ S[i']'(by omega) \ S[i' + 1]) :
    i = i' := by
  by_contra hne
  have hAm : S[i]'(by omega) ∈ S := List.getElem_mem _
  have hBm : S[i + 1] ∈ S := List.getElem_mem _
  have hCm : S[i']'(by omega) ∈ S := List.getElem_mem _
  have hEm : S[i' + 1] ∈ S := List.getElem_mem _
  have hAC : S[i]'(by omega) ≠ S[i']'(by omega) := fun h => hne (hnd.getElem_inj_iff.1 h)
  have hBE : S[i + 1] ≠ S[i' + 1] := fun h => hne (by have := hnd.getElem_inj_iff.1 h; omega)
  generalize S[i]'(by omega) = A at hAm hAC hp
  generalize S[i + 1] = B at hBm hBE hp
  generalize S[i']'(by omega) = C at hCm hAC hp'
  generalize S[i' + 1] = E at hEm hBE hp'
  obtain ⟨hpA, hpB⟩ := Finset.mem_sdiff.1 hp
  obtain ⟨hpC, hpE⟩ := Finset.mem_sdiff.1 hp'
  have hAB : A ≠ B := fun h => hpB (h ▸ hpA)
  have hBC : B ≠ C := fun h => hpB (h ▸ hpC)
  have hCE : C ≠ E := fun h => hpE (h ▸ hpC)
  have hAE : A ≠ E := fun h => hpE (h ▸ hpA)
  have U1 := hS A hAm B hBm hAB
  have U2 := hS B hBm A hAm hAB.symm
  have U3 := hS C hCm B hBm hBC.symm
  have U4 := hS B hBm C hCm hBC
  have U5 := hS C hCm E hEm hCE
  have U6 := hS E hEm C hCm hCE.symm
  have U8 := hS A hAm E hEm hAE
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < (B \ A).card)
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (by omega : 0 < (B \ C).card)
  rw [Finset.mem_sdiff] at hu hw
  -- `w ≠ u`, since otherwise `C = A`.
  have hwu : w ≠ u := by
    intro hwu
    apply hAC
    ext z
    constructor
    · intro hzA
      by_cases hzp : z = p
      · exact hzp ▸ hpC
      have hzB : z ∈ B := by
        by_contra hzB
        exact hzp (eq_of_mem_sdiff U1 hzA hzB hpA hpB)
      by_contra hzC
      have hzw := eq_of_mem_sdiff U4 hzB hzC hw.1 hw.2
      exact hu.2 (hwu ▸ hzw ▸ hzA)
    · intro hzC
      by_cases hzp : z = p
      · exact hzp ▸ hpA
      have hzB : z ∈ B := by
        by_contra hzB
        exact hzp (eq_of_mem_sdiff U3 hzC hzB hpC hpB)
      by_contra hzA
      have hzu := eq_of_mem_sdiff U2 hzB hzA hu.1 hu.2
      exact hw.2 (hwu ▸ hzu ▸ hzC)
  have hwA : w ∈ A := by
    by_contra hwA
    exact hwu (eq_of_mem_sdiff U2 hw.1 hwA hu.1 hu.2)
  have hwE : w ∈ E := by
    by_contra hwE
    have hwp := eq_of_mem_sdiff U8 hwA hwE hpA hpE
    exact hpB (hwp ▸ hw.1)
  -- `E = B`.
  apply hBE
  ext z
  constructor
  · intro hzB
    by_cases hzC : z ∈ C
    · by_contra hzE
      have hzp := eq_of_mem_sdiff U5 hzC hzE hpC hpE
      exact hpB (hzp ▸ hzB)
    · have hzw := eq_of_mem_sdiff U4 hzB hzC hw.1 hw.2
      exact hzw ▸ hwE
  · intro hzE
    by_cases hzC : z ∈ C
    · by_contra hzB
      have hzp := eq_of_mem_sdiff U3 hzC hzB hpC hpB
      exact hpE (hzp ▸ hzE)
    · have hzw := eq_of_mem_sdiff U6 hzE hzC hwE hw.2
      exact hzw ▸ hw.1

/-- **(D), for pairs of consecutive members.** For `S` as in `classEntry_inj`, two pairs
`(S_i, S_{i+1})` and `(S_{i'}, S_{i'+1})` of consecutive members (the elements of
`S.zip S.tail`, as in `classPairs`) with a common element `p` of `S_i \ S_{i+1}` and
`S_{i'} \ S_{i'+1}` are equal. -/
theorem classPair_eq_of_mem_sdiff (S : List (Finset ℕ)) (hnd : S.Nodup)
    (hS : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A \ B).card = 1)
    {SR SR' : Finset ℕ × Finset ℕ} (h : SR ∈ S.zip S.tail) (h' : SR' ∈ S.zip S.tail) {p : ℕ}
    (hp : p ∈ SR.1 \ SR.2) (hp' : p ∈ SR'.1 \ SR'.2) : SR = SR' := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 h
  obtain ⟨n', hn', rfl⟩ := List.mem_iff_getElem.1 h'
  have hl : n + 1 < S.length := by simp at hn; omega
  have hl' : n' + 1 < S.length := by simp at hn'; omega
  simp only [List.getElem_zip, List.getElem_tail] at hp hp' ⊢
  have := classEntry_inj S hnd hS hl hl' hp hp'
  subst this
  rfl

end MWTab
