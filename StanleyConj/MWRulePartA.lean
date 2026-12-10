import StanleyConj.MWRuleLemmas

/-!
# Part A of the rule of Matveev–Wei

The cells of `λ` and of `μ` in Part A of the rule of `StanleyConj/MWRule.lean` (`PartALam`,
`PartAMu`) account for the pair form `MWTab.pairProd` of Matveev–Wei: the product of `hL / hU`
over the cells of Part A in `λ`, divided by the same product over Part A in `μ`, is `pairProd`,
and Part A has as many cells in `λ` as in `μ`. The proof indexes the numerators and denominators
of `pairProd` by triples `(j, k, c)` and removes the excepted triples in pairs. Rows and columns
are numbered from `0`. Below, `m r` is
`μ.rowLen r`, `l r` is `lam.rowLen r`, `Y.N j k` is the number of columns of `Y` that contain `k`
and not `j`, and `Y.chi j` is the number of columns that contain `j`.

**Sources.**
* `matveev_wei_notes.md` (`stanley/hidden_structure_2/`, notes of 5 December 2026), §10.4,
  Step 4. Ours. Below, "note §n" means `matveev_wei_notes.md` §n.

* `MWTab.LamI`, `MWTab.MuI`: the triples `(j, k, c)` with `j < k` and `l k - N j k ≤ c < l k`,
  resp. `m k ≤ c < m k + N j k`, as filters of `range rows ×ˢ range rows ×ˢ range (l 0)`.
  `MWTab.labelLam`, `MWTab.labelMu`: the labels `(l j - 1 - c, k - j)` and
  `(m j - 1 - c, k - j - 1)` in `ℤ × ℕ`. `MWTab.ExcLam`, `MWTab.ExcMu`: the exceptions of
  Part A, written as in `PartALam` and `PartAMu`.
* (A1) `MWTab.pairProd_eq_div_LamI_MuI`: the pair form is the product of `b` at the labels of
  `LamI` divided by the product of `b` at the labels of `MuI`.
* (A2) `MWTab.prod_LamI_exc`, `MWTab.card_LamI_exc`: the map `(j, k, c) ↦ (j, k + 1, c - chi j)`
  is a bijection from the excepted triples of `LamI` to the excepted triples of `MuI`, and it
  preserves labels. `MWTab.pairProd_eq_div_not_exc`: the pair form as a quotient of products
  over the triples that are not excepted.
* (A3) `MWTab.excLam_of_lt`, `MWTab.excMu_of_le`, `MWTab.lt_rowLen_of_MuI_succ`: the three
  bullets after "It remains to show" in note §10.4, Step 4.
* (A4) `MWTab.prod_LamI_not_exc`, `MWTab.card_LamI_not_exc`, `MWTab.prod_MuI_not_exc`,
  `MWTab.card_MuI_not_exc`: with the conclusions of (A3) as hypotheses, `(j, k, c) ↦ (j, c)` is a
  bijection from the triples that are not excepted onto the cells of Part A, and the label of a
  triple is (arm, leg) of its cell.
* The statements used in `MWRulePartB.lean` and `MWRuleSpec.lean`:
  (i) `MWTab.partA_prod_div_eq_pairProd`, (ii) `MWTab.card_partALam_eq_card_partAMu`,
  (iii) `MWTab.one_le_leg_of_partALam`, (iv) `MWTab.partAMu_of_gap`.
-/

open YoungDiagram

namespace MWTab

variable (Y : MWTab)

/-! ## Two facts about the counts -/

/-- `N j k ≤ chi k`: a column that contains `k` and not `j` contains `k`. -/
theorem N_le_chi (j k : ℕ) : Y.N j k ≤ Y.chi k := by
  unfold N chi
  refine (List.monotone_filter_right Y.cols fun C h => ?_).length_le
  simp only [decide_eq_true_eq] at h ⊢
  exact h.1

/-- An entry of a column is less than `rows`. -/
theorem lt_rows_of_mem {C : Finset ℕ} (hC : C ∈ Y.cols) {k : ℕ} (hk : k ∈ C) : k < Y.rows := by
  have h1 : k + 1 ≤ C.sup (· + 1) := Finset.le_sup (f := (· + 1)) hk
  have h2 : C.sup (· + 1) ≤ Y.rows :=
    Finset.le_sup (f := fun C : Finset ℕ => C.sup (· + 1)) (List.mem_toFinset.2 hC)
  omega

/-- If `0 < N j k`, then `k < rows`. -/
theorem lt_rows_of_N_pos {j k : ℕ} (h : 0 < Y.N j k) : k < Y.rows := by
  obtain ⟨C, hC⟩ := List.exists_mem_of_length_pos h
  rw [List.mem_filter, decide_eq_true_eq] at hC
  exact Y.lt_rows_of_mem hC.1 hC.2.1

/-! ## Index sets, labels and exceptions -/

/-- The triples `(j, k, c)` with `j < rows`, `k < rows` and `c < l 0`. -/
def triples (lam : YoungDiagram) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range Y.rows ×ˢ Finset.range Y.rows ×ˢ Finset.range (lam.rowLen 0)

/-- The triples `(j, k, c)` of the numerators of the pair form: `j < k` and
`l k - N j k ≤ c < l k`. -/
def LamI (lam : YoungDiagram) : Finset (ℕ × ℕ × ℕ) :=
  (Y.triples lam).filter fun τ =>
    τ.1 < τ.2.1 ∧ lam.rowLen τ.2.1 ≤ τ.2.2 + Y.N τ.1 τ.2.1 ∧ τ.2.2 < lam.rowLen τ.2.1

/-- The triples `(j, k, c)` of the denominators of the pair form: `j < k` and
`m k ≤ c < m k + N j k`. -/
def MuI (μ lam : YoungDiagram) : Finset (ℕ × ℕ × ℕ) :=
  (Y.triples lam).filter fun τ =>
    τ.1 < τ.2.1 ∧ μ.rowLen τ.2.1 ≤ τ.2.2 ∧ τ.2.2 < μ.rowLen τ.2.1 + Y.N τ.1 τ.2.1

/-- The label `(l j - 1 - c, k - j)` of a triple `(j, k, c)` of `LamI`. -/
def labelLam (lam : YoungDiagram) (τ : ℕ × ℕ × ℕ) : ℤ × ℕ :=
  ((lam.rowLen τ.1 : ℤ) - 1 - τ.2.2, τ.2.1 - τ.1)

/-- The label `(m j - 1 - c, k - j - 1)` of a triple `(j, k, c)` of `MuI`. -/
def labelMu (μ : YoungDiagram) (τ : ℕ × ℕ × ℕ) : ℤ × ℕ :=
  ((μ.rowLen τ.1 : ℤ) - 1 - τ.2.2, τ.2.1 - τ.1 - 1)

/-- The exception of Part A in `λ` at the triple `(j, k, c)`:
`m (k+1) + chi j ≤ c < m (k+1) + chi j + N j (k+1)`. -/
def ExcLam (μ : YoungDiagram) (τ : ℕ × ℕ × ℕ) : Prop :=
  μ.rowLen (τ.2.1 + 1) + Y.chi τ.1 ≤ τ.2.2 ∧
    τ.2.2 < μ.rowLen (τ.2.1 + 1) + Y.chi τ.1 + Y.N τ.1 (τ.2.1 + 1)

/-- The exception of Part A in `μ` at the triple `(j, k, c)`: `j + 2 ≤ k` and
`l (k-1) - N j (k-1) ≤ c + chi j < l (k-1)`. -/
def ExcMu (lam : YoungDiagram) (τ : ℕ × ℕ × ℕ) : Prop :=
  τ.1 + 2 ≤ τ.2.1 ∧ (lam.rowLen (τ.2.1 - 1) : ℤ) - Y.N τ.1 (τ.2.1 - 1) ≤ τ.2.2 + Y.chi τ.1 ∧
    τ.2.2 + Y.chi τ.1 < lam.rowLen (τ.2.1 - 1)

instance (μ : YoungDiagram) : DecidablePred (Y.ExcLam μ) := fun _ => by
  unfold ExcLam; infer_instance

instance (lam : YoungDiagram) : DecidablePred (Y.ExcMu lam) := fun _ => by
  unfold ExcMu; infer_instance

variable {Y}

/-- Membership in `LamI` is the conjunction of its three conditions. -/
theorem mem_LamI {lam : YoungDiagram} {τ : ℕ × ℕ × ℕ} :
    τ ∈ Y.LamI lam ↔
      τ.1 < τ.2.1 ∧ lam.rowLen τ.2.1 ≤ τ.2.2 + Y.N τ.1 τ.2.1 ∧ τ.2.2 < lam.rowLen τ.2.1 := by
  obtain ⟨j, k, c⟩ := τ
  simp only [LamI, triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_, ?_⟩, h⟩⟩
  · have := Y.lt_rows_of_N_pos (j := j) (k := k) (by omega)
    omega
  · exact Y.lt_rows_of_N_pos (j := j) (by omega)
  · have := lam.rowLen_anti 0 k (Nat.zero_le k)
    omega

/-- Membership in `MuI` is the conjunction of its three conditions, when `l j = m j + chi j`
for every row `j`. -/
theorem mem_MuI {μ lam : YoungDiagram} (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    {τ : ℕ × ℕ × ℕ} :
    τ ∈ Y.MuI μ lam ↔
      τ.1 < τ.2.1 ∧ μ.rowLen τ.2.1 ≤ τ.2.2 ∧ τ.2.2 < μ.rowLen τ.2.1 + Y.N τ.1 τ.2.1 := by
  obtain ⟨j, k, c⟩ := τ
  simp only [MuI, triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_, ?_, ?_⟩, h⟩⟩
  · have := Y.lt_rows_of_N_pos (j := j) (k := k) (by omega)
    omega
  · exact Y.lt_rows_of_N_pos (j := j) (by omega)
  · have := lam.rowLen_anti 0 k (Nat.zero_le k)
    have := Y.N_le_chi j k
    have := hlam k
    omega

/-- A product over a filter of `range R ×ˢ range R ×ˢ range W` by a predicate
`j < k ∧ Q (j, k, c)`, as an iterated product over `k < R`, `j < k` and `c < W`. -/
lemma prod_triples_filter {G : Type*} [CommMonoid G] (R W : ℕ) (Q : ℕ × ℕ × ℕ → Prop)
    [DecidablePred Q] (f : ℕ × ℕ × ℕ → G) :
    ∏ τ ∈ (Finset.range R ×ˢ Finset.range R ×ˢ Finset.range W).filter
        (fun τ => τ.1 < τ.2.1 ∧ Q τ), f τ =
      ∏ k ∈ Finset.range R, ∏ j ∈ Finset.range k,
        ∏ c ∈ (Finset.range W).filter (fun c => Q (j, k, c)), f (j, k, c) := by
  rw [Finset.prod_filter, Finset.prod_product]
  simp only [Finset.prod_product]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [← Finset.prod_subset (Finset.range_subset_range.2 (Finset.mem_range.1 hk).le)]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun c _ => if_congr ⟨fun h => h.2, fun h => ⟨hjk, h⟩⟩ rfl rfl
  · intro j _ hj
    exact Finset.prod_eq_one fun c _ => if_neg fun h => hj (Finset.mem_range.2 h.1)

/-! ## (A1) Reindexing the pair form -/

variable {G : Type*} [CommGroup G]

/-- **(A1)** The pair form is the product of `b` at the labels of `LamI` divided by the product
of `b` at the labels of `MuI`. The factor of the numerator with index `x` is the triple with
`c = l k - 1 - x`, and the factor of the denominator with index `x` is the triple with
`c = m k + x`. -/
theorem pairProd_eq_div_LamI_MuI {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) (b : ℤ → ℕ → G) :
    Y.pairProd μ lam b =
      (∏ τ ∈ Y.LamI lam, b (labelLam lam τ).1 (labelLam lam τ).2) /
        ∏ τ ∈ Y.MuI μ lam, b (labelMu μ τ).1 (labelMu μ τ).2 := by
  unfold pairProd
  simp only [Finset.prod_div_distrib]
  congr 1
  · rw [LamI, triples, prod_triples_filter]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j hj => ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hN : Y.N j k ≤ lam.rowLen k := by
      have := Y.N_le_chi j k
      have := hlam k
      omega
    have h0 := lam.rowLen_anti 0 k (Nat.zero_le k)
    refine Finset.prod_nbij' (fun x => lam.rowLen k - 1 - x) (fun c => lam.rowLen k - 1 - c)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_range, Finset.mem_filter] at hx ⊢
      omega
    · intro c hc
      simp only [Finset.mem_range, Finset.mem_filter] at hc ⊢
      omega
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro c hc
      simp only [Finset.mem_range, Finset.mem_filter] at hc ⊢
      omega
    · intro x hx
      simp only [Finset.mem_range] at hx
      simp only [labelLam]
      congr 1
      omega
  · rw [MuI, triples, prod_triples_filter]
    refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun j hj => ?_
    have hN : μ.rowLen k + Y.N j k ≤ lam.rowLen 0 := by
      have := Y.N_le_chi j k
      have := hlam k
      have := lam.rowLen_anti 0 k (Nat.zero_le k)
      omega
    refine Finset.prod_nbij' (fun x => μ.rowLen k + x) (fun c => c - μ.rowLen k)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_range, Finset.mem_filter] at hx ⊢
      omega
    · intro c hc
      simp only [Finset.mem_range, Finset.mem_filter] at hc ⊢
      omega
    · intro x hx
      simp only [Finset.mem_range] at hx ⊢
      omega
    · intro c hc
      simp only [Finset.mem_range, Finset.mem_filter] at hc ⊢
      omega
    · intro x hx
      simp only [Finset.mem_range] at hx
      simp only [labelMu]
      congr 1
      omega

/-! ## (A2) The excepted triples -/

/-- When `l j = m j + chi j` for every row `j`, the map `(j, k, c) ↦ (j, k + 1, c - chi j)` sends
the excepted triples of `LamI` to excepted triples of `MuI`. -/
lemma shift_mem {μ lam : YoungDiagram} (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.LamI lam).filter (Y.ExcLam μ)) :
    (τ.1, τ.2.1 + 1, τ.2.2 - Y.chi τ.1) ∈ (Y.MuI μ lam).filter (Y.ExcMu lam) := by
  obtain ⟨j, k, c⟩ := τ
  simp only [Finset.mem_filter, mem_LamI, ExcLam] at hτ
  simp only [Finset.mem_filter, mem_MuI hlam, ExcMu, Nat.add_sub_cancel]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- When `l j = m j + chi j` for every row `j`, the map `(j, k, c) ↦ (j, k - 1, c + chi j)` sends
the excepted triples of `MuI` to excepted triples of `LamI`. -/
lemma unshift_mem {μ lam : YoungDiagram} (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.MuI μ lam).filter (Y.ExcMu lam)) :
    (τ.1, τ.2.1 - 1, τ.2.2 + Y.chi τ.1) ∈ (Y.LamI lam).filter (Y.ExcLam μ) := by
  obtain ⟨j, k, c⟩ := τ
  simp only [Finset.mem_filter, mem_MuI hlam, ExcMu] at hτ
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hτ
  simp only [Finset.mem_filter, mem_LamI, ExcLam, Nat.add_sub_cancel]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega

lemma unshift_shift {μ lam : YoungDiagram} {τ : ℕ × ℕ × ℕ}
    (hτ : τ ∈ (Y.LamI lam).filter (Y.ExcLam μ)) :
    (τ.1, τ.2.1 + 1 - 1, τ.2.2 - Y.chi τ.1 + Y.chi τ.1) = τ := by
  obtain ⟨j, k, c⟩ := τ
  simp only [Finset.mem_filter, mem_LamI, ExcLam] at hτ
  simp only [Prod.mk.injEq, true_and]
  constructor <;> omega

lemma shift_unshift {μ lam : YoungDiagram} (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.MuI μ lam).filter (Y.ExcMu lam)) :
    (τ.1, τ.2.1 - 1 + 1, τ.2.2 + Y.chi τ.1 - Y.chi τ.1) = τ := by
  obtain ⟨j, k, c⟩ := τ
  simp only [Finset.mem_filter, mem_MuI hlam, ExcMu] at hτ
  simp only [Prod.mk.injEq, true_and]
  constructor <;> omega

/-- **(A2)** The map `(j, k, c) ↦ (j, k + 1, c - chi j)` is a bijection from the excepted
triples of `LamI` to the excepted triples of `MuI`, and the labels of a triple and of its image
are equal. So the two products of `b` over the excepted triples are equal. -/
theorem prod_LamI_exc {μ lam : YoungDiagram} (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (b : ℤ → ℕ → G) :
    ∏ τ ∈ (Y.LamI lam).filter (Y.ExcLam μ), b (labelLam lam τ).1 (labelLam lam τ).2 =
      ∏ τ ∈ (Y.MuI μ lam).filter (Y.ExcMu lam), b (labelMu μ τ).1 (labelMu μ τ).2 := by
  refine Finset.prod_nbij' (fun τ => (τ.1, τ.2.1 + 1, τ.2.2 - Y.chi τ.1))
    (fun τ => (τ.1, τ.2.1 - 1, τ.2.2 + Y.chi τ.1)) (fun _ hτ => shift_mem hlam hτ)
    (fun _ hτ => unshift_mem hlam hτ) (fun _ hτ => unshift_shift hτ)
    (fun _ hτ => shift_unshift hlam hτ) ?_
  rintro ⟨j, k, c⟩ hτ
  simp only [Finset.mem_filter, mem_LamI, ExcLam] at hτ
  have := hlam j
  simp only [labelLam, labelMu]
  congr 1 <;> omega

/-- **(A2), counts.** The excepted triples of `LamI` and of `MuI` are equally many. -/
theorem card_LamI_exc {μ lam : YoungDiagram} (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) :
    ((Y.LamI lam).filter (Y.ExcLam μ)).card = ((Y.MuI μ lam).filter (Y.ExcMu lam)).card :=
  Finset.card_nbij' (fun τ => (τ.1, τ.2.1 + 1, τ.2.2 - Y.chi τ.1))
    (fun τ => (τ.1, τ.2.1 - 1, τ.2.2 + Y.chi τ.1)) (fun _ hτ => shift_mem hlam hτ)
    (fun _ hτ => unshift_mem hlam hτ) (fun _ hτ => unshift_shift hτ)
    (fun _ hτ => shift_unshift hlam hτ)

/-- (A1) and (A2): the pair form is the product of `b` at the labels of the triples of `LamI`
that are not excepted divided by the product of `b` at the labels of the triples of `MuI` that
are not excepted. -/
theorem pairProd_eq_div_not_exc {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) (b : ℤ → ℕ → G) :
    Y.pairProd μ lam b =
      (∏ τ ∈ (Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ),
          b (labelLam lam τ).1 (labelLam lam τ).2) /
        ∏ τ ∈ (Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ),
          b (labelMu μ τ).1 (labelMu μ τ).2 := by
  rw [pairProd_eq_div_LamI_MuI hlam,
    ← Finset.prod_filter_mul_prod_filter_not (Y.LamI lam) (Y.ExcLam μ),
    ← Finset.prod_filter_mul_prod_filter_not (Y.MuI μ lam) (Y.ExcMu lam), prod_LamI_exc hlam,
    mul_div_mul_left_eq_div]

/-- `LamI` and `MuI` have the same number of triples: for each pair `j < k`, both have `N j k`
triples. The map is `(j, k, c) ↦ (j, k, c + N j k + m k - l k)`. -/
theorem card_LamI_eq_card_MuI {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) :
    (Y.LamI lam).card = (Y.MuI μ lam).card := by
  refine Finset.card_nbij'
    (fun τ => (τ.1, τ.2.1, τ.2.2 + Y.N τ.1 τ.2.1 + μ.rowLen τ.2.1 - lam.rowLen τ.2.1))
    (fun τ => (τ.1, τ.2.1, τ.2.2 + lam.rowLen τ.2.1 - μ.rowLen τ.2.1 - Y.N τ.1 τ.2.1))
    ?_ ?_ ?_ ?_
  · rintro ⟨j, k, c⟩ hτ
    simp only [Finset.mem_coe, mem_LamI] at hτ
    simp only [Finset.mem_coe, mem_MuI hlam]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨j, k, c⟩ hτ
    simp only [Finset.mem_coe, mem_MuI hlam] at hτ
    have := Y.N_le_chi j k
    have := hlam k
    simp only [Finset.mem_coe, mem_LamI]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨j, k, c⟩ hτ
    simp only [Finset.mem_coe, mem_LamI] at hτ
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨j, k, c⟩ hτ
    simp only [Finset.mem_coe, mem_MuI hlam] at hτ
    have := Y.N_le_chi j k
    have := hlam k
    simp only [Prod.mk.injEq, true_and]
    omega

/-! ## (A3) The factors that are not the `b` of their cell are excepted -/

/-- **(A3), first bullet.** For a triple `(j, k, c)` of `LamI` with `c < l (k+1)`, the
exception of `λ` holds. Upper bound from `chi_add_N` at `(j, k+1)` and `l (k+1) = m (k+1) +
chi (k+1)`. Lower bound: `l k < l (k+1) + N j k`, so `N (k+1) k < N j k` by
`rowLen_succ_add_N_le`, and then (T1) `N_le_N_succ_add` gives `m (k+1) + chi j ≤ l k - N j k`. -/
theorem excLam_of_lt (hC : Y.ColCond) {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {j k c : ℕ}
    (hτ : (j, k, c) ∈ Y.LamI lam) (hc : c < lam.rowLen (k + 1)) : Y.ExcLam μ (j, k, c) := by
  simp only [mem_LamI] at hτ
  obtain ⟨hjk, h1, h2⟩ := hτ
  have e1 := Y.chi_add_N j (k + 1)
  have e2 := hlam (k + 1)
  have e3 := Y.rowLen_succ_add_N_le μ lam hlam hgap k
  have e4 := Y.N_le_N_succ_add hC hjk
  simp only [ExcLam]
  constructor <;> omega

/-- **(A3), second bullet.** For a triple `(j, k, c)` of `MuI` with `j + 2 ≤ k` and
`m (k-1) ≤ c`, the exception of `μ` holds. Lower bound from `chi_add_N` at `(j, k-1)` and
`l (k-1) = m (k-1) + chi (k-1)`. Upper bound: `m (k-1) < m k + N j k`, so
`N (k-1) k < N j k` by the row gap at `k-1`, and then (T2) `N_succ_le_N_add` gives
`c + chi j < l (k-1)`. -/
theorem excMu_of_le (hC : Y.ColCond) {μ lam : YoungDiagram}
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {j k c : ℕ}
    (hτ : (j, k, c) ∈ Y.MuI μ lam) (hk : j + 2 ≤ k) (hc : μ.rowLen (k - 1) ≤ c) :
    Y.ExcMu lam (j, k, c) := by
  simp only [mem_MuI hlam] at hτ
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc
  obtain ⟨-, h1, h2⟩ := hτ
  have hjk : j < k := by omega
  have e1 := Y.chi_add_N j k
  have e2 := hlam k
  have e3 := hgap k
  have e4 := Y.N_succ_le_N_add hC hjk
  simp only [ExcMu, Nat.add_sub_cancel]
  refine ⟨hk, ?_, ?_⟩ <;> omega

/-- **(A3), third bullet.** For a triple `(j, j+1, c)` of `MuI`, `c < m j`, by the row gap at
`j`. -/
theorem lt_rowLen_of_MuI_succ {μ lam : YoungDiagram}
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {j c : ℕ}
    (hτ : (j, j + 1, c) ∈ Y.MuI μ lam) : c < μ.rowLen j := by
  simp only [MuI, Finset.mem_filter] at hτ
  have := hgap j
  omega

/-! ## (A4) The triples that are not excepted are the cells of Part A

The hypotheses `hA`, `hB`, `hB1` below are the conclusions of (A3). -/

section A4

variable {μ lam : YoungDiagram}

lemma LamI_not_exc_facts
    (hA : ∀ j k c, (j, k, c) ∈ Y.LamI lam → c < lam.rowLen (k + 1) → Y.ExcLam μ (j, k, c))
    {j k c : ℕ} (hτ : (j, k, c) ∈ (Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ)) :
    j < k ∧ lam.rowLen k ≤ c + Y.N j k ∧ c < lam.rowLen k ∧ lam.rowLen (k + 1) ≤ c ∧
      ¬ Y.ExcLam μ (j, k, c) ∧ k < Y.rows := by
  rw [Finset.mem_filter] at hτ
  obtain ⟨hτ, hne⟩ := hτ
  have hm := hτ
  simp only [mem_LamI] at hm
  obtain ⟨hjk, h1, h2⟩ := hm
  refine ⟨hjk, h1, h2, ?_, hne, Y.lt_rows_of_N_pos (j := j) (by omega)⟩
  by_contra h
  exact hne (hA j k c hτ (by omega))

lemma cellLam_mem
    (hA : ∀ j k c, (j, k, c) ∈ Y.LamI lam → c < lam.rowLen (k + 1) → Y.ExcLam μ (j, k, c))
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ)) :
    (τ.1, τ.2.2) ∈ lam.cells.filter (Y.PartALam μ lam) := by
  obtain ⟨j, k, c⟩ := τ
  obtain ⟨hjk, h1, h2, -, hne, hR⟩ := LamI_not_exc_facts hA hτ
  have := lam.rowLen_anti j k hjk.le
  simp only [Finset.mem_filter, mem_cells, mem_iff_lt_rowLen, PartALam]
  exact ⟨by omega, k, Finset.mem_range.2 hR, hjk, by omega, h2, hne⟩

lemma cellLam_injOn
    (hA : ∀ j k c, (j, k, c) ∈ Y.LamI lam → c < lam.rowLen (k + 1) → Y.ExcLam μ (j, k, c)) :
    Set.InjOn (fun τ : ℕ × ℕ × ℕ => (τ.1, τ.2.2))
      ((Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ) : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨j, k, c⟩ h ⟨j', k', c'⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨-, -, f1, f2, -, -⟩ := LamI_not_exc_facts hA (Finset.mem_coe.1 h)
  obtain ⟨-, -, f1', f2', -, -⟩ := LamI_not_exc_facts hA (Finset.mem_coe.1 h')
  simp only [Prod.mk.injEq, true_and, and_true]
  rcases lt_trichotomy k k' with hkk | hkk | hkk
  · have := lam.rowLen_anti (k + 1) k' hkk
    omega
  · exact hkk
  · have := lam.rowLen_anti (k' + 1) k hkk
    omega

lemma cellLam_surjOn :
    Set.SurjOn (fun τ : ℕ × ℕ × ℕ => (τ.1, τ.2.2))
      ((Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ) : Set (ℕ × ℕ × ℕ))
      (lam.cells.filter (Y.PartALam μ lam) : Set (ℕ × ℕ)) := by
  rintro ⟨j, c⟩ hx
  simp only [Finset.coe_filter, Set.mem_setOf_eq, PartALam] at hx
  obtain ⟨-, k, -, hjk, h1, h2, h3⟩ := hx
  refine ⟨(j, k, c), ?_, rfl⟩
  simp only [Finset.coe_filter, Set.mem_setOf_eq, mem_LamI]
  exact ⟨⟨hjk, by omega, h2⟩, h3⟩

lemma labelLam_eq
    (hA : ∀ j k c, (j, k, c) ∈ Y.LamI lam → c < lam.rowLen (k + 1) → Y.ExcLam μ (j, k, c))
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ)) :
    labelLam lam τ = ((lam.arm (τ.1, τ.2.2) : ℤ), lam.leg (τ.1, τ.2.2)) := by
  obtain ⟨j, k, c⟩ := τ
  obtain ⟨hjk, -, h2, h3, -, -⟩ := LamI_not_exc_facts hA hτ
  have hm1 : k < lam.colLen c := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h2)
  have hm2 : ¬ k + 1 < lam.colLen c := fun h => by
    have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)
    omega
  have := lam.rowLen_anti j k hjk.le
  simp only [labelLam, arm, leg, Prod.mk.injEq]
  constructor <;> omega

/-- **(A4), `λ`.** With the conclusion of (A3) for `LamI` as hypothesis, the product of `b` at
the labels of the triples of `LamI` that are not excepted is the product of `b` at (arm, leg)
over the cells of `λ` in Part A. The bijection is `(j, k, c) ↦ (j, c)`, with inverse given by
`l (k+1) ≤ c < l k`. -/
theorem prod_LamI_not_exc
    (hA : ∀ j k c, (j, k, c) ∈ Y.LamI lam → c < lam.rowLen (k + 1) → Y.ExcLam μ (j, k, c))
    (b : ℤ → ℕ → G) :
    ∏ τ ∈ (Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ), b (labelLam lam τ).1 (labelLam lam τ).2 =
      ∏ c ∈ lam.cells.filter (Y.PartALam μ lam), b (lam.arm c) (lam.leg c) :=
  Finset.prod_nbij (fun τ => (τ.1, τ.2.2)) (fun _ hτ => cellLam_mem hA hτ) (cellLam_injOn hA)
    cellLam_surjOn (fun _ hτ => by rw [labelLam_eq hA hτ])

/-- **(A4), `λ`, counts.** With the conclusion of (A3) for `LamI` as hypothesis, the triples of
`LamI` that are not excepted are as many as the cells of `λ` in Part A. -/
theorem card_LamI_not_exc
    (hA : ∀ j k c, (j, k, c) ∈ Y.LamI lam → c < lam.rowLen (k + 1) → Y.ExcLam μ (j, k, c)) :
    ((Y.LamI lam).filter (fun τ => ¬ Y.ExcLam μ τ)).card =
      (lam.cells.filter (Y.PartALam μ lam)).card :=
  Finset.card_nbij (fun τ => (τ.1, τ.2.2)) (fun _ hτ => cellLam_mem hA hτ) (cellLam_injOn hA)
    cellLam_surjOn

lemma MuI_not_exc_facts
    (hB : ∀ j k c, (j, k, c) ∈ Y.MuI μ lam → j + 2 ≤ k → μ.rowLen (k - 1) ≤ c →
      Y.ExcMu lam (j, k, c))
    (hB1 : ∀ j c, (j, j + 1, c) ∈ Y.MuI μ lam → c < μ.rowLen j)
    {j k c : ℕ} (hτ : (j, k, c) ∈ (Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ)) :
    j < k ∧ μ.rowLen k ≤ c ∧ c < μ.rowLen k + Y.N j k ∧ c < μ.rowLen (k - 1) ∧
      ¬ Y.ExcMu lam (j, k, c) ∧ k < Y.rows := by
  rw [Finset.mem_filter] at hτ
  obtain ⟨hτ, hne⟩ := hτ
  have hm := hτ
  simp only [MuI, Finset.mem_filter] at hm
  obtain ⟨-, hjk, h1, h2⟩ := hm
  refine ⟨hjk, h1, h2, ?_, hne, Y.lt_rows_of_N_pos (j := j) (by omega)⟩
  rcases (show k = j + 1 ∨ j + 2 ≤ k by omega) with rfl | hk
  · rw [Nat.add_sub_cancel]
    exact hB1 j c hτ
  · by_contra h
    exact hne (hB j k c hτ hk (by omega))

lemma cellMu_mem
    (hB : ∀ j k c, (j, k, c) ∈ Y.MuI μ lam → j + 2 ≤ k → μ.rowLen (k - 1) ≤ c →
      Y.ExcMu lam (j, k, c))
    (hB1 : ∀ j c, (j, j + 1, c) ∈ Y.MuI μ lam → c < μ.rowLen j)
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ)) :
    (τ.1, τ.2.2) ∈ μ.cells.filter (Y.PartAMu μ lam) := by
  obtain ⟨j, k, c⟩ := τ
  obtain ⟨hjk, h1, h2, h3, hne, hR⟩ := MuI_not_exc_facts hB hB1 hτ
  have := μ.rowLen_anti j (k - 1) (by omega)
  simp only [Finset.mem_filter, mem_cells, mem_iff_lt_rowLen, PartAMu]
  exact ⟨by omega, k, Finset.mem_range.2 hR, hjk, h1, h2, hne⟩

lemma cellMu_injOn
    (hB : ∀ j k c, (j, k, c) ∈ Y.MuI μ lam → j + 2 ≤ k → μ.rowLen (k - 1) ≤ c →
      Y.ExcMu lam (j, k, c))
    (hB1 : ∀ j c, (j, j + 1, c) ∈ Y.MuI μ lam → c < μ.rowLen j) :
    Set.InjOn (fun τ : ℕ × ℕ × ℕ => (τ.1, τ.2.2))
      ((Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ) : Set (ℕ × ℕ × ℕ)) := by
  rintro ⟨j, k, c⟩ h ⟨j', k', c'⟩ h' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨f0, f1, -, f2, -, -⟩ := MuI_not_exc_facts hB hB1 (Finset.mem_coe.1 h)
  obtain ⟨f0', f1', -, f2', -, -⟩ := MuI_not_exc_facts hB hB1 (Finset.mem_coe.1 h')
  simp only [Prod.mk.injEq, true_and, and_true]
  rcases lt_trichotomy k k' with hkk | hkk | hkk
  · have := μ.rowLen_anti k (k' - 1) (by omega)
    omega
  · exact hkk
  · have := μ.rowLen_anti k' (k - 1) (by omega)
    omega

lemma cellMu_surjOn (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j) :
    Set.SurjOn (fun τ : ℕ × ℕ × ℕ => (τ.1, τ.2.2))
      ((Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ) : Set (ℕ × ℕ × ℕ))
      (μ.cells.filter (Y.PartAMu μ lam) : Set (ℕ × ℕ)) := by
  rintro ⟨j, c⟩ hx
  rw [Finset.mem_coe, Finset.mem_filter] at hx
  obtain ⟨-, k, -, hjk, h1, h2, h3⟩ := hx
  refine ⟨(j, k, c), ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_filter, mem_MuI hlam]
  exact ⟨⟨hjk, h1, h2⟩, h3⟩

lemma labelMu_eq
    (hB : ∀ j k c, (j, k, c) ∈ Y.MuI μ lam → j + 2 ≤ k → μ.rowLen (k - 1) ≤ c →
      Y.ExcMu lam (j, k, c))
    (hB1 : ∀ j c, (j, j + 1, c) ∈ Y.MuI μ lam → c < μ.rowLen j)
    {τ : ℕ × ℕ × ℕ} (hτ : τ ∈ (Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ)) :
    labelMu μ τ = ((μ.arm (τ.1, τ.2.2) : ℤ), μ.leg (τ.1, τ.2.2)) := by
  obtain ⟨j, k, c⟩ := τ
  obtain ⟨hjk, h1, -, h3, -, -⟩ := MuI_not_exc_facts hB hB1 hτ
  have hm1 : k - 1 < μ.colLen c := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h3)
  have hm2 : ¬ k < μ.colLen c := fun h => by
    have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)
    omega
  have := μ.rowLen_anti j (k - 1) (by omega)
  simp only [labelMu, arm, leg, Prod.mk.injEq]
  constructor <;> omega

/-- **(A4), `μ`.** With the conclusions of (A3) for `MuI` as hypotheses, the product of `b` at
the labels of the triples of `MuI` that are not excepted is the product of `b` at (arm, leg)
over the cells of `μ` in Part A. The bijection is `(j, k, c) ↦ (j, c)`, with inverse given by
`m k ≤ c < m (k-1)`. -/
theorem prod_MuI_not_exc (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hB : ∀ j k c, (j, k, c) ∈ Y.MuI μ lam → j + 2 ≤ k → μ.rowLen (k - 1) ≤ c →
      Y.ExcMu lam (j, k, c))
    (hB1 : ∀ j c, (j, j + 1, c) ∈ Y.MuI μ lam → c < μ.rowLen j) (b : ℤ → ℕ → G) :
    ∏ τ ∈ (Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ), b (labelMu μ τ).1 (labelMu μ τ).2 =
      ∏ c ∈ μ.cells.filter (Y.PartAMu μ lam), b (μ.arm c) (μ.leg c) :=
  Finset.prod_nbij (fun τ => (τ.1, τ.2.2)) (fun _ hτ => cellMu_mem hB hB1 hτ)
    (cellMu_injOn hB hB1) (cellMu_surjOn hlam) (fun _ hτ => by rw [labelMu_eq hB hB1 hτ])

/-- **(A4), `μ`, counts.** When `l j = m j + chi j` for every row `j`, and with the conclusions
of (A3) for `MuI` as hypotheses, the triples of `MuI` that are not excepted are as many as the
cells of `μ` in Part A. -/
theorem card_MuI_not_exc (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hB : ∀ j k c, (j, k, c) ∈ Y.MuI μ lam → j + 2 ≤ k → μ.rowLen (k - 1) ≤ c →
      Y.ExcMu lam (j, k, c))
    (hB1 : ∀ j c, (j, j + 1, c) ∈ Y.MuI μ lam → c < μ.rowLen j) :
    ((Y.MuI μ lam).filter (fun τ => ¬ Y.ExcMu lam τ)).card =
      (μ.cells.filter (Y.PartAMu μ lam)).card :=
  Finset.card_nbij (fun τ => (τ.1, τ.2.2)) (fun _ hτ => cellMu_mem hB hB1 hτ)
    (cellMu_injOn hB hB1) (cellMu_surjOn hlam)

end A4

/-! ## The statements used in `MWRulePartB.lean` and `MWRuleSpec.lean` -/

variable (Y)

/-- **(i) Part A gives the pair form** (note §10.4, Step 4). For hooks `hU`, `hL` in a
commutative group, as functions of (arm, leg), and `b` with `b(a, l) = hL(a, l) / hU(a, l)` for
natural `a`, the product of `hL / hU` over the cells of `λ` in Part A divided by the product of
`hL / hU` over the cells of `μ` in Part A is the double product `pairProd μ lam b` of the pair
form. Uses the column condition, `λ_j = μ_j + chi j` and the row gaps. -/
theorem partA_prod_div_eq_pairProd (hU hL : ℕ → ℕ → G) (b : ℤ → ℕ → G)
    (hb : ∀ a l : ℕ, b a l = hL a l / hU a l) (hC : Y.ColCond) (μ lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    (∏ c ∈ lam.cells.filter (Y.PartALam μ lam),
        hL (lam.arm c) (lam.leg c) / hU (lam.arm c) (lam.leg c)) /
      (∏ c ∈ μ.cells.filter (Y.PartAMu μ lam),
        hL (μ.arm c) (μ.leg c) / hU (μ.arm c) (μ.leg c)) =
      Y.pairProd μ lam b := by
  simp only [← hb]
  rw [pairProd_eq_div_not_exc hlam,
    prod_LamI_not_exc (fun j k c hτ hc => excLam_of_lt hC hlam hgap hτ hc),
    prod_MuI_not_exc hlam (fun j k c hτ hk hc => excMu_of_le hC hlam hgap hτ hk hc)
      (fun j c hτ => lt_rowLen_of_MuI_succ hgap hτ)]

/-- **(ii) Part A has as many cells of `λ` as of `μ`** (note §10.4, Step 4, last paragraph).
Uses the column condition, `λ_j = μ_j + chi j` and the row gaps. -/
theorem card_partALam_eq_card_partAMu (hC : Y.ColCond) (μ lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    (lam.cells.filter (Y.PartALam μ lam)).card = (μ.cells.filter (Y.PartAMu μ lam)).card := by
  rw [← card_LamI_not_exc (fun j k c hτ hc => excLam_of_lt hC hlam hgap hτ hc),
    ← card_MuI_not_exc hlam (fun j k c hτ hk hc => excMu_of_le hC hlam hgap hτ hk hc)
      (fun j c hτ => lt_rowLen_of_MuI_succ hgap hτ)]
  have e1 := Finset.card_filter_add_card_filter_not (s := Y.LamI lam) (Y.ExcLam μ)
  have e2 := Finset.card_filter_add_card_filter_not (s := Y.MuI μ lam) (Y.ExcMu lam)
  have e3 := card_LamI_exc (Y := Y) (μ := μ) hlam
  have e4 := card_LamI_eq_card_MuI (Y := Y) hlam
  omega

/-- **(iii)** A cell of `λ` in Part A has leg at least `1`. No hypothesis is needed: the pair
`j < k` that names the cell `(j, c)` has `c < l k`, so `(k, c)` is a cell of `λ`. -/
theorem one_le_leg_of_partALam (μ lam : YoungDiagram) {c : ℕ × ℕ}
    (hc : Y.PartALam μ lam c) : 1 ≤ lam.leg c := by
  obtain ⟨k, -, hjk, -, hck, -⟩ := hc
  have := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hck)
  unfold leg
  omega

/-- **(iv)** Under the row gaps, a cell `(p, c)` with `m (p+1) ≤ c < m (p+1) + N p (p+1)` is a
cell of `μ`, it is in Part A (named by the pair `(p, p+1)`, which has no exception), and its
leg is `0`. Uses only the row gaps. -/
theorem partAMu_of_gap (μ lam : YoungDiagram)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) {p c : ℕ}
    (h1 : μ.rowLen (p + 1) ≤ c) (h2 : c < μ.rowLen (p + 1) + Y.N p (p + 1)) :
    (p, c) ∈ μ.cells ∧ Y.PartAMu μ lam (p, c) ∧ μ.leg (p, c) = 0 := by
  have hR : p + 1 < Y.rows := Y.lt_rows_of_N_pos (j := p) (by omega)
  have hg := hgap p
  have hpc : (p, c) ∈ μ := mem_iff_lt_rowLen.2 (by omega)
  have hc1 : p < μ.colLen c := mem_iff_lt_colLen.1 hpc
  have hc2 : ¬ p + 1 < μ.colLen c := fun h => by
    have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)
    omega
  refine ⟨(mem_cells _).2 hpc, ?_, ?_⟩
  · unfold PartAMu
    exact ⟨p + 1, Finset.mem_range.2 hR, Nat.lt_succ_self p, h1, h2, fun h => by omega⟩
  · show μ.colLen c - p - 1 = 0
    omega

end MWTab
