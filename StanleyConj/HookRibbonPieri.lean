import StanleyConj.HookRibbonNodes
import StanleyConj.HookRibbonDual
import StanleyConj.MacPieriHolds
import StanleyConj.MacNormFormula

/-!
# The double Pieri sum over the intermediate diagrams

For a skew diagram `λ/ν` without squares, with `n` active rows and `p` components, the
intermediate diagrams `ρ` of the double Pieri rule with `|ρ/ν| = s` correspond to the subsets of
size `n - s` of the set of components: `I` is the set of components whose first cell is not in
`ρ` (`Mid.eq_of_skip`, `exists_mid`). So the double Pieri sum is `pathBase ν λ · χ_{n-s}`
(`pieriSum_eq`).

We also evaluate the node product: `β^d D = q^{|λ/ν| - s} t^s` for `s + d = n`
(`pow_mul_nodeProd`).

The correspondence is in §2 of Codex's `bdd_hook_ribbons.md` (12 December 2026, `52e4bc7`),
unpublished and ours.
-/

open YoungDiagram Finset

noncomputable section

namespace SymFun.HookRibbon

local notation "β" => macQ / macT

variable {ν ρ lam : YoungDiagram}

/-! ### Intermediate diagrams and sets of components -/

/-- A diagram is determined by its row lengths. -/
theorem eq_of_rowLen {σ τ : YoungDiagram} (h : ∀ i, σ.rowLen i = τ.rowLen i) : σ = τ := by
  refine YoungDiagram.ext (Finset.ext ?_)
  rintro ⟨i, c⟩
  rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, h]

/-- Containment of diagrams from the row lengths. -/
theorem le_of_rowLen {σ τ : YoungDiagram} (h : ∀ i, σ.rowLen i ≤ τ.rowLen i) : σ ≤ τ := by
  rintro ⟨i, c⟩ hc
  exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hc).trans_le (h i))

/-- The row lengths of an intermediate diagram, in terms of its skipped top rows. -/
theorem Mid.rowLen_eq (h : Mid ν ρ lam) (i : ℕ) :
    ρ.rowLen i = ν.rowLen i + if i ∈ actRows ν lam \ skip ν ρ lam then 1 else 0 := by
  by_cases ha : i ∈ actRows ν lam
  · by_cases hs : i ∈ skip ν ρ lam
    · rw [ite_eq_right (fun hm => (mem_sdiff.mp hm).2 hs), of_skip hs, add_zero]
    · rw [ite_eq_left (mem_sdiff.mpr ⟨ha, hs⟩)]
      rw [actRows_eq, tops_eq ν ρ lam, mem_union, mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact absurd ha hs
      · exact h.of_kept ha
      · exact (h.of_inner ha).1
  · rw [ite_eq_right (fun hm => ha (mem_sdiff.mp hm).1), (h.of_not_act ha).1, add_zero]

/-- An intermediate diagram is determined by its skipped top rows. -/
theorem Mid.eq_of_skip {ρ' : YoungDiagram} (h : Mid ν ρ lam) (h' : Mid ν ρ' lam)
    (hs : skip ν ρ lam = skip ν ρ' lam) : ρ = ρ' :=
  eq_of_rowLen fun i => by rw [h.rowLen_eq, h'.rowLen_eq, hs]

/-- The size of an intermediate diagram. The vertical strip has one cell in every active row that
is not a skipped top row. -/
theorem Mid.size_add (h : Mid ν ρ lam) :
    ρ.size + (skip ν ρ lam).card = ν.size + (actRows ν lam).card := by
  have hl (σ : YoungDiagram) (hσ : σ ≤ lam) :
      σ.size = ∑ i ∈ range lam.length, σ.rowLen i :=
    YoungDiagram.size_eq_sum_range σ (MacDual.colLen_le_of_le hσ 0)
  have hsub : actRows ν lam \ skip ν ρ lam ⊆ range lam.length :=
    sdiff_subset.trans (filter_subset _ _)
  have hskip : skip ν ρ lam ⊆ actRows ν lam := (filter_subset _ _).trans (filter_subset _ _)
  have hc := card_sdiff_add_card_eq_card hskip
  rw [hl ρ h.le_right, hl ν (h.le_left.trans h.le_right), sum_congr rfl fun i _ => h.rowLen_eq i,
    sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const,
    smul_eq_mul, mul_one, add_assoc, hc]

/-- **Every set of components occurs.** For a skew diagram without squares and a set `I` of top
rows there is an intermediate diagram whose skipped top rows are `I`. -/
theorem exists_mid (h : Rib ν lam) {I : Finset ℕ} (hI : I ⊆ tops ν lam) :
    ∃ ρ, Mid ν ρ lam ∧ skip ν ρ lam = I := by
  let f : ℕ → ℕ := fun i => ν.rowLen i + if i ∈ actRows ν lam \ I then 1 else 0
  have hle := rowLen_mono_diagram h.le
  have hf : Antitone f := by
    refine antitone_nat_of_succ_le fun i => ?_
    have h1 := ν.rowLen_anti i (i + 1) (Nat.le_succ i)
    have h2 := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
    dsimp only [f]
    split_ifs with h3 h4 h4
    · omega
    · have h5 := mem_actRows.mp (mem_sdiff.mp h3).1
      by_contra hn
      refine h4 (mem_sdiff.mpr ⟨mem_actRows.mpr (by omega), fun h6 => ?_⟩)
      have := (mem_tops.mp (hI h6)).2
      omega
    · omega
    · omega
  let ρ : YoungDiagram := YoungDiagram.ofAntitone (fun i : Fin lam.length => f i) fun _ _ hij => hf hij
  have hr (i : ℕ) : ρ.rowLen i = f i := by
    by_cases hi : i < lam.length
    · exact YoungDiagram.rowLen_ofAntitone (fun i : Fin lam.length => f i) _ ⟨i, hi⟩
    · have h1 : lam.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_length_le (not_lt.mp hi)
      have h2 := hle i
      have h3 : i ∉ actRows ν lam := fun hm => by have := mem_actRows.mp hm; omega
      refine (YoungDiagram.rowLen_eq_zero_of_length_le
        ((YoungDiagram.length_ofAntitone_le _ _).trans (not_lt.mp hi))).trans ?_
      dsimp only [f]
      rw [ite_eq_right fun hm => h3 (mem_sdiff.mp hm).1]
      omega
  have hmid : Mid ν ρ lam := by
    refine ⟨le_of_rowLen fun i => ?_, le_of_rowLen fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hr]; exact Nat.le_add_right _ _
    · rw [hr]
      dsimp only [f]
      split_ifs with h1
      · exact mem_actRows.mp (mem_sdiff.mp h1).1
      · exact hle i
    · rw [hr]
      dsimp only [f]
      split_ifs <;> omega
    · rw [hr]
      dsimp only [f]
      have h1 := h.step i
      split_ifs with h2
      · exact h1
      · by_cases h3 : i ∈ actRows ν lam
        · have h4 : i ∈ I := by_contra fun h4 => h2 (mem_sdiff.mpr ⟨h3, h4⟩)
          exact (mem_tops.mp (hI h4)).2
        · have h4 := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
          rw [mem_actRows] at h3
          omega
  refine ⟨ρ, hmid, ?_⟩
  ext i
  rw [skip, mem_filter, hr]
  dsimp only [f]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    rw [ite_eq_left (mem_sdiff.mpr ⟨(mem_filter.mp h1).1, h3⟩)] at h2
    omega
  · intro h1
    exact ⟨hI h1, by rw [ite_eq_right fun hm => (mem_sdiff.mp hm).2 h1, add_zero]⟩

/-! ### The Pieri rules including the empty strip -/

open Classical in
/-- Membership in the set of vertical strips. -/
theorem mem_vStrips {r : ℕ} :
    ρ ∈ vStrips ν r ↔ ρ.size = ν.size + r ∧ ν ≤ ρ ∧ ∀ i, ρ.rowLen i ≤ ν.rowLen i + 1 := by
  rw [vStrips, mem_filter, PairForm.mem_partitionsOf]

open Classical in
/-- Membership in the set of horizontal strips. -/
theorem mem_hStrips {r : ℕ} :
    lam ∈ hStrips ρ r ↔ lam.size = ρ.size + r ∧ ρ ≤ lam ∧ ∀ i, lam.rowLen (i + 1) ≤ ρ.rowLen i := by
  rw [hStrips, mem_filter, PairForm.mem_partitionsOf]

/-- A strip of size zero leaves the diagram unchanged. -/
private theorem eq_of_size_zero {σ τ : YoungDiagram} (hs : τ.size = σ.size + 0) (h : σ ≤ τ) :
    τ = σ :=
  (YoungDiagram.ext (eq_of_subset_of_card_le (cells_subset_iff.mpr h)
    (show τ.size ≤ σ.size by omega))).symm

/-- The vertical Pieri rule for every `r ≥ 0`. For `r ≥ 1` this is Macdonald VI (6.24)(iv). -/
theorem mul_eFun {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν : YoungDiagram) (r : ℕ) :
    P ν * eFun r = ∑ ρ ∈ vStrips ν r, vPieriCoeff ν ρ • P ρ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h : vStrips ν 0 = {ν} := by
      ext ρ
      rw [mem_vStrips, mem_singleton]
      exact ⟨fun h => eq_of_size_zero h.1 h.2.1, by rintro rfl; exact ⟨rfl, le_rfl, fun _ => Nat.le_succ _⟩⟩
    have h1 : vPieriCoeff ν ν = 1 := by simp [vPieriCoeff]
    rw [h, sum_singleton, h1, one_smul, eFun_zero, mul_one]
  · exact macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hP ν r hr

/-- The horizontal Pieri rule for every `r ≥ 0`. For `r ≥ 1` this is Macdonald VI (6.24)(i). -/
theorem mul_gFun {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ρ : YoungDiagram) (r : ℕ) :
    P ρ * gFun macQ macT r = ∑ lam ∈ hStrips ρ r, hPieriCoeff ρ lam • P lam := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h : hStrips ρ 0 = {ρ} := by
      ext σ
      rw [mem_hStrips, mem_singleton]
      exact ⟨fun h => eq_of_size_zero h.1 h.2.1, by
        rintro rfl; exact ⟨rfl, le_rfl, fun i => σ.rowLen_anti _ _ (Nat.le_succ i)⟩⟩
    have h1 : hPieriCoeff ρ ρ = 1 := by
      rw [hPieriCoeff]
      exact prod_eq_one fun s _ => div_self (MacDual.macBox_ne_zero _ _)
    rw [h, sum_singleton, h1, one_smul, gFun_zero, mul_one]
  · exact macdonald1995_vi_eq_6_24_i_horizontal_pieri_holds P hP ρ r hr

/-! ### The double Pieri sum -/

open Classical in
/-- The double Pieri sum: the sum of `ψ'_{ρ/ν} φ_{λ/ρ}` over the diagrams `ρ` with `ρ/ν` a vertical
strip of size `s` and `λ/ρ` a horizontal strip of size `j`. -/
def pieriSum (ν lam : YoungDiagram) (s j : ℕ) : QQt :=
  ∑ ρ ∈ (vStrips ν s).filter fun ρ => lam ∈ hStrips ρ j, vPieriCoeff ν ρ * hPieriCoeff ρ lam

/-- The coefficient of `P_λ` in `P_ν e_s g_j` is the double Pieri sum. -/
theorem macForm_mul_eFun_mul_gFun {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν lam : YoungDiagram) (s j : ℕ) :
    macForm macQ macT (P ν * eFun s * gFun macQ macT j) (P lam) =
      pieriSum ν lam s j * macForm macQ macT (P lam) (P lam) := by
  classical
  have h1 (ρ : YoungDiagram) : macForm macQ macT (P ρ * gFun macQ macT j) (P lam) =
      if lam ∈ hStrips ρ j then hPieriCoeff ρ lam * macForm macQ macT (P lam) (P lam) else 0 := by
    rw [mul_gFun hP, MacCongruence.macForm_sum_smul_left']
    split_ifs with h
    · exact sum_eq_single_of_mem lam h fun κ _ hκ => by
        rw [show macForm macQ macT (P κ) (P lam) = 0 from hP.orthogonal κ lam hκ, mul_zero]
    · exact sum_eq_zero fun κ hκ => by
        rw [show macForm macQ macT (P κ) (P lam) = 0 from
          hP.orthogonal κ lam fun h' => h (h' ▸ hκ), mul_zero]
  rw [mul_eFun hP, sum_mul]
  simp_rw [smul_mul_assoc]
  rw [MacCongruence.macForm_sum_smul_left', pieriSum, sum_mul, sum_filter]
  refine sum_congr rfl fun ρ _ => ?_
  rw [h1]
  split_ifs
  · rw [mul_assoc]
  · rw [mul_zero]

/-- The diagrams in the double Pieri sum are the intermediate diagrams of the given size. -/
theorem mem_paths {s j : ℕ} :
    (ρ ∈ vStrips ν s ∧ lam ∈ hStrips ρ j) ↔
      Mid ν ρ lam ∧ ρ.size = ν.size + s ∧ lam.size = ρ.size + j := by
  rw [mem_vStrips, mem_hStrips]
  exact ⟨fun h => ⟨⟨h.1.2.1, h.2.2.1, h.1.2.2, h.2.2.2⟩, h.1.1, h.2.1⟩,
    fun h => ⟨⟨h.2.1, h.1.le_left, h.1.vert⟩, h.2.2, h.1.le_right, h.1.horiz⟩⟩

/-- A nonzero double Pieri sum has an intermediate diagram. -/
theorem exists_of_pieriSum_ne {s j : ℕ} (h : pieriSum ν lam s j ≠ 0) :
    ∃ ρ, Mid ν ρ lam ∧ ρ.size = ν.size + s ∧ lam.size = ρ.size + j := by
  classical
  obtain ⟨ρ, hρ, -⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨ρ, mem_paths.mp (mem_filter.mp hρ)⟩

/-- **The double Pieri sum is a sum over sets of components.** Let `λ/ν` have no square and let
`s + d` be the number of active rows. The sum over the intermediate diagrams with `s` cells in the
vertical strip is `pathBase ν λ · χ_d`. -/
theorem pieriSum_eq (h : Rib ν lam) {s j d : ℕ} (hs : s + d = (actRows ν lam).card)
    (hsize : lam.size = ν.size + s + j) :
    pieriSum ν lam s j =
      pathBase ν lam * chi (tops ν lam).card β (nodeX ν lam) (nodeY ν lam) d := by
  classical
  rw [chi_nodes, pieriSum, mul_sum, mul_sum]
  refine sum_bij (fun ρ _ => skip ν ρ lam) ?_ ?_ ?_ ?_
  · intro ρ hρ
    have h0 := mem_filter.mp hρ
    obtain ⟨h1, h2, -⟩ := mem_paths.mp h0
    have h3 := h1.size_add
    have h4 : (skip ν ρ lam).card = d := by omega
    exact mem_powersetCard.mpr ⟨skip_subset ν ρ lam, h4⟩
  · intro ρ hρ ρ' hρ' he
    have h1 := mem_filter.mp hρ
    have h2 := mem_filter.mp hρ'
    exact (mem_paths.mp h1).1.eq_of_skip (mem_paths.mp h2).1 he
  · intro I hI
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hI
    obtain ⟨ρ, hρ, he⟩ := exists_mid h h1
    have := hρ.size_add
    rw [he] at this
    exact ⟨ρ, mem_filter.mpr (mem_paths.mpr ⟨hρ, by omega, by omega⟩), he⟩
  · intro ρ hρ
    have h0 := mem_filter.mp hρ
    obtain ⟨h1, h2, -⟩ := mem_paths.mp h0
    have h3 := h1.size_add
    rw [h1.path_nodes, show (skip ν ρ lam).card = d by omega]

/-- With more cells in the vertical strip than active rows the double Pieri sum is zero. -/
theorem pieriSum_eq_zero {s j : ℕ} (hs : (actRows ν lam).card < s) : pieriSum ν lam s j = 0 := by
  by_contra hne
  obtain ⟨ρ, h1, h2, -⟩ := exists_of_pieriSum_ne hne
  have := h1.size_add
  omega

/-! ### The node product -/

/-- The number of active rows is at most the number of cells of `λ/ν`. -/
theorem size_eq_add_sum (h : ν ≤ lam) :
    lam.size = ν.size + ∑ i ∈ actRows ν lam, (lam.rowLen i - ν.rowLen i) := by
  have hle := rowLen_mono_diagram h
  rw [YoungDiagram.size_eq_sum_range lam (n := lam.length) le_rfl,
    YoungDiagram.size_eq_sum_range ν (n := lam.length) (MacDual.colLen_le_of_le h 0), actRows, sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have := hle i
  split_ifs <;> omega

/-- The number of active rows is at most the number of cells of `λ/ν`. -/
theorem card_actRows_le (h : ν ≤ lam) : ν.size + (actRows ν lam).card ≤ lam.size := by
  rw [size_eq_add_sum h, card_eq_sum_ones]
  refine Nat.add_le_add_left (sum_le_sum fun i hi => ?_) _
  have := mem_actRows.mp hi
  omega

/-- The columns with a horizontal edge to their left are the columns of the non-initial cells of
the active rows. -/
theorem linkCols_eq_biUnion (ν lam : YoungDiagram) :
    linkCols ν lam = (actRows ν lam).biUnion fun i => Ioo (ν.rowLen i) (lam.rowLen i) := by
  ext c
  rw [mem_linkCols, mem_biUnion]
  constructor
  · rintro ⟨h0, h1⟩
    have h2 := (lt_col_iff_lt_row lam (ν.colLen (c - 1)) c).mp h1
    have h3 := mt (lt_col_iff_lt_row ν (ν.colLen (c - 1)) (c - 1)).mpr (lt_irrefl _)
    exact ⟨ν.colLen (c - 1), mem_actRows.mpr (by omega), mem_Ioo.mpr (by omega)⟩
  · rintro ⟨i, -, hi⟩
    have h1 := mem_Ioo.mp hi
    have h2 := (lt_col_iff_lt_row lam i c).mpr h1.2
    have h3 := mt (lt_col_iff_lt_row ν i (c - 1)).mp (by omega)
    omega

/-- **Rows, columns, components and cells.** For a skew diagram without squares, the number of
active rows plus the number of active columns is the number of cells plus the number of
components. -/
theorem card_actRows_add_card_actCols (h : Rib ν lam) :
    ν.size + ((actRows ν lam).card + (actCols ν lam).card) = lam.size + (tops ν lam).card := by
  have h1 : (linkCols ν lam).card = ∑ i ∈ actRows ν lam, (lam.rowLen i - ν.rowLen i - 1) := by
    rw [linkCols_eq_biUnion, card_biUnion]
    · exact sum_congr rfl fun i _ => Nat.card_Ioo _ _
    · have key {i j : ℕ} (hij : i < j) :
          Disjoint (Ioo (ν.rowLen i) (lam.rowLen i)) (Ioo (ν.rowLen j) (lam.rowLen j)) := by
        rw [disjoint_left]
        intro c hc hc'
        have h2 := lam.rowLen_anti (i + 1) j hij
        have h3 := h.step i
        have h4 := mem_Ioo.mp hc
        have h5 := mem_Ioo.mp hc'
        omega
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with h2 | h2
      · exact key h2
      · exact (key h2).symm
  have h2 : (actCols ν lam).card = (linkCols ν lam).card + (tops ν lam).card := by
    rw [actCols_eq, card_union_of_disjoint disjoint_link_first, firstCols, card_image_of_injOn first_inj]
  have h3 : (actRows ν lam).card + (linkCols ν lam).card =
      ∑ i ∈ actRows ν lam, (lam.rowLen i - ν.rowLen i) := by
    rw [h1, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_actRows.mp hi
    omega
  have := size_eq_add_sum h.le
  omega

/-- **The node product.** For `s + d` the number of active rows and `|λ/ν| = s + j`, the monomial
`β^d D` is `q^j t^s`. -/
theorem pow_mul_nodeProd (h : Rib ν lam) {s j d : ℕ} (hs : s + d = (actRows ν lam).card)
    (hsize : lam.size = ν.size + s + j) :
    β ^ d * nodeProd (tops ν lam).card β (nodeX ν lam) (nodeY ν lam) = macQ ^ j * macT ^ s := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  have hb : (macQ / macT : QQt) ≠ 0 := div_ne_zero hq ht
  have hX : ∏ i, nodeX ν lam i = ∏ b ∈ tops ν lam, topNode ν b := by
    conv_rhs => rw [← map_topAt, prod_map]
    rfl
  have hY : ∏ i, nodeY ν lam i = ∏ e ∈ bots ν lam, botNode lam e := by
    conv_rhs => rw [← map_botAt, prod_map]
    rfl
  have hin : ∏ i ∈ inner ν lam, topNode ν i =
      β ^ (inner ν lam).card * ∏ i ∈ inner ν lam, botNode lam (i + 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h1 := h.step i
    have h2 := (mem_inner.mp hi).2
    rw [topNode, botNode, show lam.rowLen (i + 1) = ν.rowLen i + 1 by omega, pow_succ, pow_succ]
    field_simp
  have hact : ∏ i ∈ actRows ν lam, topNode ν i =
      macQ ^ (s + j) * ∏ i ∈ actRows ν lam, botNode lam i := by
    have h1 : s + j = ∑ i ∈ actRows ν lam, (lam.rowLen i - ν.rowLen i) := by
      have := size_eq_add_sum h.le
      omega
    rw [h1, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have h2 := mem_actRows.mp hi
    rw [← div_eq_iff (botNode_ne _ _), topNode, botNode, node_div h2.le le_rfl, Nat.sub_self,
      pow_zero, mul_one]
  have hT : (∏ b ∈ tops ν lam, topNode ν b) * β ^ (inner ν lam).card =
      macQ ^ (s + j) * ∏ e ∈ bots ν lam, botNode lam e := by
    have h1 := hact
    rw [actRows_eq, prod_union disjoint_tops_inner, ← actRows_eq, actRows_eq_bots,
      prod_union disjoint_bots_inner_succ, prod_image (add_left_injective 1).injOn, hin] at h1
    have h2 : ∏ i ∈ inner ν lam, botNode lam (i + 1) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => botNode_ne _ _
    apply mul_right_cancel₀ h2
    linear_combination h1
  have hB : ∏ e ∈ bots ν lam, botNode lam e ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => botNode_ne _ _
  have hcard : (actRows ν lam).card = (tops ν lam).card + (inner ν lam).card := by
    rw [actRows_eq, card_union_of_disjoint disjoint_tops_inner]
  have hD : nodeProd (tops ν lam).card β (nodeX ν lam) (nodeY ν lam) * β ^ (actRows ν lam).card =
      macQ ^ (s + j) := by
    rw [nodeProd, prod_div_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      hX, hY, hcard, pow_add]
    have hbp := pow_ne_zero (tops ν lam).card hb
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hbp hB)]
    linear_combination β ^ (tops ν lam).card * hT
  apply mul_right_cancel₀ (pow_ne_zero s hb)
  rw [mul_right_comm, ← pow_add, add_comm d s, hs, mul_comm, hD, pow_add, div_pow]
  field_simp

end SymFun.HookRibbon
