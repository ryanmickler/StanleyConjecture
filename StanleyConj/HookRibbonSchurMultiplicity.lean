import StanleyConj.HookRibbonSchurEndpoints

/-!
# Multiplicity and support of a hook

Combinatorial part of HookRibbonMultiplicity. -/

noncomputable section
namespace SymFun.HookRibbon
open YoungDiagram Finset SchurFacts MacdonaldFlow UnionCorr SymFun.HookRibbon.Dilation Classical
variable {μ ρ lam : YoungDiagram} {r l a b : ℕ}

/-- The cells forced into the vertical strip because the horizontal
strip cannot add two boxes in the same column. -/
def forcedCells (μ lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  (skewCells μ lam).filter fun c => (c.1+1,c.2) ∈ skewCells μ lam

/-- The choices of intermediate diagram for a column of size l followed
by a row of size r+1. -/
def stripPaths (μ lam : YoungDiagram) (r l : ℕ) : Finset YoungDiagram :=
  (vStrips μ l).filter fun ρ => lam.transpose ∈ vStrips ρ.transpose (r+1)

/-- The optional starts never include a forced cell. -/
private theorem forced_disjoint (μ lam : YoungDiagram) :
    Disjoint (forcedCells μ lam) (starts μ lam) :=
  disjoint_left.mpr fun _ hc hd => (mem_filter.mp hd).2.1 (mem_filter.mp hc).2

/-- Both a forced cell and an optional start occupy the first new
column in their row. For a forced cell this uses the absence of squares. -/
private theorem first_new_column (hn : NoSquare μ lam) {i j : ℕ}
    (hc : (i,j) ∈ forcedCells μ lam ∪ starts μ lam) : j = μ.rowLen i := by
  have hs : (i,j) ∈ skewCells μ lam := by
    rcases mem_union.mp hc with h|h <;> exact (mem_filter.mp h).1
  have hle := not_lt.mp (mt mem_iff_lt_rowLen.mpr (mem_sdiff.mp hs).2)
  by_contra! hne
  obtain _|j := j
  · omega
  have hl : (i,j) ∈ skewCells μ lam :=
    mem_sdiff.mpr ⟨lam.up_left_mem le_rfl (Nat.le_succ _) (mem_sdiff.mp hs).1,
      fun h => by have := mem_iff_lt_rowLen.mp h; omega⟩
  rcases mem_union.mp hc with hf|ht
  · have hz : (i+1,j+1) ∈ skewCells μ lam := (mem_filter.mp hf).2
    have hu : (i+1,j) ∈ skewCells μ lam :=
      mem_sdiff.mpr ⟨lam.up_left_mem le_rfl (Nat.le_succ _) (mem_sdiff.mp hz).1,
        fun h => (mem_sdiff.mp hl).2 (μ.up_left_mem (Nat.le_succ _) le_rfl h)⟩
    exact hn (i,j) hl hs hu hz
  · exact ((mem_filter.mp ht).2.2.resolve_left (Nat.succ_ne_zero _)) hl

/-- A Pieri path adds every forced cell, and any other addition is
an optional start. -/
private theorem path_bounds (h : ρ ∈ stripPaths μ lam r l) :
    forcedCells μ lam ⊆ skewCells μ ρ ∧
    skewCells μ ρ ⊆ forcedCells μ lam ∪ starts μ lam := by
  obtain ⟨hv,ht⟩ := mem_filter.mp h
  have hl := transpose_le_iff.mp ((mem_vStrips_iff _ _ _).mp ht).2.1
  constructor
  · rintro ⟨i,j⟩ hc
    exact lower_mem ht (mem_filter.mp hc).1 (mem_filter.mp hc).2
  · rintro ⟨i,j⟩ hc
    obtain ⟨hr,hm⟩ := mem_sdiff.mp hc
    have hs : (i,j) ∈ skewCells μ lam := mem_sdiff.mpr ⟨hl hr,hm⟩
    by_cases hy : (i+1,j) ∈ skewCells μ lam
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,hy⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hs,hy,?_⟩)
    by_cases hz : j = 0
    · exact Or.inl hz
    right
    intro hx
    have he := ((mem_vStrips_iff _ _ _).mp hv).2.2 i
    have h₁ := mem_iff_lt_rowLen.mp hr
    have h₂ := not_lt.mp (mt mem_iff_lt_rowLen.mpr (mem_sdiff.mp hx).2)
    dsimp at h₂
    omega

/-- For a prescribed subset of starts the candidate intermediate cells
form a partition. In a lower row of a new cell the cell directly below
is either old or forced. -/
private theorem path_exists (hm : μ ≤ lam) (hn : NoSquare μ lam)
    (hs : lam.size = μ.size + l + (r+1)) {D : Finset (ℕ × ℕ)}
    (hd : D ⊆ starts μ lam) (hc : (forcedCells μ lam ∪ D).card = l) :
    ∃ ρ ∈ stripPaths μ lam r l, skewCells μ ρ = forcedCells μ lam ∪ D := by
  let V := forcedCells μ lam ∪ D
  have hsub : V ⊆ skewCells μ lam := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp (hd h)).1
  have hfirst {i j : ℕ} (h : (i,j) ∈ V) : j = μ.rowLen i :=
    first_new_column hn ((union_subset_union (Subset.refl _) hd) h)
  have hlow : IsLowerSet (↑(μ.cells ∪ V) : Set (ℕ × ℕ)) := by
    rintro ⟨i,j⟩ ⟨u,v⟩ hle h
    obtain ⟨hu,hv⟩ := Prod.mk_le_mk.mp hle
    apply mem_union.mpr
    rcases mem_union.mp h with hμ|hx
    · exact Or.inl (μ.up_left_mem hu hv hμ)
    by_cases he : (u,v) ∈ μ
    · exact Or.inl he
    right
    have hlam := (mem_sdiff.mp (hsub hx)).1
    have he' := not_lt.mp (mt mem_iff_lt_rowLen.mpr he)
    have := μ.rowLen_anti u i hu
    have hix := hfirst hx
    have hvj : v = j := by omega
    subst v
    rcases hu.eq_or_lt with rfl|hu
    · exact hx
    have ha : (u,j) ∈ skewCells μ lam :=
      mem_sdiff.mpr ⟨lam.up_left_mem hu.le le_rfl hlam, he⟩
    have hb : (u+1,j) ∈ skewCells μ lam :=
      mem_sdiff.mpr ⟨lam.up_left_mem hu le_rfl hlam,
        fun ht => he (μ.up_left_mem (Nat.le_succ _) le_rfl ht)⟩
    exact mem_union_left _ (mem_filter.mpr ⟨ha,hb⟩)
  let τ : YoungDiagram := ⟨μ.cells ∪ V,hlow⟩
  have hdis : Disjoint μ.cells V :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hsub hy)).2 hx
  have hτ : τ.size = μ.size + l := by
    change (μ.cells ∪ V).card = μ.cells.card + l
    rw [card_union_of_disjoint hdis, show V.card = l from hc]
  have hmt : μ ≤ τ := cells_subset_iff.mp subset_union_left
  have htl : τ ≤ lam :=
    cells_subset_iff.mp (union_subset (cells_subset_iff.mpr hm)
      (hsub.trans sdiff_subset))
  have hsk : skewCells μ τ = V := by
    ext x
    change x ∈ (μ.cells ∪ V) \ μ.cells ↔ _
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,
      fun h => ⟨Or.inr h,(mem_sdiff.mp (hsub h)).2⟩⟩
  refine ⟨τ,mem_filter.mpr ⟨(mem_vStrips_iff _ _ _).mpr ⟨hτ,hmt,?_⟩,
    (mem_vStrips_iff _ _ _).mpr ⟨?_,transpose_le_iff.mpr htl,?_⟩⟩,hsk⟩
  · intro i
    by_contra! he
    have hh : (i,μ.rowLen i+1) ∈ skewCells μ τ :=
      mem_sdiff.mpr ⟨mem_iff_lt_rowLen.mpr he,fun h => by
        have := mem_iff_lt_rowLen.mp h; omega⟩
    rw [hsk] at hh
    have := hfirst hh
    omega
  · simpa only [size_transpose,hτ] using hs
  · intro j
    rw [rowLen_transpose, rowLen_transpose]
    by_contra! he
    have hy : (τ.colLen j+1,j) ∈ lam := mem_iff_lt_colLen.mpr he
    have hz : (τ.colLen j,j) ∉ τ := mt mem_iff_lt_colLen.mp (lt_irrefl _)
    have ha : (τ.colLen j,j) ∈ skewCells μ lam := mem_sdiff.mpr
      ⟨lam.up_left_mem (Nat.le_succ _) le_rfl hy,fun h => hz (hmt h)⟩
    have hb : (τ.colLen j+1,j) ∈ skewCells μ lam := mem_sdiff.mpr
      ⟨hy,fun h => hz (τ.up_left_mem (Nat.le_succ _) le_rfl (hmt h))⟩
    have hh : (τ.colLen j,j) ∈ V := mem_union_left _ (mem_filter.mpr ⟨ha,hb⟩)
    exact hz (mem_union_right μ.cells hh)

/-- The number of column-then-row Pieri paths is the binomial coefficient
choosing b upper left endpoints in addition to the forced cells. -/
theorem card_stripPaths (hm : μ ≤ lam) (hn : NoSquare μ lam)
    (hs : lam.size = μ.size + l + (r+1)) (hv : l = b + skewVEdges μ lam) :
    (stripPaths μ lam r l).card = (starts μ lam).card.choose b := by
  rw [← card_powersetCard]
  have hdec {τ : YoungDiagram} (h : τ ∈ stripPaths μ lam r l) :
      μ.cells ∪ (forcedCells μ lam ∪ (skewCells μ τ \ forcedCells μ lam)) = τ.cells := by
    rw [union_sdiff_of_subset (path_bounds h).1]
    exact union_sdiff_of_subset (cells_subset_iff.mpr
      ((mem_vStrips_iff _ _ _).mp (mem_filter.mp h).1).2.1)
  refine card_bij (fun τ _ => skewCells μ τ \ forcedCells μ lam) ?_ ?_ ?_
  · intro τ h
    refine mem_powersetCard.mpr ⟨?_,?_⟩
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact (mem_union.mp ((path_bounds h).2 h₁)).resolve_left h₂
    · obtain ⟨hz,hle,_⟩ := (mem_vStrips_iff _ _ _).mp (mem_filter.mp h).1
      rw [card_sdiff_of_subset (path_bounds h).1, skewCells,
        card_sdiff_of_subset (cells_subset_iff.mpr hle)]
      change τ.size - μ.size - skewVEdges μ lam = b
      omega
  · intro τ h σ g he
    apply YoungDiagram.ext
    rw [← hdec h, ← hdec g, he]
  · intro D hd
    obtain ⟨hsu,hca⟩ := mem_powersetCard.mp hd
    have hdis := (forced_disjoint μ lam).mono_right hsu
    have hc : (forcedCells μ lam ∪ D).card = l := by
      rw [card_union_of_disjoint hdis, hca]
      exact (Nat.add_comm _ _).trans hv.symm
    obtain ⟨τ,hτ,he⟩ := path_exists hm hn hs hsu hc
    exact ⟨τ,hτ,by rw [he,union_sdiff_cancel_left hdis]⟩

/-- Sum of the hook coefficients in the Schur expansion of a row
times a column, counted by intermediate partitions. -/
theorem sum_lrCoeff_eq_paths (μ lam : YoungDiagram) (r l : ℕ) :
    (∑ θ ∈ vStrips (rect (r+1) 1) l, lrCoeff μ θ lam) =
    ((stripPaths μ lam r l).card : ℚ) := by
  rw [row_column_sum]
  simp only [lrCoeff_row, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, stripPaths]

/-- A diagram with only one possible long row is determined by the
length of that row and the total number of boxes. -/
private theorem eq_hook_of_rowLen (h : ρ.rowLen 0 = r+1)
    (hy : ∀ i, 0 < i → ρ.rowLen i ≤ 1) (hs : ρ.size = r+l+1) :
    ρ = hookShape r l := by
  apply YoungDiagram.ext
  refine eq_of_subset_of_card_le ?_ (show (hookShape r l).size ≤ ρ.size by
    rw [hs,size_hookShape])
  rintro ⟨i,j⟩ hc
  rw [mem_cells,mem_hookShape_pair]
  have hx := mem_iff_lt_rowLen.mp hc
  by_cases hi : i = 0
  · subst i
    exact Or.inl ⟨rfl,by omega⟩
  have hj : j = 0 := by have := hy i (by omega); omega
  refine Or.inr ⟨hj,?_⟩
  have hsub : (hookShape r i).cells ⊆ ρ.cells := by
    rintro ⟨u,v⟩ hh
    rw [mem_cells, mem_hookShape_pair] at hh
    rcases hh with ⟨rfl,hu⟩|⟨rfl,hu⟩
    · exact mem_iff_lt_rowLen.mpr (by omega)
    · exact ρ.up_left_mem hu (Nat.zero_le _) hc
  have hcard : (hookShape r i).size ≤ ρ.size := card_le_card hsub
  rw [size_hookShape,hs] at hcard
  omega

/-- For positive column length, multiplying a row by a column gives
exactly the two adjacent hooks. -/
theorem vStrips_row_succ (r l : ℕ) :
    vStrips (rect (r+1) 1) (l+1) = {hookShape r (l+1),hookShape (r+1) l} := by
  ext τ
  rw [mem_insert, mem_singleton]
  constructor
  · intro h
    obtain ⟨hs,hle,hy⟩ := (mem_vStrips_iff _ _ _).mp h
    rw [PairForm.size_rect] at hs
    have hm : (0,r) ∈ rect (r+1) 1 := by simp [mem_iff_lt_rowLen,rowLen_rect]
    have he := mem_iff_lt_rowLen.mp (hle hm)
    have hz := hy 0
    simp only [rowLen_rect, Nat.lt_one_iff, ↓reduceIte] at hz
    have hu (i : ℕ) (hi : 0 < i) : τ.rowLen i ≤ 1 := by
      simpa [rowLen_rect,show ¬i < 1 by omega] using hy i
    rcases (show τ.rowLen 0 = r+1 ∨ τ.rowLen 0 = r+1+1 by omega) with h₁|h₁
    · exact Or.inl (eq_hook_of_rowLen h₁ hu (by omega))
    · exact Or.inr (eq_hook_of_rowLen h₁ hu (by omega))
  · rintro (rfl|rfl)
    · exact hookShape_mem_vStrips r (l+1)
    rw [mem_vStrips_iff, size_hookShape, PairForm.size_rect]
    refine ⟨by omega,?_,?_⟩
    · rintro ⟨i,j⟩ hh
      rw [mem_iff_lt_rowLen,rowLen_rect] at hh
      rw [mem_hookShape_pair]
      split at hh <;> omega
    · intro i
      by_contra! he
      have hh := mem_iff_lt_rowLen.mpr he
      rw [mem_hookShape_pair,rowLen_rect] at hh
      split at hh <;> omega

/-- The Pieri path count is the sum of two consecutive hook
multiplicities when the column has positive size. -/
theorem paths_succ (μ lam : YoungDiagram) (r l : ℕ) :
    lrCoeff μ (hookShape r (l+1)) lam + lrCoeff μ (hookShape (r+1) l) lam =
      ((stripPaths μ lam r (l+1)).card : ℚ) := by
  have hn : hookShape r (l+1) ≠ hookShape (r+1) l := by
    intro he
    have h : (0,r+1) ∈ hookShape (r+1) l := mem_hookShape_pair.mpr (by omega)
    rw [← he,mem_hookShape_pair] at h
    omega
  rw [← sum_lrCoeff_eq_paths, vStrips_row_succ, sum_pair hn]

/-- With no vertical additions the first intermediate is the initial
row itself. -/
private theorem strips_zero (μ : YoungDiagram) : vStrips μ 0 = {μ} := by
  ext ρ
  rw [mem_vStrips_iff, mem_singleton]
  constructor
  · rintro ⟨hs,hle,_⟩
    symm
    exact YoungDiagram.ext (eq_of_subset_of_card_le (cells_subset_iff.mpr hle)
      (show ρ.size ≤ μ.size by omega))
  · rintro rfl
    exact ⟨rfl,le_rfl,fun _ => Nat.le_succ _⟩

/-- If the leg cannot cover every vertical edge then the Schur
coefficient vanishes. -/
theorem lrCoeff_zero_of_leg_lt (h : l < skewVEdges μ lam) :
    lrCoeff μ (hookShape r l) lam = 0 := by
  have hn : 0 ≤ lrCoeff μ (hookShape r l) lam := by
    rw [lrCoeff_eq_card_tableaux]
    positivity
  exact le_antisymm (not_lt.mp fun hp => h.not_ge (vertical_le_leg hp)) hn

/-- For a skew shape without squares, the number of LR tableaux of
hook content is `choose (a+b) b` when the residual arm and leg are a
and b. No support or multiplicity hypothesis is needed. -/
theorem lrCoeff_hook_of_edges (hm : μ ≤ lam) (hn : NoSquare μ lam)
    (hs : lam.size = μ.size + l + (r+1))
    (hh : r = a + skewHEdges μ lam) (hv : l = b + skewVEdges μ lam) :
    lrCoeff μ (hookShape r l) lam = ((a+b).choose b : ℚ) := by
  induction b generalizing r l a with
  | zero =>
    have he := card_stripPaths hm hn hs hv
    rw [Nat.choose_zero_right] at he
    rw [Nat.choose_zero_right, Nat.cast_one]
    cases l with
    | zero =>
      have hp := sum_lrCoeff_eq_paths μ lam r 0
      rw [strips_zero, sum_singleton, he, Nat.cast_one] at hp
      have hr : hookShape r 0 = rect (r+1) 1 :=
        by simpa only [strips_zero, mem_singleton] using hookShape_mem_vStrips r 0
      rw [hr]
      exact hp
    | succ l =>
      have hp := paths_succ μ lam r l
      rw [lrCoeff_zero_of_leg_lt (r := r+1) (l := l) (by omega),
        add_zero, he, Nat.cast_one] at hp
      exact hp
  | succ b ih =>
    obtain _|l := l
    · omega
    have hc := card_starts hn
    rw [skewCells, card_sdiff_of_subset (cells_subset_iff.mpr hm)] at hc
    change (starts μ lam).card + skewHEdges μ lam + skewVEdges μ lam =
      lam.size - μ.size at hc
    have hct : (starts μ lam).card = (a+b+1)+1 := by omega
    have hp := paths_succ μ lam r l
    have hp' := ih (r := r+1) (l := l) (a := a+1) (by omega) (by omega) (by omega)
    rw [card_stripPaths hm hn hs hv, hct, Nat.choose_succ_succ', Nat.cast_add, hp',
      show a+1+b = a+b+1 by omega] at hp
    rw [show a+b.succ = a+b+1 by omega]
    exact add_right_cancel (hp.trans (add_comm _ _))

/-- Schur support for a hook is equivalent to containment, the size
condition, absence of squares and the two edge bounds. -/
theorem schurSupported_hook_iff :
    SchurSupported μ (hookShape r l) lam ↔
      μ ≤ lam ∧ lam.size = μ.size + l + (r+1) ∧ NoSquare μ lam ∧
        skewHEdges μ lam ≤ r ∧ skewVEdges μ lam ≤ l := by
  constructor
  · intro h
    obtain ⟨τ,hτ,ht⟩ := exists_hook_strip_path h
    have hm := ((mem_vStrips_iff _ _ _).mp hτ).2.1
    have hl := transpose_le_iff.mp ((mem_vStrips_iff _ _ _).mp ht).2.1
    refine ⟨hm.trans hl, ?_, noSquare_of_hook h, horizontal_le_arm h, vertical_le_leg h⟩
    rw [← h.size, size_hookShape]
    omega
  · rintro ⟨hm,hs,hn,hh,hv⟩
    rw [SchurSupported, lrCoeff_hook_of_edges hm hn hs (Nat.sub_add_cancel hh).symm
      (Nat.sub_add_cancel hv).symm]
    exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)

end SymFun.HookRibbon
