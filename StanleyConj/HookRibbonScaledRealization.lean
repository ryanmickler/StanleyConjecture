import StanleyConj.HookRibbonScaledDiagram

/-!
# Realizing every pair of physical profiles

For (7) of `notes/hook_family/scaled_dilation.md` at `da87d9f`, it suffices
to use ribbons consisting of a bottom row and a leftmost column. We take
the lower closure of these ribbons as output. Deleting the ribbons leaves
a Young diagram because the bounding rectangles are strictly separated
in both row and column order.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset UnionCorr.Window

/-- Rectangles containing successive ribbons, from bottom right to top left.
The extents include both endpoints. -/
structure Layout (p : ℕ) where
  /-- Bottom and top row of each rectangle. -/
  bot : Fin p → ℕ
  /-- Top row. -/
  top : Fin p → ℕ
  /-- Leftmost column. -/
  left : Fin p → ℕ
  /-- Rightmost column. -/
  right : Fin p → ℕ
  /-- Each rectangle contains a row. -/
  rows : ∀ i, bot i ≤ top i
  /-- Each rectangle contains a column. -/
  cols : ∀ i, left i ≤ right i
  /-- Distinct rectangles have disjoint rows and columns in opposite orders. -/
  sep : ∀ i j, i < j → top i < bot j ∧ right j < left i

namespace Layout

variable {p : ℕ} (L : Layout p)

/-- A cell in the bottom row or left column of rectangle `i`. -/
def part (i : Fin p) (c : ℕ × ℕ) : Prop :=
  L.bot i ≤ c.1 ∧ c.1 ≤ L.top i ∧ L.left i ≤ c.2 ∧ c.2 ≤ L.right i ∧
    (c.1 = L.bot i ∨ c.2 = L.left i)

/-- Two comparable cells in the union must belong to the same ribbon. -/
theorem unique {i j : Fin p} {c d} (hc : L.part i c) (hd : L.part j d)
    (h : c ≤ d) : i = j := by
  have h₁ := h.1
  have h₂ := h.2
  unfold part at hc hd
  rcases lt_trichotomy i j with h' | h' | h'
  · have := L.sep i j h'; omega
  · exact h'
  · have := L.sep j i h'; omega

/-- Output obtained by taking the lower closure of all ribbon endpoints. -/
def outer : YoungDiagram where
  cells := univ.biUnion fun i => Iic (L.bot i, L.right i) ∪ Iic (L.top i, L.left i)
  isLowerSet := by
    intro c d hd hc
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hc
    refine mem_biUnion.mpr ⟨i,hi,?_⟩
    simp only [mem_union, mem_Iic] at h ⊢
    exact h.imp (hd.trans ·) (hd.trans ·)

/-- Input obtained by removing all the ribbons from the output. -/
def inner : YoungDiagram := by
  classical
  refine ⟨L.outer.cells.filter (fun c => ¬∃ i, L.part i c), ?_⟩
  intro c d hd hc
  obtain ⟨h,hc⟩ := mem_filter.mp hc
  refine mem_filter.mpr ⟨L.outer.isLowerSet hd h, ?_⟩
  rintro ⟨i,hi⟩
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  simp only [mem_union, mem_Iic, Prod.le_def] at hj
  have h₁ := hd.1
  have h₂ := hd.2
  apply hc
  refine ⟨i,?_⟩
  unfold part at hi ⊢
  have hij : i = j := by
    rcases lt_trichotomy i j with e|e|e
    · have := L.sep i j e
      have := L.cols j
      omega
    · exact e
    · have := L.sep j i e
      have := L.rows j
      omega
  subst j
  have := L.cols i
  have := L.rows i
  omega

/-- The constructed input is contained in the output. -/
theorem le : L.inner ≤ L.outer := by
  classical
  exact fun _ h => (mem_filter.mp h).1

/-- The skew shape is precisely the prescribed union of ribbons. -/
theorem mem {c : ℕ × ℕ} : c ∈ skewCells L.inner L.outer ↔ ∃ i, L.part i c := by
  classical
  simp only [skewCells, inner, mem_sdiff, mem_filter]
  constructor
  · rintro ⟨hc,h⟩
    exact not_not.mp fun hh => h ⟨hc,hh⟩
  · rintro ⟨i,hi⟩
    refine ⟨mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩, fun h => h.2 ⟨i,hi⟩⟩
    simp only [mem_union, mem_Iic, Prod.le_def]
    unfold part at hi
    omega

/-- Each component has no northeast diagonal pair, so the entire skew
shape has no square. -/
theorem sq : NoSquare L.inner L.outer := by
  intro c hc _ _ h
  obtain ⟨i,hi⟩ := L.mem.mp hc
  obtain ⟨j,hj⟩ := L.mem.mp h
  have e := L.unique hi hj (show c ≤ (c.1+1,c.2+1) from ⟨by simp,by simp⟩)
  subst j
  change L.part i (c.1+1,c.2+1) at hj
  simp only [part] at hi hj
  omega

/-- The bottom right corner is the unique source on a component. -/
def source (i : Fin p) : SourceEnd L.inner L.outer := by
  have hi : L.part i (L.bot i,L.right i) := ⟨le_rfl,L.rows i,L.cols i,le_rfl,.inl rfl⟩
  refine ⟨⟨_,L.mem.mpr ⟨i,hi⟩⟩, ?_, ?_⟩
  · intro h
    obtain ⟨j,hj⟩ := L.mem.mp h
    change L.part j (L.bot i,L.right i+1) at hj
    obtain rfl := L.unique hi hj ⟨le_rfl,by simp⟩
    exact (Nat.not_succ_le_self _) hj.2.2.2.1
  · rintro ⟨⟨r,c⟩,h⟩ e
    change (r+1,c) = (L.bot i,L.right i) at e
    obtain ⟨j,hj⟩ := L.mem.mp h
    obtain ⟨er,ec⟩ := Prod.mk.inj e
    have eq := L.unique hj hi ⟨show r ≤ L.bot i by omega,ec.le⟩
    subst j
    have : L.bot i ≤ r := hj.1
    omega

/-- The top left corner is the unique target on a component. -/
def target (i : Fin p) : TargetEnd L.inner L.outer := by
  have hi : L.part i (L.top i,L.left i) := ⟨L.rows i,le_rfl,le_rfl,L.cols i,.inr rfl⟩
  refine ⟨⟨_,L.mem.mpr ⟨i,hi⟩⟩, ?_, ?_⟩
  · intro h
    obtain ⟨j,hj⟩ := L.mem.mp h
    change L.part j (L.top i+1,L.left i) at hj
    obtain rfl := L.unique hi hj ⟨by simp,le_rfl⟩
    exact (Nat.not_succ_le_self _) hj.2.1
  · rintro ⟨⟨r,c⟩,h⟩ e
    change (r,c+1) = (L.top i,L.left i) at e
    obtain ⟨j,hj⟩ := L.mem.mp h
    obtain ⟨er,ec⟩ := Prod.mk.inj e
    have eq := L.unique hj hi ⟨er.le,show c ≤ L.left i by omega⟩
    subst j
    have : L.left i ≤ c := hj.2.2.1
    omega


/-- Each source occurs once in the prescribed list. -/
theorem source_bijective : Function.Bijective L.source := by
  constructor
  · intro i j h
    have e : L.bot i = L.bot j := congrArg
      (fun z : SourceEnd L.inner L.outer => z.val.val.1) h
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((L.rows i).trans_lt (L.sep i j h).1 |>.ne <| e)
    · exact h
    · exact False.elim ((L.rows j).trans_lt (L.sep j i h).1 |>.ne <| e.symm)
  · rintro ⟨⟨⟨r,c⟩,hc⟩,hr,hb⟩
    obtain ⟨i,hi⟩ := L.mem.mp hc
    change (r,c+1) ∉ skewCells L.inner L.outer at hr
    simp only [part] at hi
    have he : r = L.bot i := by
      by_contra h
      have hw : (r-1,c) ∈ skewCells L.inner L.outer :=
        L.mem.mpr ⟨i, by simp only [part]; omega⟩
      exact hb ⟨_,hw⟩ (Prod.ext (show r-1+1=r by omega) rfl)
    exact ⟨i, Subtype.ext (Subtype.ext (Prod.ext he.symm
      (show L.right i = c by
        by_contra h
        exact hr (L.mem.mpr ⟨i,by simp only [part]; omega⟩))))⟩

/-- Each target occurs once in the prescribed list. -/
theorem target_bijective : Function.Bijective L.target := by
  constructor
  · intro i j h
    have e : L.top i = L.top j := congrArg
      (fun z : TargetEnd L.inner L.outer => z.val.val.1) h
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (((L.sep i j h).1.trans_le (L.rows j)).ne e)
    · exact h
    · exact False.elim (((L.sep j i h).1.trans_le (L.rows i)).ne e.symm)
  · rintro ⟨⟨⟨r,c⟩,hc⟩,hr,hb⟩
    obtain ⟨i,hi⟩ := L.mem.mp hc
    change (r+1,c) ∉ skewCells L.inner L.outer at hr
    simp only [part] at hi
    have he : c = L.left i := by
      by_contra h
      have hw : (r,c-1) ∈ skewCells L.inner L.outer :=
        L.mem.mpr ⟨i, by simp only [part]; omega⟩
      exact hb ⟨_,hw⟩ (Prod.ext rfl (show c-1+1=c by omega))
    exact ⟨i, Subtype.ext (Subtype.ext (Prod.ext
      (show L.top i = r by
        by_contra h
        exact hr (L.mem.mpr ⟨i,by simp only [part]; omega⟩)) he.symm))⟩

end Layout

variable {p a b : ℕ}

/-- Distance from the start of one component to the start of the next
in either coordinate, including the intervening empty positions. -/
def offset (x : Profile p) (i : ℕ) : ℕ :=
  ∑ k ∈ range i, (x (spanAt k) + 1 + x (gapAt k))

/-- A span and the gap after it account for the entire increment. -/
theorem offset_succ (x : Profile p) (i : Fin p) :
    offset x (i.val+1) = offset x i.val + (x (.span i) + 1 + x (.gap i)) := by
  simp [offset, sum_range_succ, spanAt, gapAt, i.isLt]

/-- Later components are strictly beyond all the cells of the current one. -/
theorem offset_lt (x : Profile p) (i : Fin p) {j : ℕ} (h : i.val < j) :
    offset x i.val + x (.span i) < offset x j := by
  have he : offset x (i.val+1) ≤ offset x j :=
    sum_le_sum_of_subset (range_mono h)
  rw [offset_succ] at he
  omega

/-- Place the ribbons by accumulating the spans and gaps vertically and
by subtracting the horizontal offsets from a common right boundary. -/
def layout (x y : Profile p) : Layout p where
  bot i := offset y i.val
  top i := offset y i.val + y (.span i)
  left i := offset x p - offset x i.val - x (.span i)
  right i := offset x p - offset x i.val
  rows _ := Nat.le_add_right _ _
  cols _ := Nat.sub_le _ _
  sep i j h := by
    have hi := offset_lt x i (show i.val < j.val from h)
    have hj := offset_lt x j j.isLt
    exact ⟨offset_lt y i h, by omega⟩

/-- **Independent realization of the two physical profiles.** The new
hook has exactly the given residual ranks. All span and gap exponents
are arbitrary nonnegative integers, including both coordinates of a gap. -/
def realize (a b : ℕ) (x y : Profile (a+b+1)) : Diagram a b where
  μ := (layout x y).inner
  lam := (layout x y).outer
  le := (layout x y).le
  sq := (layout x y).sq
  src := Equiv.ofBijective _ (layout x y).source_bijective
  tgt := Equiv.ofBijective _ (layout x y).target_bijective
  x := x
  y := y
  diag i := by
    have hi := offset_lt x i i.isLt
    change offset x (a+b+1) - offset x i.val =
      offset x (a+b+1) - offset x i.val - x (.span i) + x (.span i) ∧ _
    exact ⟨by omega, rfl⟩
  gap i j he := by
    have hi := offset_lt x j j.isLt
    have hx := offset_succ x i
    have hy := offset_succ y i
    rw [he] at hx hy
    change offset x (a+b+1) - offset x i.val - x (.span i) =
      offset x (a+b+1) - offset x j.val + 1 + x (.gap i) ∧
      offset y j.val = offset y i.val + y (.span i) + 1 + y (.gap i)
    omega

end SymFun.HookRibbon.Scaled
