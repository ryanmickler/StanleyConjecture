import StanleyConj.ZetaBasic
import StanleyConj.ZetaGaps
import StanleyConj.ZetaLink

/-!
# The family of vertical strips with given gap counts: Proposition 55.1 (d)

This file gives the map from the gap counts of a vertical strip to the multiparameter family of
partitions with these gap counts, and proves that the zeta characters determine the gap counts.

**Sources.** Ours and unpublished, in `stanley/hidden_structure_2/`: `positivity_notes.md` (version
of 10 December 2026) §55.2, Proposition 55.1 (d) and its proof (not refereed, and checked by
computation in §55.5, item (d)), and `staircase.tex` (version of 5 December 2026), Lemma 11.2 (gap
counts).

The gap counts of a vertical strip `λ/μ` with `n = m + 1` strip columns are the `n` numbers
`|V_a| - 1` and the `2m` numbers of columns and of rows strictly between the components `V_j` and
`V_{j+1}` (components in increasing column, indices from `0`; in Lean `compLen - 1`, `mcol` and
`mrow`). This file maps every vector of gap counts, given as natural
numbers `ell : Fin (m + 1) → ℕ` (`ell a = |V_a| - 1`) and `colGap rowGap : Fin m → ℕ`, to a pair of
partitions `familyMu ⊆ familyLam`, the pair built in the proof of 55.1 (d):

* Component `a` lies in the column `familyCol a = Σ_{j < a} (colGap j + 1)` (so component `0`
  lies in column `0`), from the row `familyFirstRow a` to the row
  `familyLastRow a = familyFirstRow a + ell a`.
* The component `m` starts in row `0`, and `rowGap j` rows separate the last row of component
  `j + 1` from the first row of component `j`.
* A row of component `a` has length `familyCol a + 1` in `λ` and `familyCol a` in `μ`, and a row
  between the components `a + 1` and `a` has length `familyCol a + 1` in both.

So `λ` is the union of the rectangles `[0, familyLastRow a] × [0, familyCol a]`, and `μ` is `λ`
minus the boxes `(r, familyCol a)` with `familyFirstRow a ≤ r ≤ familyLastRow a`.

Example (`positivity_notes.md` §55.4): `m = 2`, `ell = (1, 1, 0)`, `colGap = (1, 0)`,
`rowGap = (1, 0)`. The columns are `0, 2, 3`. Component `2` is the box `(0, 3)`, component `1` the
boxes `(1, 2)`, `(2, 2)`, one row (row `3`) lies between components `1` and `0`, and component `0`
is the boxes `(4, 0)`, `(5, 0)`. So `λ = (4, 3, 3, 1, 1, 1)` and `μ = (3, 2, 2, 1)`, the triple
`E_3`.

* `isVerticalStrip_family`, `card_stripCols_family`, `lShaped_family`: the pair is a vertical
  strip with `m + 1` strip columns, and for `m ≥ 2` it is L-shaped with `Σ_a (ell a + 1)` boxes.
* `compLen_family`, `mcol_family`, `mrow_family`: its gap counts are `ell`, `colGap`, `rowGap`.
* `zetaHom_family`: its zeta characters, Proposition 55.1 (b) at these gap counts.
* `zetaFamily` (Proposition 55.1 (d)): the map from gap counts to zeta characters is a bijection
  onto the homomorphisms `φ` with the conditions of 55.1 (d) (`ZetaAdmissible`), the values being
  read on `β` and on the characters `t_ab`, which with `β` span the characters of the maximal torus
  of the group `𝒢_n` (`ZetaDefs.lean`).
* `zetaHom_eq_family`: every vertical strip with `m + 1` strip columns has the zeta characters of
  the member of the family with its own gap counts, and those are the only gap counts with this
  property (`ZetaInjective`).

The values of `zetaHom` on `row_a` and `col_b` alone are not compared: they are not characters of
the maximal torus of `𝒢_n`.
-/

open Geo

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical

section Family

variable {m : ℕ} (ell : Fin (m + 1) → ℕ) (colGap rowGap : Fin m → ℕ)

/-! ## The positions of the components -/

/-- `ell` as a function on `ℕ`, with the value `0` from `m + 1` on. -/
def ellExt (a : ℕ) : ℕ := if h : a < m + 1 then ell ⟨a, h⟩ else 0

/-- `colGap` as a function on `ℕ`, with the value `0` from `m` on. -/
def colGapExt (j : ℕ) : ℕ := if h : j < m then colGap ⟨j, h⟩ else 0

/-- `rowGap` as a function on `ℕ`, with the value `0` from `m` on. -/
def rowGapExt (j : ℕ) : ℕ := if h : j < m then rowGap ⟨j, h⟩ else 0

/-- The column `Σ_{j < a} (colGap j + 1)` of component `a`. -/
def familyCol (a : ℕ) : ℕ := ∑ j ∈ Finset.range a, (colGapExt colGap j + 1)

/-- The first row `Σ_{a ≤ j < m} (ell (j + 1) + 1 + rowGap j)` of component `a`: the components
`a + 1, …, m` and the rows between consecutive components have smaller row indices. -/
def familyFirstRow (a : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico a m, (ellExt ell (j + 1) + 1 + rowGapExt rowGap j)

/-- The last row `familyFirstRow a + ell a` of component `a`. -/
def familyLastRow (a : ℕ) : ℕ := familyFirstRow ell rowGap a + ellExt ell a

theorem ellExt_val (a : Fin (m + 1)) : ellExt ell a = ell a := by
  unfold ellExt
  rw [dif_pos a.2]

theorem colGapExt_val (j : Fin m) : colGapExt colGap j = colGap j := by
  unfold colGapExt
  rw [dif_pos j.2]

theorem rowGapExt_val (j : Fin m) : rowGapExt rowGap j = rowGap j := by
  unfold rowGapExt
  rw [dif_pos j.2]

theorem familyCol_succ (a : ℕ) :
    familyCol colGap (a + 1) = familyCol colGap a + colGapExt colGap a + 1 := by
  rw [familyCol, familyCol, Finset.sum_range_succ]
  ring

theorem familyCol_strictMono : StrictMono (familyCol colGap) :=
  strictMono_nat_of_lt_succ fun a => by
    rw [familyCol_succ]
    omega

theorem familyFirstRow_of_lt {a : ℕ} (h : a < m) :
    familyFirstRow ell rowGap a = familyLastRow ell rowGap (a + 1) + rowGapExt rowGap a + 1 := by
  rw [familyFirstRow, Finset.sum_eq_sum_Ico_succ_bot h, familyLastRow, familyFirstRow]
  ring

theorem familyFirstRow_le_lastRow (a : ℕ) :
    familyFirstRow ell rowGap a ≤ familyLastRow ell rowGap a := by
  unfold familyLastRow
  omega

/-- The row indices of the components decrease as the column increases: for `a < b ≤ m` the last
row of component `b` has a smaller index than the first row of component `a`. -/
theorem familyLastRow_lt_firstRow {a b : ℕ} (hab : a < b) :
    b ≤ m → familyLastRow ell rowGap b < familyFirstRow ell rowGap a := by
  have hab' : a + 1 ≤ b := hab
  induction b, hab' using Nat.le_induction with
  | base =>
    intro hb
    rw [familyFirstRow_of_lt ell rowGap (a := a) (by omega)]
    omega
  | succ b hb ih =>
    intro hbm
    have h1 := familyFirstRow_of_lt ell rowGap (a := b) (by omega)
    have h2 := ih (by omega) (by omega)
    have h3 := familyFirstRow_le_lastRow ell rowGap b
    omega

/-! ## The partitions -/

/-- `λ` of the family: the union of the rectangles of the rows `0, …, familyLastRow a` and the
columns `0, …, familyCol a`, `a = 0, …, m`. -/
def familyLam : YoungDiagram where
  cells := Finset.univ.biUnion fun a : Fin (m + 1) =>
    Finset.range (familyLastRow ell rowGap a + 1) ×ˢ Finset.range (familyCol colGap a + 1)
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx ⊢
    obtain ⟨a, h1, h2⟩ := hx
    exact ⟨a, lt_of_le_of_lt hyx.1 h1, lt_of_le_of_lt hyx.2 h2⟩

/-- `μ` of the family: the union of the rectangles of the rows `0, …, familyLastRow a` and the
columns `0, …, familyCol a - 1`, and of the rows `0, …, familyFirstRow a - 1` and the columns
`0, …, familyCol a`, `a = 0, …, m`. -/
def familyMu : YoungDiagram where
  cells := Finset.univ.biUnion fun a : Fin (m + 1) =>
    Finset.range (familyLastRow ell rowGap a + 1) ×ˢ Finset.range (familyCol colGap a) ∪
      Finset.range (familyFirstRow ell rowGap a) ×ˢ Finset.range (familyCol colGap a + 1)
  isLowerSet := by
    intro x y hyx hx
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
      Set.mem_iUnion, Finset.coe_union, Finset.coe_product, Finset.coe_range, Set.mem_union,
      Set.mem_prod, Set.mem_Iio] at hx ⊢
    obtain ⟨a, h⟩ := hx
    refine ⟨a, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨lt_of_le_of_lt hyx.1 h1, lt_of_le_of_lt hyx.2 h2⟩
    · exact Or.inr ⟨lt_of_le_of_lt hyx.1 h1, lt_of_le_of_lt hyx.2 h2⟩

theorem mem_familyLam {x : ℕ × ℕ} :
    x ∈ familyLam ell colGap rowGap ↔
      ∃ a : Fin (m + 1), x.1 ≤ familyLastRow ell rowGap a ∧ x.2 ≤ familyCol colGap a := by
  show x ∈ (familyLam ell colGap rowGap).cells ↔ _
  simp [familyLam]

theorem mem_familyMu {x : ℕ × ℕ} :
    x ∈ familyMu ell colGap rowGap ↔ ∃ a : Fin (m + 1),
      (x.1 ≤ familyLastRow ell rowGap a ∧ x.2 < familyCol colGap a) ∨
        (x.1 < familyFirstRow ell rowGap a ∧ x.2 ≤ familyCol colGap a) := by
  show x ∈ (familyMu ell colGap rowGap).cells ↔ _
  simp [familyMu]

/-- The column of component `a` meets `λ` in the rows `0, …, familyLastRow a`. -/
theorem mem_familyLam_col {r a : ℕ} (ha : a ≤ m) :
    (r, familyCol colGap a) ∈ familyLam ell colGap rowGap ↔ r ≤ familyLastRow ell rowGap a := by
  rw [mem_familyLam]
  constructor
  · rintro ⟨b, hr, hc⟩
    have hab : a ≤ b := (familyCol_strictMono colGap).le_iff_le.1 hc
    rcases hab.lt_or_eq with hlt | heq
    · have h1 := familyLastRow_lt_firstRow ell rowGap hlt (by omega)
      have h2 := familyFirstRow_le_lastRow ell rowGap a
      simp only at hr
      omega
    · rw [heq]
      exact hr
  · intro hr
    exact ⟨⟨a, by omega⟩, hr, le_rfl⟩

/-- The column of component `a` meets `μ` in the rows `0, …, familyFirstRow a - 1`. -/
theorem mem_familyMu_col {r a : ℕ} (ha : a ≤ m) :
    (r, familyCol colGap a) ∈ familyMu ell colGap rowGap ↔ r < familyFirstRow ell rowGap a := by
  rw [mem_familyMu]
  constructor
  · rintro ⟨b, ⟨hr, hc⟩ | ⟨hr, hc⟩⟩
    · have hab : a < b := (familyCol_strictMono colGap).lt_iff_lt.1 hc
      have := familyLastRow_lt_firstRow ell rowGap hab (by omega)
      simp only at hr
      omega
    · have hab : a ≤ b := (familyCol_strictMono colGap).le_iff_le.1 hc
      rcases hab.lt_or_eq with hlt | heq
      · have h1 := familyLastRow_lt_firstRow ell rowGap hlt (by omega)
        have h2 := familyFirstRow_le_lastRow ell rowGap b
        simp only at hr
        omega
      · rw [heq]
        exact hr
  · intro hr
    exact ⟨⟨a, by omega⟩, Or.inr ⟨hr, le_rfl⟩⟩

/-- The boxes of `λ/μ` are the boxes `(r, familyCol a)` with
`familyFirstRow a ≤ r ≤ familyLastRow a`. -/
theorem mem_familyLam_sdiff {x : ℕ × ℕ} :
    (x ∈ familyLam ell colGap rowGap ∧ x ∉ familyMu ell colGap rowGap) ↔
      ∃ a : Fin (m + 1), x.2 = familyCol colGap a ∧ familyFirstRow ell rowGap a ≤ x.1 ∧
        x.1 ≤ familyLastRow ell rowGap a := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨b, hr, hc⟩ := (mem_familyLam ell colGap rowGap).1 h1
    rw [mem_familyMu] at h2
    push Not at h2
    have h3 := h2 b
    refine ⟨b, ?_, ?_, hr⟩
    · by_contra hne
      exact absurd (h3.1 hr) (not_le.2 (lt_of_le_of_ne hc hne))
    · by_contra hlt
      exact absurd hc (not_le.2 (h3.2 (not_le.1 hlt)))
  · rintro ⟨a, hc, hf, hl⟩
    obtain ⟨r, c⟩ := x
    simp only at hc hf hl
    subst hc
    refine ⟨(mem_familyLam_col ell colGap rowGap (by omega)).2 hl, fun h => ?_⟩
    have := (mem_familyMu_col ell colGap rowGap (by omega)).1 h
    omega

/-! ## The strip -/

/-- The strip columns of the family are the `familyCol a`. -/
theorem stripCols_family :
    KTT.stripCols (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) =
      Finset.univ.image fun a : Fin (m + 1) => familyCol colGap a := by
  ext c
  simp only [KTT.stripCols, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    obtain ⟨a, ha, -, -⟩ := (mem_familyLam_sdiff ell colGap rowGap).1 ⟨h1, h2⟩
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(familyFirstRow ell rowGap a, familyCol colGap a),
      (mem_familyLam_sdiff ell colGap rowGap).2
        ⟨a, rfl, le_rfl, familyFirstRow_le_lastRow ell rowGap a⟩, rfl⟩

/-- The family has `m + 1` strip columns. -/
theorem card_stripCols_family :
    (KTT.stripCols (familyMu ell colGap rowGap) (familyLam ell colGap rowGap)).card = m + 1 := by
  rw [stripCols_family, Finset.card_image_of_injective _
    (fun a b h => Fin.ext ((familyCol_strictMono colGap).injective h))]
  simp

/-- For all gap counts `ell`, `colGap`, `rowGap`, the skew diagram `familyLam / familyMu` of the
member of the family is a vertical strip: `familyMu ⊆ familyLam`, and each row of `familyLam` is at
most one box longer than the same row of `familyMu`. -/
theorem isVerticalStrip_family :
    KTT.IsVerticalStrip (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) := by
  refine ⟨?_, fun r => ?_⟩
  · rw [← YoungDiagram.cells_subset_iff]
    intro x hx
    obtain ⟨a, h⟩ := (mem_familyMu ell colGap rowGap).1 hx
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (mem_familyLam ell colGap rowGap).2 ⟨a, h1, h2.le⟩
    · exact (mem_familyLam ell colGap rowGap).2
        ⟨a, h1.le.trans (familyFirstRow_le_lastRow ell rowGap a), h2⟩
  · by_contra hcon
    have hcon' := not_le.1 hcon
    have hL1 : (r, (familyMu ell colGap rowGap).rowLen r) ∈ familyLam ell colGap rowGap ∧
        (r, (familyMu ell colGap rowGap).rowLen r) ∉ familyMu ell colGap rowGap :=
      ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by omega),
        fun h => lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 h)⟩
    have hL2 : (r, (familyMu ell colGap rowGap).rowLen r + 1) ∈ familyLam ell colGap rowGap ∧
        (r, (familyMu ell colGap rowGap).rowLen r + 1) ∉ familyMu ell colGap rowGap :=
      ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by omega),
        fun h => by have := YoungDiagram.mem_iff_lt_rowLen.1 h; omega⟩
    obtain ⟨a, ha, hfa, hla⟩ := (mem_familyLam_sdiff ell colGap rowGap).1 hL1
    obtain ⟨b, hb, hfb, hlb⟩ := (mem_familyLam_sdiff ell colGap rowGap).1 hL2
    simp only at ha hb hfa hla hfb hlb
    have hab : (a : ℕ) < b := (familyCol_strictMono colGap).lt_iff_lt.1 (by omega)
    have := familyLastRow_lt_firstRow ell rowGap hab (by omega)
    omega

/-- `|λ| = |μ| + Σ_a (ell a + 1)`. -/
theorem size_familyLam :
    (familyLam ell colGap rowGap).size = (familyMu ell colGap rowGap).size + ∑ a, (ell a + 1) := by
  have hsub : (familyMu ell colGap rowGap).cells ⊆ (familyLam ell colGap rowGap).cells :=
    YoungDiagram.cells_subset_iff.2 (isVerticalStrip_family ell colGap rowGap).1
  have hsd : (familyLam ell colGap rowGap).cells \ (familyMu ell colGap rowGap).cells =
      Finset.univ.biUnion fun a : Fin (m + 1) =>
        Finset.Icc (familyFirstRow ell rowGap a) (familyLastRow ell rowGap a) ×ˢ
          {familyCol colGap a} := by
    ext x
    rw [Finset.mem_sdiff, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_singleton]
    rw [show (x ∈ (familyLam ell colGap rowGap).cells ∧ x ∉ (familyMu ell colGap rowGap).cells) ↔
      (x ∈ familyLam ell colGap rowGap ∧ x ∉ familyMu ell colGap rowGap) from Iff.rfl,
      mem_familyLam_sdiff]
    constructor
    · rintro ⟨a, h1, h2, h3⟩
      exact ⟨a, ⟨h2, h3⟩, h1⟩
    · rintro ⟨a, ⟨h2, h3⟩, h1⟩
      exact ⟨a, h1, h2, h3⟩
  have hcard : ((familyLam ell colGap rowGap).cells \ (familyMu ell colGap rowGap).cells).card =
      ∑ a, (ell a + 1) := by
    rw [hsd, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_product, Finset.card_singleton, mul_one, Nat.card_Icc, familyLastRow,
        ellExt_val]
      omega
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_product, Finset.mem_singleton] at hx hx'
      exact hab (Fin.ext ((familyCol_strictMono colGap).injective (hx.2.symm.trans hx'.2)))
  unfold YoungDiagram.size
  rw [← hcard, ← Finset.card_sdiff_add_card_eq_card hsub]
  ring

/-- For `m ≥ 2` the family is L-shaped: `ν = (2, 1^k)` with `k + 2 = Σ_a (ell a + 1)` boxes, in
`m + 1 ≥ 3` strip columns. -/
theorem lShaped_family (hm : 2 ≤ m) :
    LShaped (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) (∑ a, (ell a + 1) - 2) := by
  have hsum : m + 1 ≤ ∑ a : Fin (m + 1), (ell a + 1) :=
    calc m + 1 = ∑ _a : Fin (m + 1), 1 := by simp
      _ ≤ ∑ a : Fin (m + 1), (ell a + 1) := Finset.sum_le_sum fun a _ => by omega
  refine ⟨isVerticalStrip_family ell colGap rowGap, ?_, ?_⟩
  · rw [size_familyLam]
    omega
  · rw [card_stripCols_family]
    omega

/-! ## The gap counts of the family -/

variable (hn : (KTT.stripCols (familyMu ell colGap rowGap) (familyLam ell colGap rowGap)).card =
  m + 1)

theorem compCol_family (a : Fin (m + 1)) :
    compCol (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn a =
      familyCol colGap a := by
  have h := Finset.orderEmbOfFin_unique hn (f := fun x : Fin (m + 1) => familyCol colGap x)
    (fun x => by
      rw [stripCols_family]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ x))
    ((familyCol_strictMono colGap).comp Fin.val_strictMono)
  unfold compCol
  exact (congrFun h a).symm

theorem firstRow_family (a : Fin (m + 1)) :
    firstRow (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn a =
      familyFirstRow ell rowGap a := by
  unfold firstRow
  rw [compCol_family]
  congr 1
  apply eq_of_forall_lt_iff
  intro r
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_familyMu_col ell colGap rowGap (by omega)]

theorem lastRow_family (a : Fin (m + 1)) :
    lastRow (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn a =
      familyLastRow ell rowGap a := by
  unfold lastRow
  rw [compCol_family]
  have h : (familyLam ell colGap rowGap).colLen (familyCol colGap a) =
      familyLastRow ell rowGap a + 1 := by
    apply eq_of_forall_lt_iff
    intro r
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_familyLam_col ell colGap rowGap (by omega),
      Nat.lt_succ_iff]
  rw [h]
  push_cast
  ring

/-- Component `a` of the family has `ell a + 1` boxes. -/
theorem compLen_family (a : Fin (m + 1)) :
    compLen (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn a = ell a + 1 := by
  unfold compLen
  rw [lastRow_family, firstRow_family, familyLastRow, ellExt_val]
  push_cast
  ring

/-- `colGap j` columns lie strictly between the components `j` and `j + 1` of the family. -/
theorem mcol_family (j : Fin m) :
    mcol (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn j = colGap j := by
  unfold mcol
  rw [compCol_family, compCol_family, Fin.val_succ, Fin.val_castSucc, familyCol_succ,
    colGapExt_val]
  push_cast
  ring

/-- `rowGap j` rows lie strictly between the components `j + 1` and `j` of the family. -/
theorem mrow_family (j : Fin m) :
    mrow (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn j = rowGap j := by
  unfold mrow
  rw [firstRow_family, lastRow_family, Fin.val_succ, Fin.val_castSucc,
    familyFirstRow_of_lt ell rowGap j.2, rowGapExt_val]
  push_cast
  ring

/-- **The zeta characters of the family** (Proposition 55.1 (b) at the gap counts `ell`, `colGap`,
`rowGap`): `M_ab` of the staircase times the factors of the moves. -/
theorem zetaHom_family (a b : Fin (m + 1)) :
    zetaHom (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) hn (tt a b) =
      wt2 ((a : ℤ) - b + 1) ((b : ℤ) - a) +
        ∑ i : Fin (m + 1), lamCo i (tt a b) • wt2 0 (-(ell i : ℤ)) +
        ∑ j : Fin m, kappaCo j (tt a b) • wt2 (colGap j) (-(rowGap j : ℤ)) := by
  rw [zetaFormula _ _ m hn (isVerticalStrip_family ell colGap rowGap) a b]
  simp only [compLen_family, mcol_family, mrow_family]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ring

end Family

/-! ## Proposition 55.1 (d) -/

/-- The zeta character of `β` is `ε₁ + ε₂` (`wt2 1 1`) for every vertical strip `λ/μ` with `n`
strip columns. -/
theorem zetaHom_bet (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n) :
    zetaHom μ lam hn (bet : Wt n) = wt2 1 1 := by
  rw [zetaHom, KTT.gHom_bet]

/-- **The conditions of Proposition 55.1 (d)** on a homomorphism `φ` from `Wt (m + 1)` to the
characters of `𝕋`, with `q = e^{ε₁}`, `t = e^{-ε₂}`: `e^β ∘ φ = q/t`, `e^{t_aa} ∘ φ = q t^l` with
`l ≥ 0` for every `a`, and `e^{-t_{j, j+1}} ∘ φ = q^x t^{l+1}` with `x, l ≥ 0` for every `j`. -/
def ZetaAdmissible {m : ℕ} (φ : Wt (m + 1) →+ (TBasis →₀ ℤ)) : Prop :=
  φ bet = wt2 1 1 ∧ (∀ a : Fin (m + 1), ∃ l : ℕ, φ (tt a a) = wt2 1 (-(l : ℤ))) ∧
    ∀ j : Fin m, ∃ x l : ℕ, -φ (tt j.castSucc j.succ) = wt2 (x : ℤ) (-((l : ℤ) + 1))

/-- Two homomorphisms from `Wt (m + 1)` that agree on the `t_aa` and the `t_{j, j+1}` agree on every
`t_ab` (Proposition 55.1 (c), `ZetaBasis`). -/
theorem eq_tt_of_eq_basis {m : ℕ} (φ ψ : Wt (m + 1) →+ (TBasis →₀ ℤ))
    (hd : ∀ a : Fin (m + 1), φ (tt a a) = ψ (tt a a))
    (hs : ∀ j : Fin m, φ (tt j.castSucc j.succ) = ψ (tt j.castSucc j.succ)) (a b : Fin (m + 1)) :
    φ (tt a b) = ψ (tt a b) := by
  have hmem := (zetaBasis m).2.2.2.2.2.2 a b
  generalize tt a b = y at hmem ⊢
  induction hmem using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hd i
    · exact hs j
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | neg x _ hx => rw [map_neg, map_neg, hx]

/-- The zeta characters of every vertical strip with `m + 1` strip columns satisfy the conditions of
Proposition 55.1 (d). -/
theorem zetaAdmissible_of_isVerticalStrip (μ lam : YoungDiagram) {m : ℕ}
    (hn : (KTT.stripCols μ lam).card = m + 1) (hs : KTT.IsVerticalStrip μ lam) :
    ZetaAdmissible (zetaHom μ lam hn) := by
  obtain ⟨hpos, hrow, -, -⟩ := stripPositions μ lam m hn hs
  obtain ⟨hd, hsup⟩ := gapCounts μ lam m hn
  refine ⟨zetaHom_bet μ lam hn, fun a => ?_, fun j => ?_⟩
  · refine ⟨(compLen μ lam hn a - 1).toNat, ?_⟩
    rw [hd a]
    have := hpos a
    unfold compLen
    congr 2
    omega
  · refine ⟨(mcol μ lam hn j).toNat, (mrow μ lam hn j).toNat, ?_⟩
    rw [hsup j]
    have h1 := mcolNonneg μ lam m hn j
    have h2 := hrow j
    unfold mrow
    congr 1
    · omega
    · omega

/-- The zeta characters of the member of the family with the gap counts `ell`, `colGap`, `rowGap`
satisfy the conditions of Proposition 55.1 (d), with exactly these exponents. -/
theorem zetaHom_family_diag {m : ℕ} (ell : Fin (m + 1) → ℕ) (colGap rowGap : Fin m → ℕ)
    (a : Fin (m + 1)) :
    zetaHom (familyMu ell colGap rowGap) (familyLam ell colGap rowGap)
      (card_stripCols_family ell colGap rowGap) (tt a a) = wt2 1 (-(ell a : ℤ)) := by
  rw [(gapCounts _ _ m _).1 a, compLen_family]
  congr 1
  ring

theorem zetaHom_family_superdiag {m : ℕ} (ell : Fin (m + 1) → ℕ) (colGap rowGap : Fin m → ℕ)
    (j : Fin m) :
    -zetaHom (familyMu ell colGap rowGap) (familyLam ell colGap rowGap)
      (card_stripCols_family ell colGap rowGap) (tt j.castSucc j.succ) =
      wt2 (colGap j : ℤ) (-((rowGap j : ℤ) + 1)) := by
  rw [(gapCounts _ _ m _).2 j, mcol_family, mrow_family]

/-- **Proposition 55.1 (d), the family.** A homomorphism `φ` from `Wt (m + 1)` to the characters of
`𝕋` satisfies the conditions of 55.1 (d) exactly when it agrees, on `β` and on every `t_ab`, with
the zeta characters of a member of the family `(familyMu, familyLam)`, and the gap counts of that
member are then unique. So the map from gap counts in `ℕ^{3n - 2}` (`n = m + 1`) to zeta characters
is a bijection onto the homomorphisms with these conditions. -/
def ZetaFamily : Prop :=
  ∀ (m : ℕ) (φ : Wt (m + 1) →+ (TBasis →₀ ℤ)), ZetaAdmissible φ ↔
    ∃! g : (Fin (m + 1) → ℕ) × (Fin m → ℕ) × (Fin m → ℕ),
      φ bet = zetaHom (familyMu g.1 g.2.1 g.2.2) (familyLam g.1 g.2.1 g.2.2)
          (card_stripCols_family g.1 g.2.1 g.2.2) bet ∧
        ∀ a b : Fin (m + 1), φ (tt a b) = zetaHom (familyMu g.1 g.2.1 g.2.2)
          (familyLam g.1 g.2.1 g.2.2) (card_stripCols_family g.1 g.2.1 g.2.2) (tt a b)

/-- **Proposition 55.1 (d), the family** (`ZetaFamily`): for every `m` and every homomorphism `φ`
from `Wt (m + 1)` to the characters of `𝕋`, `φ` satisfies the conditions `ZetaAdmissible` exactly
when there are unique gap counts `(ell, colGap, rowGap)` such that `φ` agrees, on `β` and on every
`t_ab`, with the zeta characters of the member `(familyMu, familyLam)` of the family. -/
theorem zetaFamily : ZetaFamily := by
  intro m φ
  constructor
  · rintro ⟨hb, hd, hs⟩
    choose l hl using hd
    choose x l' hxl using hs
    refine ⟨(l, x, l'), ⟨?_, fun a b => ?_⟩, ?_⟩
    · rw [hb, zetaHom_bet]
    · refine eq_tt_of_eq_basis φ _ (fun a => ?_) (fun j => ?_) a b
      · rw [hl a, zetaHom_family_diag]
      · rw [← neg_neg (φ _), hxl j, ← zetaHom_family_superdiag, neg_neg]
    · rintro ⟨l₁, x₁, l₁'⟩ ⟨-, h⟩
      dsimp only at h
      have hdiag : ∀ a, l₁ a = l a := fun a => by
        have h1 := h a a
        rw [hl a, zetaHom_family_diag] at h1
        have := (wt2_inj h1).2
        omega
      have hsup : ∀ j, x₁ j = x j ∧ l₁' j = l' j := fun j => by
        have h1 := congrArg Neg.neg (h j.castSucc j.succ)
        rw [hxl j, zetaHom_family_superdiag] at h1
        have := wt2_inj h1
        omega
      simp only [Prod.mk.injEq]
      exact ⟨funext hdiag, funext fun j => (hsup j).1, funext fun j => (hsup j).2⟩
  · rintro ⟨g, ⟨hb, h⟩, -⟩
    refine ⟨by rw [hb, zetaHom_bet], fun a => ⟨g.1 a, ?_⟩, fun j => ⟨g.2.1 j, g.2.2 j, ?_⟩⟩
    · rw [h a a, zetaHom_family_diag]
    · rw [h, zetaHom_family_superdiag]

/-- **A vertical strip and the members of the family.** A member of the family has the zeta
characters of a vertical strip `λ/μ` with `m + 1` strip columns on every `t_ab` exactly when its
gap counts `ell`, `colGap`, `rowGap` are those of `λ/μ`, namely `compLen - 1`, `mcol` and `mrow`
(`ZetaInjective`). Both have the zeta character `ε₁ + ε₂` on `β` (`zetaHom_bet`). -/
theorem zetaHom_eq_family (μ lam : YoungDiagram) {m : ℕ} (hn : (KTT.stripCols μ lam).card = m + 1)
    (hs : KTT.IsVerticalStrip μ lam) (ell : Fin (m + 1) → ℕ) (colGap rowGap : Fin m → ℕ) :
    (∀ a b : Fin (m + 1), zetaHom μ lam hn (tt a b) =
        zetaHom (familyMu ell colGap rowGap) (familyLam ell colGap rowGap)
          (card_stripCols_family ell colGap rowGap) (tt a b)) ↔
      (∀ a, compLen μ lam hn a = ell a + 1) ∧ (∀ j, mcol μ lam hn j = colGap j) ∧
        ∀ j, mrow μ lam hn j = rowGap j := by
  rw [zetaInjective μ lam (familyMu ell colGap rowGap) (familyLam ell colGap rowGap) m hn
    (card_stripCols_family ell colGap rowGap) hs (isVerticalStrip_family ell colGap rowGap)]
  simp only [compLen_family, mcol_family, mrow_family]

end

end Zeta

end UnionCorr
