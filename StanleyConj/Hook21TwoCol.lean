import StanleyConj.Hook21Pieri
import StanleyConj.NatPoly
import StanleyConj.KTTDefs

/-!
# The vertical strips in two columns (`c_T = 1`) for `ν = (2, 1^k)`

For `T = (μ, (2,1^k); λ)` with `λ/μ` a vertical `(k+2)`-strip in two columns, this file computes
the coefficient `g^P_T` of the double Pieri rule (`Hook21.gP`, `Hook21Pieri.lean`) in closed form
(`gP_twoCol`) and proves that `g_T` is a polynomial in `α` with coefficients in `ℕ`
(`natPoly_twoCol`, used in `Hook21Target.lean`). Here `ψ'_{λ/μ}` is the Jack vertical Pieri
coefficient (`jackVPieriCoeff`), and `μ'_j`, `λ'_j` are the lengths of column `j`.

**Sources.** Ours, unpublished: the case `c_T = 1` with two components of staircase.tex,
Lemma 3.5 (b) (`lem:c1`), which states `g_T` as the value of one Stanley diagram. The Lean
statement is the closed form `twoColF` and its nonnegativity, not that diagram.

Let `λ/μ` be a vertical `(k+2)`-strip in two columns
`j₀ < j₁`: the boxes `(a₁, j₁), …, (a₁ + m₁ - 1, j₁)` and `(a₀, j₀), …, (a₀ + m₀ - 1, j₀)`, with
`a₁ + m₁ ≤ a₀` and `m₀ + m₁ = k + 2`. Put `d = j₁ - j₀ ≥ 1` and `e = a₀ - (a₁ + m₁) ≥ 0`. In Lean
`a_j = μ'_j` (`μ.colLen j`) and `a_j + m_j = λ'_j`.

The two `ρ` of the double Pieri rule are `ρ₀ = λ - (a₀ + m₀ - 1, j₀)` and
`ρ₁ = λ - (a₁ + m₁ - 1, j₁)`. Divided by `ψ'_{λ/μ}`, with `b(a, l) = (α a + l + 1)/(α a + l + α)`,
* `ψ'_{ρ₀/μ} ψ'_{λ/ρ₀} / ψ'_{λ/μ} = α b(0, m₀ - 1) b(d, e + m₀ + m₁ - 1) / b(d, e + m₀ - 1)`,
* `ψ'_{ρ₁/μ} ψ'_{λ/ρ₁} / ψ'_{λ/μ} = α b(0, m₁ - 1) b(d - 1, e + m₀) / b(d - 1, e)`,
* `c_k = α b(0, m₀ + m₁ - 1)`,
and the combination is `twoColF d e m₀ m₁`:
`α m₀ m₁ (α d + e)(2α + m₀ + m₁ - 2)(α d + e + m₀ + m₁) /
((α + m₀ - 1)(α + m₁ - 1)(α + m₀ + m₁ - 1)(α (d - 1) + e + 1)(α d + α + e + m₀ + m₁ - 1))`.
The five factors of the denominator are the hooks `h^*_λ(a₀, j₀)`, `h^*_λ(a₁, j₁)`,
`h_*^ν(0, 0)`, `h_*^μ(a₁ + m₁ - 1, j₀)` and `h^*_λ(a₁, j₀)`, which are factors of
`c_ν` and of the product form of `c_μ c'_λ ψ'_{λ/μ}` (`jackC_mul_jackCU_mul_vPieri`).
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21

/-- The rational function `F(d, e, m₀, m₁)` of `ℚ(α)` with `g^P_T = ψ'_{λ/μ} F(d, e, m₀, m₁)` in the
two-column case (`gP_twoCol`). Its formula and the meaning of `d, e, m₀, m₁` are in the module
docstring. -/
def twoColF (d e m₀ m₁ : ℕ) : RatFunc ℚ :=
  jackAlpha * m₀ * m₁ * (jackAlpha * d + e) * (2 * jackAlpha + m₀ + m₁ - 2) *
      (jackAlpha * d + e + m₀ + m₁) /
    ((jackAlpha + m₀ - 1) * (jackAlpha + m₁ - 1) * (jackAlpha + m₀ + m₁ - 1) *
      (jackAlpha * (d - 1) + e + 1) * (jackAlpha * d + jackAlpha + e + m₀ + m₁ - 1))

namespace TwoColAux

/-! ### Hooks and the factors of `ψ'` -/

/-- `b(a, l) = (l + 1 + a α) / (l + (a + 1) α)`. -/
def bB (a l : ℕ) : RatFunc ℚ :=
  ((l : RatFunc ℚ) + 1 + (a : RatFunc ℚ) * jackAlpha) /
    ((l : RatFunc ℚ) + ((a : RatFunc ℚ) + 1) * jackAlpha)

/-- `a + b α ≠ 0` in `ℚ(α)` for natural numbers `a`, `b`, not both `0`. -/
theorem lin_ne_zero (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    ((a : RatFunc ℚ) + (b : RatFunc ℚ) * jackAlpha) ≠ 0 := by
  have e : ((a : RatFunc ℚ) + (b : RatFunc ℚ) * jackAlpha) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((a : Polynomial ℚ) + (b : Polynomial ℚ) * Polynomial.X) := by
    simp [RatFunc.algebraMap_X]
  rw [e]
  intro h0
  have h1 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  have c0 := congrArg (Polynomial.coeff · 0) h1
  have c1 := congrArg (Polynomial.coeff · 1) h1
  simp at c0 c1
  omega

theorem bB_num_ne_zero (a l : ℕ) :
    ((l : RatFunc ℚ) + 1 + (a : RatFunc ℚ) * jackAlpha) ≠ 0 := by
  have h := lin_ne_zero (l + 1) a (Or.inl (Nat.succ_ne_zero _))
  push_cast at h
  exact h

theorem bB_den_ne_zero (a l : ℕ) :
    ((l : RatFunc ℚ) + ((a : RatFunc ℚ) + 1) * jackAlpha) ≠ 0 := by
  have h := lin_ne_zero l (a + 1) (Or.inr (Nat.succ_ne_zero _))
  push_cast at h
  exact h

theorem bB_ne_zero (a l : ℕ) : bB a l ≠ 0 :=
  div_ne_zero (bB_num_ne_zero a l) (bB_den_ne_zero a l)

/-- If `σ ⊆ τ`, then every row of `σ` is at most as long as the same row of `τ`. -/
theorem rowLen_le {σ τ : YoungDiagram} (h : σ ≤ τ) (i : ℕ) : σ.rowLen i ≤ τ.rowLen i := by
  by_contra hlt
  push_neg at hlt
  have h2 := mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 hlt))
  omega

/-- If `σ ⊆ τ`, then every column of `σ` is at most as long as the same column of `τ`. -/
theorem colLen_le {σ τ : YoungDiagram} (h : σ ≤ τ) (j : ℕ) : σ.colLen j ≤ τ.colLen j := by
  by_contra hlt
  push_neg at hlt
  have h2 := mem_iff_lt_colLen.1 (h (mem_iff_lt_colLen.2 hlt))
  omega

/-- If the cells of row `i` of `σ` are exactly the `(i, j)` with `j < x`, then row `i` of `σ` has
length `x`. -/
theorem rowLen_eq_of_iff {σ : YoungDiagram} {i x : ℕ} (h : ∀ j, (i, j) ∈ σ ↔ j < x) :
    σ.rowLen i = x := by
  rcases lt_trichotomy (σ.rowLen i) x with hlt | heq | hgt
  · exact absurd (mem_iff_lt_rowLen.1 ((h _).2 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).1 (mem_iff_lt_rowLen.2 hgt)) (lt_irrefl _)

/-- If the cells of column `j` of `σ` are exactly the `(i, j)` with `i < x`, then column `j` of `σ`
has length `x`. -/
theorem colLen_eq_of_iff {σ : YoungDiagram} {j x : ℕ} (h : ∀ i, (i, j) ∈ σ ↔ i < x) :
    σ.colLen j = x := by
  rcases lt_trichotomy (σ.colLen j) x with hlt | heq | hgt
  · exact absurd (mem_iff_lt_colLen.1 ((h _).2 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).1 (mem_iff_lt_colLen.2 hgt)) (lt_irrefl _)

/-- Row `i` contains a cell of `τ` outside `σ` if and only if row `i` of `σ` is shorter than row `i`
of `τ`. -/
theorem rowMeets_iff {σ τ : YoungDiagram} (i : ℕ) :
    (∃ c ∈ τ.cells, c ∉ σ.cells ∧ c.1 = i) ↔ σ.rowLen i < τ.rowLen i := by
  constructor
  · rintro ⟨⟨i', j⟩, hc, hcσ, hci⟩
    simp only at hci
    subst hci
    rw [mem_cells, mem_iff_lt_rowLen] at hc hcσ
    omega
  · intro hlt
    exact ⟨(i, σ.rowLen i), mem_iff_lt_rowLen.2 hlt,
      fun hm => lt_irrefl _ (mem_iff_lt_rowLen.1 hm), rfl⟩

/-- Column `j` contains a cell of `τ` outside `σ` if and only if column `j` of `σ` is shorter than
column `j` of `τ`. -/
theorem colMeets_iff {σ τ : YoungDiagram} (j : ℕ) :
    (∃ c ∈ τ.cells, c ∉ σ.cells ∧ c.2 = j) ↔ σ.colLen j < τ.colLen j := by
  constructor
  · rintro ⟨⟨i, j'⟩, hc, hcσ, hcj⟩
    simp only at hcj
    subst hcj
    rw [mem_cells, mem_iff_lt_colLen] at hc hcσ
    omega
  · intro hlt
    exact ⟨(σ.colLen j, j), mem_iff_lt_colLen.2 hlt,
      fun hm => lt_irrefl _ (mem_iff_lt_colLen.1 hm), rfl⟩

/-- For `σ ⊆ τ`, the cell `(i, j)` lies in `C_{τ/σ} - R_{τ/σ}` (`colNotRow`) if and only if it lies
in `τ`, column `j` of `σ` is shorter than column `j` of `τ`, and row `i` has the same length in `σ`
and in `τ`. -/
theorem mem_colNotRow {σ τ : YoungDiagram} (_h : σ ≤ τ) (i j : ℕ) :
    (i, j) ∈ colNotRow σ τ ↔
      j < τ.rowLen i ∧ σ.colLen j < τ.colLen j ∧ ¬ σ.rowLen i < τ.rowLen i := by
  unfold colNotRow
  simp only [Finset.mem_filter]
  rw [rowMeets_iff, colMeets_iff, mem_cells, mem_iff_lt_rowLen]

theorem jackBox_eq (σ : YoungDiagram) (i j : ℕ) :
    jackBox jackAlpha σ (i, j) =
      if j < σ.rowLen i then bB (σ.rowLen i - j - 1) (σ.colLen j - i - 1) else 1 := by
  unfold jackBox jackLower jackUpper bB YoungDiagram.arm YoungDiagram.leg
  simp only [mem_cells, mem_iff_lt_rowLen]

/-- The factor of `ψ'_{τ/σ}` at the cell `s`. -/
def cf (σ τ : YoungDiagram) (s : ℕ × ℕ) : RatFunc ℚ :=
  if s ∈ colNotRow σ τ then jackBox jackAlpha τ s / jackBox jackAlpha σ s else 1

theorem cf_of_lt {σ τ : YoungDiagram} (h : σ ≤ τ) {i : ℕ} (hi : σ.rowLen i < τ.rowLen i)
    (j : ℕ) : cf σ τ (i, j) = 1 := by
  unfold cf
  rw [if_neg]
  rw [mem_colNotRow h]
  tauto

theorem cf_of_colLen_eq {σ τ : YoungDiagram} (h : σ ≤ τ) {j : ℕ} (hj : σ.colLen j = τ.colLen j)
    (i : ℕ) : cf σ τ (i, j) = 1 := by
  unfold cf
  rw [if_neg]
  rw [mem_colNotRow h]
  omega

theorem cf_of_eq {σ τ : YoungDiagram} (h : σ ≤ τ) {i : ℕ} (hi : σ.rowLen i = τ.rowLen i)
    (j : ℕ) : cf σ τ (i, j) =
      if j < τ.rowLen i then bB (τ.rowLen i - j - 1) (τ.colLen j - i - 1) /
        bB (τ.rowLen i - j - 1) (σ.colLen j - i - 1) else 1 := by
  unfold cf
  rw [jackBox_eq, jackBox_eq, hi]
  have hc := colLen_le h j
  by_cases hj : j < τ.rowLen i
  · by_cases hcol : σ.colLen j < τ.colLen j
    · rw [if_pos ((mem_colNotRow h i j).2 ⟨hj, hcol, by omega⟩), if_pos hj, if_pos hj, if_pos hj]
    · have he : σ.colLen j = τ.colLen j := by omega
      rw [if_neg (by rw [mem_colNotRow h]; omega), if_pos hj, he, div_self (bB_ne_zero _ _)]
  · rw [if_neg (by rw [mem_colNotRow h]; omega), if_neg hj]

/-- When the row `i` has the same length in `σ ≤ τ ≤ υ`, the factors at `(i, j)` multiply. -/
theorem cf_trans {σ τ υ : YoungDiagram} (h₁ : σ ≤ τ) (h₂ : τ ≤ υ) {i : ℕ}
    (hi₁ : σ.rowLen i = τ.rowLen i) (hi₂ : τ.rowLen i = υ.rowLen i) (j : ℕ) :
    cf σ τ (i, j) * cf τ υ (i, j) = cf σ υ (i, j) := by
  rw [cf_of_eq h₁ hi₁, cf_of_eq h₂ hi₂, cf_of_eq (h₁.trans h₂) (hi₁.trans hi₂), hi₂]
  split_ifs
  · rw [div_mul_div_comm, mul_comm (bB _ (τ.colLen j - i - 1)),
      mul_div_mul_right _ _ (bB_ne_zero _ _)]
  · rw [one_mul]

/-- `ψ'_{τ/σ}` as a product over the first `N₀` cells of column `j₀` and the first `N₁` cells of
column `j₁`, when every cell of `τ/σ` lies in one of these columns. -/
theorem vPieri_eq_twoCols {σ τ : YoungDiagram} (h : σ ≤ τ) {j₀ j₁ N₀ N₁ : ℕ} (hj : j₀ ≠ j₁)
    (hcol : ∀ c ∈ τ.cells, c ∉ σ.cells → c.2 = j₀ ∨ c.2 = j₁)
    (hN₀ : τ.colLen j₀ ≤ N₀) (hN₁ : τ.colLen j₁ ≤ N₁) :
    jackVPieriCoeff jackAlpha σ τ =
      (∏ i ∈ Finset.range N₀, cf σ τ (i, j₀)) * ∏ i ∈ Finset.range N₁, cf σ τ (i, j₁) := by
  classical
  have hsub : colNotRow σ τ ⊆ Finset.range N₀ ×ˢ {j₀} ∪ Finset.range N₁ ×ˢ {j₁} := by
    rintro ⟨i, j⟩ hs
    have hs' := (mem_colNotRow h i j).1 hs
    obtain ⟨c, hc, hcσ, hcj⟩ := (colMeets_iff j).2 hs'.2.1
    have hi : i < τ.colLen j := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hs'.1)
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_range, Finset.mem_singleton]
    rcases hcol c hc hcσ with h0 | h0
    · rw [hcj] at h0
      subst h0
      exact Or.inl ⟨by omega, rfl⟩
    · rw [hcj] at h0
      subst h0
      exact Or.inr ⟨by omega, rfl⟩
  have hdisj : Disjoint (Finset.range N₀ ×ˢ ({j₀} : Finset ℕ))
      (Finset.range N₁ ×ˢ ({j₁} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact hj (h1.2.symm.trans h2.2)
  unfold jackVPieriCoeff
  calc ∏ s ∈ colNotRow σ τ, jackBox jackAlpha τ s / jackBox jackAlpha σ s
      = ∏ s ∈ (Finset.range N₀ ×ˢ {j₀} ∪ Finset.range N₁ ×ˢ {j₁}) ∩ colNotRow σ τ,
          jackBox jackAlpha τ s / jackBox jackAlpha σ s := by
        rw [Finset.inter_eq_right.2 hsub]
    _ = ∏ s ∈ Finset.range N₀ ×ˢ {j₀} ∪ Finset.range N₁ ×ˢ {j₁}, cf σ τ s :=
        (Finset.prod_ite_mem _ (colNotRow σ τ) _).symm
    _ = _ := by
        rw [Finset.prod_union hdisj, Finset.prod_product, Finset.prod_product]
        simp only [Finset.prod_singleton]

/-- `∏_{a ≤ i < b} g(i) / g(i + 1) = g(a) / g(b)`. -/
theorem prod_Ico_div_succ (g : ℕ → RatFunc ℚ) (hg : ∀ i, g i ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ i ∈ Finset.Ico a b, g i / g (i + 1) = g a / g b := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (hg a)]
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, ih, div_mul_div_comm, mul_comm (g a),
      mul_div_mul_left _ _ (hg n)]

/-! ### Removing a corner -/

/-- `τ` without the cell `c`, when neither `(c.1 + 1, c.2)` nor `(c.1, c.2 + 1)` lies in `τ`. -/
def eraseCell (τ : YoungDiagram) (c : ℕ × ℕ) (h1 : (c.1 + 1, c.2) ∉ τ)
    (h2 : (c.1, c.2 + 1) ∉ τ) : YoungDiagram where
  cells := τ.cells.erase c
  isLowerSet := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_erase] at ha ⊢
    refine ⟨?_, τ.isLowerSet hba ha.2⟩
    intro hbc
    rw [hbc] at hba
    obtain ⟨hb1, hb2⟩ := Prod.le_def.1 hba
    rcases Nat.lt_or_ge c.1 a.1 with h | h
    · exact h1 (τ.isLowerSet (Prod.le_def.2 ⟨by simpa using h, hb2⟩) ha.2)
    · have he : a.1 = c.1 := le_antisymm h hb1
      have hlt : c.2 < a.2 := by
        by_contra hh
        exact ha.1 (Prod.ext he (le_antisymm (not_lt.1 hh) hb2))
      exact h2 (τ.isLowerSet (Prod.le_def.2 ⟨by simp [he], by simpa using hlt⟩) ha.2)

/-- The cells of `τ` without `c` are the cells of `τ` other than `c`. -/
theorem mem_eraseCell {τ : YoungDiagram} {c : ℕ × ℕ} {h1 h2} {x : ℕ × ℕ} :
    x ∈ eraseCell τ c h1 h2 ↔ x ∈ τ ∧ x ≠ c := by
  show x ∈ τ.cells.erase c ↔ _
  rw [Finset.mem_erase]
  exact and_comm

/-- `τ` without the corner `c` is contained in `τ`. -/
theorem eraseCell_le {τ : YoungDiagram} {c : ℕ × ℕ} {h1 h2} : eraseCell τ c h1 h2 ≤ τ :=
  fun _ hx => (mem_eraseCell.1 hx).1

/-- For a corner `(r, s)` of `τ`, removing it shortens row `r` to length `s` and leaves the other
rows unchanged. -/
theorem rowLen_eraseCell {τ : YoungDiagram} {r s : ℕ} {h1 h2} (hc : (r, s) ∈ τ) (i : ℕ) :
    (eraseCell τ (r, s) h1 h2).rowLen i = if i = r then s else τ.rowLen i := by
  have hτ : τ.rowLen r = s + 1 := by
    have a := mem_iff_lt_rowLen.1 hc
    have b : ¬ s + 1 < τ.rowLen r := fun hh => h2 (mem_iff_lt_rowLen.2 hh)
    omega
  apply rowLen_eq_of_iff
  intro j
  rw [mem_eraseCell, mem_iff_lt_rowLen, Ne, Prod.mk.injEq]
  split_ifs with hi
  · subst hi
    rw [hτ]
    constructor <;> intro hh <;> omega
  · constructor
    · exact fun hh => hh.1
    · exact fun hh => ⟨hh, fun h' => hi h'.1⟩

/-- For a corner `(r, s)` of `τ`, removing it shortens column `s` to length `r` and leaves the
other columns unchanged. -/
theorem colLen_eraseCell {τ : YoungDiagram} {r s : ℕ} {h1 h2} (hc : (r, s) ∈ τ) (j : ℕ) :
    (eraseCell τ (r, s) h1 h2).colLen j = if j = s then r else τ.colLen j := by
  have hτ : τ.colLen s = r + 1 := by
    have a := mem_iff_lt_colLen.1 hc
    have b : ¬ r + 1 < τ.colLen s := fun hh => h1 (mem_iff_lt_colLen.2 hh)
    omega
  apply colLen_eq_of_iff
  intro i
  rw [mem_eraseCell, mem_iff_lt_colLen, Ne, Prod.mk.injEq]
  split_ifs with hj
  · subst hj
    rw [hτ]
    constructor <;> intro hh <;> omega
  · constructor
    · exact fun hh => hh.1
    · exact fun hh => ⟨hh, fun h' => hj h'.2⟩

/-! ### The shape of a vertical strip in two columns -/

/-- `λ/μ` is a vertical strip whose cells lie in the columns `j₀ < j₁`, and both columns meet
`λ/μ`. -/
structure Setup (μ lam : YoungDiagram) (j₀ j₁ : ℕ) : Prop where
  le : μ ≤ lam
  row : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1
  col : ∀ c ∈ lam.cells, c ∉ μ.cells → c.2 = j₀ ∨ c.2 = j₁
  lt : j₀ < j₁
  m₀ : μ.colLen j₀ < lam.colLen j₀
  m₁ : μ.colLen j₁ < lam.colLen j₁

theorem setup_of {μ lam : YoungDiagram} {k : ℕ} (hv : lam ∈ vStrips μ (k + 2)) {j₀ j₁ : ℕ}
    (hj : j₀ < j₁) (hc : KTT.stripCols μ lam = {j₀, j₁}) : Setup μ lam j₀ j₁ := by
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at hv
  obtain ⟨-, hle, hrow⟩ := hv
  have hmem : ∀ j, j ∈ KTT.stripCols μ lam ↔ ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = j := by
    intro j
    simp only [KTT.stripCols, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨c, ⟨h1, h2⟩, h3⟩
      exact ⟨c, h1, h2, h3⟩
    · rintro ⟨c, h1, h2, h3⟩
      exact ⟨c, ⟨h1, h2⟩, h3⟩
  refine ⟨hle, hrow, ?_, hj, ?_, ?_⟩
  · intro c hc1 hc2
    have : c.2 ∈ KTT.stripCols μ lam := (hmem _).2 ⟨c, hc1, hc2, rfl⟩
    rw [hc] at this
    simpa using this
  · rw [← colMeets_iff, ← hmem, hc]
    simp
  · rw [← colMeets_iff, ← hmem, hc]
    simp

namespace Setup

variable {μ lam : YoungDiagram} {j₀ j₁ : ℕ} (S : Setup μ lam j₀ j₁)
include S

theorem n₁_le : lam.colLen j₁ ≤ μ.colLen j₀ := by
  have hm := S.m₁
  have hl := S.lt
  have h1 : (lam.colLen j₁ - 1, j₁) ∈ lam := mem_iff_lt_colLen.2 (by omega)
  have h3 := mem_iff_lt_rowLen.1 h1
  have h5 := S.row (lam.colLen j₁ - 1)
  have h6 : (lam.colLen j₁ - 1, j₀) ∈ μ := mem_iff_lt_rowLen.2 (by omega)
  have := mem_iff_lt_colLen.1 h6
  omega

theorem strip_row {i j : ℕ} (h1 : (i, j) ∈ lam) (h2 : (i, j) ∉ μ) (h3 : (i, j + 1) ∉ lam) :
    μ.rowLen i = j ∧ lam.rowLen i = j + 1 := by
  have a1 := mem_iff_lt_rowLen.1 h1
  have a2 : ¬ j < μ.rowLen i := fun h => h2 (mem_iff_lt_rowLen.2 h)
  have a3 : ¬ j + 1 < lam.rowLen i := fun h => h3 (mem_iff_lt_rowLen.2 h)
  have a4 := S.row i
  omega

theorem row₁ {i : ℕ} (hi1 : μ.colLen j₁ ≤ i) (hi2 : i < lam.colLen j₁) :
    μ.rowLen i = j₁ ∧ lam.rowLen i = j₁ + 1 := by
  have hl := S.lt
  have h1 : (i, j₁) ∈ lam := mem_iff_lt_colLen.2 hi2
  have h2 : (i, j₁) ∉ μ := fun h => by have := mem_iff_lt_colLen.1 h; omega
  refine S.strip_row h1 h2 fun h3 => ?_
  have h4 : (i, j₁ + 1) ∉ μ := fun h => h2 (μ.up_left_mem le_rfl (Nat.le_succ _) h)
  rcases S.col _ h3 h4 with h | h
  · simp only at h
    omega
  · simp only at h
    omega

theorem row₀ {i : ℕ} (hi1 : μ.colLen j₀ ≤ i) (hi2 : i < lam.colLen j₀) :
    μ.rowLen i = j₀ ∧ lam.rowLen i = j₀ + 1 := by
  have hn := S.n₁_le
  have h1 : (i, j₀) ∈ lam := mem_iff_lt_colLen.2 hi2
  have h2 : (i, j₀) ∉ μ := fun h => by have := mem_iff_lt_colLen.1 h; omega
  refine S.strip_row h1 h2 fun h3 => ?_
  have h4 : (i, j₀ + 1) ∉ μ := fun h => h2 (μ.up_left_mem le_rfl (Nat.le_succ _) h)
  rcases S.col _ h3 h4 with h | h
  · simp only at h
    omega
  · simp only at h
    rw [h] at h3
    have := mem_iff_lt_colLen.1 h3
    omega

theorem row_other {i : ℕ} (h₀ : ¬ (μ.colLen j₀ ≤ i ∧ i < lam.colLen j₀))
    (h₁ : ¬ (μ.colLen j₁ ≤ i ∧ i < lam.colLen j₁)) : μ.rowLen i = lam.rowLen i := by
  have hle := rowLen_le S.le i
  by_contra hne
  have hlt : μ.rowLen i < lam.rowLen i := lt_of_le_of_ne hle hne
  have hc1 : (i, μ.rowLen i) ∈ lam := mem_iff_lt_rowLen.2 hlt
  have hc2 : (i, μ.rowLen i) ∉ μ := fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h)
  rcases S.col _ hc1 hc2 with h | h
  · simp only at h
    rw [h] at hc1 hc2
    exact h₀ ⟨not_lt.1 fun hh => hc2 (mem_iff_lt_colLen.2 hh), mem_iff_lt_colLen.1 hc1⟩
  · simp only at h
    rw [h] at hc1 hc2
    exact h₁ ⟨not_lt.1 fun hh => hc2 (mem_iff_lt_colLen.2 hh), mem_iff_lt_colLen.1 hc1⟩

theorem card_sdiff : (lam.cells \ μ.cells).card =
    (lam.colLen j₀ - μ.colLen j₀) + (lam.colLen j₁ - μ.colLen j₁) := by
  have hl := S.lt
  have e : lam.cells \ μ.cells = Finset.Ico (μ.colLen j₀) (lam.colLen j₀) ×ˢ {j₀} ∪
      Finset.Ico (μ.colLen j₁) (lam.colLen j₁) ×ˢ {j₁} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, mem_cells, Finset.mem_union, Finset.mem_product, Finset.mem_Ico,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hlo : μ.colLen j ≤ i := not_lt.1 fun hh => h2 (mem_iff_lt_colLen.2 hh)
      have hhi : i < lam.colLen j := mem_iff_lt_colLen.1 h1
      rcases S.col _ h1 h2 with h | h
      · simp only at h
        subst h
        exact Or.inl ⟨⟨hlo, hhi⟩, rfl⟩
      · simp only at h
        subst h
        exact Or.inr ⟨⟨hlo, hhi⟩, rfl⟩
    · rintro (⟨⟨h1, h2⟩, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩)
      · exact ⟨mem_iff_lt_colLen.2 h2, fun hh => by have := mem_iff_lt_colLen.1 hh; omega⟩
      · exact ⟨mem_iff_lt_colLen.2 h2, fun hh => by have := mem_iff_lt_colLen.1 hh; omega⟩
  have hdisj : Disjoint (Finset.Ico (μ.colLen j₀) (lam.colLen j₀) ×ˢ ({j₀} : Finset ℕ))
      (Finset.Ico (μ.colLen j₁) (lam.colLen j₁) ×ˢ ({j₁} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
    omega
  rw [e, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Nat.card_Ico, Nat.card_Ico, Finset.card_singleton, Finset.card_singleton, mul_one, mul_one]

theorem corner₀ : (lam.colLen j₀ - 1 + 1, j₀) ∉ lam ∧ (lam.colLen j₀ - 1, j₀ + 1) ∉ lam := by
  have hm := S.m₀
  constructor
  · intro h
    have := mem_iff_lt_colLen.1 h
    omega
  · intro h
    have := mem_iff_lt_rowLen.1 h
    rw [(S.row₀ (by omega) (by omega)).2] at this
    omega

theorem corner₁ : (lam.colLen j₁ - 1 + 1, j₁) ∉ lam ∧ (lam.colLen j₁ - 1, j₁ + 1) ∉ lam := by
  have hm := S.m₁
  constructor
  · intro h
    have := mem_iff_lt_colLen.1 h
    omega
  · intro h
    have := mem_iff_lt_rowLen.1 h
    rw [(S.row₁ (by omega) (by omega)).2] at this
    omega

omit S in
/-- `ρ₀ = λ - (λ'_{j₀} - 1, j₀)`. -/
def rho₀ (S : Setup μ lam j₀ j₁) : YoungDiagram :=
  eraseCell lam (lam.colLen j₀ - 1, j₀) S.corner₀.1 S.corner₀.2

omit S in
/-- `ρ₁ = λ - (λ'_{j₁} - 1, j₁)`. -/
def rho₁ (S : Setup μ lam j₀ j₁) : YoungDiagram :=
  eraseCell lam (lam.colLen j₁ - 1, j₁) S.corner₁.1 S.corner₁.2

theorem mem₀ : (lam.colLen j₀ - 1, j₀) ∈ lam := mem_iff_lt_colLen.2 (by have := S.m₀; omega)

theorem mem₁ : (lam.colLen j₁ - 1, j₁) ∈ lam := mem_iff_lt_colLen.2 (by have := S.m₁; omega)

theorem rho₀_rowLen (i : ℕ) :
    S.rho₀.rowLen i = if i = lam.colLen j₀ - 1 then j₀ else lam.rowLen i :=
  rowLen_eraseCell S.mem₀ i

theorem rho₀_colLen (j : ℕ) :
    S.rho₀.colLen j = if j = j₀ then lam.colLen j₀ - 1 else lam.colLen j :=
  colLen_eraseCell S.mem₀ j

theorem rho₁_rowLen (i : ℕ) :
    S.rho₁.rowLen i = if i = lam.colLen j₁ - 1 then j₁ else lam.rowLen i :=
  rowLen_eraseCell S.mem₁ i

theorem rho₁_colLen (j : ℕ) :
    S.rho₁.colLen j = if j = j₁ then lam.colLen j₁ - 1 else lam.colLen j :=
  colLen_eraseCell S.mem₁ j

theorem rho₀_le : S.rho₀ ≤ lam := eraseCell_le

theorem rho₁_le : S.rho₁ ≤ lam := eraseCell_le

theorem le_rho₀ : μ ≤ S.rho₀ := by
  have := S.m₀
  intro x hx
  refine mem_eraseCell.2 ⟨S.le hx, ?_⟩
  rintro rfl
  have := mem_iff_lt_colLen.1 hx
  omega

theorem le_rho₁ : μ ≤ S.rho₁ := by
  have := S.m₁
  intro x hx
  refine mem_eraseCell.2 ⟨S.le hx, ?_⟩
  rintro rfl
  have := mem_iff_lt_colLen.1 hx
  omega

/-! ### The `ρ` of the double Pieri rule -/

/-- Under `Setup μ λ j₀ j₁`, every diagram `ρ` with `μ ⊆ ρ ⊆ λ` and `|λ| = |ρ| + 1` is `ρ₀` or
`ρ₁`. -/
theorem rho_cases {ρ : YoungDiagram} (h1 : μ ≤ ρ) (h2 : ρ ≤ lam) (hs : lam.size = ρ.size + 1) :
    ρ = S.rho₀ ∨ ρ = S.rho₁ := by
  have hsub : ρ.cells ⊆ lam.cells := h2
  have hcard : (lam.cells \ ρ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    unfold YoungDiagram.size at hs
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard
  have hcm := Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)
  have hcells : ∀ x, x ∈ ρ ↔ x ∈ lam ∧ x ≠ c := by
    intro x
    constructor
    · intro hx
      exact ⟨h2 hx, fun h => hcm.2 (by rw [← h]; exact hx)⟩
    · rintro ⟨hx, hne⟩
      by_contra hxρ
      have : x ∈ lam.cells \ ρ.cells := Finset.mem_sdiff.2 ⟨hx, hxρ⟩
      rw [hc] at this
      exact hne (Finset.mem_singleton.1 this)
  obtain ⟨i, j⟩ := c
  have hcμ : (i, j) ∉ μ := fun h => hcm.2 (h1 h)
  have hdown : (i + 1, j) ∉ lam := by
    intro h
    have : (i + 1, j) ∈ ρ := (hcells _).2 ⟨h, by simp⟩
    exact hcm.2 (ρ.up_left_mem (Nat.le_succ i) le_rfl this)
  have hi1 := mem_iff_lt_colLen.1 hcm.1
  have hi2 : ¬ i + 1 < lam.colLen j := fun hh => hdown (mem_iff_lt_colLen.2 hh)
  rcases S.col _ hcm.1 hcμ with hj | hj
  · simp only at hj
    subst j
    left
    apply YoungDiagram.ext
    ext x
    rw [mem_cells, mem_cells, hcells, rho₀, mem_eraseCell, show i = lam.colLen j₀ - 1 by omega]
  · simp only at hj
    subst j
    right
    apply YoungDiagram.ext
    ext x
    rw [mem_cells, mem_cells, hcells, rho₁, mem_eraseCell, show i = lam.colLen j₁ - 1 by omega]

theorem size_rho₀ : S.rho₀.size = lam.size - 1 :=
  Finset.card_erase_of_mem S.mem₀

theorem size_rho₁ : S.rho₁.size = lam.size - 1 :=
  Finset.card_erase_of_mem S.mem₁

theorem rho₀_ne_rho₁ : S.rho₀ ≠ S.rho₁ := by
  intro h
  have hm : (lam.colLen j₀ - 1, j₀) ∈ S.rho₁ := by
    refine mem_eraseCell.2 ⟨S.mem₀, ?_⟩
    rw [Ne, Prod.mk.injEq]
    exact fun h' => S.lt.ne h'.2
  rw [← h] at hm
  exact (mem_eraseCell.1 hm).2 rfl

theorem rho₀_mem {k : ℕ} (hsz : lam.size = μ.size + (k + 2)) :
    S.rho₀ ∈ vStrips μ (k + 1) ∧ lam ∈ vStrips S.rho₀ 1 := by
  have hs := S.size_rho₀
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]
  refine ⟨⟨by omega, S.le_rho₀, fun i => (rowLen_le S.rho₀_le i).trans (S.row i)⟩,
    ⟨by omega, S.rho₀_le, fun i => ?_⟩⟩
  rw [S.rho₀_rowLen]
  split_ifs with hi
  · have := S.m₀
    rw [(S.row₀ (by omega) (by omega)).2]
  · omega

theorem rho₁_mem {k : ℕ} (hsz : lam.size = μ.size + (k + 2)) :
    S.rho₁ ∈ vStrips μ (k + 1) ∧ lam ∈ vStrips S.rho₁ 1 := by
  have hs := S.size_rho₁
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]
  refine ⟨⟨by omega, S.le_rho₁, fun i => (rowLen_le S.rho₁_le i).trans (S.row i)⟩,
    ⟨by omega, S.rho₁_le, fun i => ?_⟩⟩
  rw [S.rho₁_rowLen]
  split_ifs with hi
  · have := S.m₁
    rw [(S.row₁ (by omega) (by omega)).2]
  · omega

/-! ### The two products `ψ'_{ρ/μ} ψ'_{λ/ρ}` -/

theorem hcol' {σ τ : YoungDiagram} (hσ : μ ≤ σ) (hτ : τ ≤ lam) :
    ∀ c ∈ τ.cells, c ∉ σ.cells → c.2 = j₀ ∨ c.2 = j₁ :=
  fun c hc hcσ => S.col c (hτ hc) (fun h => hcσ (hσ h))

theorem psi₀ : jackVPieriCoeff jackAlpha μ S.rho₀ * jackVPieriCoeff jackAlpha S.rho₀ lam =
    jackVPieriCoeff jackAlpha μ lam *
      (bB (j₁ - j₀) (lam.colLen j₀ - 1 - μ.colLen j₁) /
          bB (j₁ - j₀) (lam.colLen j₀ - 1 - lam.colLen j₁) *
        (bB 0 (lam.colLen j₀ - 1 - μ.colLen j₀) / bB 0 0)) := by
  have hl := S.lt
  have hm₀ := S.m₀
  have hm₁ := S.m₁
  have hn := S.n₁_le
  have hne : j₀ ≠ j₁ := hl.ne
  rw [vPieri_eq_twoCols S.le_rho₀ hne (S.hcol' le_rfl S.rho₀_le) (colLen_le S.rho₀_le j₀)
      (colLen_le S.rho₀_le j₁),
    vPieri_eq_twoCols S.rho₀_le hne (S.hcol' S.le_rho₀ le_rfl) le_rfl le_rfl,
    vPieri_eq_twoCols S.le hne (S.hcol' le_rfl le_rfl) le_rfl le_rfl]
  have hcj₀ : S.rho₀.colLen j₀ = lam.colLen j₀ - 1 := by rw [S.rho₀_colLen, if_pos rfl]
  have hcj₁ : S.rho₀.colLen j₁ = lam.colLen j₁ := by rw [S.rho₀_colLen, if_neg hne.symm]
  have e0 : ∀ i ∈ Finset.range (lam.colLen j₀),
      cf μ S.rho₀ (i, j₀) * cf S.rho₀ lam (i, j₀) = cf μ lam (i, j₀) *
        ((if i ∈ Finset.Ico (μ.colLen j₁) (lam.colLen j₁) then
            bB (j₁ - j₀) (lam.colLen j₀ - 1 - i) / bB (j₁ - j₀) (lam.colLen j₀ - 1 - (i + 1))
          else 1) *
          (if i ∈ Finset.Ico (μ.colLen j₀) (lam.colLen j₀ - 1) then
            bB 0 (lam.colLen j₀ - 1 - i) / bB 0 (lam.colLen j₀ - 1 - (i + 1))
          else 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_Ico]
    have hr := S.rho₀_rowLen i
    rcases (by omega : i < μ.colLen j₁ ∨ (μ.colLen j₁ ≤ i ∧ i < lam.colLen j₁) ∨
        (lam.colLen j₁ ≤ i ∧ i < μ.colLen j₀) ∨ (μ.colLen j₀ ≤ i ∧ i < lam.colLen j₀ - 1) ∨
        i = lam.colLen j₀ - 1) with h | h | h | h | h
    · have hμ : μ.rowLen i = lam.rowLen i := S.row_other (by omega) (by omega)
      rw [if_neg (by omega)] at hr
      rw [cf_trans S.le_rho₀ S.rho₀_le (hμ.trans hr.symm) hr]
      split_ifs <;> first | omega | simp
    · obtain ⟨hμ, hl'⟩ := S.row₁ h.1 h.2
      rw [if_neg (by omega), hl'] at hr
      rw [cf_of_lt S.le_rho₀ (by omega : μ.rowLen i < S.rho₀.rowLen i),
        cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i),
        cf_of_eq S.rho₀_le (hr.trans hl'.symm), hl', hcj₀]
      split_ifs <;> first | omega | (simp only [one_mul, mul_one]; congr 1 <;> congr 1 <;> omega)
    · have hμ : μ.rowLen i = lam.rowLen i := S.row_other (by omega) (by omega)
      rw [if_neg (by omega)] at hr
      rw [cf_trans S.le_rho₀ S.rho₀_le (hμ.trans hr.symm) hr]
      split_ifs <;> first | omega | simp
    · obtain ⟨hμ, hl'⟩ := S.row₀ h.1 (by omega)
      rw [if_neg (by omega), hl'] at hr
      rw [cf_of_lt S.le_rho₀ (by omega : μ.rowLen i < S.rho₀.rowLen i),
        cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i),
        cf_of_eq S.rho₀_le (hr.trans hl'.symm), hl', hcj₀]
      split_ifs <;> first | omega | (simp only [one_mul, mul_one]; congr 1 <;> congr 1 <;> omega)
    · obtain ⟨hμ, hl'⟩ := S.row₀ (i := i) (by omega) (by omega)
      rw [if_pos h] at hr
      rw [cf_of_eq S.le_rho₀ (hμ.trans hr.symm), hr,
        cf_of_lt S.rho₀_le (by omega : S.rho₀.rowLen i < lam.rowLen i),
        cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i)]
      split_ifs <;> first | omega | simp
  have e1 : ∀ i ∈ Finset.range (lam.colLen j₁),
      cf μ S.rho₀ (i, j₁) * cf S.rho₀ lam (i, j₁) = cf μ lam (i, j₁) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hr := S.rho₀_rowLen i
    rw [if_neg (by omega)] at hr
    rcases (by omega : i < μ.colLen j₁ ∨ (μ.colLen j₁ ≤ i ∧ i < lam.colLen j₁)) with h | h
    · have hμ : μ.rowLen i = lam.rowLen i := S.row_other (by omega) (by omega)
      rw [cf_trans S.le_rho₀ S.rho₀_le (hμ.trans hr.symm) hr]
    · obtain ⟨hμ, hl'⟩ := S.row₁ h.1 h.2
      rw [cf_of_lt S.le_rho₀ (by omega : μ.rowLen i < S.rho₀.rowLen i),
        cf_of_colLen_eq S.rho₀_le hcj₁, cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i),
        one_mul]
  have p0 : ∏ i ∈ Finset.range (lam.colLen j₀),
      ((if i ∈ Finset.Ico (μ.colLen j₁) (lam.colLen j₁) then
            bB (j₁ - j₀) (lam.colLen j₀ - 1 - i) / bB (j₁ - j₀) (lam.colLen j₀ - 1 - (i + 1))
          else 1) *
          (if i ∈ Finset.Ico (μ.colLen j₀) (lam.colLen j₀ - 1) then
            bB 0 (lam.colLen j₀ - 1 - i) / bB 0 (lam.colLen j₀ - 1 - (i + 1))
          else 1)) =
      bB (j₁ - j₀) (lam.colLen j₀ - 1 - μ.colLen j₁) /
          bB (j₁ - j₀) (lam.colLen j₀ - 1 - lam.colLen j₁) *
        (bB 0 (lam.colLen j₀ - 1 - μ.colLen j₀) / bB 0 0) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.prod_ite_mem,
      Finset.inter_eq_right.2 (fun x hx => by
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega),
      Finset.inter_eq_right.2 (fun x hx => by
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega),
      prod_Ico_div_succ (fun i => bB (j₁ - j₀) (lam.colLen j₀ - 1 - i)) (fun _ => bB_ne_zero _ _)
        hm₁.le,
      prod_Ico_div_succ (fun i => bB 0 (lam.colLen j₀ - 1 - i)) (fun _ => bB_ne_zero _ _)
        (by omega : μ.colLen j₀ ≤ lam.colLen j₀ - 1), Nat.sub_self]
  have hp0 : (∏ i ∈ Finset.range (lam.colLen j₀), cf μ S.rho₀ (i, j₀)) *
      (∏ i ∈ Finset.range (lam.colLen j₀), cf S.rho₀ lam (i, j₀)) =
      (∏ i ∈ Finset.range (lam.colLen j₀), cf μ lam (i, j₀)) *
      (bB (j₁ - j₀) (lam.colLen j₀ - 1 - μ.colLen j₁) /
          bB (j₁ - j₀) (lam.colLen j₀ - 1 - lam.colLen j₁) *
        (bB 0 (lam.colLen j₀ - 1 - μ.colLen j₀) / bB 0 0)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl e0, Finset.prod_mul_distrib, p0]
  have hp1 : (∏ i ∈ Finset.range (lam.colLen j₁), cf μ S.rho₀ (i, j₁)) *
      (∏ i ∈ Finset.range (lam.colLen j₁), cf S.rho₀ lam (i, j₁)) =
      ∏ i ∈ Finset.range (lam.colLen j₁), cf μ lam (i, j₁) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl e1]
  calc _ = ((∏ i ∈ Finset.range (lam.colLen j₀), cf μ S.rho₀ (i, j₀)) *
          (∏ i ∈ Finset.range (lam.colLen j₀), cf S.rho₀ lam (i, j₀))) *
        ((∏ i ∈ Finset.range (lam.colLen j₁), cf μ S.rho₀ (i, j₁)) *
          (∏ i ∈ Finset.range (lam.colLen j₁), cf S.rho₀ lam (i, j₁))) := by ring
    _ = _ := by rw [hp0, hp1]; ring

theorem psi₁ : jackVPieriCoeff jackAlpha μ S.rho₁ * jackVPieriCoeff jackAlpha S.rho₁ lam =
    jackVPieriCoeff jackAlpha μ lam *
      (bB (j₁ - j₀ - 1) (lam.colLen j₀ - lam.colLen j₁) /
          bB (j₁ - j₀ - 1) (μ.colLen j₀ - lam.colLen j₁) *
        (bB 0 (lam.colLen j₁ - 1 - μ.colLen j₁) / bB 0 0)) := by
  have hl := S.lt
  have hm₀ := S.m₀
  have hm₁ := S.m₁
  have hn := S.n₁_le
  have hne : j₀ ≠ j₁ := hl.ne
  rw [vPieri_eq_twoCols S.le_rho₁ hne (S.hcol' le_rfl S.rho₁_le) (colLen_le S.rho₁_le j₀)
      (colLen_le S.rho₁_le j₁),
    vPieri_eq_twoCols S.rho₁_le hne (S.hcol' S.le_rho₁ le_rfl) le_rfl le_rfl,
    vPieri_eq_twoCols S.le hne (S.hcol' le_rfl le_rfl) le_rfl le_rfl]
  have hcj₀ : S.rho₁.colLen j₀ = lam.colLen j₀ := by rw [S.rho₁_colLen, if_neg hne]
  have hcj₁ : S.rho₁.colLen j₁ = lam.colLen j₁ - 1 := by rw [S.rho₁_colLen, if_pos rfl]
  have e0 : ∀ i ∈ Finset.range (lam.colLen j₀),
      cf μ S.rho₁ (i, j₀) * cf S.rho₁ lam (i, j₀) = cf μ lam (i, j₀) *
        (if i = lam.colLen j₁ - 1 then
            bB (j₁ - j₀ - 1) (lam.colLen j₀ - lam.colLen j₁) /
              bB (j₁ - j₀ - 1) (μ.colLen j₀ - lam.colLen j₁)
          else 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hr := S.rho₁_rowLen i
    rcases (by omega : (i < μ.colLen j₁ ∨ (lam.colLen j₁ ≤ i ∧ i < μ.colLen j₀)) ∨
        (μ.colLen j₁ ≤ i ∧ i < lam.colLen j₁ - 1) ∨ i = lam.colLen j₁ - 1 ∨
        (μ.colLen j₀ ≤ i ∧ i < lam.colLen j₀)) with h | h | h | h
    · have hμ : μ.rowLen i = lam.rowLen i := S.row_other (by omega) (by omega)
      rw [if_neg (by omega)] at hr
      rw [cf_trans S.le_rho₁ S.rho₁_le (hμ.trans hr.symm) hr]
      split_ifs <;> first | omega | simp
    · obtain ⟨hμ, hl'⟩ := S.row₁ h.1 (by omega)
      rw [if_neg (by omega), hl'] at hr
      rw [cf_of_lt S.le_rho₁ (by omega : μ.rowLen i < S.rho₁.rowLen i),
        cf_of_colLen_eq S.rho₁_le hcj₀, cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i)]
      split_ifs <;> first | omega | simp
    · obtain ⟨hμ, hl'⟩ := S.row₁ (i := i) (by omega) (by omega)
      rw [if_pos h] at hr
      rw [cf_of_eq S.le_rho₁ (hμ.trans hr.symm), hr, hcj₀,
        cf_of_colLen_eq S.rho₁_le hcj₀, cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i)]
      split_ifs
      simp only [one_mul, mul_one]
      congr 1 <;> congr 1 <;> omega
    · obtain ⟨hμ, hl'⟩ := S.row₀ h.1 h.2
      rw [if_neg (by omega), hl'] at hr
      rw [cf_of_lt S.le_rho₁ (by omega : μ.rowLen i < S.rho₁.rowLen i),
        cf_of_colLen_eq S.rho₁_le hcj₀, cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i)]
      split_ifs <;> first | omega | simp
  have e1 : ∀ i ∈ Finset.range (lam.colLen j₁),
      cf μ S.rho₁ (i, j₁) * cf S.rho₁ lam (i, j₁) = cf μ lam (i, j₁) *
        (if i ∈ Finset.Ico (μ.colLen j₁) (lam.colLen j₁ - 1) then
            bB 0 (lam.colLen j₁ - 1 - i) / bB 0 (lam.colLen j₁ - 1 - (i + 1))
          else 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_Ico]
    have hr := S.rho₁_rowLen i
    rcases (by omega : i < μ.colLen j₁ ∨ (μ.colLen j₁ ≤ i ∧ i < lam.colLen j₁ - 1) ∨
        i = lam.colLen j₁ - 1) with h | h | h
    · have hμ : μ.rowLen i = lam.rowLen i := S.row_other (by omega) (by omega)
      rw [if_neg (by omega)] at hr
      rw [cf_trans S.le_rho₁ S.rho₁_le (hμ.trans hr.symm) hr]
      split_ifs <;> first | omega | simp
    · obtain ⟨hμ, hl'⟩ := S.row₁ h.1 (by omega)
      rw [if_neg (by omega), hl'] at hr
      rw [cf_of_lt S.le_rho₁ (by omega : μ.rowLen i < S.rho₁.rowLen i),
        cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i),
        cf_of_eq S.rho₁_le (hr.trans hl'.symm), hl', hcj₁]
      split_ifs <;> first | omega | (simp only [one_mul, mul_one]; congr 1 <;> congr 1 <;> omega)
    · obtain ⟨hμ, hl'⟩ := S.row₁ (i := i) (by omega) (by omega)
      rw [if_pos h] at hr
      rw [cf_of_eq S.le_rho₁ (hμ.trans hr.symm), hr,
        cf_of_lt S.rho₁_le (by omega : S.rho₁.rowLen i < lam.rowLen i),
        cf_of_lt S.le (by omega : μ.rowLen i < lam.rowLen i)]
      split_ifs <;> first | omega | simp
  have p0 : ∏ i ∈ Finset.range (lam.colLen j₀),
      (if i = lam.colLen j₁ - 1 then
            bB (j₁ - j₀ - 1) (lam.colLen j₀ - lam.colLen j₁) /
              bB (j₁ - j₀ - 1) (μ.colLen j₀ - lam.colLen j₁)
          else 1) =
      bB (j₁ - j₀ - 1) (lam.colLen j₀ - lam.colLen j₁) /
        bB (j₁ - j₀ - 1) (μ.colLen j₀ - lam.colLen j₁) := by
    rw [Finset.prod_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  have p1 : ∏ i ∈ Finset.range (lam.colLen j₁),
      (if i ∈ Finset.Ico (μ.colLen j₁) (lam.colLen j₁ - 1) then
            bB 0 (lam.colLen j₁ - 1 - i) / bB 0 (lam.colLen j₁ - 1 - (i + 1))
          else 1) =
      bB 0 (lam.colLen j₁ - 1 - μ.colLen j₁) / bB 0 0 := by
    rw [Finset.prod_ite_mem,
      Finset.inter_eq_right.2 (fun x hx => by
        simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega),
      prod_Ico_div_succ (fun i => bB 0 (lam.colLen j₁ - 1 - i)) (fun _ => bB_ne_zero _ _)
        (by omega : μ.colLen j₁ ≤ lam.colLen j₁ - 1), Nat.sub_self]
  have hp0 : (∏ i ∈ Finset.range (lam.colLen j₀), cf μ S.rho₁ (i, j₀)) *
      (∏ i ∈ Finset.range (lam.colLen j₀), cf S.rho₁ lam (i, j₀)) =
      (∏ i ∈ Finset.range (lam.colLen j₀), cf μ lam (i, j₀)) *
      (bB (j₁ - j₀ - 1) (lam.colLen j₀ - lam.colLen j₁) /
        bB (j₁ - j₀ - 1) (μ.colLen j₀ - lam.colLen j₁)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl e0, Finset.prod_mul_distrib, p0]
  have hp1 : (∏ i ∈ Finset.range (lam.colLen j₁), cf μ S.rho₁ (i, j₁)) *
      (∏ i ∈ Finset.range (lam.colLen j₁), cf S.rho₁ lam (i, j₁)) =
      (∏ i ∈ Finset.range (lam.colLen j₁), cf μ lam (i, j₁)) *
      (bB 0 (lam.colLen j₁ - 1 - μ.colLen j₁) / bB 0 0) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl e1, Finset.prod_mul_distrib, p1]
  calc _ = ((∏ i ∈ Finset.range (lam.colLen j₀), cf μ S.rho₁ (i, j₀)) *
          (∏ i ∈ Finset.range (lam.colLen j₀), cf S.rho₁ lam (i, j₀))) *
        ((∏ i ∈ Finset.range (lam.colLen j₁), cf μ S.rho₁ (i, j₁)) *
          (∏ i ∈ Finset.range (lam.colLen j₁), cf S.rho₁ lam (i, j₁))) := by ring
    _ = _ := by rw [hp0, hp1]; ring

end Setup

/-! ### The rational function identity -/

theorem ne_zero_of_eq_lin {x : RatFunc ℚ} (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0)
    (hx : x = (a : RatFunc ℚ) + (b : RatFunc ℚ) * jackAlpha) : x ≠ 0 :=
  hx ▸ lin_ne_zero a b h

theorem div_mul_mul_eq {a b c : RatFunc ℚ} (hb : b ≠ 0) : a / b * (b * c) = a * c := by
  rw [← mul_assoc, div_mul_cancel₀ a hb]

/-- `F(d' + 1, e, p + 1, q + 1)` with the casts pushed. -/
theorem twoColF_eq (d' e p q : ℕ) :
    twoColF (d' + 1) e (p + 1) (q + 1) =
      jackAlpha * (p + 1) * (q + 1) * (jackAlpha * (d' + 1) + e) * (2 * jackAlpha + p + q) *
          (jackAlpha * (d' + 1) + e + p + q + 2) /
        ((jackAlpha + p) * (jackAlpha + q) * (jackAlpha + p + q + 1) * (jackAlpha * d' + e + 1) *
          (jackAlpha * (d' + 2) + e + p + q + 1)) := by
  unfold twoColF
  push_cast
  ring

theorem twoColF_den_ne_zero (d' e p q : ℕ) :
    (jackAlpha + p) * (jackAlpha + q) * (jackAlpha + p + q + 1) * (jackAlpha * d' + e + 1) *
      (jackAlpha * (d' + 2) + e + p + q + 1) ≠ 0 := by
  have t1 : jackAlpha + p ≠ 0 := ne_zero_of_eq_lin p 1 (by omega) (by push_cast; ring)
  have t2 : jackAlpha + q ≠ 0 := ne_zero_of_eq_lin q 1 (by omega) (by push_cast; ring)
  have t3 : jackAlpha + p + q + 1 ≠ 0 :=
    ne_zero_of_eq_lin (p + q + 1) 1 (by omega) (by push_cast; ring)
  have t4 : jackAlpha * d' + e + 1 ≠ 0 :=
    ne_zero_of_eq_lin (e + 1) d' (by omega) (by push_cast; ring)
  have t5 : jackAlpha * (d' + 2) + e + p + q + 1 ≠ 0 :=
    ne_zero_of_eq_lin (e + p + q + 1) (d' + 2) (by omega) (by push_cast; ring)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero t1 t2) t3) t4) t5

/-- `F(d, e, m₀, m₁) = R₀ + R₁ - c_k` with `d = d' + 1`, `m₀ = p + 1`, `m₁ = q + 1`,
`k = p + q`, where `R₀ = b(d, e + m₀ + m₁ - 1) b(0, m₀ - 1) / (b(d, e + m₀ - 1) b(0, 0))` and
`R₁ = b(d - 1, e + m₀) b(0, m₁ - 1) / (b(d - 1, e) b(0, 0))`. Since `1 / b(0, 0) = α`, these are
the two ratios `ψ'_{ρ_i/μ} ψ'_{λ/ρ_i} / ψ'_{λ/μ}` of the module docstring. -/
theorem alg_core (d' e p q : ℕ) :
    twoColF (d' + 1) e (p + 1) (q + 1) =
      bB (d' + 1) (e + p + q + 1) / bB (d' + 1) (e + p) * (bB 0 p / bB 0 0) +
        bB d' (e + p + 1) / bB d' e * (bB 0 q / bB 0 0) - cK (p + q) := by
  have hb1 : bB (d' + 1) (e + p + q + 1) =
      ((e : RatFunc ℚ) + p + q + 2 + (d' + 1) * jackAlpha) /
        ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) := by
    unfold bB; push_cast; ring
  have hb2 : bB (d' + 1) (e + p) = ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) /
      ((e : RatFunc ℚ) + p + (d' + 2) * jackAlpha) := by
    unfold bB; push_cast; ring
  have hb3 : bB 0 p = ((p : RatFunc ℚ) + 1) / ((p : RatFunc ℚ) + jackAlpha) := by
    unfold bB; push_cast; ring
  have hb4 : bB 0 0 = 1 / jackAlpha := by
    unfold bB; ring
  have hb5 : bB d' (e + p + 1) = ((e : RatFunc ℚ) + p + 2 + d' * jackAlpha) /
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) := by
    unfold bB; push_cast; ring
  have hb6 : bB d' e =
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) / ((e : RatFunc ℚ) + (d' + 1) * jackAlpha) := by
    unfold bB; ring
  have hb7 : bB 0 q = ((q : RatFunc ℚ) + 1) / ((q : RatFunc ℚ) + jackAlpha) := by
    unfold bB; push_cast; ring
  have hK : cK (p + q) =
      ((p : RatFunc ℚ) + q + 2) * jackAlpha / ((p : RatFunc ℚ) + q + 1 + jackAlpha) := by
    rw [cK_eq]; push_cast; ring
  have d1 : ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) ≠ 0 :=
    ne_zero_of_eq_lin (e + p + q + 1) (d' + 2) (by omega) (by push_cast; ring)
  have n2 : ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) ≠ 0 :=
    ne_zero_of_eq_lin (e + p + 1) (d' + 1) (by omega) (by push_cast; ring)
  have d3 : ((p : RatFunc ℚ) + jackAlpha) ≠ 0 :=
    ne_zero_of_eq_lin p 1 (by omega) (by push_cast; ring)
  have n6 : ((e : RatFunc ℚ) + 1 + d' * jackAlpha) ≠ 0 :=
    ne_zero_of_eq_lin (e + 1) d' (by omega) (by push_cast; ring)
  have d7 : ((q : RatFunc ℚ) + jackAlpha) ≠ 0 :=
    ne_zero_of_eq_lin q 1 (by omega) (by push_cast; ring)
  have dK : ((p : RatFunc ℚ) + q + 1 + jackAlpha) ≠ 0 :=
    ne_zero_of_eq_lin (p + q + 1) 1 (by omega) (by push_cast; ring)
  have hD : ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero d1 n2) d3) n6) d7) dK
  have hR0 : bB (d' + 1) (e + p + q + 1) / bB (d' + 1) (e + p) * (bB 0 p / bB 0 0) *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha)) =
      ((e : RatFunc ℚ) + p + q + 2 + (d' + 1) * jackAlpha) *
        ((e : RatFunc ℚ) + p + (d' + 2) * jackAlpha) * (((p : RatFunc ℚ) + 1) * jackAlpha) *
        (((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
          ((p : RatFunc ℚ) + q + 1 + jackAlpha)) := by
    rw [hb1, hb2, hb3, hb4, div_div_div_eq, div_div_div_eq, div_mul_div_comm]
    rw [show ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) =
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
        ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * (((p : RatFunc ℚ) + jackAlpha) * 1)) *
      (((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
        ((p : RatFunc ℚ) + q + 1 + jackAlpha)) by ring]
    rw [div_mul_mul_eq (mul_ne_zero (mul_ne_zero d1 n2) (mul_ne_zero d3 one_ne_zero))]
  have hR1 : bB d' (e + p + 1) / bB d' e * (bB 0 q / bB 0 0) *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha)) =
      ((e : RatFunc ℚ) + p + 2 + d' * jackAlpha) * ((e : RatFunc ℚ) + (d' + 1) * jackAlpha) *
        (((q : RatFunc ℚ) + 1) * jackAlpha) *
        (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
          ((p : RatFunc ℚ) + q + 1 + jackAlpha)) := by
    rw [hb5, hb6, hb7, hb4, div_div_div_eq, div_div_div_eq, div_mul_div_comm]
    rw [show ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) =
      (((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((e : RatFunc ℚ) + 1 + d' * jackAlpha) *
        (((q : RatFunc ℚ) + jackAlpha) * 1)) *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
        ((p : RatFunc ℚ) + q + 1 + jackAlpha)) by ring]
    rw [div_mul_mul_eq (mul_ne_zero (mul_ne_zero n2 n6) (mul_ne_zero d7 one_ne_zero))]
  have hRK : cK (p + q) *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha)) =
      ((p : RatFunc ℚ) + q + 2) * jackAlpha *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha)) := by
    rw [hK, show ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) =
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha)) by ring,
      div_mul_mul_eq dK]
  have hRF : twoColF (d' + 1) e (p + 1) (q + 1) *
      (((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha)) =
      jackAlpha * (p + 1) * (q + 1) * (jackAlpha * (d' + 1) + e) * (2 * jackAlpha + p + q) *
          (jackAlpha * (d' + 1) + e + p + q + 2) *
        ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) := by
    rw [twoColF_eq, show ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) =
      ((jackAlpha + p) * (jackAlpha + q) * (jackAlpha + p + q + 1) * (jackAlpha * d' + e + 1) *
          (jackAlpha * (d' + 2) + e + p + q + 1)) *
        ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) by ring,
      div_mul_mul_eq (twoColF_den_ne_zero d' e p q)]
  apply mul_right_cancel₀ hD
  generalize ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) *
      ((e : RatFunc ℚ) + p + 1 + (d' + 1) * jackAlpha) * ((p : RatFunc ℚ) + jackAlpha) *
      ((e : RatFunc ℚ) + 1 + d' * jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
      ((p : RatFunc ℚ) + q + 1 + jackAlpha) = D at hR0 hR1 hRK hRF ⊢
  rw [sub_mul, add_mul, hR0, hR1, hRK, hRF]
  ring

/-! ### Polynomiality -/

/-- The cell `(i, j)` (row `i`, column `j`) lies in `(2, 1^k)` if and only if `i ≤ k`, `j ≤ 1`,
and `i = 0` or `j = 0`. -/
theorem mem_hook21 (k i j : ℕ) : (i, j) ∈ hook21 k ↔ i < k + 1 ∧ j < 2 ∧ (i = 0 ∨ j = 0) := by
  show (i, j) ∈ (hook21 k).cells ↔ _
  simp [hook21, and_assoc]

theorem jackLower_hook21_zero (k : ℕ) :
    jackLower jackAlpha (hook21 k) (0, 0) = (k : RatFunc ℚ) + 1 + jackAlpha := by
  have hr : (hook21 k).rowLen 0 = 2 :=
    rowLen_eq_of_iff fun j => by rw [mem_hook21]; omega
  have hc : (hook21 k).colLen 0 = k + 1 :=
    colLen_eq_of_iff fun i => by rw [mem_hook21]; omega
  unfold jackLower YoungDiagram.arm YoungDiagram.leg
  simp only
  rw [hr, hc, show k + 1 - 0 - 1 = k by omega, show 2 - 0 - 1 = 1 by rfl]
  push_cast
  ring

theorem natPoly_of_eq {x y : RatFunc ℚ} (hy : NatPoly y) (h : y = x) : NatPoly x := h ▸ hy

theorem natPoly_assemble {Cμ Cν CU ψ F L Rν Xs RX Y₁ Y₂ Y₃ RY N : RatFunc ℚ}
    (h1 : Cμ * CU * ψ = Xs * RX * (Y₁ * (Y₂ * (Y₃ * RY))))
    (h2 : Cν = L * Rν) (h3 : F * (L * Xs * Y₁ * Y₂ * Y₃) = N)
    (hR1 : NatPoly Rν) (hR2 : NatPoly RX) (hR3 : NatPoly RY) (hN : NatPoly N) :
    NatPoly (Cμ * Cν * CU * (ψ * F)) := by
  have : Cμ * Cν * CU * (ψ * F) = Rν * RX * RY * N := by
    rw [← h3, h2]
    calc Cμ * (L * Rν) * CU * (ψ * F) = (Cμ * CU * ψ) * L * Rν * F := by ring
      _ = _ := by rw [h1]; ring
  rw [this]
  exact NatPoly.mul (NatPoly.mul (NatPoly.mul hR1 hR2) hR3) hN

end TwoColAux

/-- **The two-column case** (the case of staircase.tex, Lemma 3.5 (b)): for `λ/μ` a vertical
`(k+2)`-strip in the columns `j₀ < j₁`, `g^P_T = ψ'_{λ/μ} F(d, e, m₀, m₁)` (`twoColF`) with
`d = j₁ - j₀`, `e = μ'_{j₀} - λ'_{j₁}`, `m₀ = λ'_{j₀} - μ'_{j₀}` and `m₁ = λ'_{j₁} - μ'_{j₁}`. -/
theorem gP_twoCol (μ lam : YoungDiagram) (k : ℕ) (hv : lam ∈ vStrips μ (k + 2)) (j₀ j₁ : ℕ)
    (hj : j₀ < j₁) (hc : KTT.stripCols μ lam = {j₀, j₁}) :
    gP k μ lam = jackVPieriCoeff jackAlpha μ lam *
      twoColF (j₁ - j₀) (μ.colLen j₀ - lam.colLen j₁) (lam.colLen j₀ - μ.colLen j₀)
        (lam.colLen j₁ - μ.colLen j₁) := by
  have S := TwoColAux.setup_of hv hj hc
  have hv' := hv
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at hv'
  have hsz : lam.size = μ.size + (k + 2) := hv'.1
  have hcard := S.card_sdiff
  rw [Finset.card_sdiff_of_subset S.le] at hcard
  have hm₀ := S.m₀
  have hm₁ := S.m₁
  have hn := S.n₁_le
  have hl := S.lt
  have hk : k + 2 = (lam.colLen j₀ - μ.colLen j₀) + (lam.colLen j₁ - μ.colLen j₁) := by
    unfold YoungDiagram.size at hsz
    omega
  have h₀ := S.rho₀_mem hsz
  have h₁ := S.rho₁_mem hsz
  unfold gP
  rw [if_pos hv, Finset.sum_eq_add_of_mem S.rho₀ S.rho₁ h₀.1 h₁.1 S.rho₀_ne_rho₁, if_pos h₀.2,
    if_pos h₁.2, S.psi₀, S.psi₁]
  · obtain ⟨d', hd'⟩ : ∃ d', j₁ - j₀ = d' + 1 := ⟨j₁ - j₀ - 1, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, lam.colLen j₀ - μ.colLen j₀ = p + 1 :=
      ⟨lam.colLen j₀ - μ.colLen j₀ - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, lam.colLen j₁ - μ.colLen j₁ = q + 1 :=
      ⟨lam.colLen j₁ - μ.colLen j₁ - 1, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, μ.colLen j₀ - lam.colLen j₁ = e := ⟨_, rfl⟩
    have e1 : lam.colLen j₀ - 1 - μ.colLen j₁ = e + p + q + 1 := by omega
    have e2 : lam.colLen j₀ - 1 - lam.colLen j₁ = e + p := by omega
    have e3 : lam.colLen j₀ - 1 - μ.colLen j₀ = p := by omega
    have e4 : j₁ - j₀ - 1 = d' := by omega
    have e5 : lam.colLen j₀ - lam.colLen j₁ = e + p + 1 := by omega
    have e7 : lam.colLen j₁ - 1 - μ.colLen j₁ = q := by omega
    have hk' : k = p + q := by omega
    rw [e1, e2, e3, e4, e5, e7, hd', hp, hq, he, hk', TwoColAux.alg_core]
    ring
  · intro ρ hρ hne
    rw [if_neg]
    intro hl'
    simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at hρ hl'
    rcases S.rho_cases hρ.2.1 hl'.2.1 hl'.1 with h | h
    · exact hne.1 h
    · exact hne.2 h

/-- **Stanley's Conjecture 8.3 for the vertical strips in two columns**: `c_μ c_ν c'_λ g^P_T` is a
polynomial in `α` with coefficients in `ℕ`. -/
theorem natPoly_twoCol (μ lam : YoungDiagram) (k : ℕ) (hv : lam ∈ vStrips μ (k + 2))
    (hc : (KTT.stripCols μ lam).card = 2) :
    NatPoly (jackC jackAlpha μ * jackC jackAlpha (hook21 k) * jackCU jackAlpha lam * gP k μ lam) := by
  obtain ⟨x, y, hxy, hxy'⟩ := Finset.card_eq_two.1 hc
  suffices key : ∀ j₀ j₁, j₀ < j₁ → KTT.stripCols μ lam = {j₀, j₁} →
      NatPoly (jackC jackAlpha μ * jackC jackAlpha (hook21 k) * jackCU jackAlpha lam *
        gP k μ lam) by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact key x y h hxy'
    · exact key y x h (by rw [hxy', Finset.pair_comm])
  intro j₀ j₁ hj hc'
  have S := TwoColAux.setup_of hv hj hc'
  have hv' := hv
  simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at hv'
  have hsz : lam.size = μ.size + (k + 2) := hv'.1
  have hcard := S.card_sdiff
  rw [Finset.card_sdiff_of_subset S.le] at hcard
  have hm₀ := S.m₀
  have hm₁ := S.m₁
  have hn := S.n₁_le
  have hl := S.lt
  have hk : k + 2 = (lam.colLen j₀ - μ.colLen j₀) + (lam.colLen j₁ - μ.colLen j₁) := by
    unfold YoungDiagram.size at hsz
    omega
  obtain ⟨d', hd'⟩ : ∃ d', j₁ - j₀ = d' + 1 := ⟨j₁ - j₀ - 1, by omega⟩
  obtain ⟨p, hp⟩ : ∃ p, lam.colLen j₀ - μ.colLen j₀ = p + 1 :=
    ⟨lam.colLen j₀ - μ.colLen j₀ - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, lam.colLen j₁ - μ.colLen j₁ = q + 1 :=
    ⟨lam.colLen j₁ - μ.colLen j₁ - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, μ.colLen j₀ - lam.colLen j₁ = e := ⟨_, rfl⟩
  rw [gP_twoCol μ lam k hv j₀ j₁ hj hc', hd', he, hp, hq]
  -- the rows of the four cells
  obtain ⟨hμr₀, hlr₀⟩ := S.row₁ (i := lam.colLen j₁ - 1) (by omega) (by omega)
  obtain ⟨hμr₁, hlr₁⟩ := S.row₀ (i := μ.colLen j₀) le_rfl hm₀
  obtain ⟨hμr₂, hlr₂⟩ := S.row₁ (i := μ.colLen j₁) le_rfl hm₁
  have hs₀ : (lam.colLen j₁ - 1, j₀) ∈ μ.cells := mem_iff_lt_colLen.2 (by omega)
  have hc₁ : (μ.colLen j₀, j₀) ∈ lam.cells := mem_iff_lt_colLen.2 hm₀
  have hc₂ : (μ.colLen j₁, j₁) ∈ lam.cells.erase (μ.colLen j₀, j₀) :=
    Finset.mem_erase.2 ⟨by rw [Ne, Prod.mk.injEq]; omega, mem_iff_lt_colLen.2 hm₁⟩
  have hc₃ : (μ.colLen j₁, j₀) ∈ (lam.cells.erase (μ.colLen j₀, j₀)).erase (μ.colLen j₁, j₁) :=
    Finset.mem_erase.2 ⟨by rw [Ne, Prod.mk.injEq]; omega,
      Finset.mem_erase.2 ⟨by rw [Ne, Prod.mk.injEq]; omega, mem_iff_lt_colLen.2 (by omega)⟩⟩
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ (hook21 k).cells :=
    (TwoColAux.mem_hook21 k 0 0).2 ⟨by omega, by omega, Or.inl rfl⟩
  have hns₀ : (lam.colLen j₁ - 1, j₀) ∉ colNotRow μ lam := by
    rw [TwoColAux.mem_colNotRow S.le]
    omega
  have hnc₁ : (μ.colLen j₀, j₀) ∉ colNotRow μ lam := by
    rw [TwoColAux.mem_colNotRow S.le]
    omega
  have hnc₂ : (μ.colLen j₁, j₁) ∉ colNotRow μ lam := by
    rw [TwoColAux.mem_colNotRow S.le]
    omega
  have hnc₃ : (μ.colLen j₁, j₀) ∉ colNotRow μ lam := by
    rw [TwoColAux.mem_colNotRow S.le]
    omega
  -- the five hooks
  have hL : jackLower jackAlpha (hook21 k) (0, 0) = (p : RatFunc ℚ) + q + 1 + jackAlpha := by
    rw [TwoColAux.jackLower_hook21_zero, show k = p + q by omega]
    push_cast
    ring
  have hXs : jackLower jackAlpha μ (lam.colLen j₁ - 1, j₀) = (e : RatFunc ℚ) + 1 + d' * jackAlpha := by
    unfold jackLower YoungDiagram.arm YoungDiagram.leg
    simp only
    rw [hμr₀, show μ.colLen j₀ - (lam.colLen j₁ - 1) - 1 = e by omega,
      show j₁ - j₀ - 1 = d' by omega]
  have hY₁ : jackUpper jackAlpha lam (μ.colLen j₀, j₀) = (p : RatFunc ℚ) + jackAlpha := by
    unfold jackUpper YoungDiagram.arm YoungDiagram.leg
    simp only
    rw [hlr₁, show lam.colLen j₀ - μ.colLen j₀ - 1 = p by omega,
      show j₀ + 1 - j₀ - 1 = 0 by omega]
    push_cast
    ring
  have hY₂ : jackUpper jackAlpha lam (μ.colLen j₁, j₁) = (q : RatFunc ℚ) + jackAlpha := by
    unfold jackUpper YoungDiagram.arm YoungDiagram.leg
    simp only
    rw [hlr₂, show lam.colLen j₁ - μ.colLen j₁ - 1 = q by omega,
      show j₁ + 1 - j₁ - 1 = 0 by omega]
    push_cast
    ring
  have hY₃ : jackUpper jackAlpha lam (μ.colLen j₁, j₀) =
      (e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha := by
    unfold jackUpper YoungDiagram.arm YoungDiagram.leg
    simp only
    rw [hlr₂, show lam.colLen j₀ - μ.colLen j₁ - 1 = e + p + q + 1 by omega,
      show j₁ + 1 - j₀ - 1 = d' + 1 by omega]
    push_cast
    ring
  have hF : twoColF (d' + 1) e (p + 1) (q + 1) *
      (jackLower jackAlpha (hook21 k) (0, 0) * jackLower jackAlpha μ (lam.colLen j₁ - 1, j₀) *
        jackUpper jackAlpha lam (μ.colLen j₀, j₀) * jackUpper jackAlpha lam (μ.colLen j₁, j₁) *
        jackUpper jackAlpha lam (μ.colLen j₁, j₀)) =
      jackAlpha * (p + 1) * (q + 1) * (jackAlpha * (d' + 1) + e) * (2 * jackAlpha + p + q) *
        (jackAlpha * (d' + 1) + e + p + q + 2) := by
    rw [hL, hXs, hY₁, hY₂, hY₃, TwoColAux.twoColF_eq,
      show ((p : RatFunc ℚ) + q + 1 + jackAlpha) * ((e : RatFunc ℚ) + 1 + d' * jackAlpha) *
          ((p : RatFunc ℚ) + jackAlpha) * ((q : RatFunc ℚ) + jackAlpha) *
          ((e : RatFunc ℚ) + p + q + 1 + (d' + 2) * jackAlpha) =
        (jackAlpha + p) * (jackAlpha + q) * (jackAlpha + p + q + 1) * (jackAlpha * d' + e + 1) *
          (jackAlpha * (d' + 2) + e + p + q + 1) by ring,
      div_mul_cancel₀ _ (TwoColAux.twoColF_den_ne_zero d' e p q)]
  have hNum : NatPoly (jackAlpha * (p + 1) * (q + 1) * (jackAlpha * (d' + 1) + e) *
      (2 * jackAlpha + p + q) * (jackAlpha * (d' + 1) + e + p + q + 2)) := by
    refine NatPoly.mul (NatPoly.mul (NatPoly.mul (NatPoly.mul (NatPoly.mul NatPoly.alpha ?_) ?_)
      ?_) ?_) ?_
    · exact TwoColAux.natPoly_of_eq (NatPoly.natCast (p + 1)) (by push_cast; ring)
    · exact TwoColAux.natPoly_of_eq (NatPoly.natCast (q + 1)) (by push_cast; ring)
    · exact TwoColAux.natPoly_of_eq (NatPoly.linear (d' + 1) e) (by push_cast; ring)
    · exact TwoColAux.natPoly_of_eq (NatPoly.linear 2 (p + q)) (by push_cast; ring)
    · exact TwoColAux.natPoly_of_eq (NatPoly.linear (d' + 1) (e + p + q + 2)) (by push_cast; ring)
  have h1 : jackC jackAlpha μ * jackCU jackAlpha lam * jackVPieriCoeff jackAlpha μ lam =
      jackLower jackAlpha μ (lam.colLen j₁ - 1, j₀) *
        (∏ s ∈ μ.cells.erase (lam.colLen j₁ - 1, j₀),
          if s ∈ colNotRow μ lam then jackUpper jackAlpha μ s else jackLower jackAlpha μ s) *
      (jackUpper jackAlpha lam (μ.colLen j₀, j₀) *
        (jackUpper jackAlpha lam (μ.colLen j₁, j₁) *
          (jackUpper jackAlpha lam (μ.colLen j₁, j₀) *
            ∏ s ∈ ((lam.cells.erase (μ.colLen j₀, j₀)).erase (μ.colLen j₁, j₁)).erase
                (μ.colLen j₁, j₀),
              if s ∈ colNotRow μ lam then jackLower jackAlpha lam s
              else jackUpper jackAlpha lam s))) := by
    rw [jackC_mul_jackCU_mul_vPieri μ lam S.le, ← Finset.mul_prod_erase _ _ hs₀,
      ← Finset.mul_prod_erase _ _ hc₁, ← Finset.mul_prod_erase _ _ hc₂,
      ← Finset.mul_prod_erase _ _ hc₃, if_neg hns₀, if_neg hnc₁, if_neg hnc₂, if_neg hnc₃]
  have h2 : jackC jackAlpha (hook21 k) = jackLower jackAlpha (hook21 k) (0, 0) *
      ∏ c ∈ (hook21 k).cells.erase (0, 0), jackLower jackAlpha (hook21 k) c := by
    rw [jackC, Finset.mul_prod_erase _ _ h00]
  refine TwoColAux.natPoly_assemble h1 h2 hF ?_ ?_ ?_ hNum
  · exact NatPoly.prod _ _ fun c _ => NatPoly.jackLower _ _
  · refine NatPoly.prod _ _ fun s _ => ?_
    split_ifs
    · exact NatPoly.jackUpper _ _
    · exact NatPoly.jackLower _ _
  · refine NatPoly.prod _ _ fun s _ => ?_
    split_ifs
    · exact NatPoly.jackLower _ _
    · exact NatPoly.jackUpper _ _

end Hook21

end UnionCorr

end
