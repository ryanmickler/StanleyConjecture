import StanleyConj.Hook21Pieri
import StanleyConj.NatPoly
import StanleyConj.KTTDefs

/-!
# A horizontal domino and a vertical `k`-strip (`c_T = 1`) for `ν = (2, 1^k)`

Proves that `g^P_T`, the coefficient of `P_λ` in `P_μ P_{(2,1^k)}`, is a product of Jack hooks for
a triple `T = (μ, (2,1^k); λ)` of this form, and from it Stanley's Conjecture 8.3 for these triples
(`gP_domino`, `natPoly_domino`). Let `λ/μ` have `k + 2` boxes, two in row `r₀` (columns
`c₀ - 1` and `c₀`, with `c₀ = λ_{r₀} - 1`) and at most one in every other row. The only `ρ` of the
double Pieri rule is `λ - (r₀, c₀)`, and the correction term is `0`.

**Sources.** `wall_factorization_2.tex` (version of 7 December 2026), Lemma 2.34 (`lem:c1`). It is
ours and unpublished.

The value is a product of hooks. The proof of the lemma gives `ψ'_{ρ/μ} ψ'_{λ/ρ}` as
`Π_s b_λ(s) / b_μ(s)` over `C_{λ/μ} - R_{λ/μ}`, times one factor `b_λ(r, c₀) / b_μ(r, c₀ - 1)` for
every row `r < r₀` that meets `λ/μ`. (The lemma combines the factors of the rows of one component
`V` of the vertical strip by telescoping into `b_λ(τ_V, c₀) / b_μ(ϱ_V, c₀ - 1)`. Here the factors
are kept row by row, which gives a different Stanley diagram with the same value.) Hence
`c_μ c'_λ g^P_T = Π_{s ∈ μ} X(s) Π_{s ∈ λ} Y(s)`, with `X(s) = h^*_μ(s)` for `s` in
`dominoSwMu μ λ r₀` and `h_*^μ(s)` otherwise, and `Y(s) = h_*^λ(s)` for `s` in `dominoSwLam μ λ r₀`
and `h^*_λ(s)` otherwise.

Here `g^P_T = gP k μ λ` (`Hook21Pieri.lean`), `c'_λ = jackCU` is the product of the upper hooks,
`h^*` and `h_*` are the upper and lower hooks `jackUpper` and `jackLower` (`Jack.lean`), and
`b_λ(s) = jackBox`, `ψ'_{λ/μ} = jackVPieriCoeff` and `C_{λ/μ} - R_{λ/μ} = colNotRow μ λ`
(`JackPieri.lean`).
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr

namespace Hook21

/-- The boxes of `μ` in state `U`: those of `C_{λ/μ} - R_{λ/μ}`, and the boxes `(r, c₀ - 1)` with
`r < r₀` and row `r` meeting `λ/μ`. -/
def dominoSwMu (μ lam : YoungDiagram) (r₀ : ℕ) : Finset (ℕ × ℕ) :=
  colNotRow μ lam ∪ μ.cells.filter fun s => s.2 + 2 = lam.rowLen r₀ ∧ s.1 < r₀ ∧
    ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.1 = s.1

/-- The boxes of `λ` in state `L`: those of `C_{λ/μ} - R_{λ/μ}`, and the boxes `(r, c₀)` with
`r < r₀` and row `r` meeting `λ/μ`. -/
def dominoSwLam (μ lam : YoungDiagram) (r₀ : ℕ) : Finset (ℕ × ℕ) :=
  colNotRow μ lam ∪ lam.cells.filter fun s => s.2 + 1 = lam.rowLen r₀ ∧ s.1 < r₀ ∧
    ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.1 = s.1

/-! ### Lemmas for the proof of `gP_domino` -/

section DominoProof

private theorem dom_natCast_add_mul_X_ne_zero (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) ≠ 0 := by
  have e : ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) =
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

private theorem dom_upper_ne_zero (σ : YoungDiagram) (c : ℕ × ℕ) :
    jackUpper jackAlpha σ c ≠ 0 := by
  have h := dom_natCast_add_mul_X_ne_zero (σ.leg c) (σ.arm c + 1) (Or.inr (Nat.succ_ne_zero _))
  unfold jackUpper
  push_cast at h
  exact h

private theorem dom_lower_ne_zero (σ : YoungDiagram) (c : ℕ × ℕ) :
    jackLower jackAlpha σ c ≠ 0 := by
  have h := dom_natCast_add_mul_X_ne_zero (σ.leg c + 1) (σ.arm c) (Or.inl (Nat.succ_ne_zero _))
  unfold jackLower
  push_cast at h
  exact h

private theorem dom_jackBox_ne_zero (σ : YoungDiagram) (s : ℕ × ℕ) :
    jackBox jackAlpha σ s ≠ 0 := by
  unfold jackBox
  split_ifs
  · exact div_ne_zero (dom_lower_ne_zero _ _) (dom_upper_ne_zero _ _)
  · exact one_ne_zero

private theorem dom_jackBox_congr {σ τ : YoungDiagram} {s t : ℕ × ℕ} (hs : s ∈ σ) (ht : t ∈ τ)
    (ha : σ.arm s = τ.arm t) (hl : σ.leg s = τ.leg t) :
    jackBox jackAlpha σ s = jackBox jackAlpha τ t := by
  simp only [jackBox, mem_cells, hs, ht, if_true, jackLower, jackUpper, ha, hl]

private theorem dom_rowLen_eq {σ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ σ ↔ j < n) :
    σ.rowLen i = n := by
  rcases lt_trichotomy (σ.rowLen i) n with hlt | heq | hgt
  · exact absurd (mem_iff_lt_rowLen.1 ((h _).2 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).1 (mem_iff_lt_rowLen.2 hgt)) (lt_irrefl _)

private theorem dom_colLen_eq {σ : YoungDiagram} {j n : ℕ} (h : ∀ i, (i, j) ∈ σ ↔ i < n) :
    σ.colLen j = n := by
  rcases lt_trichotomy (σ.colLen j) n with hlt | heq | hgt
  · exact absurd (mem_iff_lt_colLen.1 ((h _).2 hlt)) (lt_irrefl _)
  · exact heq
  · exact absurd ((h _).1 (mem_iff_lt_colLen.2 hgt)) (lt_irrefl _)

private theorem dom_rowLen_le {σ τ : YoungDiagram} (h : σ ≤ τ) (i : ℕ) :
    σ.rowLen i ≤ τ.rowLen i := by
  by_contra hc
  push_neg at hc
  exact lt_irrefl _ (mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 hc)))

/-- A row `i` meets `τ/σ` iff `σ_i < τ_i`. -/
private theorem dom_rowMeet {σ τ : YoungDiagram} (i : ℕ) :
    (∃ c ∈ τ.cells, c ∉ σ.cells ∧ c.1 = i) ↔ σ.rowLen i < τ.rowLen i := by
  constructor
  · rintro ⟨⟨a, b⟩, hc, hn, rfl⟩
    simp only [mem_cells, mem_iff_lt_rowLen] at hc hn
    show σ.rowLen a < τ.rowLen a
    omega
  · intro h
    exact ⟨(i, σ.rowLen i), mem_iff_lt_rowLen.2 h,
      fun h' => lt_irrefl _ (mem_iff_lt_rowLen.1 h'), rfl⟩

/-- A column `j` meets `τ/σ` iff `σ'_j < τ'_j`. -/
private theorem dom_colMeet {σ τ : YoungDiagram} (j : ℕ) :
    (∃ c ∈ τ.cells, c ∉ σ.cells ∧ c.2 = j) ↔ σ.colLen j < τ.colLen j := by
  constructor
  · rintro ⟨⟨a, b⟩, hc, hn, rfl⟩
    simp only [mem_cells, mem_iff_lt_colLen] at hc hn
    show σ.colLen b < τ.colLen b
    omega
  · intro h
    exact ⟨(σ.colLen j, j), mem_iff_lt_colLen.2 h,
      fun h' => lt_irrefl _ (mem_iff_lt_colLen.1 h'), rfl⟩

private theorem dom_mem_colNotRow {σ τ : YoungDiagram} {s : ℕ × ℕ} :
    s ∈ colNotRow σ τ ↔
      s ∈ τ ∧ σ.colLen s.2 < τ.colLen s.2 ∧ ¬ σ.rowLen s.1 < τ.rowLen s.1 := by
  rw [colNotRow, Finset.mem_filter, dom_rowMeet, dom_colMeet, mem_cells]

/-- The second part of `dominoSwMu`. -/
private def domA (μ lam : YoungDiagram) (r₀ : ℕ) : Finset (ℕ × ℕ) :=
  μ.cells.filter fun s => s.2 + 2 = lam.rowLen r₀ ∧ s.1 < r₀ ∧
    ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.1 = s.1

/-- The second part of `dominoSwLam`. -/
private def domB (μ lam : YoungDiagram) (r₀ : ℕ) : Finset (ℕ × ℕ) :=
  lam.cells.filter fun s => s.2 + 1 = lam.rowLen r₀ ∧ s.1 < r₀ ∧
    ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.1 = s.1

private theorem dominoSwMu_eq (μ lam : YoungDiagram) (r₀ : ℕ) :
    dominoSwMu μ lam r₀ = colNotRow μ lam ∪ domA μ lam r₀ := rfl

private theorem dominoSwLam_eq (μ lam : YoungDiagram) (r₀ : ℕ) :
    dominoSwLam μ lam r₀ = colNotRow μ lam ∪ domB μ lam r₀ := rfl

private theorem mem_domA {μ lam : YoungDiagram} {r₀ : ℕ} {s : ℕ × ℕ} :
    s ∈ domA μ lam r₀ ↔
      s ∈ μ ∧ s.2 + 2 = lam.rowLen r₀ ∧ s.1 < r₀ ∧ μ.rowLen s.1 < lam.rowLen s.1 := by
  rw [domA, Finset.mem_filter, dom_rowMeet, mem_cells]

private theorem mem_domB {μ lam : YoungDiagram} {r₀ : ℕ} {s : ℕ × ℕ} :
    s ∈ domB μ lam r₀ ↔
      s ∈ lam ∧ s.2 + 1 = lam.rowLen r₀ ∧ s.1 < r₀ ∧ μ.rowLen s.1 < lam.rowLen s.1 := by
  rw [domB, Finset.mem_filter, dom_rowMeet, mem_cells]

/-- `c_μ` times the switches of `μ`. -/
private theorem dom_prod_mu (μ : YoungDiagram) (A : Finset (ℕ × ℕ)) :
    (∏ s ∈ μ.cells, if s ∈ A then jackUpper jackAlpha μ s else jackLower jackAlpha μ s) =
      jackC jackAlpha μ * ∏ s ∈ μ.cells, if s ∈ A then (jackBox jackAlpha μ s)⁻¹ else 1 := by
  rw [jackC, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  have hL := dom_lower_ne_zero μ s
  split_ifs with h
  · rw [jackBox, if_pos hs, inv_div]
    field_simp
  · rw [mul_one]

/-- `c'_λ` times the switches of `λ`. -/
private theorem dom_prod_lam (lam : YoungDiagram) (B : Finset (ℕ × ℕ)) :
    (∏ s ∈ lam.cells, if s ∈ B then jackLower jackAlpha lam s else jackUpper jackAlpha lam s) =
      jackCU jackAlpha lam * ∏ s ∈ lam.cells, if s ∈ B then jackBox jackAlpha lam s else 1 := by
  rw [jackCU, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  have hU := dom_upper_ne_zero lam s
  split_ifs with h
  · rw [jackBox, if_pos hs]
    field_simp
  · rw [mul_one]

/-- `λ` with a corner `x` removed. -/
private def domErase (lam : YoungDiagram) (x : ℕ × ℕ) (hx : ∀ a ∈ lam, x ≤ a → a = x) :
    YoungDiagram where
  cells := lam.cells.erase x
  isLowerSet := by
    intro a b hba ha
    rw [Finset.coe_erase] at ha ⊢
    refine ⟨lam.isLowerSet hba ha.1, ?_⟩
    intro hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact ha.2 (hx a ha.1 hba)

private theorem mem_domErase {lam : YoungDiagram} {x : ℕ × ℕ} {hx : ∀ a ∈ lam, x ≤ a → a = x}
    {c : ℕ × ℕ} : c ∈ domErase lam x hx ↔ c ∈ lam ∧ c ≠ x := by
  show c ∈ lam.cells.erase x ↔ _
  rw [Finset.mem_erase, and_comm, mem_cells]

/-- **The row-by-row form of (eq:c1)**, after dividing by `c_μ c'_λ`. -/
private theorem dom_core (μ lam ρ : YoungDiagram) (r₀ m : ℕ) (hle : μ ≤ lam)
    (hm : μ.rowLen r₀ = m) (hr₀ : lam.rowLen r₀ = m + 2)
    (hLM : ∀ i, i ≠ r₀ → lam.rowLen i ≤ μ.rowLen i + 1)
    (hρ : ∀ c, c ∈ ρ ↔ c ∈ lam ∧ c ≠ (r₀, m + 1)) :
    jackVPieriCoeff jackAlpha μ ρ * jackVPieriCoeff jackAlpha ρ lam =
      (∏ s ∈ μ.cells, if s ∈ dominoSwMu μ lam r₀ then (jackBox jackAlpha μ s)⁻¹ else 1) *
        ∏ s ∈ lam.cells, if s ∈ dominoSwLam μ lam r₀ then jackBox jackAlpha lam s else 1 := by
  have hML : ∀ i, μ.rowLen i ≤ lam.rowLen i := dom_rowLen_le hle
  have hcorner : ∀ i, r₀ < i → lam.rowLen i ≤ m + 1 := fun i hi => by
    have h1 := hLM i (Nat.ne_of_gt hi)
    have h2 := μ.rowLen_anti r₀ i hi.le
    omega
  have hρr0 : ρ.rowLen r₀ = m + 1 := by
    apply dom_rowLen_eq
    intro j
    rw [hρ, mem_iff_lt_rowLen, hr₀, Ne, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨rfl, by omega⟩
    · intro h
      exact ⟨by omega, fun h' => by omega⟩
  have hρri : ∀ i, i ≠ r₀ → ρ.rowLen i = lam.rowLen i := fun i hi => by
    apply dom_rowLen_eq
    intro j
    rw [hρ, mem_iff_lt_rowLen, Ne, Prod.mk.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hi h'.1⟩⟩
  have hρcol : ∀ j, j ≠ m + 1 → ρ.colLen j = lam.colLen j := fun j hj => by
    apply dom_colLen_eq
    intro i
    rw [hρ, mem_iff_lt_colLen, Ne, Prod.mk.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hj h'.2⟩⟩
  have hρc0 : ρ.colLen (m + 1) = r₀ := by
    apply dom_colLen_eq
    intro i
    rw [hρ, mem_iff_lt_rowLen, Ne, Prod.mk.injEq]
    rcases lt_trichotomy i r₀ with h | h | h
    · have := lam.rowLen_anti i r₀ h.le
      exact ⟨fun _ => h, fun _ => ⟨by omega, fun h' => by omega⟩⟩
    · exact ⟨fun h' => absurd ⟨h, rfl⟩ h'.2, fun h' => by omega⟩
    · have := hcorner i h
      exact ⟨fun h' => by omega, fun h' => by omega⟩
  have hLc0 : lam.colLen (m + 1) = r₀ + 1 := by
    apply dom_colLen_eq
    intro i
    rw [mem_iff_lt_rowLen]
    rcases lt_or_ge r₀ i with h | h
    · have := hcorner i h
      constructor <;> intro <;> omega
    · have := lam.rowLen_anti i r₀ h
      constructor <;> intro <;> omega
  have hMc : μ.colLen m = r₀ := by
    apply dom_colLen_eq
    intro i
    rw [mem_iff_lt_rowLen]
    rcases lt_or_ge i r₀ with h | h
    · have h1 := lam.rowLen_anti i r₀ h.le
      have h2 := hLM i (Nat.ne_of_lt h)
      constructor <;> intro <;> omega
    · have := μ.rowLen_anti r₀ i h
      constructor <;> intro <;> omega
  have hMc0 : μ.colLen (m + 1) ≤ r₀ := by
    by_contra h
    push_neg at h
    have := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)
    omega
  have hCμ : colNotRow μ lam ⊆ μ.cells := fun s hs => by
    obtain ⟨hs1, -, hs3⟩ := dom_mem_colNotRow.1 hs
    obtain ⟨i, j⟩ := s
    rw [mem_iff_lt_rowLen] at hs1
    rw [mem_cells, mem_iff_lt_rowLen]
    dsimp only at hs3
    omega
  have hCl : colNotRow μ lam ⊆ lam.cells := Finset.filter_subset _ _
  have hAμ : domA μ lam r₀ ⊆ μ.cells := Finset.filter_subset _ _
  have hBl : domB μ lam r₀ ⊆ lam.cells := Finset.filter_subset _ _
  have hdA : Disjoint (colNotRow μ lam) (domA μ lam r₀) := Finset.disjoint_left.2 fun _ h1 h2 =>
    (dom_mem_colNotRow.1 h1).2.2 (mem_domA.1 h2).2.2.2
  have hdB : Disjoint (colNotRow μ lam) (domB μ lam r₀) := Finset.disjoint_left.2 fun _ h1 h2 =>
    (dom_mem_colNotRow.1 h1).2.2 (mem_domB.1 h2).2.2.2
  have hshift : (∏ s ∈ domA μ lam r₀, (jackBox jackAlpha μ s)⁻¹) =
      ∏ s ∈ domB μ lam r₀, (jackBox jackAlpha μ (s.1, s.2 - 1))⁻¹ := by
    refine Finset.prod_nbij' (fun s => (s.1, s.2 + 1)) (fun s => (s.1, s.2 - 1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ h
      obtain ⟨-, h2, h3, h4⟩ := mem_domA.1 h
      dsimp only at h2 h3 h4
      have := lam.rowLen_anti i r₀ h3.le
      exact mem_domB.2 ⟨mem_iff_lt_rowLen.2 (show j + 1 < lam.rowLen i by omega),
        show j + 1 + 1 = lam.rowLen r₀ by omega, h3, h4⟩
    · rintro ⟨i, j⟩ h
      obtain ⟨-, h2, h3, h4⟩ := mem_domB.1 h
      dsimp only at h2 h3 h4
      have := lam.rowLen_anti i r₀ h3.le
      have := hLM i (Nat.ne_of_lt h3)
      exact mem_domA.2 ⟨mem_iff_lt_rowLen.2 (show j - 1 < μ.rowLen i by omega),
        show j - 1 + 2 = lam.rowLen r₀ by omega, h3, h4⟩
    · rintro ⟨i, j⟩ _
      simp
    · rintro ⟨i, j⟩ h
      have h2 := (mem_domB.1 h).2.1
      dsimp only at h2 ⊢
      congr 1
      omega
    · rintro ⟨i, j⟩ _
      simp
  have e1 : jackVPieriCoeff jackAlpha μ ρ = ∏ s ∈ lam.cells,
      if s ∈ colNotRow μ ρ then jackBox jackAlpha ρ s / jackBox jackAlpha μ s else 1 := by
    rw [jackVPieriCoeff, Finset.prod_ite_mem, Finset.inter_eq_right.2]
    intro s hs
    exact ((hρ s).1 (dom_mem_colNotRow.1 hs).1).1
  have e2 : jackVPieriCoeff jackAlpha ρ lam = ∏ s ∈ lam.cells,
      if s ∈ colNotRow ρ lam then jackBox jackAlpha lam s / jackBox jackAlpha ρ s else 1 := by
    rw [jackVPieriCoeff, Finset.prod_ite_mem,
      Finset.inter_eq_right.2 fun s hs => (dom_mem_colNotRow.1 hs).1]
  have hpt : ∀ s ∈ lam.cells,
      (if s ∈ colNotRow μ ρ then jackBox jackAlpha ρ s / jackBox jackAlpha μ s else 1) *
        (if s ∈ colNotRow ρ lam then jackBox jackAlpha lam s / jackBox jackAlpha ρ s else 1) =
      (if s ∈ colNotRow μ lam then jackBox jackAlpha lam s * (jackBox jackAlpha μ s)⁻¹ else 1) *
        (if s ∈ domB μ lam r₀ then
          jackBox jackAlpha lam s * (jackBox jackAlpha μ (s.1, s.2 - 1))⁻¹ else 1) := by
    rintro ⟨i, j⟩ hs
    have hsL : j < lam.rowLen i := mem_iff_lt_rowLen.1 hs
    by_cases hj : j = m + 1
    · subst hj
      by_cases hi : i = r₀
      · rw [hi]
        have h1 : (r₀, m + 1) ∉ colNotRow μ ρ := fun h =>
          ((hρ _).1 (dom_mem_colNotRow.1 h).1).2 rfl
        have h2 : (r₀, m + 1) ∉ colNotRow ρ lam := fun h =>
          (dom_mem_colNotRow.1 h).2.2 (show ρ.rowLen r₀ < lam.rowLen r₀ by omega)
        have h3 : (r₀, m + 1) ∉ colNotRow μ lam := fun h =>
          (dom_mem_colNotRow.1 h).2.2 (show μ.rowLen r₀ < lam.rowLen r₀ by omega)
        have h4 : (r₀, m + 1) ∉ domB μ lam r₀ := fun h =>
          (lt_irrefl r₀) (mem_domB.1 h).2.2.1
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      · have hir : i < r₀ := by
          rcases lt_trichotomy i r₀ with h | h | h
          · exact h
          · exact absurd h hi
          · have := hcorner i h
            omega
        have hiρ : (i, m + 1) ∈ ρ := (hρ _).2 ⟨hs, fun h => hi (Prod.mk.inj h).1⟩
        have h2 : (i, m + 1) ∈ colNotRow ρ lam := dom_mem_colNotRow.2
          ⟨hs, show ρ.colLen (m + 1) < lam.colLen (m + 1) by omega,
            show ¬ ρ.rowLen i < lam.rowLen i by rw [hρri i hi]; exact lt_irrefl _⟩
        rw [if_pos h2]
        by_cases hmeet : μ.rowLen i < lam.rowLen i
        · have h1 : (i, m + 1) ∉ colNotRow μ ρ := fun h =>
            (dom_mem_colNotRow.1 h).2.2 (show μ.rowLen i < ρ.rowLen i by rw [hρri i hi]; exact hmeet)
          have h3 : (i, m + 1) ∉ colNotRow μ lam := fun h => (dom_mem_colNotRow.1 h).2.2 hmeet
          have h4 : (i, m + 1) ∈ domB μ lam r₀ :=
            mem_domB.2 ⟨hs, show m + 1 + 1 = lam.rowLen r₀ by omega, hir, hmeet⟩
          have hbox : jackBox jackAlpha ρ (i, m + 1) = jackBox jackAlpha μ (i, m) := by
            have h5 := lam.rowLen_anti i r₀ hir.le
            have h6 := hLM i hi
            apply dom_jackBox_congr hiρ (mem_iff_lt_rowLen.2 (by omega))
            · simp only [arm]
              rw [hρri i hi]
              omega
            · simp only [leg]
              rw [hρc0, hMc]
          rw [if_neg h1, if_neg h3, if_pos h4, one_mul, one_mul, div_eq_mul_inv, hbox]
          rfl
        · have hMi : μ.rowLen i = lam.rowLen i := le_antisymm (hML i) (not_lt.1 hmeet)
          have h3 : (i, m + 1) ∈ colNotRow μ lam := dom_mem_colNotRow.2
            ⟨hs, show μ.colLen (m + 1) < lam.colLen (m + 1) by omega, hmeet⟩
          have h4 : (i, m + 1) ∉ domB μ lam r₀ := fun h => hmeet (mem_domB.1 h).2.2.2
          rw [if_pos h3, if_neg h4, mul_one]
          by_cases hcm : μ.colLen (m + 1) < ρ.colLen (m + 1)
          · have h1 : (i, m + 1) ∈ colNotRow μ ρ := dom_mem_colNotRow.2
              ⟨hiρ, hcm, show ¬ μ.rowLen i < ρ.rowLen i by rw [hρri i hi]; exact hmeet⟩
            rw [if_pos h1]
            have n1 := dom_jackBox_ne_zero ρ (i, m + 1)
            have n2 := dom_jackBox_ne_zero μ (i, m + 1)
            field_simp
          · have h1 : (i, m + 1) ∉ colNotRow μ ρ := fun h => hcm (dom_mem_colNotRow.1 h).2.1
            have hbox : jackBox jackAlpha ρ (i, m + 1) = jackBox jackAlpha μ (i, m + 1) := by
              apply dom_jackBox_congr hiρ (mem_iff_lt_rowLen.2 (by omega))
              · simp only [arm]
                rw [hρri i hi, hMi]
              · simp only [leg]
                rw [hρc0]
                omega
            rw [if_neg h1, one_mul, div_eq_mul_inv, hbox]
    · have h2 : (i, j) ∉ colNotRow ρ lam := fun h => by
        have h' := (dom_mem_colNotRow.1 h).2.1
        dsimp only at h'
        rw [hρcol j hj] at h'
        exact lt_irrefl _ h'
      have h4 : (i, j) ∉ domB μ lam r₀ := fun h => by
        have h' := (mem_domB.1 h).2.1
        dsimp only at h'
        omega
      rw [if_neg h2, if_neg h4, mul_one, mul_one]
      by_cases hi : i = r₀
      · rw [hi]
        have h1 : (r₀, j) ∉ colNotRow μ ρ := fun h =>
          (dom_mem_colNotRow.1 h).2.2 (show μ.rowLen r₀ < ρ.rowLen r₀ by omega)
        have h3 : (r₀, j) ∉ colNotRow μ lam := fun h =>
          (dom_mem_colNotRow.1 h).2.2 (show μ.rowLen r₀ < lam.rowLen r₀ by omega)
        rw [if_neg h1, if_neg h3]
      · have hiρ : (i, j) ∈ ρ := (hρ _).2 ⟨hs, fun h => hj (Prod.mk.inj h).2⟩
        have hiff : (i, j) ∈ colNotRow μ ρ ↔ (i, j) ∈ colNotRow μ lam := by
          rw [dom_mem_colNotRow, dom_mem_colNotRow]
          dsimp only
          rw [hρcol j hj, hρri i hi]
          exact ⟨fun h => ⟨hs, h.2⟩, fun h => ⟨hiρ, h.2⟩⟩
        have hjb : jackBox jackAlpha ρ (i, j) = jackBox jackAlpha lam (i, j) :=
          dom_jackBox_congr hiρ hs (by simp only [arm]; rw [hρri i hi])
            (by simp only [leg]; rw [hρcol j hj])
        by_cases h3 : (i, j) ∈ colNotRow μ lam
        · rw [if_pos (hiff.2 h3), if_pos h3, hjb, div_eq_mul_inv]
        · rw [if_neg (mt hiff.1 h3), if_neg h3]
  rw [e1, e2, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hpt, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_mem]
  rw [Finset.inter_eq_right.2 hCl, Finset.inter_eq_right.2 hBl, dominoSwMu_eq, dominoSwLam_eq,
    Finset.inter_eq_right.2 (Finset.union_subset hCμ hAμ),
    Finset.inter_eq_right.2 (Finset.union_subset hCl hBl),
    Finset.prod_union hdA, Finset.prod_union hdB, hshift,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring

/-- The double Pieri sum at the domino reduces to the one `ρ = λ - (r₀, c₀)`. -/
private theorem dom_gP (μ lam : YoungDiagram) (k r₀ m : ℕ) (hle : μ ≤ lam)
    (hs : lam.size = μ.size + (k + 2)) (hm : μ.rowLen r₀ = m) (hr₀ : lam.rowLen r₀ = m + 2)
    (hLM : ∀ i, i ≠ r₀ → lam.rowLen i ≤ μ.rowLen i + 1) :
    ∃ ρ : YoungDiagram, (∀ c, c ∈ ρ ↔ c ∈ lam ∧ c ≠ (r₀, m + 1)) ∧
      gP k μ lam = jackVPieriCoeff jackAlpha μ ρ * jackVPieriCoeff jackAlpha ρ lam := by
  have hcorner : ∀ i, r₀ < i → lam.rowLen i ≤ m + 1 := fun i hi => by
    have h1 := hLM i (Nat.ne_of_gt hi)
    have h2 := μ.rowLen_anti r₀ i hi.le
    omega
  have hxl : (r₀, m + 1) ∈ lam := mem_iff_lt_rowLen.2 (by omega)
  have hxμ : (r₀, m + 1) ∉ μ := fun h => by
    have := mem_iff_lt_rowLen.1 h
    omega
  have hx : ∀ a ∈ lam, (r₀, m + 1) ≤ a → a = (r₀, m + 1) := by
    rintro ⟨a, b⟩ ha ⟨h1, h2⟩
    rw [mem_iff_lt_rowLen] at ha
    dsimp only at h1 h2
    rcases h1.lt_or_eq with h | h
    · have := hcorner a h
      omega
    · rw [← h] at ha ⊢
      exact Prod.ext rfl (show b = m + 1 by omega)
  obtain ⟨ρ, hρ, hρsize⟩ : ∃ ρ : YoungDiagram, (∀ c, c ∈ ρ ↔ c ∈ lam ∧ c ≠ (r₀, m + 1)) ∧
      ρ.size + 1 = lam.size :=
    ⟨domErase lam (r₀, m + 1) hx, fun c => mem_domErase,
      Finset.card_erase_add_one hxl⟩
  refine ⟨ρ, hρ, ?_⟩
  have hρr0 : ρ.rowLen r₀ = m + 1 := by
    apply dom_rowLen_eq
    intro j
    rw [hρ, mem_iff_lt_rowLen, hr₀, Ne, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h2 ⟨rfl, by omega⟩
    · intro h
      exact ⟨by omega, fun h' => by omega⟩
  have hρri : ∀ i, i ≠ r₀ → ρ.rowLen i = lam.rowLen i := fun i hi => by
    apply dom_rowLen_eq
    intro j
    rw [hρ, mem_iff_lt_rowLen, Ne, Prod.mk.injEq]
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hi h'.1⟩⟩
  have hμρ : μ ≤ ρ := fun c hc => (hρ c).2 ⟨hle hc, fun h => hxμ (h ▸ hc)⟩
  have hρl : ρ ≤ lam := fun c hc => ((hρ c).1 hc).1
  have hmem : ρ ∈ vStrips μ (k + 1) := by
    simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]
    refine ⟨by omega, hμρ, fun i => ?_⟩
    by_cases hi : i = r₀
    · rw [hi, hρr0, hm]
    · rw [hρri i hi]
      exact hLM i hi
  have hlam : lam ∈ vStrips ρ 1 := by
    simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]
    refine ⟨by omega, hρl, fun i => ?_⟩
    by_cases hi : i = r₀
    · rw [hi, hρr0, hr₀]
    · rw [hρri i hi]
      omega
  have huniq : ∀ ρ' ∈ vStrips μ (k + 1), ρ' ≠ ρ → lam ∉ vStrips ρ' 1 := by
    intro ρ' h1 hne h2
    simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at h1 h2
    obtain ⟨hs1, -, hr1⟩ := h1
    obtain ⟨hs2, hle2, -⟩ := h2
    apply hne
    have hx' : (r₀, m + 1) ∉ ρ' := fun h => by
      have := mem_iff_lt_rowLen.1 h
      have := hr1 r₀
      omega
    have hsub : ρ'.cells ⊆ ρ.cells := fun c hc =>
      (hρ c).2 ⟨hle2 hc, fun h => hx' (h ▸ hc)⟩
    exact YoungDiagram.ext
      (Finset.eq_of_subset_of_card_le hsub (show ρ.size ≤ ρ'.size by omega))
  have hnot : lam ∉ vStrips μ (k + 2) := by
    intro h
    simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf] at h
    have := h.2.2 r₀
    omega
  unfold gP
  rw [if_neg hnot, sub_zero,
    Finset.sum_eq_single_of_mem ρ hmem (fun b hb hne => if_neg (huniq b hb hne)), if_pos hlam]

end DominoProof

/-- **The domino case** (`wall_factorization_2.tex`, Lemma 2.34 (`lem:c1`), with the switches kept
row by row). Let `μ ⊆ λ` with `|λ| = |μ| + k + 2`, such that row `r₀` of `λ/μ` has two boxes
and every other row at most one (`KTT.OneDoubleRow`). Then
`c_μ c'_λ g^P_T = Π_{s ∈ μ} X(s) Π_{s ∈ λ} Y(s)`, with `X`, `Y` as in the module docstring. -/
theorem gP_domino (μ lam : YoungDiagram) (k : ℕ) (hd : KTT.OneDoubleRow μ lam)
    (hs : lam.size = μ.size + (k + 2)) (r₀ : ℕ) (hr₀ : lam.rowLen r₀ = μ.rowLen r₀ + 2) :
    jackC jackAlpha μ * jackCU jackAlpha lam * gP k μ lam =
      (∏ s ∈ μ.cells, if s ∈ dominoSwMu μ lam r₀ then jackUpper jackAlpha μ s
        else jackLower jackAlpha μ s) *
      ∏ s ∈ lam.cells, if s ∈ dominoSwLam μ lam r₀ then jackLower jackAlpha lam s
        else jackUpper jackAlpha lam s := by
  obtain ⟨hle, r, hr, hr'⟩ := hd
  have hLM : ∀ i, i ≠ r₀ → lam.rowLen i ≤ μ.rowLen i + 1 := by
    have hrr : r = r₀ := by
      by_contra h
      have := hr' r₀ (Ne.symm h)
      omega
    subst hrr
    exact hr'
  obtain ⟨ρ, hρ, hg⟩ := dom_gP μ lam k r₀ (μ.rowLen r₀) hle hs rfl hr₀ hLM
  rw [hg, dom_prod_mu, dom_prod_lam, dom_core μ lam ρ r₀ (μ.rowLen r₀) hle rfl hr₀ hLM hρ]
  ring

/-- **Stanley's Conjecture 8.3 for a horizontal domino and a vertical `k`-strip**: for `μ ⊆ λ` with
`|λ| = |μ| + k + 2`, one row of `λ/μ` with two boxes and every other row with at most one
(`KTT.OneDoubleRow`), and `ν = (2, 1^k)`, `c_μ c_ν c'_λ g^P_T` is a polynomial in `α` with
coefficients in `ℕ`. -/
theorem natPoly_domino (μ lam : YoungDiagram) (k : ℕ) (hd : KTT.OneDoubleRow μ lam)
    (hs : lam.size = μ.size + (k + 2)) :
    NatPoly (jackC jackAlpha μ * jackC jackAlpha (hook21 k) * jackCU jackAlpha lam * gP k μ lam) := by
  obtain ⟨hle, r₀, hr₀, hoth⟩ := hd
  have e : jackC jackAlpha μ * jackC jackAlpha (hook21 k) * jackCU jackAlpha lam * gP k μ lam =
      jackC jackAlpha (hook21 k) * (jackC jackAlpha μ * jackCU jackAlpha lam * gP k μ lam) := by
    ring
  rw [e, gP_domino μ lam k ⟨hle, r₀, hr₀, hoth⟩ hs r₀ hr₀]
  refine NatPoly.mul (NatPoly.jackC _)
    (NatPoly.mul (NatPoly.prod _ _ fun s _ => ?_) (NatPoly.prod _ _ fun s _ => ?_))
  · split_ifs
    · exact NatPoly.jackUpper _ _
    · exact NatPoly.jackLower _ _
  · split_ifs
    · exact NatPoly.jackLower _ _
    · exact NatPoly.jackUpper _ _

end Hook21

end UnionCorr

end
