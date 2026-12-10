import StanleyConj.WindowDLemmaP

/-!
# Steps E1, E2 and E2ᵗ of §65.6

Three operations on a pair `T = (μ, λ)`, `μ ≤ λ`, with skew diagram `S = λ/μ` change `E(T)` and
`F(T)` by the same factor, so that `E(T) F(T)` is unchanged. The quotients `E`, `F`, `κ` and the
degree `d` are those of `WindowDBasic.lean` and `WindowDDefs.lean`.

* **E1** (`e1_E`, `e1_F`): for a box `b = (r, w)` with `λ_r = μ_r = w` that can be added to `μ`
  and to `λ`, and `T⁺ = (μ + b, λ + b)`,
  `E(T⁺)/E(T) = ∏_{s ∈ S} κ(d(b) - d(s)) = F(T)/F(T⁺)`.
* **E2** (`e2_E`, `e2_F`): for a new first row of length `w₀ ≥ λ_0`, `T^↓ = ((w₀, μ), (w₀, λ))`,
  `E(T^↓)/E(T) = ∏_{s ∈ S} (w₀ε₁ - d(s) - ε₂)/(w₀ε₁ - d(s)) = F(T)/F(T^↓)`.
* **E2ᵗ** (`e2t_E`, `e2t_F`): the same for a new first column of length `h₀ ≥ ℓ(λ)`, with
  `ε₁` and `ε₂` exchanged; it is deduced from E2 by transposition.

The identities are stated as `≈` (equality of the multisets of factors after
cross-multiplication) and proved on divisors.

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026),
§65.6: Steps E1, E2 and E2ᵗ.
-/

namespace UnionCorr.Windowing

open Finset YoungDiagram

lemma lcD_kd {p z : LinForm} (h0 : p ≠ z) (h1 : p + eps1 ≠ z) (h2 : p + eps2 ≠ z)
    (h3 : p + beta ≠ z) : lcD (kd p) z = kd (p - z) := by
  simp only [kd, lcD_add, lcD_sub, lcD_dirac_of_ne h0, lcD_dirac_of_ne h1,
    lcD_dirac_of_ne h2, lcD_dirac_of_ne h3, add_sub_right_comm]

/-! ### Step E1 -/

section E1

variable {μ lam : YoungDiagram} {r w : ℕ}

lemma e1_mem (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) {i j : ℕ}
    (hij : (i, j) ≤ (r, w)) (hne : (i, j) ≠ (r, w)) : (i, j) ∈ μ := by
  have h : (i, j) ∈ (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)) := hμ hij (by simp)
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_cells] at h
  exact h.resolve_left hne

/-- If `μ + b` is a diagram and `b ∉ λ ⊇ μ`, then `λ + b` is a diagram. -/
lemma e1_lowerSet (hle : μ ≤ lam) (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) :
    IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ)) := by
  rintro a ⟨i, j⟩ hba ha
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_cells] at ha ⊢
  rcases ha with rfl | ha
  · by_cases hb : (i, j) = (r, w)
    · exact Or.inl hb
    · exact Or.inr (hle (e1_mem hμ hba hb))
  · exact Or.inr (lam.isLowerSet hba ha)

lemma e1_rowLen (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) :
    μ.rowLen r = w ∧ lam.rowLen r = w := by
  have hlt : ∀ j < w, (r, j) ∈ μ := fun j hj =>
    e1_mem hμ (Prod.mk_le_mk.2 ⟨le_rfl, hj.le⟩) (by intro h; simp at h; omega)
  have hge : ∀ j, w ≤ j → (r, j) ∉ lam := fun j hj hm => hb (lam.up_left_mem le_rfl hj hm)
  constructor
  · apply rowLen_eq_of_iff; intro j
    constructor
    · intro hm; by_contra hc; exact hge j (by omega) (hle hm)
    · exact hlt j
  · apply rowLen_eq_of_iff; intro j
    constructor
    · intro hm; by_contra hc; exact hge j (by omega) hm
    · intro hj; exact hle (hlt j hj)

lemma e1_colLen (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) :
    μ.colLen w = r ∧ lam.colLen w = r := by
  have hlt : ∀ i < r, (i, w) ∈ μ := fun i hi =>
    e1_mem hμ (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩) (by intro h; simp at h; omega)
  have hge : ∀ i, r ≤ i → (i, w) ∉ lam := fun i hi hm => hb (lam.up_left_mem hi le_rfl hm)
  constructor
  · apply colLen_eq_of_iff; intro i
    constructor
    · intro hm; by_contra hc; exact hge i (by omega) (hle hm)
    · exact hlt i
  · apply colLen_eq_of_iff; intro i
    constructor
    · intro hm; by_contra hc; exact hge i (by omega) hm
    · intro hi; exact hle (hlt i hi)

lemma e1_lt_rowLen (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) {i : ℕ}
    (hi : i < r) : w < μ.rowLen i :=
  mem_iff_lt_rowLen.1 (e1_mem hμ (Prod.mk_le_mk.2 ⟨hi.le, le_rfl⟩)
    (by intro h; simp at h; omega))

lemma e1_not_mem_rowsOf (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) :
    r ∉ rowsOf (skew μ lam) := by
  rw [mem_rowsOf_skew]; have := e1_rowLen hle hb hμ; omega

lemma e1_not_mem_colsOf (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) :
    w ∉ colsOf (skew μ lam) := by
  rw [mem_colsOf_skew]; have := e1_colLen hle hb hμ; omega

/-- Adding a box `(r, w) ∉ λ` to both `μ` and `λ` does not change the skew diagram `λ/μ`. -/
lemma skew_addCell (hb : (r, w) ∉ lam) (hμ hla) :
    skew (addCell μ (r, w) hμ) (addCell lam (r, w) hla) = skew μ lam := by
  ext x
  simp only [mem_skew, mem_addCell, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.resolve_left h2, h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inr h1, ?_, h2⟩
    rintro rfl; exact hb h1

lemma rowLen_addCell {ρ : YoungDiagram} {h} (hrow : ρ.rowLen r = w) (i : ℕ) :
    (addCell ρ (r, w) h).rowLen i = ρ.rowLen i + if i = r then 1 else 0 := by
  apply rowLen_eq_of_iff; intro j
  rw [mem_addCell, mem_iff_lt_rowLen, Prod.mk.injEq]
  split_ifs with hi
  · subst hi; omega
  · simp [hi]

lemma colLen_addCell {ρ : YoungDiagram} {h} (hcol : ρ.colLen w = r) (j : ℕ) :
    (addCell ρ (r, w) h).colLen j = ρ.colLen j + if j = w then 1 else 0 := by
  apply colLen_eq_of_iff; intro i
  rw [mem_addCell, mem_iff_lt_colLen, Prod.mk.injEq]
  split_ifs with hj
  · subst hj; omega
  · simp [hj]

/-- For `μ ≤ λ`, adding the same box to both keeps `μ + b ≤ λ + b`. -/
lemma addCell_le (hle : μ ≤ lam) (hμ hla) : addCell μ (r, w) hμ ≤ addCell lam (r, w) hla := by
  intro x hx
  have hx' : x ∈ addCell μ (r, w) hμ := hx
  show x ∈ addCell lam (r, w) hla
  rw [mem_addCell] at hx' ⊢
  rcases hx' with h | h
  · exact Or.inl h
  · exact Or.inr (hle h)

/-- The telescoped product of `κ(d(b) - d(s))` over the boxes `s` of the row `i < r` of `S`,
in divisor form; it is the quotient of the lower hooks of the box `(i, w)` in `F(T)/F(T⁺)`. -/
def e1A (μ lam : YoungDiagram) (r w i : ℕ) : Div :=
  dirac ((w : ℤ) - μ.rowLen i + 1, (r : ℤ) - i) - dirac ((w : ℤ) - lam.rowLen i + 1, (r : ℤ) - i)
    - dirac ((w : ℤ) - μ.rowLen i + 1, (r : ℤ) - i + 1)
    + dirac ((w : ℤ) - lam.rowLen i + 1, (r : ℤ) - i + 1)

/-- The telescoped product of `κ(d(b) - d(s))` over the boxes `s` of the column `j < w` of
`S`, in divisor form; it is the quotient of the upper hooks of the box `(r, j)` in
`F(T)/F(T⁺)`. -/
def e1B (μ lam : YoungDiagram) (r w j : ℕ) : Div :=
  dirac ((w : ℤ) - j, (r : ℤ) - μ.colLen j + 1) - dirac ((w : ℤ) - j, (r : ℤ) - lam.colLen j + 1)
    - dirac ((w : ℤ) - j + 1, (r : ℤ) - μ.colLen j + 1)
    + dirac ((w : ℤ) - j + 1, (r : ℤ) - lam.colLen j + 1)

lemma e1_Lpart (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) {x : ℕ × ℕ} (hx : x ∈ μ) :
    (if x.2 ∈ colsOf (skew μ lam) then 0 else dL μ lam x) -
      (if x.2 ∈ colsOf (skew μ lam) then 0
        else dL (addCell μ (r, w) hμ) (addCell lam (r, w) hla) x) =
    if x.2 = w then e1A μ lam r w x.1 else 0 := by
  obtain ⟨hμr, hlar⟩ := e1_rowLen hle hb hμ
  obtain ⟨hμc, hlac⟩ := e1_colLen hle hb hμ
  obtain ⟨i, j⟩ := x
  simp only
  by_cases hc : j ∈ colsOf (skew μ lam)
  · have hjw : j ≠ w := fun h => e1_not_mem_colsOf hle hb hμ (h ▸ hc)
    simp [hc, hjw]
  · rw [if_neg hc, if_neg hc]
    by_cases hjw : j = w
    · subst hjw
      have hir : i ≠ r := by have := mem_iff_lt_colLen.1 hx; omega
      rw [if_pos rfl]
      simp only [dL, hL, rowLen_addCell hμr, rowLen_addCell hlar, colLen_addCell hμc,
        colLen_addCell hlac, if_neg hir, if_pos rfl, hμc, hlac, e1A]
      push_cast
      ring_nf
    · rw [if_neg hjw]
      by_cases hir : i = r
      · subst hir
        have hcj := colLen_eq_of_not_mem_colsOf hle hc
        simp only [dL, hL, rowLen_addCell hμr, rowLen_addCell hlar, colLen_addCell hμc,
          colLen_addCell hlac, if_neg hjw, if_pos rfl, hμr, hlar, hcj, sub_self]
      · simp only [dL, hL, rowLen_addCell hμr, rowLen_addCell hlar, colLen_addCell hμc,
          colLen_addCell hlac, if_neg hjw, if_neg hir, add_zero, sub_self]

lemma e1_Upart (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) {x : ℕ × ℕ} (hx : x ∈ μ) :
    (if x.1 ∈ rowsOf (skew μ lam) then 0 else dU μ lam x) -
      (if x.1 ∈ rowsOf (skew μ lam) then 0
        else dU (addCell μ (r, w) hμ) (addCell lam (r, w) hla) x) =
    if x.1 = r then e1B μ lam r w x.2 else 0 := by
  obtain ⟨hμr, hlar⟩ := e1_rowLen hle hb hμ
  obtain ⟨hμc, hlac⟩ := e1_colLen hle hb hμ
  obtain ⟨i, j⟩ := x
  simp only
  by_cases hr : i ∈ rowsOf (skew μ lam)
  · have hir : i ≠ r := fun h => e1_not_mem_rowsOf hle hb hμ (h ▸ hr)
    simp [hr, hir]
  · rw [if_neg hr, if_neg hr]
    by_cases hir : i = r
    · subst hir
      have hjw : j ≠ w := by have := mem_iff_lt_rowLen.1 hx; omega
      rw [if_pos rfl]
      simp only [dU, hU, rowLen_addCell hμr, rowLen_addCell hlar, colLen_addCell hμc,
        colLen_addCell hlac, if_neg hjw, if_pos rfl, hμr, hlar, e1B]
      push_cast
      ring_nf
    · rw [if_neg hir]
      by_cases hjw : j = w
      · subst hjw
        have hri := rowLen_eq_of_not_mem_rowsOf hle hr
        simp only [dU, hU, rowLen_addCell hμr, rowLen_addCell hlar, colLen_addCell hμc,
          colLen_addCell hlac, if_neg hir, if_pos rfl, hμc, hlac, hri, sub_self]
      · simp only [dU, hU, rowLen_addCell hμr, rowLen_addCell hlar, colLen_addCell hμc,
          colLen_addCell hlac, if_neg hjw, if_neg hir, add_zero, sub_self]

lemma e1_sum_F (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) :
    ∑ x ∈ μ.cells, (Fd μ lam x - Fd (addCell μ (r, w) hμ) (addCell lam (r, w) hla) x) =
      ∑ i ∈ range r, e1A μ lam r w i + ∑ j ∈ range w, e1B μ lam r w j := by
  have hsk := skew_addCell hb hμ hla
  have key : ∀ x ∈ μ.cells,
      Fd μ lam x - Fd (addCell μ (r, w) hμ) (addCell lam (r, w) hla) x =
        (if x.2 = w then e1A μ lam r w x.1 else 0) +
          (if x.1 = r then e1B μ lam r w x.2 else 0) := by
    intro x hx
    rw [← e1_Lpart hle hb hμ hla hx, ← e1_Upart hle hb hμ hla hx]
    simp only [Fd, hsk]
    abel
  rw [sum_congr rfl key, sum_add_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · have : μ.cells.filter (fun x => x.2 = w) = μ.col w := rfl
    rw [this, col_eq_prod, (e1_colLen hle hb hμ).1, sum_product]
    simp
  · have : μ.cells.filter (fun x => x.1 = r) = μ.row r := rfl
    rw [this, row_eq_prod, (e1_rowLen hle hb hμ).1, sum_product]
    simp

lemma e1_sum_K (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ))) :
    ∑ s ∈ skew μ lam, kd (deg (r, w) - deg s) =
      ∑ i ∈ range r, e1A μ lam r w i + ∑ j ∈ range w, e1B μ lam r w j := by
  obtain ⟨hμr, hlar⟩ := e1_rowLen hle hb hμ
  rw [← sum_filter_add_sum_filter_not (skew μ lam) (fun s => s.1 < r)]
  have hf : (skew μ lam).filter (fun s => ¬ s.1 < r) =
      (skew μ lam).filter (fun s => s.2 < w) := by
    apply filter_congr
    rintro ⟨i, j⟩ hs
    rw [mem_skew_row] at hs
    simp only
    constructor
    · intro hi
      have hne : i ≠ r := by intro h; subst h; omega
      have := lam.rowLen_anti r i (by omega)
      omega
    · intro hj hi
      have := e1_lt_rowLen hμ hi
      omega
  rw [hf, sum_skew_rows, sum_skew_cols]
  congr 1
  · apply sum_congr rfl; intro i _
    simp only [deg, Prod.mk_sub_mk]
    rw [sum_kd_row _ _ (rowLen_mono hle i)]; rfl
  · apply sum_congr rfl; intro j _
    simp only [deg, Prod.mk_sub_mk]
    rw [sum_kd_col _ _ (colLen_mono hle j)]; rfl

/- Proof (source). Step E1 of `positivity_notes.md` §65.6, first equality. Let $b = (r, w)$
with $\lambda_r = \mu_r = w$ be a box that can be added to $\mu$ and to $\lambda$; then
$S$ is unchanged. By Lemma P, $P_{\mu+b}(z) = P_\mu(z)\,\kappa(d(b) - z)$. The factor
$\kappa(d(b) - z)$ has no zero and no pole at $z = d(s)$, $s \in S$: these would be
$d(s) \in \{d(b), d(b) + \varepsilon_1, d(b) + \varepsilon_2, d(b) + \beta\}$, so $b \le s$
and $b \in \lambda$. Since $\mathrm{lc}_{d(s)}$ is multiplicative,
$E(T^+)/E(T) = \prod_{s \in S} \kappa(d(b) - d(s))$. -/
/-- **Step E1**, first equality (`positivity_notes.md` §65.6):
`E(T⁺)/E(T) = ∏_{s ∈ S} κ(d(b) - d(s))` for `b = (r, w)`, `λ_r = μ_r = w`, `b` addable to `μ`
and to `λ` (the hypotheses `b ∉ λ` and `μ + b` a diagram give `λ_r = μ_r = w`). -/
theorem e1_E (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) :
    E (addCell μ (r, w) hμ) (addCell lam (r, w) hla) ≈
      E μ lam * ∏ s ∈ skew μ lam, kappa (deg (r, w) - deg s) := by
  have hbμ : (r, w) ∉ μ.cells := fun h => hb (hle h)
  have hc : (addCell μ (r, w) hμ).cells = insert (r, w) μ.cells := rfl
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, toDiv_E, toDiv_E, Ratio.toDiv_prod,
    skew_addCell hb hμ hla, ← sum_add_distrib, hc, sum_insert hbμ]
  apply sum_congr rfl
  intro s hs
  have hsl : s ∈ lam := (mem_skew.1 hs).1
  have key : ∀ v : LinForm, 0 ≤ v.1 → 0 ≤ v.2 → deg (r, w) + v ≠ deg s := by
    intro v h1 h2 h
    obtain ⟨i, j⟩ := s
    simp only [deg, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h
    apply hb
    exact lam.up_left_mem (by omega) (by omega) hsl
  have h0 : deg (r, w) ≠ deg s := by simpa using key 0 le_rfl le_rfl
  have h1 := key eps1 (by simp [eps1]) (by simp [eps1])
  have h2 := key eps2 (by simp [eps2]) (by simp [eps2])
  have h3 := key beta (by simp [beta]) (by simp [beta])
  rw [toDiv_kappa, show ∀ X : Div, dirac 0 + (kd (deg (r, w)) + X) = (dirac 0 + X) +
    kd (deg (r, w)) from fun X => by abel, lcD_add, lcD_kd h0 h1 h2 h3]

lemma e1_Fd_new (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) :
    Fd (addCell μ (r, w) hμ) (addCell lam (r, w) hla) (r, w) = 0 := by
  obtain ⟨hμr, hlar⟩ := e1_rowLen hle hb hμ
  obtain ⟨hμc, hlac⟩ := e1_colLen hle hb hμ
  simp only [Fd, skew_addCell hb hμ hla, if_neg (e1_not_mem_rowsOf hle hb hμ),
    if_neg (e1_not_mem_colsOf hle hb hμ), dL, dU, hL, hU, rowLen_addCell hμr,
    rowLen_addCell hlar, colLen_addCell hμc, colLen_addCell hlac, hμr, hlar, hμc, hlac,
    sub_self, add_zero]

/- Proof (source). Step E1 of `positivity_notes.md` §65.6, second equality. The boxes of $S$
in the rows above $r$ lie in the columns $> w$ (there $\mu_{r'} > w$ since $b$ can be added),
those in the rows below $r$ in the columns $< w$ (there $\lambda_{r'} \le \lambda_r = w$), and
none lies in row $r$ or in column $w$. So
$\prod_{s\in S}\kappa(d(b)-d(s)) = \prod_{r'<r}\prod_{\mu_{r'}\le c'<\lambda_{r'}} \cdot
\prod_{c'<w}\prod_{\mu'_{c'}\le t<\lambda'_{c'}}$. In the row $r'$, with
$d(b) - d(s) = (w-c')\varepsilon_1 + (r-r')\varepsilon_2$, the product telescopes in $c'$ to
$\varphi(r)/\varphi(r+1)$, $\varphi(\rho) = ((w-\mu_{r'}+1)\varepsilon_1 + (\rho-r')\varepsilon_2)
/((w-\lambda_{r'}+1)\varepsilon_1 + (\rho-r')\varepsilon_2)$ (`sum_kd_row`), and
$\varphi(r) = L_\mu(b'')/L_\lambda(b'')$, $\varphi(r+1) = L_{\mu+b}(b'')/L_{\lambda+b}(b'')$ for
$b'' = (r', w)$, whose leg is $r - 1 - r'$ in $\mu$ and $\lambda$ and $r - r'$ in $\mu+b$ and
$\lambda+b$. In the column $c'$ the product telescopes in the rows to
$(U_\mu(b')/U_\lambda(b'))\,(U_{\lambda+b}(b')/U_{\mu+b}(b'))$ for $b' = (r, c')$
(`sum_kd_col`). Adding $b$ changes the hooks of the boxes of row $r$ and of column $w$ only.
A box $b'' = (r', w)$ has a lower-hook factor in $F$ exactly when its row meets $S$ (the
column $w$ does not); when its row does not meet $S$, $\varphi(r) = \varphi(r+1) = 1$. A box
$b' = (r, c')$ has an upper-hook factor exactly when its column meets $S$; otherwise its
factor is $1$ on both sides. The box $b$ has equal hooks in $\mu+b$ and $\lambda+b$
(`e1_Lpart`, `e1_Upart`, `e1_Fd_new`). Hence
$F(T)/F(T^+) = \prod_{s\in S}\kappa(d(b)-d(s))$. -/
/-- **Step E1**, second equality (`positivity_notes.md` §65.6):
`F(T)/F(T⁺) = ∏_{s ∈ S} κ(d(b) - d(s))`. -/
theorem e1_F (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) :
    F μ lam ≈
      F (addCell μ (r, w) hμ) (addCell lam (r, w) hla) *
        ∏ s ∈ skew μ lam, kappa (deg (r, w) - deg s) := by
  have hbμ : (r, w) ∉ μ.cells := fun h => hb (hle h)
  have hc : (addCell μ (r, w) hμ).cells = insert (r, w) μ.cells := rfl
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, toDiv_F hle, toDiv_F (addCell_le hle hμ hla),
    Ratio.toDiv_prod, hc, sum_insert hbμ, e1_Fd_new hle hb hμ hla, zero_add]
  simp only [toDiv_kappa]
  rw [e1_sum_K hle hb hμ, ← e1_sum_F hle hb hμ hla, sum_sub_distrib]
  abel

/-- E1 leaves `E · F` unchanged. -/
theorem e1_EF (hle : μ ≤ lam) (hb : (r, w) ∉ lam)
    (hμ : IsLowerSet (↑(insert (r, w) μ.cells) : Set (ℕ × ℕ)))
    (hla : IsLowerSet (↑(insert (r, w) lam.cells) : Set (ℕ × ℕ))) :
    E (addCell μ (r, w) hμ) (addCell lam (r, w) hla) *
      F (addCell μ (r, w) hμ) (addCell lam (r, w) hla) ≈ E μ lam * F μ lam := by
  have h1 := Ratio.equiv_iff_toDiv.1 (e1_E hle hb hμ hla)
  have h2 := Ratio.equiv_iff_toDiv.1 (e1_F hle hb hμ hla)
  rw [Ratio.toDiv_mul] at h1 h2
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, Ratio.toDiv_mul, h1, h2]; abel

end E1

/-! ### Step E2 -/

section E2

variable {μ lam : YoungDiagram}

lemma rowLen_newRow_zero {ρ : YoungDiagram} {w0 : ℕ} {h} : (newRow ρ w0 h).rowLen 0 = w0 := by
  apply rowLen_eq_of_iff; intro j; simp [mem_newRow]

lemma rowLen_newRow_succ {ρ : YoungDiagram} {w0 : ℕ} {h} (i : ℕ) :
    (newRow ρ w0 h).rowLen (i + 1) = ρ.rowLen i := by
  apply rowLen_eq_of_iff; intro j; rw [mem_newRow]; simp [mem_iff_lt_rowLen]

lemma colLen_newRow {ρ : YoungDiagram} {w0 : ℕ} {h} {j : ℕ} (hj : j < w0) :
    (newRow ρ w0 h).colLen j = ρ.colLen j + 1 := by
  apply colLen_eq_of_iff; intro i
  rw [mem_newRow]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [hj]
  · simp only [hi.ne', hi, false_and, true_and, false_or, mem_iff_lt_colLen]
    omega

/-- For `μ ≤ λ`, a new first row of the same length `w₀` keeps `(w₀, μ) ≤ (w₀, λ)`. -/
lemma newRow_le (hle : μ ≤ lam) {w0 : ℕ} {hμ hla} : newRow μ w0 hμ ≤ newRow lam w0 hla := by
  intro x hx
  have hx' : x ∈ newRow μ w0 hμ := hx
  show x ∈ newRow lam w0 hla
  rw [mem_newRow] at hx' ⊢
  rcases hx' with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, hle h2⟩

lemma mem_skew_newRow {w0 : ℕ} {hμ hla} {x : ℕ × ℕ} :
    x ∈ skew (newRow μ w0 hμ) (newRow lam w0 hla) ↔ 0 < x.1 ∧ (x.1 - 1, x.2) ∈ skew μ lam := by
  obtain ⟨i, j⟩ := x
  simp only [mem_skew, mem_newRow]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · simp [hi.ne', hi]

/-- A new first row of the same length `w₀` on `μ` and on `λ` moves the skew diagram `λ/μ`
down by one row. -/
lemma skew_newRow {w0 : ℕ} {hμ hla} :
    skew (newRow μ w0 hμ) (newRow lam w0 hla) = (skew μ lam).image (fun s => (s.1 + 1, s.2)) := by
  ext ⟨i, j⟩
  rw [mem_skew_newRow, mem_image]
  constructor
  · rintro ⟨hi, hs⟩; exact ⟨(i - 1, j), hs, by ext <;> simp; omega⟩
  · rintro ⟨⟨a, b⟩, hs, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨Nat.succ_pos _, by simpa using hs⟩

lemma sum_skew_newRow {M : Type*} [AddCommMonoid M] {w0 : ℕ} {hμ hla} (f : ℕ × ℕ → M) :
    ∑ x ∈ skew (newRow μ w0 hμ) (newRow lam w0 hla), f x = ∑ s ∈ skew μ lam, f (s.1 + 1, s.2) := by
  rw [skew_newRow, sum_image]
  intro x _ y _ h
  simp only [Prod.mk.injEq] at h
  ext <;> omega

lemma colsOf_skew_newRow {w0 : ℕ} {hμ hla} :
    colsOf (skew (newRow μ w0 hμ) (newRow lam w0 hla)) = colsOf (skew μ lam) := by
  ext j
  simp only [mem_colsOf, mem_skew_newRow]
  constructor
  · rintro ⟨i, -, h⟩; exact ⟨_, h⟩
  · rintro ⟨i, h⟩; exact ⟨i + 1, Nat.succ_pos _, by simpa using h⟩

lemma succ_mem_rowsOf_skew_newRow {w0 : ℕ} {hμ hla} {i : ℕ} :
    i + 1 ∈ rowsOf (skew (newRow μ w0 hμ) (newRow lam w0 hla)) ↔ i ∈ rowsOf (skew μ lam) := by
  simp [mem_rowsOf, mem_skew_newRow]

lemma zero_not_mem_rowsOf_skew_newRow {w0 : ℕ} {hμ hla} :
    0 ∉ rowsOf (skew (newRow μ w0 hμ) (newRow lam w0 hla)) := by
  simp [mem_rowsOf, mem_skew_newRow]

lemma sum_newRow_cells {M : Type*} [AddCommMonoid M] (ρ : YoungDiagram) (w0 : ℕ) (h)
    (f : ℕ × ℕ → M) :
    ∑ x ∈ (newRow ρ w0 h).cells, f x = ∑ j ∈ range w0, f (0, j) + ∑ x ∈ ρ.cells, f (x.1 + 1, x.2) := by
  have hdisj : Disjoint ((range w0).image (fun c => ((0 : ℕ), c)))
      (ρ.cells.image (fun b => (b.1 + 1, b.2))) := by
    rw [disjoint_left]
    rintro a ha hb
    simp only [mem_image] at ha hb
    obtain ⟨c, _, rfl⟩ := ha
    obtain ⟨x, _, hx⟩ := hb
    simp [Prod.ext_iff] at hx
  have hinj1 : ∀ x ∈ range w0, ∀ y ∈ range w0, ((0 : ℕ), x) = ((0 : ℕ), y) → x = y := by
    intro x _ y _ h; simpa using h
  have hinj2 : ∀ x ∈ ρ.cells, ∀ y ∈ ρ.cells, (x.1 + 1, x.2) = (y.1 + 1, y.2) → x = y := by
    intro x _ y _ h; simp only [Prod.mk.injEq] at h; ext <;> omega
  show ∑ x ∈ newRowCells ρ w0, f x = _
  rw [newRowCells, sum_union hdisj, sum_image hinj1, sum_image hinj2]

lemma deg_succ_row (s : ℕ × ℕ) : deg (s.1 + 1, s.2) = deg s + eps2 := by
  ext <;> simp [deg, eps2]

lemma deg_succ_row' (i j : ℕ) : deg (i + 1, j) = deg (i, j) + eps2 := by
  ext <;> simp [deg, eps2]

/-- By Lemma P: `P_{(w₀, ρ)}(z) = P_ρ(z - ε₂) · (w₀ε₁ - z)/(w₀ε₁ + ε₂ - z)`, in divisor form. -/
lemma toDiv_P_newRow (ρ : YoungDiagram) (w0 : ℕ) (h) :
    (P (newRow ρ w0 h)).toDiv =
      shiftD eps2 (P ρ).toDiv + dirac ((w0 : ℤ), 0) - dirac ((w0 : ℤ), 1) := by
  rw [toDiv_P, toDiv_P, sum_newRow_cells, shiftD_add, shiftD_dirac, shiftD_sum]
  simp only [shiftD_kd, deg_succ_row]
  have h1 : ∑ j ∈ range w0, kd (deg (0, j)) =
      dirac ((w0 : ℤ), 0) - dirac 0 + dirac (0, 1) - dirac ((w0 : ℤ), 1) := by
    simpa [deg, Prod.mk_zero_zero] using sum_kd_range 0 w0
  rw [h1]
  have h2 : (0 : LinForm) + eps2 = (0, 1) := by ext <;> simp [eps2]
  rw [h2]
  abel

lemma lt_of_mem_skew {s : ℕ × ℕ} (hs : s ∈ skew μ lam) : s.2 < lam.rowLen 0 := by
  have h1 := mem_iff_lt_rowLen.1 (mem_skew.1 hs).1
  have h2 := lam.rowLen_anti 0 s.1 (Nat.zero_le _)
  omega

/- Proof (source). Step E2 of `positivity_notes.md` §65.6, first equality. By Lemma P and a
telescoping over the new row, $P_{(w_0,\mu)}(z) = P_\mu(z-\varepsilon_2)\,(w_0\varepsilon_1 - z)
/(w_0\varepsilon_1 + \varepsilon_2 - z)$ (`toDiv_P_newRow`). The box $s$ of $S$ becomes
$s + (1, 0)$, of degree $d(s) + \varepsilon_2$; the last factor has no zero and no pole at
$z = d(s) + \varepsilon_2$ (the row of $s + (1,0)$ is $\ge 1$, and the column of $s$ is
$< \lambda_0 \le w_0$). Hence $E(T^\downarrow)/E(T) =
\prod_{s\in S}(w_0\varepsilon_1 - d(s) - \varepsilon_2)/(w_0\varepsilon_1 - d(s))$. -/
/-- **Step E2**, first equality (`positivity_notes.md` §65.6): for a new first row of length
`w₀ ≥ λ_0`, `E(T^↓)/E(T) = ∏_{s ∈ S} (w₀ε₁ - d(s) - ε₂)/(w₀ε₁ - d(s))`. -/
theorem e2_E (hle : μ ≤ lam) (w0 : ℕ) (h : lam.rowLen 0 ≤ w0) :
    E (newRow μ w0 (le_trans (rowLen_mono hle 0) h)) (newRow lam w0 h) ≈
      E μ lam * ∏ s ∈ skew μ lam,
        (⟨{((w0 : ℤ), 0) - deg s - eps2}, {((w0 : ℤ), 0) - deg s}⟩ : Ratio) := by
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, E, E, Ratio.toDiv_prod, Ratio.toDiv_prod,
    Ratio.toDiv_prod, sum_skew_newRow, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  have hlt := lt_of_mem_skew hs
  obtain ⟨i, j⟩ := s
  have h1 : ((w0 : ℤ), (0 : ℤ)) ≠ deg (i, j) + eps2 := by
    intro he; have := congrArg Prod.snd he; simp [deg, eps2] at this; omega
  have h2 : ((w0 : ℤ), (1 : ℤ)) ≠ deg (i, j) + eps2 := by
    intro he; have := congrArg Prod.fst he; simp [deg, eps2] at this; simp at hlt; omega
  simp only [Ratio.toDiv_lc, toDiv_P_newRow, deg_succ_row', Ratio.toDiv_mk, cnt_singleton,
    lcD_sub, lcD_add, lcD_shiftD, lcD_dirac_of_ne h1, lcD_dirac_of_ne h2]
  have e1 : ((w0 : ℤ), (0 : ℤ)) - (deg (i, j) + eps2) = ((w0 : ℤ), 0) - deg (i, j) - eps2 :=
    sub_add_eq_sub_sub _ _ _
  have e2 : ((w0 : ℤ), (1 : ℤ)) - (deg (i, j) + eps2) = ((w0 : ℤ), 0) - deg (i, j) := by
    ext <;> simp [eps2]
  rw [e1, e2]
  abel

lemma Fd_newRow_old (hle : μ ≤ lam) {w0 : ℕ} {hμ : μ.rowLen 0 ≤ w0} {hla : lam.rowLen 0 ≤ w0}
    {x : ℕ × ℕ} (hx : x ∈ μ) :
    Fd (newRow μ w0 hμ) (newRow lam w0 hla) (x.1 + 1, x.2) = Fd μ lam x := by
  have hxl : x ∈ lam := hle hx
  have hj : x.2 < w0 := by
    have h1 := mem_iff_lt_rowLen.1 hx
    have h2 := μ.rowLen_anti 0 x.1 (Nat.zero_le _)
    omega
  simp only [Fd, colsOf_skew_newRow, succ_mem_rowsOf_skew_newRow, dL, dU, hL, hU,
    rowLen_newRow_succ, colLen_newRow hj]
  push_cast
  ring_nf

lemma Fd_newRow_new (hle : μ ≤ lam) {w0 : ℕ} {hμ : μ.rowLen 0 ≤ w0} {hla : lam.rowLen 0 ≤ w0}
    {j : ℕ} (hj : j < w0) :
    Fd (newRow μ w0 hμ) (newRow lam w0 hla) (0, j) =
      dirac ((w0 : ℤ) - j, -(μ.colLen j : ℤ)) - dirac ((w0 : ℤ) - j, -(lam.colLen j : ℤ)) := by
  simp only [Fd, colsOf_skew_newRow, if_neg zero_not_mem_rowsOf_skew_newRow]
  by_cases hc : j ∈ colsOf (skew μ lam)
  · rw [if_pos hc, zero_add]
    simp only [dU, hU, rowLen_newRow_zero, colLen_newRow hj]
    push_cast
    ring_nf
  · rw [if_neg hc]
    have hcj := colLen_eq_of_not_mem_colsOf hle hc
    simp only [dL, dU, hL, hU, rowLen_newRow_zero, colLen_newRow hj, hcj, sub_self, zero_add]

lemma sum_e2_col (a : ℤ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ Ico m n, (dirac (a, -(i : ℤ) - 1) - dirac (a, -(i : ℤ))) =
      dirac (a, -(n : ℤ)) - dirac (a, -(m : ℤ)) := by
  have := tele_Ico (fun k : ℕ => dirac (a, -(k : ℤ))) h
  rw [← neg_sub, ← this, ← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [neg_sub]
  push_cast
  ring_nf

/- Proof (source). Step E2 of `positivity_notes.md` §65.6, second equality. The old boxes
keep their hooks and their kinds (`Fd_newRow_old`). The new box $(0, c)$ has a factor in $F$
exactly when the column $c$ meets $S$, and then it is
$U$: $((w_0-c)\varepsilon_1 - \mu'_c\varepsilon_2)/((w_0-c)\varepsilon_1 - \lambda'_c\varepsilon_2)$
(`Fd_newRow_new`; for a column not meeting $S$ this quotient is $1$). The product over the
boxes $(r, c)$ of $S$, $\mu'_c \le r < \lambda'_c$, of
$((w_0-c)\varepsilon_1 - (r+1)\varepsilon_2)/((w_0-c)\varepsilon_1 - r\varepsilon_2)$
telescopes to the inverse of this (`sum_e2_col`). -/
/-- **Step E2**, second equality (`positivity_notes.md` §65.6):
`F(T)/F(T^↓) = ∏_{s ∈ S} (w₀ε₁ - d(s) - ε₂)/(w₀ε₁ - d(s))`. -/
theorem e2_F (hle : μ ≤ lam) (w0 : ℕ) (h : lam.rowLen 0 ≤ w0) :
    F μ lam ≈
      F (newRow μ w0 (le_trans (rowLen_mono hle 0) h)) (newRow lam w0 h) *
        ∏ s ∈ skew μ lam, (⟨{((w0 : ℤ), 0) - deg s - eps2}, {((w0 : ℤ), 0) - deg s}⟩ : Ratio) := by
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, toDiv_F hle, toDiv_F (newRow_le hle),
    sum_newRow_cells, Ratio.toDiv_prod]
  rw [sum_congr rfl (fun x hx => Fd_newRow_old hle hx),
    sum_congr rfl (fun j hj => Fd_newRow_new hle (mem_range.1 hj))]
  have hall : (skew μ lam).filter (fun s => s.2 < w0) = skew μ lam :=
    filter_true_of_mem (fun s hs => lt_of_lt_of_le (lt_of_mem_skew hs) h)
  rw [← hall, sum_skew_cols]
  have hcol : ∀ j ∈ range w0,
      ∑ i ∈ Ico (μ.colLen j) (lam.colLen j),
        (⟨{((w0 : ℤ), 0) - deg (i, j) - eps2}, {((w0 : ℤ), 0) - deg (i, j)}⟩ : Ratio).toDiv =
      dirac ((w0 : ℤ) - j, -(lam.colLen j : ℤ)) - dirac ((w0 : ℤ) - j, -(μ.colLen j : ℤ)) := by
    intro j _
    rw [← sum_e2_col ((w0 : ℤ) - j) (colLen_mono hle j)]
    apply sum_congr rfl
    intro i _
    simp only [Ratio.toDiv_mk, cnt_singleton, deg, eps2, Prod.mk_sub_mk]
    ring_nf
  rw [sum_congr rfl hcol, sum_sub_distrib, sum_sub_distrib]
  abel

/-- E2 leaves `E · F` unchanged. -/
theorem e2_EF (hle : μ ≤ lam) (w0 : ℕ) (h : lam.rowLen 0 ≤ w0) :
    E (newRow μ w0 (le_trans (rowLen_mono hle 0) h)) (newRow lam w0 h) *
      F (newRow μ w0 (le_trans (rowLen_mono hle 0) h)) (newRow lam w0 h) ≈ E μ lam * F μ lam := by
  have h1 := Ratio.equiv_iff_toDiv.1 (e2_E hle w0 h)
  have h2 := Ratio.equiv_iff_toDiv.1 (e2_F hle w0 h)
  rw [Ratio.toDiv_mul] at h1 h2
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, Ratio.toDiv_mul, h1, h2]; abel

end E2

/-! ### Step E2ᵗ, by transposition -/

section E2t

variable {μ lam : YoungDiagram}

/-- For `μ ≤ λ`, a new first column of the same length `h₀` on both keeps the inclusion. -/
lemma newCol_le (hle : μ ≤ lam) {h0 : ℕ} {hμ hla} : newCol μ h0 hμ ≤ newCol lam h0 hla :=
  YoungDiagram.transpose_mono (newRow_le (YoungDiagram.transpose_mono hle))

/-- A new first column of the same length `h₀` on `μ` and on `λ` moves the skew diagram `λ/μ`
right by one column. -/
lemma skew_newCol {h0 : ℕ} {hμ hla} :
    skew (newCol μ h0 hμ) (newCol lam h0 hla) = (skew μ lam).image (fun s => (s.1, s.2 + 1)) := by
  ext ⟨i, j⟩
  rw [newCol, newCol, mem_skew_transpose, Prod.swap_prod_mk, skew_newRow, mem_image, mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hs, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(b, a), mem_skew_transpose.1 hs, rfl⟩
  · rintro ⟨⟨a, b⟩, hs, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(b, a), mem_skew_transpose.2 hs, rfl⟩

/- Proof (source). Step E2ᵗ of `positivity_notes.md` §65.6: "the same with rows and columns,
$\varepsilon_1$ and $\varepsilon_2$, $U$ and $L$ exchanged". Here this is deduced from E2: the
new first column of $T$ is the new first row of the transpose $T^t$, and
$E(T^t)$, $F(T^t)$ are $E(T)$, $F(T)$ with $\varepsilon_1 \leftrightarrow \varepsilon_2$
(`toDiv_E_transpose`, `toDiv_F_transpose`). -/
/-- **Step E2ᵗ**, first equality (`positivity_notes.md` §65.6): for a new first column of
length `h₀ ≥ ℓ(λ)`, `E(T^→)/E(T) = ∏_{s ∈ S} (h₀ε₂ - d(s) - ε₁)/(h₀ε₂ - d(s))`. -/
theorem e2t_E (hle : μ ≤ lam) (h0 : ℕ) (h : lam.colLen 0 ≤ h0) :
    E (newCol μ h0 (le_trans (colLen_mono hle 0) h)) (newCol lam h0 h) ≈
      E μ lam * ∏ s ∈ skew μ lam,
        (⟨{((0 : ℤ), (h0 : ℤ)) - deg s - eps1}, {((0 : ℤ), (h0 : ℤ)) - deg s}⟩ : Ratio) := by
  have hle' := YoungDiagram.transpose_mono hle
  have h' : lam.transpose.rowLen 0 ≤ h0 := by rwa [rowLen_transpose]
  have key := Ratio.equiv_iff_toDiv.1 (e2_E hle' h0 h')
  rw [Ratio.toDiv_mul, Ratio.toDiv_prod] at key
  have e : (E (newCol μ h0 (le_trans (colLen_mono hle 0) h)) (newCol lam h0 h)).toDiv =
      swapD (E (newRow μ.transpose h0 (le_trans (rowLen_mono hle' 0) h'))
        (newRow lam.transpose h0 h')).toDiv := toDiv_E_transpose _ _
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, Ratio.toDiv_prod, e, key, swapD_add,
    toDiv_E_transpose, swapD_swapD, swapD_sum, sum_skew_transpose]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [Ratio.toDiv_mk, cnt_singleton, swapD_sub, swapD_dirac, deg_swap]
  congr 2

/- Proof (source). Step E2ᵗ of `positivity_notes.md` §65.6, second equality: as for the first
equality, it is E2 for the transposed pair, with $F(T^t)$ equal to $F(T)$ with
$\varepsilon_1 \leftrightarrow \varepsilon_2$ (`toDiv_F_transpose`); the upper hooks of $T$
are the lower hooks of $T^t$ with the coordinates exchanged, and conversely. -/
/-- **Step E2ᵗ**, second equality (`positivity_notes.md` §65.6):
`F(T)/F(T^→) = ∏_{s ∈ S} (h₀ε₂ - d(s) - ε₁)/(h₀ε₂ - d(s))`. -/
theorem e2t_F (hle : μ ≤ lam) (h0 : ℕ) (h : lam.colLen 0 ≤ h0) :
    F μ lam ≈
      F (newCol μ h0 (le_trans (colLen_mono hle 0) h)) (newCol lam h0 h) *
        ∏ s ∈ skew μ lam,
          (⟨{((0 : ℤ), (h0 : ℤ)) - deg s - eps1}, {((0 : ℤ), (h0 : ℤ)) - deg s}⟩ : Ratio) := by
  have hle' := YoungDiagram.transpose_mono hle
  have h' : lam.transpose.rowLen 0 ≤ h0 := by rwa [rowLen_transpose]
  have key := Ratio.equiv_iff_toDiv.1 (e2_F hle' h0 h')
  rw [Ratio.toDiv_mul, Ratio.toDiv_prod] at key
  have e : (F (newCol μ h0 (le_trans (colLen_mono hle 0) h)) (newCol lam h0 h)).toDiv =
      swapD (F (newRow μ.transpose h0 (le_trans (rowLen_mono hle' 0) h'))
        (newRow lam.transpose h0 h')).toDiv := toDiv_F_transpose (newRow_le hle')
  have e' : (F μ lam).toDiv = swapD (F μ.transpose lam.transpose).toDiv := by
    rw [toDiv_F_transpose hle, swapD_swapD]
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, Ratio.toDiv_prod, e, e', key, swapD_add,
    swapD_sum, sum_skew_transpose]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [Ratio.toDiv_mk, cnt_singleton, swapD_sub, swapD_dirac, deg_swap]
  congr 2

/-- E2ᵗ leaves `E · F` unchanged. -/
theorem e2t_EF (hle : μ ≤ lam) (h0 : ℕ) (h : lam.colLen 0 ≤ h0) :
    E (newCol μ h0 (le_trans (colLen_mono hle 0) h)) (newCol lam h0 h) *
      F (newCol μ h0 (le_trans (colLen_mono hle 0) h)) (newCol lam h0 h) ≈
        E μ lam * F μ lam := by
  have h1 := Ratio.equiv_iff_toDiv.1 (e2t_E hle h0 h)
  have h2 := Ratio.equiv_iff_toDiv.1 (e2t_F hle h0 h)
  rw [Ratio.toDiv_mul] at h1 h2
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, Ratio.toDiv_mul, h1, h2]; abel

end E2t

end UnionCorr.Windowing
