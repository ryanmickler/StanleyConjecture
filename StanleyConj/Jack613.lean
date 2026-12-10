import StanleyConj.JackPieri

/-!
# The two forms of the Jack vertical Pieri coefficient

Proves that the two forms of the Jack vertical Pieri coefficient `ψ'_{λ/μ}(α)` of a vertical strip
`λ/μ` agree. Macdonald VI (6.13) gives `ψ'_{λ/μ}(q, t)` as a product over the pairs of rows `i < j`
with `λ_i = μ_i` and `λ_j = μ_j + 1` (`SymFun.vPieriCoeff`), and VI (6.24)(iv) gives it as a
product over the cells of `C_{λ/μ} − R_{λ/μ}`. `SymFun.jackVPieriCoeff613` is the Jack limit of
the first form, factor by factor: at `q = 1 + α ε`, `t = 1 + ε` the factor `1 − q^A t^B` is
`−ε (A α + B)` plus terms of order `ε²`, and each factor of the numerator is paired with one of the
denominator. `SymFun.jackVPieriCoeff613_eq` says that it equals the cell form
`SymFun.jackVPieriCoeff` for a vertical strip.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter
VI: (6.13), p. 336, (6.23), p. 340, (6.24)(iv), pp. 340–341.

Proof: the pairs `(i, j)` with `j` in one column segment of `λ/μ` (consecutive rows `j` whose cell of
`λ/μ` is in column `c`) correspond to the single cell `(i, c)` of `C_{λ/μ} − R_{λ/μ}`, and the
product of their factors telescopes to `b_λ(i, c) / b_μ(i, c)`.
-/

open YoungDiagram

noncomputable section

namespace SymFun

/-- The Jack limit of Macdonald's VI (6.13): the product over the rows `i < j` with `λ_i = μ_i` and
`λ_j = μ_j + 1` of
`((μ_i − μ_j) α + j − i − 1)((λ_i − λ_j) α + j − i + 1) / (((μ_i − μ_j) α + j − i)((λ_i − λ_j) α + j − i))`. -/
def jackVPieriCoeff613 (μ lam : YoungDiagram) : RatFunc ℚ :=
  ∏ j ∈ Finset.range lam.length, ∏ i ∈ (Finset.range j).filter
      (fun i => lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1),
    ((((μ.rowLen i - μ.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i - 1 : ℕ) : RatFunc ℚ)) *
        (((lam.rowLen i - lam.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i + 1 : ℕ) : RatFunc ℚ))) /
      ((((μ.rowLen i - μ.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i : ℕ) : RatFunc ℚ)) *
        (((lam.rowLen i - lam.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i : ℕ) : RatFunc ℚ)))

namespace Jack613Aux

/-- The factor of `jackVPieriCoeff613` at the rows `i < j`. -/
def fac (μ lam : YoungDiagram) (i j : ℕ) : RatFunc ℚ :=
  ((((μ.rowLen i - μ.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i - 1 : ℕ) : RatFunc ℚ)) *
      (((lam.rowLen i - lam.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i + 1 : ℕ) : RatFunc ℚ))) /
    ((((μ.rowLen i - μ.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i : ℕ) : RatFunc ℚ)) *
      (((lam.rowLen i - lam.rowLen j : ℕ) : RatFunc ℚ) * jackAlpha + ((j - i : ℕ) : RatFunc ℚ)))

/-- The factor at the pair `(i, j)`, and `1` when `(i, j)` is not a pair of VI (6.13). -/
def pg (μ lam : YoungDiagram) (i j : ℕ) : RatFunc ℚ :=
  if i < j ∧ (lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1) then fac μ lam i j else 1

/-- `pg μ λ i j` placed in the column `c = μ_j`. -/
def pf (μ lam : YoungDiagram) (i c j : ℕ) : RatFunc ℚ :=
  if μ.rowLen j = c then pg μ lam i j else 1

/-- The upper hook `l + (a + 1) α` with arm `a` and leg `l`. -/
def hU (a l : ℕ) : RatFunc ℚ := (l : RatFunc ℚ) + ((a : RatFunc ℚ) + 1) * jackAlpha

/-- The lower hook `l + 1 + a α` with arm `a` and leg `l`. -/
def hL (a l : ℕ) : RatFunc ℚ := (l : RatFunc ℚ) + 1 + (a : RatFunc ℚ) * jackAlpha

/-- The upper hook `l + (a + 1) α` is nonzero in `ℚ(α)`. -/
theorem hU_ne_zero (a l : ℕ) : hU a l ≠ 0 := by
  have h := natCast_add_natCast_mul_alpha_ne_zero l (a + 1) (Or.inr (Nat.succ_ne_zero _))
  push_cast at h
  exact h

/-- The lower hook `l + 1 + a α` is nonzero in `ℚ(α)`. -/
theorem hL_ne_zero (a l : ℕ) : hL a l ≠ 0 := by
  have h := natCast_add_natCast_mul_alpha_ne_zero (l + 1) a (Or.inl (Nat.succ_ne_zero _))
  push_cast at h
  exact h

/-- `b α + a ≠ 0` in `ℚ(α)` for natural numbers `a`, `b`, not both `0`. -/
theorem lin_ne_zero (b a : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    (b : RatFunc ℚ) * jackAlpha + (a : RatFunc ℚ) ≠ 0 := by
  rw [add_comm]
  exact natCast_add_natCast_mul_alpha_ne_zero a b h

/-- The telescoping factor `h^*(a, e) / h^*(a, e + 1) · h_*(a, e + 1) / h_*(a, e)`. -/
def tf (a e : ℕ) : RatFunc ℚ := hU a e / hU a (e + 1) * (hL a (e + 1) / hL a e)

/-- `∏_{a ≤ i < b} g(i) / g(i + 1) = g(a) / g(b)`. -/
theorem prod_Ico_div_succ (g : ℕ → RatFunc ℚ) (hg : ∀ i, g i ≠ 0) {a b : ℕ} (hab : a ≤ b) :
    ∏ i ∈ Finset.Ico a b, g i / g (i + 1) = g a / g b := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (hg a)]
  | succ n hn ih =>
    rw [Finset.prod_Ico_succ_top hn, ih, div_mul_div_comm, mul_comm (g a),
      mul_div_mul_left _ _ (hg n)]

/-- For `p ≤ q`, the product of the telescoping factors `tf a e` over `p ≤ e < q` is
`h^*(a, p) / h^*(a, q) · h_*(a, q) / h_*(a, p)`. -/
theorem prod_Ico_tf (a p q : ℕ) (hpq : p ≤ q) :
    ∏ e ∈ Finset.Ico p q, tf a e = hU a p / hU a q * (hL a q / hL a p) := by
  unfold tf
  rw [Finset.prod_mul_distrib, prod_Ico_div_succ (hU a) (hU_ne_zero a) hpq]
  congr 1
  have h := prod_Ico_div_succ (fun e => (hL a e)⁻¹) (fun e => inv_ne_zero (hL_ne_zero a e)) hpq
  simp only [inv_div_inv] at h
  exact h

/-- At a pair `(i, j)` with `μ_i = a + c + 1` and `μ_j = c`, the factor is
`tf a (j - i - 1)`. -/
theorem fac_eq {μ lam : YoungDiagram} {i j c a : ℕ} (hij : i < j) (ha : μ.rowLen i = a + c + 1)
    (hii : lam.rowLen i = μ.rowLen i) (hμj : μ.rowLen j = c)
    (hlj : lam.rowLen j = μ.rowLen j + 1) :
    fac μ lam i j = tf a (j - i - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, j = e + i + 1 := ⟨j - i - 1, by omega⟩
  have h1 : μ.rowLen i - μ.rowLen (e + i + 1) = a + 1 := by omega
  have h2 : lam.rowLen i - lam.rowLen (e + i + 1) = a := by omega
  have h3 : e + i + 1 - i - 1 = e := by omega
  have h4 : e + i + 1 - i + 1 = e + 1 + 1 := by omega
  have h5 : e + i + 1 - i = e + 1 := by omega
  unfold fac tf
  rw [h1, h2, h3, h4, h5, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero (lin_ne_zero (a + 1) (e + 1) (Or.inl (Nat.succ_ne_zero e)))
      (lin_ne_zero a (e + 1) (Or.inl (Nat.succ_ne_zero e))))
      (mul_ne_zero (hU_ne_zero a (e + 1)) (hL_ne_zero a e))]
  unfold hU hL
  push_cast
  ring

/-- If `σ ⊆ τ`, then every row of `σ` is at most as long as the same row of `τ`. -/
theorem rowLen_le {σ τ : YoungDiagram} (h : σ ≤ τ) (i : ℕ) : σ.rowLen i ≤ τ.rowLen i := by
  by_contra hlt
  push_neg at hlt
  have h2 := mem_iff_lt_rowLen.1 (h (mem_iff_lt_rowLen.2 hlt))
  omega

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

/-- The cell `(i, j)` lies in `C_{τ/σ} - R_{τ/σ}` (`colNotRow`) if and only if it lies in `τ`,
column `j` of `σ` is shorter than column `j` of `τ`, and row `i` of `σ` is not shorter than row `i`
of `τ`. -/
theorem mem_colNotRow {σ τ : YoungDiagram} (i j : ℕ) :
    (i, j) ∈ colNotRow σ τ ↔
      j < τ.rowLen i ∧ σ.colLen j < τ.colLen j ∧ ¬ σ.rowLen i < τ.rowLen i := by
  unfold colNotRow
  simp only [Finset.mem_filter]
  rw [rowMeets_iff, colMeets_iff, mem_cells, mem_iff_lt_rowLen]

theorem jackBox_of_lt (σ : YoungDiagram) {i j : ℕ} (h : j < σ.rowLen i) :
    jackBox jackAlpha σ (i, j) =
      hL (σ.rowLen i - j - 1) (σ.colLen j - i - 1) /
        hU (σ.rowLen i - j - 1) (σ.colLen j - i - 1) := by
  rw [jackBox, if_pos ((mem_cells _).2 (mem_iff_lt_rowLen.2 h))]
  rfl

/-- The factor of `ψ'_{λ/μ}` at the cell `s`: `b_λ(s) / b_μ(s)` on `C_{λ/μ} - R_{λ/μ}`, and `1`
elsewhere. -/
def cf (μ lam : YoungDiagram) (s : ℕ × ℕ) : RatFunc ℚ :=
  if s ∈ colNotRow μ lam then jackBox jackAlpha lam s / jackBox jackAlpha μ s else 1

/-- For a vertical strip, the factors of the pairs `(i, j)` with `μ_j = c` multiply to the factor
of `ψ'_{λ/μ}` at the cell `(i, c)`. -/
theorem prod_pf {μ lam : YoungDiagram} (hle : μ ≤ lam) (hv : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1)
    (i c : ℕ) :
    ∏ j ∈ Finset.range lam.length, pf μ lam i c j = cf μ lam (i, c) := by
  unfold pf pg
  simp_rw [← ite_and]
  rw [← Finset.prod_filter]
  by_cases hs : (i, c) ∈ colNotRow μ lam
  · obtain ⟨hci, hcol, hrow⟩ := (mem_colNotRow i c).1 hs
    have hii : lam.rowLen i = μ.rowLen i := le_antisymm (not_lt.1 hrow) (rowLen_le hle i)
    have hcμ : c < μ.rowLen i := lt_of_lt_of_eq hci hii
    have hiμ : i < μ.colLen c := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hcμ)
    obtain ⟨a, ha⟩ : ∃ a, μ.rowLen i = a + c + 1 := ⟨μ.rowLen i - c - 1, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, μ.colLen c = p + (i + 1) := ⟨μ.colLen c - i - 1, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, lam.colLen c = q + (i + 1) := ⟨lam.colLen c - i - 1, by omega⟩
    have hcongr : ∀ j ∈ (Finset.range lam.length).filter (fun j => μ.rowLen j = c ∧ i < j ∧
        lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1),
        fac μ lam i j = tf a (j - i - 1) := by
      intro j hj
      obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hj
      exact fac_eq h2 ha h3 h1 h4
    have hfil : (Finset.range lam.length).filter (fun j => μ.rowLen j = c ∧ i < j ∧
        lam.rowLen i = μ.rowLen i ∧ lam.rowLen j = μ.rowLen j + 1) =
        Finset.Ico (p + (i + 1)) (q + (i + 1)) := by
      rw [← hp, ← hq]
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have e1 : (j, c) ∈ μ ↔ c < μ.rowLen j := mem_iff_lt_rowLen
      have e2 : (j, c) ∈ μ ↔ j < μ.colLen c := mem_iff_lt_colLen
      have e3 : (j, c) ∈ lam ↔ c < lam.rowLen j := mem_iff_lt_rowLen
      have e4 : (j, c) ∈ lam ↔ j < lam.colLen c := mem_iff_lt_colLen
      have hj := hv j
      have hcL : lam.colLen c ≤ lam.length := lam.colLen_anti 0 c (Nat.zero_le c)
      constructor
      · rintro ⟨-, h1, -, -, h4⟩
        constructor
        · by_contra hh
          push_neg at hh
          have := e1.1 (e2.2 hh)
          omega
        · exact e4.1 (e3.2 (by omega))
      · rintro ⟨h1, h2⟩
        have a1 : ¬ c < μ.rowLen j := fun hh => by
          have := e2.1 (e1.2 hh)
          omega
        have a2 : c < lam.rowLen j := e3.1 (e4.2 h2)
        exact ⟨by omega, by omega, by omega, hii, by omega⟩
    have hre : ∀ e ∈ Finset.Ico p q, tf a (e + (i + 1) - i - 1) = tf a e := fun e _ => by
      rw [show e + (i + 1) - i - 1 = e by omega]
    rw [Finset.prod_congr rfl hcongr, hfil, ← Finset.prod_Ico_add', Finset.prod_congr rfl hre,
      prod_Ico_tf a p q (by omega)]
    unfold cf
    rw [if_pos hs, jackBox_of_lt lam hci, jackBox_of_lt μ hcμ, hp, hq,
      show lam.rowLen i - c - 1 = a by omega, show μ.rowLen i - c - 1 = a by omega,
      show p + (i + 1) - i - 1 = p by omega, show q + (i + 1) - i - 1 = q by omega]
    have h1 := hU_ne_zero a p
    have h2 := hU_ne_zero a q
    have h3 := hL_ne_zero a p
    have h4 := hL_ne_zero a q
    field_simp
  · unfold cf
    rw [if_neg hs]
    refine Finset.prod_eq_one fun j hj => absurd ?_ hs
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hj
    have hji := lam.rowLen_anti i j h2.le
    rw [mem_colNotRow]
    refine ⟨by omega, ?_, by omega⟩
    have e1 : (j, c) ∈ μ ↔ c < μ.rowLen j := mem_iff_lt_rowLen
    have e2 : (j, c) ∈ μ ↔ j < μ.colLen c := mem_iff_lt_colLen
    have e3 : (j, c) ∈ lam ↔ c < lam.rowLen j := mem_iff_lt_rowLen
    have e4 : (j, c) ∈ lam ↔ j < lam.colLen c := mem_iff_lt_colLen
    have a1 : ¬ j < μ.colLen c := fun hh => by
      have := e1.1 (e2.2 hh)
      omega
    have a2 : j < lam.colLen c := e4.1 (e3.2 (by omega))
    omega

end Jack613Aux

open Jack613Aux in
/-- **Macdonald VI (6.13) = VI (6.24)(iv) at the Jack limit**: for `λ/μ` a vertical strip, the two
forms of `ψ'_{λ/μ}(α)` agree. -/
theorem jackVPieriCoeff613_eq {μ lam : YoungDiagram} (hle : μ ≤ lam)
    (hv : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1) :
    jackVPieriCoeff613 μ lam = jackVPieriCoeff jackAlpha μ lam := by
  have hlhs : jackVPieriCoeff613 μ lam = ∏ i ∈ Finset.range lam.length,
      ∏ c ∈ Finset.range (lam.rowLen 0 + 1), ∏ j ∈ Finset.range lam.length, pf μ lam i c j := by
    calc jackVPieriCoeff613 μ lam
        = ∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range lam.length, pg μ lam i j := by
          unfold jackVPieriCoeff613 pg
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
      _ = ∏ j ∈ Finset.range lam.length, ∏ i ∈ Finset.range lam.length,
            ∏ c ∈ Finset.range (lam.rowLen 0 + 1), pf μ lam i c j := by
          refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
          have hmem : μ.rowLen j ∈ Finset.range (lam.rowLen 0 + 1) := by
            have h1 := μ.rowLen_anti 0 j (Nat.zero_le j)
            have h2 := rowLen_le hle 0
            rw [Finset.mem_range]
            omega
          unfold pf
          rw [Finset.prod_ite_eq_of_mem _ _ _ hmem]
      _ = ∏ i ∈ Finset.range lam.length, ∏ j ∈ Finset.range lam.length,
            ∏ c ∈ Finset.range (lam.rowLen 0 + 1), pf μ lam i c j := Finset.prod_comm
      _ = _ := Finset.prod_congr rfl fun _ _ => Finset.prod_comm
  have hsub : colNotRow μ lam ⊆
      Finset.range lam.length ×ˢ Finset.range (lam.rowLen 0 + 1) := by
    rintro ⟨i, c⟩ hs
    obtain ⟨hci, -, -⟩ := (mem_colNotRow i c).1 hs
    have h1 : i < lam.length :=
      mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (lt_of_le_of_lt (Nat.zero_le c) hci))
    have h2 := lam.rowLen_anti 0 i (Nat.zero_le i)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hrhs : jackVPieriCoeff jackAlpha μ lam = ∏ i ∈ Finset.range lam.length,
      ∏ c ∈ Finset.range (lam.rowLen 0 + 1), cf μ lam (i, c) := by
    unfold jackVPieriCoeff
    calc ∏ s ∈ colNotRow μ lam, jackBox jackAlpha lam s / jackBox jackAlpha μ s
        = ∏ s ∈ (Finset.range lam.length ×ˢ Finset.range (lam.rowLen 0 + 1)) ∩ colNotRow μ lam,
            jackBox jackAlpha lam s / jackBox jackAlpha μ s := by
          rw [Finset.inter_eq_right.2 hsub]
      _ = ∏ s ∈ Finset.range lam.length ×ˢ Finset.range (lam.rowLen 0 + 1), cf μ lam s :=
          (Finset.prod_ite_mem _ _ _).symm
      _ = _ := Finset.prod_product _ _ _
  rw [hlhs, hrhs]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun c _ => prod_pf hle hv i c

end SymFun

end
