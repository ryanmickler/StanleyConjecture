import StanleyConj.MacDualPieri

/-!
# The horizontal Pieri formula from the vertical Pieri formula

This module proves that Macdonald's vertical Pieri formula VI (6.24)(iv)
(`macdonald1995_vi_eq_6_24_iv_vertical_pieri`) implies the horizontal Pieri formula VI (6.24)(i)
(`macdonald1995_vi_eq_6_24_i_horizontal_pieri`). This is `macHorizontalPieri_of_vertical`. The
argument is the proof of (i) from (iv) in VI (6.24), pp. 340–341.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter
VI: (6.13), p. 336, (6.22), (6.23), (6.24), pp. 340–341.

Notation: `σ` is the ring automorphism of `ℚ(q,t)` with `σ(q) = t⁻¹` and `σ(t) = q⁻¹` (`dualAut`),
and `ϖ` is the `σ`-semilinear duality of `MacDualPieri.lean` (`varpi`). In the lemmas on
`macBox`, `σ` is a partition. For natural numbers `a` and `l`,
`b(a, l) := (1 - q^a t^{l+1}) / (1 - q^{a+1} t^l)` (`MacDual.bN`). For a cell `s` and a
partition `λ`, `b_λ(s) := b(a_λ(s), l_λ(s))` if `s ∈ λ`, and `b_λ(s) := 1` otherwise (`macBox`,
`MWPairFormProof.lean`). `b_λ := c_λ / c'_λ` (`bNorm`). `ψ'_{λ/μ}` (`vPieriCoeff`) and
`φ_{λ/μ}` (`hPieriCoeff`) are the coefficients of the vertical and horizontal Pieri formulas,
Macdonald VI (6.13) and VI (6.24)(i).

Apply `ϖ` to the vertical Pieri formula at `(μ', r)` (`MacDual.mul_gFun_of_vertical`):
`P_μ g_r = Σ_κ σ(ψ'_{κ'/μ'}) (b_κ / b_μ) P_κ`, over the `κ` with `κ/μ` a horizontal `r`-strip.
The coefficient is `φ_{κ/μ}` by:
* `MacDual.dualAut_vPieriCoeff` (Macdonald VI (6.23) with (6.22)): `σ(ψ'_{κ'/μ'})` is the product
  of `b_μ(s) / b_κ(s)` over the cells `s` of `κ` in the columns that do not meet `κ/μ`. For a
  column `i` that does not meet `κ/μ` and a column `j > i` that does, the factor of VI (6.13) for
  the rows `i < j` of `κ'`, `μ'` is sent by `σ` to `b(j-i-1, l) / b(j-i, l)` with
  `l = μ'_i - μ'_j - 1`, and the product over the columns `j` of the cells of `κ/μ` in one row
  `r` is `b_μ(r, i) / b_κ(r, i)`;
* `b_κ / b_μ = Π_{s ∈ κ} b_κ(s) / b_μ(s)` (`MacDual.bNorm_eq_prod`).
-/

open MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacDual

open MacCongruence PairForm

/-- If `μ ⊆ λ`, every column of `μ` is at most as long as the same column of `λ`. -/
theorem colLen_le_of_le {μ lam : YoungDiagram} (h : μ ≤ lam) (j : ℕ) :
    μ.colLen j ≤ lam.colLen j := by
  by_contra hlt
  push_neg at hlt
  exact lt_irrefl _ (mem_iff_lt_colLen.1 (h (mem_iff_lt_colLen.2 hlt)))

/-- `b(a, l) = (1 - q^a t^{l+1}) / (1 - q^{a+1} t^l)` for natural numbers `a`, `l`. -/
def bN (a l : ℕ) : QQt :=
  (1 - macQ ^ a * macT ^ (l + 1)) / (1 - macQ ^ (a + 1) * macT ^ l)

/-- `b(a, l) ≠ 0` for natural numbers `a`, `l`. -/
theorem bN_ne_zero (a l : ℕ) : bN a l ≠ 0 :=
  div_ne_zero (one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero l)))
    (one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero a)))

/-- For a partition `σ` and a cell `s` of `σ`, `b_σ(s) = b(a_σ(s), l_σ(s))`. -/
theorem macBox_eq {σ : YoungDiagram} {s : ℕ × ℕ} (hs : s ∈ σ) :
    macBox σ s = bN (σ.arm s) (σ.leg s) := by
  unfold macBox macB bN
  rw [if_pos ((mem_cells _).2 hs),
    show ((σ.arm s : ℤ) + 1) = ((σ.arm s + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    zpow_natCast]

/-- For a partition `σ` and `s ∉ σ`, `b_σ(s) = 1`. -/
theorem macBox_of_not_mem {σ : YoungDiagram} {s : ℕ × ℕ} (hs : s ∉ σ) : macBox σ s = 1 := by
  unfold macBox
  rw [if_neg (fun h => hs ((mem_cells _).1 h))]

/-- `b_σ(s) ≠ 0` for every partition `σ` and every `s`. -/
theorem macBox_ne_zero (σ : YoungDiagram) (s : ℕ × ℕ) : macBox σ s ≠ 0 := by
  by_cases hs : s ∈ σ
  · rw [macBox_eq hs]; exact bN_ne_zero _ _
  · rw [macBox_of_not_mem hs]; exact one_ne_zero

/-- `b_λ = Π_{s ∈ λ} b_λ(s)`. -/
theorem bNorm_eq_prod (lam : YoungDiagram) : bNorm lam = ∏ s ∈ lam.cells, macBox lam s := by
  unfold bNorm macC
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun s hs => ?_
  rw [macBox_eq ((mem_cells _).1 hs)]
  rfl

/-- `σ(1 - q^x t^y) = -(1 - q^y t^x) / (q^y t^x)`. -/
theorem dualAut_one_sub (x y : ℕ) :
    dualAut (1 - macQ ^ x * macT ^ y) = -(1 - macQ ^ y * macT ^ x) / (macQ ^ y * macT ^ x) := by
  have hq : (macQ : QQt) ^ y ≠ 0 := pow_ne_zero _ macQ_ne_zero
  have ht : (macT : QQt) ^ x ≠ 0 := pow_ne_zero _ macT_ne_zero
  rw [map_sub, map_one, map_mul, map_pow, map_pow, dualAut_macQ, dualAut_macT, inv_pow, inv_pow]
  field_simp
  ring

/-- The image under `σ` of the factor of Macdonald VI (6.13) for `μ_i - μ_j = l + 1`,
`λ_i - λ_j = l` and `j - i = e + 1` is `b(e, l) / b(e + 1, l)`. -/
theorem dualAut_factor (l e : ℕ) :
    dualAut (((1 - macQ ^ (l + 1) * macT ^ e) * (1 - macQ ^ l * macT ^ (e + 1 + 1))) /
      ((1 - macQ ^ (l + 1) * macT ^ (e + 1)) * (1 - macQ ^ l * macT ^ (e + 1)))) =
      bN e l / bN (e + 1) l := by
  have hq : ∀ k : ℕ, (macQ : QQt) ^ k ≠ 0 := fun k => pow_ne_zero _ macQ_ne_zero
  have ht : ∀ k : ℕ, (macT : QQt) ^ k ≠ 0 := fun k => pow_ne_zero _ macT_ne_zero
  have h1 : (1 - macQ ^ e * macT ^ (l + 1) : QQt) ≠ 0 :=
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero l))
  have h2 : (1 - macQ ^ (e + 1) * macT ^ l : QQt) ≠ 0 :=
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero e))
  have h3 : (1 - macQ ^ (e + 1) * macT ^ (l + 1) : QQt) ≠ 0 :=
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero e))
  have h4 : (1 - macQ ^ (e + 1 + 1) * macT ^ l : QQt) ≠ 0 :=
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))
  rw [map_div₀, map_mul, map_mul, dualAut_one_sub, dualAut_one_sub, dualAut_one_sub,
    dualAut_one_sub]
  unfold bN
  have a1 := hq e
  have a4 := ht l
  have a6 := macQ_ne_zero
  have a7 := macT_ne_zero
  simp only [pow_succ] at h1 h2 h3 h4 ⊢
  generalize (macQ : QQt) ^ e = Q at *
  generalize (macT : QQt) ^ l = T at *
  generalize (macQ : QQt) = q at *
  generalize (macT : QQt) = t at *
  have b1 : -(1 - Q * q * (T * t)) ≠ 0 := neg_ne_zero.2 h3
  have b2 : -(1 - Q * q * T) ≠ 0 := neg_ne_zero.2 h2
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_eq, div_div_div_eq, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero (mul_ne_zero a1 (mul_ne_zero a4 a7))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero a1 a6) a6) a4)) (mul_ne_zero b1 b2))
    (mul_ne_zero h2 h3)]
  ring

/-- For `g : ℕ → ℚ(q,t)` with no zero value and `a ≤ U`,
`Π_{a ≤ i < U} g(i) / g(i + 1) = g(a) / g(U)`. -/
theorem prod_Ico_div_succ₀ (g : ℕ → QQt) (hg : ∀ x, g x ≠ 0) {a U : ℕ} (h : a ≤ U) :
    ∏ i ∈ Finset.Ico a U, g i / g (i + 1) = g a / g U := by
  induction U, h using Nat.le_induction with
  | base => simp [div_self (hg a)]
  | succ U hU ih => rw [Finset.prod_Ico_succ_top hU, ih, div_mul_div_cancel₀ (hg U)]

section strip

variable {μ κ : YoungDiagram}

/-- For a horizontal strip `κ/μ`, a column of `κ` has at most one cell more than in `μ`. -/
theorem colLen_le_succ_of_hstrip (hstrip : ∀ i, κ.rowLen (i + 1) ≤ μ.rowLen i) (j : ℕ) :
    κ.colLen j ≤ μ.colLen j + 1 := by
  by_contra hlt
  push_neg at hlt
  have h1 : (μ.colLen j + 1, j) ∈ κ := mem_iff_lt_colLen.2 hlt
  have h2 : j < μ.rowLen (μ.colLen j) := lt_of_lt_of_le (mem_iff_lt_rowLen.1 h1) (hstrip _)
  exact lt_irrefl _ (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h2))

/-- For a vertical strip `κ'/μ'`, `κ/μ` is a horizontal strip. -/
theorem hstrip_of_colLen_le_succ (hcol : ∀ j, κ.colLen j ≤ μ.colLen j + 1) (i : ℕ) :
    κ.rowLen (i + 1) ≤ μ.rowLen i := by
  by_contra hlt
  push_neg at hlt
  have h1 : (i + 1, μ.rowLen i) ∈ κ := mem_iff_lt_rowLen.2 hlt
  have h2 := mem_iff_lt_colLen.1 h1
  have h3 : ¬ (i, μ.rowLen i) ∈ μ := fun h => lt_irrefl _ (mem_iff_lt_rowLen.1 h)
  rw [mem_iff_lt_colLen] at h3
  have := hcol (μ.rowLen i)
  omega

/-- The cells of `κ` in a column that does not meet `κ/μ` are the cells `(r, i)` with
`κ'_i = μ'_i` and `r < μ'_i`. -/
theorem mem_filter_not_col (hle : μ ≤ κ) (p : ℕ × ℕ) :
    p ∈ κ.cells.filter (fun s => ¬ ∃ c ∈ κ.cells, c ∉ μ.cells ∧ c.2 = s.2) ↔
      p.2 ∈ (Finset.range (κ.rowLen 0)).filter (fun i => κ.colLen i = μ.colLen i) ∧
        p.1 ∈ Finset.range (μ.colLen p.2) := by
  obtain ⟨r, i⟩ := p
  simp only [Finset.mem_filter, mem_cells, Finset.mem_range, not_exists, not_and, Prod.forall]
  constructor
  · rintro ⟨hmem, hno⟩
    have hi : i < κ.rowLen 0 :=
      mem_iff_lt_rowLen.1 (κ.up_left_mem (Nat.zero_le r) le_rfl hmem)
    have hcol : κ.colLen i = μ.colLen i := by
      apply le_antisymm _ (colLen_le_of_le hle i)
      by_contra hlt
      push_neg at hlt
      exact hno (μ.colLen i) i (mem_iff_lt_colLen.2 hlt)
        (fun h => lt_irrefl _ (mem_iff_lt_colLen.1 h)) rfl
    exact ⟨⟨hi, hcol⟩, by rw [← hcol]; exact mem_iff_lt_colLen.1 hmem⟩
  · rintro ⟨⟨_, hcol⟩, hr⟩
    refine ⟨hle (mem_iff_lt_colLen.2 hr), fun x j hx hxμ hj => ?_⟩
    subst hj
    have h1 := mem_iff_lt_colLen.1 hx
    rw [mem_iff_lt_colLen] at hxμ
    omega

/-- Let `μ ⊆ κ` with `κ/μ` a horizontal strip, and let column `i` have the same height in μ and κ.
Then the product, over the columns `j > i` of κ that grow by one, of
`b(j - i - 1, μ'_i - μ'_j - 1)/b(j - i, μ'_i - μ'_j - 1)` equals `∏_{r < μ'_i} b_μ(r, i)/b_κ(r, i)`.
Here `μ'_j` is the height of column `j` of μ, and `b(a, l)` is as in the module notation
(`MacDual.bN`). The new cell of column
`j` is in row `r := μ'_j`, and the factor of `j` is the ratio of `b(a, l)` at `a = j - i - 1` and at
`a = j - i`, where `l = μ'_i - r - 1` is the leg of the cell `(r, i)`. The new cells of row `r` are
in the columns `μ_r, …, κ_r - 1`, so their factors telescope to `b_μ(r, i)/b_κ(r, i)`. This is the
calculation for a column that does not meet `κ/μ` in the proof of `MacDual.dualAut_vPieriCoeff`,
Macdonald VI (6.23) with (6.22). -/
theorem hstrip_unchanged_column (hle : μ ≤ κ)
    (hstrip : ∀ i, κ.rowLen (i + 1) ≤ μ.rowLen i) {i : ℕ} (hci : κ.colLen i = μ.colLen i) :
    (∏ j ∈ (Finset.range (κ.rowLen 0)).filter
      (fun j => i < j ∧ κ.colLen j = μ.colLen j + 1),
      bN (j - i - 1) (μ.colLen i - μ.colLen j - 1) / bN (j - i) (μ.colLen i - μ.colLen j - 1)) =
      ∏ r ∈ Finset.range (μ.colLen i), macBox μ (r, i) / macBox κ (r, i) := by
  let n := κ.rowLen 0
  have hcle1 := colLen_le_succ_of_hstrip hstrip
  have hrle := rowLen_le_of_le' hle
  let Gf (i j : ℕ) := bN (j - i - 1) (μ.colLen i - μ.colLen j - 1) /
    bN (j - i) (μ.colLen i - μ.colLen j - 1)
  have hset : (Finset.range n).filter (fun j => i < j ∧ κ.colLen j = μ.colLen j + 1) =
      (Finset.range (μ.colLen i)).biUnion fun r =>
        Finset.Ico (μ.rowLen r) (κ.rowLen r) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨_, hij, hcj⟩
      refine ⟨μ.colLen j, ?_, ?_, ?_⟩
      · have h1 := μ.colLen_anti i j hij.le
        have h2 := κ.colLen_anti i j hij.le
        omega
      · by_contra hlt
        push_neg at hlt
        exact lt_irrefl _ (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hlt))
      · exact mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (by omega))
    · rintro ⟨r, hr, h1, h2⟩
      have hri : i < μ.rowLen r := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 hr)
      have hjn : j < n := lt_of_lt_of_le h2 (κ.rowLen_anti 0 r (Nat.zero_le r))
      have h3 : r < κ.colLen j := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h2)
      have h4 : ¬ r < μ.colLen j := fun h =>
        absurd (mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)) (by omega)
      have := hcle1 j
      exact ⟨hjn, by omega, by omega⟩
  rw [hset, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hri : i < μ.rowLen r := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 hr)
    have hmemμ : (r, i) ∈ μ := mem_iff_lt_colLen.2 hr
    have hmemκ : (r, i) ∈ κ := hle hmemμ
    set l := μ.colLen i - r - 1 with hl
    have hcongr : ∀ j ∈ Finset.Ico (μ.rowLen r) (κ.rowLen r),
        Gf i j = (fun x => bN (x - i - 1) l) j / (fun x => bN (x - i - 1) l) (j + 1) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have h3 : r < κ.colLen j := mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 hj.2)
      have h4 : ¬ r < μ.colLen j := fun h =>
        absurd (mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h)) (by omega)
      have h5 := hcle1 j
      have h6 : μ.colLen j = r := by omega
      simp only [Gf, h6]
      rw [show j + 1 - i - 1 = j - i by omega]
    rw [Finset.prod_congr rfl hcongr,
      prod_Ico_div_succ₀ (fun x => bN (x - i - 1) l) (fun x => bN_ne_zero _ _) (hrle r),
      macBox_eq hmemμ, macBox_eq hmemκ]
    simp only [arm, leg, hci, hl]
  · intro r hr r' hr' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj hj'
    rw [Finset.mem_Ico] at hj hj'
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := κ.rowLen_anti (r + 1) r' h
      have h2 := hstrip r
      omega
    · have h1 := κ.rowLen_anti (r' + 1) r h
      have h2 := hstrip r'
      omega

/-- **Macdonald VI (6.23) with (6.22).** For a horizontal strip `κ/μ`, the image under `σ` of
`ψ'_{κ'/μ'}` (VI (6.13)) is the product of `b_μ(s) / b_κ(s)` over the cells `s` of `κ` in the
columns that do not meet `κ/μ`. -/
theorem dualAut_vPieriCoeff (hle : μ ≤ κ) (hstrip : ∀ i, κ.rowLen (i + 1) ≤ μ.rowLen i) :
    dualAut (vPieriCoeff μ.transpose κ.transpose) =
      ∏ s ∈ κ.cells.filter (fun s => ¬ ∃ c ∈ κ.cells, c ∉ μ.cells ∧ c.2 = s.2),
        macBox μ s / macBox κ s := by
  classical
  set n := κ.rowLen 0 with hn
  have hcle : ∀ j, μ.colLen j ≤ κ.colLen j := colLen_le_of_le hle
  have hcle1 : ∀ j, κ.colLen j ≤ μ.colLen j + 1 := colLen_le_succ_of_hstrip hstrip
  -- the factor for the columns `i < j`
  set Gf : ℕ → ℕ → QQt := fun i j =>
    bN (j - i - 1) (μ.colLen i - μ.colLen j - 1) / bN (j - i) (μ.colLen i - μ.colLen j - 1)
    with hGf
  have hlen : κ.transpose.length = n := by
    show κ.transpose.colLen 0 = κ.rowLen 0
    rw [colLen_transpose]
  -- Step 1: the image of each factor
  have step1 : dualAut (vPieriCoeff μ.transpose κ.transpose) =
      ∏ j ∈ Finset.range n, ∏ i ∈ (Finset.range j).filter
        (fun i => κ.colLen i = μ.colLen i ∧ κ.colLen j = μ.colLen j + 1), Gf i j := by
    unfold vPieriCoeff
    rw [map_prod, hlen]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_prod]
    simp only [rowLen_transpose]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨hij, hci, hcj⟩ := Finset.mem_filter.1 hi
    rw [Finset.mem_range] at hij
    have hanti := κ.colLen_anti i j hij.le
    obtain ⟨l, hl⟩ : ∃ l, μ.colLen i - μ.colLen j = l + 1 :=
      ⟨μ.colLen i - μ.colLen j - 1, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, j - i = e + 1 := ⟨j - i - 1, by omega⟩
    have h1 : κ.colLen i - κ.colLen j = l := by omega
    rw [hl, h1, he, hGf]
    simp only [hl, he, Nat.add_sub_cancel]
    exact dualAut_factor l e
  -- Step 2: exchange the two products
  have step2 : ∏ j ∈ Finset.range n, ∏ i ∈ (Finset.range j).filter
        (fun i => κ.colLen i = μ.colLen i ∧ κ.colLen j = μ.colLen j + 1), Gf i j =
      ∏ i ∈ (Finset.range n).filter (fun i => κ.colLen i = μ.colLen i),
        ∏ j ∈ (Finset.range n).filter (fun j => i < j ∧ κ.colLen j = μ.colLen j + 1),
          Gf i j := by
    refine Finset.prod_comm' fun j i => ?_
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨hj, hij, hci, hcj⟩
      exact ⟨⟨hj, hij, hcj⟩, hij.trans hj, hci⟩
    · rintro ⟨⟨hj, hij, hcj⟩, _, hci⟩
      exact ⟨hj, hij, hci, hcj⟩
  -- Step 3: the columns `j > i` that meet the strip, row by row
  have step3 : ∀ i ∈ (Finset.range n).filter (fun i => κ.colLen i = μ.colLen i),
      ∏ j ∈ (Finset.range n).filter (fun j => i < j ∧ κ.colLen j = μ.colLen j + 1), Gf i j =
        ∏ r ∈ Finset.range (μ.colLen i), macBox μ (r, i) / macBox κ (r, i) := by
    intro i hi
    exact hstrip_unchanged_column hle hstrip (Finset.mem_filter.1 hi).2
  rw [step1, step2, Finset.prod_congr rfl step3]
  symm
  exact Finset.prod_finset_product_right _ _ _ (mem_filter_not_col hle)

/-- **The coefficient identity** (Macdonald VI (6.24), proof): for a horizontal strip `κ/μ`,
`σ(ψ'_{κ'/μ'}) b_κ / b_μ = φ_{κ/μ}`. -/
theorem dualAut_vPieriCoeff_mul (hle : μ ≤ κ) (hstrip : ∀ i, κ.rowLen (i + 1) ≤ μ.rowLen i) :
    dualAut (vPieriCoeff μ.transpose κ.transpose) * (bNorm κ / bNorm μ) = hPieriCoeff μ κ := by
  classical
  have hμ : bNorm μ = ∏ s ∈ κ.cells, macBox μ s := by
    rw [bNorm_eq_prod]
    refine Finset.prod_subset (fun s hs => (mem_cells _).2 (hle ((mem_cells _).1 hs)))
      fun s _ hs => ?_
    exact macBox_of_not_mem fun h => hs ((mem_cells _).2 h)
  have hsplit : bNorm κ / bNorm μ = hPieriCoeff μ κ *
      ∏ s ∈ κ.cells.filter (fun s => ¬ ∃ c ∈ κ.cells, c ∉ μ.cells ∧ c.2 = s.2),
        macBox κ s / macBox μ s := by
    rw [hμ, bNorm_eq_prod, ← Finset.prod_div_distrib, hPieriCoeff,
      Finset.prod_filter_mul_prod_filter_not]
  rw [dualAut_vPieriCoeff hle hstrip, hsplit, mul_comm, mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one, mul_one]
  intro s _
  have h1 := macBox_ne_zero μ s
  have h2 := macBox_ne_zero κ s
  field_simp

end strip

end MacDual

/-
Proof (Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., VI (6.24), pp. 340--341,
with (5.1), (6.19)--(6.23)).

Write $\sigma$ for the automorphism $q\mapsto t^{-1}$, $t\mapsto q^{-1}$ of $\mathbb Q(q,t)$ and
$\varpi$ for the $\sigma$-semilinear ring automorphism of $\Lambda$ with
$\varpi(p_k)=\gamma_k p_k$, $\gamma_k=(1-t^{-k})/(1-q^k)$. The book uses $\omega_{q,t}$ and the
exchange of $q$ and $t$ (VI (5.1)). Here the same duality is taken in the form $\varpi$, which
the library has from Okounkov's duality (`varpi_macJ`). This is the one departure in the setup.

Step 1. $\varpi(e_n)=(-t)^{-n}g_n(q,t)$ (`MacDual.varpi_eFun`). By induction on $n$ from Newton's
recursion $n e_n=\sum_{r=1}^{n}(-1)^{r-1}p_re_{n-r}$ and VI (2.8)--(2.9),
$n g_n=\sum_{r=1}^{n}\frac{1-t^r}{1-q^r}p_rg_{n-r}$, since
$\gamma_r=-t^{-r}\frac{1-t^r}{1-q^r}$.

Step 2. $\varpi(P_\tau)=(-t)^{-|\tau|}b_{\tau'}P_{\tau'}$ with $b_\lambda=c_\lambda/c'_\lambda$
(`MacDual.varpi_macP`; VI (5.1) with (6.19)). From $\varpi(J_\tau)=e_\tau J_{\tau'}$
(`varpi_macJ`), $J_\tau=c_\tau P_\tau$ and
$\sigma(c_\tau)=(-t)^{|\tau|}e_\tau c'_{\tau'}$ (`MacNorm.dualAut_macC`).

Step 3. Apply $\varpi$ to VI (6.24)(iv) for $(\mu',r)$,
$P_{\mu'}e_r=\sum_\lambda\psi'_{\lambda/\mu'}P_\lambda$:
\[ P_\mu g_r=\sum_{\lambda}\sigma(\psi'_{\lambda/\mu'})\,\frac{b_{\lambda'}}{b_\mu}\,P_{\lambda'}
   \qquad\text{(`MacDual.mul_gFun\_of\_vertical`)} . \]
$\lambda/\mu'$ is a vertical $r$-strip exactly when $\kappa/\mu$, $\kappa=\lambda'$, is a
horizontal $r$-strip (`colLen_le_succ_of_hstrip`, `hstrip_of_colLen_le_succ`).

Step 4 (VI (6.23) and (6.22)). For a horizontal strip $\kappa/\mu$ let $C$ be the set of columns
that meet it. In VI (6.13) for $\psi'_{\kappa'/\mu'}$ the pairs are the columns $i<j$ with
$i\notin C$, $j\in C$, and with $l=\mu'_i-\mu'_j-1$, $d=j-i$ the factor is
$\frac{(1-q^{l+1}t^{d-1})(1-q^{l}t^{d+1})}{(1-q^{l+1}t^{d})(1-q^{l}t^{d})}$. Its image under
$\sigma$ is $b(d-1,l)/b(d,l)$, $b(a,l)=\frac{1-q^at^{l+1}}{1-q^{a+1}t^l}$
(`dualAut_factor`). For $i\notin C$, the columns $j>i$ in $C$ are the disjoint union over the
rows $r<\mu'_i$ of the intervals $[\mu_r,\kappa_r)$, on which $\mu'_j=r$, and
\[ \prod_{j=\mu_r}^{\kappa_r-1}\frac{b(j-i-1,l)}{b(j-i,l)}
   =\frac{b(\mu_r-i-1,l)}{b(\kappa_r-i-1,l)}=\frac{b_\mu(r,i)}{b_\kappa(r,i)},
   \qquad l=\mu'_i-r-1 . \]
So $\sigma(\psi'_{\kappa'/\mu'})=\prod_{s\in\kappa,\ \mathrm{col}(s)\notin C}b_\mu(s)/b_\kappa(s)$
(`dualAut_vPieriCoeff`). The book proves (6.23) with the additive map $L$ of (6.12). Here the
product over $j$ is telescoped directly.

Step 5. $b_\kappa/b_\mu=\prod_{s\in\kappa}b_\kappa(s)/b_\mu(s)$ with $b_\mu(s)=1$ for
$s\notin\mu$ (VI (6.19), (6.20); `bNorm_eq_prod`). Multiplying with Step 4 leaves the product over
the cells of $\kappa$ in the columns of $C$, which is $\varphi_{\kappa/\mu}$ of VI (6.24)(i)
(`dualAut_vPieriCoeff_mul`).
-/
/-- **The horizontal Pieri formula from the vertical one** (Macdonald VI (6.24), proof of (i)
from (iv)): the vertical Pieri formula VI (6.24)(iv)
(`macdonald1995_vi_eq_6_24_iv_vertical_pieri`) implies the horizontal Pieri formula VI (6.24)(i)
(`macdonald1995_vi_eq_6_24_i_horizontal_pieri`). -/
theorem macHorizontalPieri_of_vertical (hV : macdonald1995_vi_eq_6_24_iv_vertical_pieri) : macdonald1995_vi_eq_6_24_i_horizontal_pieri := by
  classical
  have mem_partitionsOf := @PairForm.mem_partitionsOf
  intro P hP μ r hr
  have h := hV P hP μ.transpose r hr
  have hs : ∀ lam ∈ vStrips μ.transpose r, lam.size = μ.size + r := by
    intro lam hlam
    rw [vStrips, Finset.mem_filter, mem_partitionsOf, MacCongruence.size_transpose'] at hlam
    exact hlam.1
  rw [MacDual.mul_gFun_of_vertical hP hs h]
  refine Finset.sum_nbij' YoungDiagram.transpose YoungDiagram.transpose ?_ ?_
    (fun _ _ => YoungDiagram.transpose_transpose _)
    (fun _ _ => YoungDiagram.transpose_transpose _) ?_
  · intro lam hlam
    rw [vStrips, Finset.mem_filter, mem_partitionsOf, MacCongruence.size_transpose'] at hlam
    obtain ⟨hsz, hle, hcol⟩ := hlam
    rw [hStrips, Finset.mem_filter, mem_partitionsOf, MacCongruence.size_transpose']
    refine ⟨hsz, YoungDiagram.le_of_transpose_le hle, ?_⟩
    refine MacDual.hstrip_of_colLen_le_succ fun j => ?_
    have := hcol j
    rw [rowLen_transpose] at this
    rwa [colLen_transpose]
  · intro κ hκ
    rw [hStrips, Finset.mem_filter, mem_partitionsOf] at hκ
    obtain ⟨hsz, hle, hstrip⟩ := hκ
    rw [vStrips, Finset.mem_filter, mem_partitionsOf, MacCongruence.size_transpose',
      MacCongruence.size_transpose']
    refine ⟨hsz, transpose_le_iff.2 hle, fun j => ?_⟩
    rw [rowLen_transpose, rowLen_transpose]
    exact MacDual.colLen_le_succ_of_hstrip hstrip j
  · intro lam hlam
    rw [vStrips, Finset.mem_filter, mem_partitionsOf] at hlam
    obtain ⟨_, hle, hcol⟩ := hlam
    have hle' : μ ≤ lam.transpose := YoungDiagram.le_of_transpose_le hle
    have hstrip : ∀ i, lam.transpose.rowLen (i + 1) ≤ μ.rowLen i :=
      MacDual.hstrip_of_colLen_le_succ fun j => by
        have := hcol j
        rw [rowLen_transpose] at this
        rwa [colLen_transpose]
    have h1 := MacDual.dualAut_vPieriCoeff_mul hle' hstrip
    rw [YoungDiagram.transpose_transpose] at h1
    rw [h1]

end
