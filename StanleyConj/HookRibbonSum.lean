import StanleyConj.HookRibbonFactor

/-!
# The integral form of a hook as an alternating sum

We prove the expansion `HookSum`:

`J_{(r+1,1^l)} = ∏_{i=1}^{r} (1 - q^i) ∏_{i=1}^{l} (1 - t^i)
  ∑_{i=0}^{r} (-1)^i (1 - q^{r-i} t^{l+1+i}) e_{l+1+i} g_{r-i}`,

and deduce the ribbon factorization `RibbonFactorizationExpansion` for every hook input
without hypotheses.

**Proof.** The coefficient of `P_λ` on the right side is the alternating combination of double
Pieri sums for `λ/∅` (`hookPieriSum`). A diagram `λ` has at most one component as a skew diagram
over `∅`. So the combination is zero unless its rank is zero, and then `λ` is the hook
(`eq_hookShape_of_ne`). At the hook only the term `i = 0` remains, and the path formula gives its
value.

This expansion is equation (1) of Codex's `bdd_hook_ribbons.md` (12 December 2026, `52e4bc7`) in
the dual form, and a form of it with the complementary range of the index is equation (hook) of
the unpublished manuscript on Schubert contributions of hooks. The proof there uses a recursion
for the first column. The proof here is by Claude, 23 December 2026.
-/

open YoungDiagram Finset

noncomputable section

namespace SymFun.HookRibbon

variable {ν ρ lam : YoungDiagram}

/-! ### The Pieri expansion -/

/-- The expansion of `P_ν e_s g_j` in the Macdonald functions, with the double Pieri sums as
coefficients. -/
theorem mul_eFun_mul_gFun {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (ν : YoungDiagram) (s j : ℕ) :
    P ν * eFun s * gFun macQ macT j =
      ∑ lam ∈ partitionsOf (ν.size + s + j), pieriSum ν lam s j • P lam := by
  classical
  rw [mul_eFun hP, sum_mul]
  simp_rw [smul_mul_assoc, mul_gFun hP, smul_sum, smul_smul, pieriSum, sum_smul]
  refine sum_comm' fun ρ lam => ?_
  rw [mem_filter, PairForm.mem_partitionsOf]
  constructor
  · intro h
    have h1 := (mem_vStrips.mp h.1).1
    have h2 := (mem_hStrips.mp h.2).1
    exact ⟨h, by omega⟩
  · exact fun h => h.1

/-- The Macdonald function of the empty diagram is one. -/
theorem macP_bot {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) : P ⊥ = 1 := by
  have h : (⊥ : YoungDiagram) = rect 1 0 := by
    refine eq_of_rowLen fun i => ?_
    rw [rowLen_rect, ite_eq_right (Nat.not_lt_zero i)]
    exact Nat.le_zero.mp (not_lt.mp fun h => YoungDiagram.notMem_bot _ (mem_iff_lt_rowLen.mpr h))
  rw [h, IsOrthoTriangular.one_column_eq_e hP, eFun_zero]

/-! ### The rows of a hook -/

private theorem mem_hook {r l i c : ℕ} :
    (i, c) ∈ hookShape r l ↔ (i < l + 1 ∧ c < r + 1) ∧ (i = 0 ∨ c = 0) := by
  rw [← mem_cells]
  simp [hookShape]

private theorem rowLen_of_mem {σ : YoungDiagram} {i m : ℕ} (h : ∀ c, (i, c) ∈ σ ↔ c < m) :
    σ.rowLen i = m := by
  have h1 := h m
  have h2 := h (σ.rowLen i)
  rw [mem_iff_lt_rowLen] at h1 h2
  omega

private theorem colLen_of_mem {σ : YoungDiagram} {c m : ℕ} (h : ∀ i, (i, c) ∈ σ ↔ i < m) :
    σ.colLen c = m := by
  have h1 := h m
  have h2 := h (σ.colLen c)
  rw [mem_iff_lt_colLen] at h1 h2
  omega

private theorem hook_row_zero (r l : ℕ) : (hookShape r l).rowLen 0 = r + 1 :=
  rowLen_of_mem fun c => by rw [mem_hook]; omega

private theorem hook_row_succ {r l i : ℕ} (hi : i < l) : (hookShape r l).rowLen (i + 1) = 1 :=
  rowLen_of_mem fun c => by rw [mem_hook]; omega

private theorem hook_row_out {r l i : ℕ} (hi : l < i) : (hookShape r l).rowLen i = 0 :=
  rowLen_of_mem fun c => by rw [mem_hook]; omega

private theorem hook_col_zero (r l : ℕ) : (hookShape r l).colLen 0 = l + 1 :=
  colLen_of_mem fun i => by rw [mem_hook]; omega

private theorem hook_col_succ {r l c : ℕ} (hc : c < r) : (hookShape r l).colLen (c + 1) = 1 :=
  colLen_of_mem fun i => by rw [mem_hook]; omega

/-- A product over the cells of a hook: the corner, the rest of the row and the rest of the
column. -/
theorem prod_hookShape (r l : ℕ) (f : ℕ × ℕ → QQt) :
    ∏ s ∈ (hookShape r l).cells, f s =
      f (0, 0) * (∏ c ∈ range r, f (0, c + 1)) * ∏ i ∈ range l, f (i + 1, 0) := by
  have h : (hookShape r l).cells = insert (0, 0)
      ((range r).image (fun c => (0, c + 1)) ∪ (range l).image fun i => (i + 1, 0)) := by
    ext ⟨i, c⟩
    rw [mem_cells, mem_hook]
    simp only [mem_insert, mem_union, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, rfl | rfl⟩
      · rcases Nat.eq_zero_or_pos c with rfl | hc
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨c - 1, by omega, rfl, by omega⟩)
      · rcases Nat.eq_zero_or_pos i with rfl | hi
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨i - 1, by omega, by omega, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨d, hd, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩) <;> omega
  have h1 : (0, 0) ∉ (range r).image (fun c => (0, c + 1)) ∪ (range l).image fun i => (i + 1, 0) := by
    simp
  have h2 : Disjoint ((range r).image fun c => (0, c + 1)) ((range l).image fun i => (i + 1, 0)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨c, -, rfl⟩ := mem_image.mp hx
    obtain ⟨i, -, h⟩ := mem_image.mp hy
    simp at h
  rw [h, prod_insert h1, prod_union h2, prod_image fun a _ b _ h => by simpa using h,
    prod_image fun a _ b _ h => by simpa using h, mul_assoc]

/-! ### The case of the empty diagram -/

private theorem row_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  Nat.le_zero.mp (not_lt.mp fun h => YoungDiagram.notMem_bot _ (mem_iff_lt_rowLen.mpr h))

private theorem col_bot (c : ℕ) : (⊥ : YoungDiagram).colLen c = 0 :=
  Nat.le_zero.mp (not_lt.mp fun h => YoungDiagram.notMem_bot _ (mem_iff_lt_colLen.mpr h))

private theorem size_bot : (⊥ : YoungDiagram).size = 0 := rfl

private theorem row_pos_iff (σ : YoungDiagram) (i : ℕ) : 0 < σ.rowLen i ↔ i < σ.length :=
  (lt_col_iff_lt_row σ i 0).symm

/-- Over the empty diagram every row of `λ` is active. -/
theorem actRows_bot (lam : YoungDiagram) : actRows ⊥ lam = range lam.length := by
  ext i
  rw [mem_actRows, row_bot, mem_range, row_pos_iff]

/-- Over the empty diagram the only top row is the last row of `λ`. -/
theorem card_tops_bot (lam : YoungDiagram) : (tops ⊥ lam).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  rw [mem_tops, row_bot, row_pos_iff] at hi hj
  have h1 := mt (row_pos_iff lam (i + 1)).mpr (by omega)
  have h2 := mt (row_pos_iff lam (j + 1)).mpr (by omega)
  omega

/-- **Over the empty diagram only the hook occurs.** -/
theorem eq_hookShape_of_ne {r l : ℕ} (hne : hookPieriSum r l ⊥ lam ≠ 0) : lam = hookShape r l := by
  obtain ⟨hrib, hsize⟩ := of_hookPieriSum_ne hne
  have hc : (actRows ⊥ lam).card = lam.length := by rw [actRows_bot, card_range]
  have hl : l < lam.length := by
    by_contra hl
    exact hne (hookPieriSum_eq_zero_of_card_le (by omega))
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hl)
  have hlen : lam.length = l + 1 := by
    by_contra hlen
    refine hne ?_
    rw [hookPieriSum_eq hrib hsize (a := a) (by omega),
      activeSum_eq_zero_of_le physicalNodes.distinct
        ((card_tops_bot lam).trans (by omega)), mul_zero]
  have hone (i : ℕ) (hi : i < l) : lam.rowLen (i + 1) = 1 := by
    have h1 := hrib.step i
    have h2 := (row_pos_iff lam (i + 1)).mpr (by omega)
    rw [row_bot] at h1
    omega
  have hzero : lam.rowLen 0 = r + 1 := by
    have h1 := YoungDiagram.size_eq_sum_range lam (n := lam.length) le_rfl
    rw [hlen, sum_range_succ', sum_congr rfl fun i hi => hone i (mem_range.mp hi), sum_const,
      card_range, smul_eq_mul, mul_one, hsize, size_bot] at h1
    omega
  refine eq_of_rowLen fun i => ?_
  rcases Nat.lt_or_ge l i with hi | hi
  · rw [hook_row_out hi]
    have := mt (row_pos_iff lam i).mp (by omega)
    omega
  · rcases i with _ | i
    · rw [hzero, hook_row_zero]
    · rw [hone i (by omega), hook_row_succ (by omega)]

private theorem size_hook (r l : ℕ) : (hookShape r l).size = r + l + 1 := by
  have h : (hookShape r l).length = l + 1 := hook_col_zero r l
  rw [YoungDiagram.size_eq_sum_range _ (n := l + 1) h.le, sum_range_succ',
    sum_congr rfl fun i hi => hook_row_succ (mem_range.mp hi), sum_const, card_range, smul_eq_mul,
    mul_one, hook_row_zero]
  omega

/-- The factor `pathBase` of a hook over the empty diagram. -/
private theorem pathBase_hook (r l : ℕ) :
    pathBase ⊥ (hookShape r l) = ∏ c ∈ range r, MacDual.bN (r - 1 - c) 0 := by
  have hlink (c : ℕ) : c ∈ linkCols ⊥ (hookShape r l) ↔ c ≠ 0 ∧ 0 < (hookShape r l).colLen c := by
    rw [mem_linkCols, col_bot]
  have hact (i : ℕ) (hi : i < l + 1) : i ∈ actRows ⊥ (hookShape r l) := by
    rw [actRows_bot, mem_range]
    exact hi.trans_eq (hook_col_zero r l).symm
  have hz (i : ℕ) (hi : i < l + 1) : ¬ OutMark ⊥ (hookShape r l) i 0 := by
    rintro (h | h)
    · exact ((hlink 0).mp h).1 rfl
    · exact h.2 (hact i hi)
  rw [pathBase_eq_cells bot_le, show (⊥ : YoungDiagram).cells = ∅ from rfl, prod_empty, div_one,
    prod_hookShape, ite_eq_right (hz 0 (Nat.succ_pos l)), one_mul,
    prod_eq_one (s := range l) fun i hi => ite_eq_right (hz (i + 1) (by
      have := mem_range.mp hi; omega)), mul_one]
  refine prod_congr rfl fun c hc => ?_
  have hc' := mem_range.mp hc
  have hcol := hook_col_succ (l := l) hc'
  have hm : OutMark ⊥ (hookShape r l) 0 (c + 1) :=
    Or.inl ((hlink _).mpr ⟨Nat.succ_ne_zero c, by omega⟩)
  refine (ite_eq_left hm).trans ?_
  rw [bx_of_lt (by rw [hook_row_zero]; omega), hook_row_zero, hcol]
  congr 1
  omega

/-- The lower hooks of `(r+1, 1^l)`. -/
private theorem macC_hook (r l : ℕ) :
    macC macQ macT (hookShape r l) = (1 - macQ ^ r * macT ^ (l + 1)) *
      (∏ c ∈ range r, (1 - macQ ^ (r - 1 - c) * macT)) * ∏ i ∈ range l, (1 - macT ^ (l - 1 - i + 1)) := by
  rw [macC, prod_hookShape]
  congr 1
  · congr 1
    · simp [macLower, YoungDiagram.arm, YoungDiagram.leg, hook_row_zero, hook_col_zero]
    · refine prod_congr rfl fun c hc => ?_
      rw [macLower, YoungDiagram.arm, YoungDiagram.leg]
      simp only [hook_row_zero, hook_col_succ (mem_range.mp hc)]
      rw [show r + 1 - (c + 1) - 1 = r - 1 - c by omega]
      simp
  · refine prod_congr rfl fun i hi => ?_
    rw [macLower, YoungDiagram.arm, YoungDiagram.leg]
    simp only [hook_col_zero, hook_row_succ (mem_range.mp hi)]
    rw [show l + 1 - (i + 1) - 1 = l - 1 - i by omega]
    simp

/-- The value of the alternating combination at the hook over the empty diagram. -/
theorem hookScalar_mul_hookPieriSum (r l : ℕ) :
    hookScalar r l * hookPieriSum r l ⊥ (hookShape r l) = macC macQ macT (hookShape r l) := by
  have hrib : Rib ⊥ (hookShape r l) := by
    refine ⟨bot_le, fun i => ?_⟩
    rw [row_bot]
    rcases Nat.lt_or_ge i l with hi | hi
    · rw [hook_row_succ hi]
    · rw [hook_row_out (by omega)]
      exact Nat.zero_le _
  have hsize : (hookShape r l).size = (⊥ : YoungDiagram).size + (l + 1) + r := by
    rw [size_hook, size_bot]
    omega
  have hcard : 0 + (l + 1) = (actRows ⊥ (hookShape r l)).card := by
    rw [actRows_bot, card_range, zero_add]
    exact (hook_col_zero r l).symm
  have hD := pow_mul_nodeProd hrib (s := l + 1) (j := r) (d := 0) (by omega) hsize
  have hr : ∏ i ∈ range r, (1 - macQ ^ (i + 1)) = ∏ c ∈ range r, (1 - macQ ^ (r - 1 - c + 1)) :=
    (prod_range_reflect (fun i => 1 - macQ ^ (i + 1)) r).symm
  have hl : ∏ i ∈ range l, (1 - macT ^ (i + 1)) = ∏ c ∈ range l, (1 - macT ^ (l - 1 - c + 1)) :=
    (prod_range_reflect (fun i => 1 - macT ^ (i + 1)) l).symm
  have hb : (∏ c ∈ range r, (1 - macQ ^ (r - 1 - c + 1))) * ∏ c ∈ range r, MacDual.bN (r - 1 - c) 0 =
      ∏ c ∈ range r, (1 - macQ ^ (r - 1 - c) * macT) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    have h0 : (1 - macQ ^ (r - 1 - c + 1) : QQt) ≠ 0 := by
      simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := r - 1 - c + 1) (j := 0)
        (Or.inl (Nat.succ_ne_zero _))
    rw [MacDual.bN, zero_add, pow_one, pow_zero, mul_one, mul_div_cancel₀ _ h0]
  rw [hookPieriSum_eq hrib hsize hcard, zero_add, sum_range_one, hD, chi_zero, pathBase_hook,
    macC_hook, hookScalar, hr, hl, ← hb, Nat.sub_self, pow_zero]
  ring

/-- **The integral form of a hook is the alternating sum.** -/
theorem hookSum_holds : HookSum := by
  classical
  intro P hP r l
  have h1 : ∑ i ∈ range (r + 1), ((-1) ^ i * (1 - macQ ^ (r - i) * macT ^ (l + 1 + i))) •
        (eFun (l + 1 + i) * gFun macQ macT (r - i)) =
      ∑ lam ∈ partitionsOf (l + 1 + r), hookPieriSum r l ⊥ lam • P lam := by
    simp_rw [hookPieriSum, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    have h2 := mul_eFun_mul_gFun hP ⊥ (l + 1 + i) (r - i)
    have h3 := mem_range.mp hi
    rw [macP_bot hP, one_mul, size_bot, show 0 + (l + 1 + i) + (r - i) = l + 1 + r by omega] at h2
    rw [h2, smul_sum]
    exact sum_congr rfl fun lam _ => smul_smul _ _ _
  have hm : hookShape r l ∈ partitionsOf (l + 1 + r) := by
    rw [PairForm.mem_partitionsOf, size_hook]
    omega
  rw [h1, sum_eq_single_of_mem _ hm fun lam _ hne => ?_, smul_smul, hookScalar_mul_hookPieriSum,
    macJ]
  by_cases h0 : hookPieriSum r l ⊥ lam = 0
  · rw [h0, zero_smul]
  · exact absurd (eq_hookShape_of_ne h0) hne

/-! ### Consequences -/

/-- **The ribbon factorization with the order of the outside factor.** For every hook input, the
Macdonald coefficient is zero, or it is an active factor `activeFactor p a` with `a < p` at
physical nodes times a factor with a hook expansion of order `2|λ| - p² - 1`. -/
theorem ribbonFactorizationExpansion_holds : RibbonFactorizationExpansion :=
  ribbonFactorizationExpansion_of_hookSum hookSum_holds

/-- **The normalized ribbon factorization** `RibbonFactorization`, in the form used by
`bdd_hook_inputs_of_factorization_of_window`. No geometric input is needed. -/
theorem ribbonFactorization_holds : RibbonFactorization := by
  intro P hP r l ν lam
  rw [bddPair_eq_macPair_div]
  by_cases hs : (hookShape r l).size + ν.size = lam.size
  · rcases ribbonFactorizationExpansion_holds P hP r l ν lam with h | h
    · rw [h, zero_div]
      exact Or.inl rfl
    · obtain ⟨p, a, X, Y, x, e, hap, hXY, hx, he, hf⟩ := h
      refine Or.inr ⟨p, a, X, Y, x, e, hap, hXY, hx.bddNonneg_div, ?_⟩
      rw [hf, hs, he, two_mul]
  · rw [macPair_eq_zero_of_size_ne hP hs, zero_div]
    exact Or.inl rfl

/-- **Ben Dali–D'Adderio's Conjecture 3 for hook inputs from the active factor.** The hypothesis is
the nonnegativity of the normalized active factor for `a < p`, which is not proved in Lean for
general `a`. `HookRibbonPhysical` proves the conclusion without it. -/
theorem bdd_hook_inputs_of_active (hW : ∀ p a : ℕ, a < p → ActiveWindow p a) :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs :=
  bdd_hook_inputs_of_factorization_of_window ribbonFactorization_holds hW

/-- **The mixed difference expansion for hook inputs from the active factor.** The
hypothesis is the hook expansion of the active factor for `a < p`, which is not proved in Lean for
general `a`. `HookRibbonPhysical` proves the conclusion without it. -/
theorem hook_mixedDifference_of_active (hW : ∀ p a : ℕ, a < p → ActiveExpansion p a) :
    HookMixedDifference :=
  hook_mixedDifference_of_factorization_of_active ribbonFactorizationExpansion_holds hW

/-- **The expansion of a hook triple from its active factor.** Let `p` be the number of components
of `λ/ν`. Suppose the active factor of rank `a` has a hook expansion for `p` components whenever
`a + b + 1 = p`, `λ/ν` meets `a + l + 1` rows and `λ/ν` meets `b + r + 1` columns. Then the
Macdonald coefficient of `((r+1, 1^l), ν; λ)` has a mixed difference expansion of order `2|λ|`
with coefficients in `ℕ`. In all other cases the coefficient is zero. -/
theorem mixedDifference_of_activeExpansion {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (r l : ℕ) (ν lam : YoungDiagram)
    (hW : ∀ a b : ℕ, a + b + 1 = (tops ν lam).card → a + (l + 1) = (actRows ν lam).card →
      b + (r + 1) = (actCols ν lam).card → ActiveExpansion (tops ν lam).card a) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P (hookShape r l) ν lam) := by
  by_cases h0 : macPair macQ macT P (hookShape r l) ν lam = 0
  · rw [h0]
    exact HasMixedDifferenceExpansion.zero ℕ _
  have hne : hookPieriSum r l ν lam ≠ 0 := by
    rw [macPair_eq_hookPieriSum hookSum_holds hP] at h0
    exact right_ne_zero_of_mul h0
  obtain ⟨hrib, hsize⟩ := of_hookPieriSum_ne hne
  have hl : l < (actRows ν lam).card := by
    by_contra hl
    exact hne (hookPieriSum_eq_zero_of_card_le (not_lt.mp hl))
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hl)
  have hf := macPair_eq_outer_mul_activeFactor hookSum_holds hP hrib hsize ha.symm
  have hap : a < (tops ν lam).card := by
    by_contra hap
    exact h0 (hf.trans (by
      rw [activeFactor_eq_zero_of_le physicalNodes.distinct (not_lt.mp hap), mul_zero]))
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt hap
  have hcols := card_actRows_add_card_actCols hrib
  obtain ⟨e, he, hoe⟩ := outside_order (ν := ν) (lam := lam) (r := r) (l := l) hsize
  have h1 := he.mul (hW a b hb.symm ha.symm (by omega) _ _ physicalNodes)
  rw [hoe, ← hf] at h1
  exact h1.mixed

/-- **Ben Dali–D'Adderio's nonnegativity from the mixed difference expansion**, for one triple
with a hook input. -/
theorem bddNonneg_of_mixedDifference {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {r l : ℕ} {ν lam : YoungDiagram}
    (h : HasMixedDifferenceExpansion ℕ (2 * lam.size)
      (macPair macQ macT P (hookShape r l) ν lam)) :
    BddNonneg (bddPair macQ macT P (hookShape r l) ν lam) := by
  rw [bddPair_eq_macPair_div]
  by_cases hs : (hookShape r l).size + ν.size = lam.size
  · rw [hs, ← two_mul, pow_mul, ← neg_sq (1 - macT), neg_sub, ← pow_mul]
    exact h.bddNonneg_div
  · rw [macPair_eq_zero_of_size_ne hP hs, zero_div]
    exact BddNonneg.zero

end SymFun.HookRibbon
