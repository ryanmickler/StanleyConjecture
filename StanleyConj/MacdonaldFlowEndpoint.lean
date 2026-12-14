import StanleyConj.MacdonaldFlowWeights

/-!
# Cancellation of the endpoint correction at the physical nodes

This module proves the cancellation step in the formula `G_T = E_s · N^shift_s(T)` for the integral
Macdonald pairing `G_T := ⟨J_μ J_ν, J_λ⟩_{q,t}` of a triple `T = (μ, ν; λ)`. Here `N^shift_s(T)` is
the sum, over the words of the first-column expansion of μ, of the shift sums of the cleared product
(`MacdonaldFlow.shiftNumerator`). For each word the cleared edge sum equals this shift sum
(`MacdonaldFlow.clearedWordIdentity`). The endpoint factor `E_s` times the shift sum of the cleared
product is `B/A` times the shift sum of the residual strip product
(`MacdonaldFlow.path_cancellation`), and `MacdonaldFlow.stripShiftIdentity` evaluates the latter by
the Pieri rules. The two results together give
`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`.

The proof cancels only factors whose nonvanishing it has proved, and it never divides by `E_s`,
which can vanish. The results hold for all pairs of diagrams ν and λ, including those for which
`λ/ν` contains a two-by-two square.

## Main results

* `MacdonaldFlow.correction_mul_box`: at one lattice box, the correction times the cleared box
  factor is the strip box factor.
* `MacdonaldFlow.endpointFactor_mul_clearedProduct`: for a shift vector with all entries at most `s`,
  `E_s` times the cleared product is `B/A` times the residual strip product.
* `MacdonaldFlow.path_cancellation`: for a word with at most `s` rows, `E_s` times the shift sum of
  the cleared product is `B/A` times the shift sum of the residual strip product.

## Notation

Write `u := t⁻¹` and `β := q/t` (`MacdonaldFlow.u`, `MacdonaldFlow.beta`). A column of `λ/ν` is
growing if it is taller in λ than in ν. List the growing columns by their zero-based
physical column numbers `c_0 < ⋯ < c_{n-1}` (`MacdonaldFlow.column`). For a growing column `j` let
`V_j` and `L_j` be the heights of column `c_j` in ν and in λ, and put `h_j := L_j - V_j`
(`MacdonaldFlow.height`). The source and sink nodes are `X_j := t^{L_j} q^{-c_j}` and
`Z_i := q^{c_i+1} t^{-V_i-1}` (`MacdonaldFlow.Xnode`, `MacdonaldFlow.Znode`).

A lattice box is an ordered pair `(i, j)` of growing columns, with sink `i` and source `j`. At level
`p` it has the linear factor `1 - u^p Z_i X_j` and the normalized factor `1 - u^p Z_i X_j / β`. For
a source height `h`, a capacity `s` and a node product `v`, the correction `C(h, s, v)`
(`MacdonaldFlow.correction`) has numerator `∏_{s ≤ p < h} (1 - u^p v)` and denominator
`∏_{p < h} (1 - u^p v / β) · ∏_{h ≤ p < s} (1 - u^p v)`. The endpoint factor is
`E_s := (B/A) ∏_{i,j} C(h_j, s, Z_i X_j)` (`MacdonaldFlow.endpointFactor`). Here `B` is the product of
reversed hooks of ν and λ and `A` is the interaction of the growing columns
(`MacdonaldFlow.endpointB`, `MacdonaldFlow.endpointA`). In the application `s := μ′₂` is the height
of the second column of μ.

For a shift vector `a` and a set `I` of growing columns, the elementary shift coefficient is
`β^{binom(|I|, 2)} ∏_{j ∈ I} ∏_{l ∉ I} (y_l - β y_j) / (y_l - y_j)` with `y_j := u^{a_j} X_j`
(`MacdonaldFlow.shiftCoeff`). It is the coefficient of the shift by `I` in the difference operator
`D_{|I|}` with parameters `(u, β)`, after `a_j` earlier shifts of each variable `X_j`. A word is a
partition κ. Its row lengths `d_1, d_2, …` are the degrees of the successive operators. The shift sum
(`MacdonaldFlow.shiftSum`) applies `D_{d_1} D_{d_2} ⋯`, with all shifts on the right, to a function
of the shift vector, starting at the zero vector.

## Sources

The cleared product, the correction and the cancellation are in the note `bdd_triple_kernel.md` (*A
lattice sum for every integral Macdonald pairing*), §2, equation (3), §3, equation (6), and §5, on
the unpushed branch `codex/bdd-circular-lattice` (commit `f8eca6e`). The difference operators are
equation (1) of the note `bdd_shifts.md`, §1, on the same branch (commit `e8b6749`), which cites
Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), VI (3.4)–(3.5), pp. 315–316.
The factor `E_s` is in equation (3) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1. The role of this module in the
proof is described in `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The
strip shift and the cone", step 4.
-/

noncomputable section

open Finset YoungDiagram SymFun MacCongruence UnionCorr.Windowing

namespace MacdonaldFlow

/-- The cleared box factor for capacity `s`, shift `a` and node product `v`:
`∏_{p < a} (1 - u^p v / β) · ∏_{a ≤ p < s} (1 - u^p v)`. The first `a` levels use the normalized
factor and the levels from `a` to `s - 1` use the linear factor. This is the factor at one box in
equation (6) of the note `bdd_triple_kernel.md`, §3 (commit `f8eca6e`). -/
def clearedBox (s a : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ range a, (1 - u ^ p * v / beta)) * ∏ p ∈ Ico a s, (1 - u ^ p * v)

/-- The strip box factor for source height `h`, shift `a` and node product `v`: the quotient of
`∏_{a ≤ p < h} (1 - u^p v)` by `∏_{a ≤ p < h} (1 - u^p v / β)`, over the levels `a, …, h - 1` that
remain after `a` shifts. -/
def stripBox (h a : ℕ) (v : QQt) : QQt :=
  (∏ p ∈ Ico a h, (1 - u ^ p * v)) / ∏ p ∈ Ico a h, (1 - u ^ p * v / beta)

/-- Let `a ≤ h` and `a ≤ s`. Assume that the normalized factors `1 - u^p v / β` are nonzero for
`p < h` and that the linear factors `1 - u^p v` are nonzero for `p ≥ h`. Then the correction
`C(h, s, v)` times the cleared box factor for shift `a` equals the strip box factor for shift `a`.
The linear factors at levels from `a` to `min(h, s) - 1` occur in both box factors and not in
`C(h, s, v)`, so the identity holds even if one of them is zero. -/
theorem correction_mul_box {h s a : ℕ} {v : QQt} (ha : a ≤ h) (hs : a ≤ s)
    (hA : ∀ p < h, 1 - u ^ p * v / beta ≠ 0)
    (hL : ∀ p, h ≤ p → 1 - u ^ p * v ≠ 0) :
    correction h s v * clearedBox s a v = stripBox h a v := by
  let A (p : ℕ) := 1 - u ^ p * v / beta
  let L (p : ℕ) := 1 - u ^ p * v
  have hn : (∏ p ∈ range a, A p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => hA p ((mem_range.mp hp).trans_le ha)
  have hn' : (∏ p ∈ Ico h s, L p) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => hL p (mem_Ico.mp hp).1
  have he : (∏ p ∈ Ico s h, L p) * (∏ p ∈ Ico a s, L p) =
      (∏ p ∈ Ico a h, L p) * ∏ p ∈ Ico h s, L p := by
    rcases le_total s h with hsh | hhs
    · rw [Ico_eq_empty_of_le hsh, prod_empty, mul_one, mul_comm, prod_Ico_consecutive L hs hsh]
    · rw [Ico_eq_empty_of_le hhs, prod_empty, one_mul, prod_Ico_consecutive L ha hhs]
  change (∏ p ∈ Ico s h, L p) / ((∏ p ∈ range h, A p) * ∏ p ∈ Ico h s, L p) *
    ((∏ p ∈ range a, A p) * ∏ p ∈ Ico a s, L p) =
      (∏ p ∈ Ico a h, L p) / ∏ p ∈ Ico a h, A p
  rw [← prod_range_mul_prod_Ico A ha, div_mul_eq_mul_div, mul_left_comm, mul_assoc,
    he]
  field_simp

variable (ν lam : YoungDiagram) (i j : Fin (growingColumns ν lam))

/-- For growing columns `i` and `j` and a level `p`, the normalized monomial is
`u^p Z_i X_j / β = q^{c_i - c_j} t^{L_j - V_i - p}`. -/
theorem normalized_node (p : ℕ) :
    u ^ p * (Znode ν lam i * Xnode ν lam j) / beta =
      macQ ^ ((column ν lam i : ℤ) - column ν lam j) *
      macT ^ ((lam.colLen (column ν lam j) : ℤ) - ν.colLen (column ν lam i) - p) := by
  unfold beta u Znode Xnode
  rw [zpow_sub₀ macQ_ne_zero, zpow_sub₀ macT_ne_zero, zpow_sub₀ macT_ne_zero]
  simp only [zpow_natCast, pow_succ, inv_pow]
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  field_simp

/-- A growing column is strictly taller in λ than in ν: `V_j < L_j`. -/
theorem column_grows : ν.colLen (column ν lam j) < lam.colLen (column ν lam j) :=
  mem_colsOf_skew.mp (orderEmbOfFin_mem _ rfl j)

/-- At a level `p < h_j` the normalized factor `1 - u^p Z_i X_j / β` is nonzero. For `c_i ≠ c_j` its
q exponent `c_i - c_j` is nonzero, and for `i = j` its t exponent `h_j - p` is positive. -/
theorem normalized_ne (p : ℕ) (hp : p < height ν lam j) :
    1 - u ^ p * (Znode ν lam i * Xnode ν lam j) / beta ≠ 0 := by
  rw [normalized_node]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply MacPieri.qt_zpow_ne_one
  by_cases h : i = j
  · subst i
    unfold height at hp
    right
    omega
  exact Or.inl (sub_ne_zero.mpr (by exact_mod_cast (column ν lam).injective.ne h))

/-- At a level `p ≥ h_j` the linear factor `1 - u^p Z_i X_j` is nonzero. Its monomial is
`q^{1 + c_i - c_j} t^{L_j - V_i - 1 - p}`. The q exponent can vanish only if `c_i < c_j`. Then
`V_i ≥ V_j`, so the t exponent is at most `h_j - 1 - p < 0`. -/
theorem linear_ne (p : ℕ) (hp : height ν lam j ≤ p) :
    1 - u ^ p * (Znode ν lam i * Xnode ν lam j) ≠ 0 := by
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_mul_cancel₀ (u ^ p * _) hb, normalized_node]
  unfold beta
  rw [div_eq_mul_inv, mul_mul_mul_comm]
  rw [← zpow_add_one₀ macQ_ne_zero, ← zpow_sub_one₀ macT_ne_zero]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply MacPieri.qt_zpow_ne_one
  by_cases h : column ν lam i < column ν lam j
  · have hv := ν.colLen_anti _ _ h.le
    unfold height at hp
    right
    omega
  left
  omega

/-- On the diagonal box `(j, j)` the normalized factor at level `h_j` vanishes:
`u^{h_j} Z_j X_j / β = 1`. -/
theorem diagonal_zero :
    1 - u ^ height ν lam j * (Znode ν lam j * Xnode ν lam j) / beta = 0 := by
  rw [normalized_node, sub_self, zpow_zero, one_mul]
  have hg := column_grows ν lam j
  unfold height
  rw [show (lam.colLen (column ν lam j) : ℤ) - ν.colLen (column ν lam j) -
    ↑(lam.colLen (column ν lam j) - ν.colLen (column ν lam j)) = 0 by omega, zpow_zero, sub_self]

/-- The cleared product for capacity `s` and a shift vector `a`: the product over all boxes
`(i, j)`, diagonal included, of the cleared box factor for shift `a_j` and node product `Z_i X_j`.
At source `j` the first `a_j` levels use the normalized factor and the levels from `a_j` to `s - 1`
use the linear factor. If `a_j > h_j` for some `j`, the diagonal box `(j, j)` contains the
normalized factor at level `h_j`, which is zero by `MacdonaldFlow.diagonal_zero`. -/
def clearedProduct (s : ℕ) (a : Fin (growingColumns ν lam) → ℕ) : QQt :=
  ∏ i, ∏ j, clearedBox s (a j) (Znode ν lam i * Xnode ν lam j)

/-- The residual strip product for a shift vector `a`. If `a_j ≤ h_j` for every growing column `j`,
it is the product over all boxes `(i, j)` of the strip box factor for height `h_j`, shift `a_j` and
node product `Z_i X_j`. Each source `j` then contributes the levels from `a_j` to `h_j - 1`.
Otherwise the product is zero. `MacdonaldFlow.endpointFactor_mul_clearedProduct` relates it to the
cleared product. -/
def stripProduct (a : Fin (growingColumns ν lam) → ℕ) : QQt :=
  if ∀ j, a j ≤ height ν lam j then
    ∏ i, ∏ j, stripBox (height ν lam j) (a j) (Znode ν lam i * Xnode ν lam j)
  else 0

/-- If every entry of the shift vector `a` is at most `s`, then `E_s` times the cleared product for
capacity `s` equals `B/A` times the residual strip product. If `a_j ≤ h_j` for all `j`, this follows
box by box from `MacdonaldFlow.correction_mul_box`, whose hypotheses are
`MacdonaldFlow.normalized_ne` and `MacdonaldFlow.linear_ne`. Otherwise both sides are zero, the
strip product by definition and the cleared product by `MacdonaldFlow.diagonal_zero`. The skew
diagram `λ/ν` may contain a two-by-two square. -/
theorem endpointFactor_mul_clearedProduct {s : ℕ} {a : Fin (growingColumns ν lam) → ℕ}
    (ha : ∀ j, a j ≤ s) :
    endpointFactor ν lam s * clearedProduct ν lam s a =
      endpointB ν lam / endpointA ν lam * stripProduct ν lam a := by
  unfold stripProduct
  split_ifs with h
  · rw [endpointFactor, clearedProduct, mul_assoc, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => correction_mul_box (h j) (ha j)
      (normalized_ne ν lam i j) (linear_ne ν lam i j)
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hzero : clearedProduct ν lam s a = 0 := by
      refine prod_eq_zero (mem_univ j) ?_
      refine prod_eq_zero (mem_univ j) ?_
      unfold clearedBox
      apply mul_eq_zero_of_left
      exact prod_eq_zero (mem_range.mpr (lt_of_not_ge hj)) (diagonal_zero ν lam j)
    rw [hzero, mul_zero, mul_zero]

section Paths

variable {n : ℕ}

/-- The shift vector `a + 1_I` after a step that selects the set `I`: add one to `a_j` for each
`j ∈ I`. -/
def advance (a : Fin n → ℕ) (I : Finset (Fin n)) (j : Fin n) :=
  a j + if j ∈ I then 1 else 0

/-- The elementary shift coefficient for the set `I` at the shift vector `a`. With
`y_j := u^{a_j} X_j` it is `β^{binom(|I|, 2)} ∏_{j ∈ I} ∏_{l ∉ I} (y_l - β y_j) / (y_l - y_j)`. This
is the coefficient of the shift by `I` in the difference operator `D_{|I|}` of equation (1) of the
note `bdd_shifts.md`, §1 (commit `e8b6749`), after `a_j` earlier shifts of each variable `X_j`. The
power of β is part of the normalization of that operator. -/
def shiftCoeff (X : Fin n → QQt) (a : Fin n → ℕ) (I : Finset (Fin n)) : QQt :=
  let y := fun j => u ^ a j * X j
  beta ^ I.card.choose 2 * ∏ j ∈ I, ∏ l ∈ Iᶜ, (y l - beta * y j) / (y l - y j)

/-- The shift sum of a list of degrees `d_1, …, d_l` applied to a function `F` of shift vectors,
starting at the shift vector `a`. At step `m`, sum over the `d_m`-element sets `I` of indices,
multiply by the elementary shift coefficient of `I` at the current shift vector `a` and move to the
shift vector `a + 1_I` (`MacdonaldFlow.advance`). After the last step evaluate `F`; the empty list
gives `F a`. This
evaluates the operator product `D_{d_1} ⋯ D_{d_l}`, with all shifts on the right, on `F`.
`MacdonaldFlow.path_cancellation` compares the shift sums of two terminal functions. -/
def shiftSum (X : Fin n → QQt) (F : (Fin n → ℕ) → QQt) :
    List ℕ → (Fin n → ℕ) → QQt
  | [], a => F a
  | d :: w, a =>
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard d,
        shiftCoeff X a I * shiftSum X F w (advance a I)

/-- Suppose `b · F(a') = c · G(a')` for every shift vector `a'` with all entries at most `s`. If
each entry of `a` plus the length of the list `w` is at most `s`, then `b` times the shift sum of `F`
equals `c` times the shift sum of `G`. Each step increases each entry by at most one, so every shift
vector reached by the recursion satisfies the hypothesis. -/
theorem shiftSum_congr (X : Fin n → QQt) (F G : (Fin n → ℕ) → QQt) (b c : QQt)
    (s : ℕ) (he : ∀ a : Fin n → ℕ, (∀ j, a j ≤ s) → b * F a = c * G a)
    (w : List ℕ) (a : Fin n → ℕ) (ha : ∀ j, a j + w.length ≤ s) :
    b * shiftSum X F w a = c * shiftSum X G w a := by
  induction w generalizing a with
  | nil => exact he a (by simpa using ha)
  | cons d w ih =>
    rw [shiftSum, shiftSum, mul_sum, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    have hn (j : Fin n) : advance a I j + w.length ≤ s := by
      have h := ha j
      simp only [List.length_cons] at h
      unfold advance
      split <;> omega
    rw [mul_left_comm, ih _ hn, mul_left_comm]

/-- For a word κ with at most `s` rows, `E_s` times the shift sum of the cleared product for capacity
`s` equals `B/A` times the shift sum of the residual strip product. Both shift sums use the source
nodes `X_j` and start at the zero shift vector. Each step adds at most one to each entry and κ has
at most `s` rows, so every final shift vector has entries at most `s` and
`MacdonaldFlow.endpointFactor_mul_clearedProduct` applies, including at shift vectors with an entry
`a_j > h_j`, where the cleared product and the residual strip product are both zero. The proof does
not divide by `E_s`. With `MacdonaldFlow.stripShiftIdentity` this gives
`MacdonaldFlow.macPair_eq_endpointFactor_mul_shiftNumerator`. -/
theorem path_cancellation (s : ℕ) (κ : YoungDiagram) (hk : κ.length ≤ s) :
    endpointFactor ν lam s *
        shiftSum (Xnode ν lam) (clearedProduct ν lam s) κ.rowLens 0 =
      endpointB ν lam / endpointA ν lam *
        shiftSum (Xnode ν lam) (stripProduct ν lam) κ.rowLens 0 := by
  refine shiftSum_congr _ _ _ _ _ s (fun _ ha => endpointFactor_mul_clearedProduct ν lam ha) _ _ ?_
  intro j
  simpa [length_rowLens, YoungDiagram.length] using hk

end Paths

end MacdonaldFlow
