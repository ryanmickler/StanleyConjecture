import StanleyConj.GenMixedTanChar
import StanleyConj.HookRibbonRank

/-!
# The weights normal to the chart of a skew shape without squares

Let `ν ⊆ λ` and let `W = λ/ν` have no `2 × 2` square. Write `u = e^{ε₁}`, `v = e^{ε₂}`,
`Q_X = Σ_{b ∈ X} e^{deg b}` for a set of boxes `X`, and let `H`, `V ⊆ W` be the boxes of `W` with
a right neighbour and with an upper neighbour in `W`. This file gives a list of weights
`ribbonNormalWts ν lam` with the character (`ribbonNormal_char`)

`conj Q_ν + uv Q_λ - (1-u)(1-v) Q_λ conj Q_ν
  + uv (Q_V conj Q_W + Q_H conj Q_W + Q_S conj(v Q_V) + Q_T conj(u Q_H) - Q_W conj Q_W)`,

where `Q_S = Q_W - Q_H - v Q_V` and `Q_T = Q_W - u Q_H - Q_V` are the characters of the two
sets of endpoints. With the weights `i ε₁` (`1 ≤ i ≤ r`) and `j ε₂` (`1 ≤ j ≤ l`) these are the
normal weights `hookNormalWts` of a hook triple in `HookRibbonBalance`.

The list consists of

* the two mixed weights `mixL`, `mixU` (`GenMixedTanChar.lean`) of each box of `ν` that is not
  both in a row and in a column of a box of `W` (`Active`);
* the weight `ε₁ + ε₂ + deg x - deg y` for each pair `(x, y)` of `NormalPair`. The boxes of `W`
  are linearly ordered by the content `c - r` (`ct`), from the upper left to the lower right. A
  pair with `y` before `x` is in `NormalPair` when `x ∈ V`, `y ∉ V`, or when `x` has no upper and
  no left neighbour and `y` has a left neighbour. A pair with `x` before `y` is in `NormalPair`
  when `y` has a lower neighbour and `x` has none, or when `x ∈ H` and `y` has no right and no
  lower neighbour.

Up to the orientation these are the linear factors of the exterior factor and of `W`, `C` in
Codex, `bdd_hook_ribbons.md`, §3, formula (2) (`52e4bc7`; ours and unpublished). The
comparison is an exact check on the 21,454 hook triples with `|λ| ≤ 13`
(`checks/hook_bdd_geometric_normal_weights.py`) and is not proved in Lean.

**Proof** (ours). By `mixedChar_eq` the
first three terms are the mixed weights of all boxes of `λ` and `ν`. For a box `(i, j)` in an
active row and column, `mixL (i, j) = ε₁ + ε₂ + deg x - deg y` for the top box `x` of the column
`j` of `W` and the first box `y` of the row `i` of `W`, and `mixU (i, j)` is the same for the
last box `x` of the row and the lowest box `y` of the column (`sum_mixL_active`,
`sum_mixU_active`).
All remaining terms are then sums of `e^{deg x - deg y}` over pairs of boxes of `W` with integer
coefficients (`pairSum`). The coefficients of the two sides differ, for each pair, by
`h(x) h(y) - h'(x) h'(y)` restricted to a relation that is invariant under a translation, where
`h'` is the indicator of the translate of the support of `h` (`coefT_eq`). Such sums vanish
(`pairSum_shift`).

**Signs.** Every weight `α ε₁ + β ε₂` of the list has `α > 0`, `β ≤ 0` or `α ≤ 0`, `β > 0`
(`NormalSign`, `normalSign_ribbon`). For the mixed weights this is the nonnegativity of arms
and legs. For a pair of `NormalPair` the order of the contents gives the sign of one
coordinate, and the conditions of `NormalPair` exclude two boxes of one row in the first two
cases and two boxes of one column in the last two (`normalSign_pair`).
-/

open MvPolynomial Geo

noncomputable section

namespace SymFun.HookRibbon

open UnionCorr StairTC Window WGA.Onto UnionCorr.Table UnionCorr.TanChar

open Classical

/-! ## The involution of characters -/

/-- `conj e^w = e^{-w}`. -/
theorem conj_ex (w : TBasis →₀ ℤ) : conj (ex w) = ex (-w) := by
  simp [conj, ex]

/-- `conj` as an additive map. -/
def conjHom : UnionCorr.Char →+ UnionCorr.Char :=
  AddMonoidHom.mk' conj (AddMonoidAlgebra.mapDomain_add _)

/-- `conjHom` is `conj`. -/
theorem conjHom_apply (χ : UnionCorr.Char) : conjHom χ = conj χ := rfl

/-- `conj` is additive. -/
theorem conj_add (χ ψ : UnionCorr.Char) : conj (χ + ψ) = conj χ + conj ψ :=
  map_add conjHom χ ψ

/-- `conj` commutes with differences. -/
theorem conj_sub (χ ψ : UnionCorr.Char) : conj (χ - ψ) = conj χ - conj ψ :=
  map_sub conjHom χ ψ

/-- `conj` commutes with integer multiples. -/
theorem conj_zsmul (n : ℤ) (χ : UnionCorr.Char) : conj (n • χ) = n • conj χ :=
  map_zsmul conjHom n χ

/-- `conj (e^w χ) = e^{-w} conj χ`. -/
theorem conj_ex_mul (w : TBasis →₀ ℤ) (χ : UnionCorr.Char) :
    conj (ex w * χ) = ex (-w) * conj χ := by
  induction χ using AddMonoidAlgebra.induction_on with
  | of w' =>
    have h : (AddMonoidAlgebra.of ℤ (TBasis →₀ ℤ)) (Multiplicative.ofAdd w') = ex w' := rfl
    rw [h, ex_mul, conj_ex, conj_ex, ex_mul, neg_add]
  | add f g hf hg => rw [mul_add, conj_add, hf, hg, conj_add, mul_add]
  | smul r f hf =>
    rw [mul_smul_comm, conj_zsmul, hf, conj_zsmul, mul_smul_comm]

/-! ## Indicators and sums over pairs of boxes -/

/-- The content `c - r` of a box `(r, c)`. On a skew shape without squares it is injective
(`ct_inj`) and orders the boxes from the upper left to the lower right. -/
def ct (c : ℕ × ℕ) : ℤ := (c.2 : ℤ) - c.1

variable (ν lam : YoungDiagram)

/-- `1` if the neighbour of `c` in the direction `d` is a box of `λ/ν`, and `0` otherwise. -/
def nxt (d : Dir) (c : ℕ × ℕ) : ℤ := if step d c ∈ skewCells ν lam then 1 else 0

/-- `1` if `c` is the neighbour in the direction `d` of a box of `λ/ν`, and `0` otherwise. -/
def prv (d : Dir) (c : ℕ × ℕ) : ℤ := if ∃ c' ∈ skewCells ν lam, step d c' = c then 1 else 0

/-- The character `e^{deg x - deg y}` of a pair of boxes. -/
def pE (x y : ℕ × ℕ) : UnionCorr.Char := ex (cellWt x - cellWt y)

/-- `Σ_{x, y ∈ λ/ν} κ(x, y) e^{deg x - deg y}`. -/
def pairSum (κ : ℕ × ℕ → ℕ × ℕ → ℤ) : UnionCorr.Char :=
  ∑ x ∈ skewCells ν lam, ∑ y ∈ skewCells ν lam, κ x y • pE x y

/-- `Σ_{x ∈ λ/ν} f(x) e^{deg x}`. -/
def wSum (f : ℕ × ℕ → ℤ) : UnionCorr.Char := ∑ x ∈ skewCells ν lam, f x • ex (cellWt x)

variable {ν lam}

/-- A sum over pairs depends on the coefficients at pairs of boxes of `λ/ν` only. -/
theorem pairSum_congr {κ κ' : ℕ × ℕ → ℕ × ℕ → ℤ}
    (h : ∀ x ∈ skewCells ν lam, ∀ y ∈ skewCells ν lam, κ x y = κ' x y) :
    pairSum ν lam κ = pairSum ν lam κ' :=
  Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by rw [h x hx y hy]

/-- A sum over pairs is additive in the coefficients. -/
theorem pairSum_add (κ κ' : ℕ × ℕ → ℕ × ℕ → ℤ) :
    pairSum ν lam (fun x y => κ x y + κ' x y) = pairSum ν lam κ + pairSum ν lam κ' := by
  simp only [pairSum, add_smul, Finset.sum_add_distrib]

/-- A product of functions of the two boxes gives a product of characters. -/
theorem pairSum_mul (f g : ℕ × ℕ → ℤ) :
    pairSum ν lam (fun x y => f x * g y) = wSum ν lam f * conj (wSum ν lam g) := by
  rw [wSum, wSum, ← conjHom_apply, map_sum, Finset.sum_mul_sum, pairSum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [conjHom_apply, conj_zsmul, conj_ex, smul_mul_smul_comm, ex_mul, pE, sub_eq_add_neg]

/-- With all coefficients `1` the sum over the boxes is `Q_{λ/ν}`. -/
theorem wSum_one : wSum ν lam (fun _ => 1) = qChar (skewCells ν lam) := by
  simp only [wSum, one_smul, qChar]

/-- A sum over the boxes commutes with differences of the coefficients. -/
theorem wSum_sub (f g : ℕ × ℕ → ℤ) :
    wSum ν lam (fun x => f x - g x) = wSum ν lam f - wSum ν lam g := by
  simp only [wSum, sub_smul, Finset.sum_sub_distrib]

/-- A sum over the boxes commutes with the negation of the coefficients. -/
theorem wSum_neg (f : ℕ × ℕ → ℤ) : wSum ν lam (fun x => -f x) = -wSum ν lam f := by
  simp only [wSum, neg_smul, Finset.sum_neg_distrib]

/-- A sum with the indicator of a relation is the sum over the pairs in the relation. -/
theorem pairSum_ind (P : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel P] :
    pairSum ν lam (fun x y => if P x y then 1 else 0) =
      ∑ p ∈ (skewCells ν lam ×ˢ skewCells ν lam).filter (fun p => P p.1 p.2), pE p.1 p.2 := by
  rw [Finset.sum_filter, Finset.sum_product, pairSum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-! ## Translation by a step -/

/-- The boxes of `λ/ν` that are neighbours in the direction `d` of a box of `λ/ν` are the
translates of the boxes whose neighbour is in `λ/ν`. -/
theorem filter_prv (d : Dir) :
    (skewCells ν lam).filter (fun x => ∃ c' ∈ skewCells ν lam, step d c' = x) =
      ((skewCells ν lam).filter (fun c => step d c ∈ skewCells ν lam)).image (step d) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hx, c', hc', rfl⟩
    exact ⟨c', ⟨hc', hx⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hs⟩, rfl⟩
    exact ⟨hs, c, hc, rfl⟩

/-- A sum over the boxes with a predecessor in the direction `d` is the sum over the boxes with
a successor, evaluated at the successor. -/
theorem sum_prv {A : Type*} [AddCommGroup A] (d : Dir) (F : ℕ × ℕ → A) :
    ∑ x ∈ skewCells ν lam, prv ν lam d x • F x =
      ∑ c ∈ skewCells ν lam, nxt ν lam d c • F (step d c) := by
  simp only [prv, nxt, ite_smul, one_smul, zero_smul]
  rw [← Finset.sum_filter, ← Finset.sum_filter, filter_prv,
    Finset.sum_image fun a _ b _ h => step_injective d h]

/-- `Σ_{x has a predecessor} e^{deg x} = e^{ε_d} Σ_{c has a successor} e^{deg c}`. -/
theorem wSum_prv (d : Dir) :
    wSum ν lam (prv ν lam d) = ex (dirWt d) * wSum ν lam (nxt ν lam d) := by
  rw [wSum, sum_prv, wSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [UnionCorr.cellWt_step, ← ex_mul, mul_smul_comm]

/-- A sum over pairs of a function that is invariant under the translation by a step is the
same for the indicators of the boxes with a predecessor and of the boxes with a successor. -/
theorem pairSum_shift (d : Dir) (G : ℕ × ℕ → ℕ × ℕ → UnionCorr.Char)
    (hG : ∀ x y, G (step d x) (step d y) = G x y) :
    ∑ x ∈ skewCells ν lam, ∑ y ∈ skewCells ν lam, (prv ν lam d x * prv ν lam d y) • G x y =
      ∑ x ∈ skewCells ν lam, ∑ y ∈ skewCells ν lam, (nxt ν lam d x * nxt ν lam d y) • G x y := by
  have h1 (x : ℕ × ℕ) : ∑ y ∈ skewCells ν lam, (prv ν lam d x * prv ν lam d y) • G x y =
      prv ν lam d x • ∑ y ∈ skewCells ν lam, nxt ν lam d y • G x (step d y) := by
    rw [← sum_prv d (G x), Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_smul _ _ _
  rw [Finset.sum_congr rfl fun x _ => h1 x,
    sum_prv d fun x => ∑ y ∈ skewCells ν lam, nxt ν lam d y • G x (step d y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hG, mul_smul]

/-! ## Boxes of a skew shape without squares -/

/-- A box is in `λ/ν` when it is in `λ` and not in `ν`. -/
theorem mem_skew {c : ℕ × ℕ} : c ∈ skewCells ν lam ↔ c ∈ lam ∧ c ∉ ν := by
  simp [skewCells]

/-- A box that is weakly above and to the right of a box of `λ/ν`, and weakly below and to the
left of another, is in `λ/ν`. -/
theorem skew_between {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (hy : y ∈ skewCells ν lam)
    {i j : ℕ} (h1 : x.1 ≤ i) (h2 : x.2 ≤ j) (h3 : i ≤ y.1) (h4 : j ≤ y.2) :
    (i, j) ∈ skewCells ν lam := by
  rw [mem_skew] at hx hy ⊢
  exact ⟨lam.up_left_mem h3 h4 hy.1, fun h => hx.2 (ν.up_left_mem h1 h2 h)⟩

variable (hsq : NoSquare ν lam)
include hsq

/-- No box of `λ/ν` is strictly above and strictly to the right of another. -/
theorem no_ne {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (hy : y ∈ skewCells ν lam)
    (h1 : x.1 < y.1) (h2 : x.2 < y.2) : False :=
  hsq.not_diag hx (skew_between hx hy (i := x.1 + 1) (j := x.2 + 1) (by omega) (by omega)
    (by omega) (by omega))

/-- A box of smaller content is weakly to the left and weakly above. -/
theorem ct_lt {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (hy : y ∈ skewCells ν lam)
    (h : ct x < ct y) : x.2 ≤ y.2 ∧ y.1 ≤ x.1 := by
  unfold ct at h
  constructor
  · by_contra hc
    exact no_ne hsq hy hx (by omega) (by omega)
  · by_contra hc
    exact no_ne hsq hx hy (by omega) (by omega)

/-- The content is injective on `λ/ν`. -/
theorem ct_inj {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (hy : y ∈ skewCells ν lam)
    (h : ct x = ct y) : x = y := by
  unfold ct at h
  rcases lt_trichotomy x.1 y.1 with h1 | h1 | h1
  · exact (no_ne hsq hx hy h1 (by omega)).elim
  · exact Prod.ext h1 (by omega)
  · exact (no_ne hsq hy hx h1 (by omega)).elim

/-- No box has both a right neighbour and a lower neighbour in `λ/ν`. -/
theorem not_right_down {c : ℕ × ℕ} (h1 : step .x c ∈ skewCells ν lam)
    (h2 : ∃ c' ∈ skewCells ν lam, step .y c' = c) : False := by
  obtain ⟨c', hc', rfl⟩ := h2
  exact hsq.not_diag hc' h1

/-- No box has both a left neighbour and an upper neighbour in `λ/ν`. -/
theorem not_left_up {c : ℕ × ℕ} (h1 : ∃ c' ∈ skewCells ν lam, step .x c' = c)
    (h2 : step .y c ∈ skewCells ν lam) : False := by
  obtain ⟨c', hc', rfl⟩ := h1
  exact hsq.not_diag hc' h2

omit hsq

/-- Two boxes of a row of `λ/ν`: the right one has a left neighbour and the left one has a
right neighbour in `λ/ν`. -/
theorem row_left {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (hy : y ∈ skewCells ν lam)
    (h1 : x.1 = y.1) (h2 : y.2 < x.2) :
    (∃ c' ∈ skewCells ν lam, step .x c' = x) ∧ step .x y ∈ skewCells ν lam := by
  constructor
  · refine ⟨(x.1, x.2 - 1), skew_between hy hx (by omega) (by omega) le_rfl (by omega), ?_⟩
    exact Prod.ext rfl (show x.2 - 1 + 1 = x.2 by omega)
  · exact skew_between hy hx (i := y.1) (j := y.2 + 1) le_rfl (by omega) (by omega) (by omega)

/-- The indicator `nxt` takes the values `0` and `1`. -/
theorem nxt_01 (d : Dir) (c : ℕ × ℕ) : nxt ν lam d c = 0 ∨ nxt ν lam d c = 1 := by
  unfold nxt
  split_ifs <;> simp

/-- The indicator `prv` takes the values `0` and `1`. -/
theorem prv_01 (d : Dir) (c : ℕ × ℕ) : prv ν lam d c = 0 ∨ prv ν lam d c = 1 := by
  unfold prv
  split_ifs <;> simp

include hsq

/-- No box has both a right and a lower neighbour: the product of the indicators is `0`. -/
theorem nxt_x_mul_prv_y (c : ℕ × ℕ) : nxt ν lam .x c * prv ν lam .y c = 0 := by
  by_cases h1 : step .x c ∈ skewCells ν lam
  · by_cases h2 : ∃ c' ∈ skewCells ν lam, step .y c' = c
    · exact (not_right_down hsq h1 h2).elim
    · rw [prv, ite_eq_right h2, mul_zero]
  · rw [nxt, ite_eq_right h1, zero_mul]

/-- No box has both a left and an upper neighbour: the product of the indicators is `0`. -/
theorem prv_x_mul_nxt_y (c : ℕ × ℕ) : prv ν lam .x c * nxt ν lam .y c = 0 := by
  by_cases h1 : ∃ c' ∈ skewCells ν lam, step .x c' = c
  · by_cases h2 : step .y c ∈ skewCells ν lam
    · exact (not_left_up hsq h1 h2).elim
    · rw [nxt, ite_eq_right h2, mul_zero]
  · rw [prv, ite_eq_right h1, zero_mul]

omit hsq

/-! ## The identity on pairs -/

variable (ν lam)

/-- The coefficient of `e^{deg x - deg y}` on the side of the tangent spaces and the eliminated
coordinates. The two last terms are the mixed weights of the boxes in an active row and
column. -/
def coefT (x y : ℕ × ℕ) : ℤ :=
  -1 + nxt ν lam .y x + nxt ν lam .x x
    + (1 - nxt ν lam .x x - prv ν lam .y x) * prv ν lam .y y
    + (1 - prv ν lam .x x - nxt ν lam .y x) * prv ν lam .x y
    + (1 - nxt ν lam .y x) * (1 - prv ν lam .x y) * (if y.1 ≤ x.1 then 1 else 0)
    + (1 - nxt ν lam .x x) * (1 - prv ν lam .y y) * (if x.1 < y.1 then 1 else 0)

/-- The coefficient of `e^{deg x - deg y}` on the side of the normal weights. -/
def coefN (x y : ℕ × ℕ) : ℤ :=
  (if ct y < ct x then
      nxt ν lam .y x * (1 - nxt ν lam .y y) + (1 - prv ν lam .x x - nxt ν lam .y x) * prv ν lam .x y
    else 0)
    + (if ct x < ct y then
      (1 - prv ν lam .y x) * prv ν lam .y y + nxt ν lam .x x * (1 - nxt ν lam .x y - prv ν lam .y y)
    else 0)

/-- The difference of `coefT` and `coefN`: two differences of an indicator and its translate,
each restricted to a relation that the translation preserves. -/
def coefD (x y : ℕ × ℕ) : ℤ :=
  (if ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2) then
      nxt ν lam .x x * nxt ν lam .x y - prv ν lam .x x * prv ν lam .x y
    else 0)
    + (if ct y < ct x then nxt ν lam .y x * nxt ν lam .y y - prv ν lam .y x * prv ν lam .y y
    else 0)

variable {ν lam}

/-- The pointwise comparison of the coefficients, for two boxes of a skew shape without
squares. -/
theorem coefT_eq (hsq : NoSquare ν lam) {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam)
    (hy : y ∈ skewCells ν lam) : coefT ν lam x y = coefN ν lam x y + coefD ν lam x y := by
  rcases lt_trichotomy (ct x) (ct y) with h | h | h
  · obtain ⟨-, h2⟩ := ct_lt hsq hx hy h
    have n1 : ¬ct y < ct x := by omega
    have n2 : ¬x.1 < y.1 := by omega
    have p1 : ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2) := Or.inl h
    simp only [coefT, coefN, coefD, ite_eq_left h, ite_eq_right n1, ite_eq_left h2,
      ite_eq_right n2, ite_eq_left p1]
    ring
  · have e := ct_inj hsq hx hy h
    have key : ∀ R D L U : ℤ, (R = 0 ∨ R = 1) → (D = 0 ∨ D = 1) → (L = 0 ∨ L = 1) → R * D = 0 →
        -1 + U + R + (1 - R - D) * D + (1 - L - U) * L + (1 - U) * (1 - L) * 1 +
          (1 - R) * (1 - D) * 0 = 0 + 0 + ((R * R - L * L) + 0) := by
      rintro R D L U (rfl | rfl) (rfl | rfl) (rfl | rfl) h <;>
        first | (exfalso; omega) | ring1
    have n1 : ¬ct x < ct y := by omega
    have n1' : ¬ct y < ct x := by omega
    have n2 : ¬x.1 < y.1 := by
      rw [e]
      exact lt_irrefl _
    have p1 : ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2) := Or.inr ⟨by rw [e], by rw [e]⟩
    have p2 : y.1 ≤ x.1 := by rw [e]
    simp only [coefT, coefN, coefD, ite_eq_right n1, ite_eq_right n1', ite_eq_right n2,
      ite_eq_left p1, ite_eq_left p2]
    subst e
    exact key _ _ _ _ (nxt_01 _ _) (prv_01 _ _) (prv_01 _ _) (nxt_x_mul_prv_y hsq x)
  · obtain ⟨h1, h2⟩ := ct_lt hsq hy hx h
    have n1 : ¬ct x < ct y := by omega
    by_cases hr : x.1 = y.1
    · have h3 : y.2 < x.2 := by
        unfold ct at h
        omega
      obtain ⟨hL, hR⟩ := row_left hx hy hr h3
      have e1 : prv ν lam .x x = 1 := ite_eq_left hL
      have e2 : nxt ν lam .x y = 1 := ite_eq_left hR
      have e3 : nxt ν lam .y x = 0 := ite_eq_right fun h' => not_left_up hsq hL h'
      have e4 : prv ν lam .y y = 0 := ite_eq_right fun h' => not_right_down hsq hR h'
      have n2 : ¬x.1 < y.1 := by omega
      have p1 : ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2) := Or.inr ⟨hr, h3.le⟩
      have p2 : y.1 ≤ x.1 := hr.ge
      simp only [coefT, coefN, coefD, ite_eq_left h, ite_eq_right n1, ite_eq_left p2,
        ite_eq_right n2, ite_eq_left p1, e1, e2, e3, e4]
      ring
    · have h3 : x.1 < y.1 := by omega
      have n2 : ¬y.1 ≤ x.1 := by omega
      have n3 : ¬(ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2)) := by
        rintro (h' | ⟨h', -⟩)
        · exact n1 h'
        · exact hr h'
      simp only [coefT, coefN, coefD, ite_eq_left h, ite_eq_right n1, ite_eq_left h3,
        ite_eq_right n2, ite_eq_right n3]
      ring

/-- A sum of a difference of an indicator and its translate, restricted to a relation that the
translation preserves, vanishes. -/
theorem pairSum_diff (d : Dir) (Rel : ℕ × ℕ → ℕ × ℕ → Prop) [DecidableRel Rel]
    (hRel : ∀ x y, Rel (step d x) (step d y) ↔ Rel x y) :
    pairSum ν lam (fun x y => if Rel x y then
      nxt ν lam d x * nxt ν lam d y - prv ν lam d x * prv ν lam d y else 0) = 0 := by
  have hG : ∀ x y, (if Rel (step d x) (step d y) then pE (step d x) (step d y) else 0) =
      if Rel x y then pE x y else 0 := by
    intro x y
    have e : pE (step d x) (step d y) = pE x y := by
      rw [pE, pE, UnionCorr.cellWt_step, UnionCorr.cellWt_step, add_sub_add_left_eq_sub]
    rw [e]
    exact if_congr (hRel x y) rfl rfl
  have h := pairSum_shift (ν := ν) (lam := lam) d (fun x y => if Rel x y then pE x y else 0) hG
  rw [pairSum, ← sub_eq_zero.mpr h.symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [sub_smul]
  · simp

/-- **The identity on pairs.** For a skew shape without squares the sums of `coefT` and of
`coefN` over the pairs of boxes agree. -/
theorem pairSum_coefT (hsq : NoSquare ν lam) :
    pairSum ν lam (coefT ν lam) = pairSum ν lam (coefN ν lam) := by
  have h1 : pairSum ν lam (coefT ν lam) =
      pairSum ν lam (fun x y => coefN ν lam x y + coefD ν lam x y) :=
    pairSum_congr fun x hx y hy => coefT_eq hsq hx hy
  have e1 : pairSum ν lam (fun x y => if ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2) then
      nxt ν lam .x x * nxt ν lam .x y - prv ν lam .x x * prv ν lam .x y else 0) = 0 :=
    pairSum_diff .x (fun x y => ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2)) (by
      intro x y
      simp only [ct, step]
      push_cast
      constructor <;> rintro (h | ⟨h, h'⟩) <;> first | (left; omega) | (right; omega))
  have e2 : pairSum ν lam (fun x y => if ct y < ct x then
      nxt ν lam .y x * nxt ν lam .y y - prv ν lam .y x * prv ν lam .y y else 0) = 0 :=
    pairSum_diff .y (fun x y => ct y < ct x) (by
      intro x y
      simp only [ct, step]
      push_cast
      constructor <;> intro h <;> omega)
  have h2 : pairSum ν lam (coefD ν lam) = 0 := by
    have e := pairSum_add (ν := ν) (lam := lam)
      (fun x y => if ct x < ct y ∨ (x.1 = y.1 ∧ y.2 ≤ x.2) then
        nxt ν lam .x x * nxt ν lam .x y - prv ν lam .x x * prv ν lam .x y else 0)
      (fun x y => if ct y < ct x then
        nxt ν lam .y x * nxt ν lam .y y - prv ν lam .y x * prv ν lam .y y else 0)
    rw [e1, e2, add_zero] at e
    exact e
  rw [h1, pairSum_add, h2, add_zero]

/-! ## The sums in terms of characters -/

variable (ν lam)

/-- The coefficient of the mixed weights `mixL` of the boxes in an active row and column: `x`
has no upper neighbour, `y` has no left neighbour, and `y` is weakly below `x`. -/
def coefL (x y : ℕ × ℕ) : ℤ :=
  (1 - nxt ν lam .y x) * (1 - prv ν lam .x y) * (if y.1 ≤ x.1 then 1 else 0)

/-- The coefficient of the mixed weights `mixU` of the boxes in an active row and column: `x`
has no right neighbour, `y` has no lower neighbour, and `x` is strictly below `y`. -/
def coefU (x y : ℕ × ℕ) : ℤ :=
  (1 - nxt ν lam .x x) * (1 - prv ν lam .y y) * (if x.1 < y.1 then 1 else 0)

/-- The sum of `coefT` in terms of the characters of the boxes with a right neighbour, with an
upper neighbour, and of their translates. -/
theorem pairSum_coefT_eq :
    pairSum ν lam (coefT ν lam) =
      wSum ν lam (nxt ν lam .y) * conj (qChar (skewCells ν lam)) +
        wSum ν lam (nxt ν lam .x) * conj (qChar (skewCells ν lam)) +
        (qChar (skewCells ν lam) - wSum ν lam (nxt ν lam .x) - wSum ν lam (prv ν lam .y)) *
          conj (wSum ν lam (prv ν lam .y)) +
        (qChar (skewCells ν lam) - wSum ν lam (prv ν lam .x) - wSum ν lam (nxt ν lam .y)) *
          conj (wSum ν lam (prv ν lam .x)) -
        qChar (skewCells ν lam) * conj (qChar (skewCells ν lam)) +
        pairSum ν lam (coefL ν lam) + pairSum ν lam (coefU ν lam) := by
  have e : pairSum ν lam (coefT ν lam) =
      pairSum ν lam (fun _ _ => -1 * 1) + pairSum ν lam (fun x _ => nxt ν lam .y x * 1) +
        pairSum ν lam (fun x _ => nxt ν lam .x x * 1) +
        pairSum ν lam (fun x y => (1 - nxt ν lam .x x - prv ν lam .y x) * prv ν lam .y y) +
        pairSum ν lam (fun x y => (1 - prv ν lam .x x - nxt ν lam .y x) * prv ν lam .x y) +
        pairSum ν lam (coefL ν lam) + pairSum ν lam (coefU ν lam) := by
    simp only [pairSum, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    simp only [coefT, coefL, coefU]
    ring
  have h1 : pairSum ν lam (fun _ _ => -1 * 1) =
      wSum ν lam (fun _ => -1) * conj (wSum ν lam fun _ => 1) :=
    pairSum_mul (fun _ => -1) (fun _ => 1)
  have h2 : pairSum ν lam (fun x _ => nxt ν lam .y x * 1) =
      wSum ν lam (nxt ν lam .y) * conj (wSum ν lam fun _ => 1) :=
    pairSum_mul (nxt ν lam .y) (fun _ => 1)
  have h3 : pairSum ν lam (fun x _ => nxt ν lam .x x * 1) =
      wSum ν lam (nxt ν lam .x) * conj (wSum ν lam fun _ => 1) :=
    pairSum_mul (nxt ν lam .x) (fun _ => 1)
  have h4 : pairSum ν lam (fun x y => (1 - nxt ν lam .x x - prv ν lam .y x) * prv ν lam .y y) =
      wSum ν lam (fun x => 1 - nxt ν lam .x x - prv ν lam .y x) *
        conj (wSum ν lam (prv ν lam .y)) :=
    pairSum_mul (fun x => 1 - nxt ν lam .x x - prv ν lam .y x) (prv ν lam .y)
  have h5 : pairSum ν lam (fun x y => (1 - prv ν lam .x x - nxt ν lam .y x) * prv ν lam .x y) =
      wSum ν lam (fun x => 1 - prv ν lam .x x - nxt ν lam .y x) *
        conj (wSum ν lam (prv ν lam .x)) :=
    pairSum_mul (fun x => 1 - prv ν lam .x x - nxt ν lam .y x) (prv ν lam .x)
  have hm : wSum ν lam (fun _ => -1) = -qChar (skewCells ν lam) := by
    simp only [wSum, neg_smul, one_smul, Finset.sum_neg_distrib, qChar]
  have h6 : wSum ν lam (fun x => 1 - nxt ν lam .x x - prv ν lam .y x) =
      qChar (skewCells ν lam) - wSum ν lam (nxt ν lam .x) - wSum ν lam (prv ν lam .y) := by
    simp only [wSum, sub_smul, one_smul, Finset.sum_sub_distrib, qChar]
  have h7 : wSum ν lam (fun x => 1 - prv ν lam .x x - nxt ν lam .y x) =
      qChar (skewCells ν lam) - wSum ν lam (prv ν lam .x) - wSum ν lam (nxt ν lam .y) := by
    simp only [wSum, sub_smul, one_smul, Finset.sum_sub_distrib, qChar]
  rw [e, h1, h2, h3, h4, h5, hm, h6, h7, wSum_one]
  ring

/-! ## The mixed weights of the boxes in an active row and column -/

/-- The box `c` is in a row and in a column of a box of `λ/ν`. -/
def Active (c : ℕ × ℕ) : Prop :=
  (∃ x ∈ skewCells ν lam, x.1 = c.1) ∧ ∃ x ∈ skewCells ν lam, x.2 = c.2

variable {ν lam}

/-- A box of `λ/ν` without an upper neighbour in `λ/ν` is the top box of its column of `λ`. -/
theorem col_top {x : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (h : step .y x ∉ skewCells ν lam) :
    x.1 + 1 = lam.colLen x.2 := by
  rw [mem_skew] at hx
  have h1 : x.1 < lam.colLen x.2 := YoungDiagram.mem_iff_lt_colLen.1 hx.1
  have h2 : ¬(x.1 + 1 < lam.colLen x.2) := fun h' =>
    h (mem_skew.2 ⟨YoungDiagram.mem_iff_lt_colLen.2 h',
      fun hν => hx.2 (ν.up_left_mem (Nat.le_succ _) le_rfl hν)⟩)
  omega

/-- A box of `λ/ν` without a right neighbour in `λ/ν` is the last box of its row of `λ`. -/
theorem row_end {x : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (h : step .x x ∉ skewCells ν lam) :
    x.2 + 1 = lam.rowLen x.1 := by
  rw [mem_skew] at hx
  have h1 : x.2 < lam.rowLen x.1 := YoungDiagram.mem_iff_lt_rowLen.1 hx.1
  have h2 : ¬(x.2 + 1 < lam.rowLen x.1) := fun h' =>
    h (mem_skew.2 ⟨YoungDiagram.mem_iff_lt_rowLen.2 h',
      fun hν => hx.2 (ν.up_left_mem le_rfl (Nat.le_succ _) hν)⟩)
  omega

/-- A box of `λ/ν` without a left neighbour in `λ/ν` is the first box of its row outside `ν`. -/
theorem row_start {y : ℕ × ℕ} (hy : y ∈ skewCells ν lam)
    (h : ¬∃ c' ∈ skewCells ν lam, step .x c' = y) : y.2 = ν.rowLen y.1 := by
  rw [mem_skew] at hy
  have h1 : ¬(y.2 < ν.rowLen y.1) := fun h' => hy.2 (YoungDiagram.mem_iff_lt_rowLen.2 h')
  by_contra hne
  refine h ⟨(y.1, y.2 - 1), mem_skew.2 ⟨lam.up_left_mem le_rfl (Nat.sub_le _ _) hy.1,
    fun hν => ?_⟩, Prod.ext rfl (show y.2 - 1 + 1 = y.2 by omega)⟩
  have h2 : y.2 - 1 < ν.rowLen y.1 := YoungDiagram.mem_iff_lt_rowLen.1 hν
  omega

/-- A box of `λ/ν` without a lower neighbour in `λ/ν` is the lowest box of its column outside
`ν`. -/
theorem col_bottom {y : ℕ × ℕ} (hy : y ∈ skewCells ν lam)
    (h : ¬∃ c' ∈ skewCells ν lam, step .y c' = y) : y.1 = ν.colLen y.2 := by
  rw [mem_skew] at hy
  have h1 : ¬(y.1 < ν.colLen y.2) := fun h' => hy.2 (YoungDiagram.mem_iff_lt_colLen.2 h')
  by_contra hne
  refine h ⟨(y.1 - 1, y.2), mem_skew.2 ⟨lam.up_left_mem (Nat.sub_le _ _) le_rfl hy.1,
    fun hν => ?_⟩, Prod.ext (show y.1 - 1 + 1 = y.1 by omega) rfl⟩
  have h2 : y.1 - 1 < ν.colLen y.2 := YoungDiagram.mem_iff_lt_colLen.1 hν
  omega

/-- The degree of the box `(r, c)` is `c ε₁ + r ε₂`. -/
theorem cellWt_eq_wt2 (c : ℕ × ℕ) : cellWt c = wt2 c.2 c.1 := rfl

/-- The weights `mixL` of the boxes of `λ` in an active row and column: `mixL (i, j)` is
`ε₁ + ε₂ + deg x - deg y` for the top box `x` of the column `j` and the first box `y` of the row
`i` of `λ/ν`. -/
theorem sum_mixL_active :
    ∑ c ∈ lam.cells.filter (Active ν lam), ex (mixL ν lam c) =
      ex (wt2 1 1) * pairSum ν lam (coefL ν lam) := by
  have hc : pairSum ν lam (coefL ν lam) = pairSum ν lam (fun x y =>
      if step .y x ∉ skewCells ν lam ∧ (¬∃ c' ∈ skewCells ν lam, step .x c' = y) ∧ y.1 ≤ x.1
      then 1 else 0) :=
    pairSum_congr fun x _ y _ => by
      unfold coefL nxt prv
      split_ifs <;> simp_all
  rw [hc, pairSum_ind, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun p => (p.2.1, p.1.2))
    (fun c => ((lam.colLen c.2 - 1, c.2), (c.1, ν.rowLen c.1))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, -, -, hle⟩ := hp
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨lam.up_left_mem hle le_rfl (mem_skew.1 hx).1, ⟨y, hy, rfl⟩, ⟨x, hx, rfl⟩⟩
  · intro c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    obtain ⟨hcl, ⟨z, hz, ez⟩, ⟨z', hz', ez'⟩⟩ := hc
    have a1 : z'.1 < lam.colLen z'.2 := YoungDiagram.mem_iff_lt_colLen.1 (mem_skew.1 hz').1
    have a2 : ¬(z'.1 < ν.colLen z'.2) := fun h =>
      (mem_skew.1 hz').2 (YoungDiagram.mem_iff_lt_colLen.2 h)
    have b1 : z.2 < lam.rowLen z.1 := YoungDiagram.mem_iff_lt_rowLen.1 (mem_skew.1 hz).1
    have b2 : ¬(z.2 < ν.rowLen z.1) := fun h =>
      (mem_skew.1 hz).2 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    have c1 : c.1 < lam.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.1 hcl
    rw [ez'] at a1 a2
    rw [ez] at b1 b2
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨mem_skew.2 ⟨YoungDiagram.mem_iff_lt_colLen.2 (by omega), fun h => ?_⟩,
      mem_skew.2 ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by omega), fun h => ?_⟩⟩, fun h => ?_,
      ?_, ?_⟩
    · have := YoungDiagram.mem_iff_lt_colLen.1 h
      omega
    · have := YoungDiagram.mem_iff_lt_rowLen.1 h
      omega
    · have h' : lam.colLen c.2 - 1 + 1 < lam.colLen c.2 :=
        YoungDiagram.mem_iff_lt_colLen.1 (mem_skew.1 h).1
      omega
    · rintro ⟨c', hc', e⟩
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      change c'.1 = c.1 at e1
      change c'.2 + 1 = ν.rowLen c.1 at e2
      exact (mem_skew.1 hc').2 (YoungDiagram.mem_iff_lt_rowLen.2 (by rw [e1]; omega))
    · show c.1 ≤ lam.colLen c.2 - 1
      omega
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, hU, hL, -⟩ := hp
    have t1 := col_top hx hU
    have t2 := row_start hy hL
    exact Prod.ext (Prod.ext (show lam.colLen x.2 - 1 = x.1 by omega) rfl)
      (Prod.ext rfl (show ν.rowLen y.1 = y.2 by omega))
  · intro c _
    rfl
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, hU, hL, -⟩ := hp
    have t1 := col_top hx hU
    have t2 := row_start hy hL
    rw [pE, ex_mul, mixL, cellWt_eq_wt2, cellWt_eq_wt2, wt2_sub, wt2_add]
    dsimp only
    congr 2 <;> omega

/-- The weights `mixU` of the boxes of `ν` in an active row and column: `mixU (i, j)` is
`ε₁ + ε₂ + deg x - deg y` for the last box `x` of the row `i` and the lowest box `y` of the
column `j` of `λ/ν`. -/
theorem sum_mixU_active :
    ∑ c ∈ ν.cells.filter (Active ν lam), ex (mixU ν lam c) =
      ex (wt2 1 1) * pairSum ν lam (coefU ν lam) := by
  have hc : pairSum ν lam (coefU ν lam) = pairSum ν lam (fun x y =>
      if step .x x ∉ skewCells ν lam ∧ (¬∃ c' ∈ skewCells ν lam, step .y c' = y) ∧ x.1 < y.1
      then 1 else 0) :=
    pairSum_congr fun x _ y _ => by
      unfold coefU nxt prv
      split_ifs <;> simp_all
  rw [hc, pairSum_ind, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun p => (p.1.1, p.2.2))
    (fun c => ((c.1, lam.rowLen c.1 - 1), (ν.colLen c.2, c.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, -, hD, hlt⟩ := hp
    have t4 := col_bottom hy hD
    rw [Finset.mem_filter, YoungDiagram.mem_cells]
    exact ⟨YoungDiagram.mem_iff_lt_colLen.2 (show x.1 < ν.colLen y.2 by omega), ⟨x, hx, rfl⟩,
      ⟨y, hy, rfl⟩⟩
  · intro c hc
    rw [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    obtain ⟨hcn, ⟨z, hz, ez⟩, ⟨z', hz', ez'⟩⟩ := hc
    have a1 : z'.1 < lam.colLen z'.2 := YoungDiagram.mem_iff_lt_colLen.1 (mem_skew.1 hz').1
    have a2 : ¬(z'.1 < ν.colLen z'.2) := fun h =>
      (mem_skew.1 hz').2 (YoungDiagram.mem_iff_lt_colLen.2 h)
    have b1 : z.2 < lam.rowLen z.1 := YoungDiagram.mem_iff_lt_rowLen.1 (mem_skew.1 hz).1
    have b2 : ¬(z.2 < ν.rowLen z.1) := fun h =>
      (mem_skew.1 hz).2 (YoungDiagram.mem_iff_lt_rowLen.2 h)
    have c1 : c.1 < ν.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.1 hcn
    rw [ez'] at a1 a2
    rw [ez] at b1 b2
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨mem_skew.2 ⟨YoungDiagram.mem_iff_lt_rowLen.2 (by omega), fun h => ?_⟩,
      mem_skew.2 ⟨YoungDiagram.mem_iff_lt_colLen.2 (by omega), fun h => ?_⟩⟩, fun h => ?_,
      ?_, ?_⟩
    · have := YoungDiagram.mem_iff_lt_rowLen.1 h
      omega
    · have := YoungDiagram.mem_iff_lt_colLen.1 h
      omega
    · have h' : lam.rowLen c.1 - 1 + 1 < lam.rowLen c.1 :=
        YoungDiagram.mem_iff_lt_rowLen.1 (mem_skew.1 h).1
      omega
    · rintro ⟨c', hc', e⟩
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      change c'.1 + 1 = ν.colLen c.2 at e1
      change c'.2 = c.2 at e2
      exact (mem_skew.1 hc').2 (YoungDiagram.mem_iff_lt_colLen.2 (by rw [e2]; omega))
    · show c.1 < ν.colLen c.2
      exact c1
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, hR, hD, -⟩ := hp
    have t3 := row_end hx hR
    have t4 := col_bottom hy hD
    exact Prod.ext (Prod.ext rfl (show lam.rowLen x.1 - 1 = x.2 by omega))
      (Prod.ext (show ν.colLen y.2 = y.1 by omega) rfl)
  · intro c _
    rfl
  · rintro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hx, hy⟩, hR, hD, -⟩ := hp
    have t3 := row_end hx hR
    have t4 := col_bottom hy hD
    rw [pE, ex_mul, mixU, cellWt_eq_wt2, cellWt_eq_wt2, wt2_sub, wt2_add]
    dsimp only
    congr 2 <;> omega

/-! ## The pairs of the normal weights -/

variable (ν lam)

/-- The pairs `(x, y)` of boxes of `λ/ν` that give a normal weight `ε₁ + ε₂ + deg x - deg y`.
Either `y` is before `x` in the order of the contents, and `x` has an upper neighbour and `y`
has none, or `x` has no left and no upper neighbour and `y` has a left neighbour. Or `x` is
before `y`, and `y` has a lower neighbour and `x` has none, or `x` has a right neighbour and
`y` has no right and no lower neighbour. -/
def NormalPair (x y : ℕ × ℕ) : Prop :=
  (ct y < ct x ∧ ((step .y x ∈ skewCells ν lam ∧ step .y y ∉ skewCells ν lam) ∨
    (((¬∃ c' ∈ skewCells ν lam, step .x c' = x) ∧ step .y x ∉ skewCells ν lam) ∧
      ∃ c' ∈ skewCells ν lam, step .x c' = y))) ∨
  (ct x < ct y ∧ (((¬∃ c' ∈ skewCells ν lam, step .y c' = x) ∧
      ∃ c' ∈ skewCells ν lam, step .y c' = y) ∨
    (step .x x ∈ skewCells ν lam ∧ (step .x y ∉ skewCells ν lam ∧
      ¬∃ c' ∈ skewCells ν lam, step .y c' = y))))

/-- The pairs of boxes of `λ/ν` in `NormalPair`. -/
def normalPairs : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (skewCells ν lam ×ˢ skewCells ν lam).filter fun p => NormalPair ν lam p.1 p.2

/-- The weights normal to the chart, apart from those of the hook: the two mixed weights of
each box of `ν` outside the active rows or outside the active columns, and
`ε₁ + ε₂ + deg x - deg y` for each pair of `NormalPair`. -/
def ribbonNormalWts : Multiset (TBasis →₀ ℤ) :=
  (ν.cells.filter fun c => ¬Active ν lam c).val.map (mixL ν lam) +
    (ν.cells.filter fun c => ¬Active ν lam c).val.map (mixU ν lam) +
    (normalPairs ν lam).val.map fun p => wt2 1 1 + (cellWt p.1 - cellWt p.2)

variable {ν lam}

/-- The indicator of `(a ∧ ¬b) ∨ ((¬c ∧ ¬a) ∧ d)` when `c` and `a` exclude each other. -/
private theorem ind_aux1 {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable ((a ∧ ¬b) ∨ ((¬c ∧ ¬a) ∧ d))] (h : ¬(c ∧ a)) :
    (if a then (1 : ℤ) else 0) * (1 - if b then 1 else 0) +
      (1 - (if c then 1 else 0) - if a then 1 else 0) * (if d then 1 else 0) =
    if (a ∧ ¬b) ∨ ((¬c ∧ ¬a) ∧ d) then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- The indicator of `(¬a ∧ b) ∨ (c ∧ (¬d ∧ ¬b))` when `d` and `b` exclude each other. -/
private theorem ind_aux2 {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable ((¬a ∧ b) ∨ (c ∧ (¬d ∧ ¬b)))] (h : ¬(d ∧ b)) :
    (1 - if a then (1 : ℤ) else 0) * (if b then 1 else 0) +
      (if c then 1 else 0) * (1 - (if d then 1 else 0) - if b then 1 else 0) =
    if (¬a ∧ b) ∨ (c ∧ (¬d ∧ ¬b)) then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all

/-- On a skew shape without squares `coefN` is the indicator of `NormalPair`. -/
theorem coefN_eq (hsq : NoSquare ν lam) (x y : ℕ × ℕ) :
    coefN ν lam x y = if NormalPair ν lam x y then 1 else 0 := by
  rcases lt_trichotomy (ct x) (ct y) with h | h | h
  · have n : ¬ct y < ct x := by omega
    rw [coefN, ite_eq_right n, ite_eq_left h, zero_add]
    simp only [nxt, prv]
    refine (ind_aux2 fun hh => not_right_down hsq hh.1 hh.2).trans (if_congr ?_ rfl rfl)
    exact ⟨fun hp => Or.inr ⟨h, hp⟩, fun hp => hp.elim (fun hg => (n hg.1).elim) fun hl => hl.2⟩
  · have n1 : ¬ct y < ct x := by omega
    have n2 : ¬ct x < ct y := by omega
    have n3 : ¬NormalPair ν lam x y := fun hp =>
      hp.elim (fun hg => n1 hg.1) fun hl => n2 hl.1
    rw [coefN, ite_eq_right n1, ite_eq_right n2, ite_eq_right n3, add_zero]
  · have n : ¬ct x < ct y := by omega
    rw [coefN, ite_eq_left h, ite_eq_right n, add_zero]
    simp only [nxt, prv]
    refine (ind_aux1 fun hh => not_left_up hsq hh.1 hh.2).trans (if_congr ?_ rfl rfl)
    exact ⟨fun hp => Or.inl ⟨h, hp⟩, fun hp => hp.elim (fun hg => hg.2) fun hl => (n hl.1).elim⟩

/-- The weight of a step to the right is `ε₁`. -/
theorem dirWt_x : dirWt .x = wt2 1 0 := by simp [dirWt, wt2]

/-- The weight of a step up is `ε₂`. -/
theorem dirWt_y : dirWt .y = wt2 0 1 := by simp [dirWt, wt2]

/-- **The character of the normal weights of a skew shape without squares.** Let `ν ⊆ λ` and
let `λ/ν` have no `2 × 2` square. With `Q_H`, `Q_V` the characters of the boxes of `λ/ν` with a
right and with an upper neighbour, `Q_S = Q_W - Q_H - v Q_V` and `Q_T = Q_W - u Q_H - Q_V`, the
weights `ribbonNormalWts ν lam` have the character
`conj Q_ν + uv Q_λ - (1-u)(1-v) Q_λ conj Q_ν +
  uv (Q_V conj Q_W + Q_H conj Q_W + Q_S conj(v Q_V) + Q_T conj(u Q_H) - Q_W conj Q_W)`. -/
theorem ribbonNormal_char (hle : ν ≤ lam) (hsq : NoSquare ν lam) :
    ((ribbonNormalWts ν lam).map ex).sum =
      conj (qChar ν.cells) + ex (wt2 1 0) * ex (wt2 0 1) * qChar lam.cells -
        (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar lam.cells * conj (qChar ν.cells) +
      ex (wt2 1 1) * (wSum ν lam (nxt ν lam .y) * conj (qChar (skewCells ν lam)) +
        wSum ν lam (nxt ν lam .x) * conj (qChar (skewCells ν lam)) +
        (qChar (skewCells ν lam) - wSum ν lam (nxt ν lam .x) -
            ex (wt2 0 1) * wSum ν lam (nxt ν lam .y)) *
          conj (ex (wt2 0 1) * wSum ν lam (nxt ν lam .y)) +
        (qChar (skewCells ν lam) - ex (wt2 1 0) * wSum ν lam (nxt ν lam .x) -
            wSum ν lam (nxt ν lam .y)) *
          conj (ex (wt2 1 0) * wSum ν lam (nxt ν lam .x)) -
        qChar (skewCells ν lam) * conj (qChar (skewCells ν lam))) := by
  have hm := mixedChar_eq ν lam
  have hfil : lam.cells.filter (fun c => ¬Active ν lam c) =
      ν.cells.filter (fun c => ¬Active ν lam c) := by
    ext c
    simp only [Finset.mem_filter, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨hc, hn⟩
      refine ⟨?_, hn⟩
      by_contra hcν
      exact hn ⟨⟨c, mem_skew.2 ⟨hc, hcν⟩, rfl⟩, ⟨c, mem_skew.2 ⟨hc, hcν⟩, rfl⟩⟩
    · rintro ⟨hc, hn⟩
      exact ⟨hle hc, hn⟩
  have hL : ∑ c ∈ lam.cells, ex (mixL ν lam c) =
      ex (wt2 1 1) * pairSum ν lam (coefL ν lam) +
        ∑ c ∈ ν.cells.filter (fun c => ¬Active ν lam c), ex (mixL ν lam c) := by
    rw [← Finset.sum_filter_add_sum_filter_not lam.cells (Active ν lam), sum_mixL_active, hfil]
  have hU : ∑ c ∈ ν.cells, ex (mixU ν lam c) =
      ex (wt2 1 1) * pairSum ν lam (coefU ν lam) +
        ∑ c ∈ ν.cells.filter (fun c => ¬Active ν lam c), ex (mixU ν lam c) := by
    rw [← Finset.sum_filter_add_sum_filter_not ν.cells (Active ν lam), sum_mixU_active]
  have hN : ∑ p ∈ normalPairs ν lam, ex (wt2 1 1 + (cellWt p.1 - cellWt p.2)) =
      ex (wt2 1 1) * pairSum ν lam (coefN ν lam) := by
    have e : pairSum ν lam (coefN ν lam) =
        pairSum ν lam (fun x y => if NormalPair ν lam x y then 1 else 0) :=
      pairSum_congr fun x _ y _ => coefN_eq hsq x y
    rw [e, pairSum_ind, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => (ex_mul _ _).symm
  have hT := pairSum_coefT_eq ν lam
  rw [wSum_prv, wSum_prv, dirWt_x, dirWt_y, pairSum_coefT hsq] at hT
  have hch : ((ribbonNormalWts ν lam).map ex).sum =
      ∑ c ∈ ν.cells.filter (fun c => ¬Active ν lam c), ex (mixL ν lam c) +
        ∑ c ∈ ν.cells.filter (fun c => ¬Active ν lam c), ex (mixU ν lam c) +
        ∑ p ∈ normalPairs ν lam, ex (wt2 1 1 + (cellWt p.1 - cellWt p.2)) := by
    simp only [ribbonNormalWts, Multiset.map_add, Multiset.sum_add, Multiset.map_map]
    rfl
  rw [hL, hU] at hm
  rw [hch, hN]
  linear_combination hm + ex (wt2 1 1) * hT

/-! ## The signs of the normal weights -/

/-- The sign condition on a weight `α ε₁ + β ε₂`: either `α > 0` and `β ≤ 0`, or `α ≤ 0` and
`β > 0`. Then `u^α v^{-β}` is a monomial `q^i t^j` in the first case and the inverse of one in
the second, with `(i, j) ≠ (0, 0)`. -/
def NormalSign (w : TBasis →₀ ℤ) : Prop :=
  (0 < w TBasis.e1 ∧ w TBasis.e2 ≤ 0) ∨ (w TBasis.e1 ≤ 0 ∧ 0 < w TBasis.e2)

/-- Two boxes of a column of `λ/ν`: the upper one has a lower neighbour and the lower one has an
upper neighbour in `λ/ν`. -/
theorem col_down {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam) (hy : y ∈ skewCells ν lam)
    (h1 : x.2 = y.2) (h2 : y.1 < x.1) :
    (∃ c' ∈ skewCells ν lam, step .y c' = x) ∧ step .y y ∈ skewCells ν lam := by
  constructor
  · refine ⟨(x.1 - 1, x.2), skew_between hy hx (by omega) (by omega) (by omega) le_rfl, ?_⟩
    exact Prod.ext (show x.1 - 1 + 1 = x.1 by omega) rfl
  · exact skew_between hy hx (i := y.1 + 1) (j := y.2) (by omega) le_rfl (by omega) (by omega)

/-- The mixed weight `mixL` of a box of `ν ⊆ λ` is `-a_ν ε₁ + (l_λ + 1) ε₂`, of the second
sign. -/
theorem normalSign_mixL (hle : ν ≤ lam) {c : ℕ × ℕ} (hc : c ∈ ν) :
    NormalSign (mixL ν lam c) := by
  have h1 : c.2 < ν.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.1 hc
  have h2 : c.1 < lam.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.1 (hle hc)
  refine Or.inr ⟨?_, ?_⟩
  · rw [mixL, wt2_e1]
    omega
  · rw [mixL, wt2_e2]
    omega

/-- The mixed weight `mixU` of a box of `ν ⊆ λ` is `(a_λ + 1) ε₁ - l_ν ε₂`, of the first
sign. -/
theorem normalSign_mixU (hle : ν ≤ lam) {c : ℕ × ℕ} (hc : c ∈ ν) :
    NormalSign (mixU ν lam c) := by
  have h1 : c.2 < lam.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.1 (hle hc)
  have h2 : c.1 < ν.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.1 hc
  refine Or.inl ⟨?_, ?_⟩
  · rw [mixU, wt2_e1]
    omega
  · rw [mixU, wt2_e2]
    omega

/-- The weight of a pair of boxes is `(1 + c_x - c_y) ε₁ + (1 + r_x - r_y) ε₂`. -/
theorem pair_wt (x y : ℕ × ℕ) :
    wt2 1 1 + (cellWt x - cellWt y) =
      wt2 (1 + ((x.2 : ℤ) - y.2)) (1 + ((x.1 : ℤ) - y.1)) := by
  rw [cellWt_eq_wt2, cellWt_eq_wt2, wt2_sub, wt2_add]

/-- **The sign of the weight of a pair of `NormalPair`.** If `y` is before `x` in the order of
the contents, the two boxes are in different rows and the weight has the first sign. If `x` is
before `y`, they are in different columns and the weight has the second sign. Two boxes of a
row or of a column are excluded because no box of a skew shape without squares has both a left
and an upper neighbour, or both a right and a lower neighbour. -/
theorem normalSign_pair (hsq : NoSquare ν lam) {x y : ℕ × ℕ} (hx : x ∈ skewCells ν lam)
    (hy : y ∈ skewCells ν lam) (h : NormalPair ν lam x y) :
    NormalSign (wt2 1 1 + (cellWt x - cellWt y)) := by
  rw [pair_wt]
  rcases h with ⟨hct, hc⟩ | ⟨hct, hc⟩
  · obtain ⟨h1, h2⟩ := ct_lt hsq hy hx hct
    have hrow : x.1 ≠ y.1 := by
      intro hr
      have h3 : y.2 < x.2 := by
        unfold ct at hct
        omega
      obtain ⟨hL, -⟩ := row_left hx hy hr h3
      rcases hc with ⟨hU, -⟩ | ⟨⟨hnL, -⟩, -⟩
      · exact not_left_up hsq hL hU
      · exact hnL hL
    refine Or.inl ⟨?_, ?_⟩
    · rw [wt2_e1]
      omega
    · rw [wt2_e2]
      omega
  · obtain ⟨h1, h2⟩ := ct_lt hsq hx hy hct
    have hcol : x.2 ≠ y.2 := by
      intro hc'
      have h3 : y.1 < x.1 := by
        unfold ct at hct
        omega
      obtain ⟨hD, -⟩ := col_down hx hy hc' h3
      rcases hc with ⟨hnD, -⟩ | ⟨hR, -⟩
      · exact hnD hD
      · exact not_right_down hsq hR hD
    refine Or.inr ⟨?_, ?_⟩
    · rw [wt2_e1]
      omega
    · rw [wt2_e2]
      omega

/-- Every weight of `ribbonNormalWts ν lam` satisfies the sign condition, for `ν ⊆ λ` and
`λ/ν` without squares. -/
theorem normalSign_ribbon (hle : ν ≤ lam) (hsq : NoSquare ν lam) {w : TBasis →₀ ℤ}
    (hw : w ∈ ribbonNormalWts ν lam) : NormalSign w := by
  simp only [ribbonNormalWts, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, YoungDiagram.mem_cells, normalPairs, Finset.mem_product] at hw
  rcases hw with (⟨c, ⟨hc, -⟩, rfl⟩ | ⟨c, ⟨hc, -⟩, rfl⟩) | ⟨p, ⟨⟨hx, hy⟩, hp⟩, rfl⟩
  · exact normalSign_mixL hle hc
  · exact normalSign_mixU hle hc
  · exact normalSign_pair hsq hx hy hp

end SymFun.HookRibbon
