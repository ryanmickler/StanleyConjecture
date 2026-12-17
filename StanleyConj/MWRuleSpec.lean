import StanleyConj.MWRulePartB
import StanleyConj.WeightZero

/-!
# The rule of Matveev–Wei: `rule_spec` and `mw_rule`

This file proves that the diagram of the rule of `StanleyConj/MWRule.lean` has weight `0` and
gives its value, first for hooks in a commutative group (`rule_spec`) and then for the Macdonald
hooks (`mw_rule`). Rows and columns are numbered from `0`. `Aλ`, `Bλ`, `Aμ`, `Bμ`, `Bν` are the
cells of `λ` in Part A, of `λ` named by Part B, of `μ` in Part A, of `μ` put back by Part B, and
of `ν` named by Part B.

**Sources.**
* `matveev_wei_notes.md` (`stanley/hidden_structure_2/`, notes of 5 December 2026), §10.3 and
  §10.4, Step 6. Ours. Below, "note §n" means `matveev_wei_notes.md` §n.
* K. Matveev, Y. Wei, arXiv:2301.06500v1, Theorem 1.4, as the hypothesis
  `matveev_wei_2301_06500v1_thm_1_4_pair_form` of `mw_rule`.

* `rule_spec`: the cells of `λ` in state U are the disjoint union of `Aλ` and `Bλ`, and the cells
  of `μ` in state U are `Aμ \ Bμ` with `Bμ ⊆ Aμ`. The value and the weight then follow from
  `value_ofPreds`, `weight_ofPreds`, `size_lam_eq` and the exports of `MWRulePartA.lean` and
  `MWRulePartB.lean`.
* `mw_rule`: `rule_spec` in the group `ℚ(q,t)ˣ`, with the units `macUpperUnit a l`,
  `macLowerUnit a l` of the Macdonald hooks and the unit `macBUnit A l` of `macB A l`, followed
  by the coercion `ℚ(q,t)ˣ → ℚ(q,t)` and the hypothesis `matveev_wei_2301_06500v1_thm_1_4_pair_form`. The steps (M1) to (M6)
  are: `SymFun.one_sub_macQ_zpow_mul_macT_pow_ne_zero`, `macB_ne_zero`,
  `macBUnit_eq_div`, `MWTab.val_pairProd_macBUnit` and `MWTab.val_psiBlocks_macBUnit`,
  `StanleyDiagram.map_value_hookOf`, and `val_prod_macLowerUnit` with `val_prod_macUpperUnit`.
-/

open YoungDiagram SymFun StanleyDiagram

/-! ## `rule_spec` -/

/-- In a commutative group, `x₁ x₂ / (x₃ x₅) = (x₂ x₄ / x₅) · (x₁ / (x₃ x₄))`. -/
lemma MWTab.mul_div_mul_eq {G : Type*} [CommGroup G] (x₁ x₂ x₃ x₄ x₅ : G) :
    x₁ * x₂ / (x₃ * x₅) = x₂ * x₄ / x₅ * (x₁ / (x₃ * x₄)) := by
  rw [div_mul_div_comm, mul_right_comm x₂ x₄ x₁, ← mul_assoc x₅ x₃ x₄,
    mul_div_mul_right_eq_div, mul_comm x₂ x₁, mul_comm x₅ x₃]

/-- **The rule, combinatorial form** (note §10.3 and §10.4, Steps 3 to 6). Let `hU`, `hL` be
hooks with values in a commutative group, as functions of (arm, leg), and let `b` be a function
with `b(a, l) = hL(a, l) / hU(a, l)` for natural `a` and arbitrary elsewhere. For the columns `Y`
of a tableau that satisfy the column condition, with `λ_j = μ_j + χ_j(Y)`, `ν_r` the number of
columns with more than `r` entries, and the row gaps `μ_j - μ_{j+1} ≥ N j (j+1)`, the diagram `D`
of the rule has weight `0`, and its value `[D]` is the value `Π_μ hL · Π_ν hL · Π_λ hU` of the
diagram with every cell in state L, times `psiBlocks b` (the factor `ψ`) and `pairProd μ lam b`
(the double product of the pair form). -/
theorem rule_spec {G : Type*} [CommGroup G] (hU hL : ℕ → ℕ → G) (b : ℤ → ℕ → G)
    (hb : ∀ a l : ℕ, b a l = hL a l / hU a l)
    (Y : MWTab) (hC : Y.ColCond)
    (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    value (hookOf hU hL) (Y.ruleDiagram μ ν lam) =
      (∏ c ∈ μ.cells, hL (μ.arm c) (μ.leg c)) * (∏ c ∈ ν.cells, hL (ν.arm c) (ν.leg c)) *
        (∏ c ∈ lam.cells, hU (lam.arm c) (lam.leg c)) *
        (Y.psiBlocks b * Y.pairProd μ lam b) := by
  have hlamU : lam.cells.filter (fun c => Y.PartALam μ lam c ∨ Y.PartBLam lam c) =
      lam.cells.filter (Y.PartALam μ lam) ∪ lam.cells.filter (Y.PartBLam lam) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hdisj : Disjoint (lam.cells.filter (Y.PartALam μ lam))
      (lam.cells.filter (Y.PartBLam lam)) := by
    rw [Finset.disjoint_filter]
    intro c _ hA hB
    have h1 := Y.one_le_leg_of_partALam μ lam hA
    have h2 := Y.leg_eq_zero_of_partBLam hB
    omega
  have hmuD : μ.cells.filter (fun c => Y.PartAMu μ lam c ∧ ¬ Y.PartBMu μ lam c) =
      μ.cells.filter (Y.PartAMu μ lam) \ μ.cells.filter (Y.PartBMu μ lam) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : μ.cells.filter (Y.PartBMu μ lam) ⊆ μ.cells.filter (Y.PartAMu μ lam) := by
    intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, (Y.mem_cells_partAMu_of_partBMu hC hlam hgap hc.2).2⟩
  rw [Y.ruleDiagram_eq_ofPreds]
  refine ⟨?_, ?_⟩
  · rw [weight_ofPreds, hlamU, hmuD, Finset.card_union_of_disjoint hdisj,
      Finset.card_sdiff_of_subset hsub, Y.size_lam_eq μ ν lam hlam hnu]
    have e1 := Y.card_partALam_eq_card_partAMu hC μ lam hlam hgap
    have e2 := Y.card_partBLam_add_card_partBMu hC μ ν lam hlam hnu hgap
    have e3 := Finset.card_le_card hsub
    omega
  · rw [value_ofPreds, hlamU, hmuD, Finset.prod_union hdisj,
      ← Y.partA_prod_div_eq_pairProd hU hL b hb hC μ lam hlam hgap,
      ← Y.partB_prod_div_eq_psiBlocks hU hL b hb hC μ ν lam hlam hnu hgap]
    congr 1
    rw [← Finset.prod_sdiff hsub]
    exact MWTab.mul_div_mul_eq _ _ _ _ _

/-! ## (M1), (M2): nonvanishing in `ℚ(q,t)` -/

namespace SymFun

/-- `q^m ≠ t^n` in `ℚ(q,t)` for `m ≥ 1`: the monomials `X 0 ^ m` and `X 1 ^ n` of `ℚ[q,t]` are
different, since they differ at `(q, t) = (0, 1)`. -/
theorem macQ_pow_ne_macT_pow {m : ℕ} (n : ℕ) (hm : m ≠ 0) : (macQ ^ m : QQt) ≠ macT ^ n := by
  intro h
  have hp : (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) ℚ) = MvPolynomial.X 1 ^ n := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    simpa [macQ, macT] using h
  have := congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) hp
  simp [zero_pow hm] at this

/-- **(M1)** `1 - q^A t^n ≠ 0` in `ℚ(q,t)` for an integer `A` and a natural `n` that are not
both `0`. For `A < 0` the equation `1 = q^A t^n` is `q^(-A) = t^n`. -/
theorem one_sub_macQ_zpow_mul_macT_pow_ne_zero {A : ℤ} {n : ℕ} (h : A ≠ 0 ∨ n ≠ 0) :
    (1 - macQ ^ A * macT ^ n : QQt) ≠ 0 := by
  obtain ⟨m, rfl | rfl⟩ := A.eq_nat_or_neg
  · rw [zpow_natCast]
    exact one_sub_macQ_pow_mul_macT_pow_ne_zero (by exact_mod_cast h)
  · obtain rfl | hm := eq_or_ne m 0
    · rw [Nat.cast_zero, neg_zero, ← Nat.cast_zero (R := ℤ), zpow_natCast]
      exact one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (by simpa using h))
    · intro h0
      rw [zpow_neg, zpow_natCast, sub_eq_zero] at h0
      have hq : (macQ ^ m : QQt) ≠ 0 := pow_ne_zero _ macQ_ne_zero
      apply macQ_pow_ne_macT_pow n hm
      calc macQ ^ m = macQ ^ m * ((macQ ^ m)⁻¹ * macT ^ n) := by rw [← h0, mul_one]
        _ = macT ^ n := by rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul]

end SymFun

noncomputable section

/-- **(M2)** `b(A, l) = (1 - q^A t^(l+1)) / (1 - q^(A+1) t^l)` is nonzero unless
`(A, l) = (-1, 0)`. -/
theorem macB_ne_zero {A : ℤ} {l : ℕ} (h : A ≠ -1 ∨ l ≠ 0) : macB A l ≠ 0 := by
  unfold macB
  refine div_ne_zero (one_sub_macQ_zpow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero l))) ?_
  refine one_sub_macQ_zpow_mul_macT_pow_ne_zero ?_
  rcases h with h | h
  · left
    omega
  · right
    exact h

/-! ## (M3): the hooks and `b` as units of `ℚ(q,t)` -/

/-- The upper Macdonald hook `1 - q^(a+1) t^l` of arm `a` and leg `l`, as a unit of `ℚ(q,t)`.
It is the factor of `c'_λ` in Macdonald VI (8.1′), p. 352. -/
def macUpperUnit (a l : ℕ) : QQtˣ :=
  Units.mk0 (1 - macQ ^ (a + 1) * macT ^ l)
    (one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero a)))

/-- The lower Macdonald hook `1 - q^a t^(l+1)` of arm `a` and leg `l`, as a unit of `ℚ(q,t)`.
It is the factor of `c_λ` in Macdonald VI (8.1), p. 352. -/
def macLowerUnit (a l : ℕ) : QQtˣ :=
  Units.mk0 (1 - macQ ^ a * macT ^ (l + 1))
    (one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero l)))

open Classical in
/-- `macB A l` as a unit of `ℚ(q,t)` when it is nonzero, and `1` when it is `0`. By
`macB_ne_zero`, the second case occurs only at `(A, l) = (-1, 0)`. -/
def macBUnit (A : ℤ) (l : ℕ) : QQtˣ :=
  if h : macB A l = 0 then 1 else Units.mk0 (macB A l) h

/-- If `macB A l ≠ 0`, the value in `ℚ(q,t)` of the unit `macBUnit A l` is `macB A l`. -/
theorem val_macBUnit {A : ℤ} {l : ℕ} (h : macB A l ≠ 0) : (macBUnit A l : QQt) = macB A l := by
  rw [macBUnit, dif_neg h, Units.val_mk0]

/-- **(M3)** For natural `a`, `macBUnit a l` is the lower hook divided by the upper hook. -/
theorem macBUnit_eq_div (a l : ℕ) : macBUnit a l = macLowerUnit a l / macUpperUnit a l := by
  apply Units.ext
  have e : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by omega
  rw [val_macBUnit (macB_ne_zero (Or.inl (by omega))), Units.val_div_eq_div_val, macB, e,
    zpow_natCast, zpow_natCast]
  rfl

/-! ## (M4): `pairProd` and `psiBlocks` of `macBUnit` -/

/-- **(M4), `pairProd`.** Under the row gaps, the value in `ℚ(q,t)` of `pairProd μ lam macBUnit`
is `pairProd μ lam macB`. No factor has the argument `(-1, 0)`: the numerators have leg
`k - j ≥ 1`, and a denominator with leg `0` has `k = j + 1` and arm
`μ_j - μ_{j+1} - 1 - x ≥ 0`, since `x < N j (j+1) ≤ μ_j - μ_{j+1}`. -/
theorem MWTab.val_pairProd_macBUnit (Y : MWTab) (μ lam : YoungDiagram)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    ((Y.pairProd μ lam macBUnit : QQtˣ) : QQt) = Y.pairProd μ lam macB := by
  unfold MWTab.pairProd
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [Finset.mem_range] at hj hx
  have hden : (μ.rowLen j : ℤ) - μ.rowLen k - 1 - x ≠ -1 ∨ k - j - 1 ≠ 0 := by
    by_cases hk : k = j + 1
    · subst hk
      have := hgap j
      left
      omega
    · right
      omega
  rw [Units.val_div_eq_div_val, val_macBUnit (macB_ne_zero (Or.inr (by omega))),
    val_macBUnit (macB_ne_zero hden)]

/-- **(M4), `psiBlocks`.** The value in `ℚ(q,t)` of `psiBlocks macBUnit` is `psiBlocks macB`: its
arguments `(a, 0)` have natural `a`. -/
theorem MWTab.val_psiBlocks_macBUnit (Y : MWTab) :
    ((Y.psiBlocks macBUnit : QQtˣ) : QQt) = Y.psiBlocks macB := by
  unfold MWTab.psiBlocks
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun L _ => ?_
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Units.val_zpow_eq_zpow_val, val_macBUnit (macB_ne_zero (Or.inl (by omega)))]

/-! ## (M5), (M6): from `ℚ(q,t)ˣ` to `ℚ(q,t)` -/

/-- **(M5)** A monoid homomorphism `f` sends the value of a diagram for the hooks `hU`, `hL` to
the value of the same diagram for the hooks `f ∘ hU`, `f ∘ hL`. -/
theorem StanleyDiagram.map_value_hookOf {μ ν lam : YoungDiagram} {M N : Type*} [CommMonoid M]
    [CommMonoid N] (f : M →* N) (hU hL : ℕ → ℕ → M) (D : StanleyDiagram μ ν lam) :
    f (value (hookOf hU hL) D) =
      value (hookOf (fun a l => f (hU a l)) (fun a l => f (hL a l))) D := by
  have e : ∀ s σ c, f (hookOf hU hL s σ c) =
      hookOf (fun a l => f (hU a l)) (fun a l => f (hL a l)) s σ c := by
    intro s σ c
    cases s <;> rfl
  simp only [value, map_mul, map_prod, e]

/-- The value in `ℚ(q,t)` of the value of a diagram for the hooks `macUpperUnit`,
`macLowerUnit` is its value for the Macdonald hooks `macHook` (`MWRule.lean`). -/
theorem val_value_hookOf_macUnits {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) :
    ((value (hookOf macUpperUnit macLowerUnit) D : QQtˣ) : QQt) =
      value (macHook macQ macT) D := by
  rw [macHook_eq_hookOf]
  exact map_value_hookOf (Units.coeHom QQt) macUpperUnit macLowerUnit D

/-- **(M6)** The product of the lower hooks of the cells of `σ` is `c_σ(q,t)` (`macC`). -/
theorem val_prod_macLowerUnit (σ : YoungDiagram) :
    ((∏ c ∈ σ.cells, macLowerUnit (σ.arm c) (σ.leg c) : QQtˣ) : QQt) = macC macQ macT σ := by
  rw [Units.coe_prod]
  rfl

/-- **(M6)** The value in `ℚ(q,t)` of the product of the units `macUpperUnit` over the cells of
`σ` is the product of the upper hooks `1 - q^{a+1} t^l` (`macUpper`) of the cells of `σ`. -/
theorem val_prod_macUpperUnit (σ : YoungDiagram) :
    ((∏ c ∈ σ.cells, macUpperUnit (σ.arm c) (σ.leg c) : QQtˣ) : QQt) =
      ∏ c ∈ σ.cells, macUpper macQ macT σ c := by
  rw [Units.coe_prod]
  rfl

/-! ## `mw_rule` -/

/-- **The rule for the Macdonald coefficient** (note §10.3). Under `matveev_wei_2301_06500v1_thm_1_4_pair_form` (the pair form of
Matveev–Wei's Theorem 1.4, `MWRule.lean`, proved as `matveev_wei_2301_06500v1_thm_1_4_pair_form_holds` in
`MacPieriHolds.lean`), for a Macdonald family `P` and the columns `Y` of a
semistandard tableau that satisfy the column condition, with `λ_j = μ_j + χ_j(Y)`, `ν_r` the
number of columns with more than `r` entries, and the row gaps `μ_j - μ_{j+1} ≥ N j (j+1)`, the
diagram `D` of the rule has weight `0` and `⟨J_μ J_ν, J_λ⟩_{q,t} = [D]` with Macdonald hooks. -/
theorem mw_rule (hMW : matveev_wei_2301_06500v1_thm_1_4_pair_form) (P : YoungDiagram → SymFun QQt)
    (hP : IsMacdonaldP macQ macT P) (Y : MWTab) (hss : Y.Semistandard) (hC : Y.ColCond)
    (μ ν lam : YoungDiagram)
    (hlam : ∀ j, lam.rowLen j = μ.rowLen j + Y.chi j)
    (hnu : ∀ r, ν.rowLen r = (Y.cols.filter fun C => r < C.card).length)
    (hgap : ∀ j, μ.rowLen (j + 1) + Y.N j (j + 1) ≤ μ.rowLen j) :
    weight (Y.ruleDiagram μ ν lam) = 0 ∧
    macPair macQ macT P μ ν lam = value (macHook macQ macT) (Y.ruleDiagram μ ν lam) := by
  obtain ⟨hw, hv⟩ := rule_spec macUpperUnit macLowerUnit macBUnit macBUnit_eq_div Y hC μ ν lam
    hlam hnu hgap
  refine ⟨hw, ?_⟩
  rw [hMW P hP Y μ ν lam hss hC hlam hnu hgap, ← val_value_hookOf_macUnits, hv]
  simp only [Units.val_mul]
  rw [val_prod_macLowerUnit, val_prod_macLowerUnit, val_prod_macUpperUnit,
    Y.val_psiBlocks_macBUnit, Y.val_pairProd_macBUnit μ lam hgap]

end
