import StanleyConj.HookRibbonShelling
import Mathlib.RingTheory.LaurentSeries

/-!
# Nonnegative shifts from power series

Let `c_k` be integral exponent vectors and `B_k` finite sets of sites with nonzero ordinary
exponents `v_e`. Suppose that for every variable `w` the sum
`Σ_k g^{c_k} ∏_{e ∈ B_k} (1 - g^{v_e})` at the test point `lsPoint w` is a power series. Then
every shift `c_k` has nonnegative exponents (`shift_nonneg_of_powerSeries`). This is the argument
at the end of the proof of Lemma 2 of `mixed_hook_shells.md` (GPT Astra 6.3, unpublished,
`6a9e64d`). There it is applied with the polynomiality of the active factor, and
`HookRibbonActiveSeries` applies it with the weaker property that the active factor is a power
series at each test point.

**Proof.** Fix a variable `w` and suppose that the least exponent `m` of `w` among the shifts is
negative. The test point is the Laurent series over `ℚ` with `w ↦ X` and the other variables at
`1/2`, or at `1/3` for `t`. It is admissible (`admissible_lsPoint`). Each product
`∏ (1 - g^{v_e})` is a power series with a positive constant term, since every value of a nonzero
monomial at `X = 0` lies in `[0, 1)`. The coefficient of `X^m` in the sum is a sum of positive
rationals over the terms with `c_k(w) = m`, and in a power series it is zero.
-/

noncomputable section

open Finset

namespace SymFun.HookRibbon.LeadingTerm

variable {p : ℕ}

/-- At values in `[0, 1)`, a monomial with a nonzero exponent has value less than one. -/
theorem mono_lt_one {x : HookVar p → ℚ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∀ v, x v < 1)
    {e : HookVar p →₀ ℕ} (he : e ≠ 0) : mono x e < 1 := by
  obtain ⟨v, hv⟩ : ∃ v, e v ≠ 0 := by
    by_contra h
    push Not at h
    exact he (Finsupp.ext h)
  rw [mono_eq_prod, ← Finset.mul_prod_erase univ _ (mem_univ v)]
  have hle : ∏ u ∈ univ.erase v, x u ^ e u ≤ 1 :=
    Finset.prod_le_one (fun u _ => pow_nonneg (h0 u) _) fun u _ =>
      pow_le_one₀ (h0 u) (h1 u).le
  calc x v ^ e v * ∏ u ∈ univ.erase v, x u ^ e u ≤ x v ^ e v * 1 :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg (h0 v) _)
    _ < 1 := by rw [mul_one]; exact pow_lt_one₀ (h0 v) (h1 v) hv

/-- The base values: `1/3` at `t` and `1/2` at every other variable. -/
def baseVal (v : HookVar p) : ℚ := if v = HookVar.t then 1 / 3 else 1 / 2

theorem baseVal_pos (v : HookVar p) : 0 < baseVal v := by
  unfold baseVal; split_ifs <;> norm_num

/-- The test point in power series: the variable `X` at `w` and the base values elsewhere. -/
def psPoint (w v : HookVar p) : PowerSeries ℚ :=
  if v = w then PowerSeries.X else PowerSeries.C (baseVal v)

/-- The constant terms of the test point: `0` at `w` and the base values elsewhere. -/
def constVal (w v : HookVar p) : ℚ := if v = w then 0 else baseVal v

theorem constantCoeff_psPoint (w v : HookVar p) :
    PowerSeries.constantCoeff (psPoint w v) = constVal w v := by
  unfold psPoint constVal; split_ifs <;> simp

theorem constVal_nonneg (w v : HookVar p) : 0 ≤ constVal w v := by
  unfold constVal; split_ifs
  · exact le_rfl
  · exact (baseVal_pos v).le

theorem constVal_lt_one (w v : HookVar p) : constVal w v < 1 := by
  unfold constVal baseVal; split_ifs <;> norm_num

/-- The test point in Laurent series. -/
def lsPoint (w v : HookVar p) : LaurentSeries ℚ := HahnSeries.ofPowerSeries ℤ ℚ (psPoint w v)

/-- The value `∏_v G_v^{e_v}` of a monomial at the test point in power series. -/
def psMono (w : HookVar p) (e : HookVar p →₀ ℕ) : PowerSeries ℚ := ∏ v, psPoint w v ^ e v

/-- A monomial at the test point in Laurent series is the image of its power series value. -/
theorem mono_lsPoint (w : HookVar p) (e : HookVar p →₀ ℕ) :
    mono (lsPoint w) e = HahnSeries.ofPowerSeries ℤ ℚ (psMono w e) := by
  simp only [mono_eq_prod, psMono, map_prod, map_pow, lsPoint]

/-- The constant term of a monomial at the test point is its value at `constVal w`. -/
theorem constantCoeff_psMono (w : HookVar p) (e : HookVar p →₀ ℕ) :
    PowerSeries.constantCoeff (psMono w e) = mono (constVal w) e := by
  simp only [psMono, map_prod, map_pow, constantCoeff_psPoint, mono_eq_prod]

/-- The value of a nonzero monomial at the test point in power series has constant term in
`[0, 1)`. -/
theorem constantCoeff_psMono_lt_one (w : HookVar p) {e : HookVar p →₀ ℕ} (he : e ≠ 0) :
    PowerSeries.constantCoeff (psMono w e) < 1 := by
  rw [constantCoeff_psMono]
  exact mono_lt_one (constVal_nonneg w) (constVal_lt_one w) he

/-- The test point is admissible. -/
theorem admissible_lsPoint (w : HookVar p) : Admissible (lsPoint w) where
  ne_zero v := by
    unfold lsPoint psPoint
    split_ifs
    · rw [HahnSeries.ofPowerSeries_X]
      exact HahnSeries.single_ne_zero one_ne_zero
    · rw [HahnSeries.ofPowerSeries_C]
      exact HahnSeries.C_ne_zero (baseVal_pos v).ne'
  q_ne_t := by
    intro h
    have h' := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h)
    rw [constantCoeff_psPoint, constantCoeff_psPoint] at h'
    cases w <;> simp [constVal, baseVal] at h'
  mono_ne_one e he := by
    intro h
    have hne : e ≠ 0 := by
      rintro rfl
      simp at he
    have h1 : psMono w e = 1 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_one, ← mono_lsPoint]
      exact h
    have := constantCoeff_psMono_lt_one w hne
    rw [h1, map_one] at this
    exact lt_irrefl _ this

/-- Integer powers of the Laurent variable. -/
theorem single_one_zpow (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) ^ n = HahnSeries.single n 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_one]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, nsmul_one]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

/-- A Laurent monomial at the test point is `X^{c_w}` times a positive rational. -/
theorem zmono_lsPoint (w : HookVar p) (c : HookVar p → ℤ) :
    zmono (lsPoint w) c = HahnSeries.single (c w) (∏ v ∈ univ.erase w, baseVal v ^ c v) := by
  rw [zmono, ← Finset.mul_prod_erase univ _ (mem_univ w)]
  have hw : lsPoint w w = HahnSeries.single 1 1 := by
    simp [lsPoint, psPoint, HahnSeries.ofPowerSeries_X]
  have hv : ∀ v ∈ univ.erase w, lsPoint w v ^ c v = HahnSeries.C (baseVal v ^ c v) := by
    intro v hv
    have hvw : v ≠ w := Finset.ne_of_mem_erase hv
    rw [map_zpow₀]
    simp [lsPoint, psPoint, hvw, HahnSeries.ofPowerSeries_C]
  rw [Finset.prod_congr rfl hv, ← map_prod, hw, single_one_zpow, HahnSeries.C_apply,
    HahnSeries.single_mul_single, add_zero, one_mul]

/-- **Nonnegative shifts from power series.** Let `c_k` be integral exponent vectors and
`B_k` finite sets of sites with nonzero ordinary exponents `v_e`. If for every variable `w` the
sum `Σ_k g^{c_k} ∏_{e ∈ B_k} (1 - g^{v_e})` at the test point `lsPoint w` is a power series, then
every entry of every `c_k` is nonnegative. -/
theorem shift_nonneg_of_powerSeries {ι E : Type*} [Fintype ι] (c : ι → HookVar p → ℤ)
    (B : ι → Finset E) (v : E → HookVar p →₀ ℕ) (hv : ∀ e, v e ≠ 0)
    (h : ∀ w, ∃ f : PowerSeries ℚ,
      ∑ k, zmono (lsPoint w) (c k) * ∏ e ∈ B k, (1 - mono (lsPoint w) (v e)) =
        HahnSeries.ofPowerSeries ℤ ℚ f)
    (k : ι) (w : HookVar p) : 0 ≤ c k w := by
  by_contra hneg
  push Not at hneg
  obtain ⟨k₁, -, hk₁⟩ := Finset.exists_min_image univ (fun k => c k w) ⟨k, mem_univ k⟩
  set m := c k₁ w with hm_def
  have hm : m < 0 := lt_of_le_of_lt (hk₁ k (mem_univ k)) hneg
  obtain ⟨f, hid⟩ := h w
  -- The products are power series.
  let Q : ι → PowerSeries ℚ := fun k => ∏ e ∈ B k, (1 - psMono w (v e))
  have hQ : ∀ k, ∏ e ∈ B k, (1 - mono (lsPoint w) (v e)) =
      HahnSeries.ofPowerSeries ℤ ℚ (Q k) := by
    intro k
    simp only [Q, map_prod, map_sub, map_one, mono_lsPoint]
  have hQ0 : ∀ k, 0 < PowerSeries.constantCoeff (Q k) := by
    intro k
    simp only [Q, map_prod, map_sub, map_one]
    exact Finset.prod_pos fun e _ => sub_pos.mpr (constantCoeff_psMono_lt_one w (hv e))
  have hcoeff := congrArg (fun f : LaurentSeries ℚ => f.coeff m) hid
  rw [PowerSeries.coeff_coe, HahnSeries.coeff_sum] at hcoeff
  simp only [hm, ↓reduceIte] at hcoeff
  -- Each term contributes a nonnegative coefficient at `X^m`, and `k₁` a positive one.
  have hterm : ∀ k, (zmono (lsPoint w) (c k) * ∏ e ∈ B k, (1 - mono (lsPoint w) (v e))).coeff m =
      (∏ u ∈ univ.erase w, baseVal u ^ c k u) *
        (if m - c k w < 0 then 0 else PowerSeries.coeff (m - c k w).natAbs (Q k)) := by
    intro k
    rw [zmono_lsPoint, hQ, show m = (m - c k w) + c k w by ring, HahnSeries.coeff_single_mul_add,
      PowerSeries.coeff_coe, add_sub_cancel_right]
  simp only [hterm] at hcoeff
  have hρ : ∀ k, 0 < ∏ u ∈ univ.erase w, baseVal u ^ c k u :=
    fun k => Finset.prod_pos fun u _ => zpow_pos (baseVal_pos u) _
  have hnn : ∀ k ∈ (univ : Finset ι), 0 ≤ (∏ u ∈ univ.erase w, baseVal u ^ c k u) *
      (if m - c k w < 0 then 0 else PowerSeries.coeff (m - c k w).natAbs (Q k)) := by
    intro k _
    refine mul_nonneg (hρ k).le ?_
    split_ifs with hlt
    · exact le_rfl
    · have hk : c k w = m := le_antisymm (by omega) (hk₁ k (mem_univ k))
      rw [hk, sub_self, Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (hQ0 k).le
  have hpos : 0 < (∏ u ∈ univ.erase w, baseVal u ^ c k₁ u) *
      (if m - c k₁ w < 0 then 0 else PowerSeries.coeff (m - c k₁ w).natAbs (Q k₁)) := by
    rw [← hm_def, sub_self]
    simp only [lt_irrefl, ↓reduceIte, Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact mul_pos (hρ k₁) (hQ0 k₁)
  have := Finset.sum_pos' hnn ⟨k₁, mem_univ _, hpos⟩
  rw [hcoeff] at this
  exact lt_irrefl _ this

end SymFun.HookRibbon.LeadingTerm
