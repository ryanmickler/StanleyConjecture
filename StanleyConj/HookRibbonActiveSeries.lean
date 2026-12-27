import StanleyConj.HookRibbonLeadingTerm

/-!
# The active factor at the test points is a power series

For every variable `w` and every rank `a ≤ p`, the active factor at the universal nodes of the
test point `LeadingTerm.lsPoint w` is a power series (`activeFactor_lsPoint_mem`). With
`LeadingTerm.shift_nonneg_of_powerSeries` this makes the shifts of the shelling proof
nonnegative under the face identity alone (`Shelling.shift_nonneg_of_faceIdentity`).

**Proof.** The active factor is `Σ_{d ≤ a} (-1)^{a-d} (1 - β^d D) Σ_{|I| = d} U T_I`, with
`T_I = β^{binom d 2} ∏_{i ∈ I, j ∉ I} g(X_i/X_j) ∏_{i ∈ I, j} ω(X_i/Y_j)`. We rearrange `U T_I`
as a product over the pairs `(i, j)` (`unitFactor_mul_chiTerm`). A row `i ∉ I` gives the
binomials of the unit factor. In a row `i ∈ I` the factor `1 - X_i/Y_j` or `1 - Y_j/X_i` of `U`
clears the denominator of `ω(X_i/Y_j)`, and for `j < i` leaves `β⁻¹`. That `β⁻¹` cancels one
factor `β` of `β^{binom d 2}` if `j ∈ I`, and the factor `β` of `g(X_i/X_j) = β ω(X_j/X_i)` if
`j ∉ I`. This is the orientation argument of `bdd_hook_ribbons.md`, §5, "Polynomiality in
independent ratios" (Codex, `52e4bc7`, unpublished). Every factor is then
`1 - m` or `(1 - m)/(1 - m')` with ordinary monomials `m`, `m'` at the universal nodes
(`pairTerm_eq_of_le`, `pairTerm_eq_of_lt`), and `m' ≠ 0`. At the test point each `1 - m` is a
power series, and `1 - m'` is a power series with nonzero constant term, hence a unit.

This avoids the cancellation of the poles at `X_i = X_j`, which the polynomiality of the active
factor in the independent variables needs (`bdd_hook_ribbons.md`, §5).
-/

noncomputable section

open Finset
open Finsupp (single)

namespace SymFun.HookRibbon

variable {p : ℕ}

/-! ### Exponents of the factors at the universal nodes -/

/-- The exponent of the character `β Y_i / X_j` for `i < j`. -/
def betaYXExp (i j : ℕ) : HookVar p →₀ ℕ :=
  single HookVar.q 1 + single (gapAt (j - 1)) 1 + ∑ k ∈ Finset.Ico i (j - 1), step k

/-- The exponent of the character `X_j / (β Y_i)` for `j ≤ i`. -/
def xBetaYExp (j i : ℕ) : HookVar p →₀ ℕ :=
  single HookVar.t 1 + single (spanAt j) 1 + ∑ k ∈ Finset.Ico j i, step k

/-- The exponent of `β X_i / X_j` for `i < j`. -/
def betaLeftExp (i j : ℕ) : HookVar p →₀ ℕ :=
  single (spanAt i) 1 + ∑ k ∈ Finset.Ico i (j - 1), step k + single HookVar.q 1 +
    single (gapAt (j - 1)) 1 + single HookVar.q 1

/-- The exponent of `X_i / (β X_j)` for `i < j`. -/
def leftBetaExp (i j : ℕ) : HookVar p →₀ ℕ :=
  single (spanAt i) 1 + ∑ k ∈ Finset.Ico i (j - 1), step k + single HookVar.t 1 +
    single (gapAt (j - 1)) 1 + single HookVar.t 1

/-- The exponent of `β^d D = q^d t^{p-d} ∏_b l_b` for `d ≤ p`. -/
def betaDExp (d : ℕ) : HookVar p →₀ ℕ :=
  d • single HookVar.q 1 + (p - d) • single HookVar.t 1 + ∑ b ∈ range p, single (spanAt b) 1

theorem upExp_add_t (i j : ℕ) :
    upExp (p := p) i j + single HookVar.t 1 = xBetaYExp i j + single HookVar.q 1 := by
  simp only [upExp, xBetaYExp]
  abel

theorem downExp_add_q (i j : ℕ) :
    downExp (p := p) i j + single HookVar.q 1 = betaYXExp j i + single HookVar.t 1 := by
  simp only [downExp, betaYXExp]
  abel

theorem leftExp_add_q (i j : ℕ) :
    leftExp (p := p) i j + single HookVar.q 1 = betaLeftExp i j + single HookVar.t 1 := by
  simp only [leftExp, betaLeftExp]
  abel

theorem leftExp_add_t (i j : ℕ) :
    leftExp (p := p) i j + single HookVar.t 1 = leftBetaExp i j + single HookVar.q 1 := by
  simp only [leftExp, leftBetaExp]
  abel

theorem dExp_add {d : ℕ} (hd : d ≤ p) :
    dExp (p := p) + d • single HookVar.q 1 = betaDExp d + d • single HookVar.t 1 := by
  rw [dExp, sum_add_distrib, sum_const, card_range, betaDExp]
  have h : p • single (HookVar.t : HookVar p) 1 =
      (p - d) • single HookVar.t 1 + d • single HookVar.t 1 := by
    rw [← add_nsmul, Nat.sub_add_cancel hd]
  rw [h]
  abel

theorem leftExp_ne_zero (i j : ℕ) : leftExp (p := p) i j ≠ 0 := fun h =>
  leftExp_q i j (by rw [h]; rfl)

/-! ### Identities at the universal nodes -/

section Field

variable {F : Type*} [Field F] {g : HookVar p → F}

theorem mono_nsmul (g : HookVar p → F) (d : ℕ) (e : HookVar p →₀ ℕ) :
    mono g (d • e) = mono g e ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [succ_nsmul, mono_add, ih, pow_succ]

theorem mono_mul_eq {e₁ e₂ : HookVar p →₀ ℕ} {u v : HookVar p}
    (h : e₁ + single u 1 = e₂ + single v 1) : mono g e₁ * g u = mono g e₂ * g v := by
  have := congrArg (mono g) h
  rwa [mono_add, mono_add, mono_single, mono_single, pow_one, pow_one] at this

variable (hg : ∀ v, g v ≠ 0)
include hg

theorem mono_upExp_div_beta (i j : ℕ) :
    mono g (upExp i j) / (g HookVar.q / g HookVar.t) = mono g (xBetaYExp i j) := by
  have h := mono_mul_eq (g := g) (upExp_add_t (p := p) i j)
  have hq := hg HookVar.q
  have ht := hg HookVar.t
  field_simp
  linear_combination h

theorem beta_mul_mono_downExp (i j : ℕ) :
    g HookVar.q / g HookVar.t * mono g (downExp i j) = mono g (betaYXExp j i) := by
  have h := mono_mul_eq (g := g) (downExp_add_q (p := p) i j)
  have ht := hg HookVar.t
  field_simp
  linear_combination h

theorem beta_mul_mono_leftExp (i j : ℕ) :
    g HookVar.q / g HookVar.t * mono g (leftExp i j) = mono g (betaLeftExp i j) := by
  have h := mono_mul_eq (g := g) (leftExp_add_q (p := p) i j)
  have ht := hg HookVar.t
  field_simp
  linear_combination h

theorem mono_leftExp_div_beta (i j : ℕ) :
    mono g (leftExp i j) / (g HookVar.q / g HookVar.t) = mono g (leftBetaExp i j) := by
  have h := mono_mul_eq (g := g) (leftExp_add_t (p := p) i j)
  have hq := hg HookVar.q
  have ht := hg HookVar.t
  field_simp
  linear_combination h

theorem beta_pow_mul_nodeProd {d : ℕ} (hd : d ≤ p) :
    (g HookVar.q / g HookVar.t) ^ d *
        nodeProd p (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) = mono g (betaDExp d) := by
  rw [nodeProd_nodeXU hg]
  have h := congrArg (mono g) (dExp_add (p := p) hd)
  rw [mono_add, mono_add, mono_nsmul, mono_nsmul, mono_single, mono_single, pow_one,
    pow_one] at h
  have ht := hg HookVar.t
  rw [div_pow]
  field_simp
  linear_combination h

theorem nodeXU_div_nodeXU {i j : Fin p} (hij : i < j) :
    nodeXU g i / nodeXU g j = mono g (leftExp i j) := by
  rw [nodeXU, nodeXU, xExp_eq_left (Fin.lt_def.mp hij) j.isLt, mono_add, mul_div_assoc,
    div_self (mono_ne_zero hg _), mul_one]

end Field

/-! ### The pair factors -/

section Pairs

variable {F : Type*} [Field F]

/-- The factor of the unit factor at the pair `(i, j)`: `1 - X_i/Y_j` for `i ≤ j` and
`1 - Y_j/X_i` for `j < i`. -/
def unitPair (X Y : Fin p → F) (i j : Fin p) : F :=
  if i ≤ j then 1 - X i / Y j else 1 - Y j / X i

theorem unitFactor_eq (X Y : Fin p → F) : unitFactor p X Y = ∏ i, ∏ j, unitPair X Y i j := by
  rw [unitFactor, Fintype.prod_prod_type]
  rfl

/-- The factor of `U T_I` at a pair `(i, j)` with `i ∈ I`: the factor `β` of `β^{binom d 2}`
for `j ∈ I` with `j < i`, the unit factor at `(i, j)` times `ω(X_i/Y_j)`, and `g(X_i/X_j)` for
`j ∉ I`. -/
def pairTerm (β : F) (X Y : Fin p → F) (I : Finset (Fin p)) (i j : Fin p) : F :=
  (if j ∈ I ∧ j < i then β else 1) * (unitPair X Y i j * omegaFac β (X i / Y j)) *
    (if j ∈ I then 1 else gFac β (X i / X j))

/-- The pairs `j < i` of a set of size `n` contribute `x^{binom n 2}`. -/
theorem prod_lt_pow (I : Finset (Fin p)) (x : F) :
    ∏ i ∈ I, ∏ j ∈ I, (if j < i then x else 1) = x ^ I.card.choose 2 := by
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert m I hlt ih =>
    have hm : m ∉ I := fun h => lt_irrefl m (hlt m h)
    rw [prod_insert hm, prod_insert hm, card_insert_of_notMem hm, Nat.choose_succ_succ,
      Nat.choose_one_right, ite_eq_right (lt_irrefl m), one_mul,
      prod_congr rfl fun j hj => ite_eq_left (hlt j hj), prod_const,
      prod_congr rfl fun i hi => by rw [prod_insert hm, ite_eq_right (not_lt.mpr (hlt i hi).le),
        one_mul], ih, pow_add]

/-- **The pair form of `U T_I`.** The unit factor times the term of a set `I` in the subset sum
`χ_{|I|}` is the product of the unit factors in the rows outside `I` and of `pairTerm` in the
rows of `I`. -/
theorem unitFactor_mul_chiTerm (β : F) (X Y : Fin p → F) (I : Finset (Fin p)) :
    unitFactor p X Y * (β ^ I.card.choose 2 *
        ((∏ i ∈ I, ∏ j ∈ univ \ I, gFac β (X i / X j)) *
          ∏ i ∈ I, ∏ j : Fin p, omegaFac β (X i / Y j))) =
      (∏ i ∈ univ \ I, ∏ j, unitPair X Y i j) * ∏ i ∈ I, ∏ j, pairTerm β X Y I i j := by
  have h1 : unitFactor p X Y =
      (∏ i ∈ univ \ I, ∏ j, unitPair X Y i j) * ∏ i ∈ I, ∏ j, unitPair X Y i j := by
    rw [unitFactor_eq, prod_sdiff (subset_univ I)]
  have h2 : ∀ i, ∏ j ∈ univ \ I, gFac β (X i / X j) =
      ∏ j, (if j ∈ I then 1 else gFac β (X i / X j)) := by
    intro i
    have h : ∀ j, (if j ∈ I then 1 else gFac β (X i / X j)) =
        if j ∈ univ \ I then gFac β (X i / X j) else 1 := fun j => by
      by_cases hj : j ∈ I <;> simp [hj]
    rw [prod_congr rfl fun j _ => h j, prod_ite_mem, univ_inter]
  have h3 : β ^ I.card.choose 2 = ∏ i ∈ I, ∏ j, (if j ∈ I ∧ j < i then β else 1) := by
    rw [← prod_lt_pow I β]
    refine prod_congr rfl fun i _ => ?_
    have h : ∀ j, (if j ∈ I ∧ j < i then β else 1) =
        if j ∈ I then (if j < i then β else 1) else 1 := fun j => by
      by_cases hj : j ∈ I <;> simp [hj]
    rw [prod_congr rfl fun j _ => h j, prod_ite_mem, univ_inter]
  rw [h1, prod_congr rfl fun i _ => h2 i, h3]
  simp only [pairTerm, prod_mul_distrib]
  ring

end Pairs

/-! ### The pair factors at the universal nodes -/

section Universal

variable {F : Type*} [Field F] {g : HookVar p → F} (hA : Admissible g)
include hA

/-- The pair factor in a row of `I` at `j ≥ i`. -/
theorem pairTerm_eq_of_le {I : Finset (Fin p)} {i j : Fin p} (hij : i ≤ j) :
    pairTerm (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) I i j =
      (1 - mono g (xBetaYExp i j)) *
        (if j ∈ I then 1 else gFac (g HookVar.q / g HookVar.t) (nodeXU g i / nodeXU g j)) := by
  have hg := hA.ne_zero
  have hv : mono g (upExp i j) ≠ 1 := hA.mono_ne_one _ (Or.inl (upExp_q _ _))
  have hv' : 1 - mono g (upExp i j) ≠ 0 := sub_ne_zero.mpr hv.symm
  rw [pairTerm, ite_eq_right fun h => (not_lt.mpr hij) h.2, one_mul, unitPair, ite_eq_left hij,
    nodeXU_div_nodeYU hg hij, omegaFac, ← mono_upExp_div_beta hg, mul_div_cancel₀ _ hv']

/-- `g(X_i/X_j)` for `i < j` at the universal nodes. -/
theorem gFac_nodeXU {i j : Fin p} (hij : i < j) :
    gFac (g HookVar.q / g HookVar.t) (nodeXU g i / nodeXU g j) =
      (1 - mono g (betaLeftExp i j)) / (1 - mono g (leftExp i j)) := by
  rw [gFac, nodeXU_div_nodeXU hA.ne_zero hij, beta_mul_mono_leftExp hA.ne_zero]

/-- The pair factor in a row of `I` at `j < i`. -/
theorem pairTerm_eq_of_lt {I : Finset (Fin p)} {i j : Fin p} (hji : j < i) :
    pairTerm (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) I i j =
      (1 - mono g (betaYXExp j i)) *
        (if j ∈ I then 1 else (1 - mono g (leftBetaExp j i)) / (1 - mono g (leftExp j i))) := by
  have hg := hA.ne_zero
  set β := g HookVar.q / g HookVar.t with hβ
  have hβ0 : β ≠ 0 := div_ne_zero (hg _) (hg _)
  set r := mono g (downExp i j) with hr
  have hr0 : r ≠ 0 := mono_ne_zero hg _
  have hr1 : r ≠ 1 := hA.mono_ne_one _ (Or.inr (downExp_t _ _))
  set s := mono g (leftExp j i) with hs
  have hs0 : s ≠ 0 := mono_ne_zero hg _
  have hs1 : s ≠ 1 := hA.mono_ne_one _ (Or.inl (leftExp_q _ _))
  have hYX : nodeYU g j / nodeXU g i = r := nodeYU_div_nodeXU hg hji
  have hXY : nodeXU g i / nodeYU g j = r⁻¹ := by rw [← hYX, inv_div]
  have hXX : nodeXU g i / nodeXU g j = s⁻¹ := by rw [hs, ← nodeXU_div_nodeXU hg hji, inv_div]
  have hbr : β * r = mono g (betaYXExp j i) := beta_mul_mono_downExp hg i j
  have hsb : s / β = mono g (leftBetaExp j i) := mono_leftExp_div_beta hg j i
  have hω : (1 - r) * omegaFac β r⁻¹ = (1 - β * r) / β := by
    have h1 : (1 : F) - r⁻¹ ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hr1 (inv_eq_one.mp h.symm)
    have h3 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    rw [omegaFac, eq_div_iff hβ0]
    have e1 : (1 : F) - r⁻¹ = (r - 1) / r := by field_simp
    have e2 : (1 : F) - r⁻¹ / β = (r * β - 1) / (r * β) := by field_simp
    rw [e1, e2]
    field_simp
    ring
  have hgs : gFac β s⁻¹ = β * (1 - s / β) / (1 - s) := by
    have h2 : (1 : F) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have h3 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [gFac, eq_div_iff h2]
    have e1 : (1 : F) - s⁻¹ = (s - 1) / s := by field_simp
    have e2 : (1 : F) - β * s⁻¹ = (s - β) / s := by field_simp
    rw [e1, e2]
    field_simp
    ring
  rw [pairTerm, unitPair, ite_eq_right (not_le.mpr hji), hYX, hXY, hω, hXX]
  by_cases hj : j ∈ I
  · rw [ite_eq_left ⟨hj, hji⟩, ite_eq_left hj, ite_eq_left hj, mul_one, mul_one, mul_div_cancel₀ _ hβ0, hbr]
  · rw [ite_eq_right fun h => hj h.1, ite_eq_right hj, ite_eq_right hj, one_mul, hgs, ← hbr, ← hsb]
    field_simp

end Universal

/-! ### Membership in the power series -/

namespace LeadingTerm

/-- The power series inside the Laurent series. -/
abbrev psRange : Subring (LaurentSeries ℚ) := (HahnSeries.ofPowerSeries ℤ ℚ).range

theorem one_sub_mono_mem (w : HookVar p) (e : HookVar p →₀ ℕ) :
    1 - mono (lsPoint w) e ∈ psRange :=
  ⟨1 - psMono w e, by rw [map_sub, map_one, mono_lsPoint]⟩

theorem one_sub_mono_inv_mem (w : HookVar p) {e : HookVar p →₀ ℕ} (he : e ≠ 0) :
    (1 - mono (lsPoint w) e)⁻¹ ∈ psRange := by
  have hc : PowerSeries.constantCoeff (1 - psMono w e) ≠ 0 := by
    rw [map_sub, map_one]
    exact (sub_pos.mpr (constantCoeff_psMono_lt_one w he)).ne'
  have h := PowerSeries.mul_inv_cancel _ hc
  refine ⟨(1 - psMono w e)⁻¹, ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  calc (1 - mono (lsPoint w) e) * HahnSeries.ofPowerSeries ℤ ℚ (1 - psMono w e)⁻¹ =
      HahnSeries.ofPowerSeries ℤ ℚ ((1 - psMono w e) * (1 - psMono w e)⁻¹) := by
        rw [map_mul, map_sub, map_one, mono_lsPoint]
    _ = 1 := by rw [h, map_one]

theorem one_sub_mono_div_mem (w : HookVar p) (e₁ : HookVar p →₀ ℕ) {e₂ : HookVar p →₀ ℕ}
    (he₂ : e₂ ≠ 0) : (1 - mono (lsPoint w) e₁) / (1 - mono (lsPoint w) e₂) ∈ psRange := by
  rw [div_eq_mul_inv]
  exact mul_mem (one_sub_mono_mem w e₁) (one_sub_mono_inv_mem w he₂)

end LeadingTerm

open LeadingTerm in
/-- **The active factor is a power series at the test points.** For `a ≤ p` and every variable
`w`, the active factor at the universal nodes of `lsPoint w` lies in the image of the power
series. -/
theorem activeFactor_lsPoint_mem {a : ℕ} (ha : a ≤ p) (w : HookVar p) :
    activeFactor p a (lsPoint w HookVar.q / lsPoint w HookVar.t) (nodeXU (lsPoint w))
      (nodeYU (lsPoint w)) ∈ psRange := by
  have hA := admissible_lsPoint w
  set g := lsPoint w
  set β := g HookVar.q / g HookVar.t
  rw [activeFactor, mul_sum]
  refine sum_mem fun d hd => ?_
  have hdp : d ≤ p := (Nat.lt_succ_iff.mp (mem_range.mp hd)).trans ha
  have hterm : unitFactor p (nodeXU g) (nodeYU g) *
      ((-1) ^ (a - d) * (1 - β ^ d * nodeProd p β (nodeXU g) (nodeYU g)) *
        chi p β (nodeXU g) (nodeYU g) d) =
      (-1) ^ (a - d) * (1 - mono g (betaDExp d)) *
        ∑ I ∈ (univ : Finset (Fin p)).powersetCard d,
          unitFactor p (nodeXU g) (nodeYU g) * (β ^ I.card.choose 2 *
            ((∏ i ∈ I, ∏ j ∈ univ \ I, gFac β (nodeXU g i / nodeXU g j)) *
              ∏ i ∈ I, ∏ j : Fin p, omegaFac β (nodeXU g i / nodeYU g j))) := by
    rw [beta_pow_mul_nodeProd hA.ne_zero hdp, chi]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [(mem_powersetCard.mp hI).2]
    ring
  rw [hterm]
  refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (one_sub_mono_mem w _))
    (sum_mem fun I _ => ?_)
  rw [unitFactor_mul_chiTerm]
  refine mul_mem (prod_mem fun i _ => prod_mem fun j _ => ?_)
    (prod_mem fun i hi => prod_mem fun j _ => ?_)
  · rw [unitPair]
    split_ifs with hij
    · rw [nodeXU_div_nodeYU hA.ne_zero hij]
      exact one_sub_mono_mem w _
    · rw [nodeYU_div_nodeXU hA.ne_zero (not_le.mp hij)]
      exact one_sub_mono_mem w _
  · rcases le_or_gt i j with hij | hji
    · rw [pairTerm_eq_of_le hA hij]
      refine mul_mem (one_sub_mono_mem w _) ?_
      split_ifs with hj
      · exact one_mem _
      · have hlt : i < j := lt_of_le_of_ne hij fun h => hj (h ▸ hi)
        rw [gFac_nodeXU hA hlt]
        exact one_sub_mono_div_mem w _ (leftExp_ne_zero _ _)
    · rw [pairTerm_eq_of_lt hA hji]
      refine mul_mem (one_sub_mono_mem w _) ?_
      split_ifs
      · exact one_mem _
      · exact one_sub_mono_div_mem w _ (leftExp_ne_zero _ _)

namespace Shelling

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- **The shifts are ordinary under the face identity.** For `a ≤ p`, the face identity and the
sign condition make every shift `U + shift(R_k, F_k)` of a shelling nonnegative. This is the
end of the proof of Lemma 2 of `mixed_hook_shells.md` at `6a9e64d`, with the power series of
`activeFactor_lsPoint_mem` in place of the polynomiality of the active factor. -/
theorem shift_nonneg_of_faceIdentity {a : ℕ} (ha : a ≤ p) (pos : E → Bool)
    (v : E → HookVar p →₀ ℕ) (hv : ∀ e, v e HookVar.q ≠ 0 ∨ v e HookVar.t ≠ 0)
    (F : Fin n → Finset E) (hF : IsShelling F) (s : ℕ) (U : HookVar p → ℤ)
    (hsign : ∀ k, Even (s + negOutside pos (F k)))
    (hid : ∀ (K : Type) [Field K] (g : HookVar p → K), Admissible g →
      activeFactor p a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
        (-1) ^ s * zmono g U * ∑ S ∈ faces F, faceTerm (signedChar pos v g) S)
    (k : Fin n) (w : HookVar p) : 0 ≤ (U + shift pos v (restriction F k) (F k)) w := by
  refine LeadingTerm.shift_nonneg_of_powerSeries
    (fun k => U + shift pos v (restriction F k) (F k)) (fun k => univ \ F k) v
    (fun e he => ?_) (fun w => ?_) k w
  · rcases hv e with h | h <;> simp [he] at h
  · obtain ⟨f, hf⟩ := activeFactor_lsPoint_mem ha w
    refine ⟨f, ?_⟩
    rw [hf, activeFactor_eq_sum_shift pos v F hF s U hsign hid (LaurentSeries ℚ)
      (LeadingTerm.lsPoint w) (LeadingTerm.admissible_lsPoint w)]

/-- **Expansion from a shelling and the face identity.** As
`universalActiveExpansion_of_shelling`, for `a ≤ p`, without the bound on the shifts. -/
theorem universalActiveExpansion_of_shelling_of_faceIdentity {a : ℕ} (ha : a ≤ p)
    (pos : E → Bool) (v : E → HookVar p →₀ ℕ) (hv : ∀ e, v e HookVar.q ≠ 0 ∨ v e HookVar.t ≠ 0)
    (F : Fin n → Finset E) (hF : IsShelling F) (hcard : ∀ k, (univ \ F k).card = p ^ 2 + 1)
    (s : ℕ) (U : HookVar p → ℤ) (hsign : ∀ k, Even (s + negOutside pos (F k)))
    (hid : ∀ (K : Type) [Field K] (g : HookVar p → K), Admissible g →
      activeFactor p a (g HookVar.q / g HookVar.t) (nodeXU g) (nodeYU g) =
        (-1) ^ s * zmono g U * ∑ S ∈ faces F, faceTerm (signedChar pos v g) S) :
    UniversalActiveExpansion p a :=
  universalActiveExpansion_of_shelling pos v hv F hF hcard s U hsign
    (shift_nonneg_of_faceIdentity ha pos v hv F hF s U hsign hid) hid

end Shelling

end SymFun.HookRibbon
