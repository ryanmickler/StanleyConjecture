import StanleyConj.Hook21BddRows
import StanleyConj.Hook21BddSquare

/-!
# The Macdonald residue identity for the hook strip

This proves equation (5) of our `notes/hook_family/double_pieri.md`, §4, commit `95456f6`.
The row interactions telescope on each interval. For a chain ending in
component `j`, the diagonal interval supplies the factor at `M_jj`. Every
other interval gives a pair of factors at `M_ij` and `C_i/C_j`, together
with one power of `q/t`. Thus the exponent in the residue sum is `n-1`.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr.Hook21Mac

open Zeta BoxAux

/-- The factor `ω(z) = (1-(t/q)z)/(1-z)` in the residue formula. -/
def residueFactor (x : QQt) : QQt := (1 - macT / macQ * x) / (1 - x)

/-- At an upper hook monomial the residue factor is the ratio of the
lower hook to the upper hook. -/
private theorem residue_upper (a e : ℕ) :
    residueFactor (macQ ^ (a + 1) * macT ^ e) = hL a e / hU a e := by
  have h : macT / macQ * (macQ ^ (a + 1) * macT ^ e) =
      macQ ^ a * macT ^ (e + 1) := by
    rw [pow_succ, pow_succ]
    have := macQ_ne_zero
    field_simp
  rw [residueFactor, h]
  rfl

/-- At the inverse of a lower monomial the ratio reverses and contributes
the factor `t/q`. Both monomials have strictly positive total degree. -/
private theorem residue_inverse_lower (a e : ℕ) :
    residueFactor (macQ ^ a * macT ^ (e + 1))⁻¹ =
      macT / macQ * (hU a e / hL a e) := by
  let x := macQ ^ a * macT ^ (e + 1)
  have hx : x ≠ 0 := mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)
  have ha : 1 - macT / macQ * x⁻¹ = -(macT / macQ) * hU a e / x := by
    rw [eq_div_iff hx, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    unfold x hU
    rw [pow_succ, pow_succ]
    have := macQ_ne_zero
    field_simp
    ring
  have hb : 1 - x⁻¹ = -hL a e / x := by
    rw [eq_div_iff hx, sub_mul, one_mul, inv_mul_cancel₀ hx]
    unfold x hL
    ring
  change residueFactor x⁻¹ = _
  rw [residueFactor, ha, hb, div_div_div_cancel_right₀ hx, neg_mul, neg_div_neg_eq, mul_div_assoc]

/-- The product over an interval with arm `a` is determined by its two
endpoints. A nondiagonal component has two residue factors. -/
private theorem interval_residue (a p q : ℕ) (hpq : p ≤ q) :
    (∏ e ∈ Finset.Ico p q, tf a e) = (macT / macQ)⁻¹ *
      (residueFactor (macQ ^ (a + 1) * macT ^ q) *
        residueFactor (macQ ^ a * macT ^ (p + 1))⁻¹) := by
  rw [prod_Ico_tf a p q hpq, residue_upper, residue_inverse_lower]
  have ht := macT_ne_zero
  have hq := macQ_ne_zero
  have h₁ := hU_ne_zero a q
  have h₂ := hL_ne_zero a p
  field_simp

/-- The product in the last column starts at leg zero. Its denominator
is exactly removed by the normalizing factor of `chainRatio`. -/
private theorem diagonal_residue (q : ℕ) :
    (1 - macT) / (1 - macQ) * (∏ e ∈ Finset.Ico 0 q, tf 0 e) =
      residueFactor (macQ ^ (0 + 1) * macT ^ q) := by
  rw [prod_Ico_tf _ _ _ (Nat.zero_le _), residue_upper]
  have hu : hU 0 0 = 1 - macQ := by simp [hU]
  have hl : hL 0 0 = 1 - macT := by simp [hL]
  rw [← hu, ← hl]
  have h₁ := hU_ne_zero 0 0
  have h₂ := hL_ne_zero 0 0
  have h₃ := hU_ne_zero 0 q
  field_simp

variable {μ lam : YoungDiagram} {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
  (hs : KTT.IsVerticalStrip μ lam)

local notation "c" => compCol μ lam hn
local notation "C" => zetaColQ μ lam hn

/-- The character `C_i/C_j` is the monomial at the two last rows,
with exponents given by the column and row differences. -/
private theorem column_ratio (i j : Fin n) :
    C i / C j = macQ ^ ((c j : ℤ) - c i) * macT ^ ((lam.colLen (c i) : ℤ) - lam.colLen (c j)) := by
  unfold zetaColQ lastRow
  rw [← div_mul_div_comm, ← zpow_sub₀ macQ_ne_zero, ← zpow_sub₀ macT_ne_zero]
  congr 2 <;> omega

/-- The product over growing rows in component `i` of the chain whose
last box is in component `j`. -/
def componentInteraction (i j : Fin n) : QQt :=
  ∏ r ∈ Finset.Ico (μ.colLen (c i)) (lam.colLen (c i)), interaction μ (lam.colLen (c j) - 1) r

include hs

/-- A component to the left lies below the last box. Its consecutive
indices give an increasing interval of leg differences. -/
private theorem left_interval {i j : Fin n} (h : i < j) :
    componentInteraction hn i j =
      ∏ e ∈ Finset.Ico (μ.colLen (c i) - lam.colLen (c j)) (lam.colLen (c i) - lam.colLen (c j)), tf (c j - c i - 1) e := by
  have hj := ff_lt_ee hn j
  have he := ee_le_ff hn hs h
  have hr := (rowLen_of_comp hn hs (a := j) (r := lam.colLen (c j) - 1) (by omega) (by omega)).1
  unfold componentInteraction
  refine Finset.prod_bij (fun r _ => r - lam.colLen (c j)) ?_ ?_ ?_ ?_
  · intro r hmem
    rw [Finset.mem_Ico] at hmem ⊢
    omega
  · intro r hr s hs' heq
    rw [Finset.mem_Ico] at hr hs'
    omega
  · intro e he'
    rw [Finset.mem_Ico] at he'
    exact ⟨e + lam.colLen (c j), Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro r hmem
    rw [Finset.mem_Ico] at hmem
    have hi := (rowLen_of_comp hn hs (a := i) hmem.1 hmem.2).1
    rw [interaction, if_neg (by omega), if_pos (by omega), hi, hr]
    congr 1
    omega

/-- For a component to the right the rows lie above the last box,
so the interval of leg differences is traversed in reverse order. -/
private theorem right_interval {i j : Fin n} (h : j < i) :
    componentInteraction hn i j =
      ∏ e ∈ Finset.Ico (lam.colLen (c j) - lam.colLen (c i) - 1) (lam.colLen (c j) - μ.colLen (c i) - 1), tf (c i - c j) e := by
  have hj := ff_lt_ee hn j
  have he := ee_le_ff hn hs h
  have hr := (rowLen_of_comp hn hs (a := j) (r := lam.colLen (c j) - 1) (by omega) (by omega)).1
  unfold componentInteraction
  refine Finset.prod_bij (fun r _ => lam.colLen (c j) - r - 2) ?_ ?_ ?_ ?_
  · intro r hmem
    rw [Finset.mem_Ico] at hmem ⊢
    omega
  · intro r hr s hs' heq
    rw [Finset.mem_Ico] at hr hs'
    omega
  · intro e he'
    rw [Finset.mem_Ico] at he'
    exact ⟨lam.colLen (c j) - e - 2, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro r hmem
    rw [Finset.mem_Ico] at hmem
    have hi := (rowLen_of_comp hn hs (a := i) hmem.1 hmem.2).1
    rw [interaction, if_pos (by omega), hr, hi]
    congr 1
    omega

/-- In the last component, the chosen row contributes one and the earlier
rows give every leg from zero to the height minus two. -/
private theorem self_interval (j : Fin n) :
    componentInteraction hn j j = ∏ e ∈ Finset.Ico 0 (lam.colLen (c j) - μ.colLen (c j) - 1), tf 0 e := by
  have hj := ff_lt_ee hn j
  have hr := (rowLen_of_comp hn hs (a := j) (r := lam.colLen (c j) - 1) (by omega) (by omega)).1
  unfold componentInteraction
  nth_rw 1 [show lam.colLen (c j) = (lam.colLen (c j) - 1) + 1 by omega]
  rw [Finset.prod_Ico_succ_top (by omega), show interaction μ (lam.colLen (c j) - 1) (lam.colLen (c j) - 1) = 1 by simp [interaction],
    mul_one]
  refine Finset.prod_bij (fun r _ => lam.colLen (c j) - r - 2) ?_ ?_ ?_ ?_
  · intro r hmem
    rw [Finset.mem_Ico] at hmem ⊢
    omega
  · intro r hr s hs' heq
    rw [Finset.mem_Ico] at hr hs'
    omega
  · intro e he'
    rw [Finset.mem_Ico] at he'
    exact ⟨lam.colLen (c j) - e - 2, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro r hmem
    rw [Finset.mem_Ico] at hmem
    have hi := (rowLen_of_comp hn hs (a := j) hmem.1 (by omega)).1
    rw [interaction, if_pos (by omega), hi, hr, Nat.sub_self]
    congr 1
    omega

local notation "ξ" => zetaRowQ μ lam hn

/-- A component to the left gives the column ratio as its upper
monomial and the mixed character as its inverse lower monomial. -/
private theorem left_residue {i j : Fin n} (h : i < j) :
    componentInteraction hn i j = (macT / macQ)⁻¹ *
      (residueFactor (ξ i * C j) * residueFactor (C i / C j)) := by
  have hc := compCol_strictMono μ lam hn h
  have he := ee_le_ff hn hs h
  have hi := ff_lt_ee hn i
  have hu : C i / C j =
      macQ ^ (c j - c i - 1 + 1) * macT ^ (lam.colLen (c i) - lam.colLen (c j)) := by
    rw [column_ratio, ← zpow_natCast macQ, ← zpow_natCast macT]
    congr 2 <;> omega
  have hl : ξ i * C j =
      (macQ ^ (c j - c i - 1) * macT ^ (μ.colLen (c i) - lam.colLen (c j) + 1))⁻¹ := by
    rw [row_mul_col, mul_inv, ← zpow_natCast macQ, ← zpow_natCast macT, ← zpow_neg, ← zpow_neg]
    congr 2 <;> omega
  rw [left_interval hn hs h, interval_residue _ _ _ (by omega), hu, hl,
    mul_comm (residueFactor _) (residueFactor _)]

/-- A component to the right contributes the same two characters in
the opposite order. -/
private theorem right_residue {i j : Fin n} (h : j < i) :
    componentInteraction hn i j = (macT / macQ)⁻¹ *
      (residueFactor (ξ i * C j) * residueFactor (C i / C j)) := by
  have hc := compCol_strictMono μ lam hn h
  have he := ee_le_ff hn hs h
  have hi := ff_lt_ee hn i
  have hj := ff_lt_ee hn j
  have hu : ξ i * C j =
      macQ ^ (c i - c j + 1) * macT ^ (lam.colLen (c j) - μ.colLen (c i) - 1) := by
    rw [row_mul_col, ← zpow_natCast macQ, ← zpow_natCast macT]
    congr 2 <;> omega
  have hl : C i / C j =
      (macQ ^ (c i - c j) * macT ^ (lam.colLen (c j) - lam.colLen (c i) - 1 + 1))⁻¹ := by
    rw [column_ratio, mul_inv, ← zpow_natCast macQ, ← zpow_natCast macT, ← zpow_neg, ← zpow_neg]
    congr 2 <;> omega
  rw [right_interval hn hs h, interval_residue _ _ _ (by omega), hu, hl]

/-- The column containing the last box gives exactly the diagonal
factor once the normalizing ratio is included. -/
private theorem self_residue (j : Fin n) :
    (1 - macT) / (1 - macQ) * componentInteraction hn j j = residueFactor (ξ j * C j) := by
  have hj := ff_lt_ee hn j
  rw [self_interval hn hs j, diagonal_residue, row_mul_col,
    ← zpow_natCast macQ, ← zpow_natCast macT]
  congr 3 <;> omega

/-- Each normalized chain equals its individual residue summand times
`(q/t)^(n-1)`. In particular the exponent is independent of the last column. -/
theorem chainRatio_eq_residue (j : Fin n) :
    chainRatio hn hs j = (macT / macQ)⁻¹ ^ (n - 1) *
      ((∏ i : Fin n, residueFactor (ξ i * C j)) *
       (∏ i ∈ Finset.univ.erase j, residueFactor (C i / C j))) := by
  let S := Finset.univ.erase j
  have he : (∏ i ∈ S, componentInteraction hn i j) =
      ∏ i ∈ S, (macT / macQ)⁻¹ * (residueFactor (ξ i * C j) * residueFactor (C i / C j)) := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with h | h
    · exact left_residue hn hs h
    · exact right_residue hn hs h
  have hc : S.card = n - 1 := by simp [S]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hc, Finset.prod_mul_distrib] at he
  rw [chainRatio_interactions hn hs j]
  change (1 - macT) / (1 - macQ) * (∏ i : Fin n, componentInteraction hn i j) = _
  rw [← Finset.mul_prod_erase _ (fun i => componentInteraction hn i j) (Finset.mem_univ j),
    ← mul_assoc, self_residue hn hs j, he, ← Finset.mul_prod_erase _
      (fun i => residueFactor (ξ i * C j)) (Finset.mem_univ j)]
  unfold S
  ring

/-- The normalized sum of Pieri chains is the lattice residue sum. No
lower bound on the number of active columns is needed. -/
theorem sum_chainRatio :
    (∑ j : Fin n, chainRatio hn hs j) = (macT / macQ)⁻¹ ^ (n - 1) *
      gMacF n ξ C (macT / macQ) := by
  simp_rw [chainRatio_eq_residue hn hs, gMacF, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [residueFactor, mul_div_assoc]

omit hs in
/-- The Pieri residue identity used in the direct subproduct formula
of `Hook21BddSquare` holds for every L-shaped triple. -/
theorem PieriResidue_holds : PieriResidue :=
  fun _ _ _ _ h hL => sum_chainRatio h hL.1

omit hs in
/-- Factor the integral Macdonald pairing on a vertical strip in `n ≥ 3` columns.
The physical hooks in `outsideProduct` give the combined exterior and observer
product, using the first row of each component. The window `PMacF` includes
both the residual unit `-(t/q)^{-(n-1)}` and the active factor. They must be
treated together in the sign calculation. This identity precedes division by
`(1-t)^(2|λ|)`. See `notes/hook_family/double_pieri.md`, §§3–4, (4)–(6), at `48dbb74`. -/
theorem macPair_hook21_eq_window {P : YoungDiagram → SymFun QQt} {k : ℕ}
    (hP : IsMacdonaldP macQ macT P) (hL : LShaped μ lam k) :
    macPair macQ macT P μ (hook21 k) lam =
      outsideProduct hn k * PMacF n ξ C (macT / macQ) :=
  macPair_of_residue hn PieriResidue_holds hP hL

end UnionCorr.Hook21Mac
