import StanleyConj.MacSkewDualityMain

/-!
# Propositions 5 and 7 and Theorem 2 of congruences.tex

Proves the pivot congruences of the Macdonald Littlewood–Richardson coefficients, in the numbering
of R. Mickler, arXiv:2606.17822v3 (`congruences.tex`): Proposition 5
(`mickler_2606_17822v3_prop_5_mac_output_pivot`, `prop:mac-top-output-pivots`), Proposition 7
(`mickler_2606_17822v3_prop_7_mac_input_pivot`, `prop:mac-input-pivots`) and Theorem 2
(`thm:mac-pivots-intro`: `mickler_2606_17822v3_thm_2_mac_lr_laurent`,
`mickler_2606_17822v3_thm_2_pivot_congruence_lambda`,
`mickler_2606_17822v3_thm_2_pivot_congruence_nu`,
`mickler_2606_17822v3_thm_2_pivot_congruence_mu`). They are proved from the elementary lemmas of
`MacCongruence.lean` and three Laurent statements:
* `mickler_2606_17822v3_thm_3_laurent_shift_iff` (Theorem 3, `MacShiftLaurentMain.lean`), from the identification of the
  top homogeneous part of `J#_μ` (`bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part`, (K1) of `MacShiftLaurentMain.lean`) and
  Knop's integrality (`knop_q_alg_9603028v1_prop_5_3_integrality`, (K2) there), both proved;
* `macJ_isLaurent` and `mickler_2606_17822v3_prop_6_skew_laurent` (Proposition 6 for all `μ, λ`,
  `MacSkewDualityMain.lean`), from (K1), (K2) and Macdonald's norm formula
  `macdonald1995_vi_eq_6_19_norm_formula_holds`, all proved.
Okounkov's extra vanishing is not used.

**Sources.** R. Mickler, arXiv:2606.17822v3, which is ours and published: Proposition 5, Proposition
7, Theorem 2, and the inputs Theorem 3 and Proposition 6. The numbers are those of a build of
`congruences.tex` of 7 December 2026. The statements (K1) and (K2) and Macdonald's norm formula
VI (6.19), p. 339, are cited in `MacShiftLaurentMain.lean` and `MacNormFormula.lean`.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

/-- `J#_μ ∈ Λ*_{[q±,t±]}`, from `macJ_isLaurent` and Theorem 3. -/
theorem shiftedMacJ_isLaurent {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (μ : YoungDiagram) :
    IsLaurentSF (Js μ) := by
  have h := (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs {μ} fun _ => 1).mp (by simpa using macJ_isLaurent hP μ)
  simpa using h

/-- The degree-`k` part of a Laurent combination of the `J_ρ` is Laurent, since `J_ρ` is
homogeneous of degree `|ρ|`. -/
theorem isLaurent_filter_size {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (s : Finset YoungDiagram) (a : YoungDiagram → QQt) (k : ℕ)
    (h : IsLaurentSF (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ)) :
    IsLaurentSF (∑ ρ ∈ s.filter (fun ρ => ρ.size = k), a ρ • macJ macQ macT P ρ) := by
  intro σ
  have hJ : ∀ ρ : YoungDiagram, coeff σ (macJ macQ macT P ρ) ≠ 0 →
      Finsupp.weight (fun k : ℕ+ => (k : ℕ)) σ = ρ.size := fun ρ hne => isHomogeneous_macJ hP ρ hne
  by_cases hσ : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) σ = k
  · have e : coeff σ (∑ ρ ∈ s.filter (fun ρ => ρ.size = k), a ρ • macJ macQ macT P ρ) =
        coeff σ (∑ ρ ∈ s, a ρ • macJ macQ macT P ρ) := by
      rw [coeff_sum, coeff_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs with hρ
      · rfl
      · have h0 : coeff σ (macJ macQ macT P ρ) = 0 := by
          by_contra hne
          exact hρ ((hJ ρ hne).symm.trans hσ)
        rw [coeff_smul, h0, smul_zero]
    rw [e]
    exact h σ
  · rw [coeff_sum, Finset.sum_eq_zero]
    · exact zero_mem _
    · intro ρ hρ
      have h0 : coeff σ (macJ macQ macT P ρ) = 0 := by
        by_contra hne
        exact hσ ((hJ ρ hne).trans (Finset.mem_filter.mp hρ).2)
      rw [coeff_smul, h0, smul_zero]

/-- `F^{(k)}_{μν} = Σ_{|ρ| = k} d^ρ_{μν} J#_ρ ∈ Λ*_{[q±,t±]}` (proof of Proposition 5). -/
theorem outputF_isLaurent {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν : YoungDiagram) (k : ℕ) :
    IsLaurentSF
      (∑ ρ ∈ (sizeLE (μ.size + ν.size)).filter (fun ρ => ρ.size = k), d μ ν ρ • Js ρ) := by
  have hprod : IsLaurentSF (∑ ρ ∈ sizeLE (μ.size + ν.size), d μ ν ρ • Js ρ) := by
    rw [← hd.expand μ ν _ fun _ => mem_sizeLE]
    exact (shiftedMacJ_isLaurent hP hJs μ).mul (shiftedMacJ_isLaurent hP hJs ν)
  exact (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs _ _).mp
    (isLaurent_filter_size hP _ _ k ((mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs _ _).mpr hprod))

/-- `F^{(k)}_{μν}(q^κ) = u_κ g^κ_{μν}` for `|κ| = k`. -/
theorem outputF_eval {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν : YoungDiagram) {k : ℕ} {κ : YoungDiagram} (hκ : κ.size = k) :
    shiftedEval κ (∑ ρ ∈ (sizeLE (μ.size + ν.size)).filter (fun ρ => ρ.size = k), d μ ν ρ • Js ρ) =
      uFactor κ * gShifted d μ ν κ := by
  have hs : ∀ ρ ∈ (sizeLE (μ.size + ν.size)).filter (fun ρ => ρ.size = k), κ.size ≤ ρ.size :=
    fun ρ hρ => by rw [(Finset.mem_filter.mp hρ).2, hκ]
  by_cases hle : κ.size ≤ μ.size + ν.size
  · rw [shiftedEval_sum_smul_of_mem hJs _ hs (Finset.mem_filter.mpr ⟨mem_sizeLE.mpr hle, hκ⟩),
      gShifted]
    ring
  · rw [shiftedEval_sum_smul_of_not_mem hJs _ hs fun hm =>
      hle (mem_sizeLE.mp (Finset.mem_filter.mp hm).1), gShifted, hd.support μ ν κ (by omega)]
    ring

/-- **Theorem 2 of congruences.tex, first part.** `g^λ_{μν}(q,t) ∈ ℚ[q^±, t^±]`. -/
theorem mickler_2606_17822v3_thm_2_mac_lr_laurent {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν lam : YoungDiagram) : gShifted d μ ν lam ∈ laurentQt := by
  have H := shiftedEval_mem_laurent (outputF_isLaurent hP hJs hd μ ν lam.size) lam
  rw [outputF_eval hJs hd μ ν rfl] at H
  have e : gShifted d μ ν lam = (uFactor lam)⁻¹ * (uFactor lam * gShifted d μ ν lam) := by
    rw [← mul_assoc, inv_mul_cancel₀ (uFactor_ne_zero lam), one_mul]
  rw [e]
  exact mul_mem (uFactor_inv_mem lam) H

/-- **Proposition 5 of congruences.tex (Macdonald output pivots).** For a pivot `λ ∼_p λ'` with
shared hook `h`, `u_λ g^λ_{μν} ≡ u_λ' g^λ'_{μν} (mod h)`. -/
theorem mickler_2606_17822v3_prop_5_mac_output_pivot {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν : YoungDiagram) {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    LaurentCong (pivotHook lam a b) (uFactor lam * gShifted d μ ν lam)
      (uFactor lam' * gShifted d μ ν lam') := by
  have H := mickler_2606_17822v3_lem_5_and_6_pivot_shifted_eval_cong (outputF_isLaurent hP hJs hd μ ν lam.size) hp
  rwa [outputF_eval hJs hd μ ν rfl, outputF_eval hJs hd μ ν (size_pivot hp)] at H

/-- **Proposition 7 of congruences.tex (Macdonald input pivots).** For a pivot `ν ∼_p ν'` with
shared hook `h`, `u_ν g^λ_{μν} ≡ u_ν' g^λ_{μν'} (mod h)`. -/
theorem mickler_2606_17822v3_prop_7_mac_input_pivot {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ lam : YoungDiagram) {ν ν' : YoungDiagram} {a b : ℕ} (hp : PivotMove ν ν' a b) :
    LaurentCong (pivotHook ν a b) (uFactor ν * gShifted d μ ν lam)
      (uFactor ν' * gShifted d μ ν' lam) := by
  have hG := (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs _ _).mp
    (mickler_2606_17822v3_prop_6_skew_laurent hP hJs hd (μ := μ) (lam := lam) ν.size (sizeEq ν.size)
      fun _ => mem_sizeEq)
  have ev : ∀ κ : YoungDiagram, κ.size = ν.size →
      shiftedEval κ (∑ τ ∈ sizeEq ν.size,
        (gShifted d μ τ lam / macNorm macQ macT τ) • Js τ) = uFactor κ * gShifted d μ κ lam := by
    intro κ hκ
    rw [shiftedEval_sum_smul_of_mem hJs _ (fun τ hτ => by rw [mem_sizeEq.mp hτ, hκ])
      (mem_sizeEq.mpr hκ)]
    field_simp [macNorm_ne_zero κ]
  have H := mickler_2606_17822v3_lem_5_and_6_pivot_shifted_eval_cong hG hp
  rwa [ev ν rfl, ev ν' (size_pivot hp)] at H

/-! ## Theorem 2 -/

/-- `t^{-n(σ)}` for the triple `σ = (μ, ν, λ)`, with `n(σ) = n(μ) + n(ν) + n(λ)`. -/
def tNorm (μ ν lam : YoungDiagram) : QQt :=
  macT ^ (-((nPart μ + nPart ν + nPart lam : ℕ) : ℤ))

/-- Passage from the congruence with the factors `u` to the congruence with the factors
`t^{-n}`: if `u_σ X ≡ u_σ' Y (mod h)` for a pivot `σ ∼_p σ'`, `Y ∈ ℚ[q^±, t^±]` and
`E' = E + B`, then `t^{-E} X ≡ t^{-E'} Y (mod h)`. This uses equation (11). -/
theorem cong_normalize {σ σ' : YoungDiagram} {a b : ℕ} (hp : PivotMove σ σ' a b) {E E' : ℕ}
    (hE : E' = E + (b - a)) {X Y : QQt} (hY : Y ∈ laurentQt)
    (H : LaurentCong (pivotHook σ a b) (uFactor σ * X) (uFactor σ' * Y)) :
    LaurentCong (pivotHook σ a b) (macT ^ (-(E : ℤ)) * X) (macT ^ (-(E' : ℤ)) * Y) := by
  obtain ⟨c, hc, e⟩ := H
  obtain ⟨c', hc', e'⟩ := mickler_2606_17822v3_eq_11_u_ratio_cong hp
  rw [mickler_2606_17822v3_eq_11_u_factor_pivot hp] at e
  have hT : macT ^ (-(E' : ℤ)) = macT ^ (-(E : ℤ)) * macT ^ (-((b - a : ℕ) : ℤ)) := by
    rw [hE, ← zpow_add₀ macT_ne_zero]
    congr 1
    push_cast
    ring
  have hinv : uFactor σ * (uFactor σ)⁻¹ = 1 := mul_inv_cancel₀ (uFactor_ne_zero σ)
  refine ⟨macT ^ (-(E : ℤ)) * (uFactor σ)⁻¹ * c + macT ^ (-(E : ℤ)) * Y * c',
    add_mem (mul_mem (mul_mem (macT_zpow_mem _) (uFactor_inv_mem σ)) hc)
      (mul_mem (mul_mem (macT_zpow_mem _) hY) hc'), ?_⟩
  rw [hT]
  linear_combination (macT ^ (-(E : ℤ)) * (uFactor σ)⁻¹) * e + (macT ^ (-(E : ℤ)) * Y) * e' -
    (macT ^ (-(E : ℤ)) * X - macT ^ (-(E : ℤ)) * (macQ ^ (-(pivotA σ a b : ℤ)) *
      macT ^ (-2 * ((b - a : ℕ) : ℤ))) * Y) * hinv

/-- **Theorem 2 of congruences.tex, pivot in `λ`.** For a pivot `λ ∼_p λ'` with shared hook `h`,
`t^{-n(μ,ν,λ)} g^λ_{μν} ≡ t^{-n(μ,ν,λ')} g^λ'_{μν} (mod h)`. -/
theorem mickler_2606_17822v3_thm_2_pivot_congruence_lambda {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ ν lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    LaurentCong (pivotHook lam a b) (tNorm μ ν lam * gShifted d μ ν lam)
      (tNorm μ ν lam' * gShifted d μ ν lam') := by
  unfold tNorm
  exact cong_normalize hp (by rw [mickler_2606_17822v3_lem_7_n_pivot hp]; omega) (mickler_2606_17822v3_thm_2_mac_lr_laurent hP hJs hd μ ν lam')
    (mickler_2606_17822v3_prop_5_mac_output_pivot hP hJs hd μ ν hp)

/-- **Theorem 2 of congruences.tex, pivot in `ν`.** For a pivot `ν ∼_p ν'` with shared hook `h`,
`t^{-n(μ,ν,λ)} g^λ_{μν} ≡ t^{-n(μ,ν',λ)} g^λ_{μν'} (mod h)`. -/
theorem mickler_2606_17822v3_thm_2_pivot_congruence_nu {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ ν ν' lam : YoungDiagram} {a b : ℕ} (hp : PivotMove ν ν' a b) :
    LaurentCong (pivotHook ν a b) (tNorm μ ν lam * gShifted d μ ν lam)
      (tNorm μ ν' lam * gShifted d μ ν' lam) := by
  unfold tNorm
  exact cong_normalize hp (by rw [mickler_2606_17822v3_lem_7_n_pivot hp]; omega) (mickler_2606_17822v3_thm_2_mac_lr_laurent hP hJs hd μ ν' lam)
    (mickler_2606_17822v3_prop_7_mac_input_pivot hP hJs hd μ lam hp)

/-- **Theorem 2 of congruences.tex, pivot in `μ`.** For a pivot `μ ∼_p μ'` with shared hook `h`,
`t^{-n(μ,ν,λ)} g^λ_{μν} ≡ t^{-n(μ',ν,λ)} g^λ_{μ'ν} (mod h)`. This follows from the pivot in `ν`
and `g^λ_{μν} = g^λ_{νμ}`. -/
theorem mickler_2606_17822v3_thm_2_pivot_congruence_mu {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ μ' ν lam : YoungDiagram} {a b : ℕ} (hp : PivotMove μ μ' a b) :
    LaurentCong (pivotHook μ a b) (tNorm μ ν lam * gShifted d μ ν lam)
      (tNorm μ' ν lam * gShifted d μ' ν lam) := by
  have hg : ∀ κ, gShifted d κ ν lam = gShifted d ν κ lam := fun κ => by
    rw [gShifted, gShifted, shiftedLR_symm hJs hd]
  rw [hg μ, hg μ']
  unfold tNorm
  exact cong_normalize hp (by rw [mickler_2606_17822v3_lem_7_n_pivot hp]; omega) (mickler_2606_17822v3_thm_2_mac_lr_laurent hP hJs hd ν μ' lam)
    (mickler_2606_17822v3_prop_7_mac_input_pivot hP hJs hd ν lam hp)

end MacCongruence
