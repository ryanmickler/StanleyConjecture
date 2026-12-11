import StanleyConj.UnionTwoLabelFibre
import StanleyConj.UnionFKCharacterComparison
import StanleyConj.MacOneRow

/-!
# The two-box fibre in Haiman's Frobenius formula

With two labels there are only two cycle types. The identity fixes both
basis monomials and the transposition negates the nonconstant one.
Haiman's Frobenius average (2001, §3.9, equation (53)) thus depends only
on the torus weight of the second box.
-/

open MvPolynomial SymFun YoungDiagram MacCongruence
namespace UnionCorr
open Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The two cell coordinates of the horizontal domino, in chart order
(row, column). Its nonconstant tautological basis monomial is `x`. -/
private theorem cells_horizontal_domino :
    (rect 2 1).cells = {(0,0), (0,1)} := by
  ext ⟨i,j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, rowLen_rect, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

/-- The two cell coordinates of the vertical domino. Its nonconstant
tautological basis monomial is `y`. -/
private theorem cells_vertical_domino :
    (rect 1 2).cells = {(0,0), (1,0)} := by
  ext ⟨i,j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, rowLen_rect, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

/-- Every two-box diagram is a horizontal or vertical domino. If the first
row contains both boxes, its two cells exhaust the diagram. -/
theorem eq_domino_of_size_two {μ : YoungDiagram} (hs : μ.size = 2) :
    μ = rect 2 1 ∨ μ = rect 1 2 := by
  by_cases h : μ.rowLen 0 ≤ 1
  · right
    have he := SymFun.eq_rect_one_of_rowLen_zero_le_one h
    have hlen : μ.length = 2 := by
      simpa [PairForm.size_rect, hs] using (congrArg YoungDiagram.size he).symm
    rwa [hlen] at he
  · left
    have hsub : (rect 2 1).cells ⊆ μ.cells := by
      rw [cells_horizontal_domino]
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> rw [mem_cells, mem_iff_lt_rowLen] <;> omega
    have he := Finset.eq_of_subset_of_card_le hsub
      (show μ.size ≤ (rect 2 1).size by simp [hs, PairForm.size_rect])
    exact YoungDiagram.ext he.symm

/-- The Frobenius characteristic of a two-dimensional graded permutation
module with a trivial constant line and a sign line of weight `w`. -/
def twoBoxFrobenius {F : Type*} [Field F] (w : F) : SymFun F :=
  (2 : F)⁻¹ • ((1 + w) • (X 1 : SymFun F)^2 + (1 - w) • X 2)

/-- The only permutations of two labels are the identity and the swap.
Averaging their traces gives Haiman's equation (53) in the power-sum basis. -/
private theorem fibreFrobenius_two_of_character (μ : YoungDiagram) (t : PlaneTorus) (w : ℂ)
    (hw : ∀ g : Equiv.Perm (Fin 2), orderedMonomialFibreCharacter μ t g =
      1 + (if g 0 = 0 then 1 else -1) * w) :
    fibreFrobenius μ t (Fin 2) = twoBoxFrobenius w := by
  classical
  have h0 : finRotate 2 0 ≠ 0 := by decide
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ finRotate 2 := fun h =>
    h0 (congrArg (fun e : Equiv.Perm (Fin 2) => e 0) h.symm)
  have hc : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    rw [Fintype.card_perm, Fintype.card_fin]; decide
  have hu : ({1, finRotate 2} : Finset (Equiv.Perm (Fin 2))) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc, hn])
  have hp : ∀ (g : Equiv.Perm (Fin 2)), permutationPowerType g =
      (g.partition.parts.map Nat.toPNat').toFinsupp := by
    intro g
    unfold permutationPowerType
    rw [Subsingleton.elim (fun a b : Fin 2 => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Fin 2))]
  have hid : permutationPowerType (1 : Equiv.Perm (Fin 2)) = Finsupp.single 1 2 := by
    rw [hp, Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType]
    simp [Multiset.replicate_succ]
    rw [← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, ← Finsupp.single_add]
    rfl
  have hrot : permutationPowerType (finRotate 2) = Finsupp.single 2 1 := by
    rw [hp, Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType]
    simp
    rfl
  rw [fibreFrobenius, Subsingleton.elim (fun a b : Fin 2 => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin 2)), hc, ← hu, Finset.sum_pair hn, hw, hw, hid, hrot]
  simp only [twoBoxFrobenius, Equiv.Perm.one_apply, if_true, one_mul, if_neg h0,
    neg_one_mul, ← sub_eq_add_neg, Nat.cast_ofNat]
  rw [X_pow_eq_monomial]
  rfl

/-- At a horizontal domino the nonconstant line has weight `t 0`, the
character on the first coordinate of the plane. -/
theorem fibreFrobenius_horizontal_domino (t : PlaneTorus) :
    fibreFrobenius (rect 2 1) t (Fin 2) = twoBoxFrobenius (t 0 : ℂ) := by
  apply fibreFrobenius_two_of_character
  intro g
  rw [twoLabel_monomial_character _ (by simp [PairForm.size_rect])]
  rw [Finset.sum_coe_sort (f := fun c : ℕ × ℕ =>
    ((if g 0 = 0 then (1 : ℂ) else -1) * (t 0 : ℂ)) ^ c.2 *
    ((if g 0 = 0 then (1 : ℂ) else -1) * (t 1 : ℂ)) ^ c.1), cells_horizontal_domino]
  by_cases h : g 0 = 0 <;> simp [h]

/-- At a vertical domino the nonconstant line has weight `t 1`, the
character on the second coordinate of the plane. -/
theorem fibreFrobenius_vertical_domino (t : PlaneTorus) :
    fibreFrobenius (rect 1 2) t (Fin 2) = twoBoxFrobenius (t 1 : ℂ) := by
  apply fibreFrobenius_two_of_character
  intro g
  rw [twoLabel_monomial_character _ (by simp [PairForm.size_rect])]
  rw [Finset.sum_coe_sort (f := fun c : ℕ × ℕ =>
    ((if g 0 = 0 then (1 : ℂ) else -1) * (t 0 : ℂ)) ^ c.2 *
    ((if g 0 = 0 then (1 : ℂ) else -1) * (t 1 : ℂ)) ^ c.1), cells_vertical_domino]
  by_cases h : g 0 = 0 <;> simp [h]

/-- Macdonald VI (4.9) and the generating function VI (2.8) give the
power-sum expansion of the integral form for the horizontal domino. -/
theorem macJ_horizontal_domino {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    macJ macQ macT P (rect 2 1) =
      (2 : QQt)⁻¹ • (((1 + macQ) * (1 - macT)^2) • (X 1 : SymFun QQt)^2 +
        ((1 - macQ) * (1 - macT^2)) • X 2) := by
  have hc : macC macQ macT (rect 2 1) = (1 - macQ * macT) * (1 - macT) := by
    simp [macC, cells_horizontal_domino, macLower, YoungDiagram.arm, YoungDiagram.leg,
      ← rowLen_transpose, PairForm.transpose_rect, rowLen_rect]
  have hg : gFun macQ macT 2 = (2 : QQt)⁻¹ •
      ((gCoef macQ macT 1)^2 • (X 1 : SymFun QQt)^2 + gCoef macQ macT 2 • X 2) := by
    rw [gFun_succ, Fin.sum_univ_two]
    norm_num [gFun, SymFun.p, Fin.sum_univ_one, pow_two, ← smul_smul, mul_smul_comm]
    rfl
  have hq1 : 1 - macQ ≠ 0 := by simpa using one_sub_macQ_pow_ne_zero' 1
  have hq2 : 1 - macQ^2 ≠ 0 := one_sub_macQ_pow_ne_zero' 2
  have ht : 1 - macT ≠ 0 := by simpa using MacBook.one_sub_macT_mul_macQ_pow_ne_zero 0
  have hqt : 1 - macT * macQ ≠ 0 := by simpa using MacBook.one_sub_macT_mul_macQ_pow_ne_zero 1
  have hqt' : 1 - macQ * macT ≠ 0 := mul_comm macT macQ ▸ hqt
  rw [macJ, hc, macdonald1995_vi_eq_4_9_one_row_holds P hP 2,
    MacBook.prod_macB_eq_qbinCoef, hg]
  simp only [smul_add, smul_smul]
  congr 1 <;> congr 1 <;>
    simp only [gCoef, qbinCoef, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero,
      pow_one, mul_one, one_mul, show 0 + 1 = 1 by rfl, show 1 + 1 = 2 by rfl, mul_inv,
      div_eq_mul_inv, inv_inv]
  all_goals
    field_simp [hq1, hq2, ht, hqt, hqt'] <;> ring

/-- For the vertical domino the monic Macdonald polynomial is elementary.
Newton's degree-two identity gives its integral form in the power sums
at either ordinary or inverted parameters. -/
theorem macJ_vertical_domino {q t : QQt} {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP q t P) :
    macJ q t P (rect 1 2) = ((1 - t^2) * (1 - t) * (2 : QQt)⁻¹) •
      ((X 1 : SymFun QQt)^2 - X 2) := by
  have hc : macC q t (rect 1 2) = (1 - t^2) * (1 - t) := by
    simp [macC, cells_vertical_domino, macLower, YoungDiagram.arm, YoungDiagram.leg,
      colLen_zero_rect_one, rowLen_rect]
  have he : eFun 2 = (2 : QQt)⁻¹ • ((X 1 : SymFun QQt)^2 - X 2) := by
    symm
    apply (inv_smul_eq_iff₀ (by norm_num : (2 : QQt) ≠ 0)).mpr
    rw [smul_eq_C_mul, map_ofNat]
    simpa [pow_two, SymFun.p] using PairForm.Example44.eFun_two'.symm
  rw [macJ, hc, IsOrthoTriangular.one_column_eq_e hP, he, smul_smul]


/-- The first positive-degree integral Macdonald product has two possible
outputs. Expanding the two integral forms in power sums gives its row and
column coefficients, including the common denominator `1 - q t`. -/
theorem macJ_one_box_square {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    macJ macQ macT P (rect 1 1) * macJ macQ macT P (rect 1 1) =
      ((1 - macT) / (1 - macQ * macT)) • macJ macQ macT P (rect 2 1) +
      ((1 - macQ) / (1 - macQ * macT)) • macJ macQ macT P (rect 1 2) := by
  have hc : (rect 1 1).cells = {(0,0)} := by
    ext ⟨i,j⟩
    simp [mem_iff_lt_rowLen, rowLen_rect]
    split_ifs <;> omega
  have h1 : macJ macQ macT P (rect 1 1) = (1 - macT) • (X 1 : SymFun QQt) := by
    rw [macJ, IsOrthoTriangular.one_column_eq_e hP, PairForm.Example44.eFun_one']
    simp [macC, hc, macLower, YoungDiagram.arm, YoungDiagram.leg, rowLen_rect, colLen_zero_rect_one, SymFun.p]
  have hd : 1 - macQ * macT ≠ 0 := by
    simpa [mul_comm] using MacBook.one_sub_macT_mul_macQ_pow_ne_zero 1
  rw [h1, smul_mul_smul_comm, ← pow_two (X 1 : SymFun QQt), macJ_horizontal_domino hP, macJ_vertical_domino hP]
  have combine (x y : SymFun QQt) (r a b c e : QQt) (hu : r = a + c) (hv : b = e) :
      r • x = (a • x + b • y) + (c • x - e • y) := by
    rw [hu, hv, add_smul]
    abel
  simp only [smul_add, smul_sub, smul_smul]
  have hd' : 1 - macT * macQ ≠ 0 := mul_comm macQ macT ▸ hd
  apply combine
  all_goals field_simp [hd, hd']
  all_goals ring

/-- For any interpolating family satisfying the project's normalization, the
two top-degree coefficients in the shifted one-box square are
`(1-t)/(1-qt)` and `(1-q)/(1-qt)`. Pairing the ordinary degree-two expansion
with each domino isolates these values independently of Statement F_K. -/
theorem shiftedLR_one_box_square {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d) :
    d (rect 1 1) (rect 1 1) (rect 2 1) = (1 - macT) / (1 - macQ * macT) ∧
    d (rect 1 1) (rect 1 1) (rect 1 2) = (1 - macQ) / (1 - macQ * macT) := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  have hne : rect 2 1 ≠ rect 1 2 := by
    intro he
    have := congrArg (fun ρ : YoungDiagram => ρ.rowLen 0) he
    simp [rowLen_rect] at this
  have he (ρ : YoungDiagram) (hs : ρ.size = 2) :=
    macPair_eq_shiftedLR_mul_norm hP hJs hd
      (μ := rect 1 1) (ν := rect 1 1) (lam := ρ) (by simp [hs, PairForm.size_rect])
  have hadd (x y z : SymFun QQt) : macForm macQ macT (x + y) z =
      macForm macQ macT x z + macForm macQ macT y z := by
    unfold macForm
    rw [diagForm_comm, diagForm_add_right, diagForm_comm, diagForm_comm _ z y]
  have hnorm := macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula
    macdonald1995_vi_eq_6_19_norm_formula_holds hP
  constructor
  · have h := he (rect 2 1) (by simp [PairForm.size_rect])
    rw [macPair, macJ_one_box_square hP, hadd, macForm_smul_left, macForm_smul_left,
      hnorm, macJ_orthogonal hP hne.symm, mul_zero, add_zero] at h
    exact mul_right_cancel₀ (macNorm_ne_zero _) h.symm
  · have h := he (rect 1 2) (by simp [PairForm.size_rect])
    rw [macPair, macJ_one_box_square hP, hadd, macForm_smul_left, macForm_smul_left,
      macJ_orthogonal hP hne, hnorm, mul_zero, zero_add] at h
    exact mul_right_cancel₀ (macNorm_ne_zero _) h.symm

/-- Clearing a nonzero parameter turns the inverse plethystic denominator
into a fraction with polynomial denominator. This applies to both plane weights. -/
private theorem inv_one_sub_parameter_inv (u : QQt) (hu : u ≠ 0) :
    (1 - u⁻¹)⁻¹ = u / (u - 1) := by
  rw [show 1 - u⁻¹ = (u - 1) / u by field_simp]
  rw [inv_div]

/-- The modified Macdonald function of a vertical domino has a sign line
of weight `t` in the parameters of Appendix C, as in Haiman (2001), (55). -/
theorem haimanModifiedK_vertical_domino {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ⁻¹ macT⁻¹ P) :
    haimanModifiedK P (rect 1 2) = twoBoxFrobenius macT := by
  have hl : legSum (rect 1 2) = 1 := by
    simp [legSum, cells_vertical_domino, YoungDiagram.leg, colLen_zero_rect_one]
  have ht₁ : macT - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using macT_pow_ne_one' 1)
  have ht₂ : macT^2 - 1 ≠ 0 := sub_ne_zero.mpr (macT_pow_ne_one' 2)
  rw [haimanModifiedK, hl, pow_one, macJ_vertical_domino hP, map_smul, map_sub,
    map_pow, haimanPi_powerSum, haimanPi_powerSum, twoBoxFrobenius]
  simp only [PNat.val_ofNat, pow_one, inv_pow,
    inv_one_sub_parameter_inv macT macT_ne_zero,
    inv_one_sub_parameter_inv (macT^2) (pow_ne_zero _ macT_ne_zero), smul_pow]
  simp only [smul_sub, smul_add, smul_smul]
  rw [sub_eq_add_neg (_ • _ : SymFun QQt), ← neg_smul]
  congr 1 <;> congr 1 <;> field_simp [macT_ne_zero, ht₁, ht₂] <;> ring

/-- The modified Macdonald function of a horizontal domino has a sign
line of weight `q⁻¹` at the parameters used by the fixed-fibre comparison. -/
theorem haimanModifiedK_horizontal_domino {P : YoungDiagram → SymFun QQt}
    (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ P) :
    haimanModifiedK P (rect 2 1) = twoBoxFrobenius macQ⁻¹ := by
  have hP := hPinv.macdonald1995_vi_eq_4_14_iv_inverse_parameters
    (inv_ne_zero macQ_ne_zero) (inv_ne_zero macT_ne_zero)
  rw [inv_inv, inv_inv] at hP
  have hn : normK (rect 2 1) = macQ⁻¹ * (macT^2)⁻¹ := by
    norm_num [normK, PairForm.size_rect, armSum, cells_horizontal_domino, YoungDiagram.arm, rowLen_rect]
  have ht₁ : macT - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using macT_pow_ne_one' 1)
  have ht₂ : macT^2 - 1 ≠ 0 := sub_ne_zero.mpr (macT_pow_ne_one' 2)
  rw [haimanModifiedK_eq_haimanPi hP hPinv, hn, macJ_horizontal_domino hP,
    map_smul, map_smul, map_add, map_smul, map_pow, haimanPi_powerSum, map_smul,
    haimanPi_powerSum, twoBoxFrobenius]
  simp only [PNat.val_ofNat, pow_one, inv_pow,
    inv_one_sub_parameter_inv macT macT_ne_zero,
    inv_one_sub_parameter_inv (macT^2) (pow_ne_zero _ macT_ne_zero), smul_pow, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> field_simp [macQ_ne_zero, macT_ne_zero, ht₁, ht₂] <;> ring

/-- A field embedding transports the two-box Frobenius polynomial by
applying the embedding to the sign-line weight. -/
private theorem map_twoBoxFrobenius (φ : QQt →+* ℂ) (w : QQt) :
    MvPolynomial.map φ (twoBoxFrobenius w) = twoBoxFrobenius (φ w) := by
  simp [twoBoxFrobenius, smul_eq_C_mul, map_ofNat]

/-- Haiman's character identity holds on every two-box fixed fibre in the
project's parameters. The horizontal sign line has weight `q⁻¹` and the
vertical sign line has weight `t`. This follows from the ordered chart
algebra and the explicit degree-two integral forms. -/
theorem monomialFibreMacdonaldCharacter_two (φ : QQt →+* ℂ)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ⁻¹ macT⁻¹ P)
    {μ : YoungDiagram} (hs : μ.size = 2) :
    fibreFrobenius μ (dualPlaneParameter φ)⁻¹ (Fin μ.size) =
      MvPolynomial.map φ (haimanModifiedK P μ) := by
  rw [hs]
  rcases eq_domino_of_size_two hs with rfl | rfl
  · rw [fibreFrobenius_horizontal_domino, haimanModifiedK_horizontal_domino hP, map_twoBoxFrobenius]
    simp [dualPlaneParameter]
  · rw [fibreFrobenius_vertical_domino, haimanModifiedK_vertical_domino hP, map_twoBoxFrobenius]
    simp [dualPlaneParameter]

/-- After the two-box calculation, the fibre-character hypothesis in
Statement F_K only requires diagrams with at least three boxes. -/
theorem monomialFibreMacdonaldCharacter_iff_size_ge_three (φ : QQt →+* ℂ)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ⁻¹ macT⁻¹ P) :
    MonomialFibreMacdonaldCharacter φ P ↔ ∀ μ : YoungDiagram, 3 ≤ μ.size →
      fibreFrobenius μ (dualPlaneParameter φ)⁻¹ (Fin μ.size) =
        MvPolynomial.map φ (haimanModifiedK P μ) := by
  refine ⟨fun h μ _ => h μ, fun h => (monomialFibreMacdonaldCharacter_iff_size_ge_two φ hP).mpr ?_⟩
  intro μ hμ
  by_cases hs : μ.size = 2
  · exact monomialFibreMacdonaldCharacter_two φ hP hs
  · exact h μ (by omega)

end
end UnionCorr
