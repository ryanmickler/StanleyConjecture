import StanleyConj.UnionFKProofs
import StanleyConj.JackPieri

/-!
# Haiman's normalization in Statement F_K

Lemma C.1 of `union_correspondence_note.tex`: the modified Macdonald function
at the parameters `(q⁻¹, t)` is obtained from the normalized integral form
`n_λ J_λ(q, t)` by the algebra automorphism `p_k ↦ p_k / (1 - t⁻ᵏ)`.
This is a symmetric-function identity. It does not identify the Frobenius
series of the fibre of the Procesi bundle with the modified function.
-/

open MvPolynomial SymFun YoungDiagram

namespace UnionCorr

noncomputable section

/-- The algebra automorphism `π` in Lemma C.1, with inverse given on the power sums by
`p_k ↦ (1 - t⁻ᵏ) p_k`. -/
def haimanPi : SymFun QQt ≃ₐ[QQt] SymFun QQt := by
  let d (k : ℕ+) : QQt := 1 - macT⁻¹ ^ (k : ℕ)
  refine AlgEquiv.ofAlgHom (MacCongruence.scaleHom fun k => (d k)⁻¹)
    (MacCongruence.scaleHom d) ?_ ?_ <;>
    apply MvPolynomial.algHom_ext <;>
    intro k <;>
    have hd : d k ≠ 0 := MacCongruence.one_sub_macT_inv_pow_ne_zero' k
  · simp only [AlgHom.comp_apply, MacCongruence.scaleHom, aeval_X, map_mul, aeval_C,
      algebraMap_eq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hd, map_one, one_mul, AlgHom.id_apply]
  · simp only [AlgHom.comp_apply, MacCongruence.scaleHom, aeval_X, map_mul, aeval_C,
      algebraMap_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hd, map_one, one_mul, AlgHom.id_apply]

/-- The action of `π` on the generator `p_k` of the algebra of symmetric functions. -/
theorem haimanPi_powerSum (k : ℕ+) :
    haimanPi (X k) = (1 - macT⁻¹ ^ (k : ℕ))⁻¹ • (X k : SymFun QQt) := by
  change MacCongruence.scaleHom (fun j => (1 - macT⁻¹ ^ (j : ℕ))⁻¹) (X k) = _
  rw [MacCongruence.scaleHom, aeval_X, smul_eq_C_mul]

/-- The modified Macdonald function `H̃_λ(X; q⁻¹, t)` in the variables of Appendix C, defined
from the integral form at `(q⁻¹, t⁻¹)` as in that appendix. The argument `Pinv` is the monic
Macdonald family at `(q⁻¹, t⁻¹)`. -/
def haimanModifiedK (Pinv : YoungDiagram → SymFun QQt) (lam : YoungDiagram) : SymFun QQt :=
  macT ^ legSum lam • haimanPi (macJ macQ⁻¹ macT⁻¹ Pinv lam)

/-- A one-box diagram consists of the origin, since every nonempty diagram is closed to the northwest. -/
private theorem cells_of_size_one {κ : YoungDiagram} (hk : κ.size = 1) :
    κ.cells = {(0, 0)} := by
  obtain ⟨⟨i, j⟩, he⟩ := Finset.card_eq_one.mp hk
  have hm : (i, j) ∈ κ.cells := he ▸ Finset.mem_singleton_self _
  have h0 : (0, 0) ∈ κ.cells := κ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hm
  rw [he, Finset.mem_singleton] at h0
  rw [he, h0]

/-- Every size-one partition is the one-by-one rectangle. Northwest closure
forces the unique cell to be the origin. -/
theorem eq_oneBox_of_size_one {κ : YoungDiagram} (hk : κ.size = 1) : κ = rect 1 1 := by
  have hr : (rect 1 1).size = 1 := by rw [PairForm.size_rect, one_mul]
  exact YoungDiagram.ext ((cells_of_size_one hk).trans (cells_of_size_one hr).symm)

/-- The output Euler class at a one-box fixed point has the two cotangent
factors `1-q⁻¹` and `1-t` from the two plane directions. -/
theorem eulerK_of_size_one {κ : YoungDiagram} (hk : κ.size = 1) :
    eulerK κ = (1 - macQ⁻¹) * (1 - macT) := by
  obtain rfl := eq_oneBox_of_size_one hk
  simp [eulerK, cells_of_size_one hk, macLower, YoungDiagram.arm, YoungDiagram.leg,
    rowLen_rect, colLen_zero_rect_one]

/-- In degree one the normalized modified Macdonald function is the power sum `p₁`.
Macdonald VI (4.7) gives `P₍₁₎ = e₁ = p₁`. The one-box integral-form hook
cancels the factor from Haiman's plethystic substitution in Appendix C, Lemma C.1. -/
theorem haimanModifiedK_of_size_one {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ⁻¹ macT⁻¹ P) {κ : YoungDiagram} (hk : κ.size = 1) :
    haimanModifiedK P κ = X 1 := by
  obtain rfl := eq_oneBox_of_size_one hk
  have ha : (rect 1 1).arm (0, 0) = 0 := by simp [YoungDiagram.arm, rowLen_rect]
  have hl : (rect 1 1).leg (0, 0) = 0 := by simp [YoungDiagram.leg, colLen_zero_rect_one]
  have hne := MacCongruence.one_sub_macT_inv_pow_ne_zero' (1 : ℕ+)
  simp only [PNat.val_ofNat, pow_one] at hne
  rw [haimanModifiedK, macJ, IsOrthoTriangular.one_column_eq_e hP, PairForm.Example44.eFun_one', p,
    map_smul, haimanPi_powerSum]
  simp [macC, macLower, legSum, cells_of_size_one hk, ha, hl, smul_smul, hne]

/-- The factor from the leg sum converts the integral Macdonald normalization into the fixed-class
normalization used in Statement F_K. -/
private theorem macT_pow_legSum_mul_macKappa (lam : YoungDiagram) :
    macT ^ legSum lam * macKappa macQ macT lam = normK lam := by
  have h : (macT ^ legSum lam : QQt) ≠ 0 := pow_ne_zero _ macT_ne_zero
  unfold macKappa normK
  rw [← YoungDiagram.sum_arm_eq_legSum_transpose, pow_add, mul_inv,
    show lam.legSum = legSum lam from rfl]
  calc
    _ = (macT ^ legSum lam * (macT ^ legSum lam)⁻¹) *
          ((-1) ^ lam.size * (macQ ^ armSum lam)⁻¹ * (macT ^ lam.size)⁻¹) := by
          unfold armSum
          ring
    _ = _ := by rw [mul_inv_cancel₀ h, one_mul]

/-- **Lemma C.1** of the union correspondence note. Here `P` is the monic Macdonald family
at `(q, t)` and `Pinv` is the monic family at `(q⁻¹, t⁻¹)`. -/
theorem haimanModifiedK_eq_haimanPi {P Pinv : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv)
    (lam : YoungDiagram) :
    haimanModifiedK Pinv lam = haimanPi (normK lam • macJ macQ macT P lam) := by
  have hinv := hPinv.macdonald1995_vi_eq_4_14_iv_inverse_parameters
    (inv_ne_zero macQ_ne_zero) (inv_ne_zero macT_ne_zero)
  rw [inv_inv, inv_inv] at hinv
  have h : Pinv = P := macdonald1995_vi_eq_4_7_uniqueness hinv hP
  rw [h, haimanModifiedK,
    macdonald1995_vi_eq_8_5_integral_form_inverse_parameters macQ_ne_zero macT_ne_zero,
    map_smul, smul_smul, macT_pow_legSum_mul_macKappa, map_smul]

/-- Lemma C.1 in the fixed-point coordinates used in Theorem F.2: `π` applied to the
image under `toSymK` of the localized skyscraper class equals the modified function. -/
theorem haimanPi_toSymK_fixedClassK {P Pinv : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv)
    (lam : YoungDiagram) :
    haimanPi (toSymK P (fixedClassK lam)) = haimanModifiedK Pinv lam := by
  rw [FKProofs.toSymK_fixedClassK, haimanModifiedK_eq_haimanPi hP hPinv]

end

end UnionCorr
