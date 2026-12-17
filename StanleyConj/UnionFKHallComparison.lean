import StanleyConj.UnionFKCharacterComparison
import StanleyConj.UnionFibreHallPairing

/-!
# The Macdonald coefficient in the dual-kernel trace

The Frobenius descriptions of the input and output fibres use inverse torus
parameters. In the Hall pairing, Haiman's formula (3) for the two modified
functions cancels the two Koszul factors down to Macdonald's scalar product
(VI (1.5)). This computes the fixed-complex trace independently of its
identification with the union tangent cone.
-/

namespace UnionCorr
noncomputable section
open Isospectral MvPolynomial SymFun MacCongruence
set_option backward.isDefEq.respectTransparency false

/-- The dual kernel Euler trace is the Hall pairing of the product of the
two input fibre series with the Koszul-twisted output fibre series.
The size hypothesis puts all three terms on the same set of label counts. -/
theorem fixedUnionEulerValue_eq_hallForm {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (z : PlaneTorus) :
    fixedUnionEulerValue μ ν lam z =
      hallForm (fibreFrobenius μ z⁻¹ (Fin μ.size) * fibreFrobenius ν z⁻¹ (Fin ν.size))
        (koszulPlethysm (z 0) (koszulPlethysm (z 1) (fibreFrobenius lam z (Fin lam.size)))) := by
  rw [fixedUnionEulerValue_eq_outputFunctional]
  apply outputFibreFunctional_eq_hallForm
  rw [hs]
  simpa only [SymFun.IsHomogeneous, Fintype.card_fin] using MvPolynomial.IsWeightedHomogeneous.mul
    (fibreFrobenius_homogeneous μ z⁻¹ (Fin μ.size)) (fibreFrobenius_homogeneous ν z⁻¹ (Fin ν.size))

/-- The output plethystic denominator in Haiman (2001), (3), at parameters
`(q,t⁻¹)` sends `pₖ` to `pₖ/(1-t^k)`. -/
private def outputPlethysm : SymFun QQt →ₐ[QQt] SymFun QQt :=
  scaleHom fun k => (1 - macT^(k : ℕ))⁻¹

/-- The modified Macdonald function of the output fibre, at the dual plane
parameter `(q,t⁻¹)`. Haiman (2001), (3), uses the ordinary integral form
`J_λ(q,t)` with the prefactor `t^{-n(λ)}` in this specialization. -/
def haimanOutputModifiedK (P : YoungDiagram → SymFun QQt) (lam : YoungDiagram) : SymFun QQt :=
  outputPlethysm ((macT ^ legSum lam)⁻¹ • macJ macQ macT P lam)

/-- The Hall pairing of an input with its Haiman denominator and an output
with the dual denominator and two Koszul factors is Macdonald's scalar product.
On `pₖ` the surviving weight beyond the centralizer order is
`(1-q^k)/(1-t^k)` (Macdonald VI (1.5)). -/
private theorem hallForm_koszul_eq_macForm (φ : QQt →+* ℂ) (f g : SymFun QQt) :
    hallForm (MvPolynomial.map φ (haimanPi f))
      (koszulPlethysm (dualPlaneParameter φ 0) (koszulPlethysm (dualPlaneParameter φ 1)
        (MvPolynomial.map φ (outputPlethysm g)))) = φ (macForm macQ macT f g) := by
  let D (a : QQt) (ρ : PowType) := ρ.prod fun k m => (1 - a^(k : ℕ))^m
  have hcoeff (ρ : PowType) (a : QQt) (p : SymFun QQt) :
      coeff ρ (scaleHom (fun k => (1 - a^(k : ℕ))⁻¹) p) = (D a ρ)⁻¹ * coeff ρ p := by
    rw [coeff_scaleHom]
    simp [D, Finsupp.prod, inv_pow, Finset.prod_inv_distrib]
  have hin (ρ : PowType) : coeff ρ (haimanPi f) = (D macT⁻¹ ρ)⁻¹ * coeff ρ f :=
    hcoeff ρ macT⁻¹ f
  have hc (ρ : PowType) (a : QQt) : koszulCycleFactor (φ a) ρ = φ (D a ρ) := by
    simp only [koszulCycleFactor_eq_prod, D, map_finsuppProd, map_pow, map_sub, map_one]
  have hs : (MvPolynomial.map φ (haimanPi f)).support ⊆ f.support := by
    intro ρ hm
    contrapose! hm
    rw [notMem_support_iff, coeff_map, hin, notMem_support_iff.mp hm, mul_zero, map_zero]
  rw [hallForm, diagForm_eq_sum_of_subset _ hs, macForm, diagForm, map_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  have hweight : macWeight macQ macT ρ = (ρ.zee : QQt) * (D macQ ρ / D macT ρ) := by
    simp [D, macWeight, Finsupp.prod, div_pow, Finset.prod_div_distrib]
  have hne : D macT⁻¹ ρ ≠ 0 := Finsupp.prod_ne_zero_iff.mpr fun k _ =>
    pow_ne_zero _ (one_sub_macT_inv_pow_ne_zero' k)
  change _ * coeff ρ (koszulPlethysm (φ macQ) (koszulPlethysm ((φ macT)⁻¹)
    (MvPolynomial.map φ (outputPlethysm g)))) * _ = _
  rw [coeff_koszulPlethysm, coeff_koszulPlethysm, ← map_inv₀, hc, hc, coeff_map, coeff_map, hin,
    outputPlethysm, hcoeff, hweight]
  simp only [div_eq_mul_inv, map_mul, map_inv₀, map_natCast]
  field_simp [show φ (D macT⁻¹ ρ) ≠ 0 from (map_ne_zero φ).mpr hne]

/-- Reversing the coefficient parameters in the input modified function gives
the output modified function. Macdonald VI (4.14)(iv) fixes the monic family
under simultaneous inversion, while Haiman's plethystic denominator changes
from `1-t^{-k}` to `1-t^k`. -/
private theorem map_inversion_haimanModifiedK (ι : QQt →+* QQt)
    (hq : ι macQ = macQ⁻¹) (ht : ι macT = macT⁻¹)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    MvPolynomial.map ι (haimanModifiedK P lam) = haimanOutputModifiedK P lam := by
  have hm (a : QQt) (f : SymFun QQt) : MvPolynomial.map ι (a • f) = ι a • MvPolynomial.map ι f := by
    simp [MvPolynomial.smul_eq_C_mul]
  have hc : ι (macC macQ⁻¹ macT⁻¹ lam) = macC macQ macT lam := by
    rw [← macC_map, map_inv₀, map_inv₀, hq, ht, inv_inv, inv_inv]
  have hJ : MvPolynomial.map ι (macJ macQ⁻¹ macT⁻¹ P lam) = macJ macQ macT P lam := by
    rw [macJ, hm, hc, macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion ι hq ht hP]
    rfl
  have hscale (f : SymFun QQt) : MvPolynomial.map ι (haimanPi f) = outputPlethysm (MvPolynomial.map ι f) := by
    ext ρ
    change coeff ρ (MvPolynomial.map ι (scaleHom (fun k => (1 - macT⁻¹^(k : ℕ))⁻¹) f)) = _
    simp only [outputPlethysm, coeff_map, coeff_scaleHom, map_mul, map_finsuppProd,
      map_inv₀, map_pow, map_sub, map_one, ht, inv_inv]
  rw [haimanModifiedK, haimanOutputModifiedK, hm, hscale, hJ, map_pow, ht, inv_pow, map_smul]

/-- The single Haiman fibre identity, applied at generic complex parameters
and at their inverses, identifies the output series at `(q,t⁻¹)`.
The output formula therefore requires no separate representation theorem. -/
theorem outputFibre_eq_modified_of_inverse_fibre (φ : QQt →+* ℂ) (ι : QQt →+* QQt)
    (hq : ι macQ = macQ⁻¹) (ht : ι macT = macT⁻¹) {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (lam : YoungDiagram)
    (hInv : fibreFrobenius lam (dualPlaneParameter (φ.comp ι))⁻¹ (Fin lam.size) =
      MvPolynomial.map (φ.comp ι) (haimanModifiedK P lam)) :
    fibreFrobenius lam (dualPlaneParameter φ) (Fin lam.size) =
      MvPolynomial.map φ (haimanOutputModifiedK P lam) := by
  have hz : (dualPlaneParameter (φ.comp ι))⁻¹ = dualPlaneParameter φ := by
    funext d
    apply Units.ext
    fin_cases d <;> simp [dualPlaneParameter, RingHom.comp_apply, hq, ht]
  rwa [hz, ← MvPolynomial.map_map, map_inversion_haimanModifiedK ι hq ht hP] at hInv

/-- For a matching-size triple, identifying its three fibre series with
the modified functions gives the fixed dual complex's Euler trace as the
Macdonald coefficient times its three normalization factors. The hypotheses
concern only these three fibres, so the formula applies degree by degree. -/
theorem fixedUnionEulerValue_eq_macPair_of_fibre (φ : QQt →+* ℂ)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size)
    (hμ : fibreFrobenius μ (dualPlaneParameter φ)⁻¹ (Fin μ.size) = MvPolynomial.map φ (haimanModifiedK P μ))
    (hν : fibreFrobenius ν (dualPlaneParameter φ)⁻¹ (Fin ν.size) = MvPolynomial.map φ (haimanModifiedK P ν))
    (hout : fibreFrobenius lam (dualPlaneParameter φ) (Fin lam.size) = MvPolynomial.map φ (haimanOutputModifiedK P lam)) :
    fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) =
      φ (normK μ * normK ν * (macT ^ legSum lam)⁻¹ * macPair macQ macT P μ ν lam) := by
  have hi := hP.macdonald1995_vi_eq_4_14_iv_inverse_parameters macQ_ne_zero macT_ne_zero
  rw [fixedUnionEulerValue_eq_hallForm hs, hμ, hν, hout,
    haimanModifiedK_eq_haimanPi hP hi, haimanModifiedK_eq_haimanPi hP hi,
    ← map_mul, ← map_mul, haimanOutputModifiedK, hallForm_koszul_eq_macForm,
    smul_mul_smul_comm, macForm_smul_left, macForm_smul_right]
  unfold macPair
  congr 1
  ring

/-- Multiplying the geometric product coefficient by the Macdonald norm
and the three fibre factors gives the raw restriction. This is the
localization normalization (C.1) of the union correspondence note. -/
private theorem normalized_coefK_eq_corrRestrK {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) :
    normK μ * normK ν * (macT ^ legSum lam)⁻¹ *
      (FKProofs.coefK μ ν lam * macNorm macQ macT lam) = corrRestrK μ ν lam := by
  have hE : normK lam * (macT/macQ)^lam.size * (macT^legSum lam)⁻¹ * macNorm macQ macT lam =
      eulerK lam := by
    rw [normK, eulerK_eq, div_pow, pow_add]
    field_simp [macQ_ne_zero, macT_ne_zero]
  rw [FKProofs.coefK]
  calc
    _ = (normK lam * (macT/macQ)^lam.size * (macT^legSum lam)⁻¹ * macNorm macQ macT lam) *
        corrRestrK μ ν lam / eulerK lam := by rw [FKProofs.normK_eq_mul hs]; ring
    _ = _ := by rw [hE]; field_simp [FKProofs.eulerK_ne_zero]

/-- At each matching-size triple, Haiman's fibre identity identifies the
Euler-restriction comparison with equality of the geometric and shifted
product coefficients. This uses the computed Hall pairing at both torus
parameters and the top-degree shifted product theorem. -/
theorem eulerRestriction_iff_coefK_eq_shiftedLR (φ : QQt →+* ℂ) (ι : QQt →+* QQt)
    (hq : ι macQ = macQ⁻¹) (ht : ι macT = macT⁻¹)
    {P Js : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hIn : MonomialFibreMacdonaldCharacter φ P) (hInv : MonomialFibreMacdonaldCharacter (φ.comp ι) P)
    (hJs : IsShiftedMacJ Js) {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt}
    (hd : IsShiftedLR Js d) {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size) :
    (fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam)) ↔
      FKProofs.coefK μ ν lam = d μ ν lam := by
  have hout := outputFibre_eq_modified_of_inverse_fibre φ ι hq ht hP lam (hInv lam)
  rw [fixedUnionEulerValue_eq_macPair_of_fibre φ hP hs (hIn μ) (hIn ν) hout, φ.injective.eq_iff,
    macPair_eq_shiftedLR_mul_norm hP hJs hd hs, ← normalized_coefK_eq_corrRestrK hs]
  have hf : normK μ * normK ν * (macT ^ legSum lam)⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (FKProofs.normK_ne_zero μ) (FKProofs.normK_ne_zero ν))
      (inv_ne_zero (pow_ne_zero _ macT_ne_zero))
  rw [mul_right_inj' hf, mul_left_inj' (macNorm_ne_zero lam), eq_comm]

/-- Given Haiman's fibre identity at generic parameters, Statement F_K
is equivalent to comparing the fixed-complex Euler trace with the dual
tangent-cone restriction only for two nonempty inputs contained in the
output. No comparison on an empty-input diagonal is needed on this route. -/
theorem union_correspondence_k_product_iff_nested_euler_of_fibre (φ : QQt →+* ℂ) (ι : QQt →+* QQt)
    (hq : ι macQ = macQ⁻¹) (ht : ι macT = macT⁻¹)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hIn : MonomialFibreMacdonaldCharacter φ P) (hInv : MonomialFibreMacdonaldCharacter (φ.comp ι) P) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ μ ν lam : YoungDiagram, μ ≠ ⊥ → ν ≠ ⊥ → lam.size = μ.size + ν.size →
        μ ≤ lam → ν ≤ lam →
        fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  rw [union_correspondence_k_product_iff_positive_nested_shiftedLR hJs hd]
  constructor
  · exact fun h μ ν lam hμ hν hs hμl hνl =>
      (eulerRestriction_iff_coefK_eq_shiftedLR φ ι hq ht hP hIn hInv hJs hd hs).mpr (h μ ν lam hμ hν hs hμl hνl)
  · exact fun h μ ν lam hμ hν hs hμl hνl =>
      (eulerRestriction_iff_coefK_eq_shiftedLR φ ι hq ht hP hIn hInv hJs hd hs).mp (h μ ν lam hμ hν hs hμl hνl)

end
end UnionCorr
