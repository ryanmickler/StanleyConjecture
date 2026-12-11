import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import StanleyConj.UnionKoszulCycleFactors
import StanleyConj.UnionFKDiagonal
import StanleyConj.UnionFKHaiman

/-!
# Recovering Statement F_K from the fixed-kernel and fibre characters

The Euler trace of the fixed dual complex is a linear functional of the product
of the input Frobenius characteristics. The same functional occurs for every
splitting of the labels. Evaluating it with one input empty determines its values
on an entire Macdonald basis by the geometric diagonal calculation.

We use Haiman (2001), §3.9, equations (55)–(56) and Theorem 2, as an explicit
fibre-character hypothesis. A second hypothesis compares the fixed dual complex
with the tangent-cone restriction. The deduction from those two inputs is the
fixed-point form of Appendix F.2 of the union correspondence note.
-/

open MvPolynomial SymFun MacCongruence
namespace UnionCorr
noncomputable section

open Isospectral

open Cardinal in
open scoped Cardinal in
/-- The independent parameters of `ℚ(q,t)` can be evaluated faithfully in
the complex numbers. Two elements of a transcendence basis for `ℂ/ℚ` suffice,
since that basis has the cardinality of the continuum. -/
theorem nonempty_complexMacdonaldEmbedding : Nonempty (QQt →+* ℂ) := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hC : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  have hcard := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    (fun x : s => (x : ℂ)) hs (Cardinal.mk_le_aleph0 (α := ℚ)) hC
  have h₂ : #(Fin 2) ≤ #s := (Cardinal.mk_le_aleph0 (α := Fin 2)).trans (hcard ▸ hC.le)
  obtain ⟨e⟩ := (Cardinal.lift_mk_le' (α := Fin 2) (β := s)).mp (by simpa using h₂)
  have hi := hs.1.comp (e : Fin 2 → s) e.injective
  exact ⟨IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mp hi)⟩

/-- Evaluate the dual kernel at the inverse plane-function characters in
Appendix C. Its input Frobenius factors are evaluated at `(q⁻¹,t)`.
A field embedding preserves rational-function identities and their nonzero
denominators. -/
def dualPlaneParameter (φ : QQt →+* ℂ) : PlaneTorus :=
  ![Units.mk0 (φ macQ) ((map_ne_zero _).mpr macQ_ne_zero),
    (Units.mk0 (φ macT) ((map_ne_zero _).mpr macT_ne_zero))⁻¹]

/-- The alternating torus trace on the homology of the monomial fixed complex
with one label per input box. At the dual parameter this is the character
to be compared with the tangent-cone restriction of Appendix C. -/
def fixedUnionEulerValue (μ ν lam : YoungDiagram) (z : PlaneTorus) : ℂ :=
  ∑ j ∈ Finset.range (2 * (μ.size + ν.size) + 1), (-1 : ℂ)^j * LinearMap.trace ℂ _
    (fixedDualHomologyTorus (ι := Fin μ.size) (κ := Fin ν.size) μ ν lam j z)

/-- With the label counts fixed by the input diagrams, the output functional
computes the alternating trace on the product of their Frobenius characteristics. -/
theorem fixedUnionEulerValue_eq_outputFunctional (μ ν lam : YoungDiagram) (z : PlaneTorus) :
    fixedUnionEulerValue μ ν lam z = outputFibreFunctional lam z
      (fibreFrobenius μ z⁻¹ (Fin μ.size) * fibreFrobenius ν z⁻¹ (Fin ν.size)) := by
  simpa only [fixedUnionEulerValue, Fintype.card_fin] using
    fixedDualHomology_eulerTrace_eq_frobeniusProduct (ι := Fin μ.size) (κ := Fin ν.size) μ ν lam z

/-- The product of the two fixed-class images in Haiman's normalization has
coefficients `(n_μ n_ν / n_κ) d^κ_{μν}`. This uses the proved top-degree
shifted product identity and the algebra automorphism of Appendix C, Lemma C.1. -/
theorem haimanFixedClass_product {P Js : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν : YoungDiagram) :
    haimanPi (toSymK P (fixedClassK μ)) * haimanPi (toSymK P (fixedClassK ν)) =
      ∑ κ ∈ sizeEq (μ.size + ν.size),
        (normK μ * normK ν / normK κ * d μ ν κ) • haimanPi (toSymK P (fixedClassK κ)) := by
  simp only [FKProofs.toSymK_fixedClassK, ← map_mul, smul_mul_smul_comm,
    macJ_mul_eq_sum_shiftedLR_top hP hJs hd, Finset.smul_sum, map_sum, smul_smul, map_smul]
  apply Finset.sum_congr rfl
  intro κ _
  congr 1
  field_simp [FKProofs.normK_ne_zero]

/-- Mapping the coefficient field of a symmetric function maps a scalar
multiplier by the same field embedding. -/
private theorem map_scalar_symFun (φ : QQt →+* ℂ) (a : QQt) (f : SymFun QQt) :
    MvPolynomial.map φ (a • f) = φ a • MvPolynomial.map φ f := by
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]

/-- Haiman (2001), §3.9, (55)–(56) and Theorem 2 in the coordinates of
Appendix C. At `(q⁻¹,t)` the Frobenius series of each scheme-theoretic
monomial fibre is the modified Macdonald function. -/
def MonomialFibreMacdonaldCharacter (φ : QQt →+* ℂ) (Pinv : YoungDiagram → SymFun QQt) : Prop :=
  ∀ κ : YoungDiagram, fibreFrobenius κ (dualPlaneParameter φ)⁻¹ (Fin κ.size) =
    MvPolynomial.map φ (haimanModifiedK Pinv κ)

/-- The fixed dual complex computes the dual tangent-cone restriction at
the generic complex plane parameter. The equality concerns every
matching-size triple, including the degree-zero diagonal used to determine
the output functional. -/
def MonomialKernelEulerRestriction (φ : QQt →+* ℂ) : Prop :=
  ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size →
    fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam)

/-- The empty-input case of Haiman's fibre identity holds unconditionally
for any monic Macdonald family at the inverse parameters. Its Frobenius
series and the normalized fixed-class image are both the unit. -/
theorem monomialFibreMacdonaldCharacter_empty (φ : QQt →+* ℂ)
    {Pinv : YoungDiagram → SymFun QQt} (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv) :
    fibreFrobenius ⊥ (dualPlaneParameter φ)⁻¹ (Fin (⊥ : YoungDiagram).size) =
      MvPolynomial.map φ (haimanModifiedK Pinv ⊥) := by
  obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
  let : IsEmpty (Fin (⊥ : YoungDiagram).size) := by simpa [YoungDiagram.size] using (inferInstance : IsEmpty (Fin 0))
  rw [fibreFrobenius_empty, ← haimanPi_toSymK_fixedClassK hP hPinv,
    toSymK_fixedClassK_empty hP, map_one, map_one]

/-- Haiman's fibre-character identity in degree one. For a single label,
the invariant trace gives the coefficient of `p₁`, and Macdonald's
integral-form normalization gives the same power sum. -/
theorem monomialFibreMacdonaldCharacter_one (φ : QQt →+* ℂ)
    {Pinv : YoungDiagram → SymFun QQt} (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv)
    {κ : YoungDiagram} (hk : κ.size = 1) :
    fibreFrobenius κ (dualPlaneParameter φ)⁻¹ (Fin κ.size) =
      MvPolynomial.map φ (haimanModifiedK Pinv κ) := by
  rw [fibreFrobenius_of_size_one hk, haimanModifiedK_of_size_one hPinv hk, map_X]

/-- In total degree zero, the fixed complex's Euler trace equals the actual
dual restriction. Its empty Frobenius factors and output functional give
one, agreeing with the geometric diagonal. -/
theorem monomialKernelEulerRestriction_empty (φ : QQt →+* ℂ) :
    fixedUnionEulerValue ⊥ ⊥ ⊥ (dualPlaneParameter φ) = φ (corrRestrK ⊥ ⊥ ⊥) := by
  let : IsEmpty (Fin (⊥ : YoungDiagram).size) := by simpa [YoungDiagram.size] using (inferInstance : IsEmpty (Fin 0))
  rw [fixedUnionEulerValue_eq_outputFunctional, fibreFrobenius_empty, one_mul,
    outputFibreFunctional_empty_one, corrRestrK_empty_left]
  simp [YoungDiagram.size, eulerK]

/-- In total degree one the Euler trace of the fixed dual complex equals
the dual tangent-cone restriction. Exactly one input is empty. The two
Koszul factors on the other input give `(1-q)(1-t⁻¹)`, which is the
geometric one-box Euler class with the diagonal twist `q/t`. -/
theorem monomialKernelEulerRestriction_one (φ : QQt →+* ℂ)
    {μ ν lam : YoungDiagram} (hl : lam.size = 1) (hs : lam.size = μ.size + ν.size) :
    fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  let z := dualPlaneParameter φ
  have hempty : fibreFrobenius ⊥ z⁻¹ (Fin (⊥ : YoungDiagram).size) = 1 := by
    let : IsEmpty (Fin (⊥ : YoungDiagram).size) := by
      simpa [YoungDiagram.size] using (inferInstance : IsEmpty (Fin 0))
    exact fibreFrobenius_empty _ _
  have hunit : (1 - (z 0 : ℂ)) * (1 - (z 1 : ℂ)) =
      φ ((macQ / macT)^lam.size * eulerK lam) := by
    rw [eulerK_of_size_one hl, hl, pow_one]
    change (1 - φ macQ) * (1 - (φ macT)⁻¹) = _
    rw [← map_inv₀, ← map_one φ, ← map_sub, ← map_sub, ← map_mul]
    congr 1
    field_simp [macQ_ne_zero, macT_ne_zero]
    ring
  have heq {κ : YoungDiagram} (hk : κ.size = 1) : κ = lam :=
    (eq_oneBox_of_size_one hk).trans (eq_oneBox_of_size_one hl).symm
  rw [fixedUnionEulerValue_eq_outputFunctional]
  change outputFibreFunctional lam z (fibreFrobenius μ z⁻¹ _ * fibreFrobenius ν z⁻¹ _) = _
  by_cases hμ : μ.size = 0
  · obtain rfl : ν = lam := heq (by omega)
    obtain rfl : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hμ)
    rw [hempty, one_mul, fibreFrobenius_of_size_one hl, outputFibreFunctional_oneBox_powerSum hl,
      corrRestrK_empty_left, hunit]
  · obtain rfl : μ = lam := heq (by omega)
    obtain rfl : ν = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp (by omega : ν.size = 0))
    rw [hempty, mul_one, fibreFrobenius_of_size_one hl, outputFibreFunctional_oneBox_powerSum hl,
      corrRestrK_empty_right, hunit]

/-- The empty partition can be removed from Haiman's fibre-character
obligation. The Frobenius normalization already proves it over any
generic complex specialization. -/
theorem monomialFibreMacdonaldCharacter_iff_nonempty (φ : QQt →+* ℂ)
    {Pinv : YoungDiagram → SymFun QQt} (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv) :
    MonomialFibreMacdonaldCharacter φ Pinv ↔ ∀ κ : YoungDiagram, κ ≠ ⊥ →
      fibreFrobenius κ (dualPlaneParameter φ)⁻¹ (Fin κ.size) =
        MvPolynomial.map φ (haimanModifiedK Pinv κ) := by
  refine ⟨fun h κ _ => h κ, fun h κ => ?_⟩
  by_cases he : κ = ⊥
  · exact he ▸ monomialFibreMacdonaldCharacter_empty φ hPinv
  · exact h κ he

/-- Only diagrams of size at least two require a further fibre-character
identification. The empty and one-box fibres are determined by the
trivial-character average and the corresponding Macdonald normalizations. -/
theorem monomialFibreMacdonaldCharacter_iff_size_ge_two (φ : QQt →+* ℂ)
    {Pinv : YoungDiagram → SymFun QQt} (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv) :
    MonomialFibreMacdonaldCharacter φ Pinv ↔ ∀ κ : YoungDiagram, 2 ≤ κ.size →
      fibreFrobenius κ (dualPlaneParameter φ)⁻¹ (Fin κ.size) =
        MvPolynomial.map φ (haimanModifiedK Pinv κ) := by
  refine ⟨fun h κ _ => h κ, fun h => (monomialFibreMacdonaldCharacter_iff_nonempty φ hPinv).mpr ?_⟩
  intro κ hκ
  have hpos : κ.size ≠ 0 := fun he => hκ (YoungDiagram.ext (Finset.card_eq_zero.mp he))
  by_cases hs : 2 ≤ κ.size
  · exact h κ hs
  · exact monomialFibreMacdonaldCharacter_one φ hPinv (by omega)

/-- It suffices to compare the geometric and complex Euler restrictions in
positive total degree. A matching triple of degree zero has three empty
partitions and was computed directly. -/
theorem monomialKernelEulerRestriction_iff_positive (φ : QQt →+* ℂ) :
    MonomialKernelEulerRestriction φ ↔ ∀ μ ν lam : YoungDiagram, 0 < lam.size →
      lam.size = μ.size + ν.size →
      fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  refine ⟨fun h μ ν lam _ hs => h μ ν lam hs, fun h μ ν lam hs => ?_⟩
  by_cases hpos : 0 < lam.size
  · exact h μ ν lam hpos hs
  · have hempty (κ : YoungDiagram) (hk : κ.size = 0) : κ = ⊥ :=
      YoungDiagram.ext (Finset.card_eq_zero.mp hk)
    obtain rfl := hempty μ (by omega)
    obtain rfl := hempty ν (by omega)
    obtain rfl := hempty lam (by omega)
    exact monomialKernelEulerRestriction_empty φ

/-- For the geometric Euler-restriction comparison it suffices to treat
total degrees at least two. Degrees zero and one follow directly from
the diagonal geometry and the Koszul traces of the corresponding fibres. -/
theorem monomialKernelEulerRestriction_iff_size_ge_two (φ : QQt →+* ℂ) :
    MonomialKernelEulerRestriction φ ↔ ∀ μ ν lam : YoungDiagram, 2 ≤ lam.size →
      lam.size = μ.size + ν.size →
      fixedUnionEulerValue μ ν lam (dualPlaneParameter φ) = φ (corrRestrK μ ν lam) := by
  refine ⟨fun h μ ν lam _ hs => h μ ν lam hs,
    fun h => (monomialKernelEulerRestriction_iff_positive φ).mpr ?_⟩
  intro μ ν lam hpos hs
  by_cases htwo : 2 ≤ lam.size
  · exact h μ ν lam htwo hs
  · exact monomialKernelEulerRestriction_one φ (by omega) hs

/-- Statement F_K follows from two identifications at a generic complex
plane parameter. The first identifies the ordered-fibre Frobenius series
with Haiman's modified Macdonald function. The second identifies the Euler
trace of the actual fixed dual complex with the dual tangent-cone restriction,
including the diagonal for an empty input. The diagonal determines the output
functional on the Macdonald basis, so no character calculation for a separate
triple of positive partitions is required. -/
theorem union_correspondence_k_product_of_fibre_character_and_euler_restriction
    (φ : QQt →+* ℂ) {P Pinv : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hPinv : IsMacdonaldP macQ⁻¹ macT⁻¹ Pinv)
    (hFibre : MonomialFibreMacdonaldCharacter φ Pinv) (hRestr : MonomialKernelEulerRestriction φ) :
    union_correspondence_k_product_eq_macdonald_j_product := by
  classical
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  apply (union_correspondence_k_product_iff_positive_nested_shiftedLR hJs hd).mpr
  intro μ ν lam _ _ hs _ _
  let z := dualPlaneParameter φ
  let L := outputFibreFunctional lam z
  let H (κ : YoungDiagram) := haimanPi (toSymK P (fixedClassK κ))
  have hF (κ : YoungDiagram) : fibreFrobenius κ z⁻¹ (Fin κ.size) = MvPolynomial.map φ (H κ) :=
    (hFibre κ).trans (congrArg (MvPolynomial.map φ) (haimanPi_toSymK_fixedClassK hP hPinv κ).symm)
  have hEmpty : fibreFrobenius ⊥ z⁻¹ (Fin (⊥ : YoungDiagram).size) = 1 := by
    rw [hF]
    simp [H, toSymK_fixedClassK_empty hP]
  have hDiag (κ : YoungDiagram) (hk : κ.size = lam.size) :
      L (MvPolynomial.map φ (H κ)) = φ (corrRestrK ⊥ κ lam) := by
    have he := hRestr ⊥ κ lam (by simpa [YoungDiagram.size] using hk.symm)
    rwa [fixedUnionEulerValue_eq_outputFunctional, hEmpty, one_mul, hF] at he
  have hprod := hRestr μ ν lam hs
  rw [fixedUnionEulerValue_eq_outputFunctional, hF, hF, ← map_mul] at hprod
  have hexp := haimanFixedClass_product hP hJs hd μ ν
  change H μ * H ν = ∑ κ ∈ sizeEq (μ.size + ν.size), _ • H κ at hexp
  rw [hexp, map_sum, map_sum] at hprod
  simp only [map_scalar_symFun, map_smul, smul_eq_mul] at hprod
  have hterm (κ : YoungDiagram) (hk : κ ∈ sizeEq (μ.size + ν.size)) :=
    hDiag κ ((mem_sizeEq.mp hk).trans hs.symm)
  rw [Finset.sum_eq_single lam] at hprod
  · rw [hDiag lam rfl, ← map_mul] at hprod
    have hraw := φ.injective hprod
    rw [corrRestrK_empty_left] at hraw
    rw [FKProofs.coefK, ← hraw, FKProofs.normK_eq_mul hs]
    have hq := macQ_ne_zero
    have ht := macT_ne_zero
    have hE := FKProofs.eulerK_ne_zero lam
    have hnμ := FKProofs.normK_ne_zero μ
    have hnν := FKProofs.normK_ne_zero ν
    rw [div_pow, div_pow]
    field_simp
  · intro κ hk hne
    rw [hterm κ hk, coefK_eq_zero_iff.mp ((coefK_empty_left κ lam).trans (if_neg hne.symm)),
      map_zero, mul_zero]
  · exact fun h => (h (mem_sizeEq.mpr hs)).elim

end
end UnionCorr
