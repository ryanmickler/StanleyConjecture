import StanleyConj.UnionGorensteinCM
import StanleyConj.UnionProcesiFreeOpen
import StanleyConj.UnionKernelHomologyBaseChange

/-!
# The ordered resolution at every prime of the triple chart

An arbitrary prime need not lie in a chosen free neighbourhood of the
monomial point. We choose the neighbourhood at the prime itself, then use
the affine quotient identification and base change to its local ring.
-/

open CategoryTheory MvPolynomial IsLocalRing
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "Y" => Cell μ ⊕ Cell ν
variable (q : Ideal (TripleChartRing μ ν lam)) [q.IsPrime] (e : Cell lam ≃ Cell μ ⊕ Cell ν) (i : Cell μ) (j : Cell ν)
local notation "R" => Localization.AtPrime q
local notation "g" => IsScalarTower.toAlgHom ℂ A R
local notation "p" => AlgHom.comp g (tripleChartOutput μ ν lam)
local notation "p₁" => AlgHom.comp g (tripleChartFirst μ ν lam)
local notation "p₂" => AlgHom.comp g (tripleChartSecond μ ν lam)
local notation "L" => orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) p p₁ p₂
local notation "J" => Ideal.map (AlgHom.toRingHom (AlgHom.comp g π)) (unionIdeal μ ν lam)
local notation "c" => (2 * (Fintype.card (Cell μ) + Fintype.card (Cell ν)))

include e in
/-- The last term of the resolution is in degree twice the output length. -/
theorem unionResolution_length : c = 2 * lam.size := by
  rw [← Fintype.card_sum, ← Fintype.card_congr e]
  simp [Cell, YoungDiagram.size]

/-- At a prime on the union, the localized union ideal is proper. -/
theorem localUnionIdeal_le_maximalIdeal
    (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q) : J ≤ maximalIdeal R := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  have h : π x ∈ q := hq (Ideal.mem_map_of_mem _ hx)
  change algebraMap A R (π x) ∈ maximalIdeal R
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R q _).mpr h

/-- The triple chart acts on itself by ring multiplication. This fixes
the scalar action used for modules over the localization. -/
local instance unionChartSelfAction : DistribMulAction A A :=
  (inferInstance : Module A A).toDistribMulAction

/-- An identification of zeroth homology with the affine quotient.
Keeping the three chart maps and the ideal explicit allows simultaneous
base change without transporting individual elements of the quotient. -/
private def HasAffineUnionH0 {T : Type} [CommRing T] [Algebra ℂ T]
    (a : ChartRing lam →ₐ[ℂ] T) (a₁ : ChartRing μ →ₐ[ℂ] T) (a₂ : ChartRing ν →ₐ[ℂ] T)
    (D : Ideal T) : Prop :=
  Nonempty ((T ⧸ D) ≃ₗ[T]
    (orderedFibreDualKoszulComplex (ι := Cell μ) (κ := Cell ν) a a₁ a₂).homology 0)

include e i j

/-- Both ordered algebras are free at every prime. This uses the existing
flatness input on the three universal charts. -/
theorem unionAtPrime_ordered_free :
    Module.Free R (MvPolynomial (Y × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam Y p) ∧
    Module.Free R (MvPolynomial (Y × Fin 2) R ⧸
      orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂) := by
  let : Nonempty (Cell μ) := ⟨i⟩
  let : Nonempty (Cell ν) := ⟨j⟩
  let := regular_tripleChart μ ν lam
  let : IsNoetherianRing R := IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  let := orderedSpectrumFibre_finite (ι := Y) p
  let := orderedSpectrumFibreProduct_finite (ι := Cell μ) (κ := Cell ν) p₁ p₂
  let := orderedSpectrumFibre_flat (ι := Y) p
    ((Fintype.card_congr e).symm.trans (by simp [Cell, YoungDiagram.size]))
  let := orderedSpectrumFibreProduct_flat (ι := Cell μ) (κ := Cell ν) p₁ p₂
    (by simp [Cell, YoungDiagram.size]) (by simp [Cell, YoungDiagram.size])
  exact ⟨Module.free_of_flat_of_isLocalRing, Module.free_of_flat_of_isLocalRing⟩

/-- If the base change sends every element outside `q` to a unit, the
specialized complex has the pulled-back union quotient as its zeroth
homology. Choose a free open containing `q` and apply the unnormalized
trace presentation there. -/
private theorem unionOnFreeOpen_homologyZero {T : Type} [CommRing T] [Algebra ℂ T]
    (a : TripleChartRing μ ν lam →ₐ[ℂ] T)
    (ha : ∀ f ∉ q, IsUnit (a f)) :
    HasAffineUnionH0 (a.comp (tripleChartOutput μ ν lam)) (a.comp (tripleChartFirst μ ν lam))
      (a.comp (tripleChartSecond μ ν lam)) ((unionIdeal μ ν lam).map (a.comp π).toRingHom) := by
  obtain ⟨f,hf,ho,hi⟩ := exists_ordered_free_open q e i j
  let S := Localization.Away f
  let u := IsScalarTower.toAlgHom ℂ A S
  let := tripleChartRing_finiteType μ ν lam
  let : Algebra.FinitePresentation A S := IsLocalization.Away.finitePresentation f
  let : Algebra.FiniteType ℂ S := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let := regular_tripleChart_localization (S := S) (.powers f)
  have hu : IsUnit (a f) := ha f hf
  let v : S →ₐ[ℂ] T := IsLocalization.Away.liftAlgHom f (f := a) hu
  let := v.toRingHom.toAlgebra
  let : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq' v.comp_algebraMap.symm
  let z := IsScalarTower.toAlgHom ℂ S T
  have hz : z.comp u = a := AlgHom.ext fun a => IsLocalization.Away.lift_eq f (S := S) hu a
  let D := (unionIdeal μ ν lam).map (u.comp π).toRingHom
  have hD : D.map (algebraMap S T) = (unionIdeal μ ν lam).map (a.comp π).toRingHom := by
    unfold D
    rw [Ideal.map_map]
    change (unionIdeal μ ν lam).map (z.comp (u.comp π)).toRingHom = _
    rw [← AlgHom.comp_assoc, hz]
  let F := unionQuotientEquivOrderedDualH0 (S := S) f e i j
  let G := orderedDualH0BaseChange (ι := Cell μ) (κ := Cell ν) (S := T)
    (u.comp (tripleChartOutput μ ν lam)) (u.comp (tripleChartFirst μ ν lam))
    (u.comp (tripleChartSecond μ ν lam))
  let E := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T D).toLinearEquiv.trans
    ((F.baseChange S T _ _).trans G)
  have aux : HasAffineUnionH0 (z.comp (u.comp (tripleChartOutput μ ν lam)))
      (z.comp (u.comp (tripleChartFirst μ ν lam))) (z.comp (u.comp (tripleChartSecond μ ν lam)))
      (D.map (algebraMap S T)) := ⟨E⟩
  simpa only [← AlgHom.comp_assoc, hz, hD] using aux

/-- The scheme-theoretic union quotient is zeroth homology over this
local ring. The free open is chosen to contain the specified prime. -/
theorem unionAtPrime_homologyZero :
    Nonempty ((R ⧸ J) ≃ₗ[R] (L).homology 0) :=
  unionOnFreeOpen_homologyZero q e i j g
    (fun f hf => (IsLocalization.AtPrime.isUnit_to_map_iff R q f).mpr hf)

/-- At every prime there exists a projective resolution of the localized
union quotient whose underlying chain complex is the ordered dual complex. -/
theorem unionAtPrime_resolution :
    ∃ P : ProjectiveResolution (ModuleCat.of R (R ⧸ J)), P.complex = L := by
  let := (unionAtPrime_ordered_free q e i j).1
  let := (unionAtPrime_ordered_free q e i j).2
  let := regular_tripleChart_localization (S := R) q.primeCompl
  let t := (unionAtPrime_homologyZero q e i j).some
  refine ⟨projectiveResolutionOfHomologyZero L t.symm.toModuleIso ?_ ?_, rfl⟩
  · intro n
    let : Module.Projective R ((L).X n) :=
      (orderedDualKoszulTerm_finite_projective (ι := Cell μ) (κ := Cell ν) p p₁ p₂ n).2
    infer_instance
  · apply localizedTripleKernel_exact_of_regular (S := R) q.primeCompl
    rw [← Fintype.card_sum, ← Fintype.card_congr e]
    simp [Cell, YoungDiagram.size]

/-- Every localized union quotient is Cohen–Macaulay of codimension
twice the output length at a prime on the correspondence. No pairing
input is required. -/
theorem unionAtPrime_cm (hq : (unionIdeal μ ν lam).map (π).toRingHom ≤ q) :
    let _ : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
      (lt_of_le_of_lt (localUnionIdeal_le_maximalIdeal q hq) (maximalIdeal.isMaximal R).lt_top).ne
    let _ : IsLocalHom (Ideal.Quotient.mk J) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    let _ : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
    Module.IsMaximalCohenMacaulay (R ⧸ J) (R ⧸ J) ∧
      ringKrullDim (R ⧸ J) + ↑(2 * lam.size) = ringKrullDim R := by
  intro _ _ _
  let := regular_tripleChart μ ν lam
  obtain ⟨ho,hi⟩ := unionAtPrime_ordered_free q e i j
  rw [← unionResolution_length e]
  obtain ⟨P,hP⟩ := unionAtPrime_resolution q e i j
  apply quotient_cm_of_resolution J P
  · rw [hP]
    intro n
    exact (orderedDualKoszulTerm_finite_projective (ι := Cell μ) (κ := Cell ν) p p₁ p₂ n).1
  · rw [hP]
    exact isZero_orderedDualKoszulTerm_above_dimension (ι := Cell μ) (κ := Cell ν) p p₁ p₂
  · intro x hx
    rw [(unionAtPrime_homologyZero q e i j).some.support_eq] at hx
    rw [unionResolution_length e, ← IsLocalization.height_under q.primeCompl x.asIdeal]
    apply height_tripleChartCycleAddition_ge (PrimeSpectrum.comap (algebraMap A R) x)
    apply (Ideal.map_le_iff_le_comap (f := (g).toRingHom)).mp
    rw [map_tripleChartCycleAdditionIdeal]
    exact support_orderedDualKernel_subset_cycle p p₁ p₂ 0 hx

end
end UnionCorr.Isospectral
