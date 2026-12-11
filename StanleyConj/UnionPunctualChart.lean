import StanleyConj.UnionSpectrumBaseChange
import StanleyConj.UnionCycleStrata
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Affine charts for the punctual factors in the cycle-addition locus

On a fixed monomial-basis chart we impose the spectrum consisting of the
origin with the prescribed multiplicity. The quotient represents the
punctual families on that chart over every complex algebra. Its reduction
will carry the dimension estimate of Briançon used in the proof of
[Haiman, Lemma 3.3.4](https://arxiv.org/pdf/math/0010246v2#page=11).
-/

open MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section

set_option maxSynthPendingDepth 5

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

/-- Maps from a quotient affine algebra are maps from the ambient algebra
that kill its defining ideal. The equivalence retains the actual map on
coordinates, so it applies to nonreduced test algebras. -/
private def quotientPointEquiv {A : Type*} [CommRing A] [Algebra ℂ A] (J : Ideal A) :
    ((A ⧸ J) →ₐ[ℂ] R) ≃ {p : A →ₐ[ℂ] R // J ≤ RingHom.ker p.toRingHom} where
  toFun f := ⟨f.comp (Ideal.Quotient.mkₐ ℂ J), fun x hx => by
    change f (Ideal.Quotient.mk J x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]⟩
  invFun p := Ideal.Quotient.liftₐ J p.val fun _ hx => p.property hx
  left_inv f := by
    apply Ideal.Quotient.algHom_ext
    exact Ideal.Quotient.liftₐ_comp ..
  right_inv _ := Subtype.ext (Ideal.Quotient.liftₐ_comp ..)

/-- The equations of the origin fibre on a monomial-basis chart of shape
`μ`. There are `μ.size` labels and each evaluates a plane polynomial at the
origin. We impose the characteristic-polynomial equations before reduction. -/
def punctualChartIdeal (μ : YoungDiagram) : Ideal (ChartRing μ) :=
  let z := chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))
  spectrumIdeal z.val z.property (fun _ : Fin μ.size => 0)

/-- The coordinate algebra classifying origin-supported ordered spectra on
the chart of shape `μ`. The ring retains the full punctual fibre equations. -/
abbrev PunctualChartRing (μ : YoungDiagram) := ChartRing μ ⧸ punctualChartIdeal μ

/-- A map from a monomial-basis chart kills the punctual equations exactly
when the classified family has the origin as its prescribed spectrum.
This test holds over every complex algebra. -/
theorem punctualChartIdeal_le_ker_iff (μ : YoungDiagram) (p : ChartRing μ →ₐ[ℂ] R) :
    punctualChartIdeal μ ≤ RingHom.ker p.toRingHom ↔
      HasOrderedSpectrum (chartFamilyEquiv μ p).val (fun _ : Fin μ.size => 0) := by
  let z := chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))
  have h := spectrumIdeal_le_ker_iff_baseChange p z.property (fun _ : Fin μ.size => 0)
  have hP : (fun _ : Fin μ.size => p.toRingHom ∘ (0 : Fin 2 → ChartRing μ)) =
      (fun _ => (0 : Fin 2 → R)) := by funext i j; exact map_zero _
  rw [hP] at h
  exact h

/-- Maps from the punctual chart ring classify precisely the punctual
families at the origin for which the monomials of `μ` are a basis. This
identifies each open chart of a punctual factor in the stratum product. -/
def punctualChartFamilyEquiv (μ : YoungDiagram) :
    (PunctualChartRing μ →ₐ[ℂ] R) ≃
      {I : punctualSpectrumFamilies (0 : Fin 2 → R) μ.size // MonomialBasisOf μ I.val} := by
  refine (quotientPointEquiv (punctualChartIdeal μ)).trans ?_
  let e := chartFamilyEquiv (R := R) μ
  exact
    { toFun := fun p => ⟨⟨(e p.val).val, (punctualChartIdeal_le_ker_iff μ p.val).mp p.property⟩,
          (e p.val).property⟩
      invFun := fun I => ⟨e.symm ⟨I.val.val, I.property⟩,
        (punctualChartIdeal_le_ker_iff μ _).mpr (by
          change HasOrderedSpectrum (e (e.symm _)).val _
          rw [e.apply_symm_apply]
          exact I.val.property)⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun I => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun J : {J // MonomialBasisOf μ J} => J.val)
          (e.apply_symm_apply ⟨I.val.val, I.property⟩) }

/-- Specializing a point of the punctual chart extends the ideal of its
family. This naturality identifies the representing correspondence on
algebra maps, including maps to infinitesimal thickenings. -/
theorem punctualChartFamilyEquiv_comp (μ : YoungDiagram)
    (p : PunctualChartRing μ →ₐ[ℂ] R) (f : R →ₐ[ℂ] S) :
    (punctualChartFamilyEquiv μ (f.comp p)).val.val =
      Ideal.map (MvPolynomial.map f.toRingHom) (punctualChartFamilyEquiv μ p).val.val :=
  chartFamilyEquiv_comp f (p.comp (Ideal.Quotient.mkₐ ℂ (punctualChartIdeal μ)))

/-- Every punctual family over a complex extension field lies on a
punctual monomial-basis chart of its own length. Thus the chart rings cover
the field-valued points of the punctual factors in the cycle strata. -/
theorem exists_punctualChartPoint {F : Type*} [Field F] [Algebra ℂ F]
    {d : ℕ} (I : punctualSpectrumFamilies (0 : Fin 2 → F) d) :
    ∃ (μ : YoungDiagram) (p : PunctualChartRing μ →ₐ[ℂ] F),
      μ.size = d ∧ (punctualChartFamilyEquiv μ p).val.val = I.val := by
  let := I.property.finite
  obtain ⟨μ, b⟩ := exists_monomialBasisOf I.val
  have ht := (Module.finrank_eq_card_basis b.basis).symm.trans I.property.finrank_eq
  have hsize : μ.size = d := by simpa only [YoungDiagram.size, Fintype.card_coe, Fintype.card_fin] using ht
  let J : punctualSpectrumFamilies (0 : Fin 2 → F) μ.size := ⟨I.val, hsize ▸ I.property⟩
  let e := punctualChartFamilyEquiv (R := F) μ
  refine ⟨μ, e.symm ⟨J, b⟩, hsize, ?_⟩
  change (e (e.symm ⟨J,b⟩)).val.val = _
  rw [e.apply_symm_apply]

/-- The scheme-theoretic fibre over the zero cycle of the Hilbert–Chow
morphism on the reduced monomial-basis chart. All multisymmetric functions
of the ordered points specialize to their values at the origin. See
[Haiman, Proposition 3.2.3](https://arxiv.org/pdf/math/0010246v2#page=9). -/
def originChowFibreIdeal (μ : YoungDiagram) : Ideal (ReducedChartRing μ) :=
  let q := Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (ChartRing μ)).radical
  chowFibreIdeal (R := ReducedChartRing μ) (chartHomEquiv μ q).property (fun _ => 0)

/-- Over the reduced Hilbert chart the radical of the punctual equations
equals the radical of the Hilbert–Chow origin-fibre ideal. The two label
sets have the same cardinality, so their traces at the origin agree. -/
theorem map_punctualChartIdeal_radical (μ : YoungDiagram) :
    ((punctualChartIdeal μ).map (Ideal.Quotient.mk (⊥ : Ideal (ChartRing μ)).radical)).radical =
      (Ideal.radical (R := ReducedChartRing μ) (originChowFibreIdeal μ)) := by
  let q := Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (ChartRing μ)).radical
  let z := chartHomEquiv μ (AlgHom.id ℂ (ChartRing μ))
  change ((spectrumIdeal z.val z.property (fun _ : Fin μ.size => 0)).map q.toRingHom).radical = _
  rw [map_spectrumIdeal_of_algHom (K := ℂ) (R := ChartRing μ) (S := ReducedChartRing μ) q z.property (fun _ : Fin μ.size => 0),
    spectrumIdeal_radical_eq_traceIdeal_radical (K := ℂ) (R := ReducedChartRing μ),
    originChowFibreIdeal, chowFibreIdeal_eq_traceIdeal]
  congr 1
  unfold traceIdeal
  have hc : (Finset.univ : Finset (Fin μ.size)).card = μ.cells.card := Fintype.card_fin _
  have hc' : (Finset.univ : Finset (Cell μ)).card = μ.cells.card := Fintype.card_coe _
  simp only [Function.comp_def, Pi.zero_apply, map_zero, Finset.sum_const, hc, hc']
  rfl

/-- The reduced punctual spectrum chart and the reduced origin fibre of the
Hilbert–Chow morphism have canonically isomorphic coordinate rings. Passing
to the reduced base chart preserves this reduction because its kernel
consists of nilpotents. -/
def reducedPunctualChartChowEquiv (μ : YoungDiagram) :
    (ChartRing μ ⧸ (punctualChartIdeal μ).radical) ≃+*
      (ReducedChartRing μ ⧸ (Ideal.radical (R := ReducedChartRing μ) (originChowFibreIdeal μ))) := by
  let q := Ideal.Quotient.mk (⊥ : Ideal (ChartRing μ)).radical
  let J := (Ideal.radical (R := ReducedChartRing μ) (originChowFibreIdeal μ))
  have h : Ideal.comap q J = (punctualChartIdeal μ).radical := by
    dsimp only [J]
    rw [← map_punctualChartIdeal_radical μ, Ideal.comap_radical,
      Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact le_antisymm (Ideal.radical_le_radical_iff.mpr
      (sup_le Ideal.le_radical (Ideal.radical_mono bot_le))) (Ideal.radical_mono le_sup_left)
  exact RingEquiv.ofBijective (Ideal.quotientMap J q h.ge)
    ⟨Ideal.quotientMap_injective' h.le, Ideal.quotientMap_surjective Ideal.Quotient.mk_surjective⟩

/-- The Krull dimension of the full punctual chart ring is the dimension
of the reduced Hilbert–Chow origin fibre on the same monomial chart.
This transfers the geometric input in
[Briançon, Corollaire V.3.3](https://doi.org/10.1007/BF01390164)
to the affine factors in the collision-stratum argument. -/
theorem ringKrullDim_punctualChart_eq_chow (μ : YoungDiagram) :
    ringKrullDim (PunctualChartRing μ) =
      ringKrullDim (ReducedChartRing μ ⧸ (Ideal.radical (R := ReducedChartRing μ) (originChowFibreIdeal μ))) := by
  refine Eq.trans ?_ (ringKrullDim_eq_of_ringEquiv (reducedPunctualChartChowEquiv μ))
  simp only [PunctualChartRing, ringKrullDim_quotient]
  exact congrArg (fun Z : Set (PrimeSpectrum (ChartRing μ)) => Order.krullDim Z)
    (PrimeSpectrum.zeroLocus_radical (punctualChartIdeal μ)).symm

/-- In lengths zero and one, every nonempty punctual chart has coordinate
algebra equal to the ground field. The empty family and the origin section
are each unique over any test algebra. Applying uniqueness to the universal
point and a constant point gives the claim even before taking radicals. -/
def punctualChartSmallEquiv (μ : YoungDiagram) (hd : μ.size ≤ 1) [Nontrivial (PunctualChartRing μ)] :
    ℂ ≃ₐ[ℂ] PunctualChartRing μ := by
  let A := PunctualChartRing μ
  let e := punctualChartFamilyEquiv (R := A) μ
  have unique (p q : A →ₐ[ℂ] A) : p = q := by
    apply e.injective
    apply Subtype.ext
    apply Subtype.ext
    let U := (e p).val
    let V := (e q).val
    change U.val = V.val
    have eqIdeal {d : ℕ} (hd' : d ≤ 1) {L M : Ideal (MvPolynomial (Fin 2) A)}
        (hL : HasOrderedSpectrum L (fun _ : Fin d => (0 : Fin 2 → A)))
        (hM : HasOrderedSpectrum M (fun _ : Fin d => (0 : Fin 2 → A))) : L = M := by
      rcases Nat.lt_or_eq_of_le hd' with hz | ho
      · have he : d = 0 := by omega
        subst d
        exact ((hasOrderedSpectrum_empty_iff _ _).mp hL).trans ((hasOrderedSpectrum_empty_iff _ _).mp hM).symm
      · subst d
        exact ((hasOrderedSpectrum_one_iff _ _).mp hL).trans ((hasOrderedSpectrum_one_iff _ _).mp hM).symm
    exact eqIdeal hd U.property V.property
  let m := (Ideal.exists_maximal A).choose
  let : m.IsMaximal := (Ideal.exists_maximal A).choose_spec
  let p := (closedPointResidueEquiv ℂ m).toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  let g := Algebra.ofId ℂ A
  exact AlgEquiv.ofAlgHom g p (unique _ _) (Subsingleton.elim _ _)

/-- The punctual dimension bound in lengths zero and one holds
unconditionally. An empty chart has dimension bottom, and a nonempty
chart is the spectrum of the complex numbers. -/
theorem ringKrullDim_punctualChart_le_zero (μ : YoungDiagram) (hd : μ.size ≤ 1) :
    ringKrullDim (PunctualChartRing μ) ≤ 0 := by
  rcases subsingleton_or_nontrivial (PunctualChartRing μ) with h | h
  · rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · rw [← ringKrullDim_eq_of_ringEquiv (punctualChartSmallEquiv μ hd).toRingEquiv,
      ringKrullDim_eq_zero_of_field]

end
end UnionCorr.Isospectral
