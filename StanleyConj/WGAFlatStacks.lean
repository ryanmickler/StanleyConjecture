import StanleyConj.WGASmoothAtRegular
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Unramified.Basic
import StacksFrontier.RingTheory.Flat.LocalCriteria.FibreCriteria
import StacksFrontier.RingTheory.Smooth.Reduced
import StacksFrontier.RingTheory.Smooth.SmoothAt

/-!
# Commutative algebra for the window germ argument

The propositions in `WGAFlatDefs` use indexed families of parameters and
quotients by extended maximal ideals. Here we apply the proofs in
[Axiom Math Stacks](https://github.com/AxiomMath/Stacks/tree/012108f61d7f92a6ffc35ec3f263b6da5d438125/StacksFrontier/RingTheory)
to those presentations. The numbers refer to the Stacks Project,
*Commutative Algebra*, version ed88ff78, 14 July 2026.

* `WGARegularLocal` handles [00NP](https://stacks.math.columbia.edu/tag/00NP)
  and [00NQ](https://stacks.math.columbia.edu/tag/00NQ).
  `WGASmoothAtRegular` handles [00TS](https://stacks.math.columbia.edu/tag/00TS).
* [00MG](https://stacks.math.columbia.edu/tag/00MG) gives flatness of the quotient
  by the equations cutting out the window. For
  [00TF](https://stacks.math.columbia.edu/tag/00TF) we compare two presentations
  of a closed fibre, then apply the criterion for smoothness at a prime.
* [00KQ](https://stacks.math.columbia.edu/tag/00KQ) bounds the dimension in
  Lemma 4.1 of the window germ note. [033B](https://stacks.math.columbia.edu/tag/033B)
  gives reducedness in Lemma 4.2(ii).
-/

namespace UnionCorr.WGA

open IsLocalRing Stacks00NQProof TensorProduct

/-- Stacks Project, Lemma 10.106.3 (00NQ). A minimal system of
parameters in a regular local ring is regular, and the dimension drops
by the length of each initial segment. -/
theorem stacks_00nq_lem_regular_system_of_parameters_regular_sequence_holds :
    stacks_00nq_lem_regular_system_of_parameters_regular_sequence :=
  stacks00NQ_proved

/-- Stacks Project, Lemma 10.99.3 (00MG). Reduction modulo the extended
maximal ideal turns the cancellation hypothesis into weak regularity.
The parameters lie in the maximal ideal of `S`, so their images generate
a proper ideal. Apply the flatness conclusion to the full list. -/
theorem stacks_00mg_lem_flat_quotient_regular_sequence_holds :
    stacks_00mg_lem_flat_quotient_regular_sequence := by
  intro R S _ _ _ _ _ _ _ _ _ c f hf hcancel
  let I := (maximalIdeal R).map (algebraMap R S)
  let π := Ideal.Quotient.mk I
  have hreg : RingTheory.Sequence.IsRegular (S ⧸ I) ((List.ofFn f).map π) := by
    constructor
    · rw [List.map_ofFn, isWeaklyRegular_ofFn_iff]
      intro i y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Set.image_comp, ← Ideal.map_span, Function.comp_apply, ← map_mul]
      simpa only [π, Ideal.mem_quotient_iff_mem_sup, sup_comm, I] using hcancel i s
    · rw [Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_ofList, ofList_ofFn]
      intro h
      have hmem : π 1 ∈ (Ideal.span (Set.range f)).map π := by rw [← h]; trivial
      rw [Ideal.mem_quotient_iff_mem_sup] at hmem
      have hle : Ideal.span (Set.range f) ⊔ I ≤ maximalIdeal S := by
        refine sup_le (Ideal.span_le.mpr ?_) (IsLocalRing.map_maximalIdeal_le _)
        rintro _ ⟨i, rfl⟩
        exact hf i
      exact (Ideal.IsPrime.one_notMem (I := maximalIdeal S) inferInstance) (hle hmem)
  have h := (Module.Flat.isRegular_and_flat_quotient_ofList_take_of_isRegular_maximalIdeal
    (R := R) (fs := List.ofFn f) hreg).2 c
  rwa [List.take_of_length_le (by simp), ofList_ofFn] at h

/-- For a maximal ideal `p`, identify the closed fibre `S/pS` with
`κ(p) ⊗[R] S` as algebras over `R/p`. The quotient map from `S` then
corresponds to the inclusion into the right tensor factor. -/
private noncomputable def closedFibreEquiv {R : Type} [CommRing R] (S : Type) [CommRing S]
    [Algebra R S] (p : Ideal R) [p.IsMaximal] :
    (S ⧸ p.map (algebraMap R S)) ≃ₐ[R ⧸ p] p.Fiber S :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S p).trans
    (Algebra.TensorProduct.congr
      (AlgEquiv.ofBijective (Algebra.ofId (R ⧸ p) p.ResidueField)
        p.bijective_algebraMap_quotient_residueField)
      (AlgEquiv.refl : S ≃ₐ[R] S))

/-- Transport smoothness on a principal open of the quotient fibre to
smoothness at the corresponding prime of the tensor-product fibre.
Maximality of `p` ensures that `R/p → κ(p)` is an isomorphism. -/
private theorem smoothAt_closedFibre {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (p : Ideal R) [p.IsMaximal]
    (q : Ideal S) [q.IsPrime] (hle : p.map (algebraMap R S) ≤ q)
    (g : S ⧸ p.map (algebraMap R S))
    (hg : g ∉ q.map (Ideal.Quotient.mk (p.map (algebraMap R S))))
    (hs : Algebra.Smooth (R ⧸ p) (Localization.Away g)) :
    ∃ Q : Ideal (p.Fiber S), ∃ _ : Q.IsPrime, Algebra.IsSmoothAt p.ResidueField Q ∧
      Q.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] p.Fiber S) = q := by
  let I := p.map (algebraMap R S)
  let q' := q.map (Ideal.Quotient.mk I)
  have : q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hle)
  let e := closedFibreEquiv S p
  let Q := q'.comap e.symm
  refine ⟨Q, inferInstance, ?_, ?_⟩
  · have : Algebra.FinitePresentation (R ⧸ p) (S ⧸ I) :=
      Algebra.FinitePresentation.equiv
        (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S p).symm
    have : Algebra.IsSmoothAt (R ⧸ p) q' :=
      (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hs)
        (show (⟨q', inferInstance⟩ : PrimeSpectrum (S ⧸ I)) ∈ PrimeSpectrum.basicOpen g from hg)
    have : Algebra.FormallySmooth (R ⧸ p) (Localization.AtPrime Q) :=
      Algebra.FormallySmooth.of_equiv (Localization.localAlgEquiv Q q' e.symm rfl).symm
    have : Algebra.FormallyUnramified (R ⧸ p) p.ResidueField :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId (R ⧸ p) p.ResidueField)
        p.bijective_algebraMap_quotient_residueField.surjective
    exact Algebra.FormallySmooth.of_restrictScalars (R ⧸ p) p.ResidueField _
  · ext x
    change e.symm (1 ⊗ₜ[R] x) ∈ q' ↔ x ∈ q
    have he : e (Ideal.Quotient.mk I x) = 1 ⊗ₜ[R] x := by
      simp [e, closedFibreEquiv, I]
    rw [← he, e.symm_apply_apply, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr hle]

/-- Stacks Project, Lemma 10.137.16 (00TF), at a prime over a maximal
ideal. Global finite presentation supplies the principal open `D(1)`
in the hypothesis of the fibre criterion. -/
theorem stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre_holds :
    stacks_00tf_lem_smooth_at_prime_of_flat_and_smooth_fibre := by
  intro R S _ _ _ _ q hq hp hflat hf
  obtain ⟨g, hg, hs⟩ := hf
  obtain ⟨Q, hQ, hsQ, he⟩ := smoothAt_closedFibre (q.comap (algebraMap R S)) q
    Ideal.map_comap_le g hg hs
  exact Algebra.exists_notMem_smooth_of_isSmoothAt_fiber _ Q q he
    ⟨1, hq.one_notMem, Algebra.FinitePresentation.of_isLocalizationAway (1 : S)⟩

/-- Stacks Project, Proposition 10.60.9 (00KQ). Among ideals whose radical
is the maximal ideal, the least number of generators is the dimension.
The maximal ideal itself supplies an upper bound. -/
theorem stacks_00kq_prop_dim_le_generators_maximal_ideal_holds :
    stacks_00kq_prop_dim_le_generators_maximal_ideal := by
  intro R _ _ _ n x hx
  exact ringKrullDim_le_of_span_eq x hx

/-- Stacks Project, Lemma 10.163.7 (033B). A smooth algebra over a
reduced commutative ring is reduced. -/
theorem stacks_033b_lem_smooth_over_reduced_is_reduced_holds :
    stacks_033b_lem_smooth_over_reduced_is_reduced := by
  intro R S _ _ _ _ _
  exact Algebra.isReduced_of_smooth R S

end UnionCorr.WGA
