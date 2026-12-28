import StanleyConj.UnionPluckerPairing
import StanleyConj.UnionChartDensity

/-!
# The trace of a permutation is a function on the chart

This is the third part of step 4 of the proof in `notes/grojnowski_union/grassmannian_section.md`.
The ordered algebra is finite and projective over the coordinate ring of the chart. Extend a
permutation of the labels by zero to a finite free module that contains the ordered algebra as a
summand. The trace of the extension is an element of the chart ring, and its value at a point is the
trace of the permutation over that point (`exists_relabel_trace`). The chart is reduced and its
points with distinct support are dense. So if the trace is the integer `n` at these points, it is
`n` over every local complex algebra (`trace_relabel_of_distinct`).
-/

open MvPolynomial
open scoped TensorProduct
namespace UnionCorr.Plucker
open Isospectral
noncomputable section

set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false

/-- Let `M` be a direct summand of a finite free `R`-module `F`, with inclusion `g` and projection
`f`, and let the base change `N` of `M` to `S` be finite and free. Let `u` be an endomorphism of `M`
that induces `v` on `N`. Then the trace of `v` is the image in `S` of the trace of the extension of
`u` to `F` by zero. -/
theorem trace_of_split_baseChange {R S M N F : Type} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] [Module.Free S N] [Module.Finite S N]
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (f : F →ₗ[R] M) (g : M →ₗ[R] F) (hfg : f.comp g = LinearMap.id)
    {j : M →ₗ[R] N} (hj : IsBaseChange S j)
    (u : M →ₗ[R] M) (v : N →ₗ[S] N) (hu : ∀ x, j (u x) = v (j x)) :
    LinearMap.trace S N v = algebraMap R S (LinearMap.trace R F (g.comp (u.comp f))) := by
  let E := hj.equiv
  let := Module.Free.of_equiv E.symm
  let := Module.Finite.equiv E.symm
  have t : E.conj (u.baseChange S) = v := by
    apply hj.algHom_ext
    intro x
    have he (m : M) : E (1 ⊗ₜ[R] m) = j m := (hj.equiv_tmul 1 m).trans (one_smul _ _)
    change E ((u.baseChange S) (E.symm (j x))) = v (j x)
    rw [← he x, E.symm_apply_apply, LinearMap.baseChange_tmul, he, he, hu]
  rw [← t, LinearMap.trace_conj', ← LinearMap.trace_baseChange,
    LinearMap.baseChange_comp, LinearMap.baseChange_comp,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc, ← LinearMap.baseChange_comp,
    hfg, LinearMap.baseChange_id, LinearMap.comp_id]

variable {lam : YoungDiagram} {ι : Type} [Fintype ι]

/-- For every permutation of the labels there is an element of the chart ring whose value at each
point over a local complex algebra is the trace of the permutation on the ordered algebra at that
point. -/
theorem exists_relabel_trace [Nonempty ι] (hc : Fintype.card ι = Fintype.card (Cell lam))
    (g : Equiv.Perm ι) :
    ∃ t : ChartRing lam, ∀ (S : Type) [CommRing S] [Algebra ℂ S] [IsLocalRing S]
      (p : ChartRing lam →ₐ[ℂ] S),
      LinearMap.trace S _ (orderedSpectrumFibreRelabel g p).toLinearMap = p t := by
  let R := ChartRing lam
  let u := AlgHom.id ℂ (ChartRing lam)
  let M := MvPolynomial (ι × Fin 2) R ⧸ orderedSpectrumFibreIdeal lam ι u
  have hc' : Fintype.card ι = lam.size := hc.trans (by simp [Cell, YoungDiagram.size])
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ _
  let : Module.Finite R M := orderedSpectrumFibre_finite (ι := ι) u
  let : Module.Flat R M := orderedSpectrumFibre_flat u hc'
  let := Module.finitePresentation_of_finite R M
  let : Module.Projective R M := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, f, k, _, _, hfk⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let U := (orderedSpectrumFibreRelabel g u).toLinearMap
  refine ⟨LinearMap.trace R _ (k.comp (U.comp f)), ?_⟩
  intro S _ _ _ p
  let : Algebra R S := p.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq' p.comp_algebraMap.symm
  let N := MvPolynomial (ι × Fin 2) S ⧸ orderedSpectrumFibreIdeal lam ι p
  let : Module.Finite S N := orderedSpectrumFibre_finite (ι := ι) p
  let : Module.Flat S N := orderedSpectrumFibre_flat p hc'
  let : Module.Free S N := Module.free_of_flat_of_isLocalRing
  let hj := isBaseChange_polynomialQuotientSpecialize (R := R) (S := S)
    (map_orderedSpectrumFibreIdeal (ι := ι) u p)
  refine trace_of_split_baseChange (N := N) (M := M) f k hfk hj U (orderedSpectrumFibreRelabel g p).toLinearMap ?_
  intro x
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _) (map_rename (algebraMap R S) (Prod.map g id) w)

/-- If a permutation of the labels has trace `n` at every complex chart point with distinct support,
then it has trace `n` over every local complex algebra, including algebras with nilpotent elements.
-/
theorem trace_relabel_of_distinct [Nonempty ι] (hc : Fintype.card ι = Fintype.card (Cell lam))
    (g : Equiv.Perm ι) (n : ℕ)
    (ht : ∀ (p : ChartRing lam →ₐ[ℂ] ℂ) (P : Cell lam → Fin 2 → ℂ),
      Function.Injective P → HasOrderedSpectrum (chartFamilyEquiv lam p).1 P →
      LinearMap.trace ℂ _ (orderedSpectrumFibreRelabel g p).toLinearMap = (n : ℂ))
    {S : Type} [CommRing S] [Algebra ℂ S] [IsLocalRing S] (p : ChartRing lam →ₐ[ℂ] S) :
    LinearMap.trace S _ (orderedSpectrumFibreRelabel g p).toLinearMap = (n : S) := by
  obtain ⟨t, h⟩ := exists_relabel_trace hc g
  let := chartRing_isReduced lam
  have he : t - n = 0 := by
    apply IsNilpotent.eq_zero
    rw [← mem_nilradical, nilradical, mem_radical_iff_forall_complex_points]
    intro q _
    apply chartDistinctPointsDense lam
    intro r P hi hs
    rw [map_sub, map_natCast, ← h ℂ r, ht r P hi hs, sub_self]
  rw [h S p, sub_eq_zero.mp he, map_natCast]

end
end UnionCorr.Plucker
