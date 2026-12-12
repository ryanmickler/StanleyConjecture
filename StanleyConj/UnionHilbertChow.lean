import StanleyConj.UnionIsospectralCycle
import StanleyConj.UnionMultisymmetric
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Trace.Basic

/-!
# The Hilbert–Chow map on a reduced monomial-basis chart

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, equation (16) and Proposition 3.2.3 (pp. 8–9), describes the
symmetric power as the spectrum of the permutation invariants and the Chow morphism
on closed points by the support cycle with local lengths. On a reduced chart we
construct its pullback by evaluating multisymmetric power sums as multiplication traces.

Compare Vaccarino, *Symmetric products, linear representations and the commuting scheme*,
arXiv:math/0602660, Theorem 1 and Lemma 7, for the characteristic-polynomial construction
on the full commuting-matrix scheme. Here it suffices to prove the relations on the
reduced chart, using closed points and Hilbert's Nullstellensatz.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

/-- The coordinate ring of the symmetric power of the plane with labels `ι`. -/
abbrev SymmetricPlaneRing (ι : Type*) := multisymmetricSubalgebra ℂ (Fin 2) ι

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
variable {μ : YoungDiagram} {z : ChartVar μ → R}

omit [Algebra ℂ R] [Algebra ℂ S] in
/-- The trace of a chart monomial multiplication matrix commutes with a change of coefficients. -/
private theorem trace_monomial_map (hz : IsChartPoint μ z) (f : R →+* S)
    (d : Fin 2 →₀ ℕ) :
    f (ChartBasis.ev hz (monomial d 1)).trace =
      (ChartBasis.ev (hz.map f) (monomial d 1)).trace := by
  rw [AddMonoidHom.map_trace]
  change (f.mapMatrix (ChartBasis.ev hz (monomial d 1))).trace = _
  rw [ChartBasis.map_ev, map_monomial, map_one]

/-- A polynomial relation between the multisymmetric power sums vanishes on the
multiplication traces of a chart family over a reduced finite-type complex algebra. -/
private theorem traceEval_ker [Algebra.FiniteType ℂ R] [IsReduced R]
    (hz : IsChartPoint μ z) :
    RingHom.ker (aeval (multisymmetricPowerSum (ι := Cell μ) ℂ)).toRingHom ≤
    RingHom.ker (aeval (R := ℂ) fun d : Fin 2 →₀ ℕ =>
      (ChartBasis.ev hz (monomial d 1)).trace).toRingHom := by
  let p := aeval (R := ℂ) (multisymmetricPowerSum (ι := Cell μ) (σ := Fin 2) ℂ)
  let t := aeval (R := ℂ) fun d : Fin 2 →₀ ℕ => (ChartBasis.ev hz (monomial d 1)).trace
  have hrad : (Ideal.map t.toRingHom (RingHom.ker p.toRingHom)).radical = ⊥ := by
    rw [← Ideal.radical_bot_of_isReduced (R := R)]
    apply radical_eq_of_le_ker_iff (K := ℂ)
    intro f
    simp only [bot_le, iff_true, Ideal.map_le_iff_le_comap]
    obtain ⟨P, hP⟩ := exists_orderedTrace (hz.map f.toRingHom)
    let ev : SymmetricPlaneRing (Cell μ) →ₐ[ℂ] ℂ :=
      (aeval (fun j : Cell μ × Fin 2 => P j.1 j.2)).comp (SymmetricPlaneRing (Cell μ)).val
    have he : f.comp t = ev.comp p := by
      apply MvPolynomial.algHom_ext
      intro d
      simp only [t, ev, p, AlgHom.comp_apply, aeval_X, Subalgebra.val_apply]
      exact (trace_monomial_map hz f.toRingHom d).trans
        ((hP (monomial d 1)).trans (aeval_multisymmetricPowerSum P d).symm)
    intro a ha
    change f (t a) = 0
    change p a = 0 at ha
    exact (AlgHom.congr_fun he a).trans (by simp [ha])
  exact Ideal.map_le_iff_le_comap.mp
    ((Ideal.le_radical.trans_eq hrad).trans bot_le)

/-- Pullback of Hilbert–Chow on a reduced affine chart. The degree is the cardinality
of the prescribed monomial basis, so the invariant ring is indexed by `Cell μ`. -/
def chartChowHom [Algebra.FiniteType ℂ R] [IsReduced R] (hz : IsChartPoint μ z) :
    SymmetricPlaneRing (Cell μ) →ₐ[ℂ] R :=
  AlgHom.liftOfSurjective _ aeval_multisymmetricPowerSum_surjective _ (traceEval_ker hz)

/-- Hilbert–Chow pulls the power sum for a plane monomial back to the trace of multiplication by
that monomial in the chart basis. -/
@[simp]
theorem chartChowHom_powerSum [Algebra.FiniteType ℂ R] [IsReduced R]
    (hz : IsChartPoint μ z) (d : Fin 2 →₀ ℕ) :
    chartChowHom hz (multisymmetricPowerSum ℂ d) = (ChartBasis.ev hz (monomial d 1)).trace := by
  have h := AlgHom.liftOfSurjective_apply _ aeval_multisymmetricPowerSum_surjective _
    (traceEval_ker hz) (X d)
  simpa only [chartChowHom, aeval_X] using h

/-- Maps out of the symmetric power are determined by the multisymmetric power sums. -/
theorem symmetricPlaneRing_hom_ext {ι : Type*} [Fintype ι]
    {f g : SymmetricPlaneRing ι →ₐ[ℂ] R}
    (h : ∀ d, f (multisymmetricPowerSum ℂ d) = g (multisymmetricPowerSum ℂ d)) : f = g := by
  have he : f.comp (aeval (multisymmetricPowerSum ℂ)) =
      g.comp (aeval (multisymmetricPowerSum ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro d
    simpa only [AlgHom.comp_apply, aeval_X] using h d
  ext x
  obtain ⟨p, rfl⟩ := aeval_multisymmetricPowerSum_surjective x
  exact AlgHom.congr_fun he p

/-- The trace description of Hilbert–Chow commutes with specialization between
reduced affine chart bases. -/
theorem chartChowHom_map [Algebra.FiniteType ℂ R] [IsReduced R]
    [Algebra.FiniteType ℂ S] [IsReduced S] (hz : IsChartPoint μ z) (f : R →ₐ[ℂ] S) :
    f.comp (chartChowHom hz) = chartChowHom (hz.map f.toRingHom) := by
  apply symmetricPlaneRing_hom_ext
  intro d
  simp only [AlgHom.comp_apply, chartChowHom_powerSum]
  exact trace_monomial_map hz f.toRingHom d

/-- Relabeling the ordered points induces a map on the symmetric-power rings. -/
def symmetricPlaneRelabel {ι κ : Type*} (e : ι ≃ κ) :
    SymmetricPlaneRing ι →ₐ[ℂ] SymmetricPlaneRing κ :=
  ((rename (Prod.map e id)).comp (SymmetricPlaneRing ι).val).codRestrict _ fun x p => by
    change rename (Prod.map p id) (rename (Prod.map e id) x.val) = rename (Prod.map e id) x.val
    rw [rename_rename, show Prod.map p id ∘ Prod.map e id =
      Prod.map e id ∘ Prod.map (e.permCongr.symm p) id from by
        funext j
        rcases j with ⟨i, d⟩
        change (p (e i), d) = (e (e.permCongr.symm p i), d)
        rw [Equiv.permCongr_symm_apply, e.apply_symm_apply], ← rename_rename, x.property]

/-- Relabeling the ordered points preserves each multisymmetric power sum, including its monomial
exponent. -/
@[simp]
theorem symmetricPlaneRelabel_powerSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (d : Fin 2 →₀ ℕ) :
    symmetricPlaneRelabel e (multisymmetricPowerSum ℂ d) = multisymmetricPowerSum ℂ d := by
  apply Subtype.ext
  change rename (Prod.map e id) (∑ i, labelledMonomial ℂ i d) = ∑ k, labelledMonomial ℂ k d
  rw [map_sum, ← e.sum_comp (fun k => labelledMonomial ℂ k d)]
  apply Finset.sum_congr rfl
  intro i _
  rw [labelledMonomial, rename_rename]
  rfl

/-- On a common reduced base, two chart descriptions of the same quotient give the
same Hilbert–Chow pullback after identifying the index sets of their monomial bases. -/
theorem chartChowHom_overlap [Algebra.FiniteType ℂ R] [IsReduced R]
    {ν : YoungDiagram} {w : ChartVar ν → R} (hz : IsChartPoint μ z) (hw : IsChartPoint ν w)
    (e : Cell μ ≃ Cell ν) (h : pointIdeal μ z = pointIdeal ν w) :
    (chartChowHom hw).comp (symmetricPlaneRelabel e) = chartChowHom hz := by
  apply symmetricPlaneRing_hom_ext
  intro d
  simp only [AlgHom.comp_apply, symmetricPlaneRelabel_powerSum, chartChowHom_powerSum,
    ChartBasis.trace_ev_eq_trace]
  simpa only [Ideal.quotientEquivAlgOfEq_mk] using
    Algebra.trace_eq_of_algEquiv (Ideal.quotientEquivAlgOfEq R (A := MvPolynomial (Fin 2) R) h)
      (Ideal.Quotient.mk (pointIdeal μ z) (monomial d 1))

/-- The affine fibre-product equations equate the Hilbert–Chow pullback with restriction
from ordered plane coordinates. This is the fibre product before reduction in Haiman,
arXiv:math/0010246v2, Definition 3.2.4 and equation (19), with the opposite sign for the
generators. -/
def chowFibreIdeal [Algebra.FiniteType ℂ R] [IsReduced R]
    (hz : IsChartPoint μ z) (P : Cell μ → Fin 2 → R) : Ideal R :=
  Ideal.span (Set.range fun x : SymmetricPlaneRing (Cell μ) =>
    chartChowHom hz x - aeval (fun j : Cell μ × Fin 2 => P j.1 j.2) x.val)

/-- The equations for the power sums generate the full fibre-product ideal. -/
theorem chowFibreIdeal_eq_traceIdeal [Algebra.FiniteType ℂ R] [IsReduced R]
    (hz : IsChartPoint μ z) (P : Cell μ → Fin 2 → R) :
    chowFibreIdeal hz P = traceIdeal hz P := by
  let e : SymmetricPlaneRing (Cell μ) →ₐ[ℂ] R :=
    (aeval (fun j : Cell μ × Fin 2 => P j.1 j.2)).comp (SymmetricPlaneRing (Cell μ)).val
  have he (d : Fin 2 →₀ ℕ) :
      chartChowHom hz (multisymmetricPowerSum ℂ d) - e (multisymmetricPowerSum ℂ d) =
        (ChartBasis.ev hz (monomial d 1)).trace - ∑ i, eval (P i) (monomial d 1) := by
    simp only [e, AlgHom.comp_apply, Subalgebra.val_apply, chartChowHom_powerSum,
      aeval_multisymmetricPowerSum]
  apply le_antisymm
  · let q := Ideal.Quotient.mkₐ ℂ (traceIdeal hz P)
    have heq : q.comp (chartChowHom hz) = q.comp e := by
      apply symmetricPlaneRing_hom_ext
      intro d
      change q (chartChowHom hz (multisymmetricPowerSum ℂ d)) = q (e (multisymmetricPowerSum ℂ d))
      rw [← sub_eq_zero, ← map_sub, he]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨d, rfl⟩)
    rw [chowFibreIdeal, Ideal.span_le, Set.range_subset_iff]
    intro x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (chartChowHom hz x - e x) = 0
    rw [map_sub, sub_eq_zero]
    exact AlgHom.congr_fun heq x
  · rw [traceIdeal, Ideal.span_le, Set.range_subset_iff]
    intro d
    rw [← he]
    exact Ideal.subset_span ⟨multisymmetricPowerSum ℂ d, rfl⟩

/-- The reduced coordinate ring of a monomial-basis chart. -/
abbrev ReducedChartRing (μ : YoungDiagram) := ChartRing μ ⧸ (⊥ : Ideal (ChartRing μ)).radical

instance (μ : YoungDiagram) : IsReduced (ReducedChartRing μ) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)

/-- The universal Hilbert–Chow pullback on the reduced chart. -/
def reducedChartChowHom (μ : YoungDiagram) : SymmetricPlaneRing (Cell μ) →ₐ[ℂ] ReducedChartRing μ :=
  chartChowHom (R := ReducedChartRing μ)
    (chartHomEquiv μ (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (ChartRing μ)).radical)).2

/-- The reduced base chart with the ordered coordinates adjoined. -/
abbrev ReducedOrderedChartRing (μ : YoungDiagram) := MvPolynomial (Cell μ × Fin 2) (ReducedChartRing μ)

/-- Reduction of the chart coefficients, leaving the ordered coordinates unchanged. -/
def reducedOrderedChartMap (μ : YoungDiagram) :
    OrderedChartRing μ (Cell μ) →+* ReducedOrderedChartRing μ :=
  MvPolynomial.map (Ideal.Quotient.mk (⊥ : Ideal (ChartRing μ)).radical)

/-- The equations of the Hilbert–Chow fibre product on the reduced base chart. -/
def chartChowFibreIdeal (μ : YoungDiagram) : Ideal (ReducedOrderedChartRing μ) :=
  Ideal.span (Set.range fun x : SymmetricPlaneRing (Cell μ) =>
    C (reducedChartChowHom μ x) - aeval (X : Cell μ × Fin 2 → ReducedOrderedChartRing μ) x.val)

set_option maxSynthPendingDepth 3 in
/-- The Hilbert–Chow fibre equations in the reduced ordered ambient ring are the images of the
universal trace equations. -/
private theorem chartChowFibreIdeal_eq_map_traceIdeal (μ : YoungDiagram) :
    chartChowFibreIdeal μ = Ideal.map (reducedOrderedChartMap μ)
      (traceIdeal (orderedChartCoordinates μ (Cell μ)).2 (orderedChartPoints μ (Cell μ))) := by
  let : Algebra.FiniteType ℂ (ReducedOrderedChartRing μ) :=
    Algebra.FiniteType.trans (S := ReducedChartRing μ) inferInstance inferInstance
  let q := reducedOrderedChartMap μ
  let hz := (orderedChartCoordinates μ (Cell μ)).2
  let P := orderedChartPoints μ (Cell μ)
  let z' := chartHomEquiv (R := ReducedChartRing μ) μ
    (Ideal.Quotient.mkₐ ℂ (⊥ : Ideal (ChartRing μ)).radical)
  let c := IsScalarTower.toAlgHom ℂ (ReducedChartRing μ) (ReducedOrderedChartRing μ)
  have hc (v : ChartVar μ) : c (z'.1 v) = q ((orderedChartCoordinates μ (Cell μ)).1 v) := by
    change C (Ideal.Quotient.mk _ (Ideal.Quotient.mk (chartIdeal μ) (X v))) =
      MvPolynomial.map (Ideal.Quotient.mk _) (C (Ideal.Quotient.mk (chartIdeal μ) (X v)))
    rw [MvPolynomial.map_C]
  have hz' : chartChowHom (R := ReducedOrderedChartRing μ) (hz.map q) =
      c.comp (reducedChartChowHom μ) := by
    rw [reducedChartChowHom, chartChowHom_map]
    congr 1
    exact funext fun v => (hc v).symm
  have hP : (fun j : Cell μ × Fin 2 => (q ∘ P j.1) j.2) =
      (X : Cell μ × Fin 2 → ReducedOrderedChartRing μ) := by
    funext j
    exact map_X _ _
  calc
    chartChowFibreIdeal μ = chowFibreIdeal (hz.map q) (fun i => q ∘ P i) := by
      rw [chowFibreIdeal, hz', hP]
      rfl
    _ = traceIdeal (hz.map q) (fun i => q ∘ P i) := chowFibreIdeal_eq_traceIdeal _ _
    _ = Ideal.map q (traceIdeal hz P) := by
      rw [traceIdeal, traceIdeal, Ideal.map_span, ← Set.range_comp]
      apply congrArg (fun g : (Fin 2 →₀ ℕ) → ReducedOrderedChartRing μ => Ideal.span (Set.range g))
      funext d
      rw [Function.comp_apply, map_sub, trace_monomial_map, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_eval, map_monomial, map_one q]

/-- Elements killed on passage to the reduced ordered chart coefficients are nilpotent in the
original ordered polynomial ring. -/
private theorem reducedOrderedChartMap_ker_le_radical (μ : YoungDiagram) :
    RingHom.ker (reducedOrderedChartMap μ) ≤ (⊥ : Ideal (OrderedChartRing μ (Cell μ))).radical := by
  intro p hp
  change reducedOrderedChartMap μ p = 0 at hp
  change IsNilpotent p
  rw [MvPolynomial.isNilpotent_iff]
  intro d
  have h := congrArg (coeff d) hp
  rw [reducedOrderedChartMap, coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h
  exact h

/-- On the original ordered chart, the ideal of Haiman's reduced fibre product is the
radical of the spectrum equations. Reducing the base chart first gives the same result,
since the kernel of `reducedOrderedChartMap` consists of nilpotents. -/
theorem comap_chartChowFibreIdeal_radical (μ : YoungDiagram) :
    Ideal.comap (reducedOrderedChartMap μ) (chartChowFibreIdeal μ).radical =
      (spectrumIdeal (orderedChartCoordinates μ (Cell μ)).1
        (orderedChartCoordinates μ (Cell μ)).2 (orderedChartPoints μ (Cell μ))).radical := by
  let q := reducedOrderedChartMap μ
  let I := traceIdeal (orderedChartCoordinates μ (Cell μ)).2 (orderedChartPoints μ (Cell μ))
  have hq : Function.Surjective q := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  rw [orderedSpectrumChart_radical_eq_traceIdeal_radical, chartChowFibreIdeal_eq_map_traceIdeal,
    Ideal.comap_radical, Ideal.comap_map_of_surjective q hq, ← RingHom.ker_eq_comap_bot]
  change (I ⊔ RingHom.ker q).radical = I.radical
  apply le_antisymm
  · exact Ideal.radical_le_radical_iff.mpr (sup_le Ideal.le_radical
      ((reducedOrderedChartMap_ker_le_radical μ).trans (Ideal.radical_mono bot_le)))
  · exact Ideal.radical_mono le_sup_left

set_option maxSynthPendingDepth 3 in
/-- The affine coordinate rings of the reduced spectrum chart and of the reduced
Hilbert–Chow fibre-product chart are isomorphic by coefficient reduction. -/
def reducedSpectrumChowEquiv (μ : YoungDiagram) :
    (OrderedChartRing μ (Cell μ) ⧸
      (spectrumIdeal (orderedChartCoordinates μ (Cell μ)).1
        (orderedChartCoordinates μ (Cell μ)).2 (orderedChartPoints μ (Cell μ))).radical) ≃+*
    (ReducedOrderedChartRing μ ⧸ (chartChowFibreIdeal μ).radical) := by
  let q := reducedOrderedChartMap μ
  let J := (chartChowFibreIdeal μ).radical
  have h := comap_chartChowFibreIdeal_radical μ
  exact RingEquiv.ofBijective (Ideal.quotientMap J q h.ge)
    ⟨Ideal.quotientMap_injective' h.le,
      Ideal.quotientMap_surjective (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective)⟩

/-- Base change the ideals of the reduced total spaces. The specialized ideals need
not be radical. In particular this compares scheme-theoretic fibres of the two models. -/
theorem specialize_chartChowFibreIdeal_radical {S : Type*} [CommRing S] (μ : YoungDiagram)
    (f : ReducedOrderedChartRing μ →+* S) :
    Ideal.map f (chartChowFibreIdeal μ).radical =
      Ideal.map (f.comp (reducedOrderedChartMap μ))
        (spectrumIdeal (orderedChartCoordinates μ (Cell μ)).1
          (orderedChartCoordinates μ (Cell μ)).2 (orderedChartPoints μ (Cell μ))).radical := by
  have hq : Function.Surjective (reducedOrderedChartMap μ) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  rw [← Ideal.map_map, ← comap_chartChowFibreIdeal_radical,
    Ideal.map_comap_of_surjective _ hq]

end

end UnionCorr.Isospectral
