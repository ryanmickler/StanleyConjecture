import StanleyConj.UnionFKLocalJets

/-!
# Polynomial equations of the ambient triple chart

The tensor product of the three chart rings has precisely the three
sets of commutator equations in disjoint variables. This identifies
the ambient local jet presentation used for the tangent numerator.
-/

open MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 6

variable {μ ν lam : YoungDiagram}
local notation "A" => TripleChartRing μ ν lam
local notation "π" => tripleChartCoordinateMap μ ν lam
local notation "J" => chartIdealT μ ν lam

/-- The kernel of evaluation in the three universal chart families is
the sum of the three extended chart ideals. This is an equality of
ideals before localization or passage to radicals. -/
theorem ker_tripleChartCoordinateMap (μ ν lam : YoungDiagram) :
    RingHom.ker (tripleChartCoordinateMap μ ν lam).toRingHom = chartIdealT μ ν lam := by
  let B := MvPolynomial (TVar μ ν lam) ℂ ⧸ chartIdealT μ ν lam
  let q := Ideal.Quotient.mkₐ ℂ (chartIdealT μ ν lam)
  let a := tripleChartCoordinateMap μ ν lam
  have incl {σ : YoungDiagram} (j : ChartVar σ → TVar μ ν lam)
      (h : (chartIdeal σ).map (rename j) ≤ chartIdealT μ ν lam) :
      ∃ f : ChartRing σ →ₐ[ℂ] B, ∀ v, f (Ideal.Quotient.mk _ (X v)) = q (X (j v)) := by
    let f := Ideal.Quotient.liftₐ (chartIdeal σ) (q.comp (rename j)) (fun _ hf =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.mem_map_of_mem (rename j) hf)))
    refine ⟨f, fun v => ?_⟩
    change q (rename j (X v)) = _
    rw [rename_X]
  obtain ⟨u,hu⟩ := incl (σ := μ) Sum.inl (le_sup_left.trans le_sup_left)
  obtain ⟨v,hv⟩ := incl (σ := ν) (Sum.inr ∘ Sum.inl) (le_sup_right.trans le_sup_left)
  obtain ⟨w,hw⟩ := incl (σ := lam) (Sum.inr ∘ Sum.inr) le_sup_right
  let e := tripleChartEvaluation w u v
  obtain ⟨h₁,h₂,h₃⟩ := tripleChartEvaluation_factors w u v
  have he : e.comp a = q := by
    rw [comp_tripleChartCoordinateMap, h₁, h₂, h₃]
    apply MvPolynomial.algHom_ext
    intro j
    rw [aeval_X]
    rcases j with j | j | j
    · exact hu j
    · exact hv j
    · exact hw j
  have factor {σ : YoungDiagram} (p : ChartRing σ →ₐ[ℂ] TripleChartRing μ ν lam)
      (j : ChartVar σ → TVar μ ν lam)
      (hj : ∀ v, a (X (j v)) = p (Ideal.Quotient.mk _ (X v))) :
      (chartIdeal σ).map (rename j) ≤ RingHom.ker a.toRingHom := by
    have hp : a.comp (rename j) = p.comp (Ideal.Quotient.mkₐ ℂ (chartIdeal σ)) :=
      MvPolynomial.algHom_ext fun v => by
        simp only [AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
        exact hj v
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change a (rename j f) = 0
    rw [← AlgHom.comp_apply, hp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
  apply le_antisymm
  · intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    rw [← he, AlgHom.comp_apply, show a f = 0 from hf, map_zero]
  · have hx (j : TVar μ ν lam) : a (X j) = tripleFamilyCoordinates
        (tripleChartOutput μ ν lam) (tripleChartFirst μ ν lam) (tripleChartSecond μ ν lam) j :=
      aeval_X _ _
    exact sup_le (sup_le (factor (tripleChartFirst μ ν lam) Sum.inl (fun i => hx (.inl i)))
      (factor (tripleChartSecond μ ν lam) (Sum.inr ∘ Sum.inl) (fun i => hx (.inr (.inl i)))))
      (factor (tripleChartOutput μ ν lam) (Sum.inr ∘ Sum.inr) (fun i => hx (.inr (.inr i))))

local notation "m" => monomialTripleIdeal μ ν lam
local notation "R" => Localization.AtPrime m
local notation "ε" => monomialTripleLocalPoint μ ν lam

/-- The maximal ideal of the local chart is the extension of the
polynomial origin ideal. The same equality works in every jet order
by taking powers. -/
theorem localPoint_ker_eq_map :
    RingHom.ker ε = (WGA.ptIdeal 0).map ((algebraMap A R).comp (π).toRingHom) := by
  rw [← span_localBorder, WGA.ptIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  simp only [Pi.zero_apply, C_0, sub_zero]
  rfl

/-- In the ambient local ring the extended chart equations generate the
zero ideal, since the tensor product chart already imposed them. -/
theorem map_chartIdealT_local :
    (J).map ((algebraMap A R).comp (π).toRingHom) = ⊥ := by
  rw [← ker_tripleChartCoordinateMap, ← Ideal.map_map]
  have he : (RingHom.ker (π).toRingHom).map (π).toRingHom = ⊥ := by
    apply bot_unique
    rw [Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot]
  rw [he, Ideal.map_bot]

end
end UnionCorr.Isospectral
