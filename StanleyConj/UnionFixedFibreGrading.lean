import StanleyConj.UnionKernelHomologyBaseChange
import StanleyConj.UnionFibreIncidence
import StanleyConj.GenLinearCone
import StanleyConj.UnionTCEquiv

/-!
# The two plane weights on ordered fibres at monomial ideals

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
§3.9, equations (55)–(56), uses the bigrading of the ordered fibre in its
Frobenius series. We construct this grading for the chart presentation used
by the affine union kernel. The total ordered space is reduced before taking
the fibre, so its fibre can retain nilpotents.
-/

open MvPolynomial Geo UnionCorr.Window.AidealAux

namespace UnionCorr.Isospectral

noncomputable section

variable {μ : YoungDiagram} {ι : Type*} [Fintype ι]

/-- Each labelled copy of the plane has the same two coordinate weights. -/
def orderedPlaneWeight (v : ι × Fin 2) : TBasis →₀ ℤ :=
  ![dirWt .x, dirWt .y] v.2

/-- Scaling a chart point and its ordered coordinates by the same plane torus
preserves the characteristic-polynomial identities, even for repeated points. -/
theorem hasOrderedSpectrum_torusAct (τ : TBasis → ℂˣ) {z : ChartVar μ → ℂ}
    (hz : IsChartPoint μ z) {P : ι → Fin 2 → ℂ} (h : HasOrderedSpectrum (pointIdeal μ z) P) :
    HasOrderedSpectrum (pointIdeal μ (torusAct (chartWt μ) τ z))
      (fun i d => torusAct orderedPlaneWeight τ (fun v : ι × Fin 2 => P v.1 v.2) (i,d)) := by
  let u : Fin 2 → ℂ := ![(LinCone.tT τ .x : ℂ), LinCone.tT τ .y]
  have hp (i : ι) : (fun d => torusAct orderedPlaneWeight τ (fun v : ι × Fin 2 => P v.1 v.2) (i,d)) =
      fun d => u d * P i d := by
    funext d
    fin_cases d <;> rfl
  have he (i : ι) (f : Plane) : eval (fun d => u d * P i d) f = eval (P i) (scaleP u f) := by
    have hh : aeval (fun d => u d * P i d) = (aeval (P i)).comp (scaleP u) := by
      apply MvPolynomial.algHom_ext
      intro d
      simp [scaleP]
    exact AlgHom.congr_fun hh f
  apply (hasOrderedSpectrum_pointIdeal_iff (LinCone.isChartPoint_torusAct μ τ hz) _).mpr
  intro f
  have hc := (hasOrderedSpectrum_pointIdeal_iff hz P).mp h (scaleP u f)
  change (evalPair _ _ f).charpoly = _
  rw [LinCone.mulMat_torusAct, LinCone.mulMat_torusAct,
    conj_evalPair (diag_inv_mul (LinCone.eT (ρ := μ) τ)) (diag_mul_inv (LinCone.eT (ρ := μ) τ)),
    Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, diag_mul_inv, Matrix.one_mul]
  change (ChartBasis.ev hz (scaleP u f)).charpoly = _
  rw [hc]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only
  rw [hp i, he]

variable (μ ι) in
/-- Presentation of the ordered ambient chart by the labelled plane variables
and the border-matrix entries, all over the ground field. -/
def orderedChartPresentation :
    MvPolynomial ((ι × Fin 2) ⊕ ChartVar μ) ℂ →ₐ[ℂ] OrderedChartRing μ ι :=
  (mapAlgHom (σ := ι × Fin 2) (Ideal.Quotient.mkₐ ℂ (chartIdeal μ))).comp
    (sumAlgEquiv ℂ (ι × Fin 2) (ChartVar μ)).toAlgHom

omit [Fintype ι] in
variable (μ ι) in
/-- Labelled variables and chart entries generate the ordered ambient ring. -/
private theorem orderedChartPresentation_surjective : Function.Surjective (orderedChartPresentation μ ι) :=
  (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp (sumAlgEquiv ℂ _ _).surjective

/-- The closed points of the reduced total space in its polynomial presentation
record both the chart point and its ordered support cycle. -/
private def orderedChartLocus (μ : YoungDiagram) (ι : Type*) [Fintype ι] :
    Set (((ι × Fin 2) ⊕ ChartVar μ) → ℂ) :=
  {z | IsChartPoint μ (z ∘ Sum.inr) ∧
    HasOrderedSpectrum (pointIdeal μ (z ∘ Sum.inr)) (fun i d => z (.inl (i,d)))}

/-- Rescaling simultaneously preserves the chart and the ordered cycle in
the polynomial presentation of the total space. -/
private theorem orderedChartLocus_stable (τ : TBasis → ℂˣ) {z} (hz : z ∈ orderedChartLocus μ ι) :
    torusAct (Sum.elim orderedPlaneWeight (chartWt μ)) τ z ∈ orderedChartLocus μ ι :=
  ⟨LinCone.isChartPoint_torusAct μ τ hz.1, hasOrderedSpectrum_torusAct τ hz.1 hz.2⟩

/-- Factoring an ordered chart point through the reduced equations is equivalent
to the corresponding evaluation annihilating the ordered fibre ideal. -/
private theorem orderedChartEval_criterion (p : ChartRing μ →ₐ[ℂ] ℂ) (P : ι → Fin 2 → ℂ) :
    (orderedChartSpectrumIdeal μ ι).radical ≤
      RingHom.ker ((aeval fun v : ι × Fin 2 => P v.1 v.2).comp (mapAlgHom p)).toRingHom ↔
    HasOrderedSpectrum (chartFamilyEquiv μ p).1 P := by
  rw [← orderedSpectrumFibreIdeal_le_ker_iff]
  change _ ↔ (Ideal.map (mapAlgHom p) (orderedChartSpectrumIdeal μ ι).radical) ≤ _
  rw [Ideal.map_le_iff_le_comap]
  rfl

/-- The pulled-back reduced ordered ideal is the vanishing ideal of the
chart points with their ordered cycles. This equality is on the total space. -/
private theorem orderedChartPresentation_comap_radical :
    (orderedChartSpectrumIdeal μ ι).radical.comap (orderedChartPresentation μ ι) =
      vanishingIdeal ℂ (orderedChartLocus μ ι) := by
  let π := orderedChartPresentation μ ι
  let mk := Ideal.Quotient.mkₐ ℂ (chartIdeal μ)
  have hπl (v : ι × Fin 2) : π (X (.inl v)) = X v := by
    simp [π, orderedChartPresentation]
  have hπr (v : ChartVar μ) : π (X (.inr v)) = C (mk (X v)) := by
    simp [π, orderedChartPresentation, mk]
  let : Algebra.FiniteType ℂ (OrderedChartRing μ ι) :=
    Algebra.FiniteType.trans (S := ChartRing μ) inferInstance inferInstance
  ext f
  rw [Ideal.mem_comap, mem_radical_iff_forall_complex_points, mem_vanishingIdeal_iff]
  constructor
  · intro hf z hz
    let p := (chartHomEquiv μ).symm ⟨z ∘ Sum.inr, hz.1⟩
    let P := fun (i : ι) (d : Fin 2) => z (.inl (i,d))
    let ψ := (aeval fun v : ι × Fin 2 => P v.1 v.2).comp (mapAlgHom p)
    have hp : (chartHomEquiv μ p).1 = z ∘ Sum.inr := congrArg Subtype.val ((chartHomEquiv μ).apply_symm_apply _)
    have hs : HasOrderedSpectrum (chartFamilyEquiv μ p).1 P := by
      change HasOrderedSpectrum (pointIdeal μ (chartHomEquiv μ p).1) P
      rw [hp]
      exact hz.2
    have hcomp : ψ.comp π = aeval z := by
      apply MvPolynomial.algHom_ext
      rintro (v | v)
      · simp [AlgHom.comp_apply, hπl, ψ, P]
      · rw [AlgHom.comp_apply, hπr]
        simp only [ψ, AlgHom.comp_apply, mapAlgHom_apply, MvPolynomial.map_C, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
        exact congrFun hp v
    have hh := hf ψ (Ideal.le_radical.trans ((orderedChartEval_criterion p P).mpr hs))
    exact (AlgHom.congr_fun hcomp f).symm.trans hh
  · intro hf ψ hψ
    let p := ψ.comp (IsScalarTower.toAlgHom ℂ (ChartRing μ) (OrderedChartRing μ ι))
    let P := fun (i : ι) (d : Fin 2) => ψ (X (i,d))
    let z := Sum.elim (fun v : ι × Fin 2 => P v.1 v.2) (chartHomEquiv μ p).1
    have hfac : ψ = (aeval fun v : ι × Fin 2 => P v.1 v.2).comp (mapAlgHom p) := by
      apply MvPolynomial.algHom_ext'
      · ext1 c
        simp [p]
      · intro v
        simp [P]
    have hs : HasOrderedSpectrum (chartFamilyEquiv μ p).1 P := by
      apply (orderedChartEval_criterion p P).mp
      rw [← hfac]
      exact (RingHom.ker_isPrime ψ.toRingHom).isRadical.radical_le_iff.mpr hψ
    have hz : z ∈ orderedChartLocus μ ι := ⟨(chartHomEquiv μ p).2, hs⟩
    have hcomp : ψ.comp π = aeval z := by
      apply MvPolynomial.algHom_ext
      rintro (v | v)
      · simp [AlgHom.comp_apply, hπl, z, P]
      · rw [AlgHom.comp_apply, hπr, aeval_X]
        rfl
    exact (AlgHom.congr_fun hcomp f).trans (hf z hz)

/-- Extending a homogeneous ideal along a polynomial substitution preserving
the coordinate weights gives a homogeneous ideal, including when some
variables map to zero or new variables are adjoined. -/
private theorem homogeneous_map_of_graded_variables {σ κ G : Type*} {w : σ → G →₀ ℤ}
    {w' : κ → G →₀ ℤ} {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial κ ℂ)
    (hφ : ∀ v, IsWeightedHomogeneous w' (φ (X v)) (w v)) :
    IsHomogeneousIdeal w' (I.map φ) := by
  classical
  let H := {f : MvPolynomial σ ℂ | f ∈ I ∧ ∃ d, IsWeightedHomogeneous w f d}
  have hspan : Ideal.span H = I := by
    refine le_antisymm (Ideal.span_le.mpr fun _ hf => hf.1) ?_
    intro f hf
    rw [← finsum_weightedHomogeneousComponent w f, finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
    exact Ideal.sum_mem _ fun γ _ => Ideal.subset_span ⟨hI f hf γ, γ, weightedHomogeneousComponent_mem _ _ _⟩
  rw [← hspan, Ideal.map_span]
  apply isHomogeneousIdeal_span
  rintro _ ⟨f, ⟨_, d, hd⟩, rfl⟩
  exact ⟨d, StairTC.isWeightedHomogeneous_algHom φ hφ hd⟩

/-- The chart map of the fixed point indexed by a Young diagram sends every
free border entry to zero. The ordered fibre here is taken over this map. -/
def monomialChartPoint (μ : YoungDiagram) : ChartRing μ →ₐ[ℂ] ℂ :=
  (chartHomEquiv μ).symm ⟨0, origin_isChartPoint μ⟩

/-- Every border coordinate of a monomial chart point is zero. This
allows the ordered families to specialize there with the trivial base action. -/
theorem monomialChartPoint_coordinate (μ : YoungDiagram) (v : ChartVar μ) :
    monomialChartPoint μ (Ideal.Quotient.mk _ (X v)) = 0 :=
  congrFun (congrArg Subtype.val ((chartHomEquiv μ).apply_symm_apply ⟨0, origin_isChartPoint μ⟩)) v

/-- The reduced ordered chart equations are homogeneous for simultaneous
scaling of the labelled plane coordinates and the border coordinates.
This applies on the total space before specialization to any affine base. -/
theorem orderedChartRelations_homogeneous (μ : YoungDiagram) (ι : Type*) [Fintype ι] :
    IsHomogeneousIdeal (Sum.elim orderedPlaneWeight (chartWt μ))
      ((orderedChartSpectrumIdeal μ ι).radical.comap (orderedChartPresentation μ ι)) := by
  rw [orderedChartPresentation_comap_radical]
  exact vanishingIdeal_isHomogeneous _ _ fun τ _ hz => orderedChartLocus_stable τ hz

/-- Over an arbitrary affine base the ordered ideal is generated by the
specializations of the reduced total-space equations. This presentation
retains the scheme structure when the base has nilpotents. -/
theorem map_orderedChartRelations {R : Type*} [CommRing R] [Algebra ℂ R]
    (μ : YoungDiagram) (ι : Type*) [Fintype ι] (p : ChartRing μ →ₐ[ℂ] R) :
    ((orderedChartSpectrumIdeal μ ι).radical.comap (orderedChartPresentation μ ι)).map
      ((mapAlgHom (σ := ι × Fin 2) p).comp (orderedChartPresentation μ ι)) =
        orderedSpectrumFibreIdeal μ ι p := by
  let π := orderedChartPresentation μ ι
  let J := (orderedChartSpectrumIdeal μ ι).radical
  change Ideal.map ((mapAlgHom p).toRingHom.comp π.toRingHom) (J.comap π) = _
  rw [← Ideal.map_map]
  change (Ideal.map π (J.comap π)).map (mapAlgHom p) = _
  rw [Ideal.map_comap_of_surjective π (orderedChartPresentation_surjective μ ι)]
  rfl

/-- The scheme-theoretic ordered fibre at a monomial ideal is bigraded by
the two plane weights. Its ideal is the specialization of the reduced total
ideal, so this includes all nilpotents of the fibre. -/
theorem orderedSpectrumFibreIdeal_homogeneous (μ : YoungDiagram) (ι : Type*) [Fintype ι] :
    IsHomogeneousIdeal orderedPlaneWeight (orderedSpectrumFibreIdeal μ ι (monomialChartPoint μ)) := by
  let p := monomialChartPoint μ
  let φ := (mapAlgHom (σ := ι × Fin 2) p).comp (orderedChartPresentation μ ι)
  rw [← map_orderedChartRelations μ ι p]
  apply homogeneous_map_of_graded_variables (orderedChartRelations_homogeneous μ ι) φ
  rintro (v | v)
  · simpa [φ, orderedChartPresentation] using isWeightedHomogeneous_X ℂ orderedPlaneWeight v
  · simp [φ, p, orderedChartPresentation, monomialChartPoint_coordinate, isWeightedHomogeneous_zero]

set_option maxHeartbeats 800000 in
/-- At a pair of monomial ideals the two ordered input blocks carry the
same plane bigrading. The sum of their extended equations is homogeneous. -/
theorem orderedSpectrumFibreProductIdeal_homogeneous (μ ν : YoungDiagram) (ι κ : Type*) [Fintype ι] [Fintype κ] :
    IsHomogeneousIdeal orderedPlaneWeight
      (orderedSpectrumFibreProductIdeal ι κ (monomialChartPoint μ) (monomialChartPoint ν)) := by
  let left : ι × Fin 2 → (ι ⊕ κ) × Fin 2 := fun v => (.inl v.1, v.2)
  let right : κ × Fin 2 → (ι ⊕ κ) × Fin 2 := fun v => (.inr v.1, v.2)
  let L := (orderedSpectrumFibreIdeal μ ι (monomialChartPoint μ)).map (rename left)
  let R := (orderedSpectrumFibreIdeal ν κ (monomialChartPoint ν)).map (rename right)
  have hL : IsHomogeneousIdeal orderedPlaneWeight L := by
    apply homogeneous_map_of_graded_variables (orderedSpectrumFibreIdeal_homogeneous μ ι) (rename left)
    intro v
    rw [rename_X]
    exact isWeightedHomogeneous_X ℂ orderedPlaneWeight (left v)
  have hR : IsHomogeneousIdeal orderedPlaneWeight R := by
    apply homogeneous_map_of_graded_variables (orderedSpectrumFibreIdeal_homogeneous ν κ) (rename right)
    intro v
    rw [rename_X]
    exact isWeightedHomogeneous_X ℂ orderedPlaneWeight (right v)
  change IsHomogeneousIdeal orderedPlaneWeight (L ⊔ R)
  intro f hf γ
  obtain ⟨a, ha, b, hb, rfl⟩ := (Submodule.mem_sup (p := L) (p' := R)).mp hf
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (hL a ha γ)) (Ideal.mem_sup_right (hR b hb γ))

end
end UnionCorr.Isospectral
