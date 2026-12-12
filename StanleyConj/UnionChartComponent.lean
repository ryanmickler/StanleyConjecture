import StanleyConj.UnionAffineCodimension
import StanleyConj.UnionChartDensity
import StanleyConj.WGADimLowerBound

/-!
# The component of the generic reduced plane configuration

On the open set of ordered configurations where the chart monomials form an
evaluation basis, the multiplication matrices are conjugate to diagonal matrices.
Every distinct-point configuration on the chart is obtained this way. Density then
identifies the kernel of this parametrization with the nilradical. This is the
irreducibility part of Fogarty's theorem for the chart, as recorded by Haiman,
*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, Proposition 3.2.2.
-/

open MvPolynomial Matrix UnionCorr.WGA.DimLB
namespace UnionCorr.Isospectral
noncomputable section

/-- The chart point over the polynomial ring in the ordered plane coordinates
with the monomial evaluation determinant inverted. Its matrices in the chart
basis are the conjugates of the diagonal coordinate matrices. -/
def genericConfigurationChart (μ : YoungDiagram) : ChartRing μ →ₐ[ℂ] KRing μ Empty :=
  Ideal.Quotient.liftₐ _ (phi0 μ Empty) fun _ hf =>
    chartIdeal_le_Pid μ Empty (Ideal.mem_map_of_mem _ hf)

/-- Evaluation of the independent plane coordinates at a labelled configuration.
The empty summand matches the generic matrices of the chart dimension calculation. -/
private def configurationEval {μ : YoungDiagram} (P : Cell μ → Fin 2 → ℂ) : PRing μ Empty →ₐ[ℂ] ℂ :=
  aeval (Sum.elim (fun (v : Dir × Cell μ) => match v.1 with
    | .x => P v.2 0
    | .y => P v.2 1) Empty.elim)

/-- Evaluating the universal monomial matrix at a configuration gives rows indexed
by points and columns indexed by the chart basis. -/
private theorem configurationEval_EMat {μ : YoungDiagram} (P : Cell μ → Fin 2 → ℂ) :
    (EMat μ Empty).map (configurationEval P) = (chartEvaluationMatrix P).transpose := by
  ext i j
  simp [EMat, configurationEval, chartEvaluationMatrix, cellMono]

/-- A distinct-point chart family is a specialization of the generic ordered
configuration. Vanishing of the border relations at its support identifies the
conjugated diagonal matrices with the family's multiplication matrices. -/
theorem exists_specialization_genericConfiguration {μ : YoungDiagram} (p : ChartRing μ →ₐ[ℂ] ℂ)
    (P : Cell μ → Fin 2 → ℂ) (hi : Function.Injective P)
    (hs : HasOrderedSpectrum (chartFamilyEquiv μ p).val P) :
    ∃ g : KRing μ Empty →ₐ[ℂ] ℂ, g.comp (genericConfigurationChart μ) = p := by
  classical
  let z := (chartHomEquiv μ p).val
  have hz : IsChartPoint μ z := (chartHomEquiv μ p).property
  have hP (i : Cell μ) : pointIdeal μ z ≤ RingHom.ker (eval (P i)) :=
    fun f hf => (hs.isNilpotent_eval_of_mem hf i).eq_zero
  let E := (chartEvaluationMatrix P).transpose
  have hE : IsUnit E.det := by
    rw [show E.det = (chartEvaluationMatrix P).det from det_transpose _]
    by_cases h0 : (0,0) ∈ μ.cells
    · exact isUnit_det_chartEvaluationMatrix hz h0 P hP hi
    · let : IsEmpty (Cell μ) := ⟨fun c => h0 (μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.2)⟩
      simp
  let v := configurationEval P
  have hv : IsUnit (v (gdet μ Empty)) := by
    change IsUnit (v.toRingHom (EMat μ Empty).det)
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    change IsUnit ((EMat μ Empty).map (configurationEval P)).det
    rw [configurationEval_EMat]
    exact hE
  let g : KRing μ Empty →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (gdet μ Empty) (f := v) hv
  have hg (a : PRing μ Empty) : g (algebraMap _ _ a) = v a := IsLocalization.lift_eq _ _
  have hEK : (EK μ Empty).map g = E := by
    rw [EK, Matrix.map_map]
    exact (congrArg (Matrix.map (EMat μ Empty)) (funext hg)).trans (configurationEval_EMat P)
  have hmat (d : Dir) : (PhiK μ Empty d).map g = mulMat μ z d := by
    apply (Matrix.isUnit_iff_isUnit_det E).mpr hE |>.mul_left_cancel
    have he := congrArg (fun M => Matrix.map M g) (EK_mul_PhiK μ Empty d)
    simp only [Matrix.map_mul (f := g), hEK] at he
    rw [he]
    ext i c
    have hrel := RingHom.mem_ker.mp (hP i (ChartBasis.dirVar_mul_mem hz c d))
    rw [map_sub, sub_eq_zero] at hrel
    change eval (P i) (ChartBasis.dirVar d * cellMono c.val) = _ at hrel
    rw [DK, DMat, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul, hg]
    cases d <;> simpa [E, configurationEval, v, ChartBasis.dirVar, chartEvaluationMatrix,
      Matrix.mul_apply, mul_comm] using hrel
  refine ⟨g, (chartHomEquiv μ).injective (Subtype.ext (funext fun a => ?_))⟩
  rcases a with ⟨⟨d,b,c⟩,hc⟩
  change g (phi0 μ Empty (X ⟨(d,b,c),hc⟩)) = z ⟨(d,b,c),hc⟩
  rw [phi0_X μ Empty ⟨(d,b,c),hc⟩]
  simpa [mulMat, hc] using congrFun (congrFun (hmat d) b) c

/-- The generic ordered configuration has dense image on the whole monomial
chart. Its defining prime is exactly the nilradical, so this statement also
covers charts with possible nilpotents in their presentation. -/
theorem ker_genericConfigurationChart_eq_nilradical (μ : YoungDiagram) :
    RingHom.ker (genericConfigurationChart μ).toRingHom = (⊥ : Ideal (ChartRing μ)).radical := by
  let f := genericConfigurationChart μ
  have hp : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime _
  rw [← hp.isRadical.radical]
  apply radical_eq_of_le_ker_iff (K := ℂ)
  intro p
  refine ⟨fun _ => bot_le, fun _ a ha => ?_⟩
  apply chartDistinctPointsDense μ a _ p
  intro q P hi hs
  obtain ⟨g,rfl⟩ := exists_specialization_genericConfiguration q P hi hs
  exact (congrArg g (RingHom.mem_ker.mp ha)).trans (map_zero g)

/-- The reduced monomial-basis chart is integral. Its generic point comes from
the open set of ordered configurations with invertible monomial determinant. -/
instance reducedChartRing_isDomain (μ : YoungDiagram) : IsDomain (ReducedChartRing μ) := by
  have hp : (⊥ : Ideal (ChartRing μ)).radical.IsPrime :=
    ker_genericConfigurationChart_eq_nilradical μ ▸ RingHom.ker_isPrime (genericConfigurationChart μ)
  exact Ideal.Quotient.isDomain _

/-- Each chart has dimension at least twice the number of points. The generic
ordered coordinates are integral over the border-coordinate image by the
characteristic polynomials of the two multiplication matrices. This uses the
transcendence-degree calculation for the generic family in `WGA.DimLB.le_trdeg`. -/
theorem ringKrullDim_chart_ge (μ : YoungDiagram) :
    ((2 * μ.size : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (ChartRing μ) := by
  let I := Pid μ Empty
  let B := MvPolynomial (ChartVar μ ⊕ Empty) ℂ ⧸ I
  let v := (Ideal.Quotient.mkₐ ℂ I).comp (rename (Sum.inl : ChartVar μ → ChartVar μ ⊕ Empty))
  let f : ChartRing μ →ₐ[ℂ] B := Ideal.Quotient.liftₐ _ v (fun _ h =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (chartIdeal_le_Pid μ Empty (Ideal.mem_map_of_mem _ h)))
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
    have hi : Function.Surjective (Sum.inl : ChartVar μ → ChartVar μ ⊕ Empty) := by
      rintro (i|i)
      · exact ⟨i,rfl⟩
      · exact i.elim
    obtain ⟨a,rfl⟩ := rename_surjective (R := ℂ) Sum.inl hi g
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have : I.IsPrime := Pid.isPrime μ Empty
  obtain ⟨d,g,hi,hg,hd⟩ := Geo.KrullAux.exists_noether ℂ B
  have ht := le_trdeg μ Empty
  change ((_ : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ B at ht
  rw [Geo.KrullAux.trdeg_eq_of_integral d g hi hg] at ht
  simp only [Fintype.card_empty, add_zero] at ht
  have hle : 2 * μ.size ≤ d := by exact_mod_cast ht
  refine le_trans ?_ (ringKrullDim_le_of_surjective f.toRingHom hf)
  rw [hd]
  exact_mod_cast hle

/-- The monomial-basis chart of length `n` has dimension `2n`. Its reduction
embeds into the generic configuration ring, a localization of the polynomial
ring on the `2n` ordered coordinates. Together with the lower bound this
proves the chart dimension in Fogarty's theorem (Haiman, Proposition 3.2.2). -/
theorem ringKrullDim_chart_eq (μ : YoungDiagram) :
    ringKrullDim (ChartRing μ) = ((2 * μ.size : ℕ) : WithBot ℕ∞) := by
  refine le_antisymm ?_ (ringKrullDim_chart_ge μ)
  let P := PRing μ Empty
  let B := KRing μ Empty
  let f := genericConfigurationChart μ
  let : Algebra.FinitePresentation P B := IsLocalization.Away.finitePresentation (gdet μ Empty)
  let : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S := P) inferInstance inferInstance
  have hp : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime _
  have h := affineDim_le_of_injective (k := ℂ) (A := ChartRing μ ⧸ RingHom.ker f.toRingHom)
    (B := B) (Ideal.kerLiftAlg f) (Ideal.kerLiftAlg_injective f)
  change ringKrullDim (ChartRing μ ⧸ RingHom.ker (genericConfigurationChart μ).toRingHom) ≤ ringKrullDim B at h
  rw [ker_genericConfigurationChart_eq_nilradical, ringKrullDim_reduction_eq] at h
  let e := IsLocalization.primeSpectrumOrderIso (Submonoid.powers (gdet μ Empty)) B
  have hloc : ringKrullDim B ≤ ringKrullDim P := Order.krullDim_le_of_strictMono
    (fun p => (e p).val) (fun _ _ hab => e.strictMono hab)
  refine (h.trans hloc).trans ?_
  rw [Geo.KrullAux.ringKrullDim_mvPolynomial_field]
  have hDir : Fintype.card Dir = 2 := rfl
  change ((Nat.card ((Dir × Cell μ) ⊕ Empty) : ℕ) : WithBot ℕ∞) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, hDir, Fintype.card_empty, add_zero]
  simp [Cell, YoungDiagram.size]

end
end UnionCorr.Isospectral
