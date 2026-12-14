import StanleyConj.SmoothHornTangent
import StanleyConj.UnionChartComponent
import StanleyConj.UnionDimLowerBound

/-!
# Density of separated configurations in the disjoint union graph

The only geometric input of the Horn resolvent proof in §1 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026) is proved here. The chart
component computed in `UnionChartComponent` is the full reduced chart.
Consequently the irreducible graph in `UnionDimLowerBound` is the full
disjoint graph. Nonzero power-trace determinants in both coordinates cut
out a nonempty open subset with separately distinct abscissas and ordinates.
-/

open MvPolynomial Finset

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

open WGA UnionDim Isospectral

variable {μ ν lam ρ : YoungDiagram}

/-- Every complex chart point belongs to the component used in the
dimension bound. Its defining equations vanish on the generic configuration
and are therefore nilpotent in the chart ring. -/
theorem mem_component_of_chart {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z) :
    z ∈ W ρ := by
  apply mem_W.mpr
  intro f hf
  have hk : Ideal.Quotient.mk (chartIdeal ρ) f ∈
      RingHom.ker (genericConfigurationChart ρ).toRingHom := by
    exact Q_le_Pid ρ hf
  rw [ker_genericConfigurationChart_eq_nilradical] at hk
  obtain ⟨n, hn⟩ := hk
  rw [Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  have he : eval z (f ^ n) = 0 :=
    RingHom.mem_ker.mp ((chartIdeal_le_ker_aeval z).mpr hz hn)
  rw [map_pow] at he
  exact eq_zero_of_pow_eq_zero he

/-- The whole disjoint graph in the triple chart is irreducible in the
sense of the polynomial product test. Size matching supplies the bijection
between the output labels and the two sets of input labels. -/
theorem irreducible_graph (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    IsIrrSet (unionSet μ ν lam) := by
  have h : YT μ ν lam = unionSet μ ν lam := by
    ext z
    exact ⟨fun hz => hz.1,
      fun hz => ⟨hz, mem_component_of_chart hz.1, mem_component_of_chart hz.2.1⟩⟩
  rw [← h]
  exact isIrrSet_YT e

/-- The product of the two trace determinants, pulled back from the output
to the triple chart. Its nonvanishing forces both coordinate spectra to be
simple. -/
def separationPolynomial (μ ν lam : YoungDiagram) : Ambient μ ν lam :=
  (powerTraceMatrix (mulMat lam (output μ ν lam) .x)).det *
    (powerTraceMatrix (mulMat lam (output μ ν lam) .y)).det

/-- Evaluating the separation polynomial computes the trace determinants
of the two output multiplication matrices. -/
theorem eval_separationPolynomial (z : TVar μ ν lam → ℂ) :
    eval z (separationPolynomial μ ν lam) =
      (powerTraceMatrix (mulMat lam (comp3 z) .x)).det *
      (powerTraceMatrix (mulMat lam (comp3 z) .y)).det := by
  have hc : eval z ∘ output μ ν lam = comp3 z := funext fun _ => eval_X _
  simp only [separationPolynomial, map_mul, RingHom.map_det, map_powerTraceMatrix]
  simp only [RingHom.mapMatrix_apply, ChartNum.map_mulMat, hc]

/-- A chart point where both trace determinants are nonzero has the two
injective coordinate lists and the invertible evaluation matrix needed
for interpolation. -/
theorem separated_of_powerTrace {z : ChartVar lam → ℂ} (hz : IsChartPoint lam z)
    (hx : (powerTraceMatrix (mulMat lam z .x)).det ≠ 0)
    (hy : (powerTraceMatrix (mulMat lam z .y)).det ≠ 0) :
    ∃ P, Separated lam z P := by
  obtain ⟨P, hP⟩ := exists_orderedTrace hz
  have hix : Function.Injective (fun i => P i 0) :=
    injective_of_det_powerTraceMatrix_ne_zero hx fun j => by
      have he (i : Cell lam) : eval (P i) (ChartBasis.dirVar .x) = P i 0 := eval_X 0
      simpa only [map_pow, ChartBasis.ev_dirVar, he] using hP (ChartBasis.dirVar .x ^ j)
  have hiy : Function.Injective (fun i => P i 1) :=
    injective_of_det_powerTraceMatrix_ne_zero hy fun j => by
      have he (i : Cell lam) : eval (P i) (ChartBasis.dirVar .y) = P i 1 := eval_X 1
      simpa only [map_pow, ChartBasis.ev_dirVar, he] using hP (ChartBasis.dirVar .y ^ j)
  have hs := (hasOrderedSpectrum_pointIdeal_iff hz P).mpr ((charpoly_eq_iff_trace_eq hz P).mpr hP)
  have ha (j : Cell lam) : pointIdeal lam z ≤ RingHom.ker (eval (P j)) :=
    fun _ hf => (hs.isNilpotent_eval_of_mem hf j).eq_zero
  refine ⟨P, hix, hiy, ha, ?_⟩
  have he : evaluationMatrix lam P = (chartEvaluationMatrix P).transpose := by
    ext i j
    simp [evaluationMatrix, chartEvaluationMatrix, cellMono]
  rw [he, Matrix.det_transpose]
  by_cases h0 : (0, 0) ∈ lam.cells
  · exact (isUnit_det_chartEvaluationMatrix hz h0 P ha
      (fun _ _ h => hix (congrFun h 0))).ne_zero
  · let : IsEmpty (Cell lam) :=
      ⟨fun c => h0 (lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) c.2)⟩
    simp

/-- Simultaneous change of basis leaves the entire matrix of power traces
unchanged, since the trace of each power is unchanged. -/
theorem powerTrace_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (hA : IsUnit A.det) :
    powerTraceMatrix (A⁻¹ * B * A) = powerTraceMatrix B := by
  have hp (n : ℕ) : (A⁻¹ * B * A) ^ n = A⁻¹ * B ^ n * A := by
    induction n with
    | zero => rw [pow_zero, pow_zero, mul_one, Matrix.nonsing_inv_mul _ hA]
    | succ n ih => rw [pow_succ, ih, DimLB.conj_mul_conj A _ _ hA, pow_succ]
  ext i j
  simp only [powerTraceMatrix, Matrix.of_apply, hp,
    SmoothLag.trace_conj (Matrix.mul_nonsing_inv A hA)]

/-- A nonzero polynomial in finitely many variables has a nonzero value
at an assignment with all entries distinct. Multiply by the differences
of every pair of distinct variables before applying polynomial extensionality. -/
theorem exists_injective_eval {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι ℂ) (hf : f ≠ 0) :
    ∃ q : ι → ℂ, eval q f ≠ 0 ∧ Function.Injective q := by
  classical
  let d : MvPolynomial ι ℂ := ∏ i, ∏ j ∈ univ.erase i, (X i - X j)
  have hd : d ≠ 0 := prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (X_injective.ne (ne_of_mem_erase hj).symm)
  by_contra h
  apply mul_ne_zero hf hd
  apply MvPolynomial.funext
  intro q
  rw [map_mul, map_zero]
  by_cases hq : eval q f = 0
  · rw [hq, zero_mul]
  have hn : ¬Function.Injective q := fun ht => h ⟨q, hq, ht⟩
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hn
  have hv : eval q d = 0 := by
    unfold d
    rw [map_prod]
    refine prod_eq_zero (mem_univ i) ?_
    rw [map_prod]
    refine prod_eq_zero (mem_erase.mpr ⟨hne.symm, mem_univ j⟩) ?_
    rw [map_sub, eval_X, eval_X, hij, sub_self]
  rw [hv, mul_zero]

/-- Each coordinate of the generic output has distinct values at a
configuration with pairwise distinct parameters, so its power-trace
determinant is nonzero. -/
theorem powerTrace_zpt_ne_zero (q : DimLB.PVar lam Empty → ℂ)
    (hq : eval q (DimLB.gdet lam Empty) ≠ 0) (hi : Function.Injective q) (d : Dir) :
    (powerTraceMatrix (mulMat lam (zpt lam q) d)).det ≠ 0 := by
  have hu : IsUnit (Ea lam q).det := by
    rw [← eval_gdet]
    exact isUnit_iff_ne_zero.mpr hq
  rw [mulMat_zpt q hq, powerTrace_conjugate _ _ hu, Da_eq]
  apply det_powerTraceMatrix_diagonal_ne_zero
  intro i j hij
  exact (Prod.mk.inj (Sum.inl.inj (hi hij))).2

/-- The simultaneous open condition on the two power traces is nonempty
on the graph of disjoint union. -/
theorem exists_separated_graph (e : Cell lam ≃ Cell μ ⊕ Cell ν) :
    ∃ z ∈ unionSet μ ν lam, eval z (separationPolynomial μ ν lam) ≠ 0 := by
  obtain ⟨q, hq, hi⟩ := exists_injective_eval (Gpoly e) (Gpoly_ne_zero e)
  refine ⟨ztrip e q, ztrip_mem_unionSet e hq, ?_⟩
  rw [eval_Gpoly] at hq
  have hl := left_ne_zero_of_mul (left_ne_zero_of_mul hq)
  rw [eval_separationPolynomial]
  exact mul_ne_zero (powerTrace_zpt_ne_zero q hl hi .x) (powerTrace_zpt_ne_zero q hl hi .y)

/-- The disjoint graph with both coordinates separately distinct is dense
in the whole union chart for any size-matched triple. This discharges the
density hypothesis in the Horn inequalities and tangent obstruction. -/
theorem graphDensity (hs : lam.size = μ.size + ν.size) : GraphDensity μ ν lam := by
  have hcard : Fintype.card (Cell lam) = Fintype.card (Cell μ ⊕ Cell ν) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
    exact hs
  let e := Fintype.equivOfCardEq hcard
  intro f hf
  have hp : ∀ z ∈ unionSet μ ν lam, eval z (f * separationPolynomial μ ν lam) = 0 := by
    intro z hz
    rw [map_mul]
    by_cases he : eval z (separationPolynomial μ ν lam) = 0
    · rw [he, mul_zero]
    rw [eval_separationPolynomial] at he
    obtain ⟨P, hP⟩ := separated_of_powerTrace hz.2.2.1
      (left_ne_zero_of_mul he) (right_ne_zero_of_mul he)
    rw [hf z hz P hP, zero_mul]
  obtain ⟨w, hw, hw'⟩ := exists_separated_graph e
  apply mem_vanishingIdeal_iff.mpr
  exact (irreducible_graph e f _ hp).resolve_right (fun h => hw' (h w hw))

/-- The complete family of Horn inequalities holds at a monomial union
point of matching sizes. The input row sets may include padded rows. -/
theorem horn_inequality (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ) :
    width k lam γ ≤ width k μ α + width k ν β :=
  horn_of_onUnion (graphDensity hs) hon h

/-- The relative translation is excluded from the tangent space of a
size-matched monomial union point by any tight Horn inequality with
nonzero weighted difference. -/
theorem tangent_obstruction (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ)
    (he : width k lam γ = width k μ α + width k ν β)
    (hw : ν.size * width k μ α ≠ μ.size * width k ν β) :
    relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0 :=
  relativeX_not_tangent (graphDensity hs) hon h he hw

end UnionCorr.StanleySmooth.Horn
