import StanleyConj.GenKTTCollisionPath
import StanleyConj.GenKTTColumnTrace
import StanleyConj.UnionCycleLocus

/-!
# The normalized output trace along the collision path

Section 2 of `notes/geometric_ktt/horn_separation.md`, proof of the lemma after (3). The function u
is the trace of multiplication by y on the output, divided by the output size of the moving child.
We prove that u has horizontal weight zero and vertical weight one, and that at parameter s of the
collision path it has the value s. It follows that u is one at the disjoint point, where s = 1.
Multiplying a union equation by a power of u therefore changes its vertical weight and leaves its
differential at the disjoint point unchanged. `GenKTTHomogeneousLift` uses this.
-/

noncomputable section

namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth.Horn Isospectral

variable {T A B : Triple} {z : T.V → ℂ}

/-- The trace polynomial of the ordinate is the trace of the generic
y-matrix, as a polynomial on the ambient chart. -/
private theorem chartTracePolynomial_y (ρ : YoungDiagram) :
    chartTracePolynomial ρ (X 1) = (genMat ρ .y).trace := by
  rw [chartTracePolynomial, MvPolynomial.map_X, MvPolynomial.X, ChartBasis.evalPair_monomial]
  simp

/-- The interior columns of multiplication by y have zero diagonal, so
the trace is exactly the sum of the diagonal border coordinates. -/
private theorem eval_chartTracePolynomial_y {ρ : YoungDiagram} (x : ChartVar ρ → ℂ) :
    eval x (chartTracePolynomial ρ (X 1)) = (tanMat ρ .y x).trace := by
  rw [chartTracePolynomial_y, Matrix.trace, map_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, genMat, mulMat, WGA.tanMat_apply]
  split
  · exact eval_X _
  · simp [step, Prod.ext_iff]

/-- At the disjoint point `z`, the trace of multiplication by y on the output of `T` is the output
size of the moving child `A`. The trace is the sum of the traces on the two child outputs. Each cell
of the output of `A` contributes one, since `A` is at ordinate one, and each cell of the output of
`B` contributes zero. -/
theorem JoinPoint.output_trace_y (J : JoinPoint T A B A.displaced 0 z) :
    (tanMat T.2.2 .y (comp3 z)).trace = (A.2.2.size : ℂ) := by
  have hf : rename (Sum.inr ∘ Sum.inr) (chartTracePolynomial T.2.2 (X 1)) -
      (rename Sum.inl (chartTracePolynomial A.2.2 (X 1)) +
        rename (Sum.inr ∘ Sum.inl) (chartTracePolynomial B.2.2 (X 1))) ∈
        unionIdeal A.2.2 B.2.2 T.2.2 :=
    cycleAdditionIdeal_le_unionIdeal _ _ _ (Ideal.subset_span ⟨X 1, rfl⟩)
  have he := mem_vanishingIdeal_iff.mp hf _ J.lam
  simp only [aeval_eq_eval, map_sub, map_add, eval_rename, eval_chartTracePolynomial_y,
    sub_eq_zero] at he
  change (tanMat T.2.2 .y (comp3 z)).trace =
    (tanMat A.2.2 .y (comp3 A.displaced)).trace + (tanMat B.2.2 .y 0).trace at he
  rw [he, map_zero, Matrix.trace_zero, add_zero]
  have hb : Move.move ![0, 1] (comp3 A.displaced) = 0 := congrArg comp3 A.displaced_back
  simpa [Matrix.diagonal_one, Fintype.card_coe, YoungDiagram.size] using
    columnTrace_move (P := ![0, 1]) rfl hb (fun _ => 1)

/-- The polynomial u of Section 2: the trace of multiplication by y on the output of `T`, divided by
the output size of the moving child `A`. We use it when this size is positive. Its value on the
collision path is the parameter (`JoinPoint.eval_clock_collision`). -/
def Triple.clock (T A : Triple) : MvPolynomial T.V ℂ :=
  C (A.2.2.size : ℂ)⁻¹ * rename (Sum.inr ∘ Sum.inr) (chartTracePolynomial T.2.2 (X 1))

/-- The output coordinate at a diagonal y-border entry has weight ε₂. -/
private theorem output_diagonal_weight (T : Triple) (i : Cell T.2.2)
    (hi : step .y i.val ∉ T.2.2.cells) :
    T.w (.inr (.inr ⟨(.y, i, i), hi⟩)) = Finsupp.single .e2 (1 : ℤ) := by
  change chartWt T.2.2 ⟨(.y, i, i), hi⟩ = _
  simp [chartWt, dirWt]

/-- The polynomial `T.clock A` is homogeneous of weight ε₂, that is, of horizontal weight zero and
vertical weight one. It is a multiple of the sum of the diagonal border coordinates of the output
y-matrix, and each of these coordinates has weight ε₂. -/
theorem Triple.clock_homogeneous (T A : Triple) :
    (T.clock A).IsWeightedHomogeneous (wT T.1 T.2.1 T.2.2) (Finsupp.single .e2 (1 : ℤ)) := by
  rw [Triple.clock, chartTracePolynomial_y, Matrix.trace, map_sum]
  apply IsWeightedHomogeneous.C_mul
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  simp only [Matrix.diag_apply, genMat, mulMat]
  split
  · rename_i hi
    let c : ChartVar T.2.2 := ⟨(.y, i, i), hi⟩
    change (rename (Sum.inr ∘ Sum.inr) (X c) : MvPolynomial T.V ℂ).IsWeightedHomogeneous T.w _
    rw [rename_X]
    rw [← output_diagonal_weight T i hi]
    exact isWeightedHomogeneous_X ℂ T.w (.inr (.inr c))
  · simp only [step, Prod.ext_iff, Nat.left_eq_add, one_ne_zero, false_and, ite_false, map_zero]
    exact isWeightedHomogeneous_zero _ _ _

/-- The polynomial `T.clock A` has the value one at the disjoint point `z`, if the output of the
moving child `A` is not empty. -/
theorem JoinPoint.eval_clock (J : JoinPoint T A B A.displaced 0 z) (ha : 0 < A.2.2.size) :
    eval z (T.clock A) = 1 := by
  rw [Triple.clock, map_mul, eval_C, eval_rename, eval_chartTracePolynomial_y]
  change (A.2.2.size : ℂ)⁻¹ * (tanMat T.2.2 .y (comp3 z)).trace = 1
  rw [J.output_trace_y, inv_mul_cancel₀ (by exact_mod_cast ha.ne')]

/-- At every parameter `s` of the collision path the polynomial `T.clock A` has the value `s`, if
the output of the moving child `A` is not empty. This includes the monomial point at `s = 0`. -/
theorem JoinPoint.eval_clock_collision (J : JoinPoint T A B A.displaced 0 z)
    (ha : 0 < A.2.2.size) (s : ℂ) : eval (T.collision z s) (T.clock A) = s := by
  calc
    _ = s * eval z (T.clock A) := by
      simp only [Triple.clock, map_mul, eval_C, eval_rename, eval_chartTracePolynomial_y]
      rw [mul_left_comm s]
      congr 1
      rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, WGA.tanMat_apply]
      split
      · rename_i hi
        let c : T.V := .inr (.inr ⟨(.y, i, i), hi⟩)
        change s ^ (T.w c .e2).toNat * z c = s * z c
        have hw : T.w c = Finsupp.single .e2 (1 : ℤ) := output_diagonal_weight T i hi
        simp [hw]
      · rw [mul_zero]
    _ = s := by rw [J.eval_clock ha, mul_one]

/-- If the output of the moving child is not empty, there is a polynomial of weight ε₂ with value
one at the disjoint point `z`. These are the two properties of u used in `GenKTTHomogeneousLift`.
The proof does not use the horizontal fixedness of `z`. -/
theorem JoinPoint.exists_clock (J : JoinPoint T A B A.displaced 0 z)
    (_hz : XFixedTriple z) (ha : 0 < A.2.2.size) :
    ∃ f : MvPolynomial T.V ℂ,
      f.IsWeightedHomogeneous (wT T.1 T.2.1 T.2.2) (Finsupp.single .e2 (1 : ℤ)) ∧
      eval z f = 1 :=
  ⟨T.clock A, T.clock_homogeneous A, J.eval_clock ha⟩

end UnionCorr.KTT
end
