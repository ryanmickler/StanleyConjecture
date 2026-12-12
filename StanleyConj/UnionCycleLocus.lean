import StanleyConj.UnionFibreExt

/-!
# Trace equations for the cycle-addition locus

Theorem F.1, Step 2 of the union correspondence note uses the closed locus
where the output Hilbert–Chow cycle is the sum of the input cycles. Here its
equations live in the same triple-chart polynomial ring as `unionIdeal`.
Haiman, arXiv:math/0010246v2, Proposition 3.2.3 and the discussion of
equation (18), identifies the multiplicities measured by these traces.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

variable {μ ν lam : YoungDiagram}

/-- The polynomial in the chart coordinates obtained by tracing a plane polynomial
at the two universal multiplication matrices, in the monomial order used by `evalPair`. -/
def chartTracePolynomial (μ : YoungDiagram) (f : Plane) : MvPolynomial (ChartVar μ) ℂ :=
  (evalPair (genMat μ .x) (genMat μ .y) (MvPolynomial.map C f)).trace

/-- At a chart point the trace polynomial computes the trace of multiplication
by `f` on its plane quotient. -/
theorem eval_chartTracePolynomial {z : ChartVar μ → ℂ} (hz : IsChartPoint μ z) (f : Plane) :
    eval z (chartTracePolynomial μ f) = (ChartBasis.ev hz f).trace := by
  let t := eval z
  have hmat (d : Dir) : t.mapMatrix (genMat μ d) = mulMat μ z d := by
    rw [genMat, map_mulMat]
    congr 1
    exact funext fun i => eval_X i
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    change _ = (evalPair _ _ (monomial d a)).trace
    simp only [chartTracePolynomial, MvPolynomial.map_monomial,
      ChartBasis.evalPair_monomial, Matrix.trace_smul, smul_eq_mul, map_mul, eval_C]
    congr 1
    rw [AddMonoidHom.map_trace]
    change (t.mapMatrix ((_ ^ _) * (_ ^ _))).trace = _
    rw [map_mul, map_pow, map_pow, hmat, hmat]
  | add f g hf hg =>
    simpa only [chartTracePolynomial, map_add, ChartBasis.evalPair_add, Matrix.trace_add]
      using congrArg₂ (· + ·) hf hg

/-- Over any complex algebra, specializing the universal trace of a plane monomial
gives its scalar coefficient times the multiplication trace of the monic monomial.
This lets the complex trace equations test cycles over extension fields. -/
theorem aeval_chartTracePolynomial_monomial {R : Type*} [CommRing R] [Algebra ℂ R]
    (ρ : YoungDiagram) (q : ChartRing ρ →ₐ[ℂ] R) (d : Fin 2 →₀ ℕ) (a : ℂ) :
    aeval (R := ℂ) (chartHomEquiv ρ q).1 (chartTracePolynomial ρ (monomial d a)) =
      algebraMap ℂ R a * (ChartBasis.ev (chartHomEquiv ρ q).2 (monomial d (1 : R))).trace := by
  let g := aeval (R := ℂ) (chartHomEquiv ρ q).1
  have hmat (v : Dir) : g.toRingHom.mapMatrix (genMat ρ v) = mulMat ρ (chartHomEquiv ρ q).1 v := by
    rw [genMat, map_mulMat]
    congr 1
    exact funext fun i => aeval_X _ i
  change g (evalPair (genMat ρ .x) (genMat ρ .y) (MvPolynomial.map C (monomial d a))).trace =
    _ * (evalPair _ _ (monomial d (1 : R))).trace
  simp only [MvPolynomial.map_monomial, ChartBasis.evalPair_monomial, Matrix.trace_smul,
    smul_eq_mul, map_mul, one_smul, g, aeval_C]
  congr 1
  rw [AddMonoidHom.map_trace]
  change (g.toRingHom.mapMatrix ((_ ^ _) * (_ ^ _))).trace = _
  rw [map_mul, map_pow, map_pow, hmat, hmat]

/-- The equations of cycle addition in the ambient triple chart. A test polynomial
contributes the trace on the output minus the two traces on the inputs. -/
def cycleAdditionIdeal (μ ν lam : YoungDiagram) : Ideal (MvPolynomial (TVar μ ν lam) ℂ) :=
  Ideal.span (Set.range fun f : Plane =>
    rename (Sum.inr ∘ Sum.inr) (chartTracePolynomial lam f) -
    (rename Sum.inl (chartTracePolynomial μ f) + rename (Sum.inr ∘ Sum.inl) (chartTracePolynomial ν f)))

/-- For chart points the common zero set of the trace equations is exactly the
cycle-addition locus, including multiplicities at shared support points. -/
theorem mem_zeroLocus_cycleAdditionIdeal_iff {z : TVar μ ν lam → ℂ}
    (h₁ : IsChartPoint μ (comp1 z)) (h₂ : IsChartPoint ν (comp2 z)) (h : IsChartPoint lam (comp3 z)) :
    z ∈ zeroLocus ℂ (cycleAdditionIdeal μ ν lam) ↔
      chartSupportCycle ((chartHomEquiv lam).symm ⟨comp3 z, h⟩) =
      chartSupportCycle ((chartHomEquiv μ).symm ⟨comp1 z, h₁⟩) +
      chartSupportCycle ((chartHomEquiv ν).symm ⟨comp2 z, h₂⟩) := by
  have hs {ρ : YoungDiagram} {w : ChartVar ρ → ℂ} (hw : IsChartPoint ρ w) (f : Plane) :
      ((chartSupportCycle ((chartHomEquiv ρ).symm ⟨w, hw⟩)).map fun P => eval P f).sum =
        eval w (chartTracePolynomial ρ f) := by
    rw [sum_eval_chartSupportCycle, Equiv.apply_symm_apply, eval_chartTracePolynomial hw]
  rw [cycleAdditionIdeal, zeroLocus_span]
  change (∀ g ∈ Set.range _, aeval z g = 0) ↔ _
  simp only [Set.forall_mem_range, aeval_eq_eval, map_add, map_sub, eval_rename, sub_eq_zero]
  constructor
  · intro he
    apply cycle_eq_of_sum_eval_eq
    intro f
    rw [Multiset.map_add, Multiset.sum_add, hs h, hs h₁, hs h₂]
    exact he f
  · intro he f
    have he' := congrArg (fun S : Multiset (Fin 2 → ℂ) => (S.map fun P => eval P f).sum) he
    rw [Multiset.map_add, Multiset.sum_add, hs h, hs h₁, hs h₂] at he'
    exact he'

/-- Every trace-addition equation belongs to the defining ideal of the union
correspondence. The Chinese remainder decomposition gives cycle addition on
the disjoint graph, so its equations vanish on the whole graph closure. -/
theorem cycleAdditionIdeal_le_unionIdeal (μ ν lam : YoungDiagram) :
    cycleAdditionIdeal μ ν lam ≤ unionIdeal μ ν lam := by
  intro g hg z hz
  obtain ⟨h₁, h₂, h, hc, he⟩ := hz
  apply ((mem_zeroLocus_cycleAdditionIdeal_iff h₁ h₂ h).mpr ?_) g hg
  obtain ⟨P, hP⟩ := exists_orderedTrace h₁
  obtain ⟨Q, hQ⟩ := exists_orderedTrace h₂
  have hL := (hasOrderedSpectrum_pointIdeal_iff h₁ P).mpr ((charpoly_eq_iff_trace_eq h₁ P).mpr hP)
  have hR := (hasOrderedSpectrum_pointIdeal_iff h₂ Q).mpr ((charpoly_eq_iff_trace_eq h₂ Q).mpr hQ)
  have hT := hL.inf hR (Ideal.isCoprime_iff_sup_eq.mpr hc)
  rw [← he] at hT
  have ht := (charpoly_eq_iff_trace_eq h (Sum.elim P Q)).mp
    ((hasOrderedSpectrum_pointIdeal_iff h _).mp hT)
  apply cycle_eq_of_sum_eval_eq
  intro f
  simp only [Multiset.map_add, Multiset.sum_add, sum_eval_chartSupportCycle, Equiv.apply_symm_apply]
  rw [ht, Fintype.sum_sum_type, hP, hQ]
  rfl

end
end UnionCorr.Isospectral
