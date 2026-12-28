import StanleyConj.GenKTTGrading

/-!
# Empty factors in Geometric KTT

Equation (1) in §1 of `notes/geometric_ktt/gktt_weights.md` identifies the
tangent cone of a triple with the product of those of its two factors, in
simultaneous coordinates. We prove it when one factor is the empty triple and
the other is the original triple T. The same ambient coordinates are used for T
as the parent and as the factor, so the weights of the plane torus agree and
the two cone ideals are equal. The triple T is arbitrary: it need not lie on the
union, and its sizes need not match.
-/

open MvPolynomial Geo SymFun

noncomputable section
namespace UnionCorr.KTT

/-- The three empty Hilbert charts have no variables and no equations.
Their tangent space has the empty coordinate basis. -/
private def emptyAmbient : Ambient (⊥, ⊥, ⊥) where
  Coord := Empty
  weight := isEmptyElim
  degree := fun i => isEmptyElim i
  restrict := rename isEmptyElim
  lift := rename isEmptyElim
  presentation := by
    refine ⟨fun i => isEmptyElim i, ?_, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
    simp [chartIdealT, PsiProofs.chartIdeal_bot, PsiProofs.tangentConeIdeal_bot]

/-- The unique chart point belongs to the disjoint union graph. Every
polynomial in the empty chart is constant, so the union ideal and hence
the scheme tangent cone ideal are zero. -/
private theorem emptyAmbient_coneIdeal : emptyAmbient.coneIdeal = ⊥ := by
  have hz : (0 : TVar ⊥ ⊥ ⊥ → ℂ) ∈ unionSet ⊥ ⊥ ⊥ := by
    have hp : IsChartPoint ⊥ (0 : ChartVar ⊥ → ℂ) := Matrix.ext fun i _ => isEmptyElim i
    refine ⟨hp, hp, hp, ?_, ?_⟩
    · rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), top_sup_eq]
    · simp only [pointIdeal_eq_top_of_isEmpty (μ := ⊥), inf_idem]
  have hu : unionIdeal ⊥ ⊥ ⊥ = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    have he := mem_vanishingIdeal_iff.mp hf 0 hz
    rw [eq_C_of_isEmpty f, aeval_eq_eval, eval_C] at he
    rw [Ideal.mem_bot, eq_C_of_isEmpty f, he, map_zero]
  rw [TangentCoordinates.coneIdeal, hu, PsiProofs.tangentConeIdeal_bot, Ideal.map_bot]

/-- Every triple T has simultaneous coordinates for its splitting into T and
the empty triple, in this order. -/
theorem splitCoordinates_empty_right (T : Triple) :
    Nonempty (SplitCoordinates T T (⊥, ⊥, ⊥)) := by
  obtain ⟨A⟩ := TangentCoordinates.nonempty T.1 T.2.1 T.2.2
  refine ⟨⟨A, A, emptyAmbient, Equiv.sumEmpty A.Coord Empty, ?_, ?_⟩⟩
  · rw [prodIdeal, emptyAmbient_coneIdeal, Ideal.map_bot, sup_bot_eq]
    exact Ideal.comap_symm (renameEquiv ℂ (Equiv.sumEmpty A.Coord Empty).symm).toRingEquiv
  · exact Sum.rec (fun _ => rfl) (fun i => Empty.elim i)

/-- Every triple T has simultaneous coordinates for its splitting into the
empty triple and T, in this order. -/
theorem splitCoordinates_empty_left (T : Triple) :
    Nonempty (SplitCoordinates T (⊥, ⊥, ⊥) T) := by
  obtain ⟨A⟩ := TangentCoordinates.nonempty T.1 T.2.1 T.2.2
  refine ⟨⟨A, emptyAmbient, A, Equiv.emptySum Empty A.Coord, ?_, ?_⟩⟩
  · rw [prodIdeal, emptyAmbient_coneIdeal, Ideal.map_bot, bot_sup_eq]
    exact Ideal.comap_symm (renameEquiv ℂ (Equiv.emptySum Empty A.Coord).symm).toRingEquiv
  · exact Sum.rec (fun i => Empty.elim i) (fun _ => rfl)

end UnionCorr.KTT
