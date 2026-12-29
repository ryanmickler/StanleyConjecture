import StanleyConj.DolegaMoving
import StanleyConj.DolegaRefinementBinary
import StanleyConj.UnionSpectrumBaseChange
import StanleyConj.UnionCycleStrata

/-!
# The equations of an ordered cover at a tuple of points

This file is the first step of the comparison over pairwise different shifts in §3 of
`notes/macdonald_cumulants/schur_positivity.md`. It evaluates the ideal of the ordered cover of the
family (2) at a tuple of points of the plane over a ring, one point for each label.

The number of labels is arbitrary at first. If the evaluated ideal is contained in a prime, the
points are the ordered spectrum of the family modulo that prime. The degree of the characteristic
polynomial then shows that the number of labels is the number of cells of the inputs.
-/

open MvPolynomial UnionCorr UnionCorr.Isospectral Dolega.Refinement
open scoped Classical

namespace Dolega.Moving.Comparison
noncomputable section

set_option maxSynthPendingDepth 6

variable {ι L K R : Type} [CommRing R] [Algebra ℂ R]
variable (lam : ι → YoungDiagram) (B : Finset ι) (u : ι → R)

/-- The ideal of the ordered cover of the family (2) for the inputs in B, evaluated at the points v.
The number of labels is arbitrary. -/
def equations [Finite L] (v : L → Fin 2 → R) : Ideal R := by
  let := Fintype.ofFinite L
  exact (orderedSpectrumFibreIdeal (Rows.rowSum lam B) L (Rows.chartMap lam B u)).map
    (eval (fun w => v w.1 w.2))

/-- The evaluated ideal does not depend on the enumeration of the labels. -/
theorem equations_def [Fintype L] (v : L → Fin 2 → R) :
    equations lam B u v =
      (orderedSpectrumFibreIdeal (Rows.rowSum lam B) L (Rows.chartMap lam B u)).map
        (eval (fun w => v w.1 w.2)) := by
  unfold equations
  rw [Subsingleton.elim (Fintype.ofFinite L) ‹Fintype L›]

omit [Algebra ℂ R] in
/-- Renaming the variables and then evaluating is evaluation at the restricted tuple. -/
theorem map_rename_eval (I : Ideal (MvPolynomial K R)) (j : K → L) (x : L → R) :
    (I.map (rename j)).map (eval x) = I.map (eval (x ∘ j)) := by
  change (I.map (rename j).toRingHom).map (eval x) = _
  rw [Ideal.map_map, show (eval x).comp (rename j).toRingHom = eval (x ∘ j) from
    RingHom.ext (eval_rename j x)]

/-- A bijection of the labels does not change the evaluated ideal. -/
theorem reindex [Finite L] [Finite K] (v : L → Fin 2 → R) (e : K ≃ L) :
    equations lam B u (v ∘ e) = equations lam B u v := by
  let := Fintype.ofFinite L
  let := Fintype.ofFinite K
  rw [equations_def, equations_def, ← map_rename_orderedSpectrumFibreIdeal e, map_rename_eval]
  rfl

/-- A prime Q contains the evaluated ideal exactly when the points modulo Q are the ordered spectrum
of the family modulo Q. The radical in the definition of the ordered cover is harmless here because
R/Q is a domain. -/
theorem equations_le_iff [Fintype L] (v : L → Fin 2 → R) (Q : Ideal R) [Q.IsPrime] :
    equations lam B u v ≤ Q ↔
      HasOrderedSpectrum (Rows.movingIdeal lam B (Ideal.Quotient.mk Q ∘ u))
        (fun l => Ideal.Quotient.mk Q ∘ v l) := by
  let μ := Rows.rowSum lam B
  let p := Rows.chartMap lam B u
  let q := Ideal.Quotient.mkₐ ℂ Q
  let t := (aeval (R := R) (fun w : L × Fin 2 => v w.1 w.2)).restrictScalars ℂ
  let f : OrderedChartRing μ L →ₐ[ℂ] R ⧸ Q := q.comp (t.comp (mapAlgHom p))
  let z := orderedChartCoordinates μ L
  have hz : f.toRingHom ∘ z.1 = (chartHomEquiv μ (q.comp p)).1 := by
    funext i
    change q (eval (fun w : L × Fin 2 => v w.1 w.2)
      (MvPolynomial.map p.toRingHom (C (Ideal.Quotient.mk _ (X i))))) = q (p _)
    rw [MvPolynomial.map_C, eval_C]
    rfl
  have hx : (fun l => f.toRingHom ∘ orderedChartPoints μ L l) =
      (fun l => Ideal.Quotient.mk Q ∘ v l) := by
    funext l i
    change q (eval (fun w : L × Fin 2 => v w.1 w.2)
      (MvPolynomial.map p.toRingHom (X (l,i)))) = q (v l i)
    rw [MvPolynomial.map_X, eval_X]
  have hr := (RingHom.ker_isPrime f.toRingHom).isRadical
  rw [equations_def, Ideal.map_le_iff_le_comap, orderedSpectrumFibreIdeal,
    Ideal.map_le_iff_le_comap]
  have hker : Q = RingHom.ker q.toRingHom :=
    Ideal.ext fun x => Ideal.Quotient.eq_zero_iff_mem.symm
  conv_lhs => rw [hker]
  change (orderedChartSpectrumIdeal μ L).radical ≤ RingHom.ker f.toRingHom ↔ _
  rw [hr.radical_le_iff, show orderedChartSpectrumIdeal μ L =
    spectrumIdeal z.1 z.2 (orderedChartPoints μ L) from rfl,
    spectrumIdeal_le_ker_iff_baseChange f, hz, hx]
  change HasOrderedSpectrum (chartFamilyEquiv μ (q.comp (Rows.chartMap lam B u))).1 _ ↔ _
  rw [Rows.comp_chartMap, Rows.chartFamilyEquiv_chartMap]
  rfl

/-- If a prime contains the evaluated ideal, the number of labels is the number of cells of the
inputs in B. -/
theorem count [Finite L] {v : L → Fin 2 → R} {Q : Ideal R} [Q.IsPrime]
    (h : equations lam B u v ≤ Q) : Nat.card L = (Rows.rowSum lam B).size := by
  let := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, ← ((equations_le_iff lam B u v Q).mp h).finrank_eq,
    Rows.size_rowSum]
  exact Rows.finrank_planeQuotient _ _ _

omit [Algebra ℂ R] in
/-- If the inputs in B have no cells, their plane ideal is the unit ideal. -/
theorem empty_plane (h : (Rows.rowSum lam B).size = 0) :
    Rows.movingIdeal lam B u = ⊤ := by
  have : IsEmpty (Cell (Rows.rowSum lam B)) :=
    Fintype.card_eq_zero_iff.mp ((Fintype.card_coe _).trans h)
  exact Ideal.Quotient.subsingleton_iff.mp (Rows.basis lam B u).repr.injective.subsingleton

/-- With no labels and no cells the evaluated ideal is zero over a domain. This agrees with the
convention for empty charts. -/
theorem empty_equations [Finite L] [IsEmpty L] [IsDomain R] (v : L → Fin 2 → R)
    (h : (Rows.rowSum lam B).size = 0) : equations lam B u v = ⊥ := by
  let := Fintype.ofFinite L
  rw [eq_bot_iff, equations_le_iff, hasOrderedSpectrum_empty_iff]
  exact empty_plane lam B _ h

/-- If an ideal Q contains the evaluated ideal, each point satisfies the equations of the plane
family modulo Q. -/
theorem supported_at [Finite L] {v : L → Fin 2 → R} {Q : Ideal R}
    (h : equations lam B u v ≤ Q) (l : L) :
    Rows.movingIdeal lam B u ≤ Q.comap (eval (v l)) := by
  let := Fintype.ofFinite L
  have hi := chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal (Rows.chartMap lam B u) l
  rw [Rows.chartFamilyEquiv_chartMap] at hi
  intro x hx
  have hm := h (Ideal.mem_map_of_mem (eval (fun w : L × Fin 2 => v w.1 w.2)) (hi hx))
  change eval _ (rename (Prod.mk l) x) ∈ Q at hm
  rw [eval_rename] at hm
  exact hm

end
end Dolega.Moving.Comparison
