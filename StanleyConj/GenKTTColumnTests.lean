import StanleyConj.GenKTTColumn
import StanleyConj.GenKTTColumnOrder
import StanleyConj.GenKTTColumnRows
import StanleyConj.GenKTTColumnTrace
import StanleyConj.GenKTTColumnWeights

/-!
# Separation tests that move the input columns

This module treats (4) in §3 of `notes/geometric_ktt/horn_separation.md` when the output stays at
its monomial ideal. A motion of the columns of the two inputs with total velocity zero gives a
separation test (`columnTest`). The direction of every separation test at a terminal triple is
tangent to the union. A tight Horn inequality with positive index coefficient therefore gives a
linear identity for the selected input rows (`Triple.terminal.column_balance`).

For one column of `μ` and one column of `ν` the identity compares the parts of the two columns in
selected rows with their full heights (`Triple.terminal.selectedHeight_mul`). It gives no
information if one of the inputs is empty. The proportionality of the selection in all three
diagrams is `Triple.terminal.proportional` in `GenKTTProportion`, which also moves the output
columns.
-/

noncomputable section
namespace UnionCorr.KTT

open MvPolynomial WGA StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow
open Window.AidealAux

variable {μ ν lam : YoungDiagram} {k : ℕ} {α β γ : YoungDiagram}

/-- The separation test whose direction moves the input columns with partial sums `f` and `g` and
keeps the output at its monomial point. The total velocity of the two inputs must be zero. This
makes the linear form vanish at every common vertical translate of the monomial triple. -/
def columnTest (μ ν lam : YoungDiagram) (f g : ℕ → ℂ)
    (hf : f 0 = 0) (hg : g 0 = 0) (ht : columnTotal μ f + columnTotal ν g = 0) :
    SeparationTest μ ν lam where
  direction := Sum.elim (columnShift μ f) (Sum.elim (columnShift ν g) 0)
  form := inputForm μ ν lam f g
  ambient := mem_vT.mpr ⟨columnShift_mem μ f hf, columnShift_mem ν g hg, Submodule.zero_mem _⟩
  pairing z hz := by
    obtain ⟨h₁,h₂,-⟩ := mem_vT.mp hz
    change symp μ (columnShift μ f) (comp1 z) + symp ν (columnShift ν g) (comp2 z) -
      symp lam 0 (comp3 z) = _
    rw [symp_columnShift μ f hf h₁, symp_columnShift ν g hg h₂, symp]
    simp only [map_zero, zero_mul, sub_zero, Matrix.trace_zero]
    rfl
  invariant := inputForm_scale _ f g
  punctual z _ P hP hz := by
    have h₁ : Move.move P (comp1 z) = 0 := funext fun i => congrFun hz (.inl i)
    have h₂ : Move.move P (comp2 z) = 0 := funext fun i => congrFun hz (.inr (.inl i))
    exact (congrArg₂ (· + ·)
      (columnTrace_move hP h₁ (fun j => f (j+1) - f j))
      (columnTrace_move hP h₂ (fun j => g (j+1) - g j))).trans
      ((mul_add _ _ _).symm.trans ((congrArg (P 1 * ·) ht).trans (mul_zero _)))

/-- At a terminal triple, let a tight Horn inequality with positive index coefficient select rows of
the three diagrams. Let the input columns move with partial sums `f` and `g` and total velocity
zero. Then the sum of `f` over the lengths of the selected rows of `μ`, plus the sum of `g` over
those of `ν`, is zero. This is (4) with fixed output. The proof evaluates the row relations over
the dual numbers. -/
theorem Triple.terminal.column_balance (ht : Triple.terminal (μ,ν,lam))
    (hi : Indices k lam.length α β γ) (he : width k lam γ = width k μ α + width k ν β)
    (f g : ℕ → ℂ) (hf : f 0 = 0) (hg : g 0 = 0)
    (htot : columnTotal μ f + columnTotal ν g = 0) :
    (∑ i : Fin k, f (μ.rowLen (rows k α i))) +
      ∑ i : Fin k, g (ν.rowLen (rows k β i)) = 0 := by
  let D := columnTest μ ν lam f g hf hg htot
  let φ := dualAt D.direction
  have hφ := dualAt_union ht.2.2.1 (ht.2.2.2 D)
  have h0 : φ ∘ output μ ν lam = 0 := by
    funext i
    rw [Function.comp_apply, output, dualAt_X]
    exact TrivSqZeroExt.inr_zero _
  have h₁ : φ ∘ first μ ν lam =
      (fun q => TrivSqZeroExt.inr (columnShift μ f q) : ChartVar μ → DualNumber ℂ) := by
    funext i
    rw [Function.comp_apply, first, dualAt_X]
    rfl
  have h₂ : φ ∘ second μ ν lam =
      (fun q => TrivSqZeroExt.inr (columnShift ν g q) : ChartVar ν → DualNumber ℂ) := by
    funext i
    rw [Function.comp_apply, second, dualAt_X]
    rfl
  obtain ⟨F,hF⟩ := column_rows f hf (columnShift μ f) (fun _ => rfl)
  obtain ⟨G,hG⟩ := column_rows g hg (columnShift ν g) (fun _ => rfl)
  have hv := nextCoeff_of_tight (graphDensity ht.2.1) φ (algebraMap ℚ (DualNumber ℂ))
    hφ h0 hi he (fun i => F (rows k α i)) (fun i => G (rows k β i))
    (fun i => by rw [map_rowRelation, h₁]; exact (hF _).2.2.2)
    (fun i => by rw [map_rowRelation, h₂]; exact (hG _).2.2.2)
    (fun _ => (hF _).1) (fun _ => (hG _).1)
    (fun _ => (hF _).2.1) (fun _ => (hG _).2.1)
  simp only [fun i => (hF i).2.2.1, fun i => (hG i).2.2.1,
    Finset.sum_neg_distrib, ← neg_add, neg_eq_zero] at hv
  have hz : TrivSqZeroExt.inrHom ℂ ℂ ((∑ i : Fin k, f (μ.rowLen (rows k α i))) +
      ∑ i : Fin k, g (ν.rowLen (rows k β i))) = 0 := by
    rw [map_add, map_sum, map_sum]
    exact hv
  exact congrArg TrivSqZeroExt.snd hz

/-- At a terminal triple, let a tight Horn inequality with positive index coefficient select rows of
the three diagrams. If a column of `μ` has height `m` and `a` of its cells lie in selected rows, and
a column of `ν` has height `n` and `b` of its cells lie in selected rows, then `a n = b m`. Either
column may be empty. -/
theorem Triple.terminal.selectedHeight_mul (ht : Triple.terminal (μ,ν,lam))
    (hi : Indices k lam.length α β γ) (he : width k lam γ = width k μ α + width k ν β)
    (j l : ℕ) :
    selectedHeight k μ α j * ν.colLen l = selectedHeight k ν β l * μ.colLen j := by
  have h := ht.column_balance hi he (prefixColumn j (ν.colLen l))
    (prefixColumn l (-(μ.colLen j : ℂ))) (by simp [prefixColumn]) (by simp [prefixColumn])
    (by rw [columnTotal_prefixColumn, columnTotal_prefixColumn]; ring)
  rw [sum_prefixColumn, sum_prefixColumn, mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
  exact_mod_cast h

end UnionCorr.KTT
