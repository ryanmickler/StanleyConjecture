import StanleyConj.DolegaRowsCRT

/-!
# The shift parameters

This file fixes the base of the family in §2, (2), of
`notes/macdonald_cumulants/schur_positivity.md`. There are d + 1 inputs, numbered from 0. Input 0
has shift zero, and the shifts of the others are the d variables of a polynomial ring over ℂ. The
shifts are pairwise different polynomials, so the product of their differences is nonzero and
defines a dense open set.
-/

noncomputable section

namespace Dolega.Rows

open MvPolynomial UnionCorr

variable {d : ℕ} {κ : Type*}

/-- The first shift is fixed at zero. Each later input has its own variable. -/
def shift (d : ℕ) : Fin (d + 1) → MvPolynomial (Fin d) ℂ :=
  Fin.cases (motive := fun _ => MvPolynomial (Fin d) ℂ) 0 X

/-- The first shift vanishes identically. -/
@[simp] theorem shift_zero : shift d 0 = 0 := rfl

/-- The input after index i has horizontal shift the i-th variable. -/
@[simp] theorem shift_succ (i : Fin d) : shift d i.succ = X i := rfl

/-- Different inputs have distinct shifts as polynomials, including the fixed first one. -/
theorem shift_injective : Function.Injective (shift d) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · rw [shift_zero, shift_succ] at h
    exact (X_ne_zero _ h.symm).elim
  · simp at h
  · rw [shift_succ, shift_succ] at h
    exact congrArg Fin.succ (X_injective h)

/-- At the origin of the base all shifts are zero. -/
theorem constantCoeff_shift : constantCoeff ∘ shift d = 0 := by
  funext i
  cases i using Fin.cases <;> simp

/-- Setting all shift parameters to zero gives the sum diagram's monomial
ideal as an equality of ideals in the complex plane. -/
theorem origin (lam : Fin (d + 1) → YoungDiagram) (B : Finset (Fin (d + 1))) :
    Ideal.map (MvPolynomial.map constantCoeff) (movingIdeal lam B (shift d)) =
      pointIdeal (rowSum lam B) (0 : ChartVar (rowSum lam B) → ℂ) := by
  rw [map_movingIdeal, constantCoeff_shift, movingIdeal_zero]

/-- For disjoint groups of inputs the product of the differences is a nonzero polynomial, since the
shifts are pairwise different polynomials. -/
theorem crossProduct_shift_ne_zero [Fintype κ] [DecidableEq κ]
    {G : κ → Finset (Fin (d + 1))} (hd : Pairwise fun a b => Disjoint (G a) (G b)) :
    crossProduct G (shift d) ≠ 0 := by
  unfold crossProduct
  refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb =>
    Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr (shift_injective.ne fun hij =>
    Finset.disjoint_left.mp (hd (Finset.mem_erase.mp hb).1.symm) hi (hij.symm ▸ hj))

end Dolega.Rows
