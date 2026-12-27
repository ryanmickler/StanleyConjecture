import StanleyConj.HookRibbonNodalCharacter

/-!
# Scalar degree and the pivot weights in the hook comparison

The two matrix blocks admit a common degree one in the matrix character
lattice. The determinant relation of the germ fixes the two pivot
degrees as well. We compute the resulting obstruction and give a
circular K-polynomial comparison retaining independent cone dilation for
equal residual ranks. These are deductions from the weights in (9) of
Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, in the conventions of
`HookRibbonGerm`.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo Geo.PLem UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial Characters Circular

variable {ν lam : YoungDiagram} {r l a b p : ℕ}

/-- The matrix lattice functional making both matrix blocks linear.
It gives the loop character degree two. -/
def entryDegree (p : ℕ) : Wt p →+ ℤ :=
  chiOf fun v => match v with
    | .row _ => 1
    | .col _ => 0
    | .beta => 2

/-- The two matrices have degree one. The pivot degrees have opposite
corrections to degree one. -/
theorem entryDegree_wY (a b : ℕ) (i : YCoord (a+b+1)) :
    entryDegree _ (wY a b i) = match i with
      | .A _ _ | .B _ _ => 1
      | .U => (a : ℤ) - b + 1
      | .V => (b : ℤ) - a + 1 := by
  cases i <;> simp [entryDegree, wY, chiOf_tt, chiOf_bet] <;> ring

/-- Combine the physical endpoint weights with the matrix lattice
functional. The scalar degree is independent of the two plane degrees. -/
def circularTorus (R : BlockData r l a b ν lam) : Wt (a+b+1) →+ (TBasis →₀ ℤ) :=
  R.torus + (Finsupp.singleAddHom TBasis.deg).comp (entryDegree _)

/-- The refined weights on the matrix cone are induced by
`circularTorus` when the residual ranks agree. -/
theorem circularTorus_wY (R : BlockData r l a b ν lam) (hab : a = b) :
    (fun i => circularTorus R (wY a b i)) = refineW TBasis.deg R.residual := by
  funext i
  have he : entryDegree _ (wY a b i) = 1 := by
    rw [entryDegree_wY]
    cases i <;> simp [hab]
  simp only [circularTorus, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, he]
  rfl

/-- For balanced ranks the equality of the pivot fibre with the
circular scheme gives the entire residual numerator by restriction
from the circular matrix grading. No orientation is needed here. -/
theorem kResidual_eq_circular (R : BlockData r l a b ν lam) (hab : a = b)
    (hZ : PivotFibre a b) :
    R.kResidual = kPush (circularTorus R) wN (Zideal a b) := by
  have he := circularTorus_wY R hab
  have hp := isPositive_of_deg _ (refineW_deg _ R.residual_deg)
  rw [BlockData.kResidual, ← he,
    kPoly_comp _ _ (wY_positive a b) (by rwa [he]) _
      (isHomogeneousIdeal_tangentConeIdeal_self _ _ (Yideal_homogeneous a b))]
  unfold kPush
  rw [kPoly_tangentCone_Y_eq_Z (vRegular_of_pivotFibre hZ) hZ]

/-- The physical K-polynomial with independent cone dilation for a
balanced hook with the weighted window comparison is the product of the normal Euler factors and the
circular K-polynomial at the refined endpoint weights, assuming the
scheme equality of the pivot fibre. -/
theorem union_kPoly_circular (A : TangentCoordinates ν (hookShape r l) lam)
    (hW : WGA.WindowGermTCwAt ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a + b + 1) ≃ SourceEnd ν lam)
    (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam) (hab : a = b) (hZ : PivotFibre a b) :
    kPoly A.weight A.coneIdeal = altSumM ((hookNormalWts r l ν lam).map addDeg)
      (kPush (circularTorus (rankBlockData hh hv hsq src tgt)) wN (Zideal a b)) := by
  rw [union_kPoly A hW hle hs hh hv hsq src tgt, kResidual_eq_circular _ hab hZ]

end SymFun.HookRibbon.Nodal
