import StanleyConj.HookRibbonPoint
import StanleyConj.WindowMac

/-!
# From the two hook isomorphisms to the K-polynomial of the window

Codex, `bdd_hook_germ.md` §§2–5, (6), (8)–(10), at `52e4bc7` (13 December 2026). We state two
isomorphisms of tangent cones at a single point: the hook model `HookModelGen` (the union tangent
cone is that of the matrix chart (9)) and the rank reduction `RankReduction` (the tangent cone of
the chart is that of `Y_{a,b}` times an affine space). `HookModelGen` is proved in
`HookRibbonNodalComparison` as `hookModelGen_holds`. `RankReduction` is proved in `HookRibbonRank`
as `rankReduction_holds`, for the block data `rankBlockData`. Their composite gives the following
comparison with all ambient Euler factors in the degree-refined grading.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo UnionCorr Window StairTC MvPolynomial

variable {r l a b : ℕ} {ν lam : YoungDiagram}

/-- Coefficients of the triangular changes `x-C(y)` and `y-D(X)` in (6).
The two strict degree bounds allow an empty list on either side. -/
def chartChanges (r l : ℕ) : Fin l ⊕ Fin r → TBasis →₀ ℤ :=
  Sum.elim (fun j => wt2 1 (-(j.val : ℤ))) (fun i => wt2 (-(i.val : ℤ)) 1)

/-- The tangent cone of the unreduced matrix chart at the skew point
with both coordinate changes zero. -/
def chartCone (ι : Skew ν lam ≃ Fin (r+l+1)) :
    Ideal (MvPolynomial (YCoord (r+l+1) ⊕ (Fin l ⊕ Fin r)) ℂ) :=
  tcAt ((Yideal r l).map (rename Sum.inl)) (Sum.elim (yPoint ι) 0)

/-- The plane weights in the unreduced chart. -/
def chartWeights (ι : Skew ν lam ≃ Fin (r+l+1)) :
    YCoord (r+l+1) ⊕ (Fin l ⊕ Fin r) → TBasis →₀ ℤ :=
  Sum.elim (fun m => skewHom ι (wY r l m)) (chartChanges r l)

/-- The hook model at the given ordering. The tangent cone of the graph of the
annihilator at the hook point is equivariantly isomorphic to that of
the chart (9), including its free coordinate changes and total degree.
Proved as `hookModelGen_holds` in `HookRibbonNodalComparison`. -/
def HookModelGen (ι : Skew ν lam ≃ Fin (r+l+1)) : Prop :=
  ∃ e : (MvPolynomial (ACoord ν (hookShape r l) lam) ℂ ⧸
        tangentConeIdeal (Aideal ν (hookShape r l) lam)) ≃ₐ[ℂ]
      (MvPolynomial _ ℂ ⧸ chartCone ι),
    IsEquivariant (refineW TBasis.deg (wA ν (hookShape r l) lam))
      (refineW TBasis.deg (chartWeights ι)) e

/-- The skew boxes giving a basis for the residual source of `A`:
no outgoing horizontal arrow and no incoming vertical arrow. -/
def SourceEnd (ν lam : YoungDiagram) :=
  {c : Skew ν lam // step .x c.val ∉ skewCells ν lam ∧
    ∀ d : Skew ν lam, step .y d.val ≠ c.val}

/-- The skew boxes giving a basis for the residual target of `A`:
no outgoing vertical arrow and no incoming horizontal arrow. -/
def TargetEnd (ν lam : YoungDiagram) :=
  {c : Skew ν lam // step .y c.val ∉ skewCells ν lam ∧
    ∀ d : Skew ν lam, step .x d.val ≠ c.val}

/-- The data of the reduced block. The endpoint orderings and the
weights of the free block entries are part of the data. -/
structure BlockData (r l a b : ℕ) (ν lam : YoungDiagram) where
  horizontal : r = a + skewHEdges ν lam
  vertical : l = b + skewVEdges ν lam
  square : NoSquare ν lam
  source : Fin (a+b+1) ≃ SourceEnd ν lam
  target : Fin (a+b+1) ≃ TargetEnd ν lam
  free : Fin ((r+l+1)^2 - (a+b+1)^2) → TBasis →₀ ℤ
  degree : ∀ j, free j TBasis.deg = 0

namespace BlockData

variable (D : BlockData r l a b ν lam)

/-- The map on characters at the endpoints in §5. -/
def torus : Wt (a+b+1) →+ (TBasis →₀ ℤ) :=
  matrixHom (fun i => cellWt (D.source i).val.val) (fun i => cellWt (D.target i).val.val)

/-- The restricted weights of the reduced matrix and pivot coordinates. -/
def residual (m : YCoord (a+b+1)) := D.torus (wY a b m)

/-- The original coordinate changes together with the smooth parameters
from the two block eliminations. -/
def smooth := Sum.elim (chartChanges r l) D.free

/-- All residual weights have zero total-degree part before refinement. -/
theorem residual_deg (m : YCoord (a+b+1)) : D.residual m TBasis.deg = 0 := by
  have hd (x : Wt (a+b+1)) : D.torus x TBasis.deg = 0 := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single v k =>
      cases v <;> simp [torus, matrixHom, Finsupp.linearCombination_single, cellWt, wt2, dirWt]
  exact hd _

/-- The free factors also have zero total-degree part before refinement. -/
theorem smooth_deg (v) : D.smooth v TBasis.deg = 0 := by
  rcases v with (i | j) | k
  · exact wt2_deg _ _
  · exact wt2_deg _ _
  · exact D.degree k

/-- The restricted tangent cone is homogeneous after adding total degree. -/
theorem homogeneous : IsHomogeneousIdeal (refineW TBasis.deg D.residual)
    (tangentConeIdeal (Yideal a b)) :=
  isHomogeneousIdeal_tangentConeIdeal _ _ D.residual_deg _
    (isHomogeneousIdeal_comp _ D.torus _ (Yideal_homogeneous a b))

/-- The K-polynomial of the reduced tangent cone with endpoint weights
and total degree. -/
def kResidual := kPoly (refineW TBasis.deg D.residual) (tangentConeIdeal (Yideal a b))

/-- The refined grading gives finite support for the residual numerator. -/
theorem finite : (Function.support D.kResidual).Finite :=
  kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ D.residual_deg)) _ D.homogeneous

end BlockData

/-- The rank reduction at the given ordering, stabilized by the original changes of
coordinates. The free weights are supplied with the block data. It is proved for the block data
`rankBlockData` as `rankReduction_holds` in `HookRibbonRank`. -/
def RankReduction (ι : Skew ν lam ≃ Fin (r+l+1)) (D : BlockData r l a b ν lam) : Prop :=
  ∃ e : (MvPolynomial _ ℂ ⧸ chartCone ι) ≃ₐ[ℂ]
      (MvPolynomial (YCoord (a+b+1) ⊕ ((Fin l ⊕ Fin r) ⊕ Fin ((r+l+1)^2 - (a+b+1)^2))) ℂ ⧸
        tangentConeIdeal ((Yideal a b).map (rename Sum.inl))),
    IsEquivariant (refineW TBasis.deg (chartWeights ι))
      (refineW TBasis.deg (Sum.elim D.residual D.smooth)) e

variable {ι : Skew ν lam ≃ Fin (r+l+1)} {D : BlockData r l a b ν lam}

/-- `HookModelGen` and `RankReduction` imply a K-polynomial comparison for the actual window.
The Euler factors of the smooth coordinates remain on the left. All
factors include total degree, even those trivial on the plane torus. -/
theorem hookModel_altSum (hm : HookModelGen ι) (hr : RankReduction ι D) :
    altSumM (refinedWeights (Sum.elim D.residual D.smooth)) (kA ν (hookShape r l) lam) =
      altSumM (refinedWeights (wA ν (hookShape r l) lam)) D.kResidual := by
  obtain ⟨e, he⟩ := hm
  obtain ⟨f, hf⟩ := hr
  have hd : ∀ i, Sum.elim D.residual D.smooth i TBasis.deg = 0 := by
    rintro (i | j)
    exacts [D.residual_deg i, D.smooth_deg j]
  have hw : refineW TBasis.deg (Sum.elim D.residual D.smooth) =
      Sum.elim (refineW TBasis.deg D.residual) (refineW TBasis.deg D.smooth) := by
    funext i
    cases i <;> rfl
  have hj : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim D.residual D.smooth))
      (tangentConeIdeal ((Yideal a b).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hw]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ D.homogeneous
  have h := hilb_eq_of_isEquivariant _ _ (refineW_ne_zero _ (wA_deg _ _ _))
    (refineW_ne_zero _ hd) _ _ hj (e.trans f) (isEquivariant_trans he hf)
  have hk : D.kResidual = kPoly (refineW TBasis.deg (Sum.elim D.residual D.smooth))
      (tangentConeIdeal ((Yideal a b).map (rename Sum.inl))) := by
    have hp := isPositive_of_deg _ (refineW_deg _ hd)
    rw [hw] at hp
    rw [tangentConeIdeal_map_rename_inl, hw, kPoly_map_rename_inl _ _ hp _ D.homogeneous]
    rfl
  rw [hk, kA, kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM,
    ← altSumM_add, ← altSumM_add, h]
  unfold refinedWeights
  rw [add_comm]

end SymFun.HookRibbon
