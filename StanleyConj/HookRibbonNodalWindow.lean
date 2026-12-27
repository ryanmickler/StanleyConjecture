import StanleyConj.HookRibbonNodalComparison
import StanleyConj.HookRibbonBalance
import StanleyConj.UnionTangentCoordsChange
import StanleyConj.SmoothIsotropic
import StanleyConj.GenTangentConeClass

/-!
# The refined numerator of the union cone in tangent coordinates

Codex, *The union germ and both limit dimensions for an arbitrary hook*, `bdd_hook_germ.md` at
`52e4bc7`, Theorem 1, (2) and §§3–5. We combine the weighted window comparison, the hook chart
and rank reduction. We remove the ambient chart equations by cancellation before any evaluation. The result concerns the scheme ideal in the actual tangent space and retains
scalar dilation of the tangent cone. No equivariance for a larger torus is asserted.

The single-triple hypothesis `WGA.WindowGermTCwAt` can be supplied
by `WGA.windowGermTCw _ _ _ hle hs`. We isolate it because that
library proof uses the cited nested-chart irreducibility input
of `WGANested`. The deduction here is independent of that input.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial

local notation "χ" => UnionCorr.ex

variable {μ ν lam : YoungDiagram} {r l a b : ℕ}

/-- The weighted window identity in tangent coordinates. The left
factor includes the free variables with their prescribed character.
The right factor includes the change of basis of the skew module.
Both sides retain the total degree. -/
theorem intrinsic_window (A : TangentCoordinates μ ν lam)
    (hW : WGA.WindowGermTCwAt μ ν lam) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      (∑ j, χ (L j)) = tanChar μ + (1 - (1 - χ (wt2 1 0)) * (1 - χ (wt2 0 1)) *
        qChar μ.cells) * conj (qChar (skewCells μ lam)) ∧
      altSumM (refinedWeights (wA μ ν lam) + refinedWeights L)
        (kPoly A.weight A.coneIdeal) =
      altSumM ((vtWts μ ν lam).map addDeg + refinedWeights (glWt μ lam)) (kA μ ν lam) := by
  obtain ⟨L, e, hL, hch, he⟩ := hW
  refine ⟨L, hL, hch, ?_⟩
  have hσ : ∀ v, Sum.elim (wT μ ν lam) (glWt μ lam) v TBasis.deg = 0 := by
    rintro (i|j)
    exacts [wT_deg _ _ _ i, glWt_deg μ lam j]
  have hτ : ∀ v, Sum.elim (wA μ ν lam) L v TBasis.deg = 0 := by
    rintro (i|j)
    exacts [wA_deg _ _ _ i, hL j]
  have hx : refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)) =
      Sum.elim (wT' μ ν lam) (refineW TBasis.deg (glWt μ lam)) := by
    funext x
    cases x <;> rfl
  have hy : refineW TBasis.deg (Sum.elim (wA μ ν lam) L) =
      Sum.elim (refineW TBasis.deg (wA μ ν lam)) (refineW TBasis.deg L) := by
    funext x
    cases x <;> rfl
  have hj : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))
      (tangentConeIdeal ((Aideal μ ν lam).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hy]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ (TCA_homogeneous μ ν lam)
  have h := kclass_of_hilb_eq _ _ _ _
    (hilb_eq_of_isEquivariant _ _ (refineW_ne_zero _ hσ) (refineW_ne_zero _ hτ) _ _ hj e he)
  have hi := LinCone.tc_homogeneous μ ν lam
  have hp := isPositive_of_deg _ (refineW_deg _ hτ)
  rw [hy] at hp
  rw [hx, hy, TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim,
    tangentConeIdeal_map_rename_inl, tangentConeIdeal_map_rename_inl,
    kPoly_map_rename_inl _ _ (wT'_glWt_positive μ ν lam) _ hi,
    kPoly_map_rename_inl _ _ hp _ (TCA_homogeneous μ ν lam)] at h
  change altSumM (refinedWeights (wA μ ν lam) + refinedWeights L) (kTC μ ν lam) =
    altSumM (Finset.univ.val.map (wT' μ ν lam) + refinedWeights (glWt μ lam)) (kA μ ν lam) at h
  have ht : Finset.univ.val.map (wT' μ ν lam) =
      A.normalWeights + (vtWts μ ν lam).map addDeg := by
    rw [← A.weights_eq_vtWts, TangentCoordinates.normalWeights, tsub_add_cancel_of_le A.weights_le]
  rw [A.kTC_eq, ht, ← altSumM_add, add_comm _ A.normalWeights, add_assoc, altSumM_add,
    altSumM_add A.normalWeights] at h
  apply Isotropic.altSumM_injective A.normalWeights _ _ _ h
  · intro x hx'
    exact wT'_ne_zero μ ν lam x (Multiset.subset_of_le
      (Multiset.sub_le_self _ (Finset.univ.val.map A.weight)) hx')
  · exact altSumM_support_finite _ _ (kPoly_support_finite _ (isPositive_of_deg _ A.degree)
      _ A.homogeneous)
  · exact altSumM_support_finite _ _ (kA_finite μ ν lam)

/-- A single cancellation in the free abelian character lattice.
The two comparison identities and the weight balance determine the
actual numerator since all cancelled weights are nonzero. -/
theorem cancel_intrinsic {P L V G R E : Multiset (TBasis →₀ ℤ)}
    {f g h : (TBasis →₀ ℤ) → ℤ}
    (hw : altSumM (P + L) f = altSumM (V + G) g)
    (hm : altSumM R g = altSumM P h) (hb : V + G = L + R + E)
    (hn : ∀ x ∈ P + L, x ≠ 0)
    (hf : (Function.support f).Finite) (hh : (Function.support h).Finite) :
    f = altSumM E h := by
  apply Isotropic.altSumM_injective _ hn hf (altSumM_support_finite _ _ hh)
  rw [hw, hb, show L + R + E = L + E + R by abel, altSumM_add, hm, ← altSumM_add,
    ← altSumM_add, show L + E + P = P + L + E by abel]

/-- Equality of actual multisets of weights, including the free
character from the window. We lift the character identity
`rank_balance_char` before adding degree one to every variable. -/
theorem weight_balance (hle : ν ≤ lam) (hh : r = a + skewHEdges ν lam)
    (hv : l = b + skewVEdges ν lam) (hsq : NoSquare ν lam)
    (src : Fin (a + b + 1) ≃ SourceEnd ν lam) (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam)
    (L : Fin (2 * ν.size + (hookShape r l).size) → TBasis →₀ ℤ)
    (hch : (∑ j, χ (L j)) = tanChar ν + (1 - (1 - χ (wt2 1 0)) * (1 - χ (wt2 0 1)) *
        qChar ν.cells) * conj (qChar (skewCells ν lam))) :
    (vtWts ν (hookShape r l) lam).map addDeg + refinedWeights (glWt ν lam) =
      refinedWeights L +
        refinedWeights (Sum.elim (rankBlockData hh hv hsq src tgt).residual
          (rankBlockData hh hv hsq src tgt).smooth) + (hookNormalWts r l ν lam).map addDeg := by
  let D := rankBlockData hh hv hsq src tgt
  have hb : vtWts ν (hookShape r l) lam + Finset.univ.val.map (glWt ν lam) =
      Finset.univ.val.map L + Finset.univ.val.map (Sum.elim D.residual D.smooth) +
        hookNormalWts r l ν lam := by
    apply TSProof.multiset_eq_of_sum_ex
    have he {κ : Type} [Fintype κ] (v : κ → TBasis →₀ ℤ) :
        ((Finset.univ.val.map v).map χ).sum = ∑ i, χ (v i) := by
      rw [Multiset.map_map]
      rfl
    simp only [vtWts, Multiset.map_add, Multiset.sum_add, he, hch,
      TSProof.tangentWts_char, skew_gl_char]
    rw [Fintype.sum_sum_type]
    dsimp only [D, Sum.elim_inl, Sum.elim_inr]
    linear_combination rank_balance_char hh hv hsq src tgt hle
  have he := congrArg (Multiset.map addDeg) hb
  simp only [Multiset.map_add, Multiset.map_map] at he
  exact he

/-- Enumerate the skew cells in the order required to use the chart.
The comparison will be independent of this auxiliary order. -/
def skewOrder (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size) :
    Skew ν lam ≃ Fin (r + l + 1) :=
  (WGA.nonempty_cellEquiv hle hs).some.symm.trans (Fintype.equivFinOfCardEq (Data.card_cells r l))

/-- K-polynomial of the actual union tangent cone in tangent coordinates
from the single-triple window comparison for a skew shape without
2-by-2 squares with the indicated horizontal and vertical
edge counts. The product consists of the normal Euler factors and the
K-polynomial of the residual matrix tangent cone. Both use the physical
plane torus and an independent scalar dilation. This statement needs
neither a pivot fibre hypothesis nor a monomial degeneration. -/
theorem union_kPoly (A : TangentCoordinates ν (hookShape r l) lam)
    (hW : WGA.WindowGermTCwAt ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a + b + 1) ≃ SourceEnd ν lam)
    (tgt : Fin (a + b + 1) ≃ TargetEnd ν lam) :
    kPoly A.weight A.coneIdeal = altSumM ((hookNormalWts r l ν lam).map addDeg)
      (rankBlockData hh hv hsq src tgt).kResidual := by
  obtain ⟨L, hL, hch, hw⟩ := intrinsic_window A hW
  let ι := skewOrder hle hs
  have hm := hookModel_altSum (hookModelGen_holds ι) (rankReduction_holds ι hh hv hsq src tgt)
  apply cancel_intrinsic hw hm (weight_balance hle hh hv hsq src tgt L hch) _ _
    (rankBlockData hh hv hsq src tgt).finite
  · intro x hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact multiset_refine_ne_zero _ (wA_deg _ _ _) x hx
    · exact multiset_refine_ne_zero _ hL x hx
  · exact kPoly_support_finite _ (isPositive_of_deg _ A.degree) _ A.homogeneous

/-- Both endpoint sets have exactly `a+b+1` cells. Thus choosing the
orders in `union_kPoly` makes no extra assumption on the skew diagram.
This proof imposes no order by content. -/
theorem endpoint_orders (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) :
    Nonempty (Fin (a+b+1) ≃ SourceEnd ν lam) ∧ Nonempty (Fin (a+b+1) ≃ TargetEnd ν lam) := by
  classical
  let : Fintype (SourceEnd ν lam) := by unfold SourceEnd; infer_instance
  let : Fintype (TargetEnd ν lam) := by unfold TargetEnd; infer_instance
  have hc := Fintype.card_congr (skewOrder hle hs)
  have hS := Fintype.card_congr (colE hsq (Fintype.equivFin (SourceEnd ν lam)).symm)
  have hT := Fintype.card_congr (rowE hsq (Fintype.equivFin (TargetEnd ν lam)).symm)
  simp only [Blk, Fintype.card_sum, Fintype.card_fin] at hc hS hT
  constructor <;> rw [← Fintype.card_eq, Fintype.card_fin] <;> omega

end SymFun.HookRibbon.Nodal
