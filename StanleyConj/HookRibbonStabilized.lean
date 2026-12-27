import StanleyConj.HookRibbonStabilizedFree
import StanleyConj.HookRibbonNodalWindow
import StanleyConj.HookRibbonConeBasis

/-!
# The stabilized graded ring of the union tangent cone at a hook

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, Theorem 1 (2), §§2–5. We compose the
single-triple window comparison with the hook chart and rank reduction.
This gives a stabilized version of the product on scheme tangent cones
with the plane and scalar weights. We keep the change-of-basis variables
on the union side. The same free weights on the model side give the
isomorphism and the balance of ambient weights. No cancellation of
polynomial variables is used.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open Geo UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial

variable {μ ν lam : YoungDiagram} {r l a b : ℕ}

/-- Adding scalar degree one to each variable commutes with
concatenating the two lists of weights. -/
theorem refine_sum {B F : Type} (w : B → TBasis →₀ ℤ) (f : F → TBasis →₀ ℤ) :
    refineW TBasis.deg (Sum.elim w f) =
      Sum.elim (refineW TBasis.deg w) (refineW TBasis.deg f) := by
  funext i
  cases i <;> rfl

/-- The weighted window isomorphism in ambient tangent coordinates.
Restriction to tangent coordinates identifies the actual scheme cone
with the chart cone. Its inverse extends by the identity on the
change-of-basis variables. The window character is kept for the
subsequent weight balance. -/
theorem stabilized_window (A : TangentCoordinates μ ν lam)
    (hW : WGA.WindowGermTCwAt μ ν lam) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j .deg = 0) ∧
      (∑ j, UnionCorr.ex (L j)) = tanChar μ + (1 - (1 - UnionCorr.ex (wt2 1 0)) *
        (1 - UnionCorr.ex (wt2 0 1)) * qChar μ.cells) * conj (qChar (skewCells μ lam)) ∧
      ∃ e : (MvPolynomial (A.Coord ⊕ (Skew μ lam × Skew μ lam)) ℂ ⧸
            A.coneIdeal.map (rename Sum.inl)) ≃ₐ[ℂ]
          (MvPolynomial (ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size)) ℂ ⧸
            (tangentConeIdeal (Aideal μ ν lam)).map (rename Sum.inl)),
        IsEquivariant (Sum.elim A.weight (refineW TBasis.deg (glWt μ lam)))
          (Sum.elim (refineW TBasis.deg (wA μ ν lam)) (refineW TBasis.deg L)) e := by
  obtain ⟨c, hc⟩ := A.cone_equiv
  have hi : IsEquivariant A.weight (wT' μ ν lam) c.symm :=
    Characters.GradedQuotientEquiv.symm hc A.homogeneous
  obtain ⟨d, hd⟩ := equivariant_free hi (refineW TBasis.deg (glWt μ lam))
  unfold WGA.WindowGermTCwAt at hW
  rw [tangentConeIdeal_map_rename_inl, tangentConeIdeal_map_rename_inl, refine_sum] at hW
  simp only [refine_sum] at hW
  obtain ⟨L, e, hL, hch, he⟩ := hW
  exact ⟨L, hL, hch, d.trans e, isEquivariant_trans hd he⟩

/-- Indices of the smooth coordinates from the triangular changes
and the two block eliminations, followed by the free variables of
the window comparison. -/
abbrev StabilizedFree (ν : YoungDiagram) (r l a b : ℕ) :=
  (((Fin l ⊕ Fin r) ⊕ Fin ((r+l+1)^2 - (a+b+1)^2)) ⊕
    Fin (2 * ν.size + (hookShape r l).size))

/-- Both sets of free coordinates on the residual side retain the
original plane weights and receive scalar degree one. -/
def stabilizedWeights (D : BlockData r l a b ν lam)
    (L : Fin (2 * ν.size + (hookShape r l).size) → TBasis →₀ ℤ) :
    StabilizedFree ν r l a b → TBasis →₀ ℤ :=
  Sum.elim (refineW TBasis.deg D.smooth) (refineW TBasis.deg L)

/-- The hook chart followed by rank reduction after adjoining the
window variables. Reassociation places every free variable on the
right of the residual matrix coordinates. -/
theorem stabilized_model (ι : Skew ν lam ≃ Fin (r+l+1))
    (D : BlockData r l a b ν lam) (hr : RankReduction ι D)
    (L : Fin (2 * ν.size + (hookShape r l).size) → TBasis →₀ ℤ) :
    ∃ e : (MvPolynomial (ACoord ν (hookShape r l) lam ⊕
            Fin (2 * ν.size + (hookShape r l).size)) ℂ ⧸
          (tangentConeIdeal (Aideal ν (hookShape r l) lam)).map (rename Sum.inl)) ≃ₐ[ℂ]
        (MvPolynomial (YCoord (a+b+1) ⊕ StabilizedFree ν r l a b) ℂ ⧸
          (tangentConeIdeal (Yideal a b)).map (rename Sum.inl)),
      IsEquivariant (Sum.elim (refineW TBasis.deg (wA ν (hookShape r l) lam))
          (refineW TBasis.deg L))
        (Sum.elim (refineW TBasis.deg D.residual) (stabilizedWeights D L)) e := by
  obtain ⟨g, hg⟩ := hookModelGen_holds ι
  unfold RankReduction at hr
  rw [tangentConeIdeal_map_rename_inl, refine_sum] at hr
  obtain ⟨h, hh⟩ := hr
  obtain ⟨k, hk⟩ := equivariant_free (isEquivariant_trans hg hh) (refineW TBasis.deg L)
  obtain ⟨m, hm⟩ := equivariant_free_assoc (tangentConeIdeal (Yideal a b))
    (refineW TBasis.deg D.residual) (refineW TBasis.deg D.smooth) (refineW TBasis.deg L)
  exact ⟨k.trans m, isEquivariant_trans hk hm⟩

/-- Counting the two groups of smooth coordinates and the window
variables gives the dimension formula without truncated subtraction.
Only the sizes and the edge counts are needed. -/
theorem stabilized_card (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam) :
    Fintype.card (StabilizedFree ν r l a b) + ((a+b+1)^2+1) =
      Fintype.card (Skew ν lam × Skew ν lam) + 2*lam.size := by
  have hc := Fintype.card_congr (skewOrder hle hs)
  rw [Fintype.card_fin] at hc
  have hp := Nat.pow_le_pow_left (show a+b+1 ≤ r+l+1 by omega) 2
  simp only [StabilizedFree, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_prod, hc, ← pow_two, size_hookShape]
  rw [size_hookShape] at hs
  omega

/-- The stabilized ambient weights are the residual coordinates, the
same free variables as in the ring isomorphism and the hook normal
weights. This is equality with multiplicities in the full plane and
scalar grading. -/
theorem stabilized_weight_balance (A : TangentCoordinates ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a+b+1) ≃ SourceEnd ν lam)
    (tgt : Fin (a+b+1) ≃ TargetEnd ν lam)
    (L : Fin (2 * ν.size + (hookShape r l).size) → TBasis →₀ ℤ)
    (hch : (∑ j, UnionCorr.ex (L j)) = tanChar ν + (1 - (1 - UnionCorr.ex (wt2 1 0)) *
        (1 - UnionCorr.ex (wt2 0 1)) * qChar ν.cells) * conj (qChar (skewCells ν lam))) :
    Finset.univ.val.map A.weight + Finset.univ.val.map (refineW TBasis.deg (glWt ν lam)) =
      Finset.univ.val.map (refineW TBasis.deg (rankBlockData hh hv hsq src tgt).residual) +
        Finset.univ.val.map (stabilizedWeights (rankBlockData hh hv hsq src tgt) L) +
        (hookNormalWts r l ν lam).map addDeg := by
  have hw := weight_balance hle hh hv hsq src tgt L hch
  rw [← A.weights_eq_vtWts] at hw
  simp only [refinedWeights, refine_sum, TSProof.univ_val_map_sumElim] at hw
  rw [hw, stabilizedWeights, TSProof.univ_val_map_sumElim]
  abel

/-- The stabilized graded ring comparison for the union tangent cone
at a hook. The single-triple window isomorphism is the only chart
input. The same free coordinates realize the isomorphism, the size
formula and the weight balance. This holds also when either rank
is zero. It imposes no condition on the pivot fibre. -/
theorem union_stabilized (A : TangentCoordinates ν (hookShape r l) lam)
    (hW : WGA.WindowGermTCwAt ν (hookShape r l) lam)
    (hle : ν ≤ lam) (hs : lam.size = ν.size + (hookShape r l).size)
    (hh : r = a + skewHEdges ν lam) (hv : l = b + skewVEdges ν lam)
    (hsq : NoSquare ν lam) (src : Fin (a+b+1) ≃ SourceEnd ν lam)
    (tgt : Fin (a+b+1) ≃ TargetEnd ν lam) :
    ∃ (H : Type) (_ : Fintype H) (f : H → TBasis →₀ ℤ), (∀ i, f i .deg = 1) ∧
      Fintype.card H + ((a+b+1)^2+1) =
        Fintype.card (Skew ν lam × Skew ν lam) + 2*lam.size ∧
      Finset.univ.val.map A.weight + Finset.univ.val.map (refineW TBasis.deg (glWt ν lam)) =
        Finset.univ.val.map (refineW TBasis.deg (rankBlockData hh hv hsq src tgt).residual) +
          Finset.univ.val.map f + (hookNormalWts r l ν lam).map addDeg ∧
      ∃ e : (MvPolynomial (A.Coord ⊕ (Skew ν lam × Skew ν lam)) ℂ ⧸
            A.coneIdeal.map (rename Sum.inl)) ≃ₐ[ℂ]
          (MvPolynomial (YCoord (a+b+1) ⊕ H) ℂ ⧸
            (tangentConeIdeal (Yideal a b)).map (rename Sum.inl)),
        IsEquivariant (Sum.elim A.weight (refineW TBasis.deg (glWt ν lam)))
          (Sum.elim (refineW TBasis.deg (rankBlockData hh hv hsq src tgt).residual) f) e := by
  obtain ⟨L, hL, hch, e, he⟩ := stabilized_window A hW
  let ι := skewOrder hle hs
  let D := rankBlockData hh hv hsq src tgt
  obtain ⟨g, hg⟩ := stabilized_model ι D (rankReduction_holds ι hh hv hsq src tgt) L
  refine ⟨StabilizedFree ν r l a b, inferInstance, stabilizedWeights D L, ?_,
    stabilized_card hle hs hh hv, stabilized_weight_balance A hle hh hv hsq src tgt L hch,
    e.trans g, isEquivariant_trans he hg⟩
  rintro (i|j)
  · exact refineW_deg D.smooth D.smooth_deg i
  · exact refineW_deg L hL j

end SymFun.HookRibbon.Nodal
