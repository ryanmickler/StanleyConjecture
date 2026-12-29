import StanleyConj.DolegaEndpointsBlocks
import StanleyConj.DolegaEndpointsFrames

/-!
# The character of the fibre at the origin

This file proves `Dolega.Moving.OriginComparison`, the character of the fibres of (3) in
`notes/macdonald_cumulants/schur_positivity.md` at the origin. For every tuple of shapes and every
permutation of the labels, the joint trace with the scaling is `Dolega.originTrace`, the average
over allocations of the products of the characters of Haiman's fibres.

With `StanleyConj.DolegaEndpoints` this leaves only the representations for the Schur functions,
which `StanleyConj.DolegaEndpointsSchur` constructs.
-/

namespace Dolega.Moving
noncomputable section
open Classical Equiv Endpoints Refinement UnionCorr.Isospectral

variable {d : ℕ} (lam : Fin (d + 1) → YoungDiagram) (π : Setoid (Fin (d + 1)))

/-- The merged diagram of the inputs in a block. -/
abbrev merged (B : Quotient π) := Rows.rowSum lam (members π B)

/-- An enumeration of the labels of each block of an allocation. -/
def enumerate (a : Allocation (input lam) π) :
    Frame (fun B => Fin (merged lam π B).size) a := fun B =>
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, allocation_size])

/-- The definition of `Dolega.allocationTrace` for any enumerations of the finite sets in it. -/
theorem allocationTrace_expansion {J D : Type} [Fintype J] [Fintype D]
    (s : J → YoungDiagram) (t : PlaneTorus) (g : Perm D)
    [e : Fintype (Labels s ≃ D)] [f : Fintype (BlockGroup s)] [δ : DecidableEq (Perm D)] :
    allocationTrace s t g =
      (Fintype.card (BlockGroup s) : ℂ)⁻¹ *
        ∑ w : Labels s ≃ D, ∑ h : BlockGroup s,
          if w.permCongr (Perm.sigmaCongrRight h) = g then blockTrace s t h else 0 := by
  let e' : Fintype (Labels s ≃ D) := by clear e f δ; infer_instance
  let f' : Fintype (BlockGroup s) := by clear e f δ; infer_instance
  let δ' : DecidableEq (Perm D) := by clear e f δ; infer_instance
  rw [Subsingleton.elim e e', Subsingleton.elim f f', Subsingleton.elim δ δ']
  rfl

/-- The sum over the allocations fixed by a permutation is `Dolega.allocationTrace`. -/
theorem average_of_frames {I D L : Type} [Fintype D] {c : L → I} {π : Setoid I}
    [Fintype (Quotient π)] [Fintype (Allocation c π)]
    (s : Quotient π → YoungDiagram) (t : PlaneTorus) (d : D ≃ L) (g : Perm D)
    (u : ∀ a : Allocation c π, Fixes a (d.permCongr g) → ℂ)
    (ref : ∀ a : Allocation c π, Frame (fun i => Fin (s i).size) a)
    (hu : ∀ a (e : Frame (fun i => Fin (s i).size) a) (hk : Fixes a (d.permCongr g)),
      blockTrace s t (fun i => (e i).symm.permCongr (hk.perm i)) = u a hk) :
    (∑ a, if h : Fixes a (d.permCongr g) then u a h else 0) = allocationTrace s t g := by
  let _ (a : Allocation c π) : Fintype (Frame (fun i => Fin (s i).size) a) :=
    Fintype.ofEquiv (BlockGroup s)
      (Equiv.piCongrRight fun i => Equiv.equivCongr (Equiv.refl _) (ref a i))
  rw [allocationTrace_expansion]
  exact Frame.average d g ref (blockTrace s t) u hu

/-- The sum over the fixed allocations of the products of the characters of the fibres is
`Dolega.originTrace`. -/
theorem allocationCounting_holds (φ : QQt →+* ℂ) : AllocationCounting φ := by
  intro d lam π g
  let _ : Fintype (Allocation (input lam) π) := Fintype.ofFinite _
  let k := (labelEquiv lam).permCongr g
  refine average_of_frames (c := input lam) (π := π) (merged lam π) (plane φ)
    (labelEquiv lam) g (fun a (hk : Fixes a k) => fixedCharacter lam φ π a hk)
    (enumerate lam π) ?_
  intro a e hk
  unfold blockTrace fixedCharacter
  apply Finset.prod_congr rfl
  intro B _
  exact orderedMonomialFibreCharacter_relabel (merged lam π B) (e B).symm (plane φ) (hk.perm B)

/-- The character of the fibres of the algebras (3) at the origin. The joint trace of the scaling
and a permutation is `Dolega.originTrace`. The algebras are finite and flat by Haiman's Theorem 1,
which the library admits. -/
theorem originComparison_holds (φ : QQt →+* ℂ) : OriginComparison φ :=
  originComparison_of_allocationCounting (allocationCounting_holds φ)

/-- The traces required by `ReferenceTraces`, for every embedding φ. -/
theorem referenceTraces_holds (φ : QQt →+* ℂ) : ReferenceTraces φ :=
  referenceTraces_of_originComparison (originComparison_holds φ)

/-- The graded form of (4), `EndpointGradings`, follows from `SchurGenerators`. -/
theorem endpointGradings_of_schurGenerators (φ : QQt →+* ℂ) (hs : SchurGenerators) :
    EndpointGradings φ :=
  endpointGradings_of_referenceTraces (referenceTraces_holds φ) hs

end
end Dolega.Moving
