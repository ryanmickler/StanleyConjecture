import StanleyConj.MacdonaldFlowChainCharacter

/-!
# Physical balance for the component grading

The character comparison of §4 of
`notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026). First keep the extra labels, then use the mixed hooks
to recover the physical ambient weights.
-/

noncomputable section
open Finset Geo UnionCorr UnionCorr.Window UnionCorr.StairTC
open MacdonaldFlow.Cone MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component
open Classical

variable {μ ν lam : YoungDiagram} {ι : Type}

/-- Cancel the common chain character in the two rectangle identities. -/
theorem cancel_levels {M : Type} [AddCommMonoid M] [IsCancelAdd M]
    {D P H J X U E Z : M} (hd : D + P = H + J) (ht : X + (U + E) = Z + H) :
    D + P + Z = J + U + X + E := by
  rw [hd]
  calc
    _ = Z + H + J := by ac_rfl
    _ = _ := by rw [← ht]; ac_rfl

/-- Direct slots and the commutator account for all three vertical corrections. -/
theorem joint_levels (μ ν lam : YoungDiagram) :
    let a := labels ν lam
    let N := normals μ ν lam a
    directJoint ν lam (μ.colLen 1) + N.high.map joint +
      (matrixLabels a (wt2 1 1)).map joint =
    (N.missing + N.orbitDual).map joint + (matrixLabels a (wt2 1 0)).map joint +
      ((centralizer ν lam a).map areaDual).map joint := by
  let : DecidableEq (Gap ν lam → ℤ) := Classical.decEq _
  intro a N
  have ht := trace_levels a
  have h := congrArg (Multiset.map areaDual) (tsub_add_cancel_of_le (centralizer_le_vertical a))
  rw [Multiset.map_add] at h
  rw [← h] at ht
  have hr := congrArg (Multiset.map joint)
    (cancel_levels (direct_levels a (μ.colLen 1)) ht)
  simp only [Multiset.map_add,Multiset.map_map] at hr ⊢
  unfold N normals
  dsimp only
  rw [Multiset.map_map]
  exact hr

/-- Matrix entries forget to the prescribed endomorphism weights. -/
theorem matrix_plane (a : Fin (growingColumns ν lam) → ι → ℤ) [Fintype ι] (d : Weight) :
    ((matrixLabels a d).map joint).map plane = (endWeights ν lam d).map addDeg := by
  have h : univ.val.map (fun p : Skew ν lam × Skew ν lam =>
      d + cellWt p.1.val - cellWt p.2.val) = endWeights ν lam d := by
    rw [slots_sum,endWeights,slots_sum,Fintype.sum_prod_type,sum_product]
    rw [← sum_coe_sort (Windowing.skew ν lam)]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_coe_sort (Windowing.skew ν lam)]
    rfl
  rw [← h,matrixLabels,Multiset.map_map,Multiset.map_map,Multiset.map_map]
  congr 1
  funext p
  ext b
  rfl

/-- Forgetting the component labels restores the full mixed hooks. -/
theorem nested_plane (μ ν lam : YoungDiagram) :
    let a := labels ν lam
    (((centralizer ν lam a).map areaDual).map joint).map plane +
      ((normals μ ν lam a).nested.map joint).map plane =
    (mixedWeights ν lam).map addDeg := by
  intro a
  have he := congrArg (Multiset.map addDeg)
    (add_tsub_cancel_of_le (centralizer_le_mixed ν lam a))
  rw [Multiset.map_add,Multiset.map_map] at he
  unfold normals
  simp only [Multiset.map_map]
  convert he using 2 <;> congr 1 <;> funext p <;> ext b <;> rfl

namespace WindowSplit
variable {A : TangentCoordinates μ ν lam} {D : ConeGrading A (TBasis ⊕ Gap ν lam)}
    (W : WindowSplit D)

/-- Tangent slots of the framed product before the commutator equations. -/
def raw : Multiset ((TBasis ⊕ Gap ν lam) →₀ ℤ) :=
  (tangentWts μ).map (trivialWeight (Gap ν lam) ∘ addDeg) + verticalJoint μ ν lam +
    univ.val.map (trivialWeight (Gap ν lam) ∘ refineW .deg W.L) +
    (matrixLabels (labels ν lam) (wt2 1 0)).map joint

/-- Separate the nested normals from the terms in the commutator calculation. -/
theorem target_eq :
    let a := labels ν lam
    let N := normals μ ν lam a
    W.target + (matrixLabels a (wt2 1 1)).map joint =
      (N.missing + N.orbitDual).map joint + W.raw +
      ((centralizer ν lam a).map areaDual).map joint + N.nested.map joint := by
  intro a N
  unfold target raw
  dsimp only
  rw [Multiset.map_add]
  have he := joint_levels μ ν lam
  dsimp only at he
  rw [show ∀ (c p t y d l z : Multiset ((TBasis ⊕ Gap ν lam) →₀ ℤ)),
      c + p + t + y + d + l + z = d + p + z + (t + y + l + c) by
        intros; ac_rfl,he]
  ac_rfl

/-- Restriction of the framed tangent slots to plane characters. -/
theorem raw_plane :
    W.raw.map plane =
    (tangentWts μ + weights (yWeight ν lam) + weights W.L +
      endWeights ν lam (wt2 1 0)).map addDeg := by
  unfold raw
  simp only [Multiset.map_add,matrix_plane]
  unfold weights verticalJoint
  simp only [Multiset.map_map]
  congr 1
  congr 1
  · congr 1
    · congr 1; funext v; ext b; rfl
    · congr 1; funext p; ext b; rfl
  · congr 1; funext i; ext b; rfl

/-- The window character and the two centralizer inclusions prove
physical balance for every splitting, independently of the pivot choice. -/
theorem physicalBalance (hle : ν ≤ lam) : W.PhysicalBalance := by
  have hb := balance μ ν lam hle 0 W.L W.char_eq
  have hc : vtWts μ ν lam + endWeights ν lam (wt2 1 1) + weights (glWt ν lam) =
      tangentWts μ + weights (yWeight ν lam) + weights W.L + endWeights ν lam (wt2 1 0) +
        mixedWeights ν lam := by
    apply add_right_cancel (b := directWeights ν lam 0)
    convert hb using 1 <;> ac_rfl
  have hh := congrArg (Multiset.map addDeg) hc
  rw [Multiset.map_add, Multiset.map_add, Multiset.map_add] at hh
  have h := congrArg (Multiset.map plane) W.target_eq
  rw [Multiset.map_add, matrix_plane,Multiset.map_add,Multiset.map_add,Multiset.map_add,
    add_assoc _ _ ((Multiset.map plane _)),nested_plane,raw_plane] at h
  unfold PhysicalBalance fixed
  dsimp only
  rw [Multiset.map_add,Multiset.map_map plane (fun t : W.T => windowWeight μ ν lam W.L t.val),A.weights_eq_vtWts]
  apply add_right_cancel (b := (endWeights ν lam (wt2 1 1)).map addDeg)
  rw [h,add_assoc _ _ (Multiset.map addDeg (mixedWeights ν lam)),← hh]
  have hf : univ.val.map (plane ∘ fun t : W.T => windowWeight μ ν lam W.L t.val) =
      (weights (glWt ν lam)).map addDeg := by
    rw [weights,Multiset.map_map]; exact W.frame_eq
  rw [hf]
  ac_rfl

end WindowSplit
end MacdonaldFlow.Component
