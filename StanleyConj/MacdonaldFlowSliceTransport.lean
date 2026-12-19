import StanleyConj.MacdonaldFlowSelectedDirections

/-!
# Slice transport and the component-equivariant polytope formula

For §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), use the independent variables chosen by the window
section. The commutator rank bound and physical balance leave precisely
the normal weights required for transport.
-/

noncomputable section

open Finset Geo UnionCorr UnionCorr.Window UnionCorr.StairTC MvPolynomial
open MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component
open Classical

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  {D : ConeGrading A (TBasis ⊕ Gap ν lam)}

namespace WindowSplit

variable (W : WindowSplit D)

/-- The product of the chart, smooth space and commutator kernel has
dimension at most the corrected slot count in each joint character. -/
theorem directions_bound (w : JointWt ν lam) :
    Module.finrank ℂ (Directions μ ν lam W.L w) +
      ((matrixLabels (labels ν lam) (wt2 1 1)).map joint).count w ≤
    (W.raw + ((centralizer ν lam (labels ν lam)).map areaDual).map joint).count w := by
  have h := differential_bound w
  have hc := chart_bound μ w
  have hy : Module.finrank ℂ (Block (dirWt .y) w) = (verticalJoint μ ν lam).count w :=
    fibre_dim (slot (dirWt .y)) w
  have hx : dirWt .x = wt2 1 0 := by ext b; cases b <;> simp [wt2,dirWt]
  have ex := block_dim (dirWt .x) w
  conv_rhs at ex => rw [hx]
  rw [Module.finrank_prod,hy,ex,block_dim] at h
  rw [Module.finrank_prod,Module.finrank_prod,fibre_dim (smoothJoint W.L) w]
  simp only [raw,Multiset.count_add,smoothJoint,Function.comp_def]
  simp only [Function.comp_def] at hc
  omega

set_option maxHeartbeats 600000 in
/-- The selected section and its free frame have no more independent
coordinates than the window tangent space, weight by weight. -/
theorem selected_bound
    (free : FreeSection ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) W.T)
    (sel : Selected A D (windowWeight μ ν lam W.L) (windowSection μ ν lam W.T)) :
    univ.val.map (fun t : W.T => windowWeight μ ν lam W.L t.val) +
        (univ.filter fun i => X i ∉ A.coneIdeal).val.map D.weight +
        (matrixLabels (labels ν lam) (wt2 1 1)).map joint ≤
      W.raw + ((centralizer ν lam (labels ν lam)).map areaDual).map joint := by
  obtain ⟨hp,S,hle,hs⟩ := sel
  let z := windowWeight μ ν lam W.L
  let v := Sum.elim (fun t : W.T => t.val) (fun s : S => s.val)
  have hj : IsHomogeneousIdeal z ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) :=
    isHomogeneousIdeal_map_rename_inl _ _ _ (frame_homogeneous μ ν lam)
  rw [Multiset.le_iff_count] at hle ⊢
  intro w
  have h := reads_bound v z w hj (by
    intro i
    obtain ⟨l,hl,he⟩ := combined_reads free hp hs i
    refine ⟨l,hl,fun j => ?_⟩
    by_cases hij : i = j <;> simpa only [hij,↓reduceIte] using he j) (readout W.L w)
    (lift_direction W.L w)
  have he : z ∘ v = Sum.elim (fun t : W.T => z t.val) (fun s : S => z s.val) := by
    funext i; cases i <;> rfl
  rw [he,TSProof.univ_val_map_sumElim,Multiset.count_add] at h
  rw [Multiset.count_add,Multiset.count_add]
  apply le_trans _ (W.directions_bound w)
  specialize hle w
  unfold z at h
  omega

/-- The generator bound holds for a splitting with the independent
coordinate selection furnished by the grading construction. -/
theorem generatorBound
    (free : FreeSection ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) W.T)
    (sel : Selected A D (windowWeight μ ν lam W.L) (windowSection μ ν lam W.T)) :
    W.GeneratorBound := by
  have hb := W.selected_bound free sel
  unfold GeneratorBound fixed
  have he := W.target_eq
  dsimp only at *
  rw [Multiset.le_iff_count] at hb ⊢
  intro w
  have e := congrArg (Multiset.count w) he
  specialize hb w
  simp only [Multiset.count_add] at e hb ⊢
  omega

end WindowSplit

/-- Both character tests hold for the same choice of grading and splitting
at a monomial union point of the prescribed sizes. -/
theorem exists_balanced_split (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    (hu : OnUnion μ ν lam) :
    ∃ (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam))
      (W : WindowSplit D), D.physical = plane ∧ W.PhysicalBalance ∧ W.GeneratorBound := by
  obtain ⟨B,C,hd,L,T,hL,hχ,hT,free,hF,hS⟩ := exists_union_grading_selected hle hs hu
  let V : WindowSplit C := ⟨L,T,hL,hχ,hT,split_given hd L T hL free hF⟩
  exact ⟨B,C,V,hd,V.physicalBalance hle,V.generatorBound free hS⟩

/-- Every Schur-supported triple admits a component grading of the union
tangent cone with slice transport for every gap vector. The ambient
normal weights are assigned after the generator weights have been fixed. -/
theorem exists_sliceTransport (hs : SchurSupported μ ν lam) :
    ∃ (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      D.physical = plane ∧ SliceTransport D ratios := by
  obtain ⟨B,C,V,hd,hp,hb⟩ := exists_balanced_split hs.diagrams_le.2 hs.size (on_union hs)
  obtain ⟨U,_,ht⟩ := V.exists_sliceTransport hd hs hp hb
  exact ⟨B,U.grading,hd,ht⟩

open SymFun UnionCorr.MonSymm in
/-- For nonempty inputs and Schur support the GSG coefficient for the
constructed grading equals the component endpoint times the polytope
numerator. The grading works for every Macdonald family. -/
theorem exists_component_polytope_sum (hm : 0 < μ.size) (hn : 0 < ν.size)
    (hs : SchurSupported μ ν lam) :
    ∃ (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      D.physical = plane ∧ SliceTransport D ratios ∧
      ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
        includeLaurent (character D D.physical ratios) =
          endpoint μ ν lam (labels ν lam) * includeLaurent (numerator P μ ν lam (labels ν lam)) := by
  obtain ⟨B,C,hd,ht⟩ := exists_sliceTransport hs
  exact ⟨B,C,hd,ht,fun _ hP => component_polytope_sum _ _ hP hm hn hs ht⟩

end MacdonaldFlow.Component
