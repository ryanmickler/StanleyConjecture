import StanleyConj.MacdonaldFlowFrameSplit

/-!
# Transport through the common framed cone

For §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), compare the regraded union presentation and every
inserted flow presentation by composing their stabilized maps. This
separates the ring comparison from the ambient character calculation.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr UnionCorr.StairTC

namespace MacdonaldFlow.Component

variable {σ τ υ α β γ δ : Type} {v : σ → Weight} {w : τ → Weight} {z : υ → Weight}
  {p : α → Weight} {q : β → Weight} {a : γ → Weight} {b : δ → Weight}
  {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)} {K : Ideal (MvPolynomial υ ℂ)}

/-- Renumber free variables without changing the base coordinates. -/
def changeFree (v : σ → Weight) (I : Ideal (MvPolynomial σ ℂ))
    (p : α → Weight) (e : α ≃ β) :
    GrMaps (Sum.elim v p) (Sum.elim v (p ∘ e.symm))
      (I.map (rename Sum.inl)) (I.map (rename Sum.inl)) :=
  ((GrMaps.rename (Equiv.sumCongr (Equiv.refl σ) e)).trans (GrMaps.ofEq (by
    rw [Ideal.map_mapₐ, rename_comp_rename]
    rfl))).castW rfl (by funext x; cases x <;> rfl)

/-- Two comparisons with the same cone give a stable isomorphism by
adjoining the smooth factors in opposite orders. -/
def common_maps
    (P : GrMaps (Sum.elim v p) (Sum.elim z a) (I.map (rename Sum.inl)) (K.map (rename Sum.inl)))
    (Q : GrMaps (Sum.elim w q) (Sum.elim z b) (J.map (rename Sum.inl)) (K.map (rename Sum.inl))) :
    GrMaps (Sum.elim v (Sum.elim p b)) (Sum.elim w (Sum.elim q a))
      (I.map (rename Sum.inl)) (J.map (rename Sum.inl)) := by
  let U := (P.sumFree b).assocFree.symm.assocFree.symm
  let V := (Q.sumFree a).assocFree.symm.assocFree.symm
  let W := changeFree z K (Sum.elim a b) (Equiv.sumComm γ δ)
  exact (U.trans (W.castW rfl (show Sum.elim z (Sum.elim a b ∘ (Equiv.sumComm γ δ).symm) =
    Sum.elim z (Sum.elim b a) by funext x; rcases x with x|x|x <;> rfl))).trans V.symm

/-- Graded maps inverse modulo the ideals induce an equivariant isomorphism. -/
theorem quotient_maps (P : GrMaps v w I J) :
    ∃ e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J), IsEquivariant v w e := by
  let F := (Ideal.Quotient.mkₐ ℂ J).comp P.fwd
  have hs : Function.Surjective F := by
    intro x
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨P.bwd g, Ideal.Quotient.eq.mpr (P.fwd_bwd g)⟩
  have hk : I = RingHom.ker F := by
    ext f
    change f ∈ I ↔ Ideal.Quotient.mk J (P.fwd f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨P.fwd_mem _,fun h => (I.sub_mem_iff_right (P.bwd_mem _ h)).mp (P.bwd_fwd f)⟩
  refine ⟨(Ideal.quotientEquivAlgOfEq ℂ hk).trans (Ideal.quotientKerAlgEquivOfSurjective hs),
    fun i => ⟨_,P.fwd_hom i,?_⟩⟩
  rw [AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]
  rfl

variable [Fintype σ] [Fintype τ] [Fintype α] [Fintype β]

/-- The stable comparison allows arbitrary finite indexing of the free coordinates. -/
theorem stable_of_maps (P : GrMaps (Sum.elim v p) (Sum.elim w q)
    (I.map (rename Sum.inl)) (J.map (rename Sum.inl)))
    (hv : ∀ i, v i .deg = 1) (hw : ∀ i, w i .deg = 1)
    (hp : ∀ i, p i .deg = 1) (hq : ∀ i, q i .deg = 1)
    {left right : Multiset Weight}
    (hb : left + (univ.val.map v + univ.val.map p) =
      right + (univ.val.map w + univ.val.map q)) :
    StableComparison v I w J left right := by
  let U := changeFree v I p (Fintype.equivFin α)
  let V := changeFree w J q (Fintype.equivFin β)
  obtain ⟨e,he⟩ := quotient_maps ((U.symm.trans P).trans V)
  refine ⟨_,_,_,_,e,?_,?_,he,?_⟩
  · rintro (i|i); exact hv i; exact hp _
  · rintro (i|i); exact hw i; exact hq _
  · have aux {κ : Type} [Fintype κ] (r : κ → Weight) :
        univ.val.map (r ∘ (Fintype.equivFin κ).symm) = univ.val.map r := by
      conv_rhs => rw [← Finset.map_univ_equiv (Fintype.equivFin κ).symm]
      rw [Finset.map_val, Multiset.map_map]
      rfl
    rw [TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim, aux, aux]
    exact hb

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  {D : ConeGrading A (TBasis ⊕ Gap ν lam)}

/-- Window data kept fixed while the gaps vary. The splitting is between
the original cone with its selected frame coordinates and the common graph. -/
structure WindowSplit (D : ConeGrading A (TBasis ⊕ Gap ν lam)) where
  /-- Original smooth variables. -/
  L : Fin (2 * ν.size + μ.size) → Weight
  /-- Coordinates dual to the free frame directions. -/
  T : Finset (WindowVars μ ν lam)
  /-- The smooth variables have no degree before refinement. -/
  deg : ∀ i, L i .deg = 0
  /-- The physical smooth character from the window theorem. -/
  char_eq : ∑ i, ex (L i) = Cone.Generators.smoothChar ν lam
  /-- The pivot weights restrict to the full physical frame character. -/
  frame_eq : univ.val.map (fun j : T => plane (windowWeight μ ν lam L j.val)) =
    univ.val.map (frameFree ν lam)
  /-- The split comparison is equivariant for every gap vector. -/
  maps : ∀ g : Gap ν lam → ℕ,
    Nonempty (GrMaps (Sum.elim (regraded D ratios g)
      (fun t : T => specialize plane ratios g (windowWeight μ ν lam L t.val)))
      (Sum.elim (specialize plane ratios g ∘ frameWeight μ ν lam) (refineW .deg L))
      (A.coneIdeal.map (rename Sum.inl))
      ((tangentConeIdeal (Window.Aideal ν μ lam)).map (rename Sum.inl)))

/-- Every component grading obtained from the window has a splitting. -/
theorem FromWindow.windowSplit (h : FromWindow A D) : Nonempty (WindowSplit D) := by
  obtain ⟨L,T,hL,hχ,hT,hQ⟩ := h.split
  exact ⟨⟨L,T,hL,hχ,hT,hQ⟩⟩

namespace WindowSplit

variable (W : WindowSplit D) (g : Gap ν lam → ℕ)

/-- Character of the selected frame variables after specialization. -/
def pivotWeight (t : W.T) : Weight :=
  specialize plane ratios g (windowWeight μ ν lam W.L t.val)

/-- Each selected weight is a coordinate of total degree one. -/
theorem degree (t : W.T) : W.pivotWeight g t .deg = 1 := by
  simp only [pivotWeight, specialize, AddMonoidHom.add_apply, Finsupp.add_apply,
    AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, Finsupp.single_apply]
  rcases t with ⟨i|i,_⟩
  · simp [windowWeight, plane_frameWeight, refineW_deg _ (Window.wA_deg _ _ _)]
  · change plane (trivialWeight _ (addDeg (W.L i))) .deg + _ = _
    simp [plane, trivialWeight, addDeg, W.deg]

/-- The geometric part of slice transport. For every insertion and every
presentation there are graded maps in both directions, inverse modulo the
two ideals. The lists of free variables are explicit on both sides. -/
theorem transport_maps (hs : SchurSupported μ ν lam)
    (B : Cone.Presentation μ (expand g ν) (expand g lam)) :
    ∃ M : Fin (2 * (expand g ν).size + μ.size) → Weight, (∀ i, M i .deg = 0) ∧
      ∑ i, ex (M i) = Cone.Generators.smoothChar (expand g ν) (expand g lam) ∧
      Nonempty (GrMaps
        (Sum.elim (regraded D ratios g) (Sum.elim (W.pivotWeight g) (refineW .deg M)))
        (Sum.elim (addDeg ∘ B.weight)
          (Sum.elim (frameFree (expand g ν) (expand g lam)) (refineW .deg W.L)))
        (A.coneIdeal.map (rename Sum.inl)) (B.ideal.map (rename Sum.inl))) := by
  obtain ⟨M,hM,hχ,⟨Q⟩⟩ := inserted_window hs g B
  obtain ⟨P⟩ := W.maps g
  exact ⟨M,hM,hχ,⟨common_maps P Q⟩⟩

/-- Remaining character computation. This is an equality of multisets
with no ideals, presentation choices or isomorphisms in the equality.
It constrains the component weights assigned to the linear equations. -/
def Balance : Prop :=
  let N := normals μ ν lam (labels ν lam)
  ∀ (g : Gap ν lam → ℕ) (M : Fin (2 * (expand g ν).size + μ.size) → Weight),
    Nonempty (Cone.Presentation μ (expand g ν) (expand g lam)) →
    (∀ i, M i .deg = 0) →
    ∑ i, ex (M i) = Cone.Generators.smoothChar (expand g ν) (expand g lam) →
    shifted g (N.missing + N.orbitDual) +
      (univ.val.map (regraded D ratios g) +
        (univ.val.map (W.pivotWeight g) + univ.val.map (refineW .deg M))) =
    shifted g (N.nested + N.high) +
      ((Cone.ambientWeights μ (expand g ν) (expand g lam)).map addDeg +
        (univ.val.map (frameFree (expand g ν) (expand g lam)) + univ.val.map (refineW .deg W.L)))

/-- Given the ambient character calculation, no additional geometric
hypothesis is needed to deduce the original `SliceTransport`. -/
theorem sliceTransport (hs : SchurSupported μ ν lam) (hb : W.Balance) :
    SliceTransport D ratios := by
  intro g B
  obtain ⟨M,hM,hχ,⟨P⟩⟩ := W.transport_maps g hs B
  refine stable_of_maps P ?_ (refineW_deg _ B.plane) ?_ ?_ ?_
  · intro i
    simp [regraded, specialize, D.restrict_weight, A.degree]
  · rintro (i|i)
    · exact W.degree g i
    · exact refineW_deg _ hM i
  · rintro (i|i)
    · exact refineW_deg _ (Window.glWt_deg _ _) i
    · exact refineW_deg _ W.deg i
  · rw [TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim,
      ← Multiset.map_map, B.ambient.weights_eq]
    exact hb g M ⟨B⟩ hM hχ

end WindowSplit

/-- A choice of component weights on the ambient coordinates that vanish
on the cone. All other joint weights are fixed. -/
structure NormalLift (D : ConeGrading A (TBasis ⊕ Gap ν lam)) where
  /-- Joint weights including total degree. -/
  weight : A.Coord → (TBasis ⊕ Gap ν lam) →₀ ℤ
  /-- Preserve the physical restriction. -/
  physical : ∀ i, D.physical (weight i) = A.weight i
  /-- Only coordinates in the ideal can change. -/
  agree : ∀ i, X i ∉ A.coneIdeal → weight i = D.weight i

namespace NormalLift

open Classical

variable (U : NormalLift D)

/-- Project out the coordinates that vanish on the cone. -/
def project (A : TangentCoordinates μ ν lam) :
    MvPolynomial A.Coord ℂ →ₐ[ℂ] MvPolynomial A.Coord ℂ :=
  aeval fun i => if X i ∈ A.coneIdeal then 0 else X i

/-- Projection induces the identity on the cone ring. -/
theorem project_sub (f : MvPolynomial A.Coord ℂ) : project A f - f ∈ A.coneIdeal := by
  apply sub_mem_of_algHom_X
  intro i
  by_cases h : X i ∈ A.coneIdeal <;> simp [project, h]

/-- Membership in the cone ideal can be checked after projection. -/
theorem project_mem (f : MvPolynomial A.Coord ℂ) : project A f ∈ A.coneIdeal ↔ f ∈ A.coneIdeal :=
  ⟨fun h => (A.coneIdeal.sub_mem_iff_right h).mp (project_sub f),
    fun h => (A.coneIdeal.sub_mem_iff_left h).mp (project_sub f)⟩

/-- The new joint weights grade the same ideal. -/
def grading : ConeGrading A (TBasis ⊕ Gap ν lam) where
  weight := U.weight
  physical := D.physical
  restrict_weight := U.physical
  homogeneous := by
    have he (i) : IsWeightedHomogeneous D.weight (project A (X i)) (U.weight i) := by
      by_cases h : X i ∈ A.coneIdeal
      · simp [project,h,isWeightedHomogeneous_zero]
      · simp [project,h,U.agree i h,isWeightedHomogeneous_X]
    intro f hf γ
    have hc : weightedHomogeneousComponent D.weight γ (project A f) =
        project A (weightedHomogeneousComponent U.weight γ f) :=
      KTheory.component_map _ _ (project A).toLinearMap
        (fun _ _ h => isWeightedHomogeneous_algHom _ he h) _ _
    apply (project_mem _).mp
    rw [← hc]
    exact D.homogeneous _ ((project_mem _).mpr hf) _

/-- All specialized quotient rings are unchanged by the choice of lift. -/
def maps (g : Gap ν lam → ℕ) :
    GrMaps (regraded U.grading ratios g) (regraded D ratios g) A.coneIdeal A.coneIdeal where
  fwd := project A
  bwd := project A
  fwd_hom i := by
    by_cases h : X i ∈ A.coneIdeal
    · simp [project,h,isWeightedHomogeneous_zero]
    · have e : regraded U.grading ratios g i = regraded D ratios g i := by
        simp [regraded,grading,U.agree i h]
      rw [e]
      simpa only [project,aeval_X,h,↓reduceIte] using isWeightedHomogeneous_X ℂ (regraded D ratios g) i
  bwd_hom i := by
    by_cases h : X i ∈ A.coneIdeal
    · simp [project,h,isWeightedHomogeneous_zero]
    · have e : regraded U.grading ratios g i = regraded D ratios g i := by
        simp [regraded,grading,U.agree i h]
      rw [← e]
      simpa only [project,aeval_X,h,↓reduceIte] using isWeightedHomogeneous_X ℂ (regraded U.grading ratios g) i
  fwd_mem f := (project_mem f).mpr
  bwd_mem f := (project_mem f).mpr
  bwd_fwd f := by
    simpa only [sub_add_sub_cancel] using A.coneIdeal.add_mem
      (project_sub (project A f)) (project_sub f)
  fwd_bwd f := by
    simpa only [sub_add_sub_cancel] using A.coneIdeal.add_mem
      (project_sub (project A f)) (project_sub f)

/-- The splitting works for every choice of component weights on the
vanishing coordinates. No new geometric comparison is required. -/
def split (W : WindowSplit D) : WindowSplit U.grading where
  L := W.L
  T := W.T
  deg := W.deg
  char_eq := W.char_eq
  frame_eq := W.frame_eq
  maps g := (W.maps g).map fun P => ((U.maps g).sumFree _).trans P

/-- It suffices to assign the weights of the linear equations so that the
explicit ambient characters balance. -/
theorem sliceTransport (W : WindowSplit D) (hs : SchurSupported μ ν lam)
    (h : (U.split W).Balance) : SliceTransport U.grading ratios :=
  (U.split W).sliceTransport hs h

end NormalLift

/-- Existence of the simultaneous grading and stabilized comparison under
the geometric hypotheses alone. The ambient multiset identity is separate. -/
theorem exists_window_split (hl : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    (hu : OnUnion μ ν lam) :
    ∃ (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      FromWindow A D ∧ Nonempty (WindowSplit D) := by
  obtain ⟨B,C,h⟩ := exists_union_grading hl hs hu
  exact ⟨B,C,h,h.windowSplit⟩

end MacdonaldFlow.Component
