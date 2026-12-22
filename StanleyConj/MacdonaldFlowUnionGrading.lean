import StanleyConj.MacdonaldFlowPivot

/-!
# Component grading of the union tangent cone

For §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), construct tangent coordinates adapted to a homogeneous
section of the framed graph. Use the chosen joint weights on its generators
and trivial component characters on the ambient linear equations.
The choice on the equations affects the ambient numerator. Identifying
its correction with the prescribed endpoint is a separate issue.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr UnionCorr.Window UnionCorr.StairTC
open UnionCorr.ConeCoords UnionCorr.WtCoords MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component

variable {μ ν lam : YoungDiagram} {τ ι : Type} [Fintype τ] [DecidableEq τ]

/-- Extend a physical weight trivially in every component direction. -/
def trivialWeight (ι : Type) [Fintype ι] (w : Weight) : (TBasis ⊕ ι) →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim w 0)

/-- The coordinate section presents the union ring by a map homogeneous
for the whole component torus. Surjectivity is modulo the section ideal. -/
def GradedSection (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ ι))
    (z : τ → (TBasis ⊕ ι) →₀ ℤ) (J : Ideal (MvPolynomial τ ℂ)) : Prop :=
  ∃ F : MvPolynomial A.Coord ℂ →ₐ[ℂ] MvPolynomial τ ℂ,
    (∀ i, IsWeightedHomogeneous z (F (X i)) (D.weight i)) ∧
    A.coneIdeal = J.comap F ∧ ∀ f, ∃ r, F r - f ∈ J

open Classical in
/-- The selected variables have independent linear classes modulo the
section ideal. The displayed functionals read off their coefficients. -/
def Selected (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ ι))
    (z : τ → (TBasis ⊕ ι) →₀ ℤ) (J : Ideal (MvPolynomial τ ℂ)) : Prop :=
  J ≠ ⊤ ∧ ∃ S : Finset τ,
    (univ.filter fun i => X i ∉ A.coneIdeal).val.map D.weight ≤
      univ.val.map (fun j : S => z j.val) ∧
    ∀ j : S, ∃ l : MvPolynomial τ ℂ →ₗ[ℂ] ℂ,
      (∀ f ∈ J, f.IsHomogeneous 1 → l f = 0) ∧
      ∀ k : S, l (X k.val) = if j = k then 1 else 0

/-- A plane comparison with a jointly graded quotient determines a
component grading after changing tangent coordinates. Choose the plane
linear equations first, then extend by homogeneous quotient generators. -/
theorem grading_of_section_selected [Fintype ι] (A : TangentCoordinates μ ν lam)
    (z : τ → (TBasis ⊕ ι) →₀ ℤ) (J : Ideal (MvPolynomial τ ℂ))
    (hz : ∀ i, plane (z i) .deg = 1) (hj : IsHomogeneousIdeal z J)
    (P : GrMaps A.weight (plane ∘ z) A.coneIdeal J) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (TBasis ⊕ ι)),
      D.physical = plane ∧ GradedSection B D z J ∧ (A.coneIdeal ≠ ⊤ → Selected B D z J) := by
  classical
  obtain ⟨N,u,L,hu,hw,hi,hs⟩ := exists_linear_wtBasis A.weight A.coneIdeal A.homogeneous
  obtain ⟨T,b,hb,ht⟩ := pivot_basis P A.degree hz u hi (by
    intro f hf hf1
    exact hs _ (by rwa [linForm_coeffVec hf1]))
  let a : Fin N ⊕ T → (TBasis ⊕ ι) →₀ ℤ :=
    Sum.elim (fun k => trivialWeight ι (L k)) (fun j => z j.val)
  have wt : ∀ i, b i ∈ WGA.wtPiece A.weight ((plane ∘ a) i) := by
    rintro (k|j)
    · rw [hb]
      rw [show (plane ∘ a) (.inl k) = L k by ext; rfl]
      exact hw k
    · rw [ht]
      exact coeffVec_mem_wtPiece (P.bwd_hom _)
  have hd : ∀ i, (plane ∘ a) i .deg = 1 := by
    intro i
    obtain ⟨j,hj'⟩ : ∃ j, b i j ≠ 0 := by
      by_contra! he
      exact b.ne_zero i (funext he)
    rw [← show A.weight j = (plane ∘ a) i from by_contra fun h => hj' (wt i j h)]
    exact A.degree j
  let θ := basisAlgEquiv b
  let B := A.changeCoords (plane ∘ a) hd θ (basisAlgEquiv_symm_hom b wt)
  let F : MvPolynomial (Fin N ⊕ T) ℂ →ₐ[ℂ] MvPolynomial τ ℂ :=
    aeval (Sum.elim 0 (fun j : T => X j.val))
  have hF : ∀ i, IsWeightedHomogeneous z (F (X i)) (a i) := by
    rintro (k|j) <;> simp [F, a, isWeightedHomogeneous_zero, isWeightedHomogeneous_X]
  let q := Ideal.Quotient.mkₐ ℂ J
  have he : q.comp F = (q.comp P.fwd).comp θ.toAlgHom := by
    apply MvPolynomial.algHom_ext
    rintro (k|j)
    · simp only [AlgHom.comp_apply, F, aeval_X, Sum.elim_inl, Pi.zero_apply, map_zero,
        θ, AlgEquiv.coe_toAlgHom, basisAlgEquiv_X, hb]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (P.fwd_mem _ (hu k))).symm
    · simp only [AlgHom.comp_apply, F, aeval_X, Sum.elim_inr, θ, AlgEquiv.coe_toAlgHom,
        basisAlgEquiv_X, ht, linForm_coeffVec (P.bwd_X_isHomogeneous A.degree hz _)]
      exact (Ideal.Quotient.eq.mpr (P.fwd_bwd _)).symm
  have hI : B.coneIdeal = J.comap F := by
    unfold B
    rw [TangentCoordinates.changeCoords_coneIdeal]
    ext f
    rw [← SetLike.mem_coe, Ideal.map_eq_image_of_surjective θ.symm.toAlgHom θ.symm.surjective]
    change (∃ r ∈ A.coneIdeal, θ.symm r = f) ↔ F f ∈ J
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change _ ↔ q.comp F f = 0
    rw [he]
    change _ ↔ Ideal.Quotient.mk J (P.fwd (θ f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨r,hr,rfl⟩
      rw [θ.apply_symm_apply]
      exact P.fwd_mem _ hr
    · intro h
      exact ⟨θ f, (A.coneIdeal.sub_mem_iff_right (P.bwd_mem _ h)).mp (P.bwd_fwd _),
        θ.symm_apply_apply _⟩
  have hom : IsHomogeneousIdeal a B.coneIdeal := by
    rw [hI]
    intro f hf γ
    exact (show F (weightedHomogeneousComponent a γ f) ∈ J by
      have hc : weightedHomogeneousComponent z γ (F f) = F (weightedHomogeneousComponent a γ f) :=
        KTheory.component_map _ _ F.toLinearMap
          (fun _ _ h => isWeightedHomogeneous_algHom _ hF h) _ _
      rw [← hc]
      exact hj _ hf γ)
  refine ⟨B, ⟨a,hom,plane,fun _ => rfl⟩,rfl,⟨F,hF,hI,fun f => ⟨θ.symm (P.bwd f),?_⟩⟩,?_⟩
  case refine_2 =>
    intro proper
    refine ⟨fun he => proper ?_,T,?_,?_⟩
    · have h := P.bwd_mem 1 (by rw [he]; trivial)
      rw [map_one] at h
      exact Ideal.eq_top_of_isUnit_mem _ h isUnit_one
    · let e : T ↪ Fin N ⊕ T := ⟨Sum.inr,Sum.inr_injective⟩
      have sub : (univ.filter fun i => X i ∉ B.coneIdeal) ⊆ univ.map e := by
        rintro (k|j) h
        · apply False.elim ((mem_filter.mp h).2 _)
          rw [hI]
          change F (X (.inl k)) ∈ J
          simp [F]
        · exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
      have he := Multiset.map_le_map (f := a) (Finset.val_le_iff.mpr sub)
      exact he.trans_eq ((Multiset.map_map a e univ.val).trans rfl)
    · intro j
      let l := b.coord (.inr j)
      refine ⟨l.comp (coeffVecₗ.comp P.bwd.toLinearMap),?_,?_⟩
      · intro f hf h1
        have hg : (P.bwd f).IsHomogeneous 1 := by
          rw [LinCone.eq_sum_of_isHomogeneous_one h1,map_sum]
          exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
            rw [map_mul,show ∀ r, P.bwd (C r) = C r from P.bwd.commutes]
            exact (P.bwd_X_isHomogeneous A.degree hz i).C_mul _
        have hh := hs (coeffVec (P.bwd f)) (by rw [linForm_coeffVec hg]; exact P.bwd_mem _ hf)
        change l (coeffVec (P.bwd f)) = 0
        generalize coeffVec (P.bwd f) = v at hh ⊢
        induction hh using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k,rfl⟩ := hx
          rw [← hb]
          simp [l]
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add,hx,hy,add_zero]
        | smul r x _ hx => rw [map_smul,hx,smul_zero]
      · intro k
        change l (coeffVec (P.bwd (X k.val))) = _
        rw [← ht]
        simp [l,Finsupp.single_apply,eq_comm]
  apply Ideal.Quotient.eq.mp
  change q.comp F _ = q f
  rw [he]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, θ.apply_symm_apply]
  exact Ideal.Quotient.eq.mpr (P.fwd_bwd _)

/-- A plane comparison with a jointly graded quotient determines a
component grading after changing tangent coordinates. Choose the plane
linear equations first, then extend by homogeneous quotient generators. -/
theorem grading_of_section [Fintype ι] (A : TangentCoordinates μ ν lam)
    (z : τ → (TBasis ⊕ ι) →₀ ℤ) (J : Ideal (MvPolynomial τ ℂ))
    (hz : ∀ i, plane (z i) .deg = 1) (hj : IsHomogeneousIdeal z J)
    (P : GrMaps A.weight (plane ∘ z) A.coneIdeal J) :
    ∃ (B : TangentCoordinates μ ν lam) (D : ConeGrading B (TBasis ⊕ ι)),
      D.physical = plane ∧ GradedSection B D z J := by
  obtain ⟨B,D,h,F,_⟩ := grading_of_section_selected A z J hz hj P
  exact ⟨B,D,h,F⟩

/-- Framed graph coordinates and the smooth factor of the window theorem. -/
abbrev WindowVars (μ ν lam : YoungDiagram) :=
  ACoord ν μ lam ⊕ Fin (2 * ν.size + μ.size)

/-- Joint weights on the window product. The smooth variables have
trivial component character. -/
def windowWeight (μ ν lam : YoungDiagram) (L : Fin (2 * ν.size + μ.size) → Weight) :
    WindowVars μ ν lam → (TBasis ⊕ Gap ν lam) →₀ ℤ :=
  Sum.elim (frameWeight μ ν lam) (fun j => trivialWeight _ (addDeg (L j)))

/-- Set the selected framed or smooth variables to zero. -/
def windowSection (μ ν lam : YoungDiagram) (T : Finset (WindowVars μ ν lam)) :
    Ideal (MvPolynomial (WindowVars μ ν lam) ℂ) :=
  (tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl) ⊔
    Ideal.span (Set.range fun j : T => X j.val)

/-- The component action is induced by a coordinate section of the
window product. This records its origin in the framed action, beyond
the physical restriction required by `ConeGrading`. -/
def FromWindow (A : TangentCoordinates μ ν lam)
    (D : ConeGrading A (TBasis ⊕ Gap ν lam)) : Prop :=
  D.physical = plane ∧ ∃ (L : Fin (2 * ν.size + μ.size) → Weight)
    (T : Finset (WindowVars μ ν lam)), (∀ i, L i .deg = 0) ∧
    ∑ i, ex (L i) = smoothChar ν lam ∧
    univ.val.map (fun j : T => plane (windowWeight μ ν lam L j.val)) =
      univ.val.map (frameFree ν lam) ∧
    FreeSection ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) T ∧
    GradedSection A D (windowWeight μ ν lam L) (windowSection μ ν lam T)

/-- Construct a simultaneous component grading on the actual union
tangent cone at any monomial point of the union of the indicated sizes.
The quotient is the coordinate section of the framed product, with
weights induced by the skew components. This does not identify the
weights of the eliminated normals in the endpoint formula. -/
theorem exists_union_grading_selected (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    (hu : OnUnion μ ν lam) :
    ∃ (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      D.physical = plane ∧ ∃ (L : Fin (2 * ν.size + μ.size) → Weight)
    (T : Finset (WindowVars μ ν lam)), (∀ i, L i .deg = 0) ∧
    ∑ i, ex (L i) = smoothChar ν lam ∧
    univ.val.map (fun j : T => plane (windowWeight μ ν lam L j.val)) =
      univ.val.map (frameFree ν lam) ∧
    FreeSection ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl)) T ∧
    GradedSection A D (windowWeight μ ν lam L) (windowSection μ ν lam T) ∧
    Selected A D (windowWeight μ ν lam L) (windowSection μ ν lam T) := by
  classical
  obtain ⟨A⟩ := TangentCoordinates.nonempty μ ν lam
  have hi : A.coneIdeal ≠ ⊤ := by
    intro h
    have he : (1 : MvPolynomial A.Coord ℂ) ∈ A.coneIdeal := h.symm ▸ Submodule.mem_top
    have hh := Ideal.mem_comap.mpr (show A.restrict 1 ∈ A.coneIdeal by rwa [map_one])
    rw [TangentCoordinates.coneIdeal, Ideal.comap_map_of_surjective' _ A.restrict_surjective,
      sup_eq_left.mpr A.ker_le_cone] at hh
    simpa using cone_origin hu 1 hh
  obtain ⟨L,hL,hχ,⟨P⟩⟩ := union_window A hle hs
  let z := windowWeight μ ν lam L
  have he : Sum.elim (plane ∘ frameWeight μ ν lam) (refineW .deg L) = plane ∘ z := by
    funext i
    rcases i with i|i
    · rfl
    · ext; rfl
  have hz : ∀ i, plane (z i) .deg = 1 := by
    change ∀ i, (plane ∘ z) i .deg = 1
    rw [← he]
    rintro (i|i)
    · change plane (frameWeight μ ν lam i) .deg = 1
      rw [plane_frameWeight]
      exact refineW_deg _ (wA_deg _ _ _) _
    · exact refineW_deg _ hL i
  obtain ⟨T,hT,free,⟨Q⟩⟩ := cancel_frame (P.castW rfl he) A.degree
    (refineW_deg _ (glWt_deg _ _)) hz hi
  have hj : IsHomogeneousIdeal z (windowSection μ ν lam T) :=
    section_homogeneous _ (isHomogeneousIdeal_map_rename_inl _ _ _
      (frame_homogeneous μ ν lam)) _
  obtain ⟨B,D,hD,hF,hS⟩ := grading_of_section_selected A z _ hz hj Q
  exact ⟨B,D,hD,L,T,hL,hχ,hT,free,hF,hS hi⟩

/-- Construct a simultaneous component grading on the actual union
tangent cone at any monomial point of the union of the indicated sizes.
The quotient is the coordinate section of the framed product, with
weights induced by the skew components. This does not identify the
weights of the eliminated normals in the endpoint formula. -/
theorem exists_union_grading (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    (hu : OnUnion μ ν lam) :
    ∃ (A : TangentCoordinates μ ν lam) (D : ConeGrading A (TBasis ⊕ Gap ν lam)),
      FromWindow A D := by
  obtain ⟨B,D,hD,L,T,hL,hχ,hT,free,hF,_⟩ := exists_union_grading_selected hle hs hu
  exact ⟨B,D,hD,L,T,hL,hχ,hT,free,hF⟩

end MacdonaldFlow.Component
