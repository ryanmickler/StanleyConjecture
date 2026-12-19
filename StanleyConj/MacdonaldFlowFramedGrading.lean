import StanleyConj.MacdonaldFlowEquivariant

/-!
# Simultaneous component weights on the framed tangent cone

In §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), the framed matrix graph is common to all insertions.
Here we grade its tangent cone by the full component lattice and identify
each specialization with the corresponding inserted framed cone.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr UnionCorr.Window UnionCorr.StairTC
open MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component

/-- A finite family of jointly injective restrictions detects homogeneity.
Successively extracting the restricted components intersects their monomial supports. -/
theorem homogeneous_joint {σ G H ι : Type} [Fintype ι]
    (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ))
    (p : ι → (G →₀ ℤ) →+ (H →₀ ℤ))
    (sep : ∀ x y, (∀ i, p i x = p i y) → x = y)
    (h : ∀ i, IsHomogeneousIdeal (fun v => p i (w v)) I) :
    IsHomogeneousIdeal w I := by
  classical
  intro f hf γ
  have aux (s : Finset ι) : ∃ z ∈ I, ∀ d, coeff d z =
      if ∀ i ∈ s, p i (Finsupp.weight w d) = p i γ then coeff d f else 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨z,hz,he⟩ := ih
      refine ⟨_, h i z hz (p i γ), fun d => ?_⟩
      rw [coeff_weightedHomogeneousComponent, weight_comp, he]
      simp only [forall_mem_insert, ite_and]
  obtain ⟨z,hz,he⟩ := aux univ
  suffices weightedHomogeneousComponent w γ f = z by rwa [this]
  ext d
  have iff' : (∀ i ∈ univ, p i (Finsupp.weight w d) = p i γ) ↔ Finsupp.weight w d = γ :=
    ⟨fun a => sep _ _ (fun i => a i (mem_univ _)), fun a i _ => by rw [a]⟩
  simp only [coeff_weightedHomogeneousComponent, he, iff']

variable {μ ν lam ν' lam' : YoungDiagram} {ι : Type}

/-- Restrict a joint weight to the physical torus and degree. -/
def plane : ((TBasis ⊕ ι) →₀ ℤ) →+ Weight where
  toFun v := Finsupp.equivFunOnFinite.symm (fun b => v (.inl b))
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- Restrict a joint weight to the successive ratios of component scalars. -/
def ratios : ((TBasis ⊕ ι) →₀ ℤ) →+ (ι → ℤ) where
  toFun v b := v (.inr b)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The one-parameter subgroup defined by a functional on the component lattice. -/
def direction (f : (ι → ℤ) →+ ℤ) : ((TBasis ⊕ ι) →₀ ℤ) →+ WtTh :=
  embT.comp plane + (Finsupp.singleAddHom none).comp (f.comp ratios)

/-- Matrix entries have source minus target component character.
The first Hilbert chart has trivial component action. -/
def frameRatio (μ ν lam : YoungDiagram) : ACoord ν μ lam → Gap ν lam → ℤ :=
  Sum.elim (fun v => labels ν lam (index v.2.2) - labels ν lam (index v.2.1)) (fun _ => 0)

/-- The combined grading on framed tangent coordinates, including degree. -/
def frameWeight (μ ν lam : YoungDiagram) (v : ACoord ν μ lam) :
    (TBasis ⊕ Gap ν lam) →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm
    (Sum.elim (refineW .deg (wA ν μ lam) v) (frameRatio μ ν lam v))

/-- Forgetting the component action recovers the window grading. -/
theorem plane_frameWeight (v : ACoord ν μ lam) :
    plane (frameWeight μ ν lam v) = refineW .deg (wA ν μ lam) v := by ext; rfl

/-- Extracting a component direction recovers the refined diagonal action. -/
theorem direction_frameWeight (f : (Gap ν lam → ℤ) →+ ℤ) (v : ACoord ν μ lam) :
    direction f (frameWeight μ ν lam v) =
      refineW (some .deg) (wAg ν μ lam (fun b => f (labels ν lam (index b)))) v := by
  change embT (plane _) + Finsupp.single none (f (frameRatio μ ν lam v)) = _
  rw [plane_frameWeight]
  ext b
  rcases v with v | v <;> cases b <;>
    simp [frameRatio, refineW, wA, wAg, embT_apply_none, embT_apply_some,
      thetaVec, Finsupp.single_apply]

/-- The entire component torus grades the scheme-theoretic framed cone.
The zero direction detects plane weights even when there are no gaps. -/
theorem frame_homogeneous (μ ν lam : YoungDiagram) :
    IsHomogeneousIdeal (frameWeight μ ν lam) (tangentConeIdeal (Aideal ν μ lam)) := by
  let f : Option (Gap ν lam) → (Gap ν lam → ℤ) →+ ℤ :=
    fun o => Option.elim o 0 (fun i => Pi.evalAddMonoidHom _ i)
  apply homogeneous_joint _ _ (fun i => direction (f i))
  · intro x y h
    ext b
    cases b with
    | inl b =>
      have e := DFunLike.congr_fun (h none) (some b)
      simpa [direction, embT_apply_some, plane] using e
    | inr i =>
      have e := DFunLike.congr_fun (h (some i)) none
      simp [direction, embT_apply_none, f] at e
      exact e
  · intro i
    simp_rw [direction_frameWeight]
    exact isHomogeneousIdeal_tangentConeIdeal _ _ (wAg_deg _ _ _ _) _
      (labels_homogeneous μ ν lam (f i))

variable {g : Gap ν lam → ℕ} (h : Inserted ν lam ν' lam' (labels ν lam) g)

/-- Only the horizontal cell character changes on insertion. -/
theorem Inserted.cell_weight (x : Skew ν lam) :
    cellWt (h.cells x).val =
      cellWt x.val + Finsupp.single .e1 (shift g (labels ν lam (index x))) := by
  have hp := h.position (index x)
  rw [column_index] at hp
  change Finsupp.single TBasis.e1 (column ν' lam' (Fin.cast h.count (index x)) : ℤ) +
    Finsupp.single .e2 (x.val.1 : ℤ) = _
  rw [hp, Finsupp.single_add, add_right_comm]
  rfl

/-- The joint grading specializes to the actual inserted window weights. -/
theorem Inserted.frame_weight (v : ACoord ν μ lam) :
    specialize plane ratios g (frameWeight μ ν lam v) =
      refineW .deg (wA ν' μ lam') (acoordEquiv h.cells v) := by
  change plane (frameWeight μ ν lam v) + Finsupp.single .e1
    (shift g (frameRatio μ ν lam v)) = _
  rw [plane_frameWeight]
  rcases v with ⟨d,i,j⟩ | v
  · change dirWt d + cellWt j.val - cellWt i.val + Finsupp.single .deg 1 +
      Finsupp.single .e1 (shift g (labels ν lam (index j) - labels ν lam (index i))) =
      dirWt d + cellWt (h.cells j).val - cellWt (h.cells i).val + Finsupp.single .deg 1
    rw [h.cell_weight, h.cell_weight, map_sub, Finsupp.single_sub]
    abel
  · simp [frameRatio, refineW, wA, acoordEquiv]

include h in
/-- Gap insertion identifies the graded quotient algebras of the framed
tangent cones. This uses the scheme ideals before taking lowest forms. -/
theorem Inserted.frame_transport (μ : YoungDiagram) :
    ∃ e : (MvPolynomial (ACoord ν μ lam) ℂ ⧸ tangentConeIdeal (Aideal ν μ lam)) ≃ₐ[ℂ]
      (MvPolynomial (ACoord ν' μ lam') ℂ ⧸ tangentConeIdeal (Aideal ν' μ lam')),
      IsEquivariant (specialize plane ratios g ∘ frameWeight μ ν lam)
        (refineW .deg (wA ν' μ lam')) e := by
  let a := acoordEquiv (ν := μ) h.cells
  have hm : tangentConeIdeal (Aideal ν' μ lam') =
      (tangentConeIdeal (Aideal ν μ lam)).map (rename a) := by
    rw [h.graphIdeal μ, tangentConeIdeal_comap_renameEquiv]
    exact (Ideal.map_comap_of_surjective (rename a) (renameEquiv ℂ a).surjective _).symm
  refine ⟨Ideal.quotientEquivAlg _ _ (renameEquiv ℂ a) hm, fun v => ⟨X (a v), ?_, ?_⟩⟩
  · rw [Function.comp_apply, h.frame_weight]
    exact isWeightedHomogeneous_X _ _ _
  · change Ideal.Quotient.mk _ (rename a (X v)) = _
    rw [rename_X]

end MacdonaldFlow.Component
