import StanleyConj.MacdonaldFlowFramedGrading
import StanleyConj.GenGrMaps

/-!
# The common framed cone for the union and the inserted presentations

For the common slice in §4 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026), apply the proved window theorem with the nested input
first. The resulting maps include both lists of free variables. They do
not yet cancel a frame or select the characters of the linear equations.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr UnionCorr.Window UnionCorr.StairTC
open MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component

variable {μ ν lam : YoungDiagram} {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The free changes of frame on the union side of the window theorem. -/
abbrev frameFree (ν lam : YoungDiagram) := refineW .deg (glWt ν lam)

/-- The physical comparison with the framed cone works for every chart
quotient presentation. The weights of the smooth variables are retained. -/
theorem window_maps (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size)
    {w : σ → Weight} {I : Ideal (MvPolynomial σ ℂ)}
    (hw : ∀ v, w v .deg = 1) (hi : IsHomogeneousIdeal w I)
    (e : (MvPolynomial (TVar μ ν lam) ℂ ⧸ tangentConeIdeal (unionIdeal μ ν lam)) ≃ₐ[ℂ]
      (MvPolynomial σ ℂ ⧸ I)) (he : IsEquivariant (wT' μ ν lam) w e) :
    ∃ L : Fin (2 * ν.size + μ.size) → Weight, (∀ i, L i .deg = 0) ∧
      ∑ i, ex (L i) = smoothChar ν lam ∧
      Nonempty (GrMaps (Sum.elim w (frameFree ν lam))
        (Sum.elim (refineW .deg (wA ν μ lam)) (refineW .deg L))
        (I.map (rename Sum.inl)) ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl))) := by
  classical
  obtain ⟨P⟩ := GrMaps.nonempty_of_equiv (refineW_ne_zero _ (wT_deg μ ν lam))
    (fun i => LinCone.ne_zero_of_deg (hw i)) hi e he
  have hm : (tangentConeIdeal (unionIdeal μ ν lam)).map (rename (swap μ ν lam)) =
      tangentConeIdeal (unionIdeal ν μ lam) := by
    rw [swap_ideal μ ν lam, tangentConeIdeal_comap_renameEquiv]
    exact Ideal.map_comap_of_surjective _ (renameEquiv ℂ (swap μ ν lam)).surjective _
  let S := ((P.symm.trans (GrMaps.rename (swap μ ν lam))).trans (GrMaps.ofEq hm)).castW
    rfl (show wT' μ ν lam ∘ (swap μ ν lam).symm = wT' ν μ lam by
      funext v; rcases v with v | v | v <;> rfl)
  obtain ⟨L,E,hL,hχ,hE⟩ := WGA.windowGermTCw ν μ lam hle (by omega)
  refine ⟨L,hL,hχ,?_⟩
  have src : refineW .deg (Sum.elim (wT ν μ lam) (glWt ν lam)) =
      Sum.elim (wT' ν μ lam) (frameFree ν lam) := by funext v; cases v <;> rfl
  have dst : refineW .deg (Sum.elim (wA ν μ lam) L) =
      Sum.elim (refineW .deg (wA ν μ lam)) (refineW .deg L) := by
    funext v; cases v <;> rfl
  rw [src, dst] at hE
  have hn : ∀ v, Sum.elim (wT' ν μ lam) (frameFree ν lam) v ≠ 0 := by
    rintro (v|v)
    · exact refineW_ne_zero _ (wT_deg _ _ _) v
    · exact refineW_ne_zero _ (glWt_deg _ _) v
  have hn' : ∀ v, Sum.elim (refineW .deg (wA ν μ lam)) (refineW .deg L) v ≠ 0 := by
    rintro (v|v)
    · exact refineW_ne_zero _ (wA_deg _ _ _) v
    · exact refineW_ne_zero _ hL v
  obtain ⟨Q⟩ := GrMaps.nonempty_of_equiv hn hn' (by
    rw [tangentConeIdeal_map_rename_inl]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ (TCA_homogeneous _ _ _)) E hE
  exact ⟨(((S.sumFree (frameFree ν lam)).trans
    (GrMaps.ofEq (tangentConeIdeal_map_rename_inl _).symm)).trans Q).trans
      (GrMaps.ofEq (tangentConeIdeal_map_rename_inl _))⟩

/-- Every union cone admits a stabilized presentation with a simultaneous
component action on the framed factor. Its plane restriction is the original
union action times the changes of frame. -/
theorem union_window (A : TangentCoordinates μ ν lam)
    (hle : ν ≤ lam) (hs : μ.size + ν.size = lam.size) :
    ∃ L : Fin (2 * ν.size + μ.size) → Weight, (∀ i, L i .deg = 0) ∧
      ∑ i, ex (L i) = smoothChar ν lam ∧
      Nonempty (GrMaps (Sum.elim A.weight (frameFree ν lam))
        (Sum.elim (plane ∘ frameWeight μ ν lam) (refineW .deg L))
        (A.coneIdeal.map (rename Sum.inl))
        ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl))) := by
  obtain ⟨e,he⟩ := A.cone_equiv
  rw [show plane ∘ frameWeight μ ν lam = refineW .deg (wA ν μ lam) from
    funext plane_frameWeight]
  exact window_maps hle hs A.degree A.homogeneous e he

/-- For each insertion, identify any flow presentation with the same
original framed cone, specialized at the gap vector. Only the smooth and
frame variables depend on the inserted shapes. -/
theorem inserted_window (hs : SchurSupported μ ν lam) (g : Gap ν lam → ℕ)
    (B : Cone.Presentation μ (expand g ν) (expand g lam)) :
    ∃ L : Fin (2 * (expand g ν).size + μ.size) → Weight, (∀ i, L i .deg = 0) ∧
      ∑ i, ex (L i) = smoothChar (expand g ν) (expand g lam) ∧
      Nonempty (GrMaps (Sum.elim (addDeg ∘ B.weight) (frameFree (expand g ν) (expand g lam)))
        (Sum.elim (specialize plane ratios g ∘ frameWeight μ ν lam) (refineW .deg L))
        (B.ideal.map (rename Sum.inl))
        ((tangentConeIdeal (Aideal ν μ lam)).map (rename Sum.inl))) := by
  classical
  have h := inserted_expand g hs.diagrams_le.2
  have hl := expand_le g hs.diagrams_le.2
  obtain ⟨L,hL,hχ,⟨P⟩⟩ := window_maps hl (h.size hs hl) (refineW_deg _ B.plane)
    B.homogeneous B.equiv B.forward
  obtain ⟨e,he⟩ := h.frame_transport μ
  have hn : ∀ v, (specialize plane ratios g ∘ frameWeight μ ν lam) v ≠ 0 := by
    intro v
    rw [Function.comp_apply, h.frame_weight]
    exact refineW_ne_zero _ (wA_deg _ _ _) _
  obtain ⟨Q⟩ := GrMaps.nonempty_of_equiv hn (refineW_ne_zero _ (wA_deg _ _ _))
    (TCA_homogeneous _ _ _) e he
  exact ⟨L,hL,hχ,⟨P.trans (Q.symm.sumFree _)⟩⟩

end MacdonaldFlow.Component
