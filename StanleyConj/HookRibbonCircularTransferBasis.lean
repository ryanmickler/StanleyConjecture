import StanleyConj.HookRibbonShellingBasis
import StanleyConj.HookRibbonFiniteTransferProducts
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Special fibre product bases from pure shellings

We instantiate the face coefficient test of Codex, *Finite transfer for
the circular initial ideal*, unpublished `hook-transfer/progress.md` at
`b2dcc10`, §5. Number the sites by distinct scalars. The powers of these
scalars give a single parameter matrix whose restriction to each facet
is the transpose of a Vandermonde matrix. This supplies the hypothesis
of `Shelling.parameterMatrix_bijective` at every cutoff, including when
the common facet size is zero.
-/

noncomputable section

namespace SymFun.HookRibbon.Shelling

open Finset

variable {E E' : Type} [DecidableEq E] [DecidableEq E'] {m : ℕ}
  {F : Fin m → Finset E}

/-- Relabeling the sites by an embedding preserves restriction sets.
Erasing the image of a site commutes with mapping a facet. -/
theorem restriction_map (e : E ↪ E') (F : Fin m → Finset E) (i : Fin m) :
    restriction (fun j => (F j).map e) i = (restriction F i).map e := by
  simp only [restriction,filter_map,Function.comp_def,← map_erase,map_subset_map]

/-- An embedding of the site set preserves the given shelling order. -/
theorem IsShelling.map (hs : IsShelling F) (e : E ↪ E') :
    IsShelling (fun i => (F i).map e) := by
  intro i j hji
  rw [restriction_map,map_subset_map]
  exact hs i j hji

/-- Changing coordinates by a bijection sends the face family to its image. -/
theorem faces_map_equiv (e : E ≃ E') (F : Fin m → Finset E) :
    faces (fun i => (F i).map e.toEmbedding) =
      (faces F).image (Finset.map e.toEmbedding) := by
  ext S
  rw [mem_faces,mem_image]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨S.map e.symm.toEmbedding,mem_faces.mpr ⟨i,map_symm_subset.mpr hi⟩,?_⟩
    ext x
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨i,hi⟩ := mem_faces.mp hT
    exact ⟨i,map_subset_map.mpr hi⟩

end SymFun.HookRibbon.Shelling

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Finset Shelling

variable {E : Type} [DecidableEq E] [Fintype E] {m d : ℕ}
  {F : Fin m → Finset E}

/-- The restriction monomials of any pure shelling satisfy the
special fibre product basis test over every infinite field. The
cutoff bounds the sum of the restriction size and parameter degree. -/
theorem ProductBasis.of_shelling (K : Type) [Field K] [Infinite K]
    (hs : IsShelling F) (hsize : ∀ i, (F i).card = d) (n : ℕ) :
    ProductBasis K (faces F) d n (fun i => squarefreeExponent (restriction F i))
      (fun i => (restriction F i).card) := by
  let e (i : Fin m) : Fin d ≃ ↥(F i) := (equivFinOfCardEq (hsize i)).symm
  let x : E ↪ K := (Fintype.equivFin E).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  let A : Matrix (Fin d) E K := Matrix.of fun j s => x s ^ j.val
  apply ProductBasis.of_bijective A
  apply parameterMatrix_bijective hs e
  intro i
  let y := x ∘ facetEmbedding (e i)
  have he : A.submatrix id (facetEmbedding (e i)) = (Matrix.vandermonde y).transpose := by
    ext j k
    rw [Matrix.transpose_apply,Matrix.vandermonde_apply]
    rfl
  rw [he,Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,isUnit_iff_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff]
  exact x.injective.comp (facetEmbedding (e i)).injective

end SymFun.HookRibbon.Circular.FiniteTransfer
