import StanleyConj.DolegaRefinementTensor
import StanleyConj.UnionProcesiFreeOpen
import StanleyConj.UnionIsospectralInvariants

/-!
# The algebras of allocations for ordered covers of charts

This file takes the ideals of `StanleyConj.DolegaRefinement` to be those of Haiman's ordered covers,
pulled back along maps from a base to the charts of the Hilbert schemes (§§2–3, (2)–(3), of
`notes/macdonald_cumulants/schur_positivity.md`). The horizontal variable is `X 0`, as in
`UnionCorr.cellMono`.

The isospectral Hilbert scheme is the reduced fibre product of Haiman, *Hilbert schemes, polygraphs,
and the Macdonald positivity conjecture*, arXiv:math/0010246v2, Definition 3.2.4, p. 9,
https://arxiv.org/pdf/math/0010246v2#page=9. The radical is taken on the universal chart, before
pulling back, so the pulled-back algebras can have nilpotent elements. They are finite and flat over
the base. For at least one label this uses Haiman's Theorem 1, p. 19, with §5.1, p. 57, which the
library admits as `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`. For no labels the
algebra is the base ring.

The comparison over the open set of distinct shifts is a hypothesis in this file. The refinement
maps and their local isomorphisms are deduced from it.
-/

open MvPolynomial
open UnionCorr (ChartRing chartFamilyEquiv)
open UnionCorr.Isospectral
open scoped Classical

namespace Dolega.Refinement
noncomputable section

variable {S I L B : Type} [CommRing S] [Algebra ℂ S] [Finite L]

/-- A map from the base to a chart of a Hilbert scheme, with as many labels as the diagram of the
chart has cells. -/
structure Chart (S L : Type) [CommRing S] [Algebra ℂ S] [Finite L] where
  /-- The indexing diagram of the monomial chart. -/
  shape : YoungDiagram
  /-- The morphism from the common base to this chart. -/
  point : ChartRing shape →ₐ[ℂ] S
  /-- The labels have the required cardinality. -/
  size : Nat.card L = shape.size

variable (A : Chart S L)

/-- The ideal of the ordered cover of the family. With no labels it is the zero ideal, and the
algebra is the base ring. -/
def Chart.ideal : Ideal (Plane S L) := by
  let := Fintype.ofFinite L
  exact if Nonempty L then orderedSpectrumFibreIdeal A.shape L A.point else ⊥

/-- With no labels the algebra is the base ring. -/
def Chart.emptyEquiv [IsEmpty L] : (Plane S L ⧸ A.ideal) ≃ₐ[S] S := by
  rw [Chart.ideal, ite_eq_right (not_nonempty_iff.mpr inferInstance)]
  exact (AlgEquiv.quotientBot S _).trans (isEmptyAlgEquiv S _)

/-- The algebra of an ordered cover is finite over the base. -/
theorem Chart.finite : Module.Finite S (Plane S L ⧸ A.ideal) := by
  let := Fintype.ofFinite L
  cases isEmpty_or_nonempty L with
  | inl h => exact Module.Finite.equiv A.emptyEquiv.symm.toLinearEquiv
  | inr h =>
    rw [Chart.ideal, ite_eq_left h]
    exact orderedSpectrumFibre_finite A.point

/-- The algebra of an ordered cover is flat over the base. For at least one label this uses Haiman's
theorem, admitted in `StanleyConj.UnionProcesiFreeOpen`. -/
theorem Chart.flat : Module.Flat S (Plane S L ⧸ A.ideal) := by
  let := Fintype.ofFinite L
  cases isEmpty_or_nonempty L with
  | inl h => exact Module.Flat.of_linearEquiv A.emptyEquiv.toLinearEquiv
  | inr h =>
    rw [Chart.ideal, ite_eq_left h]
    exact orderedSpectrumFibre_flat A.point (by simpa only [Nat.card_eq_fintype_card] using A.size)

/-- If a power of x − u lies in the plane ideal of the family, the same power of x_l − u lies in the
ideal of the ordered cover, for every label l. -/
theorem Chart.horizontal {u : S} {n : ℕ}
    (hu : (X (0 : Fin 2) - C u) ^ n ∈ (chartFamilyEquiv A.shape A.point).val)
    (l : L) : (X (l, (0 : Fin 2)) - C u) ^ n ∈ A.ideal := by
  let := Fintype.ofFinite L
  rw [Chart.ideal, ite_eq_left (show Nonempty L from ⟨l⟩)]
  have h := chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal A.point l hu
  change rename (Prod.mk l) ((X (0 : Fin 2) - C u) ^ n) ∈ orderedSpectrumFibreIdeal A.shape L A.point at h
  simpa only [map_pow, map_sub, rename_X, rename_C] using h

/-- Renaming the labels preserves the ideal of the ordered family. -/
theorem Chart.rename (e : Equiv.Perm L) :
    A.ideal.map (MvPolynomial.rename (e.prodCongr (Equiv.refl (Fin 2)))) = A.ideal := by
  let := Fintype.ofFinite L
  rw [Chart.ideal]
  split
  · exact map_rename_orderedSpectrumFibreIdeal e A.point
  · exact Ideal.map_bot

variable {b : L → B} {c : L → I} {π τ : Setoid I}

/-- The chart of each block is indexed by its own set of labels. -/
abbrev Charts (S : Type) [CommRing S] [Algebra ℂ S] (b : L → B) :=
  ∀ i, Chart S {l // b l = i}

/-- The ordered ideals of a family of charts, one per block. -/
def chartBlocks (F : Charts S b) : Blocks S b := fun i => (F i).ideal

/-- If the plane ideal of every input contains a power of x − uᵢ, each horizontal coordinate of the
reference algebra differs from the shift of its input by a nilpotent. -/
theorem supported_charts (F : Charts S c) (u : I → S)
    (hu : ∀ i, ∃ n : ℕ, (X (0 : Fin 2) - C (u i)) ^ n ∈
      (chartFamilyEquiv (F i).shape (F i).point).val) :
    Supported u c (coordinate (chartBlocks F)) := by
  apply supported_tensor
  intro i l
  obtain ⟨n, hn⟩ := hu i
  exact ⟨n, (F i).horizontal hn l⟩

variable [Finite I]

/-- The reference algebra, the tensor product of the ordered covers of the inputs, is flat. -/
theorem chartTensor_flat (F : Charts S c) : Module.Flat S (Tensor (chartBlocks F)) := by
  let : ∀ i, Module.Flat S (Plane S {l // c l = i} ⧸ chartBlocks F i) :=
    fun i => (F i).flat
  exact tensor_flat _

/-- The ideals of the tensor products in (3), for ordered covers of charts. -/
abbrev chartIdeals (F : ∀ a : Allocation c π, Charts S a.val) : Ideals S c π :=
  tensorIdeals (fun a => chartBlocks (F a))

/-- The quotient for each allocation is finite over the base. -/
theorem chartIdeal_finite (F : ∀ a : Allocation c π, Charts S a.val) (a : Allocation c π) :
    Module.Finite S (Plane S L ⧸ chartIdeals F a) := by
  let : ∀ i, Module.Finite S (Plane S {l // a.val l = i} ⧸ chartBlocks (F a) i) :=
    fun i => (F a i).finite
  exact tensorIdeal_finite _

/-- The quotient for each allocation is flat over the base. -/
theorem chartIdeal_flat (F : ∀ a : Allocation c π, Charts S a.val) (a : Allocation c π) :
    Module.Flat S (Plane S L ⧸ chartIdeals F a) := by
  let : ∀ i, Module.Flat S (Plane S {l // a.val l = i} ⧸ chartBlocks (F a) i) :=
    fun i => (F a i).flat
  exact tensorIdeal_flat _

/-- The algebra (3) is finite and flat over the base. Inputs may be empty. -/
theorem chartProduct_finite_flat (F : ∀ a : Allocation c π, Charts S a.val) :
    Module.Finite S (Product (chartIdeals F)) ∧ Module.Flat S (Product (chartIdeals F)) := by
  let := chartIdeal_finite F
  let := chartIdeal_flat F
  exact ⟨product_finite _, product_flat _⟩

/-- If the relations agree after localization at a set of nonzero elements, they agree over the
whole base. The flatness of the ordered covers comes from the library, so the comparison after
localization is the only hypothesis. -/
theorem chartPresentation [IsDomain S] (D : Charts S c)
    (F : ∀ a : Allocation c π, Charts S a.val) {M : Submonoid S} (hm : (0 : S) ∉ M)
    (ho : PresentsOn M (coordinate (chartBlocks D)) (chartIdeals F)) :
    Presents (coordinate (chartBlocks D)) (chartIdeals F) := by
  let := chartTensor_flat D
  let := chartIdeal_flat F
  exact ho.descend hm

/-- The refinement map between the algebras (3) of ordered covers. It is constructed from the
comparisons after localization. -/
def chartRefinement [IsDomain S] (D : Charts S c)
    (F : ∀ a : Allocation c π, Charts S a.val)
    (G : ∀ a : Allocation c τ, Charts S a.val) {M : Submonoid S} (hm : (0 : S) ∉ M)
    (hf : PresentsOn M (coordinate (chartBlocks D)) (chartIdeals F))
    (hg : PresentsOn M (coordinate (chartBlocks D)) (chartIdeals G)) (h : τ ≤ π) :
    Product (chartIdeals F) →ₐ[S] Product (chartIdeals G) :=
  refinement (chartPresentation D F hm hf) (chartPresentation D G hm hg) h

/-- The local isomorphism of §3 for ordered covers. The refinement map is bijective after inverting
the differences of the shifts that this refinement separates. The set M, where all relations are
compared, may invert more. -/
theorem chartRefinement_localized_bijective [IsDomain S] (D : Charts S c)
    (F : ∀ a : Allocation c π, Charts S a.val)
    (G : ∀ a : Allocation c τ, Charts S a.val) {M : Submonoid S} (hm : (0 : S) ∉ M)
    (hf : PresentsOn M (coordinate (chartBlocks D)) (chartIdeals F))
    (hg : PresentsOn M (coordinate (chartBlocks D)) (chartIdeals G)) (h : τ ≤ π)
    (u : I → S) (hu : ∀ i, ∃ n : ℕ, (X (0 : Fin 2) - C (u i)) ^ n ∈
      (chartFamilyEquiv (D i).shape (D i).point).val)
    {N : Submonoid S} (hs : Separates u N π τ) :
    Function.Bijective (LocalizedModule.map N (chartRefinement D F G hm hf hg h).toLinearMap) :=
  refinement_localized_bijective (chartPresentation D F hm hf)
    (chartPresentation D G hm hg) (supported_charts D u hu) h hs

end
end Dolega.Refinement
