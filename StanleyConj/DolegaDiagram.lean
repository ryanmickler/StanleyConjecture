import StanleyConj.DolegaAssembly
import StanleyConj.DolegaRefinementLocalization

/-!
# The endpoint algebras as a diagram on set partitions

This file puts the algebras (3) of `notes/macdonald_cumulants/schur_positivity.md` and their
restriction maps into a diagram on set partitions, the input of the complex (5). Each algebra is a
product, over the allocations of the labels to the blocks, of quotients of one polynomial ring in
the labelled coordinates. The restriction maps are induced by the identity on that polynomial ring.
In the algebra for the finest partition each horizontal coordinate differs from the shift of its
input by a nilpotent. This implies that a refinement map is an isomorphism wherever the inputs it
separates have different shifts, also when the algebras are not reduced.
-/

namespace Dolega
noncomputable section

open MvPolynomial Dolega.Complex

variable {ι σ : Type} [Fintype ι]

/-- The endpoint modules have split projections onto finite-dimensional spaces, one for each
bidegree, that commute with the refinement maps, and the Hilbert series of these spaces at π has
numerator f π. -/
def HasPieces (A : Diagram.{0,0,0} (MvPolynomial σ ℂ) (Setoid ι))
    (f : Setoid ι → MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ (V : Bidegree → Diagram.{0,0,0} ℂ (Setoid ι)),
    (∀ b π, FiniteDimensional ℂ ((V b).obj π)) ∧ Nonempty (Slices.Pieces A V) ∧
    ∀ π, HasNumerator (Fintype.card ι - 1) (fun b => Module.finrank ℂ ((V b).obj π)) (f π)

namespace Refinement
variable {L R S : Type} [CommRing S] [CommRing R] [Algebra S R]
  {c : L → ι} {z : L × Fin 2 → R} {J : ∀ π, Ideals S c π}

/-- The diagram on set partitions with the algebras (3) and their refinement maps. -/
def diagram (hJ : ∀ π, Presents z (J π)) : Diagram S (Setoid ι) where
  obj π := Product (J π)
  res {x y} h := (refinement (hJ y) (hJ x) h).toLinearMap
  res_id {x} a := DFunLike.congr_fun (refinement_id (hJ x)) a
  res_comp {x y w} h k a := DFunLike.congr_fun (refinement_comp (hJ w) (hJ y) (hJ x) k h) a

section
variable [Finite L] [Algebra (MvPolynomial σ ℂ) R]
  {u : ι → MvPolynomial σ ℂ} {K : ∀ π, Ideals (MvPolynomial σ ℂ) c π}

omit [Fintype ι] in
/-- In this diagram a refinement map is an isomorphism at every prime that contains none of the
differences of the shifts it separates. -/
theorem diagram_separation (hK : ∀ π, Presents z (K π)) (hz : Supported u c z) :
    Exact.IsomorphismsOnSeparation (diagram hK) u := by
  intro p _ π τ h hs
  exact refinement_localized_bijective (hK π) (hK τ) hz h (M := p.primeCompl) hs

/-- The diagram of the algebras (3) has a relative resolution for every family of graded projections
with the given endpoint numerators. -/
theorem resolution_of_presents [Fintype σ] (hsize : Fintype.card ι = Fintype.card σ + 1)
    (hK : ∀ π, Presents z (K π)) (hz : Supported u c z)
    (h0 : ∃ i, u i = 0) (hx : ∀ j, ∃ i, u i = X j)
    (hff : ∀ π, Module.Finite (MvPolynomial σ ℂ) (Product (K π)) ∧
      Module.Flat (MvPolynomial σ ℂ) (Product (K π)))
    {f : Setoid ι → MvPolynomial (Fin 2) ℤ} (hg : HasPieces (diagram hK) f) :
    Nonempty (RelativeResolution f) := by
  obtain ⟨V, hV, ⟨G⟩, hnum⟩ := hg
  exact ⟨G.resolution hsize (fun π => (hff π).1) (fun π => (hff π).2) u h0 hx
    (diagram_separation hK hz) hnum⟩

end
end Refinement
end
end Dolega
