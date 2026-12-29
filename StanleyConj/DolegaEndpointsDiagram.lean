import StanleyConj.DolegaEndpointsOrigin
import StanleyConj.DolegaDiagram

/-!
# The graded pieces of the diagram of algebras

This file applies the preceding constructions to a diagram of modules indexed by set partitions,
such as the algebras (3) with the refinement maps in §3 of
`notes/macdonald_cumulants/schur_positivity.md`. If the scaling and the permutations of the labels
act on every module and commute with the maps of the diagram, then the multiplicity spaces in each
bidegree form a diagram, which is a summand of the original one. For finite flat modules the theorem
`Actions.hasPieces` gives the projections and the Hilbert series that the resolution (5) requires.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Module Equiv Dolega.Complex
open scoped Dolega.Slices

variable {ι σ L : Type} [Fintype ι] [Fintype σ] [Fintype L]
    {z : Fin 2 → ℂ} {A : Diagram.{0,0,0} (MvPolynomial σ ℂ) (Setoid ι)}

/-- Constants act through the base ring at each endpoint. -/
scoped instance objTower (B : Diagram.{0,0,0} (MvPolynomial σ ℂ) (Setoid ι)) (x : Setoid ι) :
    IsScalarTower ℂ (MvPolynomial σ ℂ) (B.obj x) :=
  IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) _

/-- The scaling and the permutations of the labels acting on every module of a diagram, compatibly
with its maps. -/
structure Actions (z : Fin 2 → ℂ) (L : Type)
    (A : Diagram.{0,0,0} (MvPolynomial σ ℂ) (Setoid ι)) where
  /-- The two commuting actions at each endpoint. -/
  family : ∀ x, Family z (Perm L) σ (A.obj x)
  /-- Refinement commutes with scaling. -/
  scales : ∀ {x y} (h : x ≤ y) v, (family x).op (A.res h v) = A.res h ((family y).op v)
  /-- Refinement is equivariant for the permutations. -/
  permutes : ∀ {x y} (h : x ≤ y) g v, A.res h ((family y).ρ g v) = (family x).ρ g (A.res h v)

namespace Actions
variable (D : Actions z L A) {V : FDRep ℂ (Perm L)} (c : OrbitSection V)

omit [Fintype ι] [Fintype σ] in
/-- The maps of the diagram commute with the projections onto the multiplicity spaces in each
bidegree. -/
theorem natural {x y : Setoid ι} (h : x ≤ y) (b) (v) :
    (D.family x).select c b (A.res h v) = A.res h ((D.family y).select c b v) :=
  (D.family y).select_natural (D.family x).toWeights c ((A.res h).restrictScalars ℂ)
    (D.scales h) (D.permutes h) b v

/-- The diagram of multiplicity spaces in bidegree b. -/
def image (b : Bidegree) : Diagram.{0,0,0} ℂ (Setoid ι) where
  obj x := ((D.family x).select c b).range
  res {x y} h := (((A.res h).restrictScalars ℂ).comp
    ((D.family y).select c b).range.subtype).codRestrict _ (by
      rintro ⟨_, v, rfl⟩
      exact ⟨_, D.natural c h b v⟩)
  res_id v := Subtype.ext (A.res_id v.val)
  res_comp h k v := Subtype.ext (A.res_comp h k v.val)

/-- The multiplicity spaces are natural summands of the diagram, and each element has only finitely
many nonzero components. -/
def pieces : Slices.Pieces A (D.image c) where
  proj b x := ((D.family x).select c b).rangeRestrict
  incl b x := ((D.family x).select c b).range.subtype
  split b x := by
    rintro ⟨_, v, rfl⟩
    exact Subtype.ext ((D.family x).select_idem c b v)
  project b _ _ h v := Subtype.ext (D.natural c h b v)
  include_d _ _ _ _ _ := rfl
  finite x v := by
    refine ((D.family x).finite v).subset ?_
    intro b hb he
    apply hb
    apply Subtype.ext
    change c.project (D.family x).ρ ((D.family x).proj b v) = 0
    rw [he, map_zero]

include c in
/-- A finite flat diagram with a scaling and an action of the permutations has the graded pieces
that the resolution (5) requires. The number of shifts is one less than the number of inputs. The
numerators of the Hilbert series are the multiplicity polynomials of the fibres at the origin. -/
theorem hasPieces [∀ x, Module.Finite (MvPolynomial σ ℂ) (A.obj x)]
    [∀ x, Module.Flat (MvPolynomial σ ℂ) (A.obj x)]
    (hd : Fintype.card ι - 1 = Fintype.card σ) :
    HasPieces A (fun x => (D.family x).grading.numerator V) := by
  refine ⟨D.image c, fun b x => ((D.family x).graded_numerator c).1 b, ⟨D.pieces c⟩, ?_⟩
  intro x
  rw [hd]
  exact ((D.family x).graded_numerator c).2

end Actions
end
end Dolega.Endpoints
