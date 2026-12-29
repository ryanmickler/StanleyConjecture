import StanleyConj.DolegaGradedExact
import StanleyConj.DolegaChainsSeries

/-!
# Projecting the partition diagram to each bidegree

This file shows that graded projections on the endpoint modules are enough for §§3–6 of
`notes/macdonald_cumulants/schur_positivity.md`. If the projections and inclusions commute with the
refinement maps, applying them at the last partition of each chain gives projections and inclusions
of the whole complex (5) that commute with the differential.
-/

namespace Dolega
noncomputable section

open Dolega.Complex

namespace Slices

section Natural

variable {R T P : Type*} [CommRing R] [CommRing T] [PartialOrder P]
  {A : Diagram R P} {B : Diagram T P}

/-- Additive transformations suffice for naturality, as projecting to a
bidegree need not commute with multiplication by a shift variable. -/
structure Transformation (A : Diagram R P) (B : Diagram T P) where
  /-- Component at each partition. -/
  map : ∀ x, A.obj x →+ B.obj x
  /-- Refining the partition commutes with the components. -/
  natural : ∀ {x y} (h : x ≤ y) v, map x (A.res h v) = B.res h (map y v)

namespace Transformation

variable (F : Transformation A B) {n : ℕ} {x y : P}

/-- Apply the transformation at the endpoint of each weak chain. -/
def raw (c : Raw A x n) : Raw B x n := fun z s => F.map z (c z s)

/-- Lowering the bound commutes with the transformation by naturality
on empty chains and by identity on all other coefficients. -/
theorem raw_restrict (h : x ≤ y) (c : Raw A y n) :
    F.raw (Complex.restrict A h _ c) = Complex.restrict B h _ (F.raw c) := by
  cases n with
  | zero =>
    funext z s
    cases s
    exact F.natural h _
  | succ => exact first_ext B fun _ _ => rfl

/-- Naturality for the augmented simplicial coboundary on weak chains. -/
theorem raw_delta (c : Raw A x n) :
    F.raw (delta A n c) = delta B n (F.raw c) := by
  induction n generalizing x with
  | zero => exact first_ext B fun _ h => F.raw_restrict h c
  | succ n ih =>
    apply first_ext B
    intro y h
    change F.raw (first A h (delta A _ c)) = _
    rw [first_delta, first_delta]
    have sub (v w : Raw A y (n+1)) : F.raw (v - w) = F.raw v - F.raw w := by
      funext z s
      exact map_sub (F.map z) _ _
    rw [sub, F.raw_restrict, ih]
    rfl

variable [OrderTop P]

/-- On the relative subcomplex, zeros on repetitions and zeros away
from the prescribed start are preserved by additivity. -/
def cochain (n : ℕ) : Cochain A n →+ Cochain B n where
  toFun c := ⟨F.raw c.val, by
    constructor
    · intro z s hs
      unfold raw
      rw [c.property.1 _ _ hs, map_zero]
    · intro y h hy
      change F.raw (first A h c.val) = 0
      rw [c.property.2 y h hy]
      funext z s
      exact map_zero (F.map z)⟩
  map_zero' := by
    apply Subtype.ext
    funext z s
    exact map_zero (F.map z)
  map_add' c e := by
    apply Subtype.ext
    funext z s
    exact map_add (F.map z) _ _

/-- The cochain maps commute with the signed differential of (6). -/
theorem cochain_d (c : Cochain A n) :
    F.cochain (n+1) (d A n c) = d B n (F.cochain n c) := by
  apply Subtype.ext
  change F.raw (d A n c).val = _
  rw [d_val, d_val]
  change F.raw (-delta A _ c.val) = -delta B _ (F.raw c.val)
  rw [← F.raw_delta]
  funext z s
  exact map_neg (F.map z) _

end Transformation
end Natural

variable {ι σ : Type} [Fintype ι]
  (A : Diagram.{0,0,0} (MvPolynomial σ ℂ) (Setoid ι))
  (V : Bidegree → Diagram.{0,0,0} ℂ (Setoid ι))

/-- Restrict scalars to the constants on each family of ordered functions. -/
scoped instance objModule (x : Setoid ι) : Module ℂ (A.obj x) :=
  Module.restrictScalars ℂ (MvPolynomial σ ℂ) _

/-- Complex scalars on the full cochains come from the shift ring. -/
scoped instance cochainModule (k : ℕ) : Module ℂ (Cochain A k) :=
  Module.restrictScalars ℂ (MvPolynomial σ ℂ) _

/-- The constants act through the shift ring on the cochain terms. -/
scoped instance cochainTower (k : ℕ) : IsScalarTower ℂ (MvPolynomial σ ℂ) (Cochain A k) :=
  IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) _

/-- Split graded projections on the modules of a partition diagram.
For a fixed Schur label, the index b records the two polynomial degrees. -/
structure Pieces where
  /-- Projection to the graded piece. -/
  proj : ∀ b x, A.obj x →ₗ[ℂ] (V b).obj x
  /-- Inclusion of the graded piece. -/
  incl : ∀ b x, (V b).obj x →ₗ[ℂ] A.obj x
  /-- Projection is a left inverse to inclusion. -/
  split : ∀ b x y, proj b x (incl b x y) = y
  /-- Refinement respects the projections. -/
  project : ∀ b {x y} (h : x ≤ y) v, proj b x (A.res h v) = (V b).res h (proj b y v)
  /-- Refinement respects the inclusions. -/
  include_d : ∀ b {x y} (h : x ≤ y) v, incl b x ((V b).res h v) = A.res h (incl b y v)
  /-- A single element of the algebra has finitely many nonzero components. -/
  finite : ∀ x v, {b | proj b x v ≠ 0}.Finite

namespace Pieces
variable {A V} (G : Pieces A V)

/-- Projection is an additive natural transformation. -/
def projectMap (b : Bidegree) : Transformation A (V b) where
  map x := (G.proj b x).toAddMonoidHom
  natural := G.project b

/-- Inclusion is an additive natural transformation. -/
def includeMap (b : Bidegree) : Transformation (V b) A where
  map x := (G.incl b x).toAddMonoidHom
  natural := G.include_d b

/-- Apply projection to the endpoint of each chain. -/
def projectCochain (b : Bidegree) (k : ℕ) : Cochain A k →ₗ[ℂ] Cochain (V b) k where
  toFun := (G.projectMap b).cochain k
  map_add' := map_add _
  map_smul' r c := by
    apply Subtype.ext
    funext π t
    exact map_smul (G.proj b π) r (c.val π t)

/-- Apply inclusion to the endpoint of each chain. -/
def includeCochain (b : Bidegree) (k : ℕ) : Cochain (V b) k →ₗ[ℂ] Cochain A k where
  toFun := (G.includeMap b).cochain k
  map_add' := map_add _
  map_smul' r c := by
    apply Subtype.ext
    funext π t
    exact map_smul (G.incl b π) r (c.val π t)

/-- A cochain has finite support in bidegrees because there are finitely
many strict chains and each endpoint coefficient has finite support. -/
theorem finite_degrees (k : ℕ) (c : Cochain A k) :
    {b | G.projectCochain b k c ≠ 0}.Finite := by
  let S (π : Setoid ι) (s : Chain π k) :=
    {b | G.proj b π (Chains.cochainEquiv A k c π s) ≠ 0}
  have h : (⋃ π, ⋃ s, S π s).Finite :=
    Set.finite_iUnion fun π => Set.finite_iUnion fun s => G.finite _ _
  apply h.subset
  intro b hb
  by_contra hzero
  apply hb
  apply (Chains.cochainEquiv (V b) k).injective
  rw [map_zero]
  funext π s
  change G.proj b π (Chains.cochainEquiv A k c π s) = 0
  by_contra hne
  exact hzero (Set.mem_iUnion.mpr ⟨π, Set.mem_iUnion.mpr ⟨s, hne⟩⟩)

/-- Graded endpoint projections give the split projections on the whole
cochain complex used by the exactness and finiteness argument. -/
def retracts : GradedRetracts (underlying (d A)) (fun b => d (V b)) where
  proj := G.projectCochain
  incl := G.includeCochain
  split b k c := by
    apply Subtype.ext
    funext π t
    exact G.split b π (c.val π t)
  project b _ _ := (G.projectMap b).cochain_d _
  include_d b _ _ := (G.includeMap b).cochain_d _
  finite := G.finite_degrees

end Pieces
end Slices
end
end Dolega
