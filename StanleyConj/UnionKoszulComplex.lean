import StanleyConj.UnionFibreKoszul
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# The coordinate Koszul cochain complex

For polynomial modules over a commutative base, the coordinate differences of the diagonal
act on linear maps by commuting operators. Alternating their action gives the Koszul
differential in every degree. This is the cochain form of the exterior differential in the
[Stacks Project, Tag 0621](https://stacks.math.columbia.edu/tag/0621).

For the ordered fibres of Appendix F the variables are the two plane coordinates for each
label. This construction gives the underlying complex before taking block invariants.
-/

open CategoryTheory MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

variable {R : Type*} [CommRing R]

section Alternating

variable {V E : Type*} [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
variable (D : V →ₗ[R] Module.End R E) {n : ℕ}

/-- Applying one operator to the value of an alternating cochain, with its argument
kept separate for the alternating sum that defines the Koszul differential. -/
private def koszulAction (a : V [⋀^Fin n]→ₗ[R] E) :
    V →ₗ[R] V [⋀^Fin n]→ₗ[R] E where
  toFun x := (D x).compAlternatingMap a
  map_add' x y := by rw [map_add, LinearMap.add_compAlternatingMap]
  map_smul' r x := by simp

/-- The Koszul cochain differential associated to a linear family of operators.
It alternately omits each argument and applies that argument's operator to the value. -/
def koszulCochainDifferential (n : ℕ) :
    (V [⋀^Fin n]→ₗ[R] E) →ₗ[R] V [⋀^Fin (n+1)]→ₗ[R] E where
  toFun a := AlternatingMap.alternatizeUncurryFin (koszulAction D a)
  map_add' a b := by
    rw [← AlternatingMap.alternatizeUncurryFin_add]
    congr 1
    ext x v
    simp [koszulAction]
  map_smul' r a := by
    rw [← AlternatingMap.alternatizeUncurryFin_smul]
    congr 1
    ext x v
    simp [koszulAction]

/-- On a tuple of vectors, the Koszul differential is the signed sum of the operator
for each vector applied to the cochain on the tuple with that vector removed. -/
theorem koszulCochainDifferential_apply (a : V [⋀^Fin n]→ₗ[R] E) (v : Fin (n + 1) → V) :
    koszulCochainDifferential D n a v =
      ∑ i : Fin (n + 1), (-1 : ℤˣ) ^ (i : ℕ) • D (v i) (a (i.removeNth v)) :=
  AlternatingMap.alternatizeUncurryFin_apply _ _

/-- Successive Koszul differentials compose to zero for commuting operators. For
each pair of omitted arguments the two orders give the same composite with opposite signs. -/
theorem koszulCochainDifferential_sq (hc : ∀ x y, Commute (D x) (D y)) (n : ℕ) :
    (koszulCochainDifferential D (n+1)).comp (koszulCochainDifferential D n) = 0 := by
  apply LinearMap.ext
  intro a
  let B : V →ₗ[R] V →ₗ[R] V [⋀^Fin n]→ₗ[R] E := {
    toFun := fun x => ((D x).compAlternatingMapₗ R).comp (koszulAction D a)
    map_add' := fun x y => by ext z v; simp [koszulAction]
    map_smul' := fun r x => by ext z v; simp [koszulAction] }
  have symm (x y : V) : B x y = B y x := by
    apply AlternatingMap.ext
    intro v
    exact LinearMap.congr_fun (hc x y).eq (a v)
  change AlternatingMap.alternatizeUncurryFin _ = 0
  rw [← AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric symm]
  congr 1
  apply LinearMap.ext
  intro x
  apply AlternatingMap.ext
  intro v
  simp [B, koszulAction, koszulCochainDifferential, AlternatingMap.alternatizeUncurryFin_apply,
    LinearMap.map_smul_of_tower]

end Alternating

variable {σ : Type*} (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
variable [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R) N]
variable [IsScalarTower R (MvPolynomial σ R) M] [IsScalarTower R (MvPolynomial σ R) N]

/-- The two actions of a polynomial on a base-linear map, subtracted in the order
target minus source. Restricting to linear polynomials gives the coordinate differences. -/
private def polynomialCommutator :
    MvPolynomial σ R →ₗ[R] Module.End R (M →ₗ[R] N) where
  toFun p := {
    toFun := fun φ => (DistribSMul.toLinearMap R N p).comp φ - φ.comp (DistribSMul.toLinearMap R M p)
    map_add' := fun φ ψ => by ext m; simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    map_smul' := fun c φ => by ext m; simp [smul_sub] }
  map_add' p q := by ext φ m; simp [add_smul]; abel
  map_smul' c p := by ext φ m; simp [smul_assoc, smul_sub]

/-- A vector in the free coordinate module acts by the linear combination of coordinate
commutators with those coefficients. Both actions are defined over the original base ring. -/
def coordinateKoszulAction :
    (σ →₀ R) →ₗ[R] Module.End R (M →ₗ[R] N) :=
  (polynomialCommutator M N).comp (Finsupp.linearCombination R X)

/-- A linear combination of coordinates acts by its target multiplication minus
its source multiplication, including on nonreduced polynomial quotients. -/
theorem coordinateKoszulAction_apply (v : σ →₀ R) (φ : M →ₗ[R] N) (m : M) :
    coordinateKoszulAction M N v φ m = (Finsupp.linearCombination R (X (R := R)) v) • φ m -
      φ ((Finsupp.linearCombination R (X (R := R)) v) • m) := rfl

/-- Coordinate commutators commute. Left and right multiplication commute with each
other, and polynomial multiplication commutes on each side. -/
theorem coordinateKoszulAction_commute (x y : σ →₀ R) :
    Commute (coordinateKoszulAction M N x) (coordinateKoszulAction M N y) := by
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro m
  simp [Module.End.mul_apply, coordinateKoszulAction, polynomialCommutator,
    smul_smul, mul_comm, map_sub]
  abel

/-- The cochain complex of coordinate differences on linear maps between two
polynomial modules. Degree `n` consists of alternating `n`-forms on the free
coordinate module with values in base-linear maps from `M` to `N`. -/
def coordinateKoszulComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun n => ModuleCat.of R ((σ →₀ R) [⋀^Fin n]→ₗ[R] (M →ₗ[R] N)))
    (fun n => ModuleCat.ofHom
      (koszulCochainDifferential (coordinateKoszulAction (σ := σ) (R := R) M N) n))
    (fun n => ModuleCat.hom_ext (koszulCochainDifferential_sq _
      (coordinateKoszulAction_commute (σ := σ) (R := R) M N) n))

/-- With finitely many coordinates the cochain complex vanishes above their number.
An alternating form in that degree is determined by values on distinct basis vectors,
and there are too few basis vectors to supply a tuple of that length. -/
theorem isZero_coordinateKoszulComplex_above_card [Fintype σ] (n : ℕ) (hn : Fintype.card σ < n) :
    Limits.IsZero ((coordinateKoszulComplex (σ := σ) (R := R) M N).X n) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro a
  apply (Finsupp.basisSingleOne : Module.Basis σ R (σ →₀ R)).ext_alternating
  intro v hv
  have := Fintype.card_le_of_injective v hv
  simp only [Fintype.card_fin] at this
  omega

/-- Identifying degree zero with linear maps, the first differential on a coordinate
basis vector is the previously defined `coordinateKoszulD₀`. This fixes the sign used
in the ordered-fibre Hom and restriction calculations. -/
theorem coordinateKoszulDifferential_zero_apply (φ : M →ₗ[R] N) (i : σ) :
    koszulCochainDifferential (coordinateKoszulAction M N) 0
      (AlternatingMap.constOfIsEmpty R (σ →₀ R) (Fin 0) φ) (fun _ => Finsupp.single i 1) =
    coordinateKoszulD₀ M N φ i := by
  simp [koszulCochainDifferential, AlternatingMap.alternatizeUncurryFin_apply, koszulAction,
    coordinateKoszulAction, polynomialCommutator, coordinateKoszulD₀]

/-- A degree-zero cochain is closed in the full complex exactly when its base-linear
map is linear over the polynomial ring. Values on single coordinate vectors detect
the first differential, since those vectors form a basis of the free coordinate module. -/
theorem coordinateKoszul_closed_zero_iff (φ : M →ₗ[R] N) :
    koszulCochainDifferential (coordinateKoszulAction M N) 0
      (AlternatingMap.constOfIsEmpty R (σ →₀ R) (Fin 0) φ) = 0 ↔
      ∀ (p : MvPolynomial σ R) (m : M), φ (p • m) = p • φ m := by
  rw [← mem_ker_coordinateKoszulD₀_iff, LinearMap.mem_ker]
  constructor
  · intro h
    funext i
    rw [← coordinateKoszulDifferential_zero_apply, h]
    rfl
  · intro h
    apply (Finsupp.basisSingleOne : Module.Basis σ R (σ →₀ R)).ext_alternating
    intro v _
    have hv : (fun j => Finsupp.single (v j) (1 : R)) = fun _ => Finsupp.single (v 0) 1 :=
      _root_.funext fun j => congrArg (fun k => Finsupp.single (v k) 1) (Fin.eq_zero j)
    rw [Finsupp.coe_basisSingleOne, hv, coordinateKoszulDifferential_zero_apply, h]
    rfl

end
end UnionCorr.Isospectral
