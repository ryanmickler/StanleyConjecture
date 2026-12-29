import StanleyConj.DolegaEndpointsCounting
import StanleyConj.DolegaEndpointsTrace

/-!
# The trace at the origin as a sum over fixed allocations

This file writes the joint trace of the scaling and a permutation on the fibre of (3) in
`notes/macdonald_cumulants/schur_positivity.md` at the origin as a sum over the allocations that the
permutation fixes. It then reduces the character of the fibre to two statements. One computes the
trace on the component of a fixed allocation, and the other is the count in
`StanleyConj.DolegaEndpointsCounting`.
-/

namespace Dolega
noncomputable section
open Classical Equiv MvPolynomial Refinement Endpoints

namespace Endpoints.Reference

variable {I L σ R : Type} [CommRing R] [Algebra (MvPolynomial σ ℂ) R]
    [Fintype L] [Fintype σ] {z : Fin 2 → ℂ} {u : L × Fin 2 → R}
    {c : L → I} {π : Setoid I} {J : Ideals (MvPolynomial σ ℂ) c π}
    (T : Reference z σ u) (hz : Function.Injective (weight z)) (H : Presents u J)

/-- The component of the algebra (3) for the allocation a. -/
abbrev factor (J : Ideals (MvPolynomial σ ℂ) c π) (a : Allocation c π) :=
  Plane (MvPolynomial σ ℂ) L ⧸ J a

/-- The constants on the product act through the shift ring. -/
local instance productTower (J : Ideals (MvPolynomial σ ℂ) c π) :
    IsScalarTower ℂ (MvPolynomial σ ℂ) (Product J) :=
  IsScalarTower.restrictScalars ℂ (MvPolynomial σ ℂ) (Product J)

/-- The part of the joint action of the scaling and k on the fibre at the origin that maps the
component of a to itself. -/
def block (k : Perm L) (a : Allocation c π) : Module.End ℂ (Reduced σ (factor J a)) :=
  diagonal σ (factor J)
    ((T.family hz H).originAction k * (T.family hz H).originScale) a

/-- The inclusion of a factor does not depend on the choice of decidable equality. -/
private theorem single_eq {B : Type} (A : B → Type) [∀ i, Zero (A i)] [h : DecidableEq B]
    (i : B) (x : A i) :
    (let _ : DecidableEq B := Classical.typeDecidableEq B
     (Pi.single i x : ∀ j, A j)) = (Pi.single i x : ∀ j, A j) := by
  cases Subsingleton.elim h (Classical.typeDecidableEq B)
  rfl

/-- The diagonal part on the class of an element of the component. -/
theorem block_reduce (k : Perm L) (a : Allocation c π) (x : factor J a) :
    T.block hz H k a (reduce σ x) =
      reduce σ (H.action k (T.scale H (Pi.single a x)) a) := by
  rw [← single_eq (factor J) a x]
  rfl

/-- If k fixes a, the diagonal part is the transformation of polynomials that scales the variables
and renames the labels. -/
theorem block_fixed {k : Perm L} {a : Allocation c π} (hk : Fixes a k)
    (p : Plane (MvPolynomial σ ℂ) L) :
    T.block hz H k a (reduce σ (Ideal.Quotient.mk (J a) p)) =
      reduce σ (Ideal.Quotient.mk (J a) (transform z σ k p)) := by
  rw [T.block_reduce, T.component_fixed H a k hk]

/-- If k moves a, the diagonal part is zero. -/
theorem block_moved {k : Perm L} {a : Allocation c π} (hk : ¬ Fixes a k) :
    T.block hz H k a = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := reduce_surjective σ _ x
  rw [T.block_reduce, T.component_moved H a k hk]
  rfl

/-- The joint trace is the sum of the traces of the diagonal parts over the allocations fixed by k.
-/
theorem trace_blocks [Fintype (Allocation c π)]
    [∀ a, Module.Finite (MvPolynomial σ ℂ) (factor J a)] (k : Perm L) :
    (T.family hz H).jointTrace k = ∑ a : Allocation c π,
      if Fixes a k then LinearMap.trace ℂ _ (T.block hz H k a) else 0 := by
  refine (trace_diagonal σ (factor J)
    ((T.family hz H).originAction k * (T.family hz H).originScale)).trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  change LinearMap.trace ℂ _ (T.block hz H k a) = _
  split
  · rfl
  · next h => rw [T.block_moved hz H h, map_zero]

end Endpoints.Reference

namespace Moving
open scoped Dolega.Slices Dolega.Endpoints

variable {d : ℕ} (lam : Fin (d + 1) → YoungDiagram) (φ : QQt →+* ℂ)
    (h : DisjointCharts lam) (π : Setoid (Fin (d + 1)))

/-- The sum of the traces of the diagonal parts over the allocations fixed by k, for the moving
diagrams. -/
def fixedTrace (k : Perm (Label lam)) : ℂ := by
  let _ : Fintype (Allocation (input lam) π) := Fintype.ofFinite _
  exact ∑ a : Allocation (input lam) π,
    if Fixes a k then LinearMap.trace ℂ _
      ((rowScaling lam φ).block (weights_injective φ) (presents lam h π) k a) else 0

/-- The joint trace on the fibre at the origin is the sum over the fixed allocations. -/
theorem jointTrace_eq_fixedTrace (g : Perm (Fin (∑ i, (lam i).size))) :
    ((endpointActions lam φ h (rowScaling lam φ)).family π).jointTrace g =
      fixedTrace lam φ h π ((labelEquiv lam).permCongr g) := by
  let _ : Fintype (Allocation (input lam) π) := Fintype.ofFinite _
  have hf (a) : Module.Finite (Base d)
      (Reference.factor (chartIdeals (families lam π)) a) :=
    chartIdeal_finite (families lam π) a
  exact (rowScaling lam φ).trace_blocks (weights_injective φ) (presents lam h π)
    ((labelEquiv lam).permCongr g)

/-- The sum over the fixed allocations is `Dolega.originTrace`. It follows from `BlockComparison`
and `AllocationCounting`. -/
def FixedComparison : Prop :=
  ∀ (d : ℕ) (lam : Fin (d + 1) → YoungDiagram) (h : DisjointCharts lam) π g,
    fixedTrace lam φ h π ((labelEquiv lam).permCongr g) = originTrace lam φ π g

/-- The trace of the diagonal part for a fixed allocation is the product of the characters of the
fibres of its blocks. It is proved in `StanleyConj.DolegaEndpointsBlocks`. -/
def BlockComparison : Prop :=
  ∀ (d : ℕ) (lam : Fin (d + 1) → YoungDiagram) (h : DisjointCharts lam)
    (π : Setoid (Fin (d + 1))) (k : Perm (Label lam))
    (a : Allocation (input lam) π) (hk : Fixes a k),
    LinearMap.trace ℂ _
      ((rowScaling lam φ).block (weights_injective φ) (presents lam h π) k a) =
      fixedCharacter lam φ π a hk

/-- The two statements give the character of the fibre at the origin. -/
theorem fixedComparison_of_blocks {φ : QQt →+* ℂ}
    (hb : BlockComparison φ) (hc : AllocationCounting φ) : FixedComparison φ := by
  intro d lam h π g
  refine Eq.trans ?_ (hc d lam π g)
  unfold fixedTrace
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hk : Fixes a ((labelEquiv lam).permCongr g)
  · simp only [hk, ↓reduceIte]
    exact hb d lam h π _ a hk
  · simp [hk]

set_option maxHeartbeats 1200000 in
/-- The sum over the fixed allocations determines the traces required by `ReferenceTraces`. -/
theorem referenceTraces_of_fixedComparison {φ : QQt →+* ℂ} (hc : FixedComparison φ) :
    ReferenceTraces φ := by
  apply referenceTraces_of_originComparison
  intro d lam h π
  exact funext fun g => (jointTrace_eq_fixedTrace lam φ h π g).trans (hc d lam h π g)

end Moving
end
end Dolega
