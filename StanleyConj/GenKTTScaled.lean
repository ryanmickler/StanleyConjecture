import StanleyConj.GenKTTMacdonald
import Mathlib.Algebra.Group.AddChar

/-!
# The refined equivariant Geometric KTT product

The equivariant Macdonald coefficient of a triple is a signed monomial times a value of the
K-polynomial of its tangent cone. The refined equivariant coefficient has one more parameter `u`,
the dilation of the cone. In this file a weight with horizontal degree `i`, vertical degree `j` and
dilation degree `d` has the value `q^i (s u)^(-j) u^d`, so that `t = s u`. We prove the refined
equivariant Geometric KTT product, the corresponding form of equation (2) in §1 of
`notes/geometric_ktt/gktt_weights.md`,

    G_T(q, s, u; ζ_A, ζ_B) =
      (s u)^Δ G_A(q, s, u; γ_A((s u)⁻¹) ζ_A) G_B(q, s, u; γ_B((s u)⁻¹) ζ_B).

Here `q`, `s` and `u` are nonzero elements of any field. The exponent `Δ` and the corrections `γ_A`
and `γ_B` are those of `equivariantMacdonald_factorization` in `GenKTTMacdonald`. At `u = 1` the
formula is the evaluation in `GenKTTEvaluation` (`scaledEquivariantMacdonald_one`).

In `scaledEquivariantMacdonald_factorization` the coordinates are chosen before the field, the three
parameters and the torus elements. A torus element is a multiplicative character of the grading
lattice (`AddChar`). The tangent cones are those of the union correspondences, as schemes. The
formula does not assert any positivity.
-/

open Geo SymFun

noncomputable section
namespace UnionCorr.KTT

variable {L : Type} {F : Type*} [Field F]

/-- The torus element whose value at a lattice weight `α` is `q^i (s u)^(-j) u^d`, where `i`, `j`
and `d` are the horizontal, vertical and dilation degrees of `f α`. It combines the action of the
plane at `t = s u` with the dilation by `u`. -/
def scaledPoint (q s u : Fˣ) (f : (L →₀ ℤ) →+ PlaneDegree) : AddChar (L →₀ ℤ) F where
  toFun α := (q : F) ^ f α .e1 * ((s : F) * u)⁻¹ ^ f α .e2 * (u : F) ^ f α .deg
  map_zero_eq_one' := by simp
  map_add_eq_mul' α β := by
    simp only [map_add, Finsupp.add_apply, zpow_add₀ q.ne_zero, zpow_add₀ u.ne_zero,
      zpow_add₀ (inv_ne_zero (mul_ne_zero s.ne_zero u.ne_zero))]
    ring

/-- The value of the one-parameter group `r` at `v`, as a torus element. Its value at a lattice
weight `α` is `v^(r α)`. The product formula uses `v = (s u)⁻¹`. -/
def correctionPoint (r : (L →₀ ℤ) →+ ℤ) (v : Fˣ) : AddChar (L →₀ ℤ) F where
  toFun α := (v : F) ^ r α
  map_zero_eq_one' := by simp
  map_add_eq_mul' α β := by rw [map_add, zpow_add₀ v.ne_zero]

/-- Adding `r` to the vertical degree multiplies the torus element `scaledPoint` by the value of the
one-parameter group `r` at `(s u)⁻¹`. The dilation degree does not change. -/
theorem scaledPoint_verticalTwist (q s u : Fˣ) (f : (L →₀ ℤ) →+ PlaneDegree)
    (r : (L →₀ ℤ) →+ ℤ) :
    scaledPoint q s u (verticalTwist f r) =
      scaledPoint q s u f * correctionPoint r (s * u)⁻¹ := by
  ext α
  simp [scaledPoint, verticalTwist, correctionPoint,
    zpow_add₀ (mul_ne_zero (inv_ne_zero u.ne_zero) (inv_ne_zero s.ne_zero))]
  ring

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}

/-- The K-polynomial of the tangent cone as an element of the integral group ring of the grading
lattice. In this form its evaluation at a torus element is a ring homomorphism. -/
def coneCharacter (D : ConeGrading A L) : AddMonoidAlgebra ℤ (L →₀ ℤ) :=
  .ofCoeff (geometricKCharacter D)

/-- The value of the K-polynomial of the tangent cone at the torus element `χ`. -/
def evalConeCharacter (D : ConeGrading A L) (χ : AddChar (L →₀ ℤ) F) : F :=
  AddMonoidAlgebra.lift ℤ F _ χ.toMonoidHom (coneCharacter D)

/-- The value of the K-polynomial at `χ` is the finite sum over the lattice weights `α` of the
coefficient of `α` times `χ α`. -/
theorem evalConeCharacter_eq (D : ConeGrading A L) (χ : AddChar (L →₀ ℤ) F) :
    evalConeCharacter D χ = ∑ᶠ α, (geometricKCharacter D α : F) * χ α := by
  rw [evalConeCharacter, AddMonoidAlgebra.lift_apply', Finsupp.sum,
    finsum_eq_sum_of_support_subset _ (s := (geometricKCharacter D).support)
      (fun α hα => Finsupp.mem_support_iff.mpr fun h => hα (by simp [h]))]
  simp [coneCharacter]

/-- If two torus elements agree on the weights of the coordinates, the K-polynomial has the same
value at both. Each weight with nonzero coefficient is the weight of a monomial plus the sum of the
weights of a subset of the coordinates. -/
theorem evalConeCharacter_congr (D : ConeGrading A L) {χ ψ : AddChar (L →₀ ℤ) F}
    (h : ∀ i, χ (D.weight i) = ψ (D.weight i)) :
    evalConeCharacter D χ = evalConeCharacter D ψ := by
  classical
  rw [evalConeCharacter_eq, evalConeCharacter_eq]
  refine finsum_congr fun α => ?_
  by_cases ha : geometricKCharacter D α = 0
  · simp [ha]
  refine congrArg (_ * ·) (show χ α = ψ α from ?_)
  have hv : ∀ i, χ.toAddMonoidHom (D.weight i) = ψ.toAddMonoidHom (D.weight i) :=
    fun i => congrArg Additive.ofMul (h i)
  suffices hα : χ.toAddMonoidHom α = ψ.toAddMonoidHom α from congrArg Additive.toMul hα
  by_contra hne
  apply ha
  rw [geometricKCharacter_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [KTheory.hilb_eq_zero_of_no_monomial _ _ _ (fun d hd => ?_), Nat.cast_zero, mul_zero]
  apply hne
  rw [← sub_add_cancel α (∑ i ∈ t, D.weight i), ← hd, Finsupp.weight_apply, Finsupp.sum]
  simp only [map_add, map_sum, map_nsmul, hv]

/-- The refined equivariant Macdonald coefficient, with dilation parameter `u` and `t = s u`. It is
the product of the signed monomial `(-1)^|λ| q^(n(μ') + n(ν')) t^(n(λ) + |λ|)` of Claim K and the
value of the K-polynomial of the tangent cone at the torus element `scaledPoint q s u` times `ζ`. If
`|λ| ≠ |μ| + |ν|`, it is defined to be zero, as is `equivariantMacPair`. -/
def scaledEquivariantMacdonald (D : ConeGrading A L) (q s u : Fˣ)
    (ζ : AddChar (L →₀ ℤ) F) : F :=
  if lam.size = μ.size + ν.size then
    (-1 : F) ^ lam.size * macMono (q : F) ((s : F) * u) μ ν lam *
      evalConeCharacter D (scaledPoint q s u D.physical * ζ)
  else 0

/-- At `u = 1` and `s = t` the coefficient is the one evaluated in `GenKTTEvaluation`. Let `ζ` be an
additive map from the lattice to plane weights. The coefficient at the torus element of `ζ` is
`evalEquivariantMacPair` at the sum of the action of the plane and `ζ`. -/
theorem scaledEquivariantMacdonald_one (D : ConeGrading A L)
    (ζ : (L →₀ ℤ) →+ PlaneDegree) :
    let q := Units.mk0 macQ macQ_ne_zero
    let s := Units.mk0 macT macT_ne_zero
    scaledEquivariantMacdonald D q s 1 (scaledPoint q s 1 ζ) =
      evalEquivariantMacPair D (D.physical + ζ) := by
  dsimp only
  by_cases hs : lam.size = μ.size + ν.size
  · rw [scaledEquivariantMacdonald, ite_eq_left hs, evalConeCharacter_eq, mul_finsum]
    refine finsum_congr fun α => ?_
    rw [equivariantMacPair_apply D hs]
    simp only [geometricKCharacter_apply, macClaimKFactor, AddChar.mul_apply, scaledPoint,
      AddChar.coe_mk, Units.val_one, Units.val_mk0, one_zpow, mul_one, AddMonoidHom.add_apply,
      Finsupp.add_apply, zpow_add₀ macQ_ne_zero, zpow_add₀ (inv_ne_zero macT_ne_zero)]
    ring
  · simp [scaledEquivariantMacdonald, hs, evalEquivariantMacPair,
      equivariantMacPair_eq_zero_of_size_ne D hs]

/-- At `u = 1`, `s = t` and trivial `ζ` the coefficient is the Macdonald coefficient
`⟨J_μ J_ν, J_λ⟩`, for every family of Macdonald symmetric functions. This is Claim K, which depends
on the two cited theorems of Haiman. -/
theorem scaledEquivariantMacdonald_physical (D : ConeGrading A L)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    scaledEquivariantMacdonald D (Units.mk0 macQ macQ_ne_zero)
      (Units.mk0 macT macT_ne_zero) 1 1 = macPair macQ macT P μ ν lam := by
  have h := scaledEquivariantMacdonald_one D 0
  have hz (q s : QQtˣ) : scaledPoint q s 1 (0 : (L →₀ ℤ) →+ PlaneDegree) = 1 := by
    ext α
    simp [scaledPoint]
  simpa only [hz, add_zero, evalEquivariantMacPair_physical D hP] using h

/-- The signed monomial of a triple at `t = s u` is `(s u)^Δ` times the product of the signed
monomials of the selected and of the remaining rows, for any finite sets of rows. The exponent
`Δ = columnOverlap lam K` counts the pairs of cells in one column of `λ`, one cell in a selected row
and the other in a remaining row. -/
theorem scaledFactor_split (q s u : Fˣ) (μ ν lam : YoungDiagram) (I J K : Finset ℕ) :
    (-1 : F) ^ lam.size * macMono (q : F) ((s : F) * u) μ ν lam =
      ((s : F) * u) ^ columnOverlap lam K *
      ((-1 : F) ^ (subRows lam K).size *
        macMono (q : F) ((s : F) * u) (subRows μ I) (subRows ν J) (subRows lam K)) *
      ((-1 : F) ^ (subRowsCompl lam K).size *
        macMono (q : F) ((s : F) * u)
          (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K)) := by
  have hm (a b c : YoungDiagram) : macMono (q : F) ((s : F) * u) a b c =
      (q : F) ^ (armSum a + armSum b) * ((s : F) * u) ^ (legSum c + c.size) := by
    unfold macMono armSum legSum YoungDiagram.size
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      pow_add, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  simp only [hm]
  rw [← size_subRows_add lam K, ← armSum_subRows_add μ I, ← armSum_subRows_add ν J,
    legSum_subRows_split lam K]
  simp only [pow_add]
  ac_rfl

namespace SplitCoordinates

/-- For every refinement of the simultaneous coordinates of `T`, `U` and `V`, the K-polynomial of
the cone of `T` is the product of those of `U` and `V` in the group ring of the lattice. -/
theorem Refinement.coneCharacter_split {T U V : Triple} {S : SplitCoordinates T U V}
    (D : S.Refinement L) :
    coneCharacter D.parent = coneCharacter D.left * coneCharacter D.right := by
  classical
  apply AddMonoidAlgebra.ext
  ext γ
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp only [coneCharacter, AddMonoidAlgebra.coeff_ofCoeff, D.geometricKCharacter_split,
    Finsupp.sum, neg_add_eq_sub]
  exact finsum_eq_sum_of_support_subset _ fun α ha =>
    Finsupp.mem_support_iff.mpr fun h => ha (by simp [h])

variable {I J K : Finset ℕ}
    {C : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)}

/-- **The product formula for any refinement.** Let `|λ| = |μ| + |ν|`, and let `(I, J, K)` be a row
splitting of `T = (μ, ν; λ)` with factors `A` and `B`. Suppose that `T`, `A` and `B` have
simultaneous coordinates, and let `D` be a refinement. Let the torus element `ζ` agree with `ζA` on
the weights of the coordinates of `A` and with `ζB` on those of `B`. Then the coefficient of `T` at
`ζ` is `(s u)^Δ` times the coefficient of `A` at `γ_A((s u)⁻¹) ζA` and that of `B` at
`γ_B((s u)⁻¹) ζB`. No Horn condition is needed. -/
theorem scaled_split (D : C.Refinement L) (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (q s u : Fˣ)
    (ζ ζA ζB : AddChar (L →₀ ℤ) F)
    (ha : ∀ i, ζ (D.left.weight i) = ζA (D.left.weight i))
    (hb : ∀ i, ζ (D.right.weight i) = ζB (D.right.weight i)) :
    scaledEquivariantMacdonald D.parent q s u ζ = ((s : F) * u) ^ columnOverlap lam K *
      scaledEquivariantMacdonald D.left q s u (correctionPoint D.gammaA (s * u)⁻¹ * ζA) *
      scaledEquivariantMacdonald D.right q s u (correctionPoint D.gammaB (s * u)⁻¹ * ζB) := by
  unfold IsSplitting at hspl
  have hsB : (subRowsCompl lam K).size =
      (subRowsCompl μ I).size + (subRowsCompl ν J).size := by
    have := size_subRows_add μ I
    have := size_subRows_add ν J
    have := size_subRows_add lam K
    omega
  have hA := evalConeCharacter_congr D.left
    (χ := scaledPoint q s u D.physical * ζ)
    (ψ := scaledPoint q s u (verticalTwist D.left.physical D.gammaA) * ζA) (by
      intro i
      simp only [AddChar.mul_apply, ha, scaledPoint, AddChar.coe_mk, D.twist_left])
  have hB := evalConeCharacter_congr D.right
    (χ := scaledPoint q s u D.physical * ζ)
    (ψ := scaledPoint q s u (verticalTwist D.right.physical D.gammaB) * ζB) (by
      intro i
      simp only [AddChar.mul_apply, hb, scaledPoint, AddChar.coe_mk, D.twist_right])
  rw [scaledPoint_verticalTwist, mul_assoc] at hA hB
  have hχ (χ : AddChar (L →₀ ℤ) F) : evalConeCharacter D.parent χ =
      evalConeCharacter D.left χ * evalConeCharacter D.right χ := by
    unfold evalConeCharacter
    rw [D.coneCharacter_split, map_mul]
  unfold scaledEquivariantMacdonald
  rw [hχ, show D.parent.physical = D.physical from rfl, hA, hB]
  erw [ite_eq_left hs, ite_eq_left hspl, ite_eq_left hsB,
    scaledFactor_split q s u μ ν lam I J K]
  ac_rfl

/-- **The product formula with independent torus elements.** Let `|λ| = |μ| + |ν|`, and let
`(I, J, K)` be a row splitting of `T = (μ, ν; λ)` whose factors `A` and `B` have monomial points on
their union correspondences. Suppose that `T`, `A` and `B` have simultaneous coordinates. In the
grading `independent` the weights of `A` and `B` lie in two separate copies of the joint lattice.
The formula of `scaled_split` holds for this grading and for arbitrary torus elements `ζA` and `ζB`
on the two copies. -/
theorem scaled_independent
    (C : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))
    (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hA : (fac1 μ ν lam I J K).OnU) (hB : (fac2 μ ν lam I J K).OnU)
    (q s u : Fˣ) (ζA ζB : AddChar (JointBasis →₀ ℤ) F) :
    let D := C.independent hA hB
    let a := ζA.compAddMonoidHom projA
    let b := ζB.compAddMonoidHom projB
    scaledEquivariantMacdonald D.parent q s u (a * b) = ((s : F) * u) ^ columnOverlap lam K *
      scaledEquivariantMacdonald D.left q s u (correctionPoint D.gammaA (s * u)⁻¹ * a) *
      scaledEquivariantMacdonald D.right q s u (correctionPoint D.gammaB (s * u)⁻¹ * b) := by
  dsimp only
  apply scaled_split _ hs hspl
  · intro i
    have h (w : JointBasis →₀ ℤ) : projB (inclA w) = 0 := by ext; rfl
    simp [independent, h]
  · intro i
    have h (w : JointBasis →₀ ℤ) : projA (inclB w) = 0 := by ext; rfl
    simp [independent, h]

end SplitCoordinates

/-- **The refined equivariant Geometric KTT product.**

**Hypotheses.** They are those of `equivariantMacdonald_factorization`. Let `|λ| = |μ| + |ν|`, let
`(I, J, K)` be an essential Horn splitting of `T = (μ, ν; λ)`, with rows numbered from 0, and let
the monomial point of `T` lie on the union correspondence. Let `A` be the triple of the selected
rows and `B` that of the remaining rows.

**Conclusion.** There are simultaneous coordinates `C` for `T`, `A` and `B`, and compatible gradings
`D` of the two child cones by the direct sum of two copies of one character lattice, such that for
every field, all nonzero elements `q`, `s` and `u` of it, and all torus elements `ζ_A` and `ζ_B` on
the two copies,

    G_T(q, s, u; ζ_A, ζ_B) =
      (s u)^Δ G_A(q, s, u; γ_A((s u)⁻¹) ζ_A) G_B(q, s, u; γ_B((s u)⁻¹) ζ_B).

Here `G` is `scaledEquivariantMacdonald`. The exponent `Δ = columnOverlap lam K` is the sum over the
columns of the products of the output column heights of `A` and `B`. The corrections `γ_A` and `γ_B`
are the vertical weights transported from `T` minus the child's own vertical weights. In the proof
the weights of `A` lie in the first copy and those of `B` in the second
(`SplitCoordinates.independent`).

The Littlewood–Richardson coefficient of `T` may be any positive number. The proof depends on the
seven published results listed in the section "The cited results" of
`notes/geometric_ktt/geometric_ktt.md`, which are admitted in Lean. -/
theorem scaledEquivariantMacdonald_factorization {I J K : Finset ℕ}
    (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hH : IsEssentialHorn I J K) (hon : OnUnion μ ν lam) :
    ∃ (C : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K))
      (D : C.Refinement ProductBasis),
      ∀ {E : Type*} [Field E] (q s u : Eˣ) (ζA ζB : AddChar (JointBasis →₀ ℤ) E),
        let a := ζA.compAddMonoidHom projA
        let b := ζB.compAddMonoidHom projB
        scaledEquivariantMacdonald D.parent q s u (a * b) =
          ((s : E) * u) ^ columnOverlap lam K *
          scaledEquivariantMacdonald D.left q s u (correctionPoint D.gammaA (s * u)⁻¹ * a) *
          scaledEquivariantMacdonald D.right q s u (correctionPoint D.gammaB (s * u)⁻¹ * b) := by
  obtain ⟨C⟩ := geometricKTT_holds μ ν lam I J K hs hspl hH hon
  obtain ⟨ha, hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact ⟨C, C.independent ha.2 hb.2, fun {_} _ => C.scaled_independent hs hspl ha.2 hb.2⟩

end UnionCorr.KTT
