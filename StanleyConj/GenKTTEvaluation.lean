import StanleyConj.GenKTTCoefficient

/-!
# Evaluation of the product formula for the Macdonald coefficient

`GenKTTCoefficient` proves equation (2) of `notes/geometric_ktt/gktt_weights.md` as an identity of
characters. This file evaluates it. An additive map from the character lattice to plane weights
evaluates a lattice weight as the monomial `q^a t^(-b)`, where `(a, b)` is its image. Thus every
character of the torus is replaced by a monomial in `q` and `t`.

Relative to a child's own action of the plane, the torus element is multiplied by the correction
`γ_A(t⁻¹)` or `γ_B(t⁻¹)`, which adds the weight of the correction to the exponent of `t⁻¹`. The
scalar `t^Δ` in front of the product is unchanged. When the auxiliary torus element is the
identity, Claim K identifies the left side with the Macdonald coefficient `⟨J_μ J_ν, J_λ⟩`
(`macPair_split`).
-/

open MvPolynomial Geo SymFun

noncomputable section
namespace UnionCorr.KTT

variable {L : Type}

/-- If two additive maps `f` and `g` on the lattice agree on the weights of the variables, they
agree on every weight with nonzero coefficient in the K-polynomial. Such a weight is the weight
of a monomial plus the sum of the weights of a subset of the variables. -/
theorem agree_on_character {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : σ → L →₀ ℤ} {I : Ideal (MvPolynomial σ ℂ)} {α : L →₀ ℤ}
    {f g : (L →₀ ℤ) →+ PlaneDegree} (h : ∀ i, f (w i) = g (w i))
    (ha : kPoly w I α ≠ 0) : f α = g α := by
  classical
  by_contra hne
  apply ha
  apply Finset.sum_eq_zero
  intro t _
  rw [KTheory.hilb_eq_zero_of_no_monomial _ _ _ (fun d hd => ?_), Nat.cast_zero, mul_zero]
  rw [← sub_add_cancel α (∑ i ∈ t, w i), ← hd] at hne
  simp only [map_add, map_sum, ← StairTC.weight_comp, h] at hne
  exact hne trivial

/-- The value of an equivariant Macdonald coefficient at an additive map on the lattice depends
only on the values of the map at the weights of the coordinates. -/
theorem eval_congr {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
    (D : ConeGrading A L) {f g : (L →₀ ℤ) →+ PlaneDegree}
    (h : ∀ i, f (D.weight i) = g (D.weight i)) :
    evalEquivariantMacPair D f = evalEquivariantMacPair D g := by
  by_cases hs : lam.size = μ.size + ν.size
  · refine finsum_congr fun α => ?_
    rw [equivariantMacPair_apply D hs]
    by_cases ha : kPoly D.weight A.coneIdeal α = 0
    · simp [ha]
    · rw [agree_on_character h ha]
  · simp [evalEquivariantMacPair, equivariantMacPair_eq_zero_of_size_ne D hs]

/-- The monomial `q^a t^(-b)`, where `a` is the horizontal and `b` the vertical weight of
`f α`. The dilation degree is ignored. -/
def planeMonomial (f : (L →₀ ℤ) →+ PlaneDegree) (α : L →₀ ℤ) : QQt :=
  macQ ^ f α .e1 * macT⁻¹ ^ f α .e2

/-- The monomial of a sum of lattice weights is the product of their monomials. -/
theorem planeMonomial_add (f : (L →₀ ℤ) →+ PlaneDegree) (α β : L →₀ ℤ) :
    planeMonomial f (α + β) = planeMonomial f α * planeMonomial f β := by
  simp only [planeMonomial, map_add, Finsupp.add_apply, zpow_add₀ macQ_ne_zero,
    zpow_add₀ (inv_ne_zero macT_ne_zero)]
  ring

/-- The value of a convolution of two finitely supported characters is the product of their
values. No positivity of the weights is required. -/
theorem eval_convolution (a b : (L →₀ ℤ) →₀ QQt) (f : (L →₀ ℤ) →+ PlaneDegree) :
    ∑ᶠ δ, (∑ᶠ α, a α * b (δ - α)) * planeMonomial f δ =
      (∑ᶠ α, a α * planeMonomial f α) * ∑ᶠ β, b β * planeMonomial f β := by
  classical
  have hv : ∀ δ, ∑ᶠ α, a α * b (δ - α) = ∑ α ∈ a.support, a α * b (δ - α) :=
    fun _ => finsum_eq_sum_of_support_subset _ fun α ha => Finsupp.mem_support_iff.mpr
      fun h => ha (by simp [h])
  simp_rw [hv, Finset.sum_mul]
  rw [finsum_sum_comm _ _ (fun α _ => by
    refine ((b.support.finite_toSet).image (· + α)).subset fun δ hδ => ⟨δ - α, ?_, by simp⟩
    exact Finsupp.mem_support_iff.mpr fun h => hδ (by simp [h]))]
  rw [finsum_eq_sum_of_support_subset (fun α => a α * planeMonomial f α)
    (s := a.support) (fun α ha => Finsupp.mem_support_iff.mpr fun h => ha (by simp [h])),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [mul_finsum, ← finsum_comp_equiv (Equiv.addRight α)]
  refine finsum_congr fun β => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, planeMonomial_add]
  ring

namespace SplitCoordinates

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}
    {C : SplitCoordinates (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)}
    (D : C.Refinement L) (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K)

include hs hspl

/-- For every additive map `f` from the lattice to plane weights, the value of `G_T` at `f` is
`t^Δ` times the product of the values of `G_A` and `G_B` at `f`. Here `|λ| = |μ| + |ν|` and
`(I, J, K)` is a row splitting. -/
theorem eval_split (f : (L →₀ ℤ) →+ PlaneDegree) :
    evalEquivariantMacPair D.parent f = macT ^ columnOverlap lam K *
      evalEquivariantMacPair D.left f * evalEquivariantMacPair D.right f := by
  unfold evalEquivariantMacPair
  simp_rw [equivariantMacPair_split D hs hspl, mul_assoc]
  rw [← mul_finsum]
  exact congrArg (macT ^ columnOverlap lam K * ·)
    (eval_convolution (equivariantMacPair D.left) (equivariantMacPair D.right) f)

/-- **The product formula (2) for a refinement.** Evaluate `G_T` at the action of the plane on
`T` times an auxiliary torus element `ζ`. The result is `t^Δ` times the product of two values.
The first is that of `G_A` at `ζ` times the action of the plane on `A` twisted by `γ_A`, and
the second is that of `G_B` at `ζ` times the action on `B` twisted by `γ_B`. In the notation of
(2),

    G_T(q, t; ζ) = t^Δ G_A(q, t; γ_A(t⁻¹) ζ) G_B(q, t; γ_B(t⁻¹) ζ).

The element `ζ` is given by an additive map from the lattice to plane weights, so each
character takes as its value a monomial in `q` and `t`. Both children use the same `ζ`. See
`SplitCoordinates.eval_independent` in `GenKTTFactorization` for separate elements. -/
theorem eval_relative (ζ : (L →₀ ℤ) →+ PlaneDegree) :
    evalEquivariantMacPair D.parent (D.physical + ζ) = macT ^ columnOverlap lam K *
      evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA + ζ) *
      evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB + ζ) := by
  rw [eval_split D hs hspl]
  have hA := eval_congr D.left (f := verticalTwist D.left.physical D.gammaA + ζ)
    (g := D.physical + ζ) (fun i => by simp [D.twist_left])
  have hB := eval_congr D.right (f := verticalTwist D.right.physical D.gammaB + ζ)
    (g := D.physical + ζ) (fun i => by simp [D.twist_right])
  rw [hA, hB]

/-- **The Macdonald coefficient, assuming Claim K.** Let `P` be a family of Macdonald symmetric
functions. The Macdonald coefficient `⟨J_μ J_ν, J_λ⟩` is `t^Δ` times the equivariant
coefficients of `A` and `B`, each evaluated at the child's own action of the plane twisted by
its correction. This is the case `ζ = 1` of `eval_relative`. Claim K, which compares the
geometric and the symmetric function definitions of the coefficient, is the hypothesis `hK`. -/
theorem macPair_split_of_unionMacAll (hK : UnionMacAll)
    {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    macPair macQ macT P μ ν lam = macT ^ columnOverlap lam K *
      evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA) *
      evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB) := by
  rw [← evalEquivariantMacPair_physical_of_unionMacAll D.parent hK hP]
  have h := eval_relative D hs hspl 0
  simp only [add_zero] at h
  exact h

/-- **The Macdonald coefficient, given simultaneous coordinates.** This is
`macPair_split_of_unionMacAll` with Claim K supplied by the library theorem `unionMacAll`. The
factors on the right are the equivariant coefficients of `A` and `B` at their corrections, and
not the Macdonald coefficients of `A` and `B`. -/
theorem macPair_split {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    macPair macQ macT P μ ν lam = macT ^ columnOverlap lam K *
      evalEquivariantMacPair D.left (verticalTwist D.left.physical D.gammaA) *
      evalEquivariantMacPair D.right (verticalTwist D.right.physical D.gammaB) :=
  macPair_split_of_unionMacAll D hs hspl unionMacAll hP

end SplitCoordinates
end UnionCorr.KTT
