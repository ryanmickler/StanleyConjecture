import StanleyConj.UnionMacEquivariant

/-!
# Gap interpolation and the geometric Weyl action

Written argument: `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`,
§4 (19 December 2026). Use one Laurent variable per successive component ratio.
Artin independence on the additive monoid of nonnegative gaps proves the
interpolation step. The restricted character uses the existing cone grading
and keeps the Claim K normalization. No assertion about existence of a
particular geometric grading is needed here.
-/

noncomputable section

open Finset SymFun UnionCorr UnionCorr.MonSymm

namespace MacdonaldFlow.Component

variable {ι : Type} [Fintype ι]

/-- Laurent polynomials in gap ratios with coefficients in ℚ(q,t). -/
abbrev Laurent (ι : Type) := AddMonoidAlgebra QQt (ι → ℤ)

/-- The q-exponent added by inserting the vector g of column gaps. -/
def shift (g : ι → ℕ) : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i * (g i : ℤ)
  map_zero' := by simp
  map_add' a b := by simp [add_mul, sum_add_distrib]

/-- A Laurent monomial as a character of the monoid of gap insertions. -/
def gapChar (a : ι → ℤ) : Multiplicative (ι → ℕ) →* QQt where
  toFun g := macQ ^ shift g.toAdd a
  map_one' := by change macQ ^ shift (0 : ι → ℕ) a = 1; simp [shift]
  map_mul' g h := by
    change macQ ^ shift (g.toAdd + h.toAdd) a = _
    simp [shift, mul_add, sum_add_distrib, zpow_add₀ macQ_ne_zero]

/-- Distinct Laurent monomials differ already on a unit gap vector. -/
theorem gapChar_injective : Function.Injective (gapChar (ι := ι)) := by
  classical
  intro a b h
  funext i
  have he := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single i 1))
  have hs (v : ι → ℤ) : gapChar v (Multiplicative.ofAdd (Pi.single i 1)) = macQ ^ v i := by
    change macQ ^ shift (Pi.single i 1) v = _
    simp [shift, Pi.single_apply, mul_ite]
  rw [hs, hs] at he
  by_contra hn
  apply macQ_zpow_mul_ne_one (a i - b i) 0 (.inl (sub_ne_zero.mpr hn))
  rw [zpow_sub₀ macQ_ne_zero, he, div_self (zpow_ne_zero _ macQ_ne_zero), zpow_zero, mul_one]

/-- Evaluate each ratio at q raised to the corresponding gap. -/
def atGap (g : ι → ℕ) : Laurent ι →ₐ[QQt] QQt :=
  AddMonoidAlgebra.lift QQt QQt (ι → ℤ)
    { toFun := fun a => macQ ^ shift g a.toAdd
      map_one' := by change macQ ^ shift g 0 = 1; simp
      map_mul' := by
        intro a b
        change macQ ^ shift g (a.toAdd + b.toAdd) = _
        rw [map_add, zpow_add₀ macQ_ne_zero] }

/-- Evaluation of a single Laurent term. -/
@[simp] theorem atGap_single (g : ι → ℕ) (a : ι → ℤ) (c : QQt) :
    atGap g (AddMonoidAlgebra.single a c) = c * macQ ^ shift g a := by
  rw [atGap, AddMonoidAlgebra.lift_single]
  rfl

/-- The entire nonnegative gap grid detects equality of Laurent polynomials.
There is no bound on positive or negative exponents. -/
theorem gap_ext {p r : Laurent ι} (h : ∀ g, atGap g p = atGap g r) : p = r := by
  have li := (linearIndependent_monoidHom (Multiplicative (ι → ℕ)) QQt).comp
    gapChar gapChar_injective
  apply sub_eq_zero.mp
  apply AddMonoidAlgebra.ext
  apply (linearIndependent_iff.mp li)
  funext g
  have he : atGap g.toAdd (p - r) = 0 := by rw [map_sub, h, sub_self]
  rw [atGap, AddMonoidAlgebra.lift_apply] at he
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  exact he

variable {μ ν lam : YoungDiagram} {L : Type*} {A : TangentCoordinates μ ν lam}
  (D : ConeGrading A L)

/-- Restrict the GSG character along a base plane map b and a map π to
gap exponents. The signed Claim K factor in the coefficients stays fixed. -/
def character (b : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) (π : (L →₀ ℤ) →+ (ι → ℤ)) :
    Laurent ι :=
  ∑ γ ∈ (equivariantMacPair D).support, AddMonoidAlgebra.single (π γ)
    (equivariantMacPair D γ * (macQ ^ b γ .e1 * macT⁻¹ ^ b γ .e2))

/-- Insert gaps in the horizontal plane character, leaving the vertical
character and total degree unchanged. -/
def specialize (b : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) (π : (L →₀ ℤ) →+ (ι → ℤ))
    (g : ι → ℕ) : (L →₀ ℤ) →+ (TBasis →₀ ℤ) :=
  b + (Finsupp.singleAddHom TBasis.e1).comp ((shift g).comp π)

/-- Evaluating the restricted character agrees with the library evaluation
of the equivariant Macdonald coefficient at the shifted specialization. -/
theorem atGap_character (b : (L →₀ ℤ) →+ (TBasis →₀ ℤ))
    (π : (L →₀ ℤ) →+ (ι → ℤ)) (g : ι → ℕ) :
    atGap g (character D b π) = evalEquivariantMacPair D (specialize b π g) := by
  unfold character evalEquivariantMacPair
  rw [map_sum, finsum_eq_sum_of_support_subset _ (s := (equivariantMacPair D).support)]
  · refine sum_congr rfl fun γ _ => ?_
    rw [atGap_single]
    simp [specialize, zpow_add₀ macQ_ne_zero]
    ring
  · intro γ h
    apply Finsupp.mem_support_iff.mpr
    intro he
    exact h (by simp [he])

/-- Geometric Weyl invariance of the full Laurent polynomial, with the
inverse lattice action on both maps. This need not fix the base plane map. -/
theorem character_weyl {S : Subgroup (linSymm A.coneIdeal)}
    (E : WeylGrading S D.weight) (w : geometricWeylGroup S)
    (b : (L →₀ ℤ) →+ (TBasis →₀ ℤ)) (π : (L →₀ ℤ) →+ (ι → ℤ)) :
    character D ((specializationAction E.action).smul w b)
      ((specializationAction E.action).smul w π) = character D b π := by
  apply gap_ext
  intro g
  rw [atGap_character, atGap_character]
  exact evalEquivariantMacPair_weyl D E w (specialize b π g)

end MacdonaldFlow.Component
