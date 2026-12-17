import StanleyConj.UnionMacTorEuler
import StanleyConj.UnionMacTorAlgebraic
import StanleyConj.UnionMacTorResolution
import StanleyConj.UnionMacEquivariant

/-!
# The equivariant Macdonald coefficient in the representation ring

The stabilizer acts on each finite-dimensional Tor group. Restricting the
alternating sum of their classes to a diagonal subgroup yields the geometric
K-character. Extending coefficients and inserting the signed monomial of
Claim K yields the equivariant Macdonald coefficient.

We use the free-resolution definition in the Stacks Project, §10.75,
[Tag 00LY](https://stacks.math.columbia.edu/tag/00LY), opening paragraph.
For the Koszul differential and contraction see Definition 15.29.1 and
Lemma 15.29.6, [Tag 0621](https://stacks.math.columbia.edu/tag/0621) and
[Tag 0663](https://stacks.math.columbia.edu/tag/0663), checked 16 December 2026.
The volume form indexing, equivariant resolution and restriction argument
are proved here. We resolve the residue field and specialize to the quotient.
Here Tor is the homology of this explicit Koszul complex. Lean does not compare
it with Mathlib's derived-functor Tor.
-/

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 300000
open Module MvPolynomial Geo SymFun
open scoped TensorProduct

namespace UnionCorr.ConeTor
open MonSymm
noncomputable section
variable {σ L : Type} [Fintype σ] [DecidableEq σ] {I : Ideal (MvPolynomial σ ℂ)}
  {S : Subgroup (linSymm I)} {wt : σ → L →₀ ℤ} (D : DiagonalLattice S wt)

/-- Tor of the coordinate algebra against the origin in homological degree i.
The free terms are given by `free_cochain`, with exactness in `free_exact`
and `top_exact` and augmentation to the field via `topResidue`.
Specialization to P/I is the quotient in `ker_reduce` and `reduce_surjective`,
with differential compatibility `reduce_d`. This homology is the definition
of Tor used here; it is not compared with Mathlib's derived-functor Tor. -/
abbrev Tor (I : Ideal (MvPolynomial σ ℂ)) (i : Fin (Fintype.card σ + 1)) :=
  Homology I (Fintype.card σ - i.val)

/-- The full stabilizer representation on a single Tor group. The action
on the free resolution fixes the residue field by `augmentation_invariant`
and induces this action after base change by `reduce_equivariant`. -/
def torRepresentation (I : Ideal (MvPolynomial σ ℂ)) (i : Fin (Fintype.card σ + 1)) :
    Action (linSymm I) (Tor I i) :=
  onHomology I (Fintype.card σ - i.val)

/-- Each individual Tor representation is algebraic. -/
theorem tor_algebraic (I : Ideal (MvPolynomial σ ℂ)) (i : Fin (Fintype.card σ + 1)) :
    Algebraic (coordinateAlgebra I) (torRepresentation I i) :=
  algebraic_homology I _

/-- The class of Tor in homological degree i against the origin. The
coordinate Koszul resolution has length equal to the number of variables. -/
def torClass (I : Ideal (MvPolynomial σ ℂ)) (i : ℕ) : RepRing (coordinateAlgebra I) :=
  if i ≤ Fintype.card σ then (algebraic_homology I (Fintype.card σ - i)).cls else 0

/-- In the range of the resolution this is the class of the indicated Tor group. -/
theorem torClass_eq (I : Ideal (MvPolynomial σ ℂ)) (i : Fin (Fintype.card σ + 1)) :
    torClass I i.val = (tor_algebraic I i).cls := by
  rw [torClass, ite_eq_left (Nat.le_of_lt_succ i.isLt)]

/-- The alternating sum of the Tor representations of the full stabilizer.
This class is defined before choosing any torus or any grading. -/
def torEuler (I : Ideal (MvPolynomial σ ℂ)) : RepRing (coordinateAlgebra I) :=
  ∑ i ∈ Finset.range (Fintype.card σ + 1), (-1 : ℤ) ^ i • torClass I i

/-- Reversing the indices changes the signs to those of the volume form model. -/
theorem torEuler_eq (I : Ideal (MvPolynomial σ ℂ)) :
    torEuler I = ∑ n ∈ Finset.range (Fintype.card σ + 1),
      (-1 : ℤ) ^ (Fintype.card σ - n) • (algebraic_homology I n).cls := by
  unfold torEuler
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  simp only [Nat.add_sub_cancel, torClass, ite_eq_left (Nat.sub_le _ _)]
  exact congrArg (fun j => (-1 : ℤ) ^ (Fintype.card σ - n) • (algebraic_homology I j).cls)
    (show Fintype.card σ - (Fintype.card σ + 1 - 1 - n) = n by omega)

/-- The algebra of regular functions on a subgroup in its matrix realization. -/
abbrev subgroupAlgebra (S : Subgroup (linSymm I)) :=
  functions ((linSymm I).subtype.comp S.subtype)

/-- The inclusion of a subgroup is regular in matrix coordinates. -/
theorem regular_inclusion (S : Subgroup (linSymm I)) :
    RegularHom (coordinateAlgebra I) (subgroupAlgebra S) S.subtype :=
  regular_restriction _ _

/-- Each Tor representation remains algebraic after restriction. -/
theorem algebraic_hRep (S : Subgroup (linSymm I)) (n : ℕ) :
    Algebraic (subgroupAlgebra S) (hRep S n) :=
  (algebraic_homology I n).pull (regular_inclusion S)

/-- The class of a weight line. Every character occurring with nonzero
K-coefficient is regular by `algebraic_of_kPoly_ne_zero`. -/
def weightLine (γ : L →₀ ℤ) : RepRing (subgroupAlgebra S) :=
  (chars D).lineClass (subgroupAlgebra S) γ

/-- No assumption that every abstract lattice character is regular is
needed. A nonzero K-coefficient forces occurrence in at least one Tor group. -/
theorem algebraic_of_kPoly_ne_zero (hp : IsPositiveGrading wt)
    (γ : L →₀ ℤ) (h : kPoly wt I γ ≠ 0) :
    Algebraic (subgroupAlgebra S) (Action.line ((chars D).val γ)) := by
  rw [← tor_mult_eq_kPoly D hp] at h
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (chars D).line_algebraic (algebraic_hRep S n) γ (fun he => hn (by rw [he]; simp))

/-- On the support of the numerator the weight line is the actual
one-dimensional algebraic representation of that character. -/
theorem weightLine_eq (hp : IsPositiveGrading wt)
    (γ : L →₀ ℤ) (h : kPoly wt I γ ≠ 0) :
    weightLine D γ = (algebraic_of_kPoly_ne_zero D hp γ h).cls := by
  simp [weightLine, Characters.lineClass, algebraic_of_kPoly_ne_zero D hp γ h]

/-- Restrict the full stabilizer class. The multiplicities of the resulting
virtual representation are the coefficients of the scheme K-polynomial.
This holds for every diagonal subgroup with a positive lattice grading. -/
theorem restrict_torEuler (hp : IsPositiveGrading wt) :
    restrict (regular_inclusion S) (torEuler I) =
      ∑ᶠ γ, kPoly wt I γ • weightLine D γ := by
  let f := fun γ n => ((chars D).mult (hRep S n) γ : ℤ) • weightLine D γ
  have hf (n : ℕ) : Function.HasFiniteSupport (fun γ => f γ n) := by
    apply ((chars D).cls_sum (algebraic_hRep S n) (split_homology D n)).1.subset
    intro γ h
    contrapose! h
    simp [Function.mem_support, f, show (chars D).mult (hRep S n) γ = 0 from not_ne_iff.mp h]
  let m := Fintype.card σ
  let g := fun γ n => (-1 : ℤ) ^ (m-n) • f γ n
  have hg (n : ℕ) (_ : n ∈ Finset.range (m+1)) :
      Function.HasFiniteSupport (fun γ => g γ n) :=
    (hf n).smul_right (fun _ => (-1 : ℤ) ^ (m-n))
  have he (γ : L →₀ ℤ) : kPoly wt I γ • weightLine D γ =
      ∑ n ∈ Finset.range (m+1), g γ n := by
    rw [← tor_mult_eq_kPoly D hp, Finset.sum_smul]
    exact Finset.sum_congr rfl fun n _ => mul_smul _ _ _
  rw [torEuler_eq, map_sum, finsum_congr he, finsum_sum_comm _ g hg]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_zsmul, restrict_cls]
  change _ • (algebraic_hRep S n).cls = _
  rw [((chars D).cls_sum (algebraic_hRep S n) (split_homology D n)).2]
  exact smul_finsum' ((-1 : ℤ) ^ (m-n)) (hf n)

variable {μ ν lam : YoungDiagram} {A : TangentCoordinates μ ν lam}
  (C : ConeGrading A L) {T : Subgroup (linSymm A.coneIdeal)}
  (E : DiagonalLattice T C.weight)

/-- For every triple the geometric K-character is the restriction of the
alternating Tor class of the union tangent cone. Maximality is unnecessary. -/
theorem restrict_geometricKCharacter :
    restrict (regular_inclusion T) (torEuler A.coneIdeal) =
      ∑ᶠ γ, geometricKCharacter C γ • weightLine E γ :=
  restrict_torEuler E C.positive

/-- The signed monomial of Claim K at matching sizes, and zero otherwise. -/
def normalizingFactor (μ ν lam : YoungDiagram) : QQt :=
  if lam.size = μ.size + ν.size then macClaimKFactor μ ν lam else 0

/-- The class `torEuler` multiplied by the signed monomial of Claim K, in the
representation ring of the geometric symmetry group with the two independent
Macdonald parameters adjoined. -/
def macdonaldClass (A : TangentCoordinates μ ν lam) :
    QQt ⊗[ℤ] RepRing (coordinateAlgebra A.coneIdeal) :=
  normalizingFactor μ ν lam ⊗ₜ[ℤ] torEuler A.coneIdeal

/-- Extension of an additive map by the identity on the coefficient ring. -/
def extend (R : Type) [CommRing R] {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) :=
  TensorProduct.map (LinearMap.id : R →ₗ[ℤ] R) f.toIntLinearMap

/-- Extending coefficients transfers the scalar to each character line.
The integer multiplicity and the signed factor multiply in the coefficient ring. -/
theorem extend_sum {R Λ : Type} [CommRing R] {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (x : M) (r : R)
    (z : Λ →₀ ℤ) (w : Λ → N) (a : Λ → R) (hx : f x = ∑ᶠ i, z i • w i)
    (ha : ∀ i, a i = r * (z i : R)) :
    extend R f (r ⊗ₜ[ℤ] x) = ∑ᶠ i, a i ⊗ₜ[ℤ] w i := by
  rw [extend, TensorProduct.map_tmul]
  change r ⊗ₜ[ℤ] f x = _
  rw [hx]
  have hf : Function.HasFiniteSupport (fun i => z i • w i) := by
    apply z.support.finite_toSet.subset
    intro i hi
    exact Finsupp.mem_support_iff.mpr fun h => hi (by simp [h])
  rw [finsum_eq_sum _ hf, TensorProduct.tmul_sum]
  have eq (i : Λ) : a i ⊗ₜ[ℤ] w i = r ⊗ₜ[ℤ] (z i • w i) := by
    rw [ha, ← TensorProduct.smul_tmul, zsmul_eq_mul, mul_comm]
  rw [finsum_congr eq, finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
  intro i hi
  apply hf.mem_toFinset.mpr
  intro hz
  change z i • w i = 0 at hz
  apply hi
  change r ⊗ₜ[ℤ] (z i • w i) = 0
  rw [hz, TensorProduct.tmul_zero]

/-- Extend restriction by the identity on the two Macdonald parameters. -/
def restrictQt (S : Subgroup (linSymm I)) :=
  extend QQt (restrict (regular_inclusion S)).toAddMonoidHom

/-- Restriction of `macdonaldClass` is the equivariant Macdonald coefficient,
expressed in the weight lines of the chosen torus.
This holds for every triple, including unequal sizes and empty cones. -/
theorem restrict_macdonaldClass :
    restrictQt T (macdonaldClass A) =
      ∑ᶠ γ, equivariantMacPair C γ ⊗ₜ[ℤ] weightLine E γ := by
  refine extend_sum (restrict (regular_inclusion T)).toAddMonoidHom (torEuler A.coneIdeal)
    (normalizingFactor μ ν lam) (geometricKCharacter C) (weightLine E)
    (equivariantMacPair C) (restrict_geometricKCharacter C E) ?_
  intro γ
  by_cases hs : lam.size = μ.size + ν.size
  · rw [normalizingFactor, ite_eq_left hs, equivariantMacPair_apply C hs, geometricKCharacter_apply]
  · simp [normalizingFactor, hs, equivariantMacPair_eq_zero_of_size_ne C hs]

end
end UnionCorr.ConeTor
