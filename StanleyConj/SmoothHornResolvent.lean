import StanleyConj.Vandermonde
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial cancellation in the Horn resolvent

This is the ordered-point calculation in §1, Lemma 1 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). The variable of the inner
polynomial ring is the spectral parameter. The outer variable is the ordinate.
Rows of the evaluation matrix index slots, and columns index input relations
in decreasing order, to match the bialternant in `StanleyConj.SchurFacts`.
-/

noncomputable section

open Polynomial Finset

namespace UnionCorr.StanleySmooth.Horn

variable {k : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- The determinant evaluating one family of input relations at independent ordinates.
The coefficients in `R` may include the spectral parameter. -/
def alternant (f : Fin k → R[X]) : MvPolynomial (Fin k) R :=
  (Matrix.of fun j i => (f i).eval₂ MvPolynomial.C (MvPolynomial.X j)).det

/-- Permuting the ordinates permutes the rows of the evaluation matrix. -/
theorem alternant_antisymmetric (f : Fin k → R[X]) :
    (alternant f).IsAntisymmetric := by
  intro σ
  rw [alternant, AlgHom.map_det, zsmul_eq_mul, ← Matrix.det_permute]
  congr 1
  apply Matrix.ext
  intro j i
  change (MvPolynomial.rename σ).toRingHom
    ((f i).eval₂ MvPolynomial.C (MvPolynomial.X j)) =
    (f i).eval₂ MvPolynomial.C (MvPolynomial.X (σ j))
  rw [hom_eval₂]
  simp
  congr 1
  ext r
  simp

/-- The polynomial obtained by dividing the product of the two determinants
by one Vandermonde still contains a Vandermonde. Both facts hold before any
specialization, even when the specialized ordinates will coincide. -/
theorem exists_numerator [IsDomain R] [CharZero R] (f g : Fin k → R[X]) :
    ∃ B : MvPolynomial (Fin k) R, MvPolynomial.vandermondeProd k R ∣ B ∧
      MvPolynomial.vandermondeProd k R * B = alternant f * alternant g := by
  obtain ⟨p, hp⟩ := MvPolynomial.vandermondeProd_dvd_of_isAntisymmetric
    (two_ne_zero (α := R)) (alternant_antisymmetric f)
  obtain ⟨q, hq⟩ := MvPolynomial.vandermondeProd_dvd_of_isAntisymmetric
    (two_ne_zero (α := R)) (alternant_antisymmetric g)
  refine ⟨_, dvd_mul_right _ (p * q), ?_⟩
  rw [hp, hq]
  ring

/-- Specializing the coefficients and all ordinate variables gives the determinant
of the specialized evaluation matrix. -/
theorem eval_alternant (φ : R →+* S) (y : Fin k → S) (f : Fin k → R[X]) :
    MvPolynomial.eval₂Hom φ y (alternant f) =
      (Matrix.of fun j i => (f i).eval₂ φ (y j)).det := by
  rw [alternant, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro j i
  change (MvPolynomial.eval₂Hom φ y) ((f i).eval₂ MvPolynomial.C (MvPolynomial.X j)) =
    (f i).eval₂ φ (y j)
  rw [hom_eval₂]
  simp
  congr 1
  ext r
  simp

/-- The value of the Vandermonde on scalar ordinates, with Macdonald's sign. -/
def delta (y : Fin k → S) : S :=
  ∏ i, ∏ j ∈ Ioi i, (y i - y j)

/-- A tuple with a repeated ordinate has zero Vandermonde, and these are the
only zeros over a domain. -/
theorem delta_ne_zero_iff [IsDomain S] (y : Fin k → S) :
    delta y ≠ 0 ↔ Function.Injective y := by
  simp only [delta, prod_ne_zero_iff, mem_univ, forall_true_left, mem_Ioi, sub_ne_zero]
  constructor
  · intro h i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (h i j hlt hij).elim
    · exact heq
    · exact (h j i hgt hij.symm).elim
  · exact fun h _ _ hij => h.ne hij.ne

/-- Ordinates are constant in the spectral variable, so the Vandermonde
specializes to a constant polynomial. -/
theorem eval_vandermonde (φ : R →+* S[X]) (y : Fin k → S) :
    MvPolynomial.eval₂Hom φ (C ∘ y) (MvPolynomial.vandermondeProd k R) =
      C (delta y) := by
  simp [MvPolynomial.vandermondeProd, delta, _root_.map_prod]

/-- After specializing the parameter at a point of an input, every relation
of that input vanishes there. The corresponding row makes the determinant zero. -/
theorem eval_alternant_eq_zero (φ : R →+* S[X]) (y : Fin k → S)
    (f : Fin k → R[X]) (j : Fin k) (x : S)
    (h : ∀ i, eval x ((f i).eval₂ φ (C (y j))) = 0) :
    eval x (MvPolynomial.eval₂Hom φ (C ∘ y) (alternant f)) = 0 := by
  rw [eval_alternant]
  change evalRingHom x _ = 0
  rw [RingHom.map_det]
  exact Matrix.det_eq_zero_of_row_eq_zero j h

/-- The denominator of the resolvent has one monic linear factor per slot. -/
def denominator (x : Fin k → S) : S[X] := ∏ j, (X - C (x j))

/-- The denominator is monic over an arbitrary coefficient ring. -/
theorem denominator_monic (x : Fin k → S) : (denominator x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- Lemma 1 on ordered tuples of a configuration with distinct abscissas and
distinct ordinates. The tuple itself may have repetitions. If all ordinates
are distinct, each slot belongs to one input and gives a simple root of the
numerator. Otherwise the remaining Vandermonde kills the entire polynomial. -/
theorem denominator_dvd_at_points {K : Type*} [Field K]
    (φ : R →+* K[X]) (x y : Fin k → K)
    (hxy : Function.Injective y → Function.Injective x)
    (f g : Fin k → R[X]) (B : MvPolynomial (Fin k) R)
    (hΔ : MvPolynomial.vandermondeProd k R ∣ B)
    (hB : MvPolynomial.vandermondeProd k R * B = alternant f * alternant g)
    (h : ∀ j, (∀ i, eval (x j) ((f i).eval₂ φ (C (y j))) = 0) ∨
              (∀ i, eval (x j) ((g i).eval₂ φ (C (y j))) = 0)) :
    denominator x ∣ MvPolynomial.eval₂Hom φ (C ∘ y) B := by
  let ψ := MvPolynomial.eval₂Hom φ (C ∘ y)
  by_cases hy : delta y = 0
  · obtain ⟨q, hq⟩ := hΔ
    rw [hq, map_mul, eval_vandermonde, hy, map_zero, zero_mul]
    exact dvd_zero _
  refine Fintype.prod_dvd_of_coprime
    (pairwise_coprime_X_sub_C (hxy ((delta_ne_zero_iff y).mp hy))) fun j => ?_
  apply dvd_iff_isRoot.mpr
  have he := congrArg (eval (x j)) (congrArg ψ hB)
  dsimp only [ψ] at he
  rw [map_mul, map_mul, eval_vandermonde, eval_mul, eval_C, eval_mul] at he
  apply (mul_eq_zero.mp (show delta y * eval (x j) (ψ B) = 0 from ?_)).resolve_left hy
  rw [he]
  rcases h j with hf | hg
  · rw [eval_alternant_eq_zero φ y f j _ hf, zero_mul]
  · rw [eval_alternant_eq_zero φ y g j _ hg, mul_zero]

/-- Substitute the output ordinates and map the coefficients, leaving the
spectral parameter free. The output ring may have nilpotent elements. -/
def specialize (φ : R →+* S[X]) (y : Fin k → S) :
    MvPolynomial (Fin k) R →+* S[X] := MvPolynomial.eval₂Hom φ (C ∘ y)

/-- A coefficient map commutes with the substitution of the output ordinates. -/
theorem map_specialize {A : Type*} [CommRing A] (β : S →+* A)
    (φ : R →+* S[X]) (y : Fin k → S) (B : MvPolynomial (Fin k) R) :
    Polynomial.map β (specialize φ y B) =
      specialize ((mapRingHom β).comp φ) (β ∘ y) B := by
  have h : (mapRingHom β).comp (specialize φ y) =
      specialize ((mapRingHom β).comp φ) (β ∘ y) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [specialize]
    · intro i
      simp [specialize, coe_mapRingHom]
  exact DFunLike.congr_fun h B

/-- Changing the coefficients maps each monic factor of the denominator
to the corresponding factor over the new base. -/
theorem map_denominator (β : R →+* S) (x : Fin k → R) :
    Polynomial.map β (denominator x) = denominator (β ∘ x) := by
  simp only [denominator, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    Function.comp_apply]

/-- The remainder after monic division encodes the entire negative part of
the resolvent by a finite list of regular equations. -/
def remainder (φ : R →+* S[X]) (x y : Fin k → S) (B : MvPolynomial (Fin k) R) : S[X] :=
  specialize φ y B %ₘ denominator x

/-- Even a nonflat change of coefficients preserves the resolvent remainder. -/
theorem map_remainder {A : Type*} [CommRing A] (β : S →+* A)
    (φ : R →+* S[X]) (x y : Fin k → S) (B : MvPolynomial (Fin k) R) :
    Polynomial.map β (remainder φ x y B) =
      remainder ((mapRingHom β).comp φ) (β ∘ x) (β ∘ y) B := by
  rw [remainder, map_modByMonic β (denominator_monic x), map_specialize,
    map_denominator, remainder]

/-- A test on ordered tuples suffices for the resolvent identity. Here `hβ`
expresses that any coefficient vanishing at all the tested points also
vanishes under `β`. In particular the conclusion works for further base
changes from a reduced ring on which the tests separate elements. -/
theorem denominator_dvd_of_tests {A K : Type*} [CommRing A] [Field K]
    (β : S →+* A) (tests : Set (S →+* K))
    (hβ : ∀ a, (∀ p ∈ tests, p a = 0) → β a = 0)
    (φ : R →+* S[X]) (x y : Fin k → S)
    (hxy : ∀ p ∈ tests, Function.Injective (p ∘ y) → Function.Injective (p ∘ x))
    (f g : Fin k → R[X]) (B : MvPolynomial (Fin k) R)
    (hΔ : MvPolynomial.vandermondeProd k R ∣ B)
    (hB : MvPolynomial.vandermondeProd k R * B = alternant f * alternant g)
    (h : ∀ p ∈ tests, ∀ j,
      (∀ i, eval (p (x j)) ((f i).eval₂ ((mapRingHom p).comp φ) (C (p (y j)))) = 0) ∨
      (∀ i, eval (p (x j)) ((g i).eval₂ ((mapRingHom p).comp φ) (C (p (y j)))) = 0)) :
    denominator (β ∘ x) ∣ specialize ((mapRingHom β).comp φ) (β ∘ y) B := by
  rw [← modByMonic_eq_zero_iff_dvd (denominator_monic (β ∘ x))]
  change remainder _ _ _ _ = 0
  rw [← map_remainder]
  ext n
  rw [coeff_map, coeff_zero]
  apply hβ
  intro p hp
  rw [← coeff_map, map_remainder]
  have hd := denominator_dvd_at_points ((mapRingHom p).comp φ) (p ∘ x) (p ∘ y)
    (hxy p hp) f g B hΔ hB (h p hp)
  rw [remainder, specialize, (modByMonic_eq_zero_iff_dvd (denominator_monic _)).mpr hd, coeff_zero]

end UnionCorr.StanleySmooth.Horn
