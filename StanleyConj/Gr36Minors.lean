import StanleyConj.Gr36Characters
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.ZMod.Basic

/-!
# Integer minors as witnesses of rank bounds for the Plücker resolution

This module expresses the rank witnesses of `Gr36Betti` as integer minors with determinant
nonzero modulo five, which is the test made by the function `pivot_minors` of
`checks/check_gr36_schreyer.py` (`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`,
§3). It then combines `Gr36Betti` and `Gr36Characters` into one implication (§4 of the same
note).

**Notation.** The tables s_ij and r_ij, the strands C_w and the characters χ_ij are as in
`Gr36Betti` and `Gr36Characters`. A linear map d : ℂⁿ → ℂᵐ *has a minor of size k*
(`Gr36.Betti.HasMinor d k`) when there are a linear map c : ℂᵏ → ℂⁿ, a choice of k coordinates
of ℂᵐ and a k × k integer matrix A such that those coordinates of d(c(x)) are A x for every x,
and det A is nonzero modulo 5. Then det A is
nonzero in ℤ, hence in ℂ, and d ∘ c is injective. Reduction modulo five is applied only to the
integer matrix A, so no comparison between ℂ and a finite field is needed.

**Main results.**
* `Gr36.Betti.HasMinor.independent`: a minor gives a map c with d ∘ c injective.
* `Gr36.Betti.grusonSamWeyman2013_sec_6_3_of_minors`: for a family of complexes with the sizes
  s_ij of the raw resolution, minors of sizes r_ij for the twenty nonzero entries of r and weight
  data, the homology has the Betti table and the torus characters of Gruson, Sam and Weyman,
  arXiv:1203.2575v2, §6.3, pp. 30–31. Exactness over the polynomial ring is a separate question.
-/

noncomputable section

namespace Gr36.Betti

/-- A witness that the linear map d : ℂⁿ → ℂᵐ has rank at least k: a linear map c : ℂᵏ → ℂⁿ, a
choice ρ of k coordinates of ℂᵐ (`row`) and a k × k integer matrix A such that the ρ-coordinates
of d(c(x)) are A x for every x, with det A nonzero modulo 5. -/
def HasMinor {n m : ℕ} (d : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (k : ℕ) : Prop :=
  ∃ (c : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (row : Fin k → Fin m)
    (A : Matrix (Fin k) (Fin k) ℤ),
    (∀ x : Fin k → ℂ, (d (c x)) ∘ row = ((Int.castRingHom ℂ).mapMatrix A).mulVec x) ∧
    ((Int.castRingHom (ZMod 5)).mapMatrix A).det ≠ 0

/-- A minor gives a map c with d ∘ c injective. The determinant of A is nonzero in ℤ because it is
nonzero modulo 5, and hence nonzero in ℂ. -/
theorem HasMinor.independent {n m k : ℕ} {d : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)}
    (h : HasMinor d k) :
    ∃ c : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ), Function.Injective (d.comp c) := by
  obtain ⟨c, row, A, he, hd⟩ := h
  have hn : A.det ≠ 0 := by
    intro hz
    exact hd (by rw [← RingHom.map_det, hz, map_zero])
  have hc : ((Int.castRingHom ℂ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (A.det : ℂ) ≠ 0
    exact_mod_cast hn
  refine ⟨c, fun x y hxy => Matrix.mulVec_injective_of_det_ne_zero hc ?_⟩
  rw [← he, ← he]
  exact congrArg (fun v => v ∘ row) (show d (c x) = d (c y) from hxy)

/-- Minors for the twenty nonzero entries of the table r (`pivotCount`): whenever r_ij > 0, the
map d_{ij} has a minor of size r_ij. This is the test of the function `pivot_minors` of
`checks/check_gr36_schreyer.py`. -/
def Reduction.HasSchreyerMinors (C : Reduction) : Prop :=
  ∀ i j, 0 < pivotCount i j → HasMinor (C.d i j) (pivotCount i j)

/-- Minors of sizes r_ij give witnesses of the rank bounds r_ij of `Gr36Betti` (`HasPivots`). -/
theorem Reduction.HasSchreyerMinors.hasPivots {C : Reduction} (h : C.HasSchreyerMinors) :
    C.HasPivots pivotCount :=
  fun i j hp => (h i j hp).independent

/-- Betti table and torus characters from minors. If C has the sizes s_ij of the raw resolution,
minors of sizes r_ij and weight data W with strands C_w, then the homology dimensions of C are
the Betti table of Gruson, Sam and Weyman, arXiv:1203.2575v2, §6.3, p. 31, and for every content
w, in every homological and internal degree, the homology of C_w has dimension equal to the
coefficient of x^w in the listed character χ_ij (pp. 30–31). All data concern complexes of vector
spaces. Exactness of a polynomial resolution that reduces to C is not part of this statement. -/
theorem grusonSamWeyman2013_sec_6_3_of_minors (C : Reduction) (hs : C.size = schreyerSize)
    (hm : C.HasSchreyerMinors) (W : WeightData C) :
    C.betti = grusonSamWeyman2013_sec_6_3_betti ∧
    ∀ (w : Content) (i j : ℕ), ((W.strand w).betti i j : ℚ) =
      MvPolynomial.coeff w (grusonSamWeyman2013_sec_6_3_character i j) :=
  ⟨grusonSamWeyman2013_sec_6_3_betti_of_pivots C hs hm.hasPivots,
    grusonSamWeyman2013_sec_6_3_character_of_pivots C hs hm.hasPivots W⟩

end Gr36.Betti
