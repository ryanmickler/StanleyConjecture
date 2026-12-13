import StanleyConj.Gr36Characters
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.ZMod.Basic

/-!
# Certifying Plücker Betti bounds with integer minors

The selected columns in the Schreyer resolution can be checked after choosing
the same number of rows. A determinant nonzero modulo five gives a lower
bound in characteristic zero. The proof only uses reduction on the integral
minor. No specialization from the complex field to a finite field is involved.
-/

noncomputable section

namespace Gr36.Betti

/-- A witness for an image dimension of at least k. The columns map into the
source, the projection selects rows of the target, and their composite with
the given differential is an integer matrix of nonzero determinant modulo 5. -/
def HasMinor {n m : ℕ} (d : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)) (k : ℕ) : Prop :=
  ∃ (c : (Fin k → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (row : Fin k → Fin m)
    (A : Matrix (Fin k) (Fin k) ℤ),
    (∀ x : Fin k → ℂ, (d (c x)) ∘ row = ((Int.castRingHom ℂ).mapMatrix A).mulVec x) ∧
    ((Int.castRingHom (ZMod 5)).mapMatrix A).det ≠ 0

/-- The same columns have independent images over ℂ. The determinant maps
from ℤ separately to ℂ and to the residue field. -/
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

/-- The twenty nonzero shift bounds in `pivotCount` require only integer
minors. This is the test performed in `check_gr36_schreyer.py`. -/
def Reduction.HasSchreyerMinors (C : Reduction) : Prop :=
  ∀ i j, 0 < pivotCount i j → HasMinor (C.d i j) (pivotCount i j)

/-- The numerical image witnesses follow from the residue calculations. -/
theorem Reduction.HasSchreyerMinors.hasPivots {C : Reduction} (h : C.HasSchreyerMinors) :
    C.HasPivots pivotCount :=
  fun i j hp => (h i j hp).independent

/-- The Betti table and the individual torus weights of Gruson, Sam and
Weyman, arXiv:1203.2575v2, §6.3, pp. 30–31, from one-sided minors, the
free term counts and the signed character. All data refer to the complex
at the origin. Exactness over the polynomial ring is a separate question. -/
theorem grusonSamWeyman2013_sec_6_3_of_minors (C : Reduction) (hs : C.size = schreyerSize)
    (hm : C.HasSchreyerMinors) (W : WeightData C) :
    C.betti = grusonSamWeyman2013_sec_6_3_betti ∧
    ∀ (w : Content) (i j : ℕ), ((W.strand w).betti i j : ℚ) =
      MvPolynomial.coeff w (grusonSamWeyman2013_sec_6_3_character i j) :=
  ⟨grusonSamWeyman2013_sec_6_3_betti_of_pivots C hs hm.hasPivots,
    grusonSamWeyman2013_sec_6_3_character_of_pivots C hs hm.hasPivots W⟩

end Gr36.Betti
