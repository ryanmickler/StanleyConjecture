import StanleyConj.ZetaStripTranslations
import StanleyConj.S6GeometricWeyl
import StanleyConj.ZetaLink
import StanleyConj.GenLinearCone
import StanleyConj.WindowVertex

/-!
# The ambient space and vertex of the hook matrix cone

The end of §1 of `notes/geometric_symmetries/hook_matrix_cone.md` (f9ffd46e, 12 December 2026)
uses that the cone spans its ambient space and has zero vertex. We
also treat size three. Distinct coordinate weights separate the linear
terms. Polarizing the diagonal entries of AB + ab I then detects every
possible translation direction.
-/

open Geo Matrix MvPolynomial
open scoped Matrix
namespace UnionCorr
noncomputable section

variable {n : ℕ}
local notation "I" => tangentConeIdeal (Yideal n)
local notation "PolyY" => MvPolynomial (YCoord n) ℂ

namespace StripCone

/-- No individual coordinate vanishes on the scheme cone for n ≥ 3.
For n = 3 the graph closure is already a cone. In larger sizes the
product with a is excluded by the two signed arcs. -/
theorem X_not_mem_cone (hn : 3 ≤ n) (m : YCoord n) : (X m : PolyY) ∉ I := by
  rcases hn.eq_or_lt with rfl | h
  · rw [S6.tangentConeIdeal_Y3]
    exact X_not_mem_Yideal _
  · intro hm
    exact high_of_mul_mem h ((I).mul_mem_left (X .ap) hm)

/-- Weight separation isolates each coefficient of a linear form. -/
theorem linear_weight (hn : 3 ≤ n) {f : PolyY} (hd : f.IsHomogeneous 1) (m : YCoord n) :
    weightedHomogeneousComponent wY (wY m) f = C (coeff (Finsupp.single m 1) f) * X m := by
  have hi : Function.Injective (wY (n := n)) := by
    rcases hn.eq_or_lt with rfl | h
    · exact S6.wY3_injective
    · exact WeylInv.wY_injective_of_four_le h
  ext e
  rw [coeff_weightedHomogeneousComponent, coeff_C_mul, coeff_X]
  by_cases he : Finsupp.single m 1 = e
  · subst e
    rw [Finsupp.weight_single, one_smul, if_pos rfl, if_pos rfl, mul_one]
  rw [if_neg he, mul_zero]
  by_cases hz : coeff e f = 0
  · simp [hz]
  obtain ⟨k,rfl⟩ := LinCone.exists_eq_single_of_degree_eq_one
    (StairTC.degree_eq_of_isHomogeneous hd hz)
  rw [Finsupp.weight_single, one_smul, if_neg (fun h => he (by rw [hi h]))]

end StripCone

/-- **No linear equations on the hook matrix cone.** For n ≥ 3 the tangent
space of Y at zero is the entire coordinate space. This proves the input
`TCYNoLinear` in `ZetaLink`. The source is the proof of Corollary 6.3(ii)
(`cor:consequences`) in *The Littlewood–Richardson coefficient of a triple
as a local invariant of the union correspondence on Hilbert schemes of points*,
`union_correspondence_note.tex`, merged note of 6–7 December 2026 with
Appendix F of 9 December. The note uses the bidegrees in τ and B. Here
the full torus grading of the tangent ideal separates individual variables. -/
theorem Zeta.tcYNoLinear : Zeta.TCYNoLinear := by
  intro n hn f hf hd
  rw [LinCone.eq_sum_of_isHomogeneous_one hd]
  apply Finset.sum_eq_zero
  intro m _
  have he := StairTC.TCY_homogeneous_wY n f hf (wY m)
  rw [StripCone.linear_weight hn hd] at he
  by_cases hz : coeff (Finsupp.single m 1) f = 0
  · rw [hz, map_zero, zero_mul]
  have h := (tangentConeIdeal (Yideal n)).mul_mem_left (C (coeff (Finsupp.single m 1) f)⁻¹) he
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hz, map_one, one_mul] at h
  exact False.elim (StripCone.X_not_mem_cone hn m h)

namespace StripCone

/-- The linear cross term contributed by a coordinate product in direction v. -/
def crossTerm (v : YCoord n → ℂ) (x y : YCoord n) : PolyY := C (v x) * X y + C (v y) * X x

/-- The cross term has degree one. -/
theorem cross_degree (v : YCoord n → ℂ) (x y : YCoord n) :
    (crossTerm v x y).IsHomogeneous 1 :=
  ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)).add
    ((isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _))

/-- Subtracting the two translates of a coordinate product cancels its
constant and quadratic parts. -/
theorem cross_translate (v : YCoord n → ℂ) (x y : YCoord n) :
    Window.transl v (X x * X y) - Window.transl (-v) (X x * X y) =
      crossTerm v x y + crossTerm v x y := by
  simp only [Window.transl, map_mul, aeval_X, Pi.neg_apply, map_neg, crossTerm]
  ring

/-- The polarization of the i-th diagonal product equation. -/
def crossProduct (v : YCoord n → ℂ) (i : Fin n) : PolyY :=
  (∑ j, crossTerm v (.c (.A i j)) (.c (.B j i))) + crossTerm v .ap (.c .Bp)

/-- Every vertex direction annihilates the polarization identically since
it is a homogeneous linear form in the tangent cone ideal. -/
theorem cross_zero (hn : 3 ≤ n) {v : YCoord n → ℂ} (hv : v ∈ Window.vertSet (I)) (i : Fin n) :
    crossProduct v i = 0 := by
  obtain ⟨S,hS⟩ := Window.vertexLemma.1 _ (I) (fun _ hf => component_mem hf)
  have hv' : -v ∈ Window.vertSet (I) := by
    rw [← hS] at hv ⊢
    exact S.neg_mem hv
  have he := (I).sub_mem (hv _ (productEquation_mem i i)) (hv' _ (productEquation_mem i i))
  simp only [productEquation, if_true, map_add, map_sum] at he
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib] at he
  simp only [cross_translate, Finset.sum_add_distrib] at he
  rw [add_add_add_comm] at he
  have hd : (crossProduct v i).IsHomogeneous 1 :=
    (IsHomogeneous.sum _ _ 1 (fun _ _ => cross_degree _ _ _)).add (cross_degree _ _ _)
  have he' : crossProduct v i + crossProduct v i = 0 :=
    Zeta.tcYNoLinear _ hn _ he (hd.add hd)
  rw [← two_mul] at he'
  exact (mul_eq_zero.mp he').resolve_left (by norm_num)

/-- **Zero vertex of the matrix cone.** For n ≥ 3 the only translation
preserving the scheme ideal is the zero translation. Thus passing to the
quotient by the vertex space in the GSG definition does not change this
model. The diagonal polarizations detect both pivots and all matrix entries. -/
theorem vertSet_eq_zero (hn : 3 ≤ n) : Window.vertSet (I) = {0} := by
  ext v
  rw [Set.mem_singleton_iff]
  constructor
  · intro hv
    have he (i : Fin n) (z : YCoord n → ℂ) : aeval z (crossProduct v i) = 0 := by
      rw [cross_zero hn hv, map_zero]
    let p : Fin n := ⟨0,by omega⟩
    funext m
    rcases m with _ | (⟨i,j⟩ | ⟨j,i⟩ | _)
    · simpa [crossProduct, crossTerm, point] using he p (point 0 0 0 1)
    · simpa [crossProduct, crossTerm, point, Matrix.single_apply, mul_ite] using
        he i (point 0 0 (Matrix.single j i 1) 0)
    · simpa [crossProduct, crossTerm, point, Matrix.single_apply, mul_ite] using
        he i (point 0 (Matrix.single i j 1) 0 0)
    · simpa [crossProduct, crossTerm, point] using he p (point 1 0 0 0)
  · rintro rfl f hf
    rwa [Window.VertexAux.transl_zero]

end StripCone
end
end UnionCorr
