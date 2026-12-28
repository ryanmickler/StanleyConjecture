import StanleyConj.GenKTT
import StanleyConj.GeoJackPoly
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The common summand bound in Geometric KTT

Suppose the rows of a triple `T` are split into triples `A` and `B` which both contain the rows of
a triple `C`. We prove the linear algebra step from (8) to (6) in
`notes/geometric_ktt/horn_separation.md`, §4, “Injection and the common summand”. It is the
inequality

  `dim H_T + choose (dim H_C) 2 ≤ dim H_A * dim H_B`.

The hypotheses are an injection `r : H_T → H_B ⊗ H_A`, which is (8), surjections `pB : H_B → H_C`
and `pA : H_A → H_C`, and invariance of `(pB ⊗ pA) (r x)` under exchanging the two factors of
`H_C ⊗ H_C`. `GenKTTFlip` and `GenKTTFlagMaps` construct such maps from flag determinants. The
identification of the four dimensions with Littlewood–Richardson coefficients is a further
hypothesis of the last section. There ordinary factorization `c_T = c_A c_B` forces `c_C = 1` when
`c_C` is positive.

For the proof, choose a basis of `H_C`. The differences of the tensor coordinates at `(i, j)` and
`(j, i)` for `i < j` define a surjection from `H_C ⊗ H_C` to a space of dimension
`choose (dim H_C) 2`. Its composite with `pB ⊗ pA` is onto and vanishes on the image of `r`.
-/

open Module
open scoped TensorProduct

namespace UnionCorr.KTT

noncomputable section

variable {H_C : Type*} [AddCommGroup H_C] [Module ℂ H_C]

section Coordinates

variable {n : ℕ} (b : Basis (Fin n) ℂ H_C)

/-- The alternating coordinates of a tensor are the differences `xᵢⱼ - xⱼᵢ` for `i < j`
in the tensor product basis induced by `b`. -/
private def alternatingCoordinates :
    H_C ⊗[ℂ] H_C →ₗ[ℂ] ({p : Fin n × Fin n // p.1 < p.2} → ℂ) :=
  LinearMap.pi fun p =>
    (b.tensorProduct b).coord p.val - (b.tensorProduct b).coord p.val.swap

/-- Prescribe the strictly upper triangular coordinates and set all other coordinates
to zero. Each prescribed entry is then its own alternating coordinate. -/
private theorem alternatingCoordinates_surjective :
    Function.Surjective (alternatingCoordinates b) := by
  intro f
  let g : Fin n × Fin n → ℂ := fun p => if h : p.1 < p.2 then f ⟨p, h⟩ else 0
  obtain ⟨x, hx⟩ := (b.tensorProduct b).equivFun.surjective g
  refine ⟨x, ?_⟩
  rw [Basis.equivFun_apply] at hx
  funext p
  rw [alternatingCoordinates, LinearMap.pi_apply, LinearMap.sub_apply, Basis.coord_apply,
    Basis.coord_apply, congrFun hx p.val, congrFun hx p.val.swap]
  simp [g, p.property, not_lt_of_ge p.property.le]

/-- Flipping the two tensor factors interchanges the two basis indices. -/
private theorem tensor_coord_comm (x : H_C ⊗[ℂ] H_C) (i j : Fin n) :
    (b.tensorProduct b).coord (i, j) (TensorProduct.comm ℂ H_C H_C x) =
      (b.tensorProduct b).coord (j, i) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [Basis.coord_apply, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- A tensor fixed by the flip has zero alternating coordinates. -/
private theorem alternatingCoordinates_eq_zero_of_comm_eq_self (x : H_C ⊗[ℂ] H_C)
    (hx : TensorProduct.comm ℂ H_C H_C x = x) : alternatingCoordinates b x = 0 := by
  funext p
  rcases p with ⟨⟨i, j⟩, _⟩
  rw [alternatingCoordinates, LinearMap.pi_apply, LinearMap.sub_apply, Pi.zero_apply,
    sub_eq_zero]
  have h := tensor_coord_comm b x i j
  rw [hx] at h
  exact h

end Coordinates

variable {H_T H_B H_A : Type*}
  [AddCommGroup H_T] [Module ℂ H_T]
  [AddCommGroup H_B] [Module ℂ H_B] [FiniteDimensional ℂ H_B]
  [AddCommGroup H_A] [Module ℂ H_A] [FiniteDimensional ℂ H_A]
  [FiniteDimensional ℂ H_C]
  (r : H_T →ₗ[ℂ] H_B ⊗[ℂ] H_A) (pB : H_B →ₗ[ℂ] H_C) (pA : H_A →ₗ[ℂ] H_C)
  (hr : Function.Injective r) (hB : Function.Surjective pB) (hA : Function.Surjective pA)
  (hflip : ∀ x, TensorProduct.comm ℂ H_C H_C (TensorProduct.map pB pA (r x)) =
    TensorProduct.map pB pA (r x))

include hr hB hA hflip

/-- Inequality (6) of §4 of `horn_separation.md`, in additive form. If `r` is injective, `pB` and
`pA` are onto, and `pB ⊗ pA` sends the image of `r` to tensors fixed by exchanging the two
factors, then the image of `r` has codimension at least `choose (dim H_C) 2` in `H_B ⊗ H_A`. The
space `H_T` is finite dimensional because `r` is injective. -/
theorem finrank_add_choose_two_le_of_common_summand :
    finrank ℂ H_T + (finrank ℂ H_C).choose 2 ≤ finrank ℂ H_A * finrank ℂ H_B := by
  let b := finBasis ℂ H_C
  let q := (alternatingCoordinates b).comp (TensorProduct.map pB pA)
  have hq : Function.Surjective q :=
    (alternatingCoordinates_surjective b).comp (TensorProduct.map_surjective hB hA)
  have hker : LinearMap.range r ≤ LinearMap.ker q := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (alternatingCoordinates_eq_zero_of_comm_eq_self b _ (hflip x))
  have hle := Submodule.finrank_mono hker
  rw [LinearMap.finrank_range_of_inj hr] at hle
  have hdim := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hq, finrank_top, finrank_pi, Fintype.card_subtype,
    Geo.JackPoly.card_lt_pairs, finrank_tensorProduct, mul_comm, add_comm] at hdim
  exact (Nat.add_le_add_right hle _).trans_eq hdim

/-- Under the same hypotheses on `r`, `pB` and `pA`, if `dim H_T = dim H_A * dim H_B` and `H_C`
has positive dimension, then `H_C` has dimension one. -/
theorem finrank_common_summand_eq_one
    (heq : finrank ℂ H_T = finrank ℂ H_A * finrank ℂ H_B)
    (hpos : 0 < finrank ℂ H_C) : finrank ℂ H_C = 1 := by
  have h := finrank_add_choose_two_le_of_common_summand r pB pA hr hB hA hflip
  rw [← heq] at h
  have hzero : (finrank ℂ H_C).choose 2 = 0 := by omega
  have := Nat.choose_eq_zero_iff.mp hzero
  omega

section LittlewoodRichardson

variable {T A B : Triple}
  (hdT : lrCoeff T.1 T.2.1 T.2.2 = (finrank ℂ H_T : ℚ))
  (hdA : lrCoeff A.1 A.2.1 A.2.2 = (finrank ℂ H_A : ℚ))
  (hdB : lrCoeff B.1 B.2.1 B.2.2 = (finrank ℂ H_B : ℚ))

include hdT hdA hdB

/-- Inequality (6) for the library's rational-valued LR coefficients. The hypotheses are those on
`r`, `pB` and `pA` and the identification of `c_T`, `c_A` and `c_B` with the dimensions of `H_T`,
`H_A` and `H_B`. The binomial is that of the natural number `dim H_C`, cast to ℚ. -/
theorem choose_two_finrank_le_lrCoeff_mul_sub :
    ((finrank ℂ H_C).choose 2 : ℚ) ≤
      lrCoeff A.1 A.2.1 A.2.2 * lrCoeff B.1 B.2.1 B.2.2 - lrCoeff T.1 T.2.1 T.2.2 := by
  rw [hdT, hdA, hdB, le_sub_iff_add_le, add_comm]
  exact_mod_cast finrank_add_choose_two_le_of_common_summand r pB pA hr hB hA hflip

variable {C : Triple}
  (hdC : lrCoeff C.1 C.2.1 C.2.2 = (finrank ℂ H_C : ℚ))
  (heq : lrCoeff T.1 T.2.1 T.2.2 =
    lrCoeff A.1 A.2.1 A.2.2 * lrCoeff B.1 B.2.1 B.2.2)
  (hpos : 0 < lrCoeff C.1 C.2.1 C.2.2)

include hdC heq hpos

/-- With the four dimension identifications and the hypotheses on `r`, `pB` and `pA`, ordinary LR
factorization (1), `c_T = c_A c_B`, and `c_C > 0` imply that `H_C` has dimension one. -/
theorem finrank_common_summand_eq_one_of_lrCoeff_eq_mul : finrank ℂ H_C = 1 := by
  rw [hdT, hdA, hdB] at heq
  rw [hdC] at hpos
  apply finrank_common_summand_eq_one r pB pA hr hB hA hflip
  · exact_mod_cast heq
  · exact_mod_cast hpos

/-- If `c_T = c_A c_B` and `c_C > 0`, then `c_C = 1`, given the four dimension identifications and
the injectivity, surjectivity and symmetry of the maps `r`, `pB` and `pA`. -/
theorem lrCoeff_common_summand_eq_one : lrCoeff C.1 C.2.1 C.2.2 = 1 := by
  rw [hdC, finrank_common_summand_eq_one_of_lrCoeff_eq_mul r pB pA hr hB hA hflip
    hdT hdA hdB hdC heq hpos, Nat.cast_one]

end LittlewoodRichardson

end

end UnionCorr.KTT
