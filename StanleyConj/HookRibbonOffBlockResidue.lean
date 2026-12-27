import StanleyConj.HookRibbonOffBlock
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Off-block elimination from the residue matrix

For the generator normalization in *Exact prefix and circular counts*,
`prefix_count.md` §5 at `6ea539c`, we allow any finite number of
derivations. A left inverse over the residue field lifts to a left
inverse over the local ring after a square matrix correction. Linear
combinations with these coefficients differentiate the generators
exactly and still annihilate the parameter.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open IsLocalRing

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A rectangular matrix of full column rank modulo the maximal ideal admits
a left inverse over the local ring. -/
theorem exists_leftInverse_of_residue_rank [DecidableEq ι] (M : Matrix κ ι A)
    (hrank : (M.map (residue A)).rank = Fintype.card ι) :
    ∃ B : Matrix ι κ A, B * M = 1 := by
  let N := M.map (residue A)
  have hs : Function.Surjective N.vecMulLinear := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row,
      Module.finrank_fintype_fun_eq_card]
    exact hrank
  obtain ⟨C, hC⟩ := (Matrix.vecMul_surjective_iff_exists_left_inverse (A := N)).mp hs
  choose b hb using fun i j => residue_surjective (R := A) (C i j)
  let B : Matrix ι κ A := Matrix.of b
  have hB : B.map (residue A) = C := Matrix.ext hb
  have hu : IsUnit (B * M).det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hB, hC,
      Matrix.det_one]
    exact one_ne_zero
  exact ⟨(B * M)⁻¹ * B, by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu]⟩

variable {K : Type*} [Field K] [Algebra K A] {t : A}

/-- The matrix of derivatives at the closed point, with derivations indexing
the rows and off-block generators indexing the columns. -/
def residueMatrix (y : ι → A) (D : κ → Derivation K A A) :
    Matrix κ ι (ResidueField A) :=
  Matrix.of fun i j => residue A (D i (y j))

/-- Normalize the derivations on the chosen generators without changing
the fact that they annihilate the parameter. -/
theorem exists_derivations_of_residue_rank [DecidableEq ι]
    {y : ι → A} (D : κ → Derivation K A A)
    (hrank : (residueMatrix y D).rank = Fintype.card ι) (ht : ∀ i, D i t = 0) :
    ∃ E : ι → Derivation K A A,
      (∀ i j, E i (y j) = if i = j then 1 else 0) ∧ ∀ i, E i t = 0 := by
  let M : Matrix κ ι A := Matrix.of fun i j => D i (y j)
  obtain ⟨B, hB⟩ := exists_leftInverse_of_residue_rank M hrank
  refine ⟨fun i => ∑ k, B i k • D k, ?_, ?_⟩
  · intro i j
    rw [combination_apply]
    change (B * M) i j = _
    rw [hB, Matrix.one_apply]
  · intro i
    simp [combination_apply, ht]

variable [CharZero K] [IsNoetherianRing A] {L : Ideal A} {y : ι → A}

/-- Full column rank of the derivative matrix at the closed point suffices
to exclude every power of the non-nilpotent parameter from the ideal. -/
theorem pow_notMem_of_residue_rank (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ maximalIdeal A) (D : κ → Derivation K A A)
    (hrank : (residueMatrix y D).rank = Fintype.card ι)
    (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) (n : ℕ) : t ^ n ∉ L := by
  classical
  obtain ⟨E, hE, hEt⟩ := exists_derivations_of_residue_rank D hrank ht
  exact pow_notMem_of_derivations hgen hL E hE hEt hne n

/-- With full column rank over the residue field one may set all off-block
generators to zero over a field while preserving the nonvanishing of the
parameter and of every unit, including minors nonzero at the closed point. -/
theorem exists_field_of_residue_rank (hgen : Ideal.span (Set.range y) = L)
    (hL : L ≤ maximalIdeal A) (D : κ → Derivation K A A)
    (hrank : (residueMatrix y D).rank = Fintype.card ι)
    (ht : ∀ i, D i t = 0) (hne : ∀ n : ℕ, t ^ n ≠ 0) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra K F) (φ : A →ₐ[K] F),
      (∀ i, φ (y i) = 0) ∧ φ t ≠ 0 ∧ ∀ z : A, IsUnit z → φ z ≠ 0 := by
  classical
  obtain ⟨E, hE, hEt⟩ := exists_derivations_of_residue_rank D hrank ht
  exact exists_field_of_derivations hgen hL E hE hEt hne

end SymFun.HookRibbon.OffBlock
