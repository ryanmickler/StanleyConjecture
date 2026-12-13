import StanleyConj.SmoothHornChart
import StanleyConj.WGAFlatCotangent
import Mathlib.Algebra.DualNumber

/-!
# Tight Horn equations on the Zariski tangent space

This is the relative translation test at the end of §1 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). We use the project's
`WGA.tanAt` and explicitly map the chart ring to the dual numbers.
-/

open MvPolynomial

noncomputable section

namespace UnionCorr.StanleySmooth.Horn

open WGA

variable {μ ν lam : YoungDiagram} {σ : Type} [Fintype σ]

/-- Evaluate a polynomial at the origin to first order in the direction
`v`. The infinitesimal coordinate is the chart derivative `WGA.derivAt`. -/
def dualAt (v : σ → ℂ) : MvPolynomial σ ℂ →+* DualNumber ℂ where
  toFun f := TrivSqZeroExt.inl (eval 0 f) + TrivSqZeroExt.inr (derivAt 0 f v)
  map_zero' := by simp
  map_one' := by simp [derivAt_apply]
  map_add' f g := by simp [add_add_add_comm, add_smul]
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp [derivAt_mul, mul_comm]

/-- Chart variables specialize to their tangent coordinates times the
infinitesimal generator. -/
theorem dualAt_X (v : σ → ℂ) (i : σ) :
    dualAt v (X i) = TrivSqZeroExt.inr (v i) := by
  have h : derivAt 0 (X i) v = v i := by
    simpa using derivAt_X_sub_C (0 : σ → ℂ) i v
  change TrivSqZeroExt.inl (eval 0 (X i : MvPolynomial σ ℂ)) +
    TrivSqZeroExt.inr (derivAt 0 (X i) v) = _
  rw [h, eval_X, Pi.zero_apply, TrivSqZeroExt.inl_zero, zero_add]

/-- At a monomial point on the union correspondence, a tangent vector
makes the entire ideal vanish over the dual numbers. -/
theorem dualAt_union (hon : OnUnion μ ν lam)
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) 0) :
    unionIdeal μ ν lam ≤ RingHom.ker (dualAt v) := by
  intro f hf
  apply RingHom.mem_ker.mpr
  change TrivSqZeroExt.inl (eval 0 f) + TrivSqZeroExt.inr (derivAt 0 f v) = _
  rw [eval_zero, hon f hf, mem_tanAt.mp hv f hf]
  simp

/-- The ambient vector translating the first and second inputs in the
abscissa direction at speeds `c` and `-a`, with the output fixed. -/
def relativeX (μ ν lam : YoungDiagram) (a c : ℕ) : TVar μ ν lam → ℂ :=
  Sum.elim (shiftX μ (c • (1 : ℂ))) (Sum.elim (shiftX ν (-(a • (1 : ℂ)))) 0)

/-- Taking the infinitesimal part of a border entry commutes with the
translation formula. -/
theorem inr_shiftX (ρ : YoungDiagram) (v : ℂ) (i : ChartVar ρ) :
    TrivSqZeroExt.inr (shiftX ρ v i) =
      shiftX ρ (TrivSqZeroExt.inr v : DualNumber ℂ) i := by
  unfold shiftX
  split
  · exact map_nsmul (TrivSqZeroExt.inrHom ℂ ℂ) _ _
  · simp

/-- Distinct nonnegative integers give distinct multiples of the dual
number generator over the complex numbers. -/
theorem injective_nsmul_eps :
    Function.Injective (fun t : ℕ => t • (DualNumber.eps : DualNumber ℂ)) := by
  intro i j h
  have he := congrArg TrivSqZeroExt.snd h
  simp only [TrivSqZeroExt.snd_smul, DualNumber.snd_eps] at he
  simp only [nsmul_eq_mul, mul_one] at he
  exact Nat.cast_injective (R := ℂ) he

/-- If the relative translation vector is tangent, the Horn inequality
holds and its equality forces the two weighted row sums to agree. -/
theorem constraints_of_tangent (hd : GraphDensity μ ν lam) (hon : OnUnion μ ν lam)
    {a c : ℕ} (hv : relativeX μ ν lam a c ∈ tanAt (unionIdeal μ ν lam) 0)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ) :
    width k lam γ ≤ width k μ α + width k ν β ∧
      (width k lam γ = width k μ α + width k ν β →
        c * width k μ α = a * width k ν β) := by
  refine constraints_on_union hd (dualAt _) (algebraMap ℚ (DualNumber ℂ))
    (dualAt_union hon hv) a c DualNumber.eps DualNumber.eps_pow_two
    injective_nsmul_eps ?_ ?_ ?_ h
  · funext i
    rw [Function.comp_apply, first, dualAt_X]
    change TrivSqZeroExt.inr (shiftX μ (c • (1 : ℂ)) i) = _
    rw [inr_shiftX, show (TrivSqZeroExt.inr (c • (1 : ℂ)) : DualNumber ℂ) =
      c • DualNumber.eps from map_nsmul (TrivSqZeroExt.inrHom ℂ ℂ) c (1 : ℂ)]
  · funext i
    rw [Function.comp_apply, second, dualAt_X]
    change TrivSqZeroExt.inr (shiftX ν (-(a • (1 : ℂ))) i) = _
    rw [inr_shiftX, TrivSqZeroExt.inr_neg, show (TrivSqZeroExt.inr (a • (1 : ℂ)) :
      DualNumber ℂ) = a • DualNumber.eps from map_nsmul (TrivSqZeroExt.inrHom ℂ ℂ) a (1 : ℂ)]
  · funext i
    rw [Function.comp_apply, output, dualAt_X]
    exact TrivSqZeroExt.inr_zero _

/-- Every monomial triple on the union satisfies all Horn inequalities
in the rank of the output, assuming density of the separated graph. -/
theorem horn_of_onUnion (hd : GraphDensity μ ν lam) (hon : OnUnion μ ν lam)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ) :
    width k lam γ ≤ width k μ α + width k ν β := by
  have hz : relativeX μ ν lam 0 0 = 0 := by
    funext i
    rcases i with i | i | i <;> simp [relativeX]
  have ht : relativeX μ ν lam 0 0 ∈ tanAt (unionIdeal μ ν lam) 0 := by
    rw [hz]
    exact Submodule.zero_mem _
  exact (constraints_of_tangent hd hon ht h).1

/-- A tight Horn inequality whose translation weight is nonzero excludes
the relative input translation from the tangent space. -/
theorem relativeX_not_tangent (hd : GraphDensity μ ν lam) (hon : OnUnion μ ν lam)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ)
    (he : width k lam γ = width k μ α + width k ν β)
    (hw : ν.size * width k μ α ≠ μ.size * width k ν β) :
    relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0 :=
  fun hv => hw ((constraints_of_tangent hd hon hv h).2 he)

end UnionCorr.StanleySmooth.Horn
