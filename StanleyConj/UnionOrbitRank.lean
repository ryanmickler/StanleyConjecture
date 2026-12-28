import StanleyConj.GeoOrbitRank
import StanleyConj.NatPoly
import StanleyConj.StanleySumJackAtOne
import StanleyConj.TangentSpaceProof
import StanleyConj.UnionJackTheorem

/-!
# The rank criterion for Jack pairings

Source for the criterion and proof: `notes/geometric_symmetries/orbit_rank.md`, §1 (12 December
2026, commit `3dbab7d`). We apply the library's signed class expansion to the
cone. The geometric input for a given triple is the comparison of the cone class
with the chart tangent-cone class after restoring the exterior factor. This
comparison is an explicit hypothesis, as are the signed coordinate weights.

The normalization is that of *The Littlewood–Richardson coefficient of a triple
as a local invariant of the union correspondence on Hilbert schemes of points*
(merged note of 6–7 December 2026 with Appendix F of 9 December), equation (1.2),
p. 2 and Corollary 2.3, p. 4 (`UnionCorr.unionJack`). We give two ways to fix
the sign. One uses parity and the other follows the proof of Corollary 10.2,
p. 21, by evaluation at one. The latter uses `UnionCorr.StanleySum.jackAtOne_holds`
and assumes nonnegativity of the Schur coefficient.
-/

open SymFun Geo

noncomputable section

/-- A finite sum of polynomials in `α` with natural coefficients has natural
coefficients. -/
theorem SymFun.NatPoly.sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc ℚ)
    (h : ∀ i ∈ s, NatPoly (f i)) : NatPoly (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using NatPoly.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If `(-1)^k x` has natural coefficients and the value of `x` at one is
nonnegative, then `x` has natural coefficients. A negative sign forces `x = 0`. -/
theorem SymFun.NatPoly.of_sign_mul {x : RatFunc ℚ} {k : ℕ}
    (h : NatPoly ((-1) ^ k * x))
    (h1 : ∀ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p = x → 0 ≤ p.eval 1) :
    NatPoly x := by
  rcases neg_one_pow_eq_or (RatFunc ℚ) k with he | he
  · simpa only [he, one_mul] using h
  rw [he, neg_one_mul] at h
  obtain ⟨f, hf⟩ := h
  let q := f.map (algebraMap ℕ ℚ)
  have hq : algebraMap (Polynomial ℚ) (RatFunc ℚ) q = -x := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_map_algebraMap]
    exact hf
  have hle := h1 (-q) (by rw [map_neg, hq, neg_neg])
  rw [Polynomial.eval_neg, neg_nonneg] at hle
  have hzero : q = 0 := by
    by_contra hn
    apply (not_lt_of_ge hle)
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_pos (fun i hi => ?_) (Polynomial.support_nonempty.mpr hn)
    have hne := Polynomial.mem_support_iff.mp hi
    have hnonneg : 0 ≤ q.coeff i := by simp [q, Polynomial.coeff_map]
    simpa using lt_of_le_of_ne hnonneg (Ne.symm hne)
  rw [hzero, map_zero, eq_neg_iff_add_eq_zero, zero_add] at hq
  exact hq ▸ NatPoly.zero

variable {σ G H : Type*} [Fintype σ] [DecidableEq σ] [Finite G]
    {I : Ideal (MvPolynomial σ ℂ)} {pos : σ → Bool} {m : ℕ}
    {w : σ → H →₀ ℤ} {u : σ → G →₀ ℤ} {χ : (H →₀ ℤ) →+ ℤ}

/-- Under the rank criterion, specializing positive weights and negated negative
weights to polynomials with natural coefficients does the same for the signed
multidegree. The sign uses the actual dimension of the negative slice. -/
theorem Geo.natPoly_mdeg_of_orbitRank (hw : IsPositiveGrading w)
    (hχ : IsChamber w pos χ) (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m)
    (φ : MvPolynomial H ℚ →ₐ[ℚ] RatFunc ℚ)
    (hpos : ∀ i, pos i = true → NatPoly (φ (lin (w i))))
    (hneg : ∀ i, pos i = false → NatPoly (φ (lin (-w i)))) :
    ∃ dm : ℕ, krullDim (idealMinus pos I) = dm ∧
      NatPoly ((-1) ^ ((Finset.univ.filter fun i => pos i = false).card - dm) *
        φ (mdeg w I)) := by
  obtain ⟨_, dm, _, hdm, _, c, hc, heq⟩ :=
    degeneration_nonneg_of_orbitRank hw hχ hI hp hu hm hr
  refine ⟨dm, hdm, ?_⟩
  have h := congrArg φ heq
  simp only [map_sum, map_mul, map_prod, Algebra.smul_def, map_pow, map_neg,
    map_one, map_natCast] at h
  rw [h]
  refine NatPoly.sum _ _ fun p _ => ?_
  by_cases hz : c p = 0
  · simpa [hz] using NatPoly.zero
  have hs := hc p hz
  exact (NatPoly.natCast _).mul ((NatPoly.prod _ _ fun i hi => hpos i (hs.1 i hi)).mul
    (NatPoly.prod _ _ fun i hi => hneg i (hs.2.1 i hi)))

namespace UnionCorr

variable {μ ν lam : YoungDiagram} {P : YoungDiagram → SymFun (RatFunc ℚ)}
    {φ : MvPolynomial H ℚ →ₐ[ℚ] RatFunc ℚ} {exterior : RatFunc ℚ} {fL : ℕ}

/-- The input for using a cone model of a triple. The map `φ` specializes the
weights to Jack weights. The exterior factor is written with the signs of its
`fL` negative hooks removed. The class comparison includes the chart tangent
space factor and makes no assertion about the coefficients of the cone class. -/
structure JackConeModel (μ ν lam : YoungDiagram) (w : σ → H →₀ ℤ) (pos : σ → Bool)
    (I : Ideal (MvPolynomial σ ℂ)) (φ : MvPolynomial H ℚ →ₐ[ℚ] RatFunc ℚ)
    (exterior : RatFunc ℚ) (fL : ℕ) : Prop where
  /-- The fixed factors, with their signs removed, have natural coefficients. -/
  fixed : NatPoly exterior
  /-- Positive coordinates specialize to polynomials such as upper hooks. -/
  positive : ∀ i, pos i = true → NatPoly (φ (lin (w i)))
  /-- Negative coordinates specialize to negatives of polynomials such as lower hooks. -/
  negative : ∀ i, pos i = false → NatPoly (φ (lin (-w i)))
  /-- Restoring the exterior and chart factors gives the class at the triple. -/
  class_eq : evalJack (classTC μ ν lam) =
    evalJack (classTS μ ν lam) * ((-1) ^ fL * exterior * φ (mdeg w I))

/-- The rank criterion gives the norm-cleared pairing up to the explicit sign
from the Jack normalization, the exterior factor and the negative slice. -/
theorem JackConeModel.signed_jackPair_of_orbitRank
    (model : JackConeModel μ ν lam w pos I φ exterior fL)
    (hP : IsJackP jackAlpha P) (hs : lam.size = μ.size + ν.size)
    (hw : IsPositiveGrading w) (hχ : IsChamber w pos χ)
    (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m) :
    ∃ dm : ℕ, krullDim (idealMinus pos I) = dm ∧
      NatPoly ((-1) ^ (lam.size + fL + ((Finset.univ.filter fun i => pos i = false).card - dm)) *
        jackPair jackAlpha P μ ν lam) := by
  obtain ⟨dm, hdm, hnat⟩ :=
    natPoly_mdeg_of_orbitRank hw hχ hI hp hu hm hr φ model.positive model.negative
  refine ⟨dm, hdm, ?_⟩
  have he := model.class_eq
  rw [unionJack P hP μ ν lam hs, mul_comm _ (evalJack _)] at he
  have hj := mul_left_cancel₀ (tangentSpaceNonzero μ ν lam hs) he
  have hsq : (-1 : RatFunc ℚ) ^ fL * (-1) ^ fL = 1 := by
    rw [← mul_pow]
    simp
  rw [Nat.add_assoc lam.size fL, pow_add, mul_comm ((-1 : RatFunc ℚ) ^ lam.size),
    mul_assoc, hj, pow_add]
  convert model.fixed.mul hnat using 1
  linear_combination exterior * φ (mdeg w I) *
    (-1 : RatFunc ℚ) ^ ((Finset.univ.filter fun i => pos i = false).card - dm) * hsq

/-- **Stanley nonnegativity from orbit ranks and parity.** For a size-matched
triple with the indicated class comparison, if the total number of negative
factors agrees in parity with the output size, the pairing belongs to `ℕ[α]`.
The negative slice dimension is computed as the ambient rank minus the
positive slice rank. This version needs no specialization theorem at one. -/
theorem JackConeModel.jackPair_natPoly_of_orbitRank_of_even
    (model : JackConeModel μ ν lam w pos I φ exterior fL)
    (hP : IsJackP jackAlpha P) (hs : lam.size = μ.size + ν.size)
    (hw : IsPositiveGrading w) (hχ : IsChamber w pos χ)
    (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m)
    (he : Even (lam.size + fL + ((Finset.univ.filter fun i => pos i = false).card -
      (maxOrbitRank u I - maxOrbitRank (fun i : PlusC pos => u i) (idealPlus pos I))))) :
    NatPoly (jackPair jackAlpha P μ ν lam) := by
  obtain ⟨d, hd', h⟩ := model.signed_jackPair_of_orbitRank hP hs hw hχ hI hp hu hm hr
  obtain ⟨_, dm, _, hd, _, _, hdm⟩ := slice_dimensions_of_orbitRank hw hχ hI hp hu hm hr
  have heq : d = dm := by exact_mod_cast hd'.symm.trans hd
  rw [← hdm, Nat.add_sub_cancel] at he
  subst d
  simpa only [he.neg_one_pow, one_mul] using h

/-- **Stanley nonnegativity from orbit ranks.** For a size-matched triple with a
cone model, the rank inequality suffices given nonnegativity
of the Littlewood–Richardson coefficient. This is the sign argument
of the merged union note, Corollary 10.2, applied to the signed multidegree. -/
theorem JackConeModel.jackPair_natPoly_of_orbitRank
    (model : JackConeModel μ ν lam w pos I φ exterior fL)
    (hP : IsJackP jackAlpha P) (hs : lam.size = μ.size + ν.size)
    (hw : IsPositiveGrading w) (hχ : IsChamber w pos χ)
    (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m) (hlr : 0 ≤ lrCoeff μ ν lam) :
    NatPoly (jackPair jackAlpha P μ ν lam) := by
  obtain ⟨_, _, h⟩ := model.signed_jackPair_of_orbitRank hP hs hw hχ hI hp hu hm hr
  refine NatPoly.of_sign_mul h fun p hmap => ?_
  rw [StanleySum.jackAtOne_holds P hP μ ν lam p hmap]
  exact mul_nonneg hlr (mul_nonneg
    (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity))
    (Finset.prod_nonneg fun _ _ => by positivity))

end UnionCorr
end
