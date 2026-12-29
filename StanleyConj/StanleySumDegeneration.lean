import StanleyConj.LagrangianDarboux
import StanleyConj.StanleySumCor
import StanleyConj.StanleySumJackAtOne
import StanleyConj.UnionJackFromFK

/-!
# The class of the tangent cone as a sum over hook choices

For partitions `μ`, `ν`, `λ` with `|λ| = |μ| + |ν|`, let `TC_T` be the tangent cone of the union
correspondence at the fixed point of `T = (μ, ν; λ)`, and `V_T` the tangent space of the product of
the three Hilbert schemes. For a box `b` with arm `a` and leg `l`, let `U_b = (a + 1) ε₁ - l ε₂` and
`L_b = a ε₁ - (l + 1) ε₂`, and let `σ` be the total degree. We prove
(`stanleyDegeneration_holds`) that there are natural numbers `c_A`, for the sets `A` of boxes of the
three partitions, with

`[TC_T] = [V_T] · Σ_A c_A Π_{b ∈ A} (U_b + σ) Π_{b ∉ A} (-L_b + σ)`.

This is the statement `StanleyDegeneration` of `StanleySumDefs.lean`. The numbers `c_A` are
multiplicities of coordinate Lagrangian subspaces in an iterated degeneration of `TC_T`. For a
torus that preserves the symplectic form, the corresponding statement is Maulik–Okounkov,
arXiv:1211.1287v3, Lemma 3.4.3, and Stroppel–Wehrhan, arXiv:2312.03144v1, Propositions 7.4 and 7.5
with Lemmas 7.6 and 7.7. The torus here multiplies the symplectic form by a character. The proof is
ours and uses no admitted result.

**The proof.** The cone `TC_T` has dimension `2|λ|`, half the dimension of `V_T`, and the symplectic
form of `V_T` vanishes on its components
(`Lagrangian.isNullOn_of_mem_minimalPrimes_tangentConeIdeal`). In Darboux coordinates of the weights
`U_b + σ` and `-L_b + σ` (`Lagrangian.exists_darboux_presentation`), the statement is
`Lagrangian.exists_mdeg_eq_sum`. If the fixed point is not on the union correspondence, then
`[TC_T] = 0`.

**Consequences.** `StanleySumCor.lean` deduces several statements from `StanleyDegeneration` and
`JackAtOne`. Both are now theorems, so these statements hold without hypotheses:

* `jack_stanley_sum_with_sign_rule_exists_holds`: every Jack pairing `⟨J_μ J_ν, J_λ⟩` is a Stanley
  sum with integer coefficients that add up to `c^λ_{μν}`, with signs given by the weights.
* `mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_holds`: the general structure
  conjecture of Mickler, arXiv:2401.01582v3, Conjecture 1.7, without its weight condition.
* `mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes`: the same conjecture with
  its weight condition, for the triples that satisfy `ThreeBoxes`.
* `kappaZeroClass_holds`: the class of `TC_T` on the plane `ε₁ + ε₂ + 2σ = 0`.

They use the Jack formula `unionJack`, which rests on Haiman, arXiv:math/0010246v2, Theorems 1
and 2.
-/

open MvPolynomial Geo

namespace UnionCorr.TangentCoordinates

noncomputable section

variable {μ ν lam : YoungDiagram} (A : TangentCoordinates μ ν lam)

/-- The weights of the chart coordinates that are not weights of the tangent space `V_T` are
nonzero. -/
theorem normalWeights_ne_zero : ∀ v ∈ A.normalWeights, v ≠ 0 := by
  classical
  exact fun v hv => wT'_ne_zero μ ν lam v (Multiset.mem_of_le tsub_le_self hv)

/-- In the chart, `[V_T]` is the product of the linear forms of the weights of the chart
coordinates that are not weights of `V_T`. -/
theorem classTS_eq : classTS μ ν lam = (A.normalWeights.map lin).prod := by
  classical
  change mdegF (kTS μ ν lam) = _
  rw [A.kTS_eq, StairTC.mdegF_altSumM _ A.normalWeights_ne_zero _ StairTC.delta0_support_finite,
    StairTC.mdegF_delta0, mul_one]

/-- In the chart, `[TC_T]` is `[V_T]` times the multidegree of `TC_T` as a subscheme of `V_T`. -/
theorem classTC_eq :
    classTC μ ν lam = classTS μ ν lam * mdeg A.weight A.coneIdeal := by
  classical
  rw [A.classTS_eq]
  change mdegF (kTC μ ν lam) = _ * mdegF (kPoly A.weight A.coneIdeal)
  rw [A.kTC_eq, StairTC.mdegF_altSumM _ A.normalWeights_ne_zero _
    (kPoly_support_finite _ (isPositive_of_deg _ A.degree) _ A.homogeneous)]

/-- The coordinates of `V_T` given by a presentation with the weights `U_b + σ` and
`-L_b + σ`, for the boxes `b` of the three partitions. -/
abbrev ofDarboux {Φ : MvPolynomial (TVar μ ν lam) ℂ →ₐ[ℂ] MvPolynomial
      (StanleySum.Box μ ν lam ⊕ StanleySum.Box μ ν lam) ℂ}
    {Ψ : MvPolynomial (StanleySum.Box μ ν lam ⊕ StanleySum.Box μ ν lam) ℂ →ₐ[ℂ]
      MvPolynomial (TVar μ ν lam) ℂ}
    (h : TSProof.IsPres (wT' μ ν lam) (Lagrangian.darbouxWeight μ ν lam)
      (tangentConeIdeal (chartIdealT μ ν lam)) Φ Ψ) : TangentCoordinates μ ν lam where
  Coord := StanleySum.Box μ ν lam ⊕ StanleySum.Box μ ν lam
  weight := Lagrangian.darbouxWeight μ ν lam
  degree := by
    rintro (b | b)
    · simp [Lagrangian.darbouxWeight, addDeg, StanleySum.boxU, wt2]
    · simp [Lagrangian.darbouxWeight, addDeg, StanleySum.boxL, wt2]
  restrict := Φ
  lift := Ψ
  presentation := h

end

end UnionCorr.TangentCoordinates

namespace UnionCorr.StanleySum

open Lagrangian SymFun StanleyDiagram

noncomputable section

/-- **The class of the tangent cone is a sum over hook choices with natural numbers as
coefficients.** For all partitions with `|λ| = |μ| + |ν|` there are natural numbers `c_A`, for the
sets `A` of boxes of the three partitions, with
`[TC_T] = [V_T] · Σ_A c_A Π_{b ∈ A} (U_b + σ) Π_{b ∉ A} (-L_b + σ)`. This proves
`StanleyDegeneration`. -/
theorem stanleyDegeneration_holds : StanleyDegeneration := by
  classical
  intro μ ν lam hs
  by_cases hon : OnUnion μ ν lam
  · obtain ⟨Φ, Ψ, R, hP, hΦ, hform⟩ := exists_darboux_presentation μ ν lam
    let A : TangentCoordinates μ ν lam := .ofDarboux hP
    have hw : IsPositiveGrading A.weight := isPositive_of_deg _ A.degree
    have hΦs : Function.Surjective
        (Φ : MvPolynomial (TVar μ ν lam) ℂ →+* MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ) :=
      A.restrict_surjective
    have hcomap : A.coneIdeal.comap
        (Φ : MvPolynomial (TVar μ ν lam) ℂ →+* MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ) =
        tangentConeIdeal (unionIdeal μ ν lam) := by
      change ((tangentConeIdeal (unionIdeal μ ν lam)).map A.restrict).comap A.restrict = _
      rw [Ideal.comap_map_of_surjective' _ A.restrict_surjective, sup_eq_left.mpr A.ker_le_cone]
    have hnull : ∀ P ∈ A.coneIdeal.minimalPrimes, IsNullOn darbouxForm P := by
      intro P hPm
      have h1 : P.comap
          (Φ : MvPolynomial (TVar μ ν lam) ℂ →+* MvPolynomial (Box μ ν lam ⊕ Box μ ν lam) ℂ) ∈
          (tangentConeIdeal (unionIdeal μ ν lam)).minimalPrimes := by
        rw [← hcomap, Ideal.comap_minimalPrimes_eq_of_surjective hΦs]
        exact ⟨P, hPm, rfl⟩
      have h2 := (isNullOn_of_mem_minimalPrimes_tangentConeIdeal hs h1).of_comap Φ hΦs R hΦ
      exact (congrArg (IsNullOn · P) (funext fun u => funext fun w => hform u w)).mp h2
    have hdim : krullDim A.coneIdeal = (Fintype.card (Box μ ν lam) : WithBot ℕ∞) := by
      obtain ⟨e, -⟩ := A.cone_equiv
      have h1 : krullDim A.coneIdeal = krullDim (tangentConeIdeal (unionIdeal μ ν lam)) :=
        (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm
      have h2 : Fintype.card (Box μ ν lam) = 2 * lam.size := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe,
          Fintype.card_coe]
        change μ.size + (ν.size + lam.size) = 2 * lam.size
        omega
      rw [h1, JackFromFK.krullDim_tangentCone_unionIdeal μ ν lam hs hon, h2]
    obtain ⟨c, hc⟩ := exists_mdeg_eq_sum (darbouxWeight μ ν lam) hw A.coneIdeal A.homogeneous
      hnull hdim
    refine ⟨c, ?_⟩
    rw [DegenerationClass, A.classTC_eq]
    exact congrArg (classTS μ ν lam * ·) hc
  · refine ⟨0, ?_⟩
    have h0 : classTC μ ν lam = 0 := by
      change mdegF (kPoly (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam))) = 0
      rw [FKProofs.tangentConeIdeal_eq_top_of_not_onUnion hon, Window.kPoly_top]
      exact StairTC.mdegF_eq_zero _ fun k => by simp [mom]
    rw [DegenerationClass, h0]
    simp

/-- **Every Jack pairing is a Stanley sum with the sign rule.** For every Jack family and every
triple with `|λ| = |μ| + |ν|`, `⟨J_μ J_ν, J_λ⟩ = Σ_D c_D [D]` for integers `c_D` that add up to
`c^λ_{μν}`, with `c_D ≥ 0` for `D` of even weight and `c_D ≤ 0` for `D` of odd weight. -/
theorem jack_stanley_sum_with_sign_rule_exists_holds : jack_stanley_sum_with_sign_rule_exists :=
  jack_stanley_sum_with_sign_rule_exists_of_stanley_degeneration_and_jack_at_one
    stanleyDegeneration_holds jackAtOne_holds

/-- **Conjecture 1.7 of Mickler, arXiv:2401.01582v3, without its weight condition.** For every Jack
family and every triple with `|λ| = |μ| + |ν|`, `⟨J_μ J_ν, J_λ⟩ = Σ_D c_D [D]` for integers
`c_D`. The conjecture also asks that `Σ_D c_D wt(D) = 0`, which is not proved here. -/
theorem mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_holds :
    mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight :=
  mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_of_stanley_degeneration_and_jack_at_one
    stanleyDegeneration_holds jackAtOne_holds

/-- **Conjecture 1.7 of Mickler, arXiv:2401.01582v3, at the triples with three small boxes.** Let
`|λ| = |μ| + |ν|`, and suppose that there are boxes with (arm, leg) `(1, 0)`, `(0, 1)` and `(0, 0)`
(`ThreeBoxes`). Then `⟨J_μ J_ν, J_λ⟩ = Σ_D c_D [D]` for integers `c_D` with
`Σ_D c_D wt(D) = 0`. -/
theorem mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes
    (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram)
    (hs : lam.size = μ.size + ν.size) (h3 : ThreeBoxes μ ν lam) :
    ∃ c : StanleyDiagram μ ν lam → ℤ,
      ∑ D, (c D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam ∧
      ∑ D, c D * weight D = 0 :=
  mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes_of_stanley_degeneration_and_jack_at_one
    stanleyDegeneration_holds jackAtOne_holds P hP μ ν lam hs h3

/-- **The class of the tangent cone on the plane `ε₁ + ε₂ + 2σ = 0`.** For every triple with
`|λ| = |μ| + |ν|` it is `(-1)^{|λ|} c^λ_{μν} Π_b ℓ_b` times `[V_T]`, where
`ℓ_b = ((2a + 1) ε₁ - (2l + 1) ε₂) / 2` for a box `b` with arm `a` and leg `l`. -/
theorem kappaZeroClass_holds : KappaZeroClass :=
  kappaZeroClass stanleyDegeneration_holds jackAtOne_holds

end

end UnionCorr.StanleySum
