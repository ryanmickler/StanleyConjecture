import StanleyConj.MacdonaldFlowGeneratorBalance

/-!
# Multiplicity bounds in the prescribed ambient space

Compare the multiplicities in the framed tangent calculation with
the multiset identity of §3, (6), of
`879bab1:notes/macdonald_flow_tangent_cone.md`. The inequality proves
that both subtractions in `ambientWeights` are exact.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window

variable {μ ν lam : YoungDiagram}

/-- Multiplicity of a plane weight in a finite coordinate system. -/
theorem count_weights {ι : Type} [Fintype ι] (w : ι → Weight) (d : Weight) :
    (weights w).count d = Fintype.card (Slot w d) := by
  unfold Slot
  rw [weights, Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val]
  simp_rw [@eq_comm _ d]

/-- The dimension of the weight-d part of the Hilbert tangent chart at μ
equals the multiplicity of d in the two hook weights per cell.
Take the coefficient of d in the equality of tangent characters.
If d is absent from the chart coordinates then the corresponding
weight space is zero. -/
theorem chartPiece_dim (μ : YoungDiagram) (d : Weight) :
    Module.finrank ℂ (chartPiece μ d) = (tangentWts μ).count d := by
  have he := TSProof.sum_map_ex_apply (tangentWts μ) d
  rw [TSProof.tangentWts_char, ← coordChar_tanSpace, coordChar,
    AddMonoidAlgebra.coeff_sum, map_sum] at he
  rw [sum_eq_single d] at he
  · simp [ex] at he
    exact he
  · intro w _ h
    simp [ex, h]
  · intro h
    rw [wtPiece_eq_bot (chartWt μ) h, inf_bot_eq, finrank_bot, Nat.cast_zero, zero_smul]
    rfl

/-- For a monomial point of the union with nonempty inputs, ν ⊆ λ and
matching sizes, the character V_T + Dₛ + βD contains M + qD and the
degree-one generators of the cone with their full multiplicities.
Apply `framed_bound` after exchanging the inputs, read `balance`
in weight d and cancel the common frame contribution. This avoids
specializing the characters or dividing by any Euler factor. -/
theorem number_add_le (h0 : (0,0) ∈ μ.cells) (hν : (0,0) ∈ ν.cells)
    (hn : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam)
    (d : Weight) :
    number (wT μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) d +
      (mixedWeights ν lam).count d + (endWeights ν lam (wt2 1 0)).count d ≤
      (vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1)).count d := by
  obtain ⟨L, _, hL, hb⟩ := framed_bound h0 hν hn hs (on_union_swap hu)
  have hc := congrArg (Multiset.count d) (balance μ ν lam hn (μ.colLen 1) L hL)
  specialize hb d
  rw [chartPiece_dim] at hb
  have hd : (directWeights ν lam (μ.colLen 1)).count d =
      Fintype.card (Slot (directWeight ν lam (s := μ.colLen 1)) d) :=
    count_weights _ _
  simp only [Multiset.count_add, count_weights, hd] at hc ⊢
  omega

/-- At a monomial point of the union, assume nonempty inputs, ν ⊆ λ
and matching sizes. With s = μ′₂, both multiset subtractions in
`ambientWeights` are exact. The resulting multiset contains at least
`number` copies of each plane weight required by the cone ring.

The first assertion identifies the prescribed ambient character.
The second gives enough degree-one classes for `presentation_of_bound`.
They follow from the same coefficient inequality `number_add_le`.
Neither assertion requires a choice of homogeneous generators. -/
theorem ambient_bound (h0 : (0,0) ∈ μ.cells) (hν : (0,0) ∈ ν.cells)
    (hn : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam) :
    ambientWeights μ ν lam + mixedWeights ν lam + endWeights ν lam (wt2 1 0) =
      vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1) ∧
    ∀ d, number (wT μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) d ≤
      (ambientWeights μ ν lam).count d := by
  constructor
  · ext d
    have hb := number_add_le h0 hν hn hs hu d
    simp only [ambientWeights, Multiset.count_add, Multiset.count_sub] at hb ⊢
    omega
  · intro d
    have hb := number_add_le h0 hν hn hs hu d
    simp only [ambientWeights, Multiset.count_sub]
    omega

end MacdonaldFlow.Cone.Generators
