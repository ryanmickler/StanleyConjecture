import StanleyConj.MacdonaldFlowGeneratorBalance

/-!
# The ambient weights bound the degree-one multiplicities

This module proves `MacdonaldFlow.Cone.Generators.ambient_bound`. For a
triple T = (μ, ν; λ) with μ and ν nonempty, ν ⊆ λ, |μ| + |ν| = |λ| and the
monomial point on the union, it proves:

* the multiset difference 𝒲 := (V_T + D_s + βD) − qD − M, with truncated
  subtraction (`ambientWeights μ ν lam`), satisfies the character equation
  of 𝒱_s,

    𝒲 + M + qD = V_T + D_s + βD,

  so both subtractions are exact;
* every plane weight d occurs in 𝒲 at least as often as in the degree-one
  generators of the union tangent cone.

Here V_T is the tangent character of the three Hilbert schemes at the
monomial ideals, D_s the multiset of direct slots with s := μ′₂, D the
character of End_ℂ(W) for the skew module W := I_ν/I_λ, uD, qD and βD its
twists by u, q and β (β := qu, u := t⁻¹), M the mixed hook character, C
the character of the degree-one generators of the union tangent cone, T_μ
the tangent character of the Hilbert scheme at I_μ and L the character of
the free coordinates (`smoothChar`). Both
statements follow from one inequality of multiplicities
(`weightMultiplicity_add_le`), obtained by adding the framed bound
C + D ≤ T_μ + uD + D_s + L (`framed_bound`) to the multiset identity
V_T + D_s + βD + D = T_μ + uD + D_s + L + M + qD (`balance`) and cancelling.
This is item 4 of the section "Constructing the presentation" of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`. The bound
supplies the hypothesis of `presentation_of_bound` in
`MacdonaldFlowPresentation`.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, (6);
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", items 4 and 5.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window

variable {μ ν lam : YoungDiagram}

/-- The multiplicity of d in the multiset of the weights w_i is the number of
coordinates of weight d. -/
theorem count_weights {ι : Type} [Fintype ι] (w : ι → Weight) (d : Weight) :
    (weights w).count d = Fintype.card (Slot w d) := by
  unfold Slot
  rw [weights, Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val]
  simp_rw [@eq_comm _ d]

/-- The weight-d part of the tangent space of Haiman's chart of μ at the origin
(`chartPiece μ d`) has dimension equal to the multiplicity of d in the
tangent weights of the Hilbert scheme at I_μ, the two hook weights of each
cell of μ. The proof compares the coefficients of d in the two expressions
of the tangent character. -/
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

/-- Assume μ and ν are nonempty, ν ⊆ λ, |μ| + |ν| = |λ| and the monomial point
of (μ, ν; λ) lies on the union. Then for every plane weight d, the
degree-one multiplicity of d in the union tangent cone plus the
multiplicities of d in M and in qD is at most the multiplicity of d in
V_T + D_s + βD, with s = μ′₂. The proof applies `framed_bound` (to the
swapped point, by `on_union_swap`), takes the coefficient of d in
`balance` and cancels the frame terms. No character is specialized and
no Euler factor is inverted. -/
theorem weightMultiplicity_add_le (h0 : (0,0) ∈ μ.cells) (hν : (0,0) ∈ ν.cells)
    (hn : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam)
    (d : Weight) :
    weightMultiplicity (wT μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) d +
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

/-- Assume μ and ν are nonempty, ν ⊆ λ, |μ| + |ν| = |λ| and the monomial point
lies on the union. Then, with s = μ′₂:

* the multiset difference 𝒲 := (V_T + D_s + βD) − qD − M
  (`ambientWeights μ ν lam`) satisfies 𝒲 + M + qD = V_T + D_s + βD as
  multisets, so its truncated subtractions are exact and every enumeration
  of 𝒲 satisfies the character equation (`HasAmbientWeights`);
* for every plane weight d, the degree-one multiplicity of d in the union
  tangent cone is at most the multiplicity of d in 𝒲.

The second statement is the hypothesis of `presentation_of_bound`. Both
follow from `weightMultiplicity_add_le`. -/
theorem ambient_bound (h0 : (0,0) ∈ μ.cells) (hν : (0,0) ∈ ν.cells)
    (hn : ν ≤ lam) (hs : μ.size + ν.size = lam.size) (hu : OnUnion μ ν lam) :
    ambientWeights μ ν lam + mixedWeights ν lam + endWeights ν lam (wt2 1 0) =
      vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1) ∧
    ∀ d, weightMultiplicity (wT μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) d ≤
      (ambientWeights μ ν lam).count d := by
  constructor
  · ext d
    have hb := weightMultiplicity_add_le h0 hν hn hs hu d
    simp only [ambientWeights, Multiset.count_add, Multiset.count_sub] at hb ⊢
    omega
  · intro d
    have hb := weightMultiplicity_add_le h0 hν hn hs hu d
    simp only [ambientWeights, Multiset.count_sub]
    omega

end MacdonaldFlow.Cone.Generators
