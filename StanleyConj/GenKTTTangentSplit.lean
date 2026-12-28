import StanleyConj.GenKTTFlagAllocation
import StanleyConj.GenKTTHornIndex
import StanleyConj.GenKTTJetTransport

/-!
# Tangent dimension and formal transport for a prescribed tight Horn split

This module completes the argument of `notes/geometric_ktt/horn_separation.md`, §§4–5, and applies
it to essential Horn triples.

* `flagAllocation_holds` proves `FlagAllocation` for every positive Horn index.
* `tangentDim_split_of_essential` proves equality of tangent dimensions in (3).
* `jetTransport_of_essential` is the formal version of the path criterion in §2. It identifies the
  finite order neighborhoods of the union at the origin and at the disjoint point, compatibly with
  horizontal scaling.

The last two theorems derive `GeometricKTT` and `KTTStatement` from `AmbientSeparation`, which
gives simultaneous product coordinates on the Hilbert tangent spaces. `GenKTTAmbientTheorem`
proves `AmbientSeparation`.
-/

noncomputable section
namespace UnionCorr.KTT
open Finset StanleySmooth StanleySmooth.Horn

/-- For a set `I` of `a` labels less than `b + a`, the other `b` labels are the Schubert positions
of the transposed Horn partition of `I`. On the output side the reversal of the flag is part of
the statement of `fulton_9908012v3_eq_23_schubert_incidence`. -/
theorem schubertPositions_complement {a b : ℕ} (I : Finset ℕ)
    (hc : I.card = a) (hi : I ⊆ range (b+a)) :
    SchubertPositions a b (range (b+a) \ I) (hornPart I).transpose := by
  obtain ⟨hl,hw,hp⟩ := hornPart_transpose_positions hi hc.symm rfl
  exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hi, card_range, hc, Nat.add_sub_cancel],
    ⟨hl,hw⟩,hp⟩

/-- **Flag allocation for every supported tight Horn split.** The index coefficient is positive
and may be greater than one. `FlagAllocation` assumes that the parent and both factors are
supported. The incidence planes come from the cited theorem of Fulton in `GenKTTSchubert`, and the
dimensions of the determinant spaces from the cited theorems of Belkale. The restriction maps and
the allocation are constructed from these inputs. -/
theorem flagAllocation_holds : FlagAllocation :=
  flagAllocation_of_positions schubertPositions_complement

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- **Tangent dimension additivity.** Let the monomial point of `T` lie on the union
correspondence, and let an essential Horn inequality be an equality. Then the tangent dimension of
`T` is the sum of those of its two factors, which is equality in (3). Empty diagrams are allowed.
The proof uses the factorization of the LR coefficient of King, Tollu and Toumazet in the common
summand argument. -/
theorem tangentDim_split_of_essential (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K)
    (hon : OnUnion μ ν lam) :
    Triple.tangentDim (μ,ν,lam) = (fac1 μ ν lam I J K).tangentDim +
      (fac2 μ ν lam I J K).tangentDim := by
  by_cases hp : 0 < lam.size
  · exact tangentDim_split_of_factorization flagAllocation_holds hp hs hspl hH.positive hon
      (lrCoeff_factorization_of_isEssentialHorn hs hspl hH)
  have he := Triple.eq_empty_of_output (T := (μ,ν,lam)) hs (Nat.eq_zero_of_not_pos hp)
  have hc : lrCoeff μ ν lam = 1 := by
    change Triple.multiplicity (μ,ν,lam) = 1
    rw [he]
    simp [Triple.multiplicity, SchurFacts.lrCoeff_bot_left]
  exact tangentDim_split_of_one hc hspl hH

/-- A triple with positive Schur coefficient satisfies the two geometric hypotheses of the
collision argument: its sizes match and its monomial point lies on the union correspondence. -/
theorem Triple.onUnionOfSize_of_positive {T : Triple} (hc : 0 < T.multiplicity) :
    T.onUnionOfSize := by
  have hs := (lrCoeff_ne_zero_size hc.ne').symm
  exact ⟨hs,onUnion_of_lrCoeff hs hc.ne'⟩

/-- For an essential Horn equality at a point of the union correspondence, both factors have
matching sizes and their monomial points lie on their union correspondences. The proof uses the
factorization of the LR coefficient and no tangent dimensions. -/
theorem children_onUnionOfSize (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K)
    (hon : OnUnion μ ν lam) :
    (fac1 μ ν lam I J K).onUnionOfSize ∧ (fac2 μ ν lam I J K).onUnionOfSize := by
  have h := (Horn.positive_of_onUnion hs hon).ne'
  rw [lrCoeff_factorization_of_isEssentialHorn hs hspl hH] at h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  have hc := complement_size hs hspl
  exact ⟨⟨hspl,onUnion_of_lrCoeff hspl ha⟩,hc,onUnion_of_lrCoeff hc hb⟩

/-- **Prescribed formal separation.** Let an essential Horn inequality be an equality at a point
of the union correspondence. There is a horizontally fixed point `z` at which the first factor is
translated by one unit in the vertical direction and the second stays at the origin. The
neighborhoods of the union at the origin and at `z` are isomorphic to every finite order,
compatibly with truncation and with horizontal scaling. -/
theorem jetTransport_of_essential (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K)
    (hon : OnUnion μ ν lam) :
    ∃ z : Triple.V (μ,ν,lam) → ℂ, XFixedTriple z ∧
      JoinPoint (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)
        (fac1 μ ν lam I J K).displaced 0 z ∧ Nonempty (JetTransport (μ,ν,lam) 0 z) := by
  obtain ⟨ha,hb⟩ := children_onUnionOfSize hs hspl hH hon
  exact (rowUnion_factors _ _ _ _ _ _).jetTransport ha hb
    (tangentDim_split_of_essential hs hspl hH hon)

/-- `GeometricKTT` follows from `AmbientSeparation`, the passage from equality in (3) to
simultaneous product coordinates on the ambient tangent spaces. `ambientSeparation_holds` in
`GenKTTAmbientTheorem` proves this hypothesis. -/
theorem geometricKTT_of_ambient (h : AmbientSeparation) : GeometricKTT :=
  geometricKTT_of_separation flagAllocation_holds h

/-- Statement 1.2 follows from `AmbientSeparation`. The proof without this hypothesis is
`kttStatement_holds` in `GenKTTTheorem`. -/
theorem kttStatement_of_ambient (h : AmbientSeparation) : KTTStatement :=
  (geometricKTT_of_ambient h).kttStatement

end UnionCorr.KTT
