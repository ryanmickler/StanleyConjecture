import StanleyConj.GenKTTEmpty
import StanleyConj.GenKTTReduction

/-!
# Geometric KTT for all essential splits, from two geometric inputs

This module assembles the proof in `horn_separation.md`, Sections 2–6 and
`gktt_weights.md`, Section 1. It deduces `GeometricKTT` and `KTTStatement`
from the propositions `FlagAllocation` and `AmbientSeparation` of
`GenKTTReduction`, which are explicit hypotheses of the theorems below. If one
factor of the splitting is empty, simultaneous coordinates are constructed
directly and the two inputs are not used.

Both inputs are proved in later modules. The theorems without these hypotheses
are `geometricKTT_holds` in `GenKTTAmbientTheorem` and `kttStatement_holds` in
`GenKTTTheorem`.
-/

noncomputable section
namespace UnionCorr.KTT

open YoungDiagram StanleySmooth

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- A size-matched triple with zero output has three empty diagrams. -/
theorem Triple.eq_empty_of_output {T : Triple}
    (hs : T.2.2.size = T.1.size + T.2.1.size) (hz : T.2.2.size = 0) : T = (⊥,⊥,⊥) := by
  have h (ρ : YoungDiagram) (hρ : ρ.size = 0) : ρ = ⊥ :=
    by_contra fun hne => (Horn.size_pos_of_ne_bot hne).ne' hρ
  exact Prod.ext (h T.1 (by omega)) (Prod.ext (h T.2.1 (by omega)) (h T.2.2 hz))

/-- A partition is determined by all its column heights. -/
private theorem diagram_ext {ρ σ : YoungDiagram} (h : ∀ j, ρ.colLen j = σ.colLen j) :
    ρ = σ := by
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  simp only [mem_cells, mem_iff_lt_colLen, h]

/-- If T is the row union of A and B and one of these is the empty triple, then
T, A and B have simultaneous coordinates. There is no support or size
hypothesis. -/
theorem RowUnion.empty_factor {T A B : Triple} (h : RowUnion T [A,B])
    (hz : A = (⊥,⊥,⊥) ∨ B = (⊥,⊥,⊥)) : Nonempty (SplitCoordinates T A B) := by
  have hz' (j : ℕ) : (⊥ : YoungDiagram).colLen j = 0 :=
    Nat.eq_zero_of_not_pos fun hp => by
      have : (0,j) ∈ (⊥ : YoungDiagram) := mem_iff_lt_colLen.mpr hp
      simp at this
  rcases h with ⟨hm, hn, hl⟩
  rcases hz with rfl | rfl
  · simp [hz'] at hm hn hl
    have he : T = B := Prod.ext (diagram_ext hm) (Prod.ext (diagram_ext hn) (diagram_ext hl))
    subst B
    exact splitCoordinates_empty_left T
  · simp [hz'] at hm hn hl
    have he : T = A := Prod.ext (diagram_ext hm) (Prod.ext (diagram_ext hn) (diagram_ext hl))
    subst A
    exact splitCoordinates_empty_right T

/-- **Empty side of a row splitting.** Take a row splitting of a size-matched
triple for which the selected or the remaining output rows are all empty. Then
the triple and its two factors have simultaneous coordinates. The triple need
not lie on the union, and the index coefficient is arbitrary. -/
theorem splitCoordinates_of_empty (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K)
    (hz : (subRows lam K).size = 0 ∨ (subRowsCompl lam K).size = 0) :
    Nonempty (SplitCoordinates (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)) := by
  apply (rowUnion_factors μ ν lam I J K).empty_factor
  exact hz.imp (Triple.eq_empty_of_output hspl)
    (Triple.eq_empty_of_output (complement_size hs hspl))

/-- **Positive Horn indices with ordinary factorization.** Assume
`FlagAllocation` and `AmbientSeparation`. A supported triple and the two factors
of a tight Horn splitting have simultaneous coordinates if the index
coefficient is positive and the multiplicity of the triple is the product of
those of the factors. For an index coefficient greater than one this product
formula is a hypothesis, since the theorem of King, Tollu and Toumazet does not
apply. This is the extension of Statement 1.2 in Section 1 of the separation
note. -/
theorem splitCoordinates_of_positive_horn
    (flags : FlagAllocation) (separate : AmbientSeparation)
    (hs : lam.size = μ.size + ν.size) (hspl : IsSplitting μ ν lam I J K)
    (hH : IsPositiveHorn I J K) (hon : OnUnion μ ν lam)
    (hm : lrCoeff μ ν lam = (fac1 μ ν lam I J K).multiplicity *
      (fac2 μ ν lam I J K).multiplicity) :
    Nonempty (SplitCoordinates (μ,ν,lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K)) := by
  by_cases hz : (subRows lam K).size = 0 ∨ (subRowsCompl lam K).size = 0
  · exact splitCoordinates_of_empty hs hspl hz
  have hp : 0 < lam.size := by
    rw [← size_subRows_add lam K]
    omega
  have ht := Horn.positive_of_onUnion hs hon
  obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp (hm ▸ ht.ne' :
    (fac1 μ ν lam I J K).multiplicity * (fac2 μ ν lam I J K).multiplicity ≠ 0)
  have hc := complement_size hs hspl
  exact separate _ _ _ (rowUnion_factors _ _ _ _ _ _) ht
    (Horn.positive_of_onUnion hspl (onUnion_of_lrCoeff hspl ha))
    (Horn.positive_of_onUnion hc (onUnion_of_lrCoeff hc hb))
    (tangentDim_split_of_factorization flags hp hs hspl hH hon hm)

/-- **Geometric KTT reduction.** `FlagAllocation` and `AmbientSeparation`
together imply `GeometricKTT`, the statement in ambient coordinates for every
essential Horn splitting of a supported triple. The numerical factorization is
the theorem of King, Tollu and Toumazet. -/
theorem geometricKTT_of_separation (flags : FlagAllocation)
    (separate : AmbientSeparation) : GeometricKTT := by
  intro μ ν lam I J K hs hspl hH hon
  exact splitCoordinates_of_positive_horn flags separate hs hspl hH.positive hon
    (lrCoeff_factorization_of_isEssentialHorn hs hspl hH)

/-- `FlagAllocation` and `AmbientSeparation` together imply `KTTStatement`,
which includes the equivalence of supports and the twisted stable isomorphism
of Statement 1.2. -/
theorem kttStatement_of_separation (flags : FlagAllocation)
    (separate : AmbientSeparation) : KTTStatement :=
  (geometricKTT_of_separation flags separate).kttStatement

end UnionCorr.KTT
