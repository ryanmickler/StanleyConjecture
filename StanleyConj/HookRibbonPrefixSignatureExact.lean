import StanleyConj.HookRibbonPrefixSignatureCount
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Identifying the relation space from the two filtered bounds

The dimension argument at the end of §3 of `prefix_count.md` at
`6ea539c`. We do not require either ideal to be homogeneous. At each
cutoff the spaces of relations are nested kernels in the same
finite-dimensional vector space of polynomials.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial Module

variable {E K : Type} [Field K] [Finite E]

/-- A filtered quotient has dimension equal to the full filtered
dimension less the kernel of its restricted quotient map. -/
theorem filtered_rank_nullity (V : Submodule K (MvPolynomial E K)) (N : ℕ) :
    filteredHilbert V N +
      finrank K (LinearMap.ker (V.mkQ.comp (restrictTotalDegree E K N).subtype)) =
        finrank K (restrictTotalDegree E K N) := by
  let T := restrictTotalDegree E K N
  have e := (V.mkQ.comp T.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype] at e
  exact e

/-- Nested relation spaces satisfying the opposite filtered dimension
inequality at all cutoffs are equal. -/
theorem eq_of_filtered {V W : Submodule K (MvPolynomial E K)} (h : V ≤ W)
    (dim : ∀ N, filteredHilbert V N ≤ filteredHilbert W N) : V = W := by
  apply le_antisymm h
  intro f hf
  let N := f.totalDegree
  let T := restrictTotalDegree E K N
  let v := V.mkQ.comp T.subtype
  let w := W.mkQ.comp T.subtype
  have sub : LinearMap.ker v ≤ LinearMap.ker w := by
    intro p hp
    exact (Submodule.Quotient.mk_eq_zero W).mpr
      (h ((Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hp)))
  have bound : finrank K (LinearMap.ker w) ≤ finrank K (LinearMap.ker v) := by
    have a : filteredHilbert V N + finrank K (LinearMap.ker v) = finrank K T :=
      filtered_rank_nullity V N
    have b : filteredHilbert W N + finrank K (LinearMap.ker w) = finrank K T :=
      filtered_rank_nullity W N
    have := dim N
    omega
  let p : T := ⟨f,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  have e := Submodule.eq_of_le_of_finrank_le sub bound
  have hp : p ∈ LinearMap.ker w := (Submodule.Quotient.mk_eq_zero W).mpr hf
  rw [← e] at hp
  exact (Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hp)

end SymFun.HookRibbon.Circular.PrefixSignature
