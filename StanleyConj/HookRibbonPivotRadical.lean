import StanleyConj.HookRibbonPivotEquations
import StanleyConj.HookRibbonPivotRank
import StanleyConj.HookRibbonPivotTorsion
import StanleyConj.HookRibbonFibreOrder

/-!
# The reduced hook fibre and regularity from reducedness

For every `p = a+b+1` the reduced fibre of the two pivots is the
rank-bounded circular complex. The polynomial paths give one inclusion.
The two compositions and the complementary minor identities give the
reverse inclusion on closed points. The Nullstellensatz then identifies
the radical of the contracted ideal. This proves the reduced statement
in `bdd_hook_germ.md` at `52e4bc7`, Theorem 1 and §§3–4.

The results here take reducedness of the scheme fibre as a hypothesis.
It suffices for both the scheme identity and regularity of the second
pivot. The latter uses polynomial paths with unequal orders of the two
pivots and the ascending chain condition on ideals. A later module,
`HookRibbonPrefixSignatureTransfer`, proves the scheme identity in all
ranks (`Circular.pivotFibre_holds`), so the hypothesis is satisfied.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo MvPolynomial Pivot

variable {a b : ℕ}

/-- The equations in the scheme fibre give both rank bounds, so no
other closed points occur in the fibre. -/
theorem pivotFibre_zeroLocus (a b : ℕ) :
    zeroLocus ℂ (fibreIdeal a b) = Zset a b := by
  apply le_antisymm _ (Fibre.Zset_le_zeroLocus a b)
  intro x hx
  rw [mem_zeroLocus_iff] at hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    rw [← (eval_products x i j).1]
    exact hx _ (products_mem i j).1
  · ext i j
    rw [← (eval_products x i j).2]
    exact hx _ (products_mem i j).2
  · apply Nat.le_of_lt_succ
    apply rank_lt_of_minors
    intro r s hr hs
    rw [← eval_first]
    exact hx _ (first_minor_mem r s hr hs)
  · apply Nat.le_of_lt_succ
    apply rank_lt_of_minors
    intro r s hr hs
    rw [← eval_second]
    exact hx _ (second_minor_mem r s hr hs)

/-- **Reduced fibre of the two pivots.** The radical is the vanishing
ideal of the rank-bounded circular complex in every rank. -/
theorem pivotFibre_radical (a b : ℕ) :
    (fibreIdeal a b).radical = Zideal a b := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), pivotFibre_zeroLocus]
  rfl

/-- The scheme fibre statement is equivalent to reducedness of the
contracted ideal. -/
theorem pivotFibre_iff_isRadical :
    PivotFibre a b ↔ (fibreIdeal a b).IsRadical := by
  rw [← Ideal.radical_eq_iff, pivotFibre_radical, eq_comm]
  rfl

/-- The scheme fibre identity implies regularity of the second pivot.
Every class annihilated by a power of the pivot is divisible by the
pivot, and the ascending chain condition then forces it to vanish. -/
theorem vRegular_of_pivotFibre (h : PivotFibre a b) : VRegular a b :=
  vRegular_of_torsion_in_fibre (mem_sectionU_sup_of_Bp_pow_mul_mem h)

/-- Reducedness of the two-pivot fibre suffices for the equality of
the matrix germ and circular K-polynomials, in the full matrix grading. -/
theorem yzClassEq_of_fibre_isRadical (h : (fibreIdeal a b).IsRadical) :
    YZClassEq a b := by
  have hp := pivotFibre_iff_isRadical.mpr h
  exact yzClassEq_of_pivots (vRegular_of_pivotFibre hp) hp

end SymFun.HookRibbon
