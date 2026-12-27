import StanleyConj.HookRibbonLineVariation
import StanleyConj.HookRibbonDistanceBalance

/-!
# Support of the physical matrix at the signed matching

The first local colour contributes the lower triangle of the
physical matrix `A`. The second line contributes the strict upper
triangle through its other colour. Reading both lines gives exactly
the support needed for `balance_of_distance_specialization`.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Geo Finset MvPolynomial

variable {p a b : ℕ} {S : Finset (LSite p)} {pos : Bool}

/-- Two local matching arrays with nonzero coefficients give the
union of the two physical arrow lists as the support of `A`. -/
theorem matching_support {T : Finset (LSite p)} {w : NCoord p → ℂ}
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hu : ∀ s t, lineVariation true w s t = if (s,t) ∈ label S then α else 0)
    (hl : ∀ s t, lineVariation false w s t = if (s,t) ∈ label T then β else 0)
    (c r : Fin p) : w (.A r c) ≠ 0 ↔ (c,r) ∈ upperA S ∪ lowerA T := by
  have ⟨h₁,h₂⟩ := matching_triangles S T c r
  rw [mem_union]
  by_cases hc : c ≤ r
  · have hn : (c,r) ∉ lowerA T := fun e => hc.not_gt (h₂ e)
    have he := hu (vertexPos false c) (vertexPos (!false) r)
    rw [lineVariation_apply true false] at he
    simp only [Bool.toNat_false, add_zero, ite_eq_left (Fin.le_def.mp hc)] at he
    change w (.A r c) = if (2*c.val,2*r.val+1) ∈ label S then α else 0 at he
    rw [he]
    simp [hn,upperA,hα]
  · have hn : (c,r) ∉ upperA S := fun e => hc (h₁ e)
    have he := hl (vertexPos true c.rev) (vertexPos (!true) r.rev)
    rw [lineVariation_apply] at he
    have hrev : c.rev.val + true.toNat ≤ r.rev.val := Fin.lt_def.mp
      (Fin.rev_lt_rev.mpr (lt_of_not_ge hc))
    rw [ite_eq_left hrev] at he
    simp only [lineEntry, Bool.false_eq_true, ite_true, ite_false, Fin.rev_rev] at he
    change w (.A r c) = if (2*c.rev.val+1,2*r.rev.val) ∈ label T then β else 0 at he
    rw [he]
    simp [hn,lowerA,hβ]

end SymFun.HookRibbon.Circular.Tours
