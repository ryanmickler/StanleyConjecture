import StanleyConj.HookRibbonScaledLowest

/-!
# The restriction faces at the origin

Equations (6) and (8) of `notes/hook_family/scaled_dilation.md`. For the
interval `[R,F]` the difference of the two intercepts counts the sites in
`R` and the inverse sites outside `F`. In particular, each of the
intervals contributing at the origin has exactly `(a+1)b` required sites.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset Characters Circular Shelling

variable {p a b : ℕ}

/-- Each complete step along the ordered nodes adds one power of each
plane variable. -/
theorem step_balance (i j : ℕ) (hj : j < p) :
    (∑ k ∈ Ico i j, ((step (p := p) k .q : ℕ) : ℤ)) =
    ∑ k ∈ Ico i j, ((step (p := p) k .t : ℕ) : ℤ) := by
  refine sum_congr rfl fun k hk => ?_
  have h := (mem_Ico.mp hk).2
  simp [step, spanAt, gapAt, show k < p by omega, show k+1 < p by omega]

/-- Every signed matrix character has dilation degree one at fixed
spans and gaps. This gives the difference of the oriented exponents. -/
theorem site_balance (e : Site p) :
    zexp (siteExp e) .q - zexp (siteExp e) .t = if sitePos e then 1 else -1 := by
  rcases e with x | x
  · by_cases h : x.col
    · have ht : x.tgt.val - 1 < p := by omega
      simp [siteExp, h, zexp, betaYXExp, gapAt, ht,
        step_balance x.src _ ht]
    · simp [siteExp, h, zexp, upExp, spanAt,
        step_balance x.src _ x.tgt.isLt]
  · have ht : p - 1 - x.tgt.val < p := by omega
    have hs : p - 1 - x.src.val < p := by omega
    by_cases h : x.col
    · have hj : p - 1 - x.src.val - 1 < p := by omega
      simp [siteExp, h, zexp, downExp, gapAt, hj,
        step_balance (p-1-x.tgt.val) _ hj]
    · simp [siteExp, h, zexp, xBetaYExp, spanAt, ht,
        step_balance (p-1-x.tgt.val) _ hs]

namespace Partition

variable (P : Partition a b)

/-- Equation (6). Each required site contributes one and each omitted
inverse site contributes one after its Euler factor is oriented. -/
theorem difference (k : Fin P.n) :
    P.unit k .q - P.unit k .t = (P.R k).card + (negativeCount a b : ℤ) := by
  have hr (e : Site (a+b+1)) :
      (if sitePos e then zexp (siteExp e) else -zexp (siteExp e)) .q -
      (if sitePos e then zexp (siteExp e) else -zexp (siteExp e)) .t = 1 := by
    have he := site_balance e
    cases h : sitePos e <;> simp [h] at he ⊢ <;> omega
  rw [← (P.counts k).2]
  unfold unit shift negOutside
  simp only [Pi.sub_apply, Finset.sum_apply]
  rw [sub_sub_sub_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  simp only [hr, site_balance]
  rw [sum_congr (s₂ := (univ \ P.F k).filter (fun e => sitePos e = false))
    (g := fun _ => (-1 : ℤ)) rfl (fun e he => by simp [(mem_filter.mp he).2])]
  simp

/-- Equation (8). Every interval contributing to the constant term has
a restriction face of size `(a+1)b`, for every supported diagram. -/
theorem restriction_card (T : Diagram a b) {k : Fin P.n}
    (hk : k ∈ atOrigin (P.physicalPower T)) : (P.R k).card = (a+1)*b := by
  have hl := P.least_difference (P.origin_least T hk)
  rw [P.difference] at hl
  exact_mod_cast (show ((P.R k).card : ℤ) = (a+1)*b by omega)

end Partition
end SymFun.HookRibbon.Scaled
