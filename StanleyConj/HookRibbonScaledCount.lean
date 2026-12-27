import StanleyConj.HookRibbonScaledPairs
import StanleyConj.HookRibbonScaledIntervals

/-!
# The exact lower count for a hook

“Counting the lower directions” in `notes/hook_family/scaled_dilation.md`
at `da87d9f`. Inactive boxes contribute opposite signs. Subtracting upper
from lower counts thus reduces to the edge translation identity for
`NormalPair` and the two strings of weights of the hook.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset Characters Circular Geo UnionCorr UnionCorr.StairTC UnionCorr.TanChar

variable {μ lam : YoungDiagram}

/-- Each inactive input box contributes one character of either sign. -/
theorem inactive_balance (hle : μ ≤ lam) {c : ℕ × ℕ} (hc : c ∈ μ.cells) :
    balance (mixL μ lam c) + balance (mixU μ lam c) = 0 := by
  have hu : (mixU μ lam c) .e2 ≤ 0 := by
    have h := YoungDiagram.mem_iff_lt_colLen.mp hc
    rw [mixU, wt2_e2]
    omega
  have hl : 0 < (mixL μ lam c) .e2 := by
    have h := YoungDiagram.mem_iff_lt_colLen.mp (hle hc)
    rw [mixL, wt2_e2]
    omega
  rw [balance, balance, ite_eq_left (show low _ from hl), ite_eq_right (show ¬low _ from not_lt.mpr hu)]
  norm_num

open Classical in
/-- Total lower count minus upper count among the chart normals. -/
theorem normal_balance (r l : ℕ) (hle : μ ≤ lam) (hsq : NoSquare μ lam) :
    ((hookNormalWts r l μ lam).map balance).sum =
      (l : ℤ) - r + skewHEdges μ lam - skewVEdges μ lam := by
  let S := μ.cells.filter (fun c => ¬Active μ lam c)
  have hz : (∑ c ∈ S, balance (mixL μ lam c)) + ∑ c ∈ S, balance (mixU μ lam c) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun c hc => inactive_balance hle (mem_filter.mp hc).1
  have hr : ∑ i ∈ range r, balance (wt2 ((i : ℤ)+1) 0) = -(r : ℤ) := by
    simp [balance, low, wt2_e2]
  have hl : ∑ i ∈ range l, balance (wt2 0 ((i : ℤ)+1)) = (l : ℤ) := by
    simp [balance, low, wt2_e2]
  simp only [hookNormalWts, ribbonNormalWts, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def]
  change (∑ i ∈ range r, balance (wt2 ((i : ℤ)+1) 0)) +
    (∑ i ∈ range l, balance (wt2 0 ((i : ℤ)+1))) +
    (((∑ c ∈ S, balance (mixL μ lam c)) + ∑ c ∈ S, balance (mixU μ lam c)) +
      ∑ p ∈ normalPairs μ lam, balance (wt2 1 1 + (cellWt p.1 - cellWt p.2))) = _
  rw [hr, hl, hz, pair_sum hsq]
  ring

namespace Diagram

variable {a b : ℕ} (T : Diagram a b)

/-- Sums over normal indices are multiset sums, retaining the correct
multiplicity even when two equations have the same plane weight. -/
theorem sum_normal (f : Weight → ℤ) :
    ∑ i, f (T.normals i) =
      ((hookNormalWts T.arm T.leg T.μ T.lam).map (fun w => f (addDeg w))).sum := by
  have h : univ.val.map T.normals = (hookNormalWts T.arm T.leg T.μ T.lam).map addDeg :=
    Multiset.map_univ_coe _
  have e := congrArg (fun m => (Multiset.map f m).sum) h
  simpa only [Multiset.map_map, Function.comp_def] using! e

/-- The external normal equations have signed excess `b-a`. -/
theorem balance_eq :
    2 * (lower T.normals : ℤ) - Fintype.card (NormalIndex T.μ T.lam T.arm T.leg) =
      (b : ℤ) - a := by
  have eq (w : Weight) : balance (addDeg w) = balance w := by
    unfold balance
    exact if_congr (by simp [low, addDeg]) rfl rfl
  have h := T.sum_normal balance
  simp only [eq, normal_balance T.arm T.leg T.le T.sq] at h
  have hi (w : Weight) : balance w = 2 * (if low w then 1 else 0) - 1 := by
    unfold balance
    split <;> norm_num
  simp only [hi, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at h
  unfold arm leg at h
  simp only [Nat.cast_add] at h
  unfold lower arm leg
  omega

/-- Each interval omits exactly `N` lower sites including the linear
normals. In particular, the number of lower normals is `N-H+b`. -/
theorem lower_eq : lower T.normals + negativeCount a b = T.lam.size := by
  obtain ⟨A⟩ := TangentCoordinates.nonempty T.μ T.hook T.lam
  have hc : Fintype.card (NormalIndex T.μ T.lam T.arm T.leg) + ((a+b+1)^2+1) =
      2*T.lam.size := by
    simpa [NormalIndex] using Nodal.normal_card A T.le T.size (a := a) (b := b) rfl rfl T.sq
  have he := T.balance_eq
  have hh := two_mul_choose_two_add (a+b+1)
  rw [pow_two] at hc
  unfold negativeCount
  omega

end Diagram
end SymFun.HookRibbon.Scaled
