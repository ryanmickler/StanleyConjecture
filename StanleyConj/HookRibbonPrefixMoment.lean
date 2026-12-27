import StanleyConj.HookRibbonPrefixMomentTranslation
import StanleyConj.HookRibbonPrefixSignatureCount
import StanleyConj.HookRibbonInitialPrefixCount

/-!
# First moment of the prefix intervals in all ordinary ranks

We use the intervals (8) in `bdd_circular_heights.md` at `52e4bc7` §4
and the reversible strict-chain rule of `prefix_count.md` §§2 and 6 at
`6ea539c`. The finite-difference proof counts integer assignments. It
requires no independence of minors or comparison of geometric orbits.
-/

namespace SymFun.HookRibbon.Circular

open Finset

namespace PrefixMoment

open PrefixSignature

/-- The actual two-square height tests present the inputs of the signed
bijection, with the transposition of B included. -/
theorem presents (a b : ℕ) : Presents a b (prefixFaces a b) :=
  presents_of_tests squareHeight (fun _ => mem_prefixFaces)
    (fun _ _ _ => by
      simp only [squareHeight, Bool.false_eq_true, ↓reduceIte, blockHeight]
      apply max_dec)
    (fun _ _ _ => by simp only [squareHeight, ↓reduceIte, blockHeight]; apply max_dec)

/-- The obligatory support fits inside its full-dimensional interval. -/
theorem bottom_le (a b : ℕ) :
    ∀ F ∈ prefixFacets a b, (prefixBottom a b F).card ≤ (a+b+1)^2-1 :=
  fun F h => (card_le_card (prefix_between a b F).1).trans
    (mem_prefixFacets_iff_card.mp h).2.le

/-- The shifted binomial at a natural cutoff agrees with the integer
cumulative count, including cutoffs below the shift. -/
theorem bin_nat {d r : ℕ} (h : r ≤ d) (N : ℕ) :
    bin d r N = ↑((N+(d-r)).choose d) := by
  unfold bin
  split
  next he => rw [show ((N : ℤ)-r).toNat + d = N+(d-r) by omega]
  next he => rw [Nat.choose_eq_zero_of_lt (by omega : N+(d-r) < d),Nat.cast_zero]

/-- The cumulative weak count on the square is exactly the sum of the
prefix interval contributions, extended by zero below degree zero. -/
theorem count_eq_prefix (a b : ℕ) (n : ℤ) :
    count (Edge (a+b)) (pin a b) (cost a b) false n =
      ∑ F ∈ prefixFacets a b, bin ((a+b+1)^2-1) (prefixBottom a b F).card n := by
  rcases lt_or_ge n 0 with h|h
  · rw [count_neg a b h]
    exact (sum_eq_zero fun i _ => by
      simp [bin, show ¬ ((prefixBottom a b i).card : ℤ) ≤ n by omega]).symm
  lift n to ℕ using h
  unfold count
  rw [← Nat.card_congr (boundedGrid a b n),← signature_count (presents a b),
    prefixFaces_choose,Nat.cast_sum]
  exact sum_congr rfl fun i hi => (bin_nat (bottom_le a b i hi) n).symm

/-- The integer interval counts satisfy reciprocity with the signed
translation shift a(a+1)+b(b+1). -/
theorem prefix_reciprocal (a b : ℕ) :
    Reciprocal ((a+b+1)^2-1)
      (fun n => ∑ F ∈ prefixFacets a b,
        bin ((a+b+1)^2-1) (prefixBottom a b F).card (n-↑(a*(a+1)+b*(b+1))))
      (fun n => ∑ F ∈ prefixFacets a b,
        bin ((a+b+1)^2-1) (prefixBottom a b F).card n) := by
  have h := grid_reciprocal a b
  rw [funext (count_eq_prefix a b)] at h
  exact h

end PrefixMoment

/-- **Prefix first moment, all ordinary ranks.** Twice the total number of
obligatory sites over the prefix intervals is (2ab+a+b) times their number.
This includes one or both ranks zero and uses no circular count assumption. -/
theorem prefixFirstMoment (a b : ℕ) :
    (2*a*b+a+b)*(prefixFacets a b).card =
      2 * ∑ j ∈ prefixFacets a b, (prefixBottom a b j).card := by
  apply PrefixMoment.moment (prefixFacets a b) ((a+b+1)^2-1) (a*(a+1)+b*(b+1))
    (2*a*b+a+b) (fun j => (prefixBottom a b j).card) _ (PrefixMoment.bottom_le a b)
    (PrefixMoment.prefix_reciprocal a b)
  rw [show (a+b+1)^2 = a*(a+1)+b*(b+1)+(2*a*b+a+b)+1 by ring]
  omega

end SymFun.HookRibbon.Circular
