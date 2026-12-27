import StanleyConj.HookRibbonPrefixSignatureHilbert
import StanleyConj.HookRibbonInitialPrefixBound

/-!
# Exact counts for the two prefix grids

Sections 1–3 of `prefix_count.md` at `6ea539c`. The strict-chain heights
used in prefix straightening satisfy the signature tests. Combining the
independence of the polynomial tests with that straightening gives
equality of the two ideals before taking radicals.

The argument is outlined in `notes/hook_family/circular_complex.md`, §6.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open PrefixSignature

/-- The row and column prefix constraints on the two actual supports
are precisely the boundary inequalities in the signed growth rule. -/
theorem presents_prefixFaces (a b : ℕ) : Presents a b (prefixFaces a b) :=
  presents_of_tests squareHeight (fun _ => mem_prefixFaces)
    (fun _ _ _ => by simp only [squareHeight, Bool.false_eq_true, ↓reduceIte, blockHeight]; apply max_dec)
    (fun _ _ _ => by simp only [squareHeight, ↓reduceIte, blockHeight]; apply max_dec)

/-- Prefix monomials of ordinary degree at most `n` are counted by
pairs of signed chains of common top and total size at most `n`. -/
theorem prefixFaces_count (a b n : ℕ) :
    (∑ S ∈ prefixFaces a b, n.choose S.card) = Nat.card (Bounded a b n) :=
  signature_count (presents_prefixFaces a b) n

/-- The cumulative Hilbert function of the vanishing ideal quotient
is the prefix support sum in every rank and at every cutoff. -/
theorem filteredHilbert_Zideal (a b n : ℕ) :
    filteredHilbert ((Zideal a b).restrictScalars ℂ) n =
      ∑ S ∈ prefixFaces a b, n.choose S.card :=
  (prefix_exact (presents_prefixFaces a b) (filteredHilbert_le_prefix a b)).2.1 n

/-- The contracted scheme fibre has the same cumulative count. -/
theorem filteredHilbert_fibreIdeal (a b n : ℕ) :
    filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) n =
      ∑ S ∈ prefixFaces a b, n.choose S.card :=
  (prefix_exact (presents_prefixFaces a b) (filteredHilbert_le_prefix a b)).2.2 n

/-- The pivot fibre ideal equals the vanishing ideal of the
rank-bounded circular complex, including when either rank is zero. -/
theorem pivotFibre_holds (a b : ℕ) : PivotFibre a b :=
  (prefix_exact (presents_prefixFaces a b) (filteredHilbert_le_prefix a b)).1

end SymFun.HookRibbon.Circular
