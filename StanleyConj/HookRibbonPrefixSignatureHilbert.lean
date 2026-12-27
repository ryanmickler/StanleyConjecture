import StanleyConj.HookRibbonPrefixSignatureSelection
import StanleyConj.HookRibbonPrefixSignatureExact
import StanleyConj.HookRibbonFibre
import StanleyConj.HookRibbonPivotEquations
import StanleyConj.HookRibbonInitialDiagonal
import StanleyConj.HookRibbonPivotMinors

/-!
# The exact prefix lower bound

Sections 2–3 of `prefix_count.md` at `6ea539c`, for
`bdd_circular_heights.md` §3 at `52e4bc7`. We use one order for all
the polynomial tests. First compare the score of the selected
diagonal parameters. Then use strict rearrangement on the generic
flag entries. The block determinant identity is applied over the
polynomial ring, without specializing the flag entries.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial
open scoped MonomialOrder

variable {a b n l : ℕ}

/-- The product of the two zero-based indices in a generic flag
variable. The diagonal parameters have no effect on this comparison. -/
def flagScore (n : ℕ) : Param n → ℕ
  | .inl (_,i,j) => i.val * j.val
  | .inr _ => 0

/-- Compare the two scores before an arbitrary final monomial order. -/
def key (a b : ℕ) (m : MonomialOrder.{0,0} (Param (a+b+1))) :
    Powers (a+b+1) →+ (ℕ ×ₗ ℕ ×ₗ m.syn) where
  toFun d := toLex (Finsupp.weight (score a b) d,
    toLex (Finsupp.weight (flagScore _) d,m.toSyn d))
  map_zero' := by simp
  map_add' _ _ := by simp only [map_add]; rfl

/-- The final tie order separates all exponents. -/
theorem key_injective (m : MonomialOrder.{0,0} (Param (a+b+1))) :
    Function.Injective (key a b m) := by
  intro d e h
  exact m.toSyn.injective (congrArg (fun z : ℕ ×ₗ ℕ ×ₗ m.syn => (ofLex (ofLex z).2).2) h)

/-- Increasing exponents cannot decrease either score. -/
theorem key_monotone (m : MonomialOrder.{0,0} (Param (a+b+1))) :
    Monotone (key a b m) := by
  intro d e h
  have le (g : Param (a+b+1) → ℕ) : Finsupp.weight g d ≤ Finsupp.weight g e := by
    obtain ⟨f,he⟩ := exists_add_of_le h
    rw [he,map_add]
    exact Nat.le_add_right _ _
  rcases h.eq_or_lt with eq|lt
  · rw [eq]
  apply le_of_lt
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (le (score a b)).eq_or_lt with e|e
  · refine .inr ⟨e,Prod.Lex.toLex_lt_toLex.mpr ?_⟩
    rcases (le (flagScore _)).eq_or_lt with f|f
    · exact .inr ⟨f,lt_of_le_of_ne (m.toSyn_monotone h) (m.toSyn.injective.ne lt.ne)⟩
    exact .inl f
  exact .inl e

/-- One order on the parameter ring, independent of the signature pair. -/
def parameterOrder (a b : ℕ) : MonomialOrder.{0,0} (Param (a+b+1)) :=
  let m := KrullAux.someMonomialOrder (Param (a+b+1))
  orderFromKey (key a b m) (key_injective m) (key_monotone m)

/-- The first comparison selects the preferred Cauchy–Binet term. -/
theorem prefersScore (a b : ℕ) : PrefersScore a b (parameterOrder a b) := by
  intro d e h
  let m := KrullAux.someMonomialOrder (Param (a+b+1))
  change key a b m d < key a b m e
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl h)

/-- All permutations of a flag have zero diagonal-parameter score. -/
theorem score_permPower (s : Bool) (r : Fin l → Fin (a+b+1)) (h : l ≤ a+b+1)
    (σ : Equiv.Perm (Fin l)) :
    Finsupp.weight (score a b) (permPower s r h σ) = 0 := by
  simp [permPower,Finsupp.weight_single,score]

/-- The flag score reads the sum of products to which the strict
rearrangement inequality applies. -/
theorem flagScore_permPower (s : Bool) (r : Fin l → Fin n) (h : l ≤ n)
    (σ : Equiv.Perm (Fin l)) :
    Finsupp.weight (flagScore n) (permPower s r h σ) = ∑ i, i.val * (r (σ i)).val := by
  simp [permPower,Finsupp.weight_single,flagScore,mul_comm]

/-- The second comparison strictly prefers the generic flag diagonal. -/
theorem prefersFlags (a b : ℕ) : PrefersFlags (a+b+1) (parameterOrder a b) := by
  intro l s r h σ ne
  let m := KrullAux.someMonomialOrder (Param (a+b+1))
  change key a b m (permPower s r h σ) < key a b m (permPower s r h 1)
  apply Prod.Lex.toLex_lt_toLex.mpr
  refine .inr ⟨(score_permPower s r h σ).trans (score_permPower s r h 1).symm,
    Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)⟩
  change Finsupp.weight (flagScore _) _ < Finsupp.weight (flagScore _) _
  rw [flagScore_permPower,flagScore_permPower]
  exact strict_rearrangement_fin (u := fun i => i.val) (v := fun i => (r i).val)
    (fun _ _ h => h) (fun _ _ h => r.strictMono h) σ ne

/-- **Leading terms of all tested minors.** The same order works for
both masks and for all sizes allowed by the respective rank bounds. -/
theorem expectedLeading_holds (a b : ℕ) : ExpectedLeading a b (parameterOrder a b) :=
  expectedLeading_of_order (a := a) (b := b) (fun A B t h => Pivot.block_minor A B t h)
    (prefersScore a b) (prefersFlags a b)

/-- **Independent minor products.** The polynomial representatives of
all signed chains give linearly independent classes on the reduced locus. -/
theorem minorIndependence_holds (a b : ℕ) : MinorIndependence a b :=
  (minorTestOfExpected (expectedLeading_holds a b)).independence

/-- **Exact prefix lower bound.** For either rank zero or both ranks
positive, the prefix count through every degree bounds the filtered
Hilbert function of the reduced circular locus from below. The only
input identifies the supplied face family by its support inequalities. -/
theorem prefix_le_filteredHilbert {Δ : Finset (Finset (NCoord (a+b+1)))}
    (h : Presents a b Δ) (N : ℕ) :
    (∑ S ∈ Δ, N.choose S.card) ≤ filteredHilbert ((Zideal a b).restrictScalars ℂ) N :=
  lower_of_expected h (expectedLeading_holds a b) N

/-- **Scheme fibre and both exact Hilbert counts.** Supply the prefix
support definition and the prefix straightening upper bound from
`StanleyConj/HookRibbonInitialPrefixBound.lean`. The inclusion of the
contracted ideal into the reduced ideal becomes equality in all ranks,
without any hypothesis on the circular face family. -/
theorem prefix_exact {Δ : Finset (Finset (NCoord (a+b+1)))}
    (h : Presents a b Δ)
    (upper : ∀ N : ℕ, filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) N ≤
      ∑ S ∈ Δ, N.choose S.card) :
    PivotFibre a b ∧
    (∀ N : ℕ, filteredHilbert ((Zideal a b).restrictScalars ℂ) N = ∑ S ∈ Δ, N.choose S.card) ∧
    (∀ N : ℕ, filteredHilbert ((Pivot.fibreIdeal a b).restrictScalars ℂ) N =
      ∑ S ∈ Δ, N.choose S.card) := by
  have sub : (Pivot.fibreIdeal a b).restrictScalars ℂ ≤ (Zideal a b).restrictScalars ℂ :=
    fun _ hf => pivotFibre_le_Zideal a b hf
  have e := eq_of_filtered sub fun N => (upper N).trans (prefix_le_filteredHilbert h N)
  have eq : Pivot.fibreIdeal a b = Zideal a b := by
    ext f
    exact SetLike.ext_iff.mp e f
  refine ⟨eq,?_⟩
  rw [eq] at upper ⊢
  have both := fun N => le_antisymm (upper N) (prefix_le_filteredHilbert h N)
  exact ⟨both,both⟩

end SymFun.HookRibbon.Circular.PrefixSignature
