import StanleyConj.HookRibbonInitialMinor
import StanleyConj.HookRibbonInitialFiltered

/-!
# The full-square prefix order for circular complexes

Codex, `bdd_circular_heights.md` §1 at 52e4bc7. The two arrays are U = A
and V = Bᵀ. Each variable contributes both of its ordinary indices
before any reversal of a triangular line. The costs are symmetric under
transposing the indices. We use the order to bound ordinary Hilbert
functions independently of the chain order.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset
open scoped MonomialOrder

variable {p k : ℕ}

/-- The two ordinary indices in the full square. For V we use the
row and column of the transposed second matrix. -/
def squareIndices : NCoord p → Fin p × Fin p
  | .A i j => (i,j)
  | .B j i => (i,j)

/-- One contribution at each index of an entry, two on the diagonal. -/
def squareMultiplicity (i : Fin p) (c : NCoord p) : ℕ :=
  (if (squareIndices c).1 = i then 1 else 0) + (if (squareIndices c).2 = i then 1 else 0)

/-- Combined multiplicity of a row or column index over both arrays. -/
def squareCount (i : Fin p) : (NCoord p →₀ ℕ) →+ ℕ :=
  Finsupp.weight (squareMultiplicity i)

/-- Complement of the combined count in a fixed ordinary degree. -/
def squareCredit (i : Fin p) : (NCoord p →₀ ℕ) →+ ℕ :=
  Finsupp.weight (fun c => 2 - squareMultiplicity i c)

/-- The one-based index product, summed over every occurrence. -/
def squareScore : (NCoord p →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun c => ((squareIndices c).1.val + 1) * ((squareIndices c).2.val + 1)

/-- Comparison of credits reverses comparison of counts in a fixed degree. -/
theorem squareCredit_add (d : NCoord p →₀ ℕ) (i : Fin p) :
    squareCredit i d + squareCount i d = 2 * d.degree := by
  rw [squareCredit, squareCount, Finsupp.weight_eq_sum, Finsupp.weight_eq_sum,
    ← sum_add_distrib, Finsupp.degree_eq_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : squareMultiplicity i c ≤ 2 := by
    unfold squareMultiplicity
    split_ifs <;> decide
  rw [← smul_add, Nat.sub_add_cancel h, smul_eq_mul, mul_comm]

/-- Additive comparison key, with counts read from largest index to
smallest and an arbitrary final monomial order. -/
def prefixKey (m : MonomialOrder.{0,0} (NCoord p)) :
    (NCoord p →₀ ℕ) →+ (ℕ ×ₗ Lex (Fin p → ℕ) ×ₗ ℕ ×ₗ m.syn) where
  toFun d := toLex (d.degree, toLex
    (toLex (fun i : Fin p => squareCredit i.rev d), toLex (squareScore d, m.toSyn d)))
  map_zero' := by simp [show (fun _ : Fin p => (0 : ℕ)) = 0 from rfl]
  map_add' a b := by simp only [map_add]; rfl

/-- The last component distinguishes any two different exponent vectors. -/
theorem prefixKey_injective (m : MonomialOrder.{0,0} (NCoord p)) :
    Function.Injective (prefixKey m) := by
  intro d e h
  exact m.toSyn.injective (congrArg (fun k => (ofLex (ofLex (ofLex k).2).2).2) h)

/-- Strict divisibility increases the first component of the key. -/
theorem prefixKey_monotone (m : MonomialOrder.{0,0} (NCoord p)) :
    Monotone (prefixKey m) := by
  intro d e h
  rcases h.eq_or_lt with he | hl
  · exact le_of_eq (congrArg _ he)
  apply le_of_lt
  apply Prod.Lex.toLex_lt_toLex.mpr
  left
  change d.degree < e.degree
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  refine sum_lt_sum (fun i _ => h i) ?_
  by_contra! hn
  exact hl.not_ge fun i => hn i (mem_univ i)

/-- Monomial order of the heights note for an arbitrary final tie order. -/
def prefixOrderWith (m : MonomialOrder.{0,0} (NCoord p)) : MonomialOrder.{0,0} (NCoord p) :=
  orderFromKey (prefixKey m) (prefixKey_injective m) (prefixKey_monotone m)

/-- The preferred term has the smaller combined count at the last
index where the counts differ. -/
def squarePrecedes (d e : NCoord p →₀ ℕ) : Prop :=
  ∃ i, (∀ j > i, squareCount j d = squareCount j e) ∧ squareCount i e < squareCount i d

/-- Fidelity to the three comparisons in the heights note, §1. -/
theorem prefixOrderWith_lt_iff (m : MonomialOrder.{0,0} (NCoord p)) (d e : NCoord p →₀ ℕ) :
    d ≺[prefixOrderWith m] e ↔
      d.degree < e.degree ∨ d.degree = e.degree ∧
      (squarePrecedes d e ∨ (∀ i, squareCount i d = squareCount i e) ∧
      (squareScore d < squareScore e ∨ squareScore d = squareScore e ∧ d ≺[m] e)) := by
  change prefixKey m d < prefixKey m e ↔ _
  simp only [prefixKey, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.Lex.toLex_lt_toLex]
  by_cases hd : d.degree = e.degree
  · have heq (i : Fin p) : squareCredit i d = squareCredit i e ↔ squareCount i d = squareCount i e := by
      have := squareCredit_add d i
      have := squareCredit_add e i
      omega
    have hlt (i : Fin p) : squareCredit i d < squareCredit i e ↔ squareCount i e < squareCount i d := by
      have := squareCredit_add d i
      have := squareCredit_add e i
      omega
    have hlex : toLex (fun i : Fin p => squareCredit i.rev d) <
        toLex (fun i : Fin p => squareCredit i.rev e) ↔ squarePrecedes d e := by
      change (∃ i : Fin p, (∀ j < i, squareCredit j.rev d = squareCredit j.rev e) ∧
        squareCredit i.rev d < squareCredit i.rev e) ↔ _
      simp only [heq, hlt]
      constructor
      · rintro ⟨i,hi,h⟩
        refine ⟨i.rev, fun j hj => ?_,h⟩
        simpa using hi j.rev (by simpa using Fin.rev_lt_rev.mpr hj)
      · rintro ⟨i,hi,h⟩
        exact ⟨i.rev, fun j hj => hi j.rev (by simpa using Fin.rev_lt_rev.mpr hj), by simpa⟩
    have htie : toLex (fun i : Fin p => squareCredit i.rev d) =
        toLex (fun i : Fin p => squareCredit i.rev e) ↔ ∀ i, squareCount i d = squareCount i e := by
      simp only [toLex.injective.eq_iff, funext_iff, heq]
      exact ⟨fun h i => by simpa using h i.rev, fun h i => h i.rev⟩
    rw [hlex,htie]
  · simp only [hd, false_and]

/-- Division in the prefix order respects the ordinary degree filtration. -/
theorem prefixOrder_degreeFirst (m : MonomialOrder.{0,0} (NCoord p)) :
    DegreeFirst (prefixOrderWith m) := by
  intro d e h
  by_contra hn
  exact (not_lt_of_ge h) ((prefixOrderWith_lt_iff m _ _).mpr (.inl (lt_of_not_ge hn)))

/-- The combined count of a product of entries depends solely on the
two index lists, without a triangularity restriction. -/
theorem entryExponent_squareCount (t : Bool) (s r : Fin k → Fin p) (j : Fin p) :
    squareCount j (entryExponent true t s r) =
      (∑ i, if s i = j then 1 else 0) + ∑ i, if r i = j then 1 else 0 := by
  simp only [entryExponent, squareCount, map_sum, Finsupp.weight_single, one_smul,
    ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  cases t <;> simp [squareMultiplicity, lineEntry, squareIndices, add_comm]

/-- The last weight is the dot product in one-based indexing on the
whole of each array. -/
theorem entryExponent_squareScore (t : Bool) (s r : Fin k → Fin p) :
    squareScore (entryExponent true t s r) = ∑ i, ((s i).val + 1) * ((r i).val + 1) := by
  simp only [entryExponent, squareScore, map_sum, Finsupp.weight_single, one_smul]
  refine sum_congr rfl fun c _ => ?_
  cases t <;> simp [lineEntry, squareIndices, mul_comm]

/-- A minor on any strictly increasing lists is monic with its main
diagonal leading. Count ties are broken by strict rearrangement. -/
theorem prefixMinor_diagonal (m : MonomialOrder.{0,0} (NCoord p)) (t : Bool)
    {s r : Fin k → Fin p} (hs : StrictMono s) (hr : StrictMono r) :
    (prefixOrderWith m).degree (rankMinor true t s r) = entryExponent true t s r ∧
      (prefixOrderWith m).Monic (rankMinor true t s r) := by
  apply rankMinor_diagonal_of_lt
  intro σ hσ
  apply (prefixOrderWith_lt_iff m _ _).mpr
  refine .inr ⟨by rw [entryExponent_degree,entryExponent_degree],.inr ⟨?_,.inl ?_⟩⟩
  · intro j
    rw [entryExponent_squareCount, entryExponent_squareCount]
    exact congrArg (_ + ·) (Equiv.sum_comp σ (fun i => if r i = j then (1 : ℕ) else 0))
  · rw [entryExponent_squareScore, entryExponent_squareScore]
    exact strict_rearrangement_fin (u := fun i => (s i).val + 1) (v := fun i => (r i).val + 1)
      (fun _ _ hij => Nat.succ_lt_succ (hs hij)) (fun _ _ hij => Nat.succ_lt_succ (hr hij)) σ hσ

end SymFun.HookRibbon.Circular
