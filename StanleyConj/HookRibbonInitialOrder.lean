import StanleyConj.HookRibbonFaceCharacter

/-!
# The two-line monomial order for the circular complex

Codex, `bdd_circular_chains.md` §1 and `bdd_circular_facets.md` §1, commit
52e4bc7 (unpublished). Use the rightward indexing of each line separately.
To realize the two decreasing comparisons by natural weights we subtract
each length from `2p` and each endpoint count from two, per variable. This
gives a well-ordered additive target even before restricting it to the
image of the exponents.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset
open scoped MonomialOrder

variable {p : ℕ}

/-- The arrow in its own rightward indexing. The negative line reverses
both indices and interchanges the two colours via `coordSite`. -/
def lineArrow (c : NCoord p) : LSite p := (coordSite c).elim id id

/-- Length in positions on the alternating line. A step from `Xᵢ` to
`Yᵢ` has length one, as does a step from `Yᵢ` to `Xᵢ₊₁`. -/
def arrowLength (c : NCoord p) : ℕ :=
  2 * (lineArrow c).tgt.val + 1 - (2 * (lineArrow c).src.val + 2 * (lineArrow c).col.toNat)

/-- Multiplicity of a within-colour index at the two endpoints. A
diagonal arrow contributes twice to the count at its sole index. -/
def endpointMultiplicity (k : Fin p) (c : NCoord p) : ℕ :=
  (if (lineArrow c).src = k then 1 else 0) + (if (lineArrow c).tgt = k then 1 else 0)

/-- The product of the two **one-based** indices from §1. -/
def indexProduct (c : NCoord p) : ℕ :=
  ((lineArrow c).src.val + 1) * ((lineArrow c).tgt.val + 1)

/-- Total unsigned length, including repetitions. -/
def totalLength : (NCoord p →₀ ℕ) →+ ℕ := Finsupp.weight arrowLength

/-- Combined endpoint counts of the two lines with their respective indexing. -/
def endpointCount (k : Fin p) : (NCoord p →₀ ℕ) →+ ℕ := Finsupp.weight (endpointMultiplicity k)

/-- Sum of the products of endpoint indices with multiplicity. -/
def productScore : (NCoord p →₀ ℕ) →+ ℕ := Finsupp.weight indexProduct

/-- Complementary cost for the length comparison in a fixed degree. -/
def lengthCredit : (NCoord p →₀ ℕ) →+ ℕ := Finsupp.weight fun c => 2*p - arrowLength c

/-- Complementary cost for the endpoint comparison at one index. -/
def endpointCredit (k : Fin p) : (NCoord p →₀ ℕ) →+ ℕ :=
  Finsupp.weight fun c => 2 - endpointMultiplicity k c

/-- The omitted length and the credited length add to `2p` per variable. -/
theorem lengthCredit_add (d : NCoord p →₀ ℕ) :
    lengthCredit d + totalLength d = 2*p * d.degree := by
  rw [lengthCredit, totalLength, Finsupp.weight_eq_sum, Finsupp.weight_eq_sum,
    ← sum_add_distrib, Finsupp.degree_eq_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : arrowLength c ≤ 2*p := by
    have := (lineArrow c).tgt.isLt
    unfold arrowLength
    omega
  rw [← smul_add, Nat.sub_add_cancel h, smul_eq_mul, mul_comm]

/-- The two endpoint weights add to twice the ordinary degree. -/
theorem endpointCredit_add (d : NCoord p →₀ ℕ) (k : Fin p) :
    endpointCredit k d + endpointCount k d = 2 * d.degree := by
  rw [endpointCredit, endpointCount, Finsupp.weight_eq_sum, Finsupp.weight_eq_sum,
    ← sum_add_distrib, Finsupp.degree_eq_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : endpointMultiplicity k c ≤ 2 := by
    unfold endpointMultiplicity
    split_ifs <;> decide
  rw [← smul_add, Nat.sub_add_cancel h, smul_eq_mul, mul_comm]

/-- The successive comparisons, with an arbitrary final monomial order. -/
def chainKey (m : MonomialOrder.{0,0} (NCoord p)) :
    (NCoord p →₀ ℕ) →+ (ℕ ×ₗ ℕ ×ₗ Lex (Fin p → ℕ) ×ₗ ℕ ×ₗ m.syn) where
  toFun d := toLex (d.degree, toLex (lengthCredit d, toLex
    (toLex (fun i : Fin p => endpointCredit i.rev d), toLex (productScore d, m.toSyn d))))
  map_zero' := by simp [show (fun _ : Fin p => (0 : ℕ)) = 0 from rfl]
  map_add' a b := by simp only [map_add]; rfl

/-- The final comparison separates any two different exponent vectors. -/
theorem chainKey_injective (m : MonomialOrder.{0,0} (NCoord p)) :
    Function.Injective (chainKey m) := by
  intro d e h
  exact m.toSyn.injective (congrArg
    (fun k => (ofLex (ofLex (ofLex (ofLex k).2).2).2).2) h)

/-- An additive embedding in a well-ordered monoid gives a monomial
order whenever the embedding is monotone in the pointwise order. -/
def orderFromKey {σ W : Type} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedAddMonoid W] [WellFoundedLT W] (k : (σ →₀ ℕ) →+ W)
    (hk : Function.Injective k) (hmono : Monotone k) : MonomialOrder.{0,0} σ where
  syn := σ →₀ ℕ
  linearOrderSyn := LinearOrder.lift' k hk
  isOrderedAddMonoid_syn := @Function.Injective.isOrderedAddMonoid W (σ →₀ ℕ)
    _ _ _ _ (LinearOrder.lift' k hk).toPreorder k (map_add k) (fun {_ _} => Iff.rfl)
  toSyn := AddEquiv.refl _
  toSyn_monotone := fun _ _ h => hmono h
  wellFoundedLT_syn := ⟨InvImage.wf k wellFounded_lt⟩

/-- Increasing any exponent strictly increases the ordinary degree,
so later comparisons never reverse divisibility. -/
theorem chainKey_monotone (m : MonomialOrder.{0,0} (NCoord p)) :
    Monotone (chainKey m) := by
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

/-- The monomial order of the chains note, §1. Any monomial order
may be used to break the remaining ties. -/
def chainOrderWith (m : MonomialOrder.{0,0} (NCoord p)) : MonomialOrder.{0,0} (NCoord p) :=
  orderFromKey (chainKey m) (chainKey_injective m) (chainKey_monotone m)

/-- A fixed choice of the chain order, with the same lexicographic
tie order used for finite variables in `Geo.KrullAux`. -/
def chainOrder (p : ℕ) : MonomialOrder.{0,0} (NCoord p) :=
  chainOrderWith (KrullAux.someMonomialOrder _)

/-- Comparison by the largest index at which the endpoint counts differ.
The smaller multiplicity there gives the larger monomial. -/
def endpointPrecedes (d e : NCoord p →₀ ℕ) : Prop :=
  ∃ k, (∀ j > k, endpointCount j d = endpointCount j e) ∧ endpointCount k e < endpointCount k d

/-- Reading the complementary counts in reverse order implements precisely
the decreasing-index, smaller-count-first rule in each degree. -/
theorem endpointCredit_lt_iff {d e : NCoord p →₀ ℕ} (hd : d.degree = e.degree) :
    toLex (fun i : Fin p => endpointCredit i.rev d) <
      toLex (fun i : Fin p => endpointCredit i.rev e) ↔ endpointPrecedes d e := by
  change (∃ i : Fin p, (∀ j < i, endpointCredit j.rev d = endpointCredit j.rev e) ∧
    endpointCredit i.rev d < endpointCredit i.rev e) ↔ _
  have H (k : Fin p) := endpointCredit_add d k
  have G (k : Fin p) := endpointCredit_add e k
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i.rev, fun j hj => ?_, ?_⟩
    · have hj' : j.rev < i := by simpa using Fin.rev_lt_rev.mpr hj
      have he := hi j.rev hj'
      rw [Fin.rev_rev] at he
      have := H j
      have := G j
      omega
    · have := H i.rev
      have := G i.rev
      omega
  · rintro ⟨k, hk, h⟩
    refine ⟨k.rev, fun j hj => ?_, ?_⟩
    · have hj' : k < j.rev := by simpa using Fin.rev_lt_rev.mpr hj
      have := hk j.rev hj'
      have := H j.rev
      have := G j.rev
      omega
    · rw [Fin.rev_rev]
      have := H k
      have := G k
      omega

/-- **Fidelity to the four comparisons of §1.** The tie order is used
exactly when the ordinary degree, length, entire endpoint vector and
sum of one-based index products all agree. -/
theorem chainOrderWith_lt_iff (m : MonomialOrder.{0,0} (NCoord p)) (d e : NCoord p →₀ ℕ) :
    d ≺[chainOrderWith m] e ↔
      d.degree < e.degree ∨ d.degree = e.degree ∧
      (totalLength e < totalLength d ∨ totalLength d = totalLength e ∧
      (endpointPrecedes d e ∨ (∀ k, endpointCount k d = endpointCount k e) ∧
      (productScore d < productScore e ∨ productScore d = productScore e ∧ d ≺[m] e))) := by
  change chainKey m d < chainKey m e ↔ _
  simp only [chainKey, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.Lex.toLex_lt_toLex]
  by_cases hd : d.degree = e.degree
  · have hl := lengthCredit_add d
    have hr := lengthCredit_add e
    rw [hd] at hl
    rw [show lengthCredit d < lengthCredit e ↔ totalLength e < totalLength d by omega,
      show lengthCredit d = lengthCredit e ↔ totalLength d = totalLength e by omega,
      endpointCredit_lt_iff hd]
    have hc : toLex (fun i : Fin p => endpointCredit i.rev d) =
        toLex (fun i : Fin p => endpointCredit i.rev e) ↔
        ∀ k, endpointCount k d = endpointCount k e := by
      rw [toLex.injective.eq_iff, funext_iff]
      constructor
      · intro h k
        have he := h k.rev
        rw [Fin.rev_rev] at he
        have := endpointCredit_add d k
        have := endpointCredit_add e k
        omega
      · intro h k
        have := h k.rev
        have := endpointCredit_add d k.rev
        have := endpointCredit_add e k.rev
        omega
    rw [hc]
  · simp only [hd, false_and]

end SymFun.HookRibbon.Circular
