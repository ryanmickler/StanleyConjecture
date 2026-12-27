import StanleyConj.HookRibbonPrefixSignatureMinors

/-!
# Reducing the Hilbert lower bound to leading terms of individual minors

For the argument of `prefix_count.md` §3 at `6ea539c`, it suffices
to distinguish one column at a time after substitution on Z. The
additive statistics of a leading exponent need only record the twist
and the flag prefix counts. Signed statistics allow subtracting a
common determinant factor when using adjugates to clear denominators.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial

variable {a b n k : ℕ} {E : Type}

/-- A column in a positive or negative boundary has size bounded by
the relevant matrix rank, because of the pinned zero. -/
theorem Signatures.level_bound (w : Signatures a b) (t : Bool) (h : ℕ) :
    level (a+b+1) ((if t then w.neg else w.pos).rows (a+b+1)) h ≤
      if t then b else a := by
  cases t
  · apply le_of_not_gt
    intro lt
    have eq : w.pos.rows (a+b+1) a = 0 := by
      change positive (min _ _) (w.rows _) a = 0
      simp [positive,w.pin]
    have z := (lt_level_iff (w.pos.rowChain.antitone le_rfl)
      (show a < a+b+1 by omega)).mp lt
    omega
  · apply le_of_not_gt
    intro lt
    have eq : w.neg.rows (a+b+1) b = 0 := by
      change negative (min _ _) (w.rows _) b = 0
      simp [negative,w.pin]
    have z := (lt_level_iff (w.neg.rowChain.antitone le_rfl)
      (show b < a+b+1 by omega)).mp lt
    omega

/-- Data required of one polynomial substitution. The statistic
`twist` counts negative columns. For each of the two generic matrices
`count` reads the number of entries before row j in column i of the
leading monomial, correcting for determinant factors if needed. -/
structure MinorTest (a b : ℕ) (E : Type) where
  /-- Polynomial pullback on the two matrix blocks. -/
  pull : MvPolynomial (NCoord (a+b+1)) ℂ →ₐ[ℂ] MvPolynomial E ℂ
  /-- The pullback is tested on the reduced circular complex. -/
  vanishes : ∀ f ∈ Zideal a b, pull f = 0
  /-- The same order is used for all the minors. -/
  order : MonomialOrder E
  /-- Exponent of the first negative diagonal parameter. -/
  twist : (E →₀ ℕ) →+ ℕ
  /-- The first flag uses false and the second uses true. -/
  count : Bool → ℕ → ℕ → (E →₀ ℕ) →+ ℤ
  /-- Only individual nonempty minors up to the rank bound are tested.
  Their row and column sets are complemented for the negative block. -/
  test : ∀ (t : Bool) {l : ℕ}, 0 < l → l ≤ (if t then b else a) →
    ∀ (S T : Finset (Fin (a+b+1))) (hs : S.card = l) (ht : T.card = l),
      let p := pull (minor t (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
      p ≠ 0 ∧ twist (order.degree p) = t.toNat ∧
      ∀ side j i, let U := if side then T else S
                  count side j i (order.degree p) =
                    if i < before (if t then Uᶜ else U) j then 1 else 0

/-- Select the unsigned pair of chains associated to one block. -/
def part (w : Signatures a b) (t : Bool) : Boundary (a+b+1) :=
  if t then w.neg else w.pos

/-- Select the row or column chain of one unsigned boundary. -/
def which (q : Boundary n) (s : Bool) := if s then q.cols else q.rows

namespace MinorTest

variable (T : MinorTest a b E) (w : Signatures a b)

/-- All the minor tests apply to each column of the signature. -/
theorem column (t : Bool) {h : ℕ} (hh : h ∈ range ((part w t).rows (a+b+1) 0)) :
    let q := part w t
    let p := T.pull (minor t (q.rowList h) (q.colList h))
    p ≠ 0 ∧ T.twist (T.order.degree p) = t.toNat ∧
    ∀ (side : Bool) (j i : ℕ), let U := letters (a+b+1) (which q side) h
                              T.count side j i (T.order.degree p) =
                                if i < before (if t then Uᶜ else U) j then 1 else 0 := by
  let q := part w t
  have e := T.test t (q.level_pos (mem_range.mp hh)) (w.level_bound t h)
    (letters _ q.rows h) (letters _ q.cols h) (q.rowChain.card_letters h)
    (by rw [q.colChain.card_letters,q.top])
  refine ⟨e.1,e.2.1,?_⟩
  intro side j i
  cases side
  · exact e.2.2 false j i
  · exact e.2.2 true j i

/-- Each block product has nonzero pullback. -/
theorem block_ne (t : Bool) : T.pull (block t (part w t)) ≠ 0 := by
  rw [block,map_prod]
  exact prod_ne_zero_iff.mpr fun h hh => (T.column w t hh).1

/-- Leading exponents add over the columns in a block. -/
theorem block_leading (t : Bool) :
    let q := part w t
    T.order.degree (T.pull (block t q)) = ∑ h ∈ range (q.rows (a+b+1) 0),
      T.order.degree (T.pull (minor t (q.rowList h) (q.colList h))) := by
  dsimp only
  rw [block,map_prod,T.order.degree_prod (fun _ hh => (T.column w t hh).1)]

/-- The leading exponent of a representative has the expected twist. -/
theorem read_twist :
    T.twist (T.order.degree (T.pull (representative w))) = w.neg.rows (a+b+1) 0 := by
  have block_twist (t : Bool) :
      T.twist (T.order.degree (T.pull (block t (part w t)))) =
        (part w t).rows (a+b+1) 0 * t.toNat := by
    rw [T.block_leading w t,map_sum]
    exact (sum_congr rfl (fun _ hh => (T.column w t hh).2.1)).trans (by simp)
  change T.twist (T.order.degree (T.pull
    (block false (part w false) * block true (part w true)))) = _
  rw [map_mul,T.order.degree_mul (T.block_ne w false) (T.block_ne w true),map_add,
    block_twist,block_twist]
  simp [part]

/-- The leading exponent records the positive flag counts and
complementary negative flag counts added together. -/
theorem read_count (s : Bool) (j i : ℕ) :
    T.count s j i (T.order.degree (T.pull (representative w))) =
    (shiftedCount (a+b+1) (which w.pos s) (which w.neg s) j i : ℤ) := by
  have p : T.count s j i (T.order.degree (T.pull (block false (part w false)))) =
      (flagCount (a+b+1) (which w.pos s) j i : ℤ) := by
    rw [T.block_leading w false,map_sum,flagCount]
    have e : which w.pos s (a+b+1) = (part w false).rows (a+b+1) := by
      cases s
      · rfl
      · exact w.pos.top.symm
    rw [e,Nat.cast_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [(T.column w false hh).2.2 s j i]
    simp [part]
  have q : T.count s j i (T.order.degree (T.pull (block true (part w true)))) =
      (complementCount (a+b+1) (which w.neg s) j i : ℤ) := by
    rw [T.block_leading w true,map_sum,complementCount]
    have e : which w.neg s (a+b+1) = (part w true).rows (a+b+1) := by
      cases s
      · rfl
      · exact w.neg.top.symm
    rw [e,Nat.cast_sum]
    refine sum_congr rfl fun h hh => ?_
    rw [(T.column w true hh).2.2 s j i]
    simp [part]
  change T.count s j i (T.order.degree (T.pull
    (block false (part w false) * block true (part w true)))) = _
  rw [map_mul,T.order.degree_mul (T.block_ne w false) (T.block_ne w true),map_add,
    p,q,shiftedCount,Nat.cast_add]

/-- Different signature pairs give distinct leading exponents. -/
theorem separates :
    Function.Injective (fun w : Signatures a b => T.order.degree (T.pull (representative w))) := by
  intro x y e
  change T.order.degree (T.pull (representative x)) =
    T.order.degree (T.pull (representative y)) at e
  apply diagonalData_injective a b
  have counts (s : Bool) :
      shiftedCount (a+b+1) (which x.pos s) (which x.neg s) =
      shiftedCount (a+b+1) (which y.pos s) (which y.neg s) := by
    funext j i
    apply Int.ofNat_inj.mp
    rw [← T.read_count,← T.read_count,e]
  exact Prod.ext ((T.read_twist x).symm.trans
    ((congrArg T.twist e).trans (T.read_twist y))) (Prod.ext (counts false) (counts true))

/-- The representative itself has nonzero pullback, including for
the empty pair of tableaux. -/
theorem representative_ne : T.pull (representative w) ≠ 0 := by
  rw [representative,map_mul]
  exact mul_ne_zero (T.block_ne w false) (T.block_ne w true)

/-- **Independence from the individual minor tests.** For a nonzero
relation in the quotient use a maximal leading exponent among its
nonzero coefficients after substitution. Only one summand contributes. -/
theorem independence (T : MinorTest a b E) : MinorIndependence a b := by
  classical
  unfold MinorIndependence
  rw [linearIndependent_iff']
  intro s g hz i hi
  by_contra hgi
  let v := fun w : Signatures a b => T.pull (representative w)
  let D := fun w => T.order.toSyn (T.order.degree (v w))
  let u := s.filter fun j => g j ≠ 0
  have hu : i ∈ u := mem_filter.mpr ⟨hi,hgi⟩
  obtain ⟨w,hw,largest⟩ := u.exists_max_image D ⟨i,hu⟩
  obtain ⟨hs,hg⟩ := mem_filter.mp hw
  have rel : ∑ j ∈ s, g j • representative j ∈ Zideal a b := by
    change _ ∈ (Zideal a b).restrictScalars ℂ
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_sum]
    simpa only [map_smul] using hz
  have vanish : ∑ j ∈ s, g j • v j = 0 := by
    simpa only [map_sum,map_smul,v] using T.vanishes _ rel
  have e := congrArg (coeff (T.order.degree (v w))) vanish
  rw [coeff_sum,coeff_zero,sum_eq_single w] at e
  · rw [coeff_smul,smul_eq_mul] at e
    exact mul_ne_zero hg (T.order.coeff_degree_ne_zero_iff.mpr (T.representative_ne w)) e
  · intro j hj ne
    rw [coeff_smul]
    by_cases zero : g j = 0
    · rw [zero,zero_smul]
    have lt : D j < D w := lt_of_le_of_ne (largest j (mem_filter.mpr ⟨hj,zero⟩))
      (fun eq => ne (T.separates (T.order.toSyn.injective eq)))
    rw [T.order.coeff_eq_zero_of_lt lt,smul_zero]
  · exact fun h => (h hs).elim

/-- **Filtered lower bound from individual minors.** The remaining
input is a common substitution and order with the single-minor
properties in `MinorTest`. No simultaneous product comparison or
independence assumption is needed. -/
theorem lower (T : MinorTest a b E) {Δ : Finset (Finset (NCoord (a+b+1)))}
    (h : Presents a b Δ) (N : ℕ) :
    (∑ S ∈ Δ, N.choose S.card) ≤ filteredHilbert ((Zideal a b).restrictScalars ℂ) N :=
  count_le_of_minors h T.independence N

end MinorTest

end SymFun.HookRibbon.Circular.PrefixSignature
