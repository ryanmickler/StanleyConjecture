import StanleyConj.HookRibbonPrefixSignatureParam

/-!
# Expected leading exponents for the polynomial family

The single-minor computation of `prefix_count.md` §3 at `6ea539c`
with adjugates in place of inverses. The leading exponent of a negative
minor of size l includes l−1 full determinant diagonals in each matrix
in addition to the complementary flags. We prove that these concrete
exponents imply the Hilbert lower bound.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PrefixSignature

open Finset Geo MvPolynomial

variable {n k l a b : ℕ}

/-- Exponents in the generic parameter ring. -/
abbrev Powers (n : ℕ) := Param n →₀ ℕ

/-- The first i positions contain at most i labels. -/
theorem before_le (S : Finset (Fin n)) (i : ℕ) : before S i ≤ i := by
  by_cases h : i ≤ n
  · have := before_compl S h
    omega
  exact (card_filter_le _ _).trans ((card_le_univ S).trans (by simp; omega))

/-- The column index matched with row r in a flag minor diagonal. -/
def slot (S : Finset (Fin n)) (r : Fin n) : Fin n :=
  ⟨before S r.val,(before_le _ _).trans_lt r.isLt⟩

/-- Diagonal of a flag minor on S and the first |S| columns. -/
def flag (s : Bool) (S : Finset (Fin n)) : Powers n :=
  ∑ r ∈ S, Finsupp.single (.inl (s,r,slot S r)) 1

/-- Count the exponent in column i contributed by rows below j. -/
def raw (n : ℕ) (s : Bool) (j i : ℕ) : Powers n →+ ℤ :=
  Finsupp.weight fun
    | .inl (t,r,c) => if s = t ∧ r.val < j ∧ c.val = i then (1 : ℤ) else 0
    | .inr _ => 0

/-- The number of rows before j whose zero-based position within
their ordered subset is i equals the indicator that i occurs. -/
theorem count_slot (S : Finset (Fin n)) (j i : ℕ) :
    (∑ r ∈ S, if r.val < j ∧ before S r.val = i then (1 : ℤ) else 0) =
      if i < before S j then 1 else 0 := by
  induction j with
  | zero => simp [before]
  | succ j ih =>
    by_cases lt : j < n
    · have step (r : Fin n) :
          (if r.val < j+1 ∧ before S r.val = i then (1 : ℤ) else 0) =
          (if r.val < j ∧ before S r.val = i then 1 else 0) +
          (if r = ⟨j,lt⟩ then if before S j = i then 1 else 0 else 0) := by
        by_cases e : r.val = j
        · subst j
          simp
        have ne : r ≠ ⟨j,lt⟩ := fun h => e (congrArg Fin.val h)
        rw [ite_eq_right ne]
        split_ifs <;> omega
      simp_rw [step]
      rw [sum_add_distrib,ih,sum_ite_eq',before_succ _ lt]
      split_ifs <;> omega
    · have e : before S (j+1) = before S j := by
        unfold before
        congr 1
        ext r
        simp only [mem_filter,show r.val < j by omega,show r.val < j+1 by omega]
      rw [e,← ih]
      apply sum_congr rfl
      intro r _
      simp [show r.val < j by omega,show r.val < j+1 by omega]

/-- Read a single flag diagonal on either parameter matrix. -/
theorem raw_flag (s t : Bool) (j i : ℕ) (S : Finset (Fin n)) :
    raw n s j i (flag t S) =
      if s = t then if i < before S j then 1 else 0 else 0 := by
  by_cases e : s = t
  · simpa [flag,raw,map_sum,Finsupp.weight_single,slot,e] using count_slot S j i
  simp [flag,raw,map_sum,Finsupp.weight_single,e]

/-- Selected diagonal parameters for a positive or negative minor. -/
def chosen (t : Bool) (h : l ≤ n) : Powers n :=
  ∑ i : Fin l, Finsupp.single (.inr (if t then (i.castLE h).rev else i.castLE h)) 1

/-- The terminal diagonal variable is the first negative parameter. -/
def twist (n : ℕ) : Powers n →+ ℕ := Finsupp.weight fun
  | .inr z => if z.rev.val = 0 then (1 : ℕ) else 0
  | .inl _ => 0

/-- Total exponent of all negative parameters. -/
def negativeSize (n a : ℕ) : Powers n →+ ℤ := Finsupp.weight fun
  | .inr z => if a < z.val then (1 : ℤ) else 0
  | .inl _ => 0

/-- A flag has no diagonal parameters. -/
theorem twist_flag (s : Bool) (S : Finset (Fin n)) : twist n (flag s S) = 0 := by
  simp [flag,twist,Finsupp.weight_single]

/-- A flag contributes nothing to the total size of the negative block. -/
theorem negativeSize_flag (a : ℕ) (s : Bool) (S : Finset (Fin n)) :
    negativeSize n a (flag s S) = 0 := by simp [flag,negativeSize,Finsupp.weight_single]

/-- Diagonal parameters do not contribute any generic matrix entries. -/
theorem raw_chosen (s t : Bool) (j i : ℕ) (h : l ≤ n) :
    raw n s j i (chosen t h) = 0 := by simp [raw,chosen,Finsupp.weight_single]

/-- The first negative parameter occurs exactly once per nonempty
negative minor and never in an allowed positive minor. -/
theorem twist_chosen (t : Bool) (hl : 0 < l) (h : l < n) :
    twist n (chosen t h.le) = t.toNat := by
  cases t
  · rw [chosen,map_sum]
    apply sum_eq_zero
    intro i _
    simp [twist,Finsupp.weight_single,Fin.val_rev]
    omega
  · rw [chosen,map_sum,sum_eq_single (⟨0,hl⟩ : Fin l)]
    · simp [twist,Finsupp.weight_single]
      omega
    · intro i _ ne
      have hi : i.val ≠ 0 := fun e => ne (Fin.ext e)
      simp [twist,Finsupp.weight_single]
      omega
    · simp

/-- The negative diagonal mass is the size of a negative minor,
and zero on a positive minor. -/
theorem negativeSize_chosen (t : Bool) (h : l ≤ a+b+1) (hl : l ≤ if t then b else a) :
    negativeSize (a+b+1) a (chosen t h) = if t then (l : ℤ) else 0 := by
  rw [chosen,map_sum]
  cases t
  · apply sum_eq_zero
    intro i _
    simp [negativeSize,Finsupp.weight_single,show ¬ a < i.val by simp at hl; omega]
  · calc
      _ = ∑ _ : Fin l, (1 : ℤ) := by
        apply sum_congr rfl
        intro i _
        simp only [negativeSize,Finsupp.weight_single,one_smul,↓reduceIte,Fin.val_rev,
          Fin.val_castLE]
        simp at hl
        split <;> omega
      _ = _ := by simp

/-- Correct the raw count by the number of additional determinant
diagonals, namely the negative mass minus the number of negative columns. -/
def corrected (n a : ℕ) (s : Bool) (j i : ℕ) : Powers n →+ ℤ :=
  raw n s j i - (if i < before (univ : Finset (Fin n)) j then
    negativeSize n a - (Nat.castAddMonoidHom ℤ).comp (twist n) else 0)

/-- Expected leading exponent of the minor of size l on row set S
and column set T. The determinant correction is specific to adjugates. -/
def expected (t : Bool) (h : l ≤ n) (S T : Finset (Fin n)) : Powers n :=
  chosen t h + flag false (if t then Sᶜ else S) + flag true (if t then Tᶜ else T) +
    (if t then l-1 else 0) • (flag false univ + flag true univ)

/-- Reading the shift from the expected exponent. -/
theorem twist_expected (t : Bool) (hl : 0 < l) (h : l < n) (S T : Finset (Fin n)) :
    twist n (expected t h.le S T) = t.toNat := by
  simp only [expected,map_add,map_nsmul,twist_flag,twist_chosen t hl h]
  simp

/-- Reading each prefix count from the expected exponent after
subtracting the extra determinant powers. -/
theorem corrected_expected (s t : Bool) (j i : ℕ) (hl : 0 < l) (h : l < a+b+1)
    (hr : l ≤ if t then b else a) (S T : Finset (Fin (a+b+1))) :
    let U := if s then T else S
    corrected (a+b+1) a s j i (expected t h.le S T) =
      if i < before (if t then Uᶜ else U) j then 1 else 0 := by
  have y := negativeSize_chosen t h.le hr
  have z := twist_chosen t hl h
  by_cases hi : i < before (univ : Finset (Fin (a+b+1))) j <;>
    simp only [corrected,hi,↓reduceIte,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
      Nat.coe_castAddMonoidHom,AddMonoidHom.zero_apply,expected,map_add,map_nsmul,raw_flag,
      raw_chosen,negativeSize_flag,twist_flag,y,z] <;>
    cases s <;> cases t <;> simp <;> omega

/-- The assertion on leading exponents for the explicit pullback.
Compare the diagonal parameters first, taking the first l or last l
indices, then use a diagonal order in each flag matrix. Proved as
`expectedLeading_holds` in `HookRibbonPrefixSignatureHilbert`. -/
def ExpectedLeading (a b : ℕ) (m : MonomialOrder.{0,0} (Param (a+b+1))) : Prop :=
  ∀ (t : Bool) {l : ℕ}, 0 < l → l ≤ (if t then b else a) →
    ∀ (S T : Finset (Fin (a+b+1))) (hs : S.card = l) (ht : T.card = l),
      let p := pullback a b (minor t (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))
      p ≠ 0 ∧ m.degree p = expected t (hs ▸ (card_le_univ S).trans_eq (Fintype.card_fin _)) S T

/-- The expected exponents provide all additive statistics required by
the abstract single-minor test. -/
def minorTestOfExpected {m : MonomialOrder.{0,0} (Param (a+b+1))} (h : ExpectedLeading a b m) :
    MinorTest a b (Param (a+b+1)) where
  pull := pullback a b
  vanishes := pullback_vanishes a b
  order := m
  twist := twist _
  count := corrected _ a
  test := by
    intro t l hl hr S T hs ht
    obtain ⟨ne,e⟩ := h t hl hr S T hs ht
    have lt : l < a+b+1 := by split at hr <;> omega
    dsimp only
    rw [e]
    exact ⟨ne,twist_expected t hl lt S T,fun s j i =>
      corrected_expected s t j i hl lt hr S T⟩

/-- **The prefix lower bound from the explicit determinant calculation.**
This needs only the individual leading exponents of the specified family.
The support test is a definitional transfer for the prefix-face family. -/
theorem lower_of_expected {Δ : Finset (Finset (NCoord (a+b+1)))}
    (h : Presents a b Δ) {m : MonomialOrder.{0,0} (Param (a+b+1))}
    (lead : ExpectedLeading a b m) (N : ℕ) :
    (∑ S ∈ Δ, N.choose S.card) ≤ filteredHilbert ((Zideal a b).restrictScalars ℂ) N :=
  (minorTestOfExpected lead).lower h N

end SymFun.HookRibbon.Circular.PrefixSignature
