import StanleyConj.HookRibbonResidualTour
import StanleyConj.HookRibbonToursExits

/-!
# The residual tour is odd

For positive ranks and `p = a+b` the tour of `residual_tour.md`,
§2 at `3424741`, has a different connection at the two extra blanks
from the ordinary tour. We use the cyclic successor on all `2p` blanks
without first transposing the extras. The connection thus changes
sign compared with the ordinary case. The number of contacts in
a facet also changes by one. The full permutation is still odd.

This gives a parity proof of the single circuit assertion in place
of the Euler characteristic calculation in Lemma 2, once the two
single-line exit statements are known. The position permutation
and the result on the absence of a closed physical orbit are shared
with the ordinary calculation.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours.Residual

open Equiv Equiv.Perm Finset

variable {a b : ℕ}

/-- A blank number in the list of §2. The two extra blanks have
numbers `a+b` on the second side and `a+b+1` on the first. -/
def number (a b : ℕ) (s : Bool) (i : ℕ) : ℕ :=
  if s then if i ≤ b then a+i else a+b+i
  else if i < a then i else b+1+i

/-- The six consecutive blocks enumerate every blank once. -/
def numbering (ha : 0 < a) (hb : 0 < b) : Blank (a+b) ≃ Fin (2*(a+b)) :=
  let f := fun z : Blank (a+b) =>
    (⟨number a b z.1 z.2, by unfold number; split_ifs <;> omega⟩ : Fin (2*(a+b)))
  Equiv.ofBijective f (by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_,by simp [Blank]⟩
    rintro ⟨s,i⟩ ⟨t,j⟩ e
    have h := congrArg Fin.val e
    cases s <;> cases t <;> simp [f,number,Fin.ext_iff] at h ⊢ <;>
      split_ifs at h <;> omega)

/-- Cyclic successor of the blank slots. -/
def advance (ha : 0 < a) (hb : 0 < b) : Perm (Blank (a+b)) :=
  (numbering ha hb).symm.permCongr (finRotate _)

/-- The cycle on the `2p` blanks has odd sign. -/
theorem sign_advance (ha : 0 < a) (hb : 0 < b) : sign (advance ha hb) = -1 := by
  rw [advance,sign_permCongr,sign_finRotate,show 2*(a+b)-1 = 2*(a+b-1)+1 by omega,
    pow_succ,pow_mul]
  simp

/-- The slot number increments by one, with wraparound to zero. -/
theorem number_advance (ha : 0 < a) (hb : 0 < b) (z : Blank (a+b)) :
    number a b (advance ha hb z).1 (advance ha hb z).2 =
      if number a b z.1 z.2 + 1 = 2*(a+b) then 0 else number a b z.1 z.2 + 1 := by
  change ((numbering ha hb) (advance ha hb z)).val =
    if (numbering ha hb z).val + 1 = 2*(a+b) then 0 else (numbering ha hb z).val + 1
  have h : numbering ha hb (advance ha hb z) = finRotate _ (numbering ha hb z) :=
    (numbering ha hb).apply_symm_apply _
  rw [h]
  generalize numbering ha hb z = w
  suffices aux : ∀ {m} (i : Fin m), (finRotate m i).val =
      if i.val + 1 = m then 0 else i.val + 1 from aux w
  rintro (_|m) i
  · exact Fin.elim0 i
  · rw [coe_finRotate]
    simp [Fin.ext_iff]

/-- The explicit residual successor agrees with the cyclic permutation. -/
theorem advance_eq (ha : 0 < a) (hb : 0 < b) (z : Blank (a+b)) :
    ((advance ha hb z).1,(advance ha hb z).2.val) = residualNextBlank a b z.1 z.2 := by
  generalize he : residualNextBlank a b z.1 z.2 = w
  have h : w.2 < a+b ∧ number a b w.1 w.2 =
      if number a b z.1 z.2 + 1 = 2*(a+b) then 0 else number a b z.1 z.2 + 1 := by
    rw [← he]
    obtain ⟨s,i⟩ := z
    clear he
    cases s <;> simp [residualNextBlank] <;> split_ifs <;>
      simp [number] at * <;> (try split_ifs at *) <;> omega
  have e : advance ha hb z = (w.1,⟨w.2,h.1⟩) :=
    (numbering ha hb).injective (Fin.ext ((number_advance ha hb z).trans h.2.symm))
  rw [e]

/-- Physical inputs change side and blanks advance in their own list. -/
def connection (ha : 0 < a) (hb : 0 < b) : Perm (Slot (a+b)) :=
  (Equiv.prodCongrRight fun c : Bool => if c then switchLine (a+b)
    else advance ha hb) * (Equiv.prodCongrLeft fun _ => Equiv.swap false true)

/-- The connection has one extra negative sign from the cyclic blank list. -/
theorem sign_connection (ha : 0 < a) (hb : 0 < b) :
    sign (connection ha hb) = -((-1)^(a+b)) := by
  have hs : sign (switchLine (a+b)) = (-1)^(a+b) := by
    rw [switchLine, sign_prodCongrLeft]
    simp [sign_swap (show false ≠ true by decide)]
  rw [connection, map_mul, sign_prodCongrRight, sign_prodCongrLeft]
  simp [hs,sign_advance,Blank,sign_swap (show false ≠ true by decide),pow_mul]

/-- Reading the connection in the joined grid gives exactly the
physical input rule and blank successor of `residualGrid`. -/
theorem read_connection (ha : 0 < a) (hb : 0 < b) (z : Slot (a+b)) :
    readSlot (connection ha hb z) = residualConnect a b (readSlot z).1 (readSlot z).2 := by
  obtain ⟨c,s,i⟩ := z
  cases c
  · have h := i.isLt
    cases s <;> simp [connection,readSlot,residualConnect,switchLine,h]
  · simpa [connection,readSlot,residualConnect] using advance_eq ha hb (s,i)

/-- One word followed by the residual connection. -/
def nextSlot (a b : ℕ) (F : Finset (Site (a+b))) (w : Bool × ℕ) : Bool × ℕ :=
  residualConnect a b w.1 (pos F w.1 (length (a+b)) w.2)

/-- The `p²` contacts and the connection give total sign
`(-1)^(p²+p+1) = -1`, independently of any exit assertions. -/
theorem odd_slot_perm (ha : 0 < a) (hb : 0 < b)
    {F : Finset (Site (a+b))} (hf : F ∈ residualFacets a b) :
    ∃ σ : Perm (Slot (a+b)), sign σ = -1 ∧ ∀ z,
      readSlot (σ z) = nextSlot a b F (readSlot z) := by
  obtain ⟨σ,hs,es⟩ := joined_perm F
  refine ⟨connection ha hb * σ,?_,?_⟩
  · rw [map_mul,sign_connection,hs,neg_mul,← pow_add,residual_card hf]
    have h := two_mul_choose_two_add (a+b)
    have e : a+b + (a+b)^2 = 2*((a+b).choose 2 + (a+b)) := by
      rw [sq]
      omega
    rw [e,pow_mul]
    simp
  · intro z
    rw [mul_apply,read_connection,es]
    rfl

end SymFun.HookRibbon.Circular.Tours.Residual
