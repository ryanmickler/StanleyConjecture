import StanleyConj.HookRibbonToursGrid
import Mathlib.GroupTheory.Perm.Fin

/-!
# The permutation connecting the ends of joined grid paths

We implement the fixed connections of GPT Astra 6.3,
`mixed_hook_tours.md` at `6a9e64d`, §3 (unpublished) on finite slots.
Their sign will specify how the two open paths close when there are
no cycles made entirely of physical entries.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.Tours

open Equiv Equiv.Perm

/-- A line and a local index of a blank. -/
abbrev Blank (p : ℕ) := Bool × Fin p

/-- The first coordinate distinguishes physical inputs from blanks.
The second and third are the line and the index in that half. -/
abbrev Slot (p : ℕ) := Bool × Blank p

variable {p a b : ℕ}

/-- Coordinates of a slot in the list used by `nextSlot`. -/
def readSlot (z : Slot p) : Bool × ℕ :=
  (z.2.1, (if z.1 then p else 0) + z.2.2.val)

/-- The coordinate lies within the word. -/
theorem read_lt (z : Slot p) : (readSlot z).2 < 2*p := by
  simp only [readSlot]
  split <;> omega

/-- Slots are determined by their coordinates in a joined word. -/
theorem read_injective : Function.Injective (@readSlot p) := by
  rintro ⟨c,s,i⟩ ⟨d,t,j⟩ e
  cases c <;> cases d <;> simp [readSlot,Fin.ext_iff] at e ⊢ <;> omega

/-- Both halves of the joined word have corresponding slots. -/
theorem exists_read (s : Bool) {i : ℕ} (h : i < 2*p) : ∃ z : Slot p, readSlot z = (s,i) := by
  by_cases hi : i < p
  · exact ⟨(false,s,⟨i,hi⟩), by simp [readSlot]⟩
  · exact ⟨(true,s,⟨i-p,by omega⟩), by simp [readSlot]; omega⟩

/-- Number of the blank in the cyclic order of §3. -/
def number (a b : ℕ) (s : Bool) (i : ℕ) : ℕ :=
  if s then if i ≤ b then a+i else (a+b+1)+i
  else if i < a then i else b+1+i

/-- The blank numbers enumerate the `2p` blanks without repetitions. -/
def numbering (a b : ℕ) : Blank (a+b+1) ≃ Fin (2*(a+b+1)) :=
  let f := fun z : Blank (a+b+1) =>
    (⟨number a b z.1 z.2, by unfold number; split_ifs <;> omega⟩ : Fin (2*(a+b+1)))
  Equiv.ofBijective f (by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_,by simp [Blank]⟩
    rintro ⟨s,i⟩ ⟨t,j⟩ e
    have h := congrArg Fin.val e
    cases s <;> cases t <;> simp [f,number,Fin.ext_iff] at h ⊢ <;>
      split_ifs at h <;> omega)

/-- The permutation taking a blank to its cyclic successor. -/
def advance (a b : ℕ) : Perm (Blank (a+b+1)) :=
  (numbering a b).symm.permCongr (finRotate _)

/-- The blank permutation has negative sign since its single cycle is even in length. -/
theorem sign_advance (a b : ℕ) : sign (advance a b) = -1 := by
  rw [advance,sign_permCongr,sign_finRotate,show 2*(a+b+1)-1 = 2*(a+b)+1 by omega,
    pow_succ,pow_mul]
  simp

/-- Under the numbering a step increments the number, wrapping the last to zero. -/
theorem number_advance (z : Blank (a+b+1)) :
    number a b (advance a b z).1 (advance a b z).2 =
      if number a b z.1 z.2 + 1 = 2*(a+b+1) then 0 else number a b z.1 z.2 + 1 := by
  change ((numbering a b) (advance a b z)).val =
    if (numbering a b z).val + 1 = 2*(a+b+1) then 0 else (numbering a b z).val + 1
  have h : numbering a b (advance a b z) = finRotate _ (numbering a b z) :=
    (numbering a b).apply_symm_apply _
  rw [h]
  generalize numbering a b z = w
  suffices aux : ∀ {m} (i : Fin m), (finRotate m i).val =
      if i.val + 1 = m then 0 else i.val + 1 from aux w
  rintro (_|m) i
  · exact Fin.elim0 i
  · rw [coe_finRotate]
    simp [Fin.ext_iff]

/-- The explicit successor used by the grid is the same cyclic permutation. -/
theorem advance_eq (a b : ℕ) (z : Blank (a+b+1)) :
    ((advance a b z).1,(advance a b z).2.val) = nextBlank a b z.1 z.2 := by
  generalize he : nextBlank a b z.1 z.2 = w
  have h : w.2 < a+b+1 ∧ number a b w.1 w.2 =
      if number a b z.1 z.2 + 1 = 2*(a+b+1) then 0 else number a b z.1 z.2 + 1 := by
    rw [← he]
    obtain ⟨s,i⟩ := z
    clear he
    cases s <;> simp [nextBlank] <;> split_ifs <;>
      simp [number,firstBlank] at * <;> (try split_ifs at *) <;> omega
  have e : advance a b z = (w.1,⟨w.2,h.1⟩) :=
    (numbering a b).injective (Fin.ext ((number_advance z).trans h.2.symm))
  rw [e]

/-- The two extra blank positions are transposed before advancing. -/
def extras (a b : ℕ) : Perm (Blank (a+b+1)) :=
  Equiv.swap (false,⟨a,by omega⟩) (true,⟨b,by omega⟩)

/-- On a physical position the prescribed connection switches lines. -/
def switchLine (p : ℕ) : Perm (Blank p) :=
  Equiv.prodCongrLeft fun _ => Equiv.swap false true

/-- The connection first exchanges the two halves. It switches the line
on physical inputs and advances the blanks after transposing the extras. -/
def connection (a b : ℕ) : Perm (Slot (a+b+1)) :=
  (Equiv.prodCongrRight fun c : Bool => if c then switchLine (a+b+1)
    else advance a b * extras a b) * (Equiv.prodCongrLeft fun _ => Equiv.swap false true)

/-- The fixed connection permutation has sign `(-1)^p`. -/
theorem sign_connection (a b : ℕ) : sign (connection a b) = (-1)^(a+b+1) := by
  have hs : sign (switchLine (a+b+1)) = (-1)^(a+b+1) := by
    rw [switchLine, sign_prodCongrLeft]
    simp [sign_swap (show false ≠ true by decide)]
  have he : sign (extras a b) = -1 := sign_swap (by simp)
  rw [connection, map_mul, sign_prodCongrRight, sign_prodCongrLeft]
  simp [hs,he,sign_advance,Blank,sign_swap (show false ≠ true by decide),
    pow_mul]

/-- The finite permutation implements the actual connections, including
the step between open paths. -/
theorem read_connection (a b : ℕ) (z : Slot (a+b+1)) :
    readSlot (connection a b z) = connect a b (readSlot z).1 (readSlot z).2 := by
  obtain ⟨c,s,i⟩ := z
  cases c
  · have h := i.isLt
    cases s <;> simp [connection,readSlot,connect,switchLine,h]
  · have eq : readSlot (connection a b (true,s,i)) =
        nextBlank a b (extras a b (s,i)).1 (extras a b (s,i)).2 := by
      simpa [connection,readSlot] using advance_eq a b (extras a b (s,i))
    rw [eq]
    cases s <;> simp [readSlot,connect,extras,Equiv.swap_apply_def,Fin.ext_iff] <;>
      split_ifs <;> simp_all <;> omega

end SymFun.HookRibbon.Circular.Tours
