import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Reduced subwords of words of adjacent swaps

A word of adjacent swaps acts on a list of `m + 1` distinct letters from left to right. A
state is a permutation `σ` of the positions, with the letter `σ x` at position `x`, and the
swap `s_i` of the positions `i` and `i + 1` changes `σ` into `σ * s_i`. A word is reduced when
its length equals the inversion count of its output.

A subword of a word uses some of its steps, in order. This module records a subword by a flag
on every letter of the word, and proves the connectivity statement of Lemma 2 of
`bdd_circular_subwords.md` (Codex's notes at `52e4bc7`; the written proof is by GPT Astra 6.3
and is unpublished): two reduced subwords with the same output are joined by exchanges, each
clearing one flag and setting another.

* `inv_mul_adj`: an adjacent swap changes the inversion count by one.
* `RedFrom`: reducedness from an arbitrary state, which passes to both parts of a word.
* `RedFrom.linv`: in a reduced word, two letters that are inverted stay inverted.
* `exists_cross`: if two letters become inverted, some step of the word swaps exactly them.
* `exists_exch`: the exchange of the proof of Lemma 2. If two flaggings have the same output
  and differ at their first letter, which only the reduced one uses, then setting that flag in
  the other and clearing the flag at the later crossing of the same two letters keeps the
  output and the number of set flags.
* `reduced_connected`: the connectivity.

In the grid model of `bdd_circular_subwords.md`, §3, a subword of the word of the empty sites of
a grid is a choice of crossings, and the prescribed sites of a face are left out of the word.
This module is general and does not mention the grids.
-/

namespace SymFun.HookRibbon.Words

open Finset

variable {m : ℕ}

/-- The swap of the adjacent positions `i` and `i + 1` of a list with `m + 1` positions. -/
def adj (i : Fin m) : Equiv.Perm (Fin (m + 1)) := Equiv.swap i.castSucc i.succ

/-- The inversions of a list state `σ`, which has the letter `σ x` at position `x`: the pairs of
positions `x < y` whose letters are in decreasing order. -/
def invSet (σ : Equiv.Perm (Fin (m + 1))) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  univ.filter fun xy => xy.1 < xy.2 ∧ σ xy.2 < σ xy.1

/-- Membership in the inversions. -/
theorem mem_invSet {σ : Equiv.Perm (Fin (m + 1))} {q : Fin (m + 1) × Fin (m + 1)} :
    q ∈ invSet σ ↔ q.1 < q.2 ∧ σ q.2 < σ q.1 := by
  simp [invSet]

/-- The inversion count. -/
def inv (σ : Equiv.Perm (Fin (m + 1))) : ℕ := (invSet σ).card

/-- The position to which the adjacent swap moves a position. -/
theorem adj_val (i : Fin m) (z : Fin (m + 1)) :
    (adj i z).val = if z.val = i.val then i.val + 1 else if z.val = i.val + 1 then i.val
      else z.val := by
  simp only [adj, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [Fin.ext_iff]

/-- The adjacent swap is an involution. -/
@[simp] theorem adj_adj (i : Fin m) (z : Fin (m + 1)) : adj i (adj i z) = z :=
  Equiv.swap_apply_self _ _ _

/-- The adjacent swap keeps the order of every pair of positions other than `i` and `i + 1`. -/
theorem adj_lt_adj_iff (i : Fin m) {x y : Fin (m + 1)}
    (h : ¬ (x.val = i.val ∧ y.val = i.val + 1)) (h' : ¬ (x.val = i.val + 1 ∧ y.val = i.val)) :
    adj i x < adj i y ↔ x < y := by
  rw [Fin.lt_def, Fin.lt_def, adj_val, adj_val]
  split_ifs <;> omega

/-- Two predicates on a finite type that agree outside `T` have filters whose cardinalities
differ by the difference on `T`. -/
theorem card_filter_add_of_eqOn {α : Type*} [Fintype α] [DecidableEq α] {A B : α → Prop}
    [DecidablePred A] [DecidablePred B] (T : Finset α) (h : ∀ q ∉ T, (A q ↔ B q)) :
    (univ.filter B).card + (T.filter A).card = (univ.filter A).card + (T.filter B).card := by
  have hsplit : ∀ P : α → Prop, ∀ [DecidablePred P],
      (univ.filter P).card = (T.filter P).card + ((univ \ T).filter P).card := by
    intro P _
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
      union_sdiff_of_subset (subset_univ T)]
  have hrest : (univ \ T).filter A = (univ \ T).filter B := by
    ext q
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    exact ⟨fun ⟨hq, hA⟩ => ⟨hq, (h q hq).mp hA⟩, fun ⟨hq, hB⟩ => ⟨hq, (h q hq).mpr hB⟩⟩
  rw [hsplit A, hsplit B, hrest]
  omega

/-- **An adjacent swap changes the inversion count by one**: it adds one if the letters at the
two positions were in increasing order and removes one otherwise. -/
theorem inv_mul_adj (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    inv (σ * adj i) + (if σ i.succ < σ i.castSucc then 1 else 0) =
      inv σ + (if σ i.castSucc < σ i.succ then 1 else 0) := by
  set x : Fin (m + 1) := i.castSucc with hx
  set y : Fin (m + 1) := i.succ with hy
  have hxv : x.val = i.val := rfl
  have hyv : y.val = i.val + 1 := rfl
  let f : Fin (m + 1) × Fin (m + 1) ≃ Fin (m + 1) × Fin (m + 1) :=
    Equiv.prodCongr (adj i) (adj i)
  have hre : inv (σ * adj i) =
      (univ.filter fun q : Fin (m + 1) × Fin (m + 1) =>
        adj i q.1 < adj i q.2 ∧ σ q.2 < σ q.1).card := by
    unfold inv
    refine card_equiv f fun q => ?_
    rw [mem_invSet, mem_filter_univ]
    simp [f]
  have key := card_filter_add_of_eqOn (α := Fin (m + 1) × Fin (m + 1))
    (A := fun q : Fin (m + 1) × Fin (m + 1) =>
      q.1 < q.2 ∧ σ q.2 < σ q.1)
    (B := fun q => adj i q.1 < adj i q.2 ∧ σ q.2 < σ q.1) {(x, y), (y, x)} (by
      intro q hq
      simp only [mem_insert, mem_singleton, not_or] at hq
      have h1 : ¬ (q.1.val = i.val ∧ q.2.val = i.val + 1) := fun h =>
        hq.1 (Prod.ext (Fin.ext (h.1.trans hxv.symm)) (Fin.ext (h.2.trans hyv.symm)))
      have h2 : ¬ (q.1.val = i.val + 1 ∧ q.2.val = i.val) := fun h =>
        hq.2 (Prod.ext (Fin.ext (h.1.trans hyv.symm)) (Fin.ext (h.2.trans hxv.symm)))
      rw [adj_lt_adj_iff i h1 h2])
  have hxy : x < y := Fin.castSucc_lt_succ
  have hyx : ¬ y < x := not_lt.mpr hxy.le
  have hne : (x, y) ∉ ({(y, x)} : Finset _) := by
    rw [mem_singleton]
    exact fun h => (ne_of_lt hxy) (congrArg Prod.fst h)
  have hax : adj i x = y := by simp [adj, x, y]
  have hay : adj i y = x := by simp [adj, x, y]
  have hTA : (({(x, y), (y, x)} : Finset _).filter fun q : Fin (m + 1) × Fin (m + 1) =>
      q.1 < q.2 ∧ σ q.2 < σ q.1).card = if σ y < σ x then 1 else 0 := by
    rw [card_filter, sum_insert hne, sum_singleton]
    simp [hxy, hyx]
  have hTB : (({(x, y), (y, x)} : Finset _).filter fun q : Fin (m + 1) × Fin (m + 1) =>
      adj i q.1 < adj i q.2 ∧ σ q.2 < σ q.1).card = if σ x < σ y then 1 else 0 := by
    rw [card_filter, sum_insert hne, sum_singleton]
    simp [hax, hay, hxy, hyx]
  have hinv : inv σ = (univ.filter fun q : Fin (m + 1) × Fin (m + 1) =>
      q.1 < q.2 ∧ σ q.2 < σ q.1).card := rfl
  rw [hre, hinv]
  rw [hTA, hTB] at key
  exact key

/-! ### Flagged words -/

/-- The step of a flagged letter: the adjacent swap if the flag is set, and the identity
otherwise. -/
def step (e : Fin m × Bool) : Equiv.Perm (Fin (m + 1)) := if e.2 then adj e.1 else 1

/-- The output of a flagged word: its steps applied from left to right. -/
def out (L : List (Fin m × Bool)) : Equiv.Perm (Fin (m + 1)) := (L.map step).prod

/-- The empty word has the identity output. -/
@[simp] theorem out_nil : out ([] : List (Fin m × Bool)) = 1 := rfl

/-- The output of a word with a first letter. -/
@[simp] theorem out_cons (e : Fin m × Bool) (L : List (Fin m × Bool)) :
    out (e :: L) = step e * out L := by
  simp [out]

/-- The output of a concatenation is the product of the outputs. -/
@[simp] theorem out_append (L L' : List (Fin m × Bool)) : out (L ++ L') = out L * out L' := by
  simp [out]

/-- The number of set flags. -/
def flags (L : List (Fin m × Bool)) : ℕ := L.countP fun e => e.2

/-- The empty word has no set flags. -/
@[simp] theorem flags_nil : flags ([] : List (Fin m × Bool)) = 0 := rfl

/-- The set flags of a word with a first letter. -/
@[simp] theorem flags_cons (e : Fin m × Bool) (L : List (Fin m × Bool)) :
    flags (e :: L) = flags L + if e.2 then 1 else 0 := by
  simp [flags, List.countP_cons]

/-- The set flags of a concatenation. -/
@[simp] theorem flags_append (L L' : List (Fin m × Bool)) :
    flags (L ++ L') = flags L + flags L' := by
  simp [flags, List.countP_append]

/-- One step raises the inversion count by at most one. -/
theorem inv_mul_step_le (σ : Equiv.Perm (Fin (m + 1))) (e : Fin m × Bool) :
    inv (σ * step e) ≤ inv σ + if e.2 then 1 else 0 := by
  rcases e with ⟨x, _ | _⟩
  · simp [step]
  · have := inv_mul_adj σ x
    simp only [step, ite_true]
    split_ifs at this <;> omega

/-- A flagged word raises the inversion count by at most its number of set flags. -/
theorem inv_mul_out_le (σ : Equiv.Perm (Fin (m + 1))) (L : List (Fin m × Bool)) :
    inv (σ * out L) ≤ inv σ + flags L := by
  induction L generalizing σ with
  | nil => simp
  | cons e L ih =>
    rw [out_cons, ← mul_assoc, flags_cons]
    have h1 := ih (σ * step e)
    have h2 := inv_mul_step_le σ e
    omega

/-- A flagged word is **reduced from** a state `π` if it raises the inversion count by its number
of set flags. From the identity this is the usual notion of a reduced word. -/
def RedFrom (π : Equiv.Perm (Fin (m + 1))) (L : List (Fin m × Bool)) : Prop :=
  inv (π * out L) = inv π + flags L

/-- Both parts of a word reduced from `π` are reduced. -/
theorem RedFrom.append {π : Equiv.Perm (Fin (m + 1))} {A D : List (Fin m × Bool)}
    (h : RedFrom π (A ++ D)) : RedFrom π A ∧ RedFrom (π * out A) D := by
  unfold RedFrom at *
  rw [out_append, ← mul_assoc, flags_append] at h
  have h1 := inv_mul_out_le π A
  have h2 := inv_mul_out_le (π * out A) D
  constructor <;> omega

/-- The tail of a word reduced from `π`. -/
theorem RedFrom.tail {π : Equiv.Perm (Fin (m + 1))} {e : Fin m × Bool} {L : List (Fin m × Bool)}
    (h : RedFrom π (e :: L)) : RedFrom (π * step e) L := by
  have := (RedFrom.append (A := [e]) (D := L) h).2
  simpa using this

/-- A set flag of a reduced word swaps two letters in increasing order. -/
theorem RedFrom.lt {π : Equiv.Perm (Fin (m + 1))} {x : Fin m} {L : List (Fin m × Bool)}
    (h : RedFrom π ((x, true) :: L)) : π x.castSucc < π x.succ := by
  have h1 := (RedFrom.append (A := [(x, true)]) (D := L) h).1
  simp only [RedFrom, out_cons, out_nil, mul_one, step, ite_true, flags_cons, flags_nil] at h1
  have h2 := inv_mul_adj π x
  have hne : π x.castSucc ≠ π x.succ := fun e =>
    (Fin.castSucc_lt_succ (i := x)).ne (π.injective e)
  by_contra hlt
  have hgt : π x.succ < π x.castSucc := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  simp only [hgt, hlt, ite_true, ite_false] at h2
  omega

/-! ### Inversions of letters -/

/-- The letters `a < b` are **inverted** in the state `σ`: `b` stands before `a`. -/
def LInv (σ : Equiv.Perm (Fin (m + 1))) (a b : Fin (m + 1)) : Prop := a < b ∧ σ⁻¹ b < σ⁻¹ a

/-- After the swap of the positions `i` and `i + 1`, a letter stands at the swapped position. -/
theorem inv_mul_adj_apply (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) (c : Fin (m + 1)) :
    (σ * adj i)⁻¹ c = adj i (σ⁻¹ c) := by
  simp [mul_inv_rev, adj, Equiv.swap_inv]

/-- A swap of two letters in increasing order keeps every inverted pair inverted. -/
theorem LInv.mul_adj {σ : Equiv.Perm (Fin (m + 1))} {i : Fin m} {a b : Fin (m + 1)}
    (hσ : σ i.castSucc < σ i.succ) (h : LInv σ a b) : LInv (σ * adj i) a b := by
  refine ⟨h.1, ?_⟩
  rw [inv_mul_adj_apply, inv_mul_adj_apply]
  have hcs : (i.castSucc : Fin (m + 1)).val = i.val := rfl
  have hsu : (i.succ : Fin (m + 1)).val = i.val + 1 := rfl
  refine (adj_lt_adj_iff i ?_ ?_).mpr h.2
  · rintro ⟨h1, h2⟩
    have e1 : σ⁻¹ b = i.castSucc := Fin.ext (h1.trans hcs.symm)
    have e2 : σ⁻¹ a = i.succ := Fin.ext (h2.trans hsu.symm)
    have : σ i.castSucc = b := by rw [← e1]; simp
    have : σ i.succ = a := by rw [← e2]; simp
    exact absurd h.1 (not_lt.mpr (by rw [← ‹σ i.castSucc = b›, ← ‹σ i.succ = a›]; exact hσ.le))
  · rintro ⟨h1, h2⟩
    have := h.2
    rw [Fin.lt_def] at this
    omega

/-- A swap that inverts the letters `a < b` swaps exactly those two letters. -/
theorem LInv.cross {σ : Equiv.Perm (Fin (m + 1))} {i : Fin m} {a b : Fin (m + 1)}
    (h₀ : ¬ LInv σ a b) (h₁ : LInv (σ * adj i) a b) :
    Equiv.swap (σ i.castSucc) (σ i.succ) = Equiv.swap a b := by
  have hcs : (i.castSucc : Fin (m + 1)).val = i.val := rfl
  have hsu : (i.succ : Fin (m + 1)).val = i.val + 1 := rfl
  have hab := h₁.1
  have hpos : σ⁻¹ a < σ⁻¹ b := by
    have hne : σ⁻¹ a ≠ σ⁻¹ b := fun e => hab.ne (σ⁻¹.injective e)
    exact lt_of_le_of_ne (not_lt.mp fun h => h₀ ⟨hab, h⟩) hne
  have h2 := h₁.2
  rw [inv_mul_adj_apply, inv_mul_adj_apply] at h2
  have hcase : (σ⁻¹ b).val = i.val + 1 ∧ (σ⁻¹ a).val = i.val := by
    by_contra hc
    by_cases hd : (σ⁻¹ b).val = i.val ∧ (σ⁻¹ a).val = i.val + 1
    · rw [Fin.lt_def] at hpos
      omega
    · exact absurd ((adj_lt_adj_iff i hd hc).mp h2) (not_lt.mpr hpos.le)
  have ea : σ⁻¹ a = i.castSucc := Fin.ext (hcase.2.trans hcs.symm)
  have eb : σ⁻¹ b = i.succ := Fin.ext (hcase.1.trans hsu.symm)
  have fa : σ i.castSucc = a := by rw [← ea]; simp
  have fb : σ i.succ = b := by rw [← eb]; simp
  rw [fa, fb]

/-- In a word reduced from `π`, inverted letters stay inverted. -/
theorem RedFrom.linv {π : Equiv.Perm (Fin (m + 1))} {L : List (Fin m × Bool)}
    (h : RedFrom π L) {a b : Fin (m + 1)} (hab : LInv π a b) : LInv (π * out L) a b := by
  induction L generalizing π with
  | nil => simpa using hab
  | cons e L ih =>
    rw [out_cons, ← mul_assoc]
    refine ih h.tail ?_
    rcases e with ⟨x, _ | _⟩
    · simpa [step] using hab
    · simpa [step] using LInv.mul_adj h.lt hab

/-- **The crossing of two letters.** If the letters `a < b` are in order in `π` and inverted after
the flagged word `L`, then a set flag of `L` swaps exactly those two letters. -/
theorem exists_cross {π : Equiv.Perm (Fin (m + 1))} {L : List (Fin m × Bool)}
    {a b : Fin (m + 1)} (h₀ : ¬ LInv π a b) (h₁ : LInv (π * out L) a b) :
    ∃ B y C, L = B ++ (y, true) :: C ∧
      π * out B * adj y = Equiv.swap a b * (π * out B) := by
  induction L generalizing π with
  | nil => exact absurd (by simpa using h₁) h₀
  | cons e L ih =>
    rw [out_cons, ← mul_assoc] at h₁
    by_cases h : LInv (π * step e) a b
    · rcases e with ⟨x, _ | _⟩
      · exact absurd (by simpa [step] using h) h₀
      · refine ⟨[], x, L, rfl, ?_⟩
        have hc := LInv.cross h₀ (by simpa [step] using h)
        simp only [out_nil, mul_one]
        rw [adj, Equiv.mul_swap_eq_swap_mul, hc]
    · obtain ⟨B, y, C, hL, hB⟩ := ih h h₁
      refine ⟨e :: B, y, C, by rw [hL]; rfl, ?_⟩
      rw [out_cons, ← mul_assoc]
      exact hB

/-! ### Exchanges -/

/-- The identity state has no inversions. -/
@[simp] theorem inv_one : inv (1 : Equiv.Perm (Fin (m + 1))) = 0 := by
  unfold inv
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro q hq
  rw [mem_invSet] at hq
  exact absurd hq.1 (not_lt.mpr hq.2.le)

/-- Two flagged words differ by an **exchange** when one set flag is cleared and one clear flag
is set. -/
def Exch (L L' : List (Fin m × Bool)) : Prop :=
  ∃ (A B C : List (Fin m × Bool)) (x y : Fin m) (f : Bool),
    L = A ++ (x, f) :: B ++ (y, !f) :: C ∧ L' = A ++ (x, !f) :: B ++ (y, f) :: C

/-- The reverse of an exchange is an exchange. -/
theorem Exch.symm {L L' : List (Fin m × Bool)} (h : Exch L L') : Exch L' L := by
  obtain ⟨A, B, C, x, y, f, rfl, rfl⟩ := h
  exact ⟨A, B, C, x, y, !f, by simp, by simp⟩

/-- An exchange stays an exchange after a common first letter. -/
theorem Exch.cons {L L' : List (Fin m × Bool)} (e : Fin m × Bool) (h : Exch L L') :
    Exch (e :: L) (e :: L') := by
  obtain ⟨A, B, C, x, y, f, rfl, rfl⟩ := h
  exact ⟨e :: A, B, C, x, y, f, by simp, by simp⟩

/-- An exchange keeps the word. -/
theorem Exch.map_fst {L L' : List (Fin m × Bool)} (h : Exch L L') :
    L.map Prod.fst = L'.map Prod.fst := by
  obtain ⟨A, B, C, x, y, f, rfl, rfl⟩ := h
  simp

/-- Chains of exchanges can be reversed. -/
theorem reflTransGen_exch_symm {L L' : List (Fin m × Bool)}
    (h : Relation.ReflTransGen Exch L L') : Relation.ReflTransGen Exch L' L := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

/-- **The exchange step.** Let two flaggings of one word have the same output, the second
reduced from `π`, and differ at the first letter, which only the second uses. Setting the first
flag of the first word and clearing the flag of the later crossing of the same two letters gives
the same output with the same number of set flags. -/
theorem exists_exch {π : Equiv.Perm (Fin (m + 1))} {x : Fin m} {L₀ L₀' : List (Fin m × Bool)}
    (hout : out ((x, false) :: L₀) = out ((x, true) :: L₀'))
    (hred : RedFrom π ((x, true) :: L₀')) :
    ∃ L₁, Exch ((x, false) :: L₀) ((x, true) :: L₁) ∧
      out ((x, true) :: L₁) = out ((x, false) :: L₀) ∧
      flags ((x, true) :: L₁) = flags ((x, false) :: L₀) := by
  set a := π x.castSucc with ha
  set b := π x.succ with hb
  have hab : a < b := hred.lt
  have hlt : (x.castSucc : Fin (m + 1)) < x.succ := Fin.castSucc_lt_succ
  have h₀ : ¬ LInv π a b := by
    rintro ⟨-, h⟩
    simp only [a, b, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
    exact absurd h (not_lt.mpr hlt.le)
  have hσ : π * adj x = Equiv.swap a b * π := Equiv.mul_swap_eq_swap_mul _ _ _
  have h₁ : LInv (π * adj x) a b := by
    refine ⟨hab, ?_⟩
    rw [inv_mul_adj_apply, inv_mul_adj_apply]
    simp only [a, b, Equiv.Perm.inv_def, Equiv.symm_apply_apply, adj, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    exact hlt
  have h₂ : LInv (π * out L₀) a b := by
    have e : π * out L₀ = π * adj x * out L₀' := by
      have := congrArg (π * ·) hout
      simpa [step, mul_assoc] using this
    rw [e]
    exact RedFrom.linv (by simpa [step] using hred.tail) h₁
  obtain ⟨B, y, C, rfl, hB⟩ := exists_cross h₀ h₂
  refine ⟨B ++ (y, false) :: C, ⟨[], B, C, x, y, false, by simp, by simp⟩, ?_, ?_⟩
  · have key : adj x * out B = out B * adj y := by
      refine mul_left_cancel (a := π) ?_
      calc π * (adj x * out B) = Equiv.swap a b * (π * out B) := by
            rw [← mul_assoc, hσ, mul_assoc]
        _ = π * out B * adj y := hB.symm
        _ = π * (out B * adj y) := mul_assoc _ _ _
    simp only [out_cons, out_append, step, ite_true, Bool.false_eq_true, ite_false, one_mul]
    simp only [← mul_assoc]
    rw [key]
  · simp
    omega

/-- Connectivity of reduced flaggings, by induction on the length. -/
theorem connected_aux (n : ℕ) : ∀ (π : Equiv.Perm (Fin (m + 1))) (L L' : List (Fin m × Bool)),
    L.length = n → L.map Prod.fst = L'.map Prod.fst → out L = out L' →
      RedFrom π L → RedFrom π L' → Relation.ReflTransGen Exch L L' := by
  induction n with
  | zero =>
    intro π L L' hn hmap _ _ _
    obtain rfl : L = [] := List.length_eq_zero_iff.mp hn
    obtain rfl : L' = [] := by simpa using hmap.symm
    exact .refl
  | succ n ih =>
    intro π L L' hn hmap hout hred hred'
    obtain ⟨⟨x, f⟩, L₀, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    obtain ⟨⟨x', f'⟩, L₀', rfl⟩ : ∃ e L₀', L' = e :: L₀' := by
      cases L' with
      | nil => simp at hmap
      | cons e L₀' => exact ⟨e, L₀', rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hmap
    obtain ⟨rfl, hmap⟩ := hmap
    simp only [List.length_cons, add_left_inj] at hn
    have same : ∀ (g : Bool) (M M' : List (Fin m × Bool)), M.length = n →
        M.map Prod.fst = M'.map Prod.fst → out ((x, g) :: M) = out ((x, g) :: M') →
          RedFrom π ((x, g) :: M) → RedFrom π ((x, g) :: M') →
            Relation.ReflTransGen Exch ((x, g) :: M) ((x, g) :: M') := by
      intro g M M' hM hMM hoMM hr hr'
      have hoM : out M = out M' := by
        simp only [out_cons] at hoMM
        exact mul_left_cancel hoMM
      exact Relation.ReflTransGen.lift (fun L => (x, g) :: L)
        (fun _ _ (h : Exch _ _) => h.cons _) _ _
        (ih (π * step (x, g)) M M' hM hMM hoM hr.tail hr'.tail)
    have key : ∀ (M M' : List (Fin m × Bool)), M.length = n →
        M.map Prod.fst = M'.map Prod.fst → out ((x, false) :: M) = out ((x, true) :: M') →
          RedFrom π ((x, false) :: M) → RedFrom π ((x, true) :: M') →
            Relation.ReflTransGen Exch ((x, false) :: M) ((x, true) :: M') := by
      intro M M' hM hMM hoMM hr hr'
      obtain ⟨M₁, hex, ho, hfl⟩ := exists_exch hoMM hr'
      have hmap1 : M₁.map Prod.fst = M'.map Prod.fst := by
        have := hex.map_fst
        simp only [List.map_cons, List.cons.injEq, true_and] at this
        rw [← hMM, this]
      have hlen : M₁.length = n := by
        have := congrArg List.length hmap1
        have h2 := congrArg List.length hMM
        simp only [List.length_map] at this h2
        omega
      refine Relation.ReflTransGen.head hex (same true M₁ M' hlen hmap1 ?_ ?_ hr')
      · rw [ho]
        exact hoMM
      · unfold RedFrom at hr ⊢
        rw [ho, hfl]
        exact hr
    cases f <;> cases f'
    · exact same false L₀ L₀' hn hmap hout hred hred'
    · exact key L₀ L₀' hn hmap hout hred hred'
    · have hlen : L₀'.length = n := by
        have := congrArg List.length hmap
        simp only [List.length_map] at this
        omega
      exact reflTransGen_exch_symm (key L₀' L₀ hlen hmap.symm hout.symm hred' hred)
    · exact same true L₀ L₀' hn hmap hout hred hred'

/-- **Connectivity of reduced subwords** (`bdd_circular_subwords.md`, Lemma 2). Two reduced
flaggings of one word with the same output are joined by exchanges, each clearing one set flag
and setting one clear flag. -/
theorem reduced_connected {L L' : List (Fin m × Bool)} (hmap : L.map Prod.fst = L'.map Prod.fst)
    (hout : out L = out L') (hred : inv (out L) = flags L) (hred' : inv (out L') = flags L') :
    Relation.ReflTransGen Exch L L' :=
  connected_aux _ 1 L L' rfl hmap hout (by simpa [RedFrom] using hred)
    (by simpa [RedFrom] using hred')

end SymFun.HookRibbon.Words
