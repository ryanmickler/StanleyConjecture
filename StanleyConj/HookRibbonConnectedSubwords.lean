import StanleyConj.HookRibbonWords

/-!
# Deleting crossings in flagged words

We use the conventions of `HookRibbonWords`. A permutation sends each position to the
letter there. Thus prepending a swap to a word exchanges two *names* in its output.

The source is GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished, `bdd_circular_subwords.md` at `52e4bc7`, §2, Lemmas 2 and 3.
`LInv.exists_delete` proves the deletion assertion even for an unreduced flagging.
`exists_reduced_clearing` uses deletion to keep the output and clear flags until the word
is reduced. This allows the induction for prescribed blocks to use arbitrary subwords.
-/

namespace SymFun.HookRibbon.Words

variable {m : ℕ} {i : Fin m} {σ : Equiv.Perm (Fin (m + 1))}
  {a b : Fin (m + 1)} {L : List (Fin m × Bool)} {w : List (Fin m)}

/-- Renaming two consecutive letters twice restores the original order. -/
@[simp] theorem adj_mul_adj_mul (i : Fin m) (σ : Equiv.Perm (Fin (m + 1))) :
    adj i * (adj i * σ) = σ := by
  rw [← mul_assoc, adj, Equiv.swap_mul_self, one_mul]

/-- An inversion of positions for a permutation gives an inversion of letters for its inverse. -/
theorem inv_inverse (σ : Equiv.Perm (Fin (m + 1))) : inv σ⁻¹ = inv σ := by
  refine Finset.card_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr σ⁻¹ σ⁻¹)) ?_
  intro q
  rw [mem_invSet, mem_invSet]
  simp [Equiv.Perm.inv_def, and_comm]

/-- Prepending a swap adds one inversion when the two names occur in increasing order. -/
theorem inv_adj_mul_of_lt (h : σ⁻¹ i.castSucc < σ⁻¹ i.succ) :
    inv (adj i * σ) = inv σ + 1 := by
  rw [← inv_inverse (adj i * σ), mul_inv_rev, show (adj i)⁻¹ = adj i from Equiv.swap_inv ..]
  simpa only [h, not_lt.mpr h.le, ite_true, ite_false, inv_inverse, Nat.add_zero] using inv_mul_adj σ⁻¹ i

/-- Deleting a crossing of an inverted pair means clearing just one set flag. This
exchanges the two letters at the output, even if other pairs cross more than once. -/
theorem LInv.exists_delete (h : LInv (out L) a b) :
    ∃ B i C, L = B ++ (i, true) :: C ∧
      out (B ++ (i, false) :: C) = Equiv.swap a b * out L := by
  have h₀ : ¬ LInv 1 a b := by
    rintro ⟨hab, hba⟩
    exact hab.not_gt (by simpa using hba)
  obtain ⟨B, i, C, rfl, he⟩ := exists_cross (L := L) h₀ (by simpa using h)
  simp only [one_mul] at he
  refine ⟨B, i, C, rfl, ?_⟩
  simp only [out_append, out_cons, step, Bool.false_eq_true, ite_false, one_mul, ite_true]
  rw [← mul_assoc (out B) (adj i), he, ← mul_assoc, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- Lemma 2, the reduced deletion used in §5. If exchanging the inverted pair lowers the
inversion count by one, clearing its crossing in any reduced realization gives a reduced
realization of the shorter output. -/
theorem LInv.exists_reduced_delete (h : LInv (out L) a b) (hr : inv (out L) = flags L)
    (hd : inv (Equiv.swap a b * out L) + 1 = inv (out L)) :
    ∃ B i C, L = B ++ (i, true) :: C ∧
      out (B ++ (i, false) :: C) = Equiv.swap a b * out L ∧
      inv (out (B ++ (i, false) :: C)) = flags (B ++ (i, false) :: C) := by
  obtain ⟨B, i, C, rfl, ho⟩ := h.exists_delete
  refine ⟨B, i, C, rfl, ho, ?_⟩
  rw [ho]
  rw [hr] at hd
  simp only [flags_append, flags_cons, Bool.false_eq_true, ite_false, ite_true] at hd ⊢
  omega

/-- `Clears L' L` means that `L'` can be obtained from `L` by clearing some set flags,
without changing the underlying word or setting any new flags. -/
def Clears (L' L : List (Fin m × Bool)) : Prop :=
  List.Forall₂ (fun e' e => e'.1 = e.1 ∧ (e'.2 = true → e.2 = true)) L' L

/-- Clearing a further flag still gives a subword of the original flagging. -/
theorem Clears.delete {B C : List (Fin m × Bool)}
    (h : Clears (B ++ (i, true) :: C) L) : Clears (B ++ (i, false) :: C) L := by
  induction B generalizing L with
  | nil =>
    cases h with
    | cons he ht => exact .cons ⟨he.1, by simp⟩ ht
  | cons e B ih =>
    cases h with
    | cons he ht => exact .cons he (ih ht)

/-- Clearing flags leaves the list of available steps unchanged. -/
theorem Clears.map_fst {L' : List (Fin m × Bool)} (h : Clears L' L) :
    L'.map Prod.fst = L.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons he _ ih => simp only [List.map_cons, he.1, ih]

/-- Every flagging has a reduced subword with the same output. Reduce the suffix first.
If the first step would undo an inversion of that suffix, clear both the first flag and
the flag at the crossing in the reduced suffix. -/
theorem exists_reduced_clearing (L : List (Fin m × Bool)) :
    ∃ L', Clears L' L ∧ out L' = out L ∧ inv (out L') = flags L' := by
  induction L with
  | nil => exact ⟨[], .nil, rfl, inv_one⟩
  | cons e L ih =>
    obtain ⟨R, hc, ho, hr⟩ := ih
    rcases e with ⟨i, _ | _⟩
    · exact ⟨(i, false) :: R, .cons ⟨rfl, id⟩ hc, by simp [ho], by simp [step, hr]⟩
    have hne : (out R)⁻¹ i.castSucc ≠ (out R)⁻¹ i.succ :=
      (out R)⁻¹.injective.ne Fin.castSucc_lt_succ.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i, true) :: R, .cons ⟨rfl, id⟩ hc, by simp [ho],
        by simp [step, inv_adj_mul_of_lt hlt, hr]⟩
    have hi : LInv (out R) i.castSucc i.succ := ⟨Fin.castSucc_lt_succ, hgt⟩
    obtain ⟨B, j, C, rfl, he⟩ := hi.exists_delete
    change _ = adj i * _ at he
    refine ⟨(i, false) :: (B ++ (j, false) :: C), .cons ⟨rfl, by simp⟩ hc.delete, ?_, ?_⟩
    · rw [out_cons, he, ho, out_cons]
      simp [step]
    · have hdrop := inv_adj_mul_of_lt (i := i)
        (σ := adj i * out (B ++ (j, true) :: C)) (by
          simpa [mul_inv_rev, adj, Equiv.swap_inv] using hgt)
      rw [adj_mul_adj_mul, hr, ← he] at hdrop
      rw [out_cons, show step (i, false) = 1 from rfl, one_mul]
      simp only [flags_cons, flags_append, Bool.false_eq_true, ite_false, ite_true] at hdrop ⊢
      omega

/-- `Attains w σ` says that some flagging of the word `w` has output `σ`. -/
def Attains (w : List (Fin m)) (σ : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∃ L, L.map Prod.fst = w ∧ out L = σ

/-- `ReducedAttains w σ` requires a reduced flagging, as in `reduced_connected`. -/
def ReducedAttains (w : List (Fin m)) (σ : Equiv.Perm (Fin (m + 1))) : Prop :=
  ∃ L, L.map Prod.fst = w ∧ out L = σ ∧ inv (out L) = flags L

/-- The sets of attainable and reduced subword outputs agree. -/
theorem reducedAttains_iff : ReducedAttains w σ ↔ Attains w σ := by
  constructor
  · rintro ⟨L, hw, ho, -⟩
    exact ⟨L, hw, ho⟩
  · rintro ⟨L, hw, ho⟩
    obtain ⟨R, hc, he, hr⟩ := exists_reduced_clearing L
    exact ⟨R, hc.map_fst.trans hw, he.trans ho, hr⟩

/-- The empty subword is the only subword of the empty word. -/
@[simp] theorem attains_nil : Attains [] σ ↔ σ = 1 := by
  simp only [Attains, List.map_eq_nil_iff, exists_eq_left, out_nil, eq_comm (a := σ)]

/-- At the first step one may skip or rename the two consecutive letters in the output
of the suffix. -/
theorem attains_cons : Attains (i :: w) σ ↔ Attains w σ ∨ Attains w (adj i * σ) := by
  constructor
  · rintro ⟨L, hw, rfl⟩
    obtain ⟨⟨j, f⟩, R, rfl, rfl, hr⟩ := List.map_eq_cons_iff.mp hw
    cases f
    · exact .inl ⟨R, hr, by simp [step]⟩
    · exact .inr ⟨R, hr, by simp [step]⟩
  · rintro (⟨L, hw, ho⟩ | ⟨L, hw, ho⟩)
    · exact ⟨(i, false) :: L, by simp [hw], by simp [step, ho]⟩
    · exact ⟨(i, true) :: L, by simp [hw], by simp [step, ho]⟩

/-- The attainable outputs are closed under exchanging any inverted pair of letters. -/
theorem Attains.swap (hw : Attains w σ) (hi : LInv σ a b) :
    Attains w (Equiv.swap a b * σ) := by
  obtain ⟨L, hL, rfl⟩ := hw
  obtain ⟨B, j, C, rfl, he⟩ := hi.exists_delete
  exact ⟨B ++ (j, false) :: C, by simpa using hL, he⟩

end SymFun.HookRibbon.Words
