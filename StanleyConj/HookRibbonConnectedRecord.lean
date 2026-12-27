import StanleyConj.HookRibbonConnectedCoupling

/-!
# Labelling the steps of a subword by their sites

For §5 of GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, recover the actual sites of an
exchange. Steps have distinct time indices, even when their adjacent swap indices
coincide. Contacts are the clear flags. The available steps omit prescribed contacts.
-/

namespace SymFun.HookRibbon.Words

variable {α : Type*} {m : ℕ} {L R : List (Fin m × Bool)}

/-- Record the swaps available at the listed times, setting the crossing flag
at exactly the times that are not contacts. -/
def record (f : α → Fin m) (C : α → Bool) (ts : List α) :=
  ts.map fun t => (f t, !C t)

/-- The underlying word depends only on the ordered list of available times. -/
@[simp] theorem record_map (f : α → Fin m) (C : α → Bool) (ts : List α) :
    (record f C ts).map Prod.fst = ts.map f := by simp [record, Function.comp_def]

/-- Any flagging of the time-ordered word is obtained by choosing contacts, with
all omitted steps made contacts. The solution requires only distinct times. -/
theorem exists_record [DecidableEq α] (f : α → Fin m) {ts : List α} (ht : ts.Nodup)
    (hw : L.map Prod.fst = ts.map f) :
    ∃ C, (∀ t ∉ ts, C t = true) ∧ record f C ts = L := by
  induction ts generalizing L with
  | nil =>
    have he : L = [] := by simpa using hw
    exact ⟨fun _ => true, fun _ _ => rfl, he.symm⟩
  | cons t ts ih =>
    rw [List.map_cons] at hw
    obtain ⟨⟨i,b⟩,R,rfl,hi,hR⟩ := List.map_eq_cons_iff.mp hw
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp ht
    obtain ⟨C,hc,he⟩ := ih ht hR
    let D := fun a => if a = t then !b else C a
    refine ⟨D, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, not_or] at ha
      simp [D, ha.1, hc a ha.2]
    · have htail : record f D ts = R := by
        rw [← he]
        apply List.map_congr_left
        intro a ha
        have hne : a ≠ t := fun h => hn (h ▸ ha)
        simp [D, hne]
      change i = f t at hi
      change (f t, !D t) :: record f D ts = _
      simp [htail, hi, D]

/-- Number of positions at which the first flag is clear and the second set. -/
def lost (L R : List (Fin m × Bool)) : ℕ :=
  (L.zip R).countP fun z => !z.1.2 && z.2.2

/-- Aligned prefixes allow the number of lost contacts to be added. -/
theorem lost_append {A B : List (Fin m × Bool)} (h : A.length = B.length) :
    lost (A ++ L) (B ++ R) = lost A B + lost L R := by
  rw [lost, List.zip_append h, List.countP_append]
  rfl

/-- A common segment contains no lost contact. -/
@[simp] theorem lost_self (L : List (Fin m × Bool)) : lost L L = 0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold lost at *
    simp [ih]

/-- Exchanging two flags loses one and only one contact. -/
theorem Exch.lost (h : Exch L R) : lost L R = 1 := by
  obtain ⟨A,B,C,i,j,f,rfl,rfl⟩ := h
  rw [lost_append (by simp), lost_append rfl, lost_self]
  have hb := lost_self B
  have hc := lost_self C
  unfold lost at *
  cases f <;> simp [hb, hc]

/-- Count lost contacts using the actual indices, independently of the swap names. -/
theorem lost_record (f : α → Fin m) (C D : α → Bool) (ts : List α) :
    lost (record f C ts) (record f D ts) = (ts.filter fun t => C t && !D t).length := by
  rw [← List.countP_eq_length_filter]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold lost record at *
    simp only [List.map_cons, List.zip_cons_cons, List.countP_cons, Bool.not_not, ih]

/-- Any two lost contacts in a single exchange have the same time index. -/
theorem lost_unique {f : α → Fin m} {C D : α → Bool} {ts : List α}
    (h : Exch (record f C ts) (record f D ts))
    {x y : α} (hx : x ∈ ts) (hy : y ∈ ts) (hc : C x) (hd : D x = false)
    (hc' : C y) (hd' : D y = false) : x = y := by
  have he := h.lost
  rw [lost_record, List.length_eq_one_iff] at he
  obtain ⟨z,hz⟩ := he
  have uniq (t : α) (ht : t ∈ ts) (h₁ : C t) (h₂ : D t = false) : t = z := by
    apply List.eq_of_mem_singleton
    rw [← hz]
    exact List.mem_filter.mpr ⟨ht, by simp [h₁, h₂]⟩
  exact (uniq _ hx hc hd).trans (uniq _ hy hc' hd').symm

end SymFun.HookRibbon.Words
