import StanleyConj.HookRibbonConnectedLabels
import StanleyConj.HookRibbonConnectedRecord

/-!
# Encoding the two square sweeps with prescribed contacts

GPT Astra 6.3, *Connectivity for a fixed matching in the hook degeneration*,
unpublished `bdd_circular_subwords.md` at `52e4bc7`, §§3 and 5. We omit
prescribed contacts from each square word. Other contacts have clear flags.
In the convention of `Words`, the inverse output sends an input to its final
position, so it agrees with the forward sweep.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Finset Equiv

variable {p n a b : ℕ} {C D : Decisions}

/-- Contact decisions that keep every prescribed site. -/
def Keeps (P : Finset (LSite p)) (C : Decisions) : Prop :=
  ∀ c t, contactAt P c t → C c t

/-- Every superset of the prescribed sites keeps their contacts. -/
theorem keeps_of_subset {P S : Finset (LSite p)} (hp : P ⊆ S) : Keeps P (contactAt S) := by
  intro c t
  simp only [contactAt, decide_eq_true_eq]
  rintro ⟨z, hz, rfl, rfl⟩
  exact ⟨z, hp hz, rfl, rfl⟩

/-- The triangular sites of any decisions keeping the prescribed contacts
include the prescribed sites. -/
theorem Keeps.subset {P : Finset (LSite p)} (h : Keeps P C) : P ⊆ sites p C := by
  intro z hz
  apply mem_sites.mpr
  apply h
  exact mem_sites.mp (by rwa [sites_contactAt])

/-- Index of the adjacent swap in a square of side `n+1`, extended by zero
after the last cell. -/
def swapIndex (n t : ℕ) : Fin (n+1+n) :=
  if h : t < (n+1)*(n+1) then
    ⟨lower (n+1) t, by
      have := lower_bound (p := n+1) (t := t) (by unfold Tours.length; omega)
      omega⟩
  else ⟨0, by omega⟩

/-- The swap at a grid time uses the lower of the two positions in the sweep. -/
theorem swapIndex_val {t : ℕ} (h : t < (n+1)*(n+1)) :
    (swapIndex n t).val = lower (n+1) t := by simp [swapIndex, h]

/-- Times strictly before `t` outside the prescribed contacts in colour `c`. -/
def times (P : Finset (LSite p)) (c : Bool) (t : ℕ) :=
  (List.range t).filter fun k => !contactAt P c k

/-- The available times are exactly the indices of the unprescribed cells. -/
@[simp] theorem mem_times {P : Finset (LSite p)} {c : Bool} {k t : ℕ} :
    k ∈ times P c t ↔ k < t ∧ contactAt P c k = false := by simp [times]

variable {P S : Finset (LSite (n+1))}

/-- The flagged word for an initial part of one square. -/
def trace (P : Finset (LSite (n+1))) (C : Decisions) (c : Bool) (t : ℕ) :=
  record (swapIndex n) (C c) (times P c t)

/-- Append the new step unless the contact was prescribed. -/
theorem trace_succ (P : Finset (LSite (n+1))) (C : Decisions) (c : Bool) (t : ℕ) :
    trace P C c (t+1) = if contactAt P c t then trace P C c t
      else trace P C c t ++ [(swapIndex n t, !C c t)] := by
  cases h : contactAt P c t <;> simp [trace, times, record, List.range_succ, h]

/-- Inverting the subword output gives the actual position of each input.
Every prescribed contact must be kept since it has no letter in the word. -/
theorem trace_out (h : Keeps P C) (c : Bool) (t : ℕ) (ht : t ≤ (n+1)*(n+1))
    (x : Fin (n+1+n+1)) :
    ((out (trace P C c t))⁻¹ x).val = run (n+1) C c t x.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    specialize ih (by omega)
    rw [trace_succ, run]
    cases hp : contactAt P c t
    · cases hc : C c t
      · simp only [Bool.false_eq_true, ite_false, out_append, out_cons, Words.step,
          Bool.not_false, ite_true, out_nil, mul_one, inv_mul_adj_apply, adj_val,
          swapIndex_val (n := n) (t := t) ht, ih, trans_apply, swap_apply_def]
      · simpa only [Bool.false_eq_true, ite_false, out_append, out_cons, Words.step,
          Bool.not_true, ite_true, out_nil, mul_one] using ih
    · simpa only [h c t hp, ite_true] using ih

/-- The two complete square words, with one block of each colour in each word. -/
def pair (P : Finset (LSite (n+1))) (C : Decisions) : FlagPair n n :=
  (trace P C false ((n+1)*(n+1)), trace P C true ((n+1)*(n+1)))

/-- Both underlying words depend only on the prescribed sites. -/
theorem pair_map (P : Finset (LSite (n+1))) (C D : Decisions) :
    (pair P C).1.map Prod.fst = (pair P D).1.map Prod.fst ∧
    (pair P C).2.map Prod.fst = (pair P D).2.map Prod.fst := by
  simp [pair, trace]

/-- Realize any two flaggings of these words by contact decisions in the
squares. We may still have contacts outside the triangles at this stage. -/
theorem exists_pair {q : FlagPair n n}
    (ha : q.1.map Prod.fst = (pair P C).1.map Prod.fst)
    (hb : q.2.map Prod.fst = (pair P C).2.map Prod.fst) :
    ∃ D, Keeps P D ∧ pair P D = q := by
  simp only [pair, trace, record_map] at ha hb
  obtain ⟨L, hl, el⟩ := exists_record _ (List.nodup_range.filter _) ha
  obtain ⟨R, hr, er⟩ := exists_record _ (List.nodup_range.filter _) hb
  refine ⟨fun c => if c then R else L, ?_, Prod.ext el er⟩
  intro c t ht
  cases c
  · apply hl
    simp [ht]
  · apply hr
    simp [ht]

/-- Matching the exits of a support allows the flagging to be read back
exactly from triangular sites. -/
theorem pair_sites (P : Finset (LSite (n+1))) (h : Matches S C)
    (hs : S ∈ supports (n+1) a b) :
    pair P (contactAt (sites (n+1) C)) = pair P C := by
  have eq (c : Bool) : trace P (contactAt (sites (n+1) C)) c ((n+1)*(n+1)) =
      trace P C c ((n+1)*(n+1)) := by
    apply List.map_congr_left
    intro t ht
    rw [h.contact_sites hs c (mem_times.mp ht).1]
  exact Prod.ext (eq false) (eq true)

/-- Each cell before time `t` contributes either one set flag or one contact. -/
theorem trace_count (hp : P ⊆ S) (c : Bool) (t : ℕ) :
    flags (trace P (contactAt S) c t) + contacts S c t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have step : contacts S c (t+1) = contacts S c t + (contactAt S c t).toNat :=
      sum_range_succ _ _
    rw [trace_succ, step]
    cases h : contactAt P c t
    · cases contactAt S c t <;> simp <;> omega
    · rw [keeps_of_subset hp c t h]
      simp
      omega

/-- Total crossing count and support size are complementary in the two squares. -/
theorem pair_count (hp : P ⊆ S) :
    flags (pair P (contactAt S)).1 + flags (pair P (contactAt S)).2 + S.card =
      2*((n+1)*(n+1)) := by
  have total : contacts S false ((n+1)*(n+1)) + contacts S true ((n+1)*(n+1)) = S.card := by
    rw [contacts_eq, contacts_eq, add_comm]
    simpa using card_filter_add_card_filter_not (s := S) (fun x => x.col = true)
  have := trace_count hp false ((n+1)*(n+1))
  have := trace_count hp true ((n+1)*(n+1))
  simp only [pair]
  omega

end SymFun.HookRibbon.Circular.Connected
