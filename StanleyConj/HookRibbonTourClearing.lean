import StanleyConj.HookRibbonTourRestore

/-!
# Clearing flags and prescribing sites

For the two squares of `mixed_hook_tours.md` at `6a9e64d`, §6,
an intermediate flagging can be read as a new prescribed set
whenever a further clearing of its flags gives a genuine support.
This rules out omissions in the parts of the squares outside the
two triangles. It applies to ordinary and residual ranks alike.
-/

namespace SymFun.HookRibbon.Circular.Connected

open Tours Words Words.TourHecke Equiv Finset

variable {n : ℕ} {P S T : Finset (LSite (n+1))} {C D : Decisions}
  {A B : List (Fin (n+1+n) × Bool)}

/-- A cleared flag in a list of comparisons is a contact. Thus
every previous contact on that list is still present. -/
theorem clears_record {m : ℕ} {f : ℕ → Fin m} {u v : ℕ → Bool} {ts : List ℕ}
    (h : Clears (record f u ts) (record f v ts)) {t : ℕ} (ht : t ∈ ts) (hv : v t) :
    u t := by
  rw [Clears,record,record,List.forall₂_map_left_iff,List.forall₂_map_right_iff,
    List.forall₂_same] at h
  have e : (!u t) = true → (!v t) = true := (h t ht).2
  simpa [hv] using e

/-- When all contacts in the available cells are contacts of a site
set, their restriction to the triangles does not change the trace. -/
theorem trace_sites_of_clears {c : Bool} {d : ℕ}
    (h : Clears (trace P (contactAt T) c d) (trace P C c d)) :
    trace P (contactAt (sites (n+1) C)) c d = trace P C c d := by
  apply List.map_congr_left
  intro t ht
  have eq : contactAt (sites (n+1) C) c t = C c t := by
    apply Bool.eq_iff_iff.mpr
    rw [contactAt, decide_eq_true_eq]
    constructor
    · rintro ⟨z,hz,rfl,rfl⟩
      exact mem_sites.mp hz
    · intro hc
      have e : contactAt T c t := clears_record h ht hc
      rw [contactAt,decide_eq_true_eq] at e
      obtain ⟨z,_,rfl,rfl⟩ := e
      exact ⟨z,mem_sites.mpr hc,rfl,rfl⟩
  simp only [eq]

/-- **A partial deletion giving a support upon further clearing
already prescribes actual sites.** The intervening set contains P
and is contained in that support T. Both joined words identify the
original deleted occurrences, even when comparisons repeat. -/
theorem sites_of_clearing (hp : P ⊆ T)
    (words : (A.map Prod.fst,B.map Prod.fst) = lineWords P)
    (ha : Clears (joinedTrace P T).1 A) (hb : Clears (joinedTrace P T).2 B) :
    ∃ S, P ⊆ S ∧ S ⊆ T ∧ joinedTrace P S = (A,B) := by
  rw [lineWords_eq P (contactAt P)] at words
  obtain ⟨le,re⟩ := Prod.mk.inj words
  have rb : (backward B).map Prod.fst = (pair P (contactAt P)).2.map Prod.fst := by
    rw [backward_map,re,← backward_map,backward_backward]
  obtain ⟨C,hc,eq⟩ := exists_pair (P := P) (C := contactAt P) (q := (A,backward B)) le rb
  have cl : Clears (pair P (contactAt T)).1 (pair P C).1 := by rw [eq]; exact ha
  have cr : Clears (pair P (contactAt T)).2 (pair P C).2 := by
    change Clears (backward (pair P (contactAt T)).2) B at hb
    rw [eq]
    simpa only [backward_backward] using clears_backward hb
  refine ⟨sites (n+1) C,hc.subset,?_,joinedTrace_eq_iff.mpr ?_⟩
  · intro z hz
    by_cases hz' : z ∈ P
    · exact hp hz'
    apply contact_tag.mp
    have t := mem_tags hz'
    rcases List.mem_append.mp t with t|t
    · obtain ⟨k,hk,e⟩ := List.mem_map.mp t
      have : contact T (false,k) := clears_record cl hk (by
        have h : C (tag z).1 (tag z).2 := mem_sites.mp hz
        rwa [← e] at h)
      rwa [e] at this
    · obtain ⟨k,hk,e⟩ := List.mem_map.mp t
      have : contact T (true,k) := clears_record cr hk (by
        have h : C (tag z).1 (tag z).2 := mem_sites.mp hz
        rwa [← e] at h)
      rwa [e] at this
  · exact (Prod.ext (trace_sites_of_clears cl) (trace_sites_of_clears cr)).trans eq

/-- On a forward grid the retained crossings are the comparisons
available after prescribing all contacts of S. -/
theorem crossings_trace (hp : P ⊆ S) (c : Bool) (t : ℕ) :
    crossings (trace P (contactAt S) c t) =
      (trace S (contactAt S) c t).map Prod.fst := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [trace_succ,trace_succ S]
    unfold crossings at ih ⊢
    cases e : contactAt P c t
    · cases contactAt S c t <;> simp [ih]
    · rw [keeps_of_subset hp c t e]
      exact ih

/-- Prescribing the contacts of a joined trace leaves precisely the
crossing words in their joined order. -/
theorem crossings_joinedTrace (hp : P ⊆ S) :
    (crossings (joinedTrace P S).1,crossings (joinedTrace P S).2) = lineWords S := by
  simp only [joinedTrace,lineWords,pair,crossings_backward,backward_map,crossings_trace hp]

end SymFun.HookRibbon.Circular.Connected
