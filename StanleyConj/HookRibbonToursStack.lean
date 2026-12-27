import StanleyConj.HookRibbonToursMarks

/-!
# The matching of a line face

The combinatorial part of `bdd_circular_facets.md`, §3, Lemma 4 (Codex's
notes at `52e4bc7`, unpublished). The suffix bounds prove the stack ends
empty. The matching properties themselves hold during every partial scan,
without assumptions on the marks. This proof does not use matrix orbits.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

/-- The scan pushes a mark and otherwise closes the most recent open
mark if there is one. -/
theorem stack_succ (f : ℕ → Bool) (n : ℕ) :
    stackMatch f (n+1) =
      if f n then (n :: (stackMatch f n).1, (stackMatch f n).2)
      else match (stackMatch f n).1 with
        | [] => stackMatch f n
        | k :: ks => (ks, (k,n) :: (stackMatch f n).2) := by
  rw [stackMatch, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases h : (stackMatch f n).1 <;> simp only [stackMatch] at h <;> rw [h] <;> rfl

/-- From the next scan position down the stack, positions decrease and
their colours alternate. -/
def AlternatingStack : ℕ → List ℕ → Prop
  | _, [] => True
  | n, x :: xs => x < n ∧ x % 2 ≠ n % 2 ∧ AlternatingStack x xs

/-- Every open position has already been read. -/
theorem AlternatingStack.lt {n x : ℕ} {xs : List ℕ} (h : AlternatingStack n xs)
    (hx : x ∈ xs) : x < n := by
  induction xs generalizing n with
  | nil => simp at hx
  | cons y ys ih =>
    obtain ⟨lt,_,h⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact lt
    · exact (ih h hx).trans lt

/-- Popping the top position leaves alternating colours. -/
theorem AlternatingStack.pop {n x : ℕ} {xs : List ℕ} (h : AlternatingStack n (x :: xs)) :
    AlternatingStack (n+1) xs := by
  obtain ⟨lt,ne,h⟩ := h
  cases xs with
  | nil => trivial
  | cons y ys =>
    obtain ⟨lt',ne',h⟩ := h
    exact ⟨by omega, by omega, h⟩

/-- A position has already been paired as one endpoint of an arc. -/
def Paired (edges : List (ℕ × ℕ)) (x : ℕ) : Prop :=
  ∃ e ∈ edges, e.1 = x ∨ e.2 = x

/-- Adding a new arc preserves a previous pairing. -/
theorem Paired.cons {edges : List (ℕ × ℕ)} {x : ℕ} (h : Paired edges x) (e : ℕ × ℕ) :
    Paired (e :: edges) x := by
  obtain ⟨a,ha,hx⟩ := h
  exact ⟨a,List.mem_cons_of_mem _ ha,hx⟩

/-- A partial label has distinct endpoints and joins marked positions to
later unmarked positions of the other colour. A new arc is either disjoint
from an older arc or contains it. All positions under an arc are paired. -/
structure Matching (f : ℕ → Bool) (n : ℕ) (edges : List (ℕ × ℕ)) : Prop where
  starts : (edges.map Prod.fst).Nodup
  ends : (edges.map Prod.snd).Nodup
  arc : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n ∧ e.1 % 2 ≠ e.2 % 2 ∧
    f e.1 = true ∧ f e.2 = false
  planar : ∀ a ∈ edges, ∀ b ∈ edges, a.1 < b.1 → b.1 < a.2 → b.2 < a.2
  inside : ∀ e ∈ edges, ∀ i, e.1 < i → i < e.2 → Paired edges i

/-- Extending the scanned interval without a new edge preserves the matching. -/
theorem Matching.next {f : ℕ → Bool} {n : ℕ} {edges : List (ℕ × ℕ)}
    (h : Matching f n edges) : Matching f (n+1) edges := by
  refine ⟨h.starts,h.ends,?_,h.planar,h.inside⟩
  intro e he
  obtain ⟨lt,bound,rest⟩ := h.arc e he
  exact ⟨lt,Nat.lt_succ_of_lt bound,rest⟩

/-- In addition to the completed matching, the stack contains all remaining
marks. No open position lies on or inside an old arc, and every later
position already read is open or paired. -/
structure Scan (f : ℕ → Bool) (n : ℕ) (xs : List ℕ) (edges : List (ℕ × ℕ)) : Prop where
  stack : AlternatingStack n xs
  matching : Matching f n edges
  marked : ∀ i ∈ xs, f i = true
  covered : ∀ i < n, f i = true → i ∈ xs ∨ i ∈ edges.map Prod.fst
  outside : ∀ i ∈ xs, ∀ e ∈ edges, i < e.1 ∨ e.2 < i
  after : ∀ i ∈ xs, ∀ j, i < j → j < n → j ∈ xs ∨ Paired edges j

namespace Scan

variable {f : ℕ → Bool} {n x : ℕ} {xs : List ℕ} {edges : List (ℕ × ℕ)}

/-- An empty stack stays empty at an unmarked position. -/
theorem skip (h : Scan f n [] edges) (hn : f n = false) : Scan f (n+1) [] edges := by
  refine ⟨by trivial,h.matching.next,h.marked,?_,h.outside,by simp⟩
  intro i hi hm
  have : i ≠ n := by rintro rfl; simp [hn] at hm
  exact h.covered i (by omega) hm

/-- Pushing a new mark preserves the scan invariants. -/
theorem push (h : Scan f n xs edges) (hn : f n = true) : Scan f (n+1) (n::xs) edges := by
  refine ⟨⟨by omega,by omega,h.stack⟩,h.matching.next,?_,?_,?_,?_⟩
  · simpa [hn] using h.marked
  · intro i hi hm
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | lt
    · exact .inl List.mem_cons_self
    · exact (h.covered i lt hm).imp_left (List.mem_cons_of_mem _)
  · intro i hi e he
    rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr (h.matching.arc e he).2.1
    · exact h.outside i hi e he
  · intro i hi j hij hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | lt
    · exact .inl List.mem_cons_self
    · rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact (h.after i hi j hij lt).imp_left (List.mem_cons_of_mem _)

/-- Closing the most recent mark creates a noncrossing arc containing
only previously completed pairs. -/
theorem close (h : Scan f n (x::xs) edges) (hn : f n = false) :
    Matching f (n+1) ((x,n)::edges) := by
  obtain ⟨lt,ne,tail⟩ := h.stack
  have old := h.matching
  have out := h.outside x List.mem_cons_self
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,old.starts⟩
    intro hm
    obtain ⟨e,he,ex⟩ := List.mem_map.mp hm
    have := out e he
    have := (old.arc e he).1
    change e.1 = x at ex
    omega
  · apply List.nodup_cons.mpr
    refine ⟨?_,old.ends⟩
    intro hm
    obtain ⟨e,he,ex⟩ := List.mem_map.mp hm
    exact (old.arc e he).2.1.ne ex
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨lt,by simp,ne,h.marked x List.mem_cons_self,hn⟩
    · exact old.next.arc e he
  · intro a ha b hb ha' hb'
    rcases List.mem_cons.mp ha with rfl | ha <;>
      rcases List.mem_cons.mp hb with rfl | hb
    · exact (lt_irrefl _ ha').elim
    · exact (old.arc b hb).2.1
    · exact ((out a ha).elim (not_lt_of_ge ha'.le) (not_lt_of_ge hb'.le)).elim
    · exact old.planar a ha b hb ha' hb'
  · intro e he i h₁ h₂
    rcases List.mem_cons.mp he with rfl | he
    · rcases h.after x List.mem_cons_self i h₁ h₂ with hm | hp
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact (lt_irrefl _ h₁).elim
        · exact (not_lt_of_ge h₁.le (tail.lt hm)).elim
      · exact hp.cons _
    · exact (old.inside e he i h₁ h₂).cons _

/-- The pop operation preserves the open-position conditions. -/
theorem pop (h : Scan f n (x::xs) edges) (hn : f n = false) :
    Scan f (n+1) xs ((x,n)::edges) := by
  have tail : AlternatingStack x xs := h.stack.2.2
  refine ⟨h.stack.pop,h.close hn,fun i hi => h.marked i (List.mem_cons_of_mem _ hi),?_,?_,?_⟩
  · intro i hi hm
    have ne : i ≠ n := by rintro rfl; simp [hn] at hm
    have := h.covered i (by omega) hm
    simp only [List.mem_cons, List.map_cons] at this ⊢
    tauto
  · intro i hi e he
    rcases List.mem_cons.mp he with rfl | he
    · exact .inl (tail.lt hi)
    · exact h.outside i (List.mem_cons_of_mem _ hi) e he
  · intro i hi j hij hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | lt
    · exact .inr ⟨_,List.mem_cons_self,.inr rfl⟩
    rcases h.after i (List.mem_cons_of_mem _ hi) j hij lt with hm | hp
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact .inr ⟨_,List.mem_cons_self,.inl rfl⟩
      · exact .inl hm
    · exact .inr (hp.cons _)

end Scan

/-- The stack algorithm satisfies all matching and open-position invariants
for an arbitrary pattern of marks. -/
theorem scan_stackMatch (f : ℕ → Bool) (n : ℕ) :
    Scan f n (stackMatch f n).1 (stackMatch f n).2 := by
  induction n with
  | zero =>
    change Scan f 0 [] []
    exact ⟨trivial,⟨by simp,by simp,by simp,by simp,by simp⟩,
      by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    rw [stack_succ]
    cases hn : f n
    · cases e : (stackMatch f n).1 with
      | nil => rw [e] at ih; simpa [e] using ih.skip hn
      | cons x xs => rw [e] at ih; exact ih.pop hn
    · exact ih.push hn
variable {p a b : ℕ} {S : Finset (LSite p)}

/-- The scan at a cut of the alternating physical line. -/
def scan (S : Finset (LSite p)) := stackMatch (fun i => decide (i ∈ marked S))

/-- The number of future targets suffices for the open marks and for all
marks yet to be read. The second identity accounts for every mark exactly
once, as still to be read, open, or already paired. -/
theorem scan_count (h : LineFace a b S) {n : ℕ} (hn : n ≤ 2*p) :
    (scan S n).1.length + 2 * remaining S n + n ≤ 2*p ∧
    (scan S n).1.length + (scan S n).2.length + remaining S n = remaining S 0 := by
  induction n with
  | zero =>
    have hb := remaining_bound h (Nat.zero_le (2*p))
    simpa [scan,stackMatch] using hb
  | succ n ih =>
    obtain ⟨bound,eq⟩ := ih (by omega)
    have hb := remaining_bound h hn
    have ht := remaining_step S hn
    have he : scan S (n+1) =
        if n ∈ marked S then (n :: (scan S n).1, (scan S n).2)
        else match (scan S n).1 with
          | [] => scan S n
          | k :: ks => (ks, (k,n) :: (scan S n).2) := by
      simp [scan,stack_succ]
    rw [he]
    by_cases hm : n ∈ marked S
    · simp only [hm,ite_true,List.length_cons] at ht ⊢
      omega
    · cases ha : (scan S n).1 <;>
        simp [ha,hm] at bound eq ht ⊢ <;> omega

/-- **The stack ends empty.** This applies to every line face, with no
maximality hypothesis. -/
theorem scan_empty (h : LineFace a b S) : (scan S (2*p)).1 = [] := by
  have := (scan_count h (le_refl _)).1
  exact List.length_eq_zero_iff.mp (by omega)

/-- A label has one arc per unit of attained chain rank in the two colours. -/
theorem length_label (h : LineFace a b S) :
    (label S).length = chainLenFrom S false 0 + chainLenFrom S true 0 := by
  obtain ⟨hb,he⟩ := scan_count h (le_refl _)
  change (scan S (2*p)).2.length = remaining S 0
  omega

/-- The label is a noncrossing partial matching with opposite colours
at each pair and no unmatched position under an arc. -/
theorem label_matching (S : Finset (LSite p)) :
    Matching (fun i => decide (i ∈ marked S)) (2*p) (label S) :=
  (scan_stackMatch _ _).matching

/-- **Every marked position starts an arc, and conversely**, the
combinatorial conclusion of Lemma 4 for any line face. -/
theorem marked_iff_start (h : LineFace a b S) (i : ℕ) :
    i ∈ marked S ↔ i ∈ (label S).map Prod.fst := by
  constructor
  · intro hm
    have hi : i < 2*p := by
      obtain ⟨⟨c,j⟩,_,rfl⟩ := mem_image.mp hm
      cases c <;> simp
      omega
    have hs : Scan (fun i => decide (i ∈ marked S)) (2*p) (scan S (2*p)).1 (label S) :=
      scan_stackMatch _ _
    have := hs.covered i hi (decide_eq_true hm)
    simpa [scan_empty h] using this
  · intro hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact of_decide_eq_true ((label_matching S).arc e he).2.2.2.1

end SymFun.HookRibbon.Circular.Tours
