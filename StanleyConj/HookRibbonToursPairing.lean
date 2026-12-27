import StanleyConj.HookRibbonToursProfile

/-!
# The two grids agree on every stack arc

For a support of the prescribed size, we prove assertion 1 of Lemma 3 of
Codex's unpublished `bdd_circular_ridges.md`, §2 at `52e4bc7`. The stack
stores cuts. After a push, the first positive value of one profile is
just above the target of the pushed source. At a pop that same threshold
determines the target. Thus the paired exits agree and closing the arc
restores both profiles to their values before the push.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i j n x y : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- Two cuts have equal excesses in both colours at every threshold. -/
def SameCut (S : Finset (LSite p)) (x y : ℕ) :=
  ∀ c t, t ≤ p → profile S x c t = profile S y c t

/-- A matched opening and closing have complementary positions in the
two forward grids. The two changes of profile cancel. -/
theorem close_cut_general (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) (hx : 2*i+c.toNat ∈ marked S)
    (hy : 2*j+(!c).toNat ∉ marked S)
    (mid : SameCut S (2*i+c.toNat+1) (2*j+(!c).toNat)) :
    exits S c (p+i) + exits S (!c) (p+j) + 1 = 2*p ∧
      SameCut S (2*i+c.toNat) (2*j+(!c).toNat+1) := by
  have hf := (mem_filter.mp h).2
  have xlo := (marked_iff_right S c hi).mp hx
  have xhi := exits_lt S c (show p+i < 2*p by omega)
  let z := 2*p-1-exits S c (p+i)
  have hz : z < p := by unfold z; omega
  have ex : exits S c (p+i) = 2*p-1-z := by unfold z; omega
  let w := exits S (!c) (p+j)
  have hw : w < p := lt_of_not_ge (mt (marked_iff_right S (!c) hj).mpr hy)
  have push (t : ℕ) (ht : t ≤ p) :
      profile S (2*j+(!c).toNat) (!c) t =
        profile S (2*i+c.toNat) (!c) t + if z < t then 1 else 0 := by
    rw [← mid _ _ ht,profile_right hf c hi ht,ex]
    split_ifs <;> omega
  have pop (t : ℕ) (ht : t ≤ p) :
      profile S (2*j+(!c).toNat) (!c) t =
        profile S (2*j+(!c).toNat+1) (!c) t + if w < t then 1 else 0 :=
    profile_top hf (!c) j ht
  have eq : w = z := by
    have post := top_zero_general h hj hw (c := !c) rfl
    have up := push w hw.le
    have le : w ≤ z := by split at up <;> omega
    have pre := right_zero_general h hi hz ex
    have hn : 2*i+c.toNat ≤ 2*p := by cases c <;> simp <;> omega
    have mono := profile_step_general h hn (!c) hz
    have l := push z hz.le
    have r := pop z hz.le
    rw [ite_eq_right (lt_irrefl _)] at l
    split at r <;> omega
  refine ⟨by change exits S c (p+i) + w + 1 = 2*p; omega,?_⟩
  intro d t ht
  by_cases hd : d = !c
  · subst d
    have e := pop t ht
    rw [eq] at e
    have := push t ht
    omega
  · have e : d = c := by revert hd; cases d <;> cases c <;> decide
    subst d
    have l := profile_top hf c i ht
    have r := profile_right hf (!c) hj ht
    rw [Bool.not_not] at r
    have m := mid c t ht
    unfold w at hw
    split_ifs at l r <;> omega

/-- For ordinary supports a closing pair joins and restores the earlier cut. -/
theorem close_cut (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) (hx : 2*i+c.toNat ∈ marked S)
    (hy : 2*j+(!c).toNat ∉ marked S)
    (mid : SameCut S (2*i+c.toNat+1) (2*j+(!c).toNat)) :
    exits S c (p+i) + exits S (!c) (p+j) + 1 = 2*p ∧
      SameCut S (2*i+c.toNat) (2*j+(!c).toNat+1) := by
  subst p
  exact close_cut_general h hi hj hx hy mid

/-- Each open mark records that the current profiles agree with the cut
just after that mark was pushed. Recursion remembers the outer cuts. -/
def Recorded (S : Finset (LSite p)) : ℕ → List ℕ → Prop
  | _, [] => True
  | n, x :: xs => SameCut S (x+1) n ∧ Recorded S x xs

/-- A change of cut preserving both profiles also preserves every
pending comparison with the outer stack. -/
theorem Recorded.move {xs : List ℕ} (st : Recorded S x xs) (eq : SameCut S x y) :
    Recorded S y xs := by
  cases xs with
  | nil => trivial
  | cons z zs =>
    obtain ⟨old,rest⟩ := st
    exact ⟨fun c t ht => (old c t ht).trans (eq c t ht),rest⟩

/-- An arc joins two positions of opposite colours whose input paths
meet at the common boundary of the grids. -/
def JoinedArc (S : Finset (LSite p)) (x y : ℕ) :=
  ∃ (c : Bool) (i j : ℕ), i < p ∧ j < p ∧ x = 2*i+c.toNat ∧ y = 2*j+(!c).toNat ∧
    exits S c (p+i) + exits S (!c) (p+j) + 1 = 2*p

/-- Popping the stack joins the two physical sources and restores
the profiles of the old cut. -/
theorem pop_join_general (h : S ∈ supports p a b)
    (hn : n < 2*p) (hx : x < n) (ne : x % 2 ≠ n % 2)
    (markedX : x ∈ marked S) (unmarkedN : n ∉ marked S)
    (cut : SameCut S (x+1) n) :
    JoinedArc S x n ∧ SameCut S x (n+1) := by
  obtain ⟨c,i,hi,rfl⟩ := physical_index (hx.trans hn)
  obtain ⟨d,j,hj,rfl⟩ := physical_index hn
  have eq : d = !c := by cases c <;> cases d <;> simp at ne ⊢
  subst d
  obtain ⟨join,rest⟩ := close_cut_general h hi hj markedX unmarkedN cut
  exact ⟨⟨c,i,j,hi,hj,rfl,rfl,join⟩,rest⟩

/-- A pop at ordinary ranks joins physical inputs and restores the old profiles. -/
theorem pop_join (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hn : n < 2*p) (hx : x < n) (ne : x % 2 ≠ n % 2)
    (markedX : x ∈ marked S) (unmarkedN : n ∉ marked S)
    (cut : SameCut S (x+1) n) :
    JoinedArc S x n ∧ SameCut S x (n+1) := by
  subst p
  exact pop_join_general h hn hx ne markedX unmarkedN cut

/-- At every stage all closed pairs meet in the grids and all open
marks retain their comparison with the next cut. -/
theorem scan_pairs_general (h : S ∈ supports p a b) (hn : n ≤ 2*p) :
    Recorded S n (scan S n).1 ∧ ∀ e ∈ (scan S n).2, JoinedArc S e.1 e.2 := by
  let f := fun i => decide (i ∈ marked S)
  change Recorded S n (stackMatch f n).1 ∧
    ∀ e ∈ (stackMatch f n).2, JoinedArc S e.1 e.2
  induction n with
  | zero =>
    change Recorded S 0 [] ∧ ∀ e ∈ ([] : List (ℕ × ℕ)), JoinedArc S e.1 e.2
    simp [Recorded]
  | succ n ih =>
    obtain ⟨st,paired⟩ := ih (by omega)
    rw [stack_succ]
    cases hm : f n
    · have seen := scan_stackMatch f n
      cases hs : (stackMatch f n).1 with
      | nil =>
        simp only [Bool.false_eq_true,ite_false,hs]
        exact ⟨by trivial,paired⟩
      | cons x xs =>
        rw [hs] at st seen
        obtain ⟨old,rest⟩ := st
        obtain ⟨lt,ne,_⟩ := seen.stack
        have hx : x ∈ marked S := of_decide_eq_true (seen.marked x (by simp))
        have hno : n ∉ marked S := of_decide_eq_false hm
        obtain ⟨join,eq⟩ := pop_join_general h hn lt ne hx hno old
        simp only [Bool.false_eq_true,ite_false]
        refine ⟨rest.move eq,?_⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact join
        · exact paired _ he
    · exact ⟨⟨fun _ _ _ => rfl,st⟩,paired⟩

/-- All pairs closed so far agree with the ordinary grid paths. -/
theorem scan_pairs (hp : p = a+b+1) (h : S ∈ supports p a b) (hn : n ≤ 2*p) :
    Recorded S n (scan S n).1 ∧ ∀ e ∈ (scan S n).2, JoinedArc S e.1 e.2 := by
  subst p
  exact scan_pairs_general h hn

/-- **Matching implies joining**, assertion 1 of Lemma 3 in
`bdd_circular_ridges.md`, §2 at `52e4bc7`, in actual exit coordinates. -/
theorem joined_of_label_general (h : S ∈ supports p a b)
    (he : (x,y) ∈ label S) : JoinedArc S x y :=
  (scan_pairs_general h (le_refl _)).2 (x,y) he

/-- An ordinary support joins the two inputs of each stack arc. -/
theorem joined_of_label (hp : p = a+b+1) (h : S ∈ supports p a b)
    (he : (x,y) ∈ label S) : JoinedArc S x y := by
  subst p
  exact joined_of_label_general h he

end SymFun.HookRibbon.Circular.Tours
