import StanleyConj.HookRibbonLargeLinkSmall
import StanleyConj.HookRibbonSmallTestOrbit

/-!
# Coverage of legal omissions by the finite comparison test

We retain the ordered comparison of each omission in the original word
of §6 of *Integral mixed differences for every hook by a shelling of the
circular complex* (unpublished `mixed_hook_tours.md` at `6a9e64d`).
The two square flags are needed only to pass the test at the join.
The orbit, signs and ordered comparison overlap depend just on the
resulting pair of comparisons.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Small

open Finset Equiv

variable {n i j : ℕ} {X Y : ℕ → ℕ} {q : Pattern} {u : Letter}

/-- Keep the two ordered comparisons in chronological order. -/
def code (q : Pattern) : Pair × Pair := (q.first.names,q.second.names)

/-- The finite transposition agrees with the original letter on every
input, including inputs outside the active set. -/
theorem flip_names (u : Letter) : flip u.names = ⇑u.flip := by
  funext a
  exact (swap_apply_def u.lo u.hi a).symm

/-- The second switch acts on the output of the first. -/
theorem act_code (q : Pattern) : act (code q) = q.act := by
  funext a
  simp only [act,code,flip_names,Pattern.act]

/-- The crossing predicate is the negation of the endpoint test,
including when i and j coincide. -/
theorem crosses_iff :
    crosses X Y i j = true ↔ ¬ uncrossed (X i) (Y i) (X j) (Y j) := by
  simp only [crosses,bne_iff_ne,ne_eq,decide_eq_decide]
  unfold uncrossed insideArc
  omega

/-- Pairwise planarity passes the test on the lower triangle of pairs. -/
theorem planar_of_uncrossed
    (pl : ∀ i ∈ range n, ∀ j ∈ range n, i ≠ j → uncrossed (X i) (Y i) (X j) (Y j)) :
    planar n X Y = true := by
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have lt := List.mem_range.mp hb
  have sub := mem_range.mpr (lt.trans (List.mem_range.mp ha))
  have ok := pl a (mem_names.mp ha) b sub lt.ne'
  cases eq : crosses X Y a b
  · rfl
  exact (crosses_iff.mp eq ok).elim

/-- An allowed letter passes the order test for its own square. -/
theorem allowed_of_letter (h : u.Allowed (range n) X Y) :
    allowed X Y u.names u.early = true := by
  have imply {a b : Prop} [Decidable a] [Decidable b] (e : a → b) :
      (!decide a || decide b) = true := by
    by_cases ha : a
    · simp [e ha]
    simp [ha]
  have agree {a b c : Prop} [Decidable a] [Decidable b] [Decidable c] (e : (a ↔ b) → c) :
      (decide a != decide b || decide c) = true := by
    by_cases ab : a ↔ b
    · simp [e ab]
    simp [bne_iff_ne,ne_eq,decide_eq_decide,ab]
  cases e : u.early
  · have late : ¬u.early := by simp [e]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (h.last (.inl late)),imply (h.after late)⟩,
      agree (fun same => h.first (.inr same))⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (h.first (.inl e)),imply (h.before e)⟩,
    agree (fun same => h.last (.inr same))⟩

/-- The ordered pair of each allowed letter belongs to the candidate list. -/
theorem mem_letters (h : u.Allowed (range n) X Y) : u.names ∈ letters n X Y := by
  have a := allowed_of_letter h
  refine List.mem_filter.mpr ⟨List.mem_product.mpr
    ⟨mem_names.mpr h.left,mem_names.mpr h.right⟩,Bool.or_eq_true_iff.mpr ?_⟩
  cases e : u.early
  · exact .inr (e ▸ a)
  · exact .inl (e ▸ a)

/-- The four names used by the test all occur on the circle, so the
legal block condition applies at each one. -/
theorem blocks_of_legal (h : q.Legal (range n) X Y) :
    blocks X Y (code q) q.middle = true := by
  apply List.all_eq_true.mpr
  intro a ha
  have mem : a ∈ range n := by
    simp only [code,Letter.names,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact h.left.left
    · exact h.left.right
    · exact h.right.left
    · exact h.right.right
  rw [beq_iff_eq,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,act_code]
  exact h.blocks _ mem

/-- Time order permits exactly the three placements tested. Their
actions at the join are both switches, just the first, or neither. -/
theorem placements_of_legal (h : q.Legal (range n) X Y) :
    placements X Y (code q) = true := by
  have a := allowed_of_letter h.left
  have b := allowed_of_letter h.right
  have m := blocks_of_legal h
  have time := h.time
  cases e : q.first.early <;> cases f : q.second.early <;>
    simp only [e,f,Bool.false_eq_true,imp_false,true_implies,not_true_eq_false] at a b time
  · have mid : q.middle = id := by funext i; simp [Pattern.middle,Letter.cut,e,f]
    rw [mid] at m
    exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a,b⟩,m⟩))
  · have mid : q.middle = flip (code q).1 := by
      funext i
      simp [Pattern.middle,Letter.cut,e,f,code,flip_names]
    rw [mid] at m
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨a,
      Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨b,m⟩))⟩))
  · rw [show q.middle = act (code q) by
      rw [act_code]; funext i; simp [Pattern.middle,Letter.cut,e,f,Pattern.act]] at m
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨a,
      Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨b,m⟩))⟩))

/-- If at most three names cover the nonisolated arcs after one switch,
the filtered list of active names has length at most three. -/
theorem active_le_of_few (h : u.Few (range n) X Y) :
    (active n X (Y ∘ flip u.names)).length ≤ 3 := by
  obtain ⟨C,hc,cover⟩ := h
  rw [flip_names,active,← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine le_trans (card_le_card ?_) hc
  intro a ha
  obtain ⟨ma,h⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
  obtain ⟨b,mb,e⟩ := List.any_eq_true.mp h
  have bad := crosses_iff.mp e
  have ne : a ≠ b := by
    intro eq
    subst b
    exact bad (by unfold uncrossed insideArc; omega)
  exact cover a (mem_names.mp ma) b (mem_names.mp mb) ne bad

/-- The incidence shortcut is sound. For disjoint pairs the legal
pattern supplies the two covering sets. -/
theorem singles_of_legal (h : q.Legal (range n) X Y) :
    singles n X Y (code q) = true := by
  apply Bool.or_eq_true_iff.mpr
  by_cases shared : incident q.first.names q.second.names = true
  · exact .inl shared
  have dis : Disjoint q.first.pair q.second.pair := by
    rw [disjoint_left]
    simp only [incident,Letter.names,Bool.or_eq_true,beq_iff_eq] at shared
    intro a ha hb
    simp only [Letter.pair,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> tauto
  have m := h.disjoint dis
  exact .inr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (active_le_of_few m.1),
    decide_eq_true (active_le_of_few m.2)⟩)

/-- Every legal pattern is retained. Thus the check can ignore the
choice of square once both ordered comparisons have been recorded. -/
theorem mem_options (h : q.Legal (range n) X Y) : code q ∈ options n X Y := by
  refine List.mem_filter.mpr ⟨List.mem_product.mpr ⟨mem_letters h.left,mem_letters h.right⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨placements_of_legal h,?_⟩,singles_of_legal h⟩⟩
  rw [act_code]
  exact planar_of_uncrossed h.planar

end SymFun.HookRibbon.Circular.Tours.LargeLink.Small
