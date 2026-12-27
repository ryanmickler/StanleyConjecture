import StanleyConj.HookRibbonToursLabels

/-!
# No repeated crossings within a forward grid

We prove the reducedness used in the one-label case of Theorem 2 of GPT
Astra 6.3, *Integral mixed differences for every hook by a shelling of
the circular complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`,
§3. We use the equality in the inversion count from Codex's unpublished
`bdd_circular_ridges.md`, §2 at `52e4bc7`. It forces agreement with
decreasing sort at every time in each grid. The final statements refer
to the joined word, including the reversed time and position conventions
on the second grid.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j t u v : ℕ} {S : Finset (LSite p)} {c : Bool}

/-- The inversion count and contact count in each forward grid sum
to the area of the square for every support of the prescribed size. -/
theorem full_score_general (h : S ∈ supports p a b) (c : Bool) :
    p*p ≤ inversions (sorted S c (p*p)) (2*p) + contacts S c (p*p) := by
  obtain ⟨hs,hf⟩ := mem_filter.mp h
  have card := (mem_powersetCard.mp hs).2
  have ha := (support_equality_general h).1
  have lo := inversion_lower hf
  unfold exits at lo
  have total : contacts S false (p*p) + contacts S true (p*p) = S.card := by
    rw [contacts_eq,contacts_eq,add_comm]
    simpa using card_filter_add_card_filter_not (s := S) (fun x => x.col = true)
  have := (inversion_bound S false (le_refl _)).1
  have := (inversion_bound S true (le_refl _)).1
  cases c <;> omega

/-- Saturation of the score for ordinary largest supports. -/
theorem full_score (hp : p = a+b+1) (h : S ∈ supports p a b) (c : Bool) :
    p*p ≤ inversions (sorted S c (p*p)) (2*p) + contacts S c (p*p) := by
  subst p
  exact full_score_general h c

/-- In one sorting step the sum of the two counts grows by at most one. -/
theorem score_step (S : Finset (LSite p)) (c : Bool) (ht : t < p*p) :
    inversions (sorted S c (t+1)) (2*p) + contacts S c (t+1) ≤
      inversions (sorted S c t) (2*p) + contacts S c t + 1 := by
  have e : contacts S c (t+1) = contacts S c t + (contactAt S c t).toNat :=
    sum_range_succ _ _
  rw [e,sorted]
  cases contactAt S c t
  · simp only [Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.add_zero]
    unfold compareAt
    split
    next inc =>
      have hk := lower_bound (p := p) (t := t) (by unfold length; omega)
      rw [inversions_swap _ hk inc.2]
      omega
    next => omega
  · simp [Nat.add_assoc]

/-- Every prefix of either grid of a largest support has the full
inversion score. No empty cell is skipped. -/
theorem prefix_score_general (h : S ∈ supports p a b) (c : Bool) (ht : t ≤ p*p) :
    t ≤ inversions (sorted S c t) (2*p) + contacts S c t := by
  induction ht using Nat.decreasingInduction with
  | self => exact full_score_general h c
  | of_succ t ht ih =>
    have := score_step S c ht
    omega

/-- Every prefix of an ordinary largest support saturates the score. -/
theorem prefix_score (hp : p = a+b+1) (h : S ∈ supports p a b) (c : Bool) (ht : t ≤ p*p) :
    t ≤ inversions (sorted S c t) (2*p) + contacts S c t := by
  subst p
  exact prefix_score_general h c ht

/-- In every prefix the actual swaps realize decreasing sort. -/
theorem forward_prefix_general (h : S ∈ supports p a b) (c : Bool) (ht : t ≤ p*p) :
    forward S c t = sorted S c t :=
  (inversion_bound S c ht).2 (prefix_score_general h c ht)

/-- For ordinary ranks sorting agrees with actual swaps at every step. -/
theorem forward_prefix (hp : p = a+b+1) (h : S ∈ supports p a b) (c : Bool) (ht : t ≤ p*p) :
    forward S c t = sorted S c t := by
  subst p
  exact forward_prefix_general h c ht

/-- A decreasing comparison cannot undo an inversion already present
between two inputs. -/
theorem compare_keeps (σ : Perm ℕ) (p k : ℕ) (hij : i < j) (hr : σ j < σ i) :
    compareAt p k σ j < compareAt p k σ i := by
  unfold compareAt
  split
  next inc =>
    have ne : ¬ (σ j = k ∧ σ i = k+1) := by
      rintro ⟨eq,eq'⟩
      have h := inc.2
      rw [← eq',← eq,symm_apply_apply,symm_apply_apply] at h
      omega
    simp only [trans_apply,swap_apply_def]
    split_ifs <;> omega
  next => exact hr

/-- Once two inputs are inverted in decreasing sort they remain inverted. -/
theorem sorted_keeps (S : Finset (LSite p)) (c : Bool) (htu : t ≤ u)
    (hij : i < j) (hr : sorted S c t j < sorted S c t i) :
    sorted S c u j < sorted S c u i := by
  induction htu with
  | refl => exact hr
  | step _ ih =>
    rw [sorted]
    split
    · exact ih
    · exact compare_keeps _ _ _ hij ih

/-- Three times in a single forward grid cannot exhibit two reversals
of the same pair. This does not prescribe the initial order of the pair. -/
theorem forward_no_repeat_general (h : S ∈ supports p a b) (c : Bool)
    (htu : t ≤ u) (huv : u ≤ v) (hv : v ≤ p*p)
    (l : forward S c t i < forward S c t j) (m : forward S c u j < forward S c u i) :
    forward S c v j < forward S c v i := by
  rw [forward_prefix_general h _ (htu.trans (huv.trans hv))] at l
  rw [forward_prefix_general h _ (huv.trans hv)] at m
  rw [forward_prefix_general h _ hv]
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact sorted_keeps S c huv lt m
  · exact (lt_irrefl _ l).elim
  · exact (m.asymm (sorted_keeps S c htu gt l)).elim

/-- In an ordinary forward grid the same pair cannot reverse twice. -/
theorem forward_no_repeat (hp : p = a+b+1) (h : S ∈ supports p a b) (c : Bool)
    (htu : t ≤ u) (huv : u ≤ v) (hv : v ≤ p*p)
    (l : forward S c t i < forward S c t j) (m : forward S c u j < forward S c u i) :
    forward S c v j < forward S c v i := by
  subst p
  exact forward_no_repeat_general h c htu huv hv l m

/-- The first part of a joined word has at most one reversal per pair. -/
theorem first_no_repeat_general (h : S ∈ supports p a b)
    (htu : t ≤ u) (huv : u ≤ v) (hv : v ≤ p*p)
    (l : pos (S.disjSum S) false t i < pos (S.disjSum S) false t j)
    (m : pos (S.disjSum S) false u j < pos (S.disjSum S) false u i) :
    pos (S.disjSum S) false v j < pos (S.disjSum S) false v i := by
  rw [forward_first S (htu.trans (huv.trans hv))] at l
  rw [forward_first S (huv.trans hv)] at m
  rw [forward_first S hv]
  exact forward_no_repeat_general h false htu huv hv l m

/-- The first grid of an ordinary support has no repeated reversals. -/
theorem first_no_repeat (hp : p = a+b+1) (h : S ∈ supports p a b)
    (htu : t ≤ u) (huv : u ≤ v) (hv : v ≤ p*p)
    (l : pos (S.disjSum S) false t i < pos (S.disjSum S) false t j)
    (m : pos (S.disjSum S) false u j < pos (S.disjSum S) false u i) :
    pos (S.disjSum S) false v j < pos (S.disjSum S) false v i := by
  subst p
  exact first_no_repeat_general h htu huv hv l m

/-- The second part of a joined word has at most one reversal per pair.
Both the times and the compared positions are reversed in the transfer
to the forward grid. -/
theorem second_no_repeat_general (h : S ∈ supports p a b)
    (hi : i < 2*p) (hj : j < 2*p) (ht : p*p ≤ t) (htu : t ≤ u) (huv : u ≤ v)
    (hv : v ≤ length p)
    (l : pos (S.disjSum S) false t i < pos (S.disjSum S) false t j)
    (m : pos (S.disjSum S) false u j < pos (S.disjSum S) false u i) :
    pos (S.disjSum S) false v j < pos (S.disjSum S) false v i := by
  let partner := fun x => 2*p-1-exitPos S x
  have rev (x : ℕ) (hx : x < 2*p) (r : ℕ) (hr : p*p ≤ r) (hr' : r ≤ length p) :
      pos (S.disjSum S) false r x + forward S true (length p-r) (partner x) + 1 = 2*p := by
    have bound := pos_lt (S.disjSum S) false (le_refl _) hx
    have eq := forward_second S x (partner x) (by unfold partner exitPos; omega)
      (show length p-r ≤ p*p by unfold length; omega)
    rwa [Nat.sub_sub_self hr'] at eq
  have ti := rev i hi t ht (by omega)
  have tj := rev j hj t ht (by omega)
  have ui := rev i hi u (by omega) (by omega)
  have uj := rev j hj u (by omega) (by omega)
  have vi := rev i hi v (by omega) hv
  have vj := rev j hj v (by omega) hv
  by_contra! bad
  have ne : pos (S.disjSum S) false v i ≠ pos (S.disjSum S) false v j :=
    fun e => l.ne (congrArg _ ((pos (S.disjSum S) false v).injective e))
  have earlier := forward_no_repeat_general h true (i := partner j) (j := partner i)
    (show length p-v ≤ length p-u by omega) (show length p-u ≤ length p-t by omega)
    (by unfold length; omega) (by omega) (by omega)
  omega

/-- The second grid of an ordinary support has no repeated reversals. -/
theorem second_no_repeat (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < 2*p) (hj : j < 2*p) (ht : p*p ≤ t) (htu : t ≤ u) (huv : u ≤ v)
    (hv : v ≤ length p)
    (l : pos (S.disjSum S) false t i < pos (S.disjSum S) false t j)
    (m : pos (S.disjSum S) false u j < pos (S.disjSum S) false u i) :
    pos (S.disjSum S) false v j < pos (S.disjSum S) false v i := by
  subst p
  exact second_no_repeat_general h hi hj ht htu huv hv l m

end SymFun.HookRibbon.Circular.Tours
