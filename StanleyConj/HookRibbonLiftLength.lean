import StanleyConj.HookRibbonLiftExtra

/-!
# The length comparison for the common ridge

The length bound of *Interval bounds and changes of matching in the hook
degeneration*, unpublished `bdd_circular_intervals.md` at `52e4bc7`,
Theorem 2, §5. We use the pair calculation of GPT Astra 6.3, *A Boolean
interval partition of the residual circular complex*, unpublished
`residual_tour.md` at `786eebf`, §1, Lemma 1, equation (1), comparing
directly with a witness. This handles the two cut positions of the
extras together.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j k : ℕ} {R S T : Finset (LSite p)} {E D σ τ α β : Perm ℕ}

/-- A witness support gives the cut list data with its actual
decreasing-sort permutations. -/
theorem support_cut (hs : S ∈ supports p a b) :
    CutOrders p a (exitPos S) (exits S false) (exits S true) := by
  refine ⟨fun _ => exitPos_fixed S,?_,fun _ hi => Tours.block_iff hs hi,?_⟩
  · intro z hz ne
    refine ⟨fixed_blank_exits_general hs hz ne,?_⟩
    rw [Connected.blank_top_iff _ _ hz,(support_equality_general hs).1]
  intro z hz w
  have e := join_iff S hz w
  rw [(support_equality_general hs).2.2.1,(support_equality_general hs).2.2.1] at e
  exact e.symm

/-- The two inversion counts of a witness and its contact count
fit in the two squares. This direction needs only the general
inversion bound for decreasing sort. -/
theorem support_inversions (S : Finset (LSite p)) :
    S.card + inversions (exits S false) (2*p) + inversions (exits S true) (2*p) ≤
      2*(p*p) := by
  have split : contacts S false (p*p) + contacts S true (p*p) = S.card := by
    rw [contacts_eq,contacts_eq,add_comm]
    simpa using card_filter_add_card_filter_not (s := S) (fun z => z.col = true)
  have := (inversion_bound S false le_rfl).1
  have := (inversion_bound S true le_rfl).1
  unfold exits
  omega

/-- Sum the pair comparisons on the extended inputs. Agreement
of the opening sums cancels all corrections except the two ordered
copies of the equal-start crossing. -/
theorem compare_openings (cut : CutOrders p a E σ τ) (short : ShortCut p E σ)
    (ref : CutOrders p a D α β)
    (balance : (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, openingAt p E x y) =
      ∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, openingAt p D x y)
    (extra : (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, addedAt p E x y) = 2) :
    (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, pairCost E σ x y) ≤
      (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, pairCost D α x y) + 2 := by
  let U := extendedInputs p a
  have inv : (∑ x ∈ U, ∑ y ∈ U, openingAt p E y x) =
      ∑ x ∈ U, ∑ y ∈ U, openingAt p D y x := by
    rw [sum_comm, balance, sum_comm]
  have left : (∑ x ∈ U, ∑ y ∈ U, (pairCost E σ x y + 1 + if x = y then 1 else 0)) =
      ∑ x ∈ U, ∑ y ∈ U, (openingAt p E x y + openingAt p E y x + addedAt p E x y) := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    exact (cut.opening_pair (mem_extendedInputs.mp hx) (mem_extendedInputs.mp hy)).2 short
  have right : (∑ x ∈ U, ∑ y ∈ U, (openingAt p D x y + openingAt p D y x + addedAt p D x y)) ≤
      ∑ x ∈ U, ∑ y ∈ U, (pairCost D α x y + 1 + if x = y then 1 else 0) := by
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    exact (ref.opening_pair (mem_extendedInputs.mp hx) (mem_extendedInputs.mp hy)).1
  unfold U at left right inv
  simp only [sum_add_distrib] at left right
  omega

/-- The shortest crossing diagram has total length at most one
more than its witness resolution. The cuts for the witness need
only preserve the order of the blanks. -/
theorem compare_lengths (cut : CutOrders p a E σ τ) (short : ShortCut p E σ)
    (ref : CutOrders p a D α β)
    (bx : ∀ i j, i < j → j < p → α i < α j)
    (by' : ∀ i j, i < j → j < p → β i < β j)
    (balance : (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, openingAt p E x y) =
      ∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, openingAt p D x y)
    (extra : (∑ x ∈ extendedInputs p a, ∑ y ∈ extendedInputs p a, addedAt p E x y) = 2) :
    inversions σ (2*p) + inversions τ (2*p) ≤
      inversions α (2*p) + inversions β (2*p) + 1 := by
  have e := cut.fixed_split (cut.first_order short) (cut.second_order short)
  have f := ref.fixed_split bx by'
  rw [pairCost_sum cut] at e
  rw [pairCost_sum ref] at f
  have := compare_openings cut short ref balance extra
  omega

/-- **Length bound for the two grid words.** It suffices that the
crossing diagram has the prescribed fixed paths and orientations in
some realization. The word used here need not meet the site constraints. -/
theorem SixEnds.length_bound (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k)
    (ord : OrderedEnds p a (pos (R.disjSum R) false)) (eq : exitPos R = E)
    (cut : CutOrders p a E σ τ) (short : ShortCut p E σ) :
    S.card + inversions σ (2*p) + inversions τ (2*p) ≤ 2*(p*p)+1 := by
  subst E
  obtain ⟨u,v,hu,hv,_,cross,sw⟩ := h.switch_pair hi hj hk s
  have witness : OrderedEnds p a (pos (S.disjSum S) false) := by
    apply ordered_support
    simpa only [lineSupport_disjSum,Bool.false_eq_true,ite_false] using hs
  have bal := opening_total ord witness hu hv cross sw
  have extra := h.added_total hi hj hk hs ht diff s t cut
  have := compare_lengths cut short (support_cut hs)
    (fun _ _ => sorted_blanks _ _ _) (fun _ _ => sorted_blanks _ _ _) bal extra
  have := support_inversions S
  omega

end SymFun.HookRibbon.Circular.Tours
