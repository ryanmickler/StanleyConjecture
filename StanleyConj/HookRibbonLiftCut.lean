import StanleyConj.HookRibbonLiftSweep

/-!
# From two cut orders to a ridge exchange

We implement the grid realization in GPT Astra 6.3, *Interval bounds and
changes of matching in the hook degeneration*, unpublished
`bdd_circular_intervals.md` at `52e4bc7`, §§4–5, given the two orders at
the join. We use the cut just before X₀ from *A Boolean interval
partition of the residual circular complex*, unpublished
`residual_tour.md` at `786eebf`, §4, Lemma 5. Both extra positions
remain in the permutations.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv Connected

variable {p a b i j k l : ℕ} {P S T : Finset (LSite p)} {E σ τ : Perm ℕ}

/-- The two forward output lists, expressed as permutations from inputs
to positions, must join to the specified diagram in the prescribed
halves. Outside the square the joined permutation is the identity. -/
structure CutOrders (p a : ℕ) (E σ τ : Perm ℕ) : Prop where
  /-- No path outside the frontier moves. -/
  outside : ∀ i, 2*p ≤ i → E i = i
  /-- The fixed pairs and the top segment of blanks. -/
  fixed : ∀ i < p, i ≠ a → E i = p+i ∧ (σ i < p ↔ i < a)
  /-- The right exit is used at the earlier endpoint. -/
  block : ∀ i, onLine p a i → (p ≤ σ i ↔ Xcoord p i < Ycoord p (E i))
  /-- The opposite forward positions add up to the last position. -/
  meet : ∀ i < 2*p, ∀ j, σ i + τ j + 1 = 2*p ↔ E i + j + 1 = 2*p

/-- The endpoint tests on the cut orders force every physical right
exit to meet a later physical top input. -/
theorem CutOrders.later {C : Decisions} (h : CutOrders p a E σ τ)
    (xout : finish p C false = σ) (yout : finish p C true = τ) : Later p C := by
  intro c x y hx hy phys right meet
  cases c
  · simp only [Bool.not_false,xout,yout,Bool.toNat_false] at right meet ⊢
    have e := (h.meet x hx y).mp meet
    have ord := (h.block x ⟨hx,fun lt => (phys.not_gt lt).elim⟩).mp right
    unfold Xcoord Ycoord at ord
    omega
  · simp only [Bool.not_true,xout,yout,Bool.toNat_true] at right meet ⊢
    rw [Nat.add_comm (τ x)] at meet
    have e := (h.meet y hy x).mp meet
    have line : onLine p a y := by
      refine ⟨hy,fun ly => ?_⟩
      by_contra ne
      have := (h.fixed y ly ne).1
      omega
    have ord := mt (h.block y line).mpr (show ¬p ≤ σ y by omega)
    unfold Xcoord Ycoord at ord
    omega

/-- A reduced realization of each of two compatible exit lists gives
a single triangular support with an exact contact count. -/
theorem CutOrders.realize (h : CutOrders p a E σ τ)
    (sx : PrefixLE p σ (exits P false)) (sy : PrefixLE p τ (exits P true))
    (bx : ∀ i j, i < j → j < p → σ i < σ j)
    (by' : ∀ i j, i < j → j < p → τ i < τ j) :
    ∃ R, P ⊆ R ∧ OrderedEnds p a (pos (R.disjSum R) false) ∧ exitPos R = E ∧
      R.card + inversions σ (2*p) + inversions τ (2*p) = 2*(p*p) := by
  obtain ⟨U,ku,eu,nu⟩ := realize_prefix le_rfl bx sx
  obtain ⟨V,kv,ev,nv⟩ := realize_prefix le_rfl by' sy
  let C : Decisions := fun c => if c then V c else U c
  have keep : Keeps P C := by
    intro c t ct
    cases c
    · exact ku _ _ ct
    · exact kv _ _ ct
  have xu : finish p C false = σ := (run_agrees (C := C) (D := U) (fun _ _ => rfl)).trans eu
  have yv : finish p C true = τ := (run_agrees (C := C) (D := V) (fun _ _ => rfl)).trans ev
  have tri : Later p C := h.later xu yv
  let R := sites p C
  have fw (c : Bool) : forward R c (p*p) = finish p C c := by
    rw [← run_contactAt]
    exact finish_congr (fun c _ ht => tri.contact_sites c ht) c
  have ex : exitPos R = E := by
    ext z
    by_cases hz : z < 2*p
    · have lt : exitPos R z < 2*p := pos_lt _ _ le_rfl hz
      let w := 2*p-1-exitPos R z
      have pair := (join_iff R hz w).mp (by change exitPos R z + w + 1 = _; unfold w; omega)
      rw [fw,fw,xu,yv] at pair
      have := (h.meet _ hz _).mp pair
      unfold w at this
      omega
    rw [exitPos_fixed _ (by omega),h.outside _ (by omega)]
  refine ⟨R,keep.subset,?_,ex,?_⟩
  · have mid : pos (R.disjSum R) false (p*p) = σ :=
      (forward_first R le_rfl).trans ((fw false).trans xu)
    unfold exitPos at ex
    constructor
    · intro z hz ne
      rw [mid,ex]; exact h.fixed _ hz ne
    · intro z hz
      rw [mid,ex]; exact h.block _ hz
  · have count (c : Bool) : contacts R c (p*p) = ∑ t ∈ range (p*p), (C c t).toNat :=
      sum_congr rfl fun t ht => congrArg Bool.toNat (tri.contact_sites c (mem_range.mp ht))
    have total : contacts R false (p*p) + contacts R true (p*p) = R.card := by
      rw [contacts_eq,contacts_eq,add_comm]
      simpa using card_filter_add_card_filter_not (s := R) (fun z => z.col = true)
    rw [count,count] at total
    simp only [C,Bool.false_eq_true,ite_false,ite_true] at total
    omega

/-- **Single-side lifting from exit orders.** If both forward orders
meet the greedy prefix bounds and have the required total inversion
bound, any two different witnessed resolutions of the joined
diagram occur at a common ridge containing all prescribed sites. -/
theorem lift_cut_orders (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (diff : label S ≠ label T) (h : CutOrders p a E σ τ)
    (sx : PrefixLE p σ (exits P false)) (sy : PrefixLE p τ (exits P true))
    (bx : ∀ u v, u < v → v < p → σ u < σ v)
    (by' : ∀ u v, u < v → v < p → τ u < τ v)
    (cost : S.card + inversions σ (2*p) + inversions τ (2*p) ≤ 2*(p*p)+1)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k) (hl : onLine p a l)
    (ij : i ≠ j) (kl : k ≠ l)
    (c : ¬ uncrossed (Xcoord p i) (Ycoord p (E i)) (Xcoord p j) (Ycoord p (E j)))
    (d : ¬ uncrossed (Xcoord p k) (Ycoord p (E k)) (Xcoord p l) (Ycoord p (E l)))
    (e : (swap i j).trans E = exitPos S) (f : (swap k l).trans E = exitPos T) :
    ∃ U ∈ supports p a b, ∃ V ∈ supports p a b, label U = label S ∧ label V = label T ∧
      P ⊆ U ∧ P ⊆ V ∧ U ≠ V ∧ (U ∩ V).card + 1 = V.card := by
  obtain ⟨R,sub,ord,rfl,size⟩ := h.realize sx sy bx by'
  exact lift_common_ridge hs ht diff sub (by omega) ord hi hj hk hl ij kl c d e f

end SymFun.HookRibbon.Circular.Tours
