import StanleyConj.HookRibbonToursInteriorOrder

/-!
# Fixed-path contacts outside the positive set have another repair

We give the sorting and exchange argument for Theorem 3 of GPT Astra
6.3, *Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md`, §4 at `6a9e64d`.
It also applies to the fixed paths of `residual_tour.md`, §3, Lemma 4
at `8709e14`. We express the order constraints in the original repair.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j : ℕ} {F G R : Finset (Site p)} {s : Bool} {x : Site p}

/-- Without a same-label repair the two inputs are ordered at the
join. They are ordered at each end on the contact side of the join,
and at both ends when their blocks coincide. -/
theorem forced_orders (hg : lineSupport G (side x) ∈ supports p a b)
    (hx : x ∈ G) (hr : G.erase x = R) (hs : side x = s)
    (hi : entry R x false = i) (hj : entry R x true = j)
    (no : ¬ LineRepair a b G x) :
    pos G s (p*p) i < pos G s (p*p) j ∧
    (time (localSite x) < p*p ∨ SameHalf G s i j → i < j) ∧
    (p*p ≤ time (localSite x) ∨ SameHalf G s i j →
      pos G s (length p) i < pos G s (length p) j) := by
  have order := fun t => no_repair_order (t := t) hg hx hr hs hi hj no
  have m := time_lt (localSite x)
  have cut : p*p ≤ length p := by unfold length; omega
  obtain ⟨l,r⟩ := repair_positions hx hr hs hi hj (p*p)
  have half : SameHalf G s i j → SameHalf R s i j := by
    unfold SameHalf
    rw [l,r]
    split
    · exact Iff.symm
    · exact id
  refine ⟨?_,?_,?_⟩
  · rw [l,r]
    split
    next h => exact (order _).2 h cut (.inr (.inl le_rfl))
    next h => exact (order _).1 (le_of_not_gt h) (.inr (.inl le_rfl))
  · intro h
    exact (order 0).1 (Nat.zero_le _) (h.imp_right fun e => .inr (half e))
  · intro h
    obtain ⟨l',r'⟩ := repair_positions hx hr hs hi hj (length p)
    rw [l',r',ite_eq_left m,ite_eq_left m]
    exact (order _).2 m le_rfl (h.imp_right fun e => .inr (half e))

/-- **Fixed-path exchange.** Suppose a ridge contains every positive
comparison of a witness involving a fixed path. In any completion,
failure of the same-label exchange implies that both compared paths
are nonfixed. No rank-sum hypothesis or label comparison with the
witness is needed. -/
theorem onLine_of_no_repair
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side x) ∈ supports p a b) (hx : x ∈ G)
    (keep : KeepsPositive F (G.erase x) (side x) a) (no : ¬ LineRepair a b G x) :
    onLine p a (entry (G.erase x) x false) ∧ onLine p a (entry (G.erase x) x true) := by
  let R := G.erase x
  let s := side x
  let i := entry R x false
  let j := entry R x true
  have bi : i < 2*p := entry_bound _ _ _
  have bj : j < 2*p := entry_bound _ _ _
  have m := time_lt (localSite x)
  obtain ⟨join,start,finish⟩ := forced_orders (i := i) (j := j) hg hx rfl rfl rfl rfl no
  obtain ⟨l,r⟩ := repair_positions (i := i) (j := j) hx rfl rfl rfl rfl (p*p)
  obtain ⟨_,r'⟩ := repair_positions (i := i) (j := j) hx rfl rfl rfl rfl (length p)
  rw [ite_eq_left m] at r'
  have cut : p*p ≤ length p := by unfold length; omega
  have notEarly (pi : i < p) (ai : i < a) : False := by
    have up := keep.upper hf pi ai (j := i) le_rfl le_rfl
    rw [fixed_end hf pi ai.ne,← r'] at up
    have later : pos G s (length p) i < pos G s (length p) j := by
      apply finish
      by_cases h : time (localSite x) < p*p
      · have atJoin := keep.upper hf pi ai (j := i) le_rfl cut
        rw [ite_eq_left h] at r
        exact .inr (iff_of_true ((blank_join hg pi).mpr ai)
          (by rw [r]; exact atJoin.trans_lt ((blank_join hf pi).mpr ai)))
      · exact .inl (le_of_not_gt h)
    rw [fixed_end hg pi ai.ne] at later
    exact up.not_gt later
  have notLate (pj : j < p) (aj : a < j) : False := by
    have low : p+j ≤ pos R s (length p) i := by rw [← r',fixed_end hg pj aj.ne']
    have earlier : i < j := by
      apply start
      by_cases h : time (localSite x) < p*p
      · exact .inl h
      · have atJoin := keep.lowerBound hf pj aj low cut
        rw [ite_eq_right h] at l
        exact .inr (iff_of_false (by
          rw [l]
          exact fun lt => aj.asymm ((blank_join hf pj).mp (atJoin.trans_lt lt)))
          (fun lt => aj.asymm ((blank_join hg pj).mp lt)))
    have lo : j ≤ i := keep.lowerBound hf pj aj low (Nat.zero_le _)
    exact lo.not_gt earlier

  refine ⟨⟨bi,fun pi => ?_⟩,⟨bj,fun pj => ?_⟩⟩
  · change i < p at pi
    change i = a
    rcases lt_trichotomy i a with lt|eq|gt
    · exact (notEarly pi lt).elim
    · exact eq
    have right : p ≤ pos G s (p*p) i :=
      le_of_not_gt (fun lt => gt.asymm ((blank_join hg pi).mp lt))
    have same : SameHalf G s i j := iff_of_false right.not_gt (right.trans join.le).not_gt
    have late := finish (.inr same)
    rw [fixed_end hg pi gt.ne'] at late
    have onJ : onLine p a j := by
      refine ⟨bj,fun pj => ?_⟩
      have := start (.inr same)
      exact (notLate pj (gt.trans this)).elim
    rw [pos_support] at late
    change p+i < exitPos (lineSupport G (side x)) j at late
    have := output_onLine hg onJ (by omega)
    omega
  · change j < p at pj
    change j = a
    rcases lt_trichotomy j a with lt|eq|gt
    · have left := (blank_join hg pj).mpr lt
      have earlier := start (.inr (iff_of_true (join.trans left) left))
      exact (notEarly (earlier.trans pj) (earlier.trans lt)).elim
    · exact eq
    · exact (notLate pj gt).elim

end SymFun.HookRibbon.Circular.Tours
