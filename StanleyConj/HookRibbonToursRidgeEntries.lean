import StanleyConj.HookRibbonToursOverlap

/-!
# Opposite entries on every ordinary shared ridge

This proves the entry criterion of Theorem 2 in GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md`, §3 at `6a9e64d`.
For changed labels, the two transpositions share exactly one input.
If the common input were in the same position, the two repaired words
would impose incompatible crossing and block orders on six endpoints.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b : ℕ} {F G R : Finset (Site p)} {x y : Site p} {s : Bool}

/-- At distinct repairs with different labels the shared input cannot
be on the same side of the compared pair. Here the repair at `x` occurs
earlier in joined time. The first crossing is read in the repair at
`y` and the second in the repair at `x`. -/
theorem same_position_impossible
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = R) (hr' : G.erase y = R)
    (hs : side x = s) (hs' : side y = s)
    (diff : label (lineSupport F s) ≠ label (lineSupport G s))
    (ht : time (localSite x) < time (localSite y)) (c : Bool)
    (eq : entry R x c = entry R y c) : False := by
  let i := entry R x c
  let j := entry R x (!c)
  let k := entry R y (!c)
  have hi : onLine p a i := entry_onLine hf hg hx hy hr hr' hs hs' diff c
  have hj : onLine p a j := entry_onLine hf hg hx hy hr hr' hs hs' diff (!c)
  have hk : onLine p a k := entry_onLine hg hf hy hx hr' hr hs' hs diff.symm (!c)
  have tx : changeAt R x = swap i j := changeAt_pair (c := c) rfl rfl
  have ty : changeAt R y = swap i k := changeAt_pair eq.symm rfl
  have ij : i ≠ j := entries_ne_not R x c
  have ik : i ≠ k := by unfold i k; rw [eq]; exact entries_ne_not R y c
  have jk : j ≠ k := by
    intro e
    apply distinct_changes hf hg hx hy hr hr' hs hs' diff
    rw [tx,ty,e]
  have xi : changeAt R x i = j := by rw [tx,swap_apply_left]
  have xj : changeAt R x j = i := by rw [tx,swap_apply_right]
  have xk : changeAt R x k = k := by rw [tx,swap_apply_of_ne_of_ne ik.symm jk.symm]
  have yi : changeAt R y i = k := by rw [ty,swap_apply_left]
  have yj : changeAt R y j = j := by rw [ty,swap_apply_of_ne_of_ne ij.symm jk]
  have yk : changeAt R y k = i := by rw [ty,swap_apply_right]
  have ex : x ∉ R := by rw [← hr]; exact notMem_erase _ _
  have ey : y ∉ R := by rw [← hr']; exact notMem_erase _ _
  have h₁ := crossing_of_pos hg hi hj ex hs c (by
    intro q _ hq
    rw [← hs',pos_before G y (le_trans hq ht),hr',hs']
    exact ⟨rfl,rfl⟩)
  have h₂ := crossing_of_pos hf hj hk ey hs' c (by
    intro q hq _
    have after (z : ℕ) : pos F s q z = pos R s q (changeAt R x z) := by
      rw [← hs,pos_after hx (lt_of_lt_of_le ht hq),hr]
      rfl
    rw [after,after,xj,xk,← eq]
    exact ⟨rfl,rfl⟩)
  have bi := (repair_block hf hx hr hs hi hj xi).symm.trans
    (repair_block hg hy hr' hs' hi hk yi)
  have bj := (repair_block hf hx hr hs hj hi xj).symm.trans
    (repair_block hg hy hr' hs' hj hj yj)
  have bk := (repair_block hf hx hr hs hk hk xk).symm.trans
    (repair_block hg hy hr' hs' hk hi yk)
  simp only [ite_self] at bj bk
  have f₁ := extended_uncrossed hf hi hj ij
  have f₂ := extended_uncrossed hf hi hk ik
  have f₃ := extended_uncrossed hf hj hk jk
  have g₁ := extended_uncrossed hg hi hj ij
  have g₂ := extended_uncrossed hg hi hk ik
  have g₃ := extended_uncrossed hg hj hk jk
  have uv := y_ne hf hj hi ij.symm
  have uw := y_ne hf hj hk jk
  have vw := y_ne hf hi hk ik
  simp only [repair_exit hx hs,hr,xi,xj,xk] at f₁ f₂ f₃ uv uw vw h₂
  simp only [repair_exit hy hs',hr',yi,yj,yk] at g₁ g₂ g₃ h₁
  exact six_endpoints (fun h => ht.trans h) (x_ne hi hj ij) (x_ne hi hk ik) (x_ne hj hk jk)
    uv uw vw xy_ne xy_ne xy_ne xy_ne xy_ne xy_ne xy_ne
    f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ bi bj bk

/-- **Changed-label exchange on one line in all ranks.** The common
input of the distinct transpositions occurs on opposite sides. -/
theorem opposite_entries_of_diff
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hne : x ≠ y) (hr : F.erase x = G.erase y)
    (hs : side x = s) (hs' : side y = s)
    (diff : label (lineSupport F s) ≠ label (lineSupport G s)) :
    ∃ c, entry (F.erase x) x c = entry (F.erase x) y (!c) := by
  obtain ⟨c,d,e⟩ := common_of_diff hf hg hx hy rfl hr.symm hs hs' diff
  have ne : c ≠ d := by
    rintro rfl
    rcases lt_or_gt_of_ne (time_ne hne (hs.trans hs'.symm)) with h | h
    · exact same_position_impossible hf hg hx hy rfl hr.symm hs hs' diff h c e
    · exact same_position_impossible hg hf hy hx hr.symm rfl hs' hs diff.symm h c e.symm
  have hd : d = !c := by
    cases c <;> cases d <;> first | rfl | exact (ne rfl).elim
  exact ⟨c,hd ▸ e⟩

/-- **Single-line entry criterion in all ranks.** Two repairs on
one side with a common deletion compare a shared input at opposite
positions. The only rank conditions are the memberships of the two
line supports, so this also applies when `p = a+b`. -/
theorem opposite_entries_general
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side y) ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hne : x ≠ y) (hr : F.erase x = G.erase y)
    (hs : side x = side y) :
    ∃ c, entry (F.erase x) x c = entry (F.erase x) y (!c) := by
  by_cases hl : label (lineSupport F (side x)) = label (lineSupport G (side y))
  · exact ⟨false,opposite_entries_of_label_general hf hg hx hy hne hr hs hl false⟩
  rw [← hs] at hl hg
  exact opposite_entries_of_diff hf hg hx hy hne hr rfl hs.symm hl

/-- **Ordinary ridge entry criterion**, Theorem 2 of
`mixed_hook_tours.md`, §3. Any two distinct repairs of a shared ridge
compare a common input at opposite positions. -/
theorem ridgeEntries_holds (a b : ℕ) : RidgeEntries a b := by
  intro F hf G hg x hx y hy hne hr
  have hs := side_eq_of_shared hf hg hx hy hr
  refine opposite_entries_general (facet_line hf (side x)) ?_ hx hy hne hr hs
  rw [hs]
  exact facet_line hg (side y)

/-- **Opposite signs at shared ridges** in every ordinary rank.
Apply the circuit comparison to the entry criterion. -/
theorem opposite_holds (a b : ℕ) : (grid a b).Opposite (circularFacets a b) :=
  opposite_of_entries (facetCircuits_holds a b) (ridgeEntries_holds a b)

end SymFun.HookRibbon.Circular.Tours
