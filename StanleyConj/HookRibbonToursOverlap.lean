import StanleyConj.HookRibbonToursCrossing

/-!
# A common input for two repairs with different labels

For Theorem 2 of GPT Astra 6.3, *Integral mixed differences for
every hook by a shelling of the circular complex*, unpublished
`mixed_hook_tours.md`, §3 at `6a9e64d`, we show that the two repair
transpositions must share an input. If they were disjoint, on the
inputs of the first transposition the second repair would give both
the ridge outputs and the ridge blocks. The two noncrossing pairings
of these four endpoints contradict the block test.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j : ℕ} {F G R : Finset (Site p)} {x y : Site p} {s : Bool}

/-- If a repair exchanges two extended inputs, another repair on
the same line cannot fix both. -/
theorem disjoint_impossible
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = R) (hr' : G.erase y = R)
    (hs : side x = s) (hs' : side y = s)
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j)
    (xi : changeAt R x i = j) (xj : changeAt R x j = i)
    (yi : changeAt R y i = i) (yj : changeAt R y j = j) : False := by
  have f := extended_uncrossed hf hi hj ne
  have g := extended_uncrossed hg hi hj ne
  have uv := y_ne hg hi hj ne
  rw [repair_exit hx hs,repair_exit hx hs,hr,xi,xj] at f
  rw [repair_exit hy hs',repair_exit hy hs',hr',yi,yj] at g uv
  have bi := (repair_block hf hx hr hs hi hj xi).symm.trans
    (repair_block hg hy hr' hs' hi hi yi)
  have bj := (repair_block hf hx hr hs hj hi xj).symm.trans
    (repair_block hg hy hr' hs' hj hj yj)
  apply four_endpoints (x_ne hi hj ne) uv xy_ne xy_ne xy_ne xy_ne f g
  by_cases h : time (localSite x) < p*p
  · simp only [ite_eq_left h,ite_self] at bi bj
    exact .inr ⟨bj,bi⟩
  · simp only [ite_eq_right h,ite_self] at bi bj
    exact .inl ⟨bi,bj⟩

/-- **A common entry for changed labels.** There is at least one
input belonging to both transpositions. -/
theorem common_of_diff
    (hf : lineSupport F s ∈ supports p a b) (hg : lineSupport G s ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hr : F.erase x = R) (hr' : G.erase y = R)
    (hs : side x = s) (hs' : side y = s)
    (diff : label (lineSupport F s) ≠ label (lineSupport G s)) :
    ∃ c d, entry R x c = entry R y d := by
  by_contra! no
  have ext := entry_onLine hf hg hx hy hr hr' hs hs' diff
  apply disjoint_impossible hf hg hx hy hr hr' hs hs' (ext false) (ext true) (entries_ne R x)
  · exact swap_apply_left _ _
  · exact swap_apply_right _ _
  · exact swap_apply_of_ne_of_ne (no false false) (no false true)
  · exact swap_apply_of_ne_of_ne (no true false) (no true true)

end SymFun.HookRibbon.Circular.Tours
