import StanleyConj.HookRibbonToursSwitch
import StanleyConj.HookRibbonToursReduced

/-!
# A common entry at opposite positions for equal labels

We prove the one-label case of Theorem 2 of GPT Astra 6.3, *Integral
mixed differences for every hook by a shelling of the circular complex*,
unpublished `mixed_hook_tours.md` at `6a9e64d`, §3. The one-switch rule
identifies the pair of inputs. We exclude equal order at the switches
using reducedness in the two repairs separately. Any intermediate
crossing in the first grid would repeat the earlier crossing in one
repair. Any such crossing in the second grid would repeat the later
crossing in the other. This avoids a further input on shortest orders.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j t u v : ℕ} {F G R : Finset (Site p)} {x y : Site p} {s : Bool}

/-- The restriction to the requested line in its own coordinates. -/
def lineSupport (F : Finset (Site p)) (s : Bool) :=
  (univ : Finset (LSite p)).filter (fun x => lineSite s x ∈ F)

/-- A line restriction of a disjoint sum recovers the corresponding support. -/
theorem lineSupport_disjSum (L R : Finset (LSite p)) (s : Bool) :
    lineSupport (L.disjSum R) s = if s then R else L := by
  ext x
  cases s <;> simp [lineSupport,lineSite]

/-- The full time evolution on a side can be computed with just that
line's support, on the first side. -/
theorem pos_support (F : Finset (Site p)) (s : Bool) (t : ℕ) :
    pos F s t = pos ((lineSupport F s).disjSum (lineSupport F s)) false t := by
  have split : F = (lineSupport F false).disjSum (lineSupport F true) := by
    ext x
    cases x <;> simp [lineSupport,lineSite]
  conv => lhs; rw [split,pos_line]
  cases s <;> rfl

/-- A comparison followed by a reversal in the first grid cannot
return to its original order before the join. -/
theorem line_first_general (h : lineSupport F s ∈ supports p a b)
    (htu : t ≤ u) (huv : u ≤ v) (hv : v ≤ p*p)
    (l : pos F s t i < pos F s t j) (m : pos F s u j < pos F s u i) :
    pos F s v j < pos F s v i := by
  rw [pos_support] at l m ⊢
  exact first_no_repeat_general h htu huv hv l m

/-- On an ordinary line the first grid has no repeated reversals. -/
theorem line_first (hp : p = a+b+1) (h : lineSupport F s ∈ supports p a b)
    (htu : t ≤ u) (huv : u ≤ v) (hv : v ≤ p*p)
    (l : pos F s t i < pos F s t j) (m : pos F s u j < pos F s u i) :
    pos F s v j < pos F s v i := by
  subst p
  exact line_first_general h htu huv hv l m

/-- The analogous order assertion from the join to the end. -/
theorem line_second_general (h : lineSupport F s ∈ supports p a b)
    (hi : i < 2*p) (hj : j < 2*p) (ht : p*p ≤ t) (htu : t ≤ u)
    (huv : u ≤ v) (hv : v ≤ length p)
    (l : pos F s t i < pos F s t j) (m : pos F s u j < pos F s u i) :
    pos F s v j < pos F s v i := by
  rw [pos_support] at l m ⊢
  exact second_no_repeat_general h hi hj ht htu huv hv l m

/-- On an ordinary line the second grid has no repeated reversals. -/
theorem line_second (hp : p = a+b+1) (h : lineSupport F s ∈ supports p a b)
    (hi : i < 2*p) (hj : j < 2*p) (ht : p*p ≤ t) (htu : t ≤ u)
    (huv : u ≤ v) (hv : v ≤ length p)
    (l : pos F s t i < pos F s t j) (m : pos F s u j < pos F s u i) :
    pos F s v j < pos F s v i := by
  subst p
  exact line_second_general h hi hj ht htu huv hv l m

/-- If both repairs induce the same pair of entries in the same
order, the path order reverses twice in one of the two repaired grids.
Here the first switch is earlier in joined time. -/
theorem same_order_impossible_general
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side y) ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = G.erase y)
    (hs : side x = side y) (ht : time (localSite x) < time (localSite y))
    (e₀ : entry (F.erase x) x false = entry (F.erase x) y false)
    (e₁ : entry (F.erase x) x true = entry (F.erase x) y true) : False := by
  let R := F.erase x
  let u := entry R x false
  let v := entry R x true
  let m := time (localSite x)
  let n := time (localSite y)
  have ex : x ∉ R := notMem_erase _ _
  have ey : y ∉ R := by unfold R; rw [hr]; exact notMem_erase _ _
  have ne : m+1 ≤ n := ht
  have mx : pos R (side x) m u < pos R (side x) m v := by
    simp [u,v,m,pos_entry]
  have mx' : pos R (side x) (m+1) v < pos R (side x) (m+1) u := by
    simp [u,v,m,pos_after_cross ex]
  have ny : pos R (side x) n u < pos R (side x) n v := by
    change entry R x false = entry R y false at e₀
    change entry R x true = entry R y true at e₁
    unfold u v n
    rw [e₀,e₁,hs,pos_entry,pos_entry]
    simp
  have ny' : pos R (side x) (n+1) v < pos R (side x) (n+1) u := by
    change entry R x false = entry R y false at e₀
    change entry R x true = entry R y true at e₁
    unfold u v n
    rw [e₀,e₁,hs,pos_after_cross ey,pos_after_cross ey]
    simp
  have before (r : ℕ) (le : r ≤ n) :
      pos G (side y) r = pos R (side x) r := by
    rw [pos_before G y le,← hr,← hs]
  have first (r : ℕ) (lo : m+1 ≤ r) (le : r ≤ n) (bound : r ≤ p*p) :
      pos R (side x) r v < pos R (side x) r u := by
    rw [← before r le]
    apply line_first_general hg (t := m) (u := m+1) (by omega) lo bound
    · rw [before m (by omega)]
      exact mx
    · rw [before (m+1) ne]
      exact mx'
  by_cases h : n ≤ p*p
  · exact ny.asymm (first n ne le_rfl h)
  let r := max (p*p) (m+1)
  have mr : m+1 ≤ r := le_max_right _ _
  have rn : r ≤ n := max_le (by omega) ne
  have mid : pos R (side x) r v < pos R (side x) r u := by
    rcases max_choice (p*p) (m+1) with e | e
    · exact first r mr rn e.le
    · rwa [show r = m+1 from e]
  have afterU (q : ℕ) (lo : m+1 ≤ q) :
      pos F (side x) q u = pos R (side x) q v := by
    rw [pos_after hx lo]
    exact congrArg (pos R (side x) q) (swap_apply_left u v)
  have afterV (q : ℕ) (lo : m+1 ≤ q) :
      pos F (side x) q v = pos R (side x) q u := by
    rw [pos_after hx lo]
    exact congrArg (pos R (side x) q) (swap_apply_right u v)
  have twist := line_second_general hf (entry_bound R x false) (entry_bound R x true)
    (t := r) (u := n) (v := n+1) (le_max_left _ _) rn (by omega) (time_lt (localSite y))
    (by change pos F _ r u < pos F _ r v; rw [afterU r mr,afterV r mr]; exact mid)
    (by change pos F _ n v < pos F _ n u; rw [afterV n ne,afterU n ne]; exact ny)
  change pos F _ (n+1) v < pos F _ (n+1) u at twist
  rw [afterV _ (by omega),afterU _ (by omega)] at twist
  exact ny'.asymm twist

/-- In ordinary ranks the entry pair cannot occur twice in the same order. -/
theorem same_order_impossible (hp : p = a+b+1)
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side y) ∈ supports p a b)
    (hx : x ∈ F) (hr : F.erase x = G.erase y)
    (hs : side x = side y) (ht : time (localSite x) < time (localSite y))
    (e₀ : entry (F.erase x) x false = entry (F.erase x) y false)
    (e₁ : entry (F.erase x) x true = entry (F.erase x) y true) : False := by
  subst p
  exact same_order_impossible_general hf hg hx hr hs ht e₀ e₁

/-- **Common entry at opposite positions for equal outputs.**
The one-switch transposition is the same in both repairs. Reducedness
in the two repairs excludes equal order, leaving opposite orders. -/
theorem opposite_entries_of_exit_general
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side y) ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hne : x ≠ y) (hr : F.erase x = G.erase y)
    (hs : side x = side y)
    (he : exitPos (lineSupport F (side x)) = exitPos (lineSupport G (side y))) :
    entry (F.erase x) x false = entry (F.erase x) y true ∧
    entry (F.erase x) x true = entry (F.erase x) y false := by
  have out : pos F (side x) (length p) = pos G (side y) (length p) := by
    rw [pos_support,pos_support G]
    exact he
  rcases switch_orders hx hy hr hs out with ⟨l,r⟩ | ok
  · exfalso
    rcases lt_or_gt_of_ne (time_ne hne hs) with lt | gt
    · exact same_order_impossible_general hf hg hx hr hs lt l r
    · rw [hr] at l r
      exact same_order_impossible_general hg hf hy hr.symm hs.symm gt l.symm r.symm
  · exact ok

/-- Two ordinary repairs with equal joined permutations have opposite entries. -/
theorem opposite_entries_of_exit (hp : p = a+b+1)
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side y) ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hne : x ≠ y) (hr : F.erase x = G.erase y)
    (hs : side x = side y)
    (he : exitPos (lineSupport F (side x)) = exitPos (lineSupport G (side y))) :
    entry (F.erase x) x false = entry (F.erase x) y true ∧
    entry (F.erase x) x true = entry (F.erase x) y false := by
  subst p
  exact opposite_entries_of_exit_general hf hg hx hy hne hr hs he

/-- **Equal-label exchange on one line, including residual ranks.**
The two changed sides are required to agree. The only size and rank
conditions are the two support memberships. Both choices of the
common entry give opposite positions in the ridge word. -/
theorem opposite_entries_of_label_general
    (hf : lineSupport F (side x) ∈ supports p a b)
    (hg : lineSupport G (side y) ∈ supports p a b)
    (hx : x ∈ F) (hy : y ∈ G) (hne : x ≠ y) (hr : F.erase x = G.erase y)
    (hs : side x = side y)
    (hl : label (lineSupport F (side x)) = label (lineSupport G (side y))) (c : Bool) :
    entry (F.erase x) x c = entry (F.erase x) y (!c) := by
  have pair := opposite_entries_of_exit_general hf hg hx hy hne hr hs
    (exitPos_eq_of_label_general hf hg hl)
  cases c
  · exact pair.1
  · exact pair.2

/-- Restricting a facet to either line gives a largest support of the
corresponding ranks. -/
theorem facet_line {F : Finset (Site (a+b+1))} (hf : F ∈ circularFacets a b) (s : Bool) :
    lineSupport F s ∈ supports (a+b+1) (if s then b else a) (if s then a else b) := by
  obtain ⟨⟨L,R⟩,hm,rfl⟩ := mem_image.mp hf
  obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp hm).1
  rw [lineSupport_disjSum]
  cases s
  · exact hl
  · exact hr

/-- **The same-label case of the ordinary ridge test** of Theorem 2
in `mixed_hook_tours.md`, §3. Equality is needed only for the labels of
the changed line. Both choices of common entry work. -/
theorem ridgeEntries_of_label {F G : Finset (Site (a+b+1))} {x y : Site (a+b+1)}
    (hf : F ∈ circularFacets a b) (hg : G ∈ circularFacets a b)
    (hx : x ∈ F) (hy : y ∈ G) (hne : x ≠ y) (hr : F.erase x = G.erase y)
    (hl : label (lineSupport F (side x)) = label (lineSupport G (side y))) (c : Bool) :
    entry (F.erase x) x c = entry (F.erase x) y (!c) := by
  have hs := side_eq_of_shared hf hg hx hy hr
  have f := facet_line hf (side x)
  have g : lineSupport G (side y) ∈
      supports (a+b+1) (if side x then b else a) (if side x then a else b) := by
    rw [hs]
    exact facet_line hg (side y)
  exact opposite_entries_of_label_general f g hx hy hne hr hs hl c

end SymFun.HookRibbon.Circular.Tours
