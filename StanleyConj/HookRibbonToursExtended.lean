import StanleyConj.HookRibbonToursMoving

/-!
# Endpoints on the extended alternating line

We use the rotation in Theorem 2 of GPT Astra 6.3, unpublished
`mixed_hook_tours.md`, §3 at `6a9e64d`. The extra X precedes the extra
Y. This is the input order on each colour, counting second-grid inputs
in the reverse of joined exit order. We prove how the half of the join
is read from these endpoints and how to recognize exposed positions.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i j k l : ℕ} {S : Finset (LSite p)}

/-- Extended X coordinate of a joined input. Only the extra blank
is used among the blanks. -/
def Xcoord (p i : ℕ) := 2*(i+1-p)

/-- Extended Y coordinate of a joined output. The frontier at the
second input is read in reverse. -/
def Ycoord (p j : ℕ) := 2*(p-j)+1

/-- Extended inputs have the order of their initial positions. -/
theorem x_order (hi : onLine p a i) (hj : onLine p a j) :
    Xcoord p i < Xcoord p j ↔ i < j := by
  unfold Xcoord
  unfold onLine at *
  omega

/-- Among the blanks only the extra blank can be the exit of an
input on the extended line. -/
theorem output_onLine (h : S ∈ supports p a b) (hi : onLine p a i)
    (hj : p ≤ exitPos S i) : exitPos S i = p+a := by
  have bound : exitPos S i < 2*p := pos_lt _ _ le_rfl hi.1
  by_contra neq
  have e := fixed_blank_exits_general h (i := exitPos S i-p) (by omega) (by omega)
  have same : exitPos S i = exitPos S (exitPos S i-p) := by rw [e]; omega
  have := (exitPos S).injective same
  unfold onLine at hi
  omega

/-- The output coordinates reverse the joined exit order on the
extended line. -/
theorem y_order (h : S ∈ supports p a b)
    (hi : onLine p a i) (hj : onLine p a j) :
    Ycoord p (exitPos S i) < Ycoord p (exitPos S j) ↔ exitPos S j < exitPos S i := by
  have := output_onLine h hi
  have := output_onLine h hj
  unfold Ycoord
  omega

/-- Distinct extended inputs have different X positions. -/
theorem x_ne (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j) :
    Xcoord p i ≠ Xcoord p j := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact ((x_order hi hj).mpr h).ne
  · exact ((x_order hj hi).mpr h).ne'

/-- Distinct extended inputs on a supported line have different Y partners. -/
theorem y_ne (h : S ∈ supports p a b)
    (hi : onLine p a i) (hj : onLine p a j) (ne : i ≠ j) :
    Ycoord p (exitPos S i) ≠ Ycoord p (exitPos S j) := by
  rcases lt_or_gt_of_ne ((exitPos S).injective.ne ne) with l | l
  · exact ((y_order h hj hi).mpr l).ne'
  · exact ((y_order h hi hj).mpr l).ne

/-- X and Y positions are disjoint by parity. -/
theorem xy_ne : Xcoord p i ≠ Ycoord p j := by
  unfold Xcoord Ycoord
  omega

/-- A physical arc records its two grid indices, regardless of orientation. -/
theorem arc_indices (h : S ∈ supports p a b)
    (he : (i,j) ∈ label S) :
    ∃ x y, x < p ∧ y < p ∧ exitPos S (p+x) = y ∧
      ((i = 2*x ∧ j = 2*p-1-2*y) ∨ (j = 2*x ∧ i = 2*p-1-2*y)) := by
  obtain ⟨c,x,y,hx,hy,rfl,rfl,_⟩ := joined_of_label_general h he
  cases c
  · exact ⟨x,p-1-y,hx,by omega,(exitPos_pair_general h hx hy).mpr (.inl he),
      .inl ⟨rfl,by simp; omega⟩⟩
  · exact ⟨y,p-1-x,hy,by omega,(exitPos_pair_general h hy hx).mpr (.inr he),
      .inr ⟨rfl,by simp; omega⟩⟩

/-- A physical X connected to the extra Y is exposed. -/
theorem exposed_x (h : S ∈ supports p a b)
    (hb : p ≤ exitPos S (p+i)) : ¬ Paired (label S) (2*i) := by
  rintro ⟨⟨u,v⟩,he,mem⟩
  obtain ⟨x,y,hx,hy,e,ord⟩ := arc_indices h he
  change u = 2*i ∨ v = 2*i at mem
  have : x = i := by omega
  subst x
  omega

/-- A physical Y connected to the extra X is exposed. -/
theorem exposed_y (h : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) (he : exitPos S i = j) :
    ¬ Paired (label S) (2*p-1-2*j) := by
  rintro ⟨⟨u,v⟩,ha,mem⟩
  obtain ⟨x,y,hx,hy,e,ord⟩ := arc_indices h ha
  change u = 2*p-1-2*j ∨ v = 2*p-1-2*j at mem
  have : y = j := by omega
  have := (exitPos S).injective (e.trans (by omega : y = exitPos S i))
  omega

/-- When the extra blank exists, it exits in the right half of the first grid. -/
theorem extra_right (h : S ∈ supports p a b) (ha : a < p) : p ≤ exits S false a := by
  have rank := (support_equality_general h).1
  by_contra! lt
  have top := top_full S false 0
  unfold topGE at top
  rw [Nat.add_zero,Nat.sub_zero] at top
  have before := blank_position S false ha
  have count := countGE_lipschitz (exits S false) p (show exits S false a + 1 ≤ p from lt)
  rw [countGE_succ,Equiv.symm_apply_apply,ite_eq_right ha.not_ge,Nat.add_zero] at count
  omega

/-- The X input of a path uses the right half precisely when it is
the earlier extended endpoint. -/
theorem block_iff (h : S ∈ supports p a b) (hi : onLine p a i) :
    p ≤ exits S false i ↔ Xcoord p i < Ycoord p (exitPos S i) := by
  by_cases low : i < p
  · have ha : a < p := by rw [← hi.2 low]; exact low
    have := extra_right h ha
    rw [hi.2 low]
    unfold Xcoord Ycoord
    omega
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
  have hx : x < p := by have := hi.1; omega
  rw [← marked_iff_right S false hx,Bool.toNat_false,Nat.add_zero]
  unfold Xcoord Ycoord
  by_cases out : exitPos S (p+x) < p
  · have arc := (exitPos_iff_arcAt_general h hx out).mp rfl
    rcases arc with arc | arc
    · have hh := (label_matching S).arc _ arc
      have lt : 2*x < 2*p-1-2*exitPos S (p+x) := hh.1
      have hm : 2*x ∈ marked S := of_decide_eq_true hh.2.2.2.1
      exact iff_of_true hm (by omega)
    · have hh := (label_matching S).arc _ arc
      have lt : 2*p-1-2*exitPos S (p+x) < 2*x := hh.1
      have hm : 2*x ∉ marked S := of_decide_eq_false hh.2.2.2.2
      exact iff_of_false hm (by omega)
  · have empty := exposed_x h (le_of_not_gt out)
    refine iff_of_false ?_ (by omega)
    intro hmark
    obtain ⟨e,he,eq⟩ := List.mem_map.mp ((marked_iff_start (mem_filter.mp h).2 _).mp hmark)
    exact empty ⟨e,he,.inl eq⟩

end SymFun.HookRibbon.Circular.Tours
