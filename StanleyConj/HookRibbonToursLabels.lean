import StanleyConj.HookRibbonToursCircuits

/-!
# Recovering the joined permutation from the label

We prove the equivalence after equation (4) in Codex's unpublished
`bdd_circular_ridges.md`, §3 at `52e4bc7`. The fixed blank exits and the
physical arc test determine all but at most one input of the joined
permutation. Bijectivity determines the remaining one. This comparison uses
only the grids, for any two supports of the prescribed size with the same
rank bounds, including residual ranks.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b i j x y : ℕ} {S T : Finset (LSite p)}

/-- All positions beyond the joined word are fixed. -/
theorem exitPos_fixed (S : Finset (LSite p)) (hi : 2*p ≤ i) :
    exitPos S i = i := by
  have aux (n : ℕ) (hn : n ≤ length p) :
      pos (S.disjSum S) false n i = i := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pos,Equiv.trans_apply,ih (by omega)]
      exact move_fixed _ _ hn hi
  exact aux _ le_rfl

/-- A physical source whose path ends at a blank has just one possible
blank exit. All the other blank outputs have fixed preimages. -/
theorem exitPos_extra_general (h : S ∈ supports p a b)
    (hi : i < p) (hb : p ≤ exitPos S (p+i)) : exitPos S (p+i) = p+a := by
  have bound : exitPos S (p+i) < 2*p := pos_lt _ _ le_rfl (by omega)
  let j := exitPos S (p+i) - p
  have hj : j < p := by unfold j; omega
  have eq : exitPos S (p+i) = p+j := by unfold j; omega
  by_cases e : j = a
  · omega
  · have forced := fixed_blank_exits_general h hj e
    have := (exitPos S).injective (eq.trans forced.symm)
    omega

/-- For ordinary ranks the only possible blank partner is the extra blank. -/
theorem exitPos_extra (hp : p = a+b+1) (h : S ∈ supports p a b)
    (hi : i < p) (hb : p ≤ exitPos S (p+i)) : exitPos S (p+i) = p+a := by
  subst p
  exact exitPos_extra_general h hi hb

/-- Equal labels give equal joined permutations for all supports
of the prescribed size with the same rank bounds. -/
theorem exitPos_eq_of_label_general
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (lab : label S = label T) :
    exitPos S = exitPos T := by
  have rest (x : ℕ) (ne : x ≠ a) : exitPos S x = exitPos T x := by
    by_cases low : x < p
    · rw [fixed_blank_exits_general hs low ne,fixed_blank_exits_general ht low ne]
    by_cases high : 2*p ≤ x
    · rw [exitPos_fixed _ high,exitPos_fixed _ high]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt low)
    have hi : i < p := by omega
    by_cases sl : exitPos S (p+i) < p
    · have arc := (exitPos_iff_arcAt_general hs hi sl).mp rfl
      rw [lab] at arc
      exact ((exitPos_iff_arcAt_general ht hi sl).mpr arc).symm
    by_cases tl : exitPos T (p+i) < p
    · have arc := (exitPos_iff_arcAt_general ht hi tl).mp rfl
      rw [← lab] at arc
      exact (exitPos_iff_arcAt_general hs hi tl).mpr arc
    rw [exitPos_extra_general hs hi (le_of_not_gt sl),exitPos_extra_general ht hi (le_of_not_gt tl)]
  ext x
  by_cases ne : x ≠ a
  · exact rest _ ne
  obtain ⟨y,hy⟩ := (exitPos T).surjective (exitPos S x)
  by_cases ey : y = a
  · rw [show x = y by omega]
    rw [show x = y by omega] at hy
    exact hy.symm
  · have := (exitPos S).injective ((rest y ey).trans hy)
    omega

/-- At ordinary ranks equal labels give equal joined permutations. -/
theorem exitPos_eq_of_label (hp : p = a+b+1)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) (lab : label S = label T) :
    exitPos S = exitPos T := by
  subst p
  exact exitPos_eq_of_label_general hs ht lab

/-- The test for the unordered physical endpoints can be written in
the forward source indices. -/
theorem exitPos_pair_general (hs : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) :
    exitPos S (p+i) = p-1-j ↔ (2*i,2*j+1) ∈ label S ∨ (2*j+1,2*i) ∈ label S := by
  rw [exitPos_iff_arcAt_general hs hi (show p-1-j < p by omega),arcAt,
    show 2*p-1-2*(p-1-j) = 2*j+1 by omega]

/-- The ordinary exit test with the second physical input in forward order. -/
theorem exitPos_pair (hp : p = a+b+1) (hs : S ∈ supports p a b)
    (hi : i < p) (hj : j < p) :
    exitPos S (p+i) = p-1-j ↔ (2*i,2*j+1) ∈ label S ∨ (2*j+1,2*i) ∈ label S := by
  subst p
  exact exitPos_pair_general hs hi hj

/-- The joined permutation specifies every arc, including the order
of its endpoints, since the smaller endpoint is always first. -/
theorem label_mem_of_exitPos_eq_general
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (eq : exitPos S = exitPos T) (arc : (x,y) ∈ label S) : (x,y) ∈ label T := by
  have lt : x < y := ((label_matching S).arc _ arc).1
  have back : (y,x) ∉ label T := fun h => lt.asymm ((label_matching T).arc _ h).1
  obtain ⟨c,i,j,hi,hj,rfl,rfl,_⟩ := joined_of_label_general hs arc
  cases c
  · have e := (exitPos_pair_general hs hi hj).mpr (.inl arc)
    rw [eq] at e
    exact ((exitPos_pair_general ht hi hj).mp e).resolve_right back
  · have e := (exitPos_pair_general hs hj hi).mpr (.inr arc)
    rw [eq] at e
    exact ((exitPos_pair_general ht hj hi).mp e).resolve_left back

/-- An arc of one ordinary support belongs to any other with the same permutation. -/
theorem label_mem_of_exitPos_eq (hp : p = a+b+1)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (eq : exitPos S = exitPos T) (arc : (x,y) ∈ label S) : (x,y) ∈ label T := by
  subst p
  exact label_mem_of_exitPos_eq_general hs ht eq arc

/-- **The label determines the joined permutation and conversely**,
for all supports of the same size and rank bounds. The conclusion
on labels is equality as lists, in the order produced by the stack. -/
theorem exitPos_eq_iff_label_general
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) :
    exitPos S = exitPos T ↔ label S = label T := by
  refine ⟨fun eq => ?_,exitPos_eq_of_label_general hs ht⟩
  have marks : marked S = marked T := by
    ext k
    rw [marked_iff_start (mem_filter.mp hs).2,marked_iff_start (mem_filter.mp ht).2]
    constructor
    · intro mem
      obtain ⟨⟨x,y⟩,arc,e⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨(x,y),label_mem_of_exitPos_eq_general hs ht eq arc,e⟩
    · intro mem
      obtain ⟨⟨x,y⟩,arc,e⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨(x,y),label_mem_of_exitPos_eq_general ht hs eq.symm arc,e⟩
  unfold label
  rw [marks]

/-- Two ordinary supports have equal permutations exactly when their labels agree. -/
theorem exitPos_eq_iff_label (hp : p = a+b+1)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b) :
    exitPos S = exitPos T ↔ label S = label T := by
  subst p
  exact exitPos_eq_iff_label_general hs ht

end SymFun.HookRibbon.Circular.Tours
