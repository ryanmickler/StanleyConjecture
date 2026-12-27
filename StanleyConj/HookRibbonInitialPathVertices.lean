import StanleyConj.HookRibbonInitialPathCut

/-!
# Physical vertices in the two local orderings

For the matching construction in Codex, `bdd_circular_loops.md` §§4–5 at
52e4bc7 (unpublished), identify a physical vertex by its local X input
in one of the two joined grids. The Y indices in the physical matrix
will therefore be reversed. The join also proves uniqueness of each
colour of exposed position.
-/

namespace SymFun.HookRibbon.Circular

open Tours Finset

variable {a b p : ℕ} {S : Finset (LSite p)} {s : Bool} {x y : Blank p}

/-- Physical positions in either local ordering. The first argument
is the line orientation, with true denoting the top. -/
def pathPos (s : Bool) (x : Blank p) := physicalX p (if s then x.1 else !x.1) x.2.val

/-- Local positions are in the physical range. -/
theorem pathPos_lt (s : Bool) (x : Blank p) : pathPos s x < 2*p := by
  obtain ⟨c,i⟩ := x
  cases s <;> cases c <;> simp [pathPos,physicalX] <;> omega

/-- The local orderings are reflections of one another. -/
theorem pathPos_reflect (s : Bool) (x : Blank p) :
    pathPos s x + pathPos (!s) x = 2*p-1 := by
  obtain ⟨c,i⟩ := x
  cases s <;> cases c <;> simp [pathPos,physicalX] <;> omega

/-- Vertices of the same physical colour have equal parity in either
ordering, with a parity reversal between orderings. -/
theorem pathPos_parity (s : Bool) (x y : Blank p) :
    pathPos s x % 2 = pathPos s y % 2 ↔ x.1 = y.1 := by
  obtain ⟨c,i⟩ := x
  obtain ⟨d,j⟩ := y
  cases s <;> cases c <;> cases d <;> simp [pathPos,physicalX] <;> omega

/-- The local positions distinguish all vertices. -/
theorem pathPos_injective (s : Bool) : Function.Injective (pathPos (p := p) s) := by
  rintro ⟨c,i⟩ ⟨d,j⟩ he
  cases s <;> cases c <;> cases d <;>
    simp [pathPos,physicalX,Fin.ext_iff] at he ⊢ <;> omega

/-- Every bounded position represents an actual vertex. -/
theorem pathPos_surj (s : Bool) (k : ℕ) (hk : k < 2*p) :
    ∃ x : Blank p, pathPos s x = k := by
  by_cases he : k % 2 = 0
  · refine ⟨(!s,⟨k/2,by omega⟩),?_⟩
    cases s <;> simp [pathPos,physicalX] <;> omega
  · refine ⟨(s,⟨p-1-k/2,by omega⟩),?_⟩
    cases s <;> simp [pathPos,physicalX] <;> omega

/-- An unpaired even position must exit at the unique available
blank of the second grid. -/
theorem free_even_exit (hs : S ∈ supports p a b) {i : ℕ} (hi : i < p)
    (h : ¬ Paired (label S) (2*i)) : exitPos S (p+i) = p+a := by
  apply exitPos_extra_general hs hi
  by_contra! hl
  rcases (exitPos_iff_arcAt_general hs hi hl).mp rfl with he|he
  · exact h ⟨_,he,.inl rfl⟩
  · exact h ⟨_,he,.inr rfl⟩

/-- An unpaired odd position is reached from the unique available
blank of the first grid. -/
theorem free_odd_exit (hs : S ∈ supports p a b) {i : ℕ} (hi : i < p)
    (h : ¬ Paired (label S) (2*i+1)) : exitPos S a = p-1-i := by
  obtain ⟨j,hj⟩ := (exitPos S).surjective (p-1-i)
  have hb : j < 2*p := by
    by_contra! hge
    rw [exitPos_fixed _ hge] at hj
    omega
  by_cases hj' : j < p
  · by_cases hn : j = a
    · rwa [← hn]
    rw [fixed_blank_exits_general hs hj' hn] at hj
    omega
  · have he : exitPos S (p+(j-p)) = p-1-i := by rwa [Nat.add_sub_of_le (by omega : p ≤ j)]
    rcases (exitPos_pair_general hs (by omega : j-p < p) hi).mp he with ha|ha
    · exact (h ⟨_,ha,.inr rfl⟩).elim
    · exact (h ⟨_,ha,.inl rfl⟩).elim

/-- At most one position of a fixed parity is exposed on the line. -/
theorem free_same_parity (hs : S ∈ supports p a b) {i j : ℕ}
    (hi : i < 2*p) (hj : j < 2*p) (hc : i % 2 = j % 2)
    (hu : ¬ Paired (label S) i) (hv : ¬ Paired (label S) j) : i = j := by
  by_cases h : i % 2 = 0
  · have hi' := free_even_exit hs (by omega : i/2 < p) (by rwa [show 2*(i/2) = i by omega])
    have hj' := free_even_exit hs (by omega : j/2 < p) (by rwa [show 2*(j/2) = j by omega])
    have := (exitPos S).injective (hi'.trans hj'.symm)
    omega
  · have hi' := free_odd_exit hs (by omega : i/2 < p) (by rwa [show 2*(i/2)+1 = i by omega])
    have hj' := free_odd_exit hs (by omega : j/2 < p) (by rwa [show 2*(j/2)+1 = j by omega])
    have := hi'.symm.trans hj'
    omega

/-- A paired position has a partner among the physical vertices. -/
theorem paired_partner (h : Paired (label S) (pathPos s x)) :
    ∃ y : Blank p, (pathPos s y,pathPos s x) ∈ label S ∨ (pathPos s x,pathPos s y) ∈ label S := by
  obtain ⟨⟨i,j⟩,he,hh⟩ := h
  obtain ⟨hi,hj,_⟩ := (label_matching S).arc _ he
  simp only at hi hj hh
  rcases hh with h|h
  · obtain ⟨y,hy⟩ := pathPos_surj s j hj
    exact ⟨y,.inr (by rwa [hy,← h])⟩
  · obtain ⟨y,hy⟩ := pathPos_surj s i (hi.trans hj)
    exact ⟨y,.inl (by rwa [hy,← h])⟩

end SymFun.HookRibbon.Circular
