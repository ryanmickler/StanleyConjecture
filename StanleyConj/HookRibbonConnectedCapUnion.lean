import StanleyConj.HookRibbonConnectedCapGrid

/-!
# Uncrossing the two kinds of interval constraints

Cases in (3) of GPT Astra 6.3, unpublished `bdd_circular_positroids.md`
at `52e4bc7`, §2, Lemma 2. The common omitted point and an intersection
point exclude containment of one physical interval in the other in the
mixed case.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {p k s v r w t u z : ℕ} {c : Bool} {F : Bool → ℕ → ℕ → ℤ}

/-- For two constraints of the same type with ordered starts the
physical intervals overlap. For A the omitted point witnesses overlap. -/
theorem PrefixCounts.same (h : PrefixCounts F)
    (sv : s ≤ v) (vp : v ≤ p) (ht : t ≤ p) (rw' : r ≤ w) (wp : w ≤ p) (hu : u ≤ p)
    (hz : z ∈ range (p+1)) (zi : z ∉ tested p c s v) (zj : z ∉ tested p c r w)
    (ne : (tested p c s v ∩ tested p c r w).Nonempty) (sr : s ≤ r) :
    UncrossPair (Caps p k F) (tested p c s v) (tested p c r w)
      (capacity p k F c s v t) (capacity p k F c r w u) := by
  have hi : Caps p k F (tested p c s v) (capacity p k F c s v t) :=
    ⟨_,_,_,_,sv,vp,ht,rfl,rfl⟩
  have hj : Caps p k F (tested p c r w) (capacity p k F c r w u) :=
    ⟨_,_,_,_,rw',wp,hu,rfl,rfl⟩
  by_cases wv : w ≤ v
  · cases c
    · exact uncross_nested hi hj (by intro i; simp [tested]; omega)
    · exact (uncross_nested hj hi (by intro i; simp [tested]; omega)).symm
  have rv : r < v := by
    obtain ⟨i,he⟩ := ne
    cases c <;> simp [tested] at zi zj he hz <;> omega
  have one : Caps p k F (tested p c s w) (capacity p k F c s w (max t u)) :=
    ⟨c,s,w,_,by omega,wp,by omega,rfl,rfl⟩
  have two : Caps p k F (tested p c r v) (capacity p k F c r v (min t u)) :=
    ⟨c,r,v,_,rv.le,vp,by omega,rfl,rfl⟩
  have le := h.across sr (le_of_not_ge wv) p k t u c
  cases c
  · refine ⟨_,_,?_,?_,(add_comm _ _).le.trans le⟩
    · convert two using 1
      ext i
      simp [tested]
      omega
    · convert one using 1
      ext i
      simp [tested]
      omega
  · refine ⟨_,_,?_,?_,le⟩
    · convert one using 1
      ext i
      simp [tested]
      omega
    · convert two using 1
      ext i
      simp [tested]
      omega

/-- In a mixed pair either the tested sets are nested, or their
union is the complement of one difference and their intersection
is the other difference. -/
theorem PrefixCounts.mixed (h : PrefixCounts F)
    (sv : s ≤ v) (vp : v ≤ p) (ht : t ≤ p) (rw' : r ≤ w) (wp : w ≤ p) (hu : u ≤ p)
    (hz : z ∈ range (p+1)) (zi : z ∉ tested p true s v) (zj : z ∉ tested p false r w)
    (ne : (tested p true s v ∩ tested p false r w).Nonempty) :
    UncrossPair (Caps p k F) (tested p true s v) (tested p false r w)
      (capacity p k F true s v t) (capacity p k F false r w u) := by
  obtain ⟨i,he⟩ := ne
  simp [tested] at zi zj he hz
  by_cases disj : v ≤ r ∨ w ≤ s
  · have hi : Caps p k F (tested p true s v) (capacity p k F true s v t) :=
      ⟨_,_,_,_,sv,vp,ht,rfl,rfl⟩
    have hj : Caps p k F (tested p false r w) (capacity p k F false r w u) :=
      ⟨_,_,_,_,rw',wp,hu,rfl,rfl⟩
    exact uncross_nested hi hj (by intro j; simp [tested]; omega)
  by_cases sr : s ≤ r
  · refine ⟨_,_,⟨false,v,w,u,by omega,wp,hu,?_,rfl⟩,
      ⟨true,s,r,t,by omega,by omega,ht,?_,rfl⟩,h.mixed_left (by omega) ht hu k s w⟩
    all_goals ext j; simp [tested]; omega
  · refine ⟨_,_,⟨false,r,s,u,by omega,by omega,hu,?_,rfl⟩,
      ⟨true,w,v,t,by omega,vp,ht,?_,rfl⟩,h.mixed_right (by omega) ht hu k r v⟩
    all_goals ext j; simp [tested]; omega

/-- All threshold tests uncross. This proves the local hypothesis for
the basis exchange theorem directly from monotonicity of prefix counts. -/
theorem PrefixCounts.uncross (h : PrefixCounts F) (p k : ℕ) : Uncross (range (p+1)) (Caps p k F) := by
  rintro _ _ _ _ z ⟨c,s,v,t,sv,vp,ht,rfl,rfl⟩ ⟨d,r,w,u,rw',wp,hu,rfl,rfl⟩ hz zi zj ne
  have rev : (tested p d r w ∩ tested p c s v).Nonempty := by rwa [inter_comm]
  by_cases cd : c = d
  · subst d
    rcases le_total s r with le|le
    · exact h.same sv vp ht rw' wp hu hz zi zj ne le
    · exact (h.same rw' wp hu sv vp ht hz zj zi rev le).symm
  cases c <;> cases d
  · contradiction
  · exact (h.mixed rw' wp hu sv vp ht hz zj zi rev).symm
  · exact h.mixed sv vp ht rw' wp hu hz zi zj ne
  · contradiction

end SymFun.HookRibbon.Circle
