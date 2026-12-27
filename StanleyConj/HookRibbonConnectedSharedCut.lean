import StanleyConj.HookRibbonConnectedCut

/-!
# Choosing the fixed part of a split on a line

Conclusion of our tight interval argument for Theorem S1, §2 of the
unpublished `shelling.md` at `787214f`. We can split at the same index on
both sides of a line. On one side of that cut all moving points, if any,
belong to the common root class. Naming that side of the split alike leaves
the three moving arcs on the other side.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U I : Finset ℕ} {x y : ℕ → ℕ} {z c d i : ℕ} {R : Finset ℕ → ℕ}

/-- Inside the window a root point of just one partition must lie in an
extra arc. A tight interval reaching it from a common root point is full. -/
theorem Window.full (w : Window A R x y c d) (h : Line A U x y)
    (hx : Ready A z R x) (hy : Ready A z R y)
    (hi : Lock A R x I) (di : d ∈ I) (pi : i ∈ I)
    (l : c < i) (r : i < d) (he : x i = x 0) : Full A U R x y I := by
  have hn : y i ≠ y 0 := fun e => r.not_ge (w.next _ ⟨hi.1.1 pi,he,e⟩ l)
  exact (h.full hx hy hi di w.right pi he hn).1

/-- Failure at the right end produces a common full interval. -/
theorem Window.obstruction (w : Window A R x y c d) (h : Line A U x y)
    (hx : Ready A z R x) (hy : Ready A z R y)
    (hn : ¬ (Permitted A R x (d-1) ∧ Permitted A R y (d-1))) :
    ∃ I, Full A U R x y I ∧ d ∈ I := by
  rcases not_and_or.mp hn with a | b
  · obtain ⟨I,hi,hd,i,hm,l,r,e⟩ := w.bad_right a
    exact ⟨I,w.full h hx hy hi hd hm l r e,hd⟩
  · obtain ⟨I,hi,hd,i,hm,l,r,e⟩ := w.symm.bad_right b
    exact ⟨I,(w.symm.full h.symm hy hx hi hd hm l r e).symm,hd⟩

/-- Both partitions permit the cut just after c or both permit the cut
just before d. -/
theorem Window.permitted (w : Window A R x y c d) (h : Line A U x y)
    (hr : Rank R) (hx : Ready A z R x) (hy : Ready A z R y) :
    (Permitted A R x c ∧ Permitted A R y c) ∨
    (Permitted A R x (d-1) ∧ Permitted A R y (d-1)) := by
  by_cases ht : Permitted A R x (d-1) ∧ Permitted A R y (d-1)
  · exact .inr ht
  obtain ⟨J,hj,hd⟩ := w.obstruction h hx hy ht
  left
  constructor
  · by_contra hn
    obtain ⟨I,hi,hc,i,hm,l,r,e⟩ := w.bad_left hn
    exact w.conflict h hr hx hy hi hc hm e
      (fun a => r.not_ge (w.next i ⟨hi.1.1 hm,e,a⟩ l)) hj hd
  · by_contra hn
    obtain ⟨I,hi,hc,i,hm,l,r,e⟩ := w.symm.bad_left hn
    exact w.symm.conflict h.symm hr hy hx hi hc hm e
      (fun a => r.not_ge (w.next i ⟨hi.1.1 hm,a,e⟩ l)) hj.symm hd

/-- The chosen stationary side is the prefix through c when s is true,
and the suffix strictly after c when s is false. -/
def Side (s : Bool) (c i : ℕ) := if s then i ≤ c else c < i

/-- Either the moving set avoids the root, or one side of the chosen
cut contains only points of the common root arc from U. -/
def Stable (U : Finset ℕ) (x y : ℕ → ℕ) (c : ℕ) (s : Bool) : Prop :=
  0 ∈ U → ∀ i ∈ U, Side s c i → joint x y i = joint x y 0

/-- A cut just beside a common root point always has a stationary side. -/
theorem Line.stable (h : Line A U x y) (hx : Ready A z R x) (hy : Ready A z R y)
    (hd : Root A x y d) (e : c = d ∨ c+1 = d) : ∃ s, Stable U x y c s := by
  by_cases hs : Stable U x y c true
  · exact ⟨true,hs⟩
  unfold Stable at hs
  push Not at hs
  obtain ⟨h₀,a,ha,l,hn⟩ := hs
  refine ⟨false,fun _ b hb r => ?_⟩
  by_contra hn'
  change a ≤ c at l
  change c < b at r
  have eq : joint x y d = joint x y 0 := Prod.ext hd.2.1 hd.2.2
  have na : a ≠ d := fun h => hn (h ▸ eq)
  have nb : b ≠ d := fun h => hn' (h ▸ eq)
  exact h.separate hx.nc hy.nc hx.first hd ha hb (by omega) (by omega)
    (fun he => hn (he.trans eq)) (fun he => hn' (he.trans eq))

/-- A common admissible cut with a stationary side, for arbitrary circle
size and rank. -/
theorem Line.shared_cut (h : Line A U x y) (hr : Rank R) (h₀ : R {0} ≤ 1)
    (hx : Ready A z R x) (hy : Ready A z R y) :
    ∃ c s, c < z ∧ Permitted A R x c ∧ Permitted A R y c ∧ Stable U x y c s := by
  obtain ⟨a,b,w⟩ := h.window hr h₀ hx hy
  have := hx.top _ w.right.1
  have := w.lt
  rcases w.permitted h hr hx hy with ⟨u,v⟩ | ⟨u,v⟩
  · obtain ⟨s,hst⟩ := h.stable hx hy w.left (.inl rfl)
    exact ⟨a,s,by omega,u,v,hst⟩
  · obtain ⟨s,hst⟩ := h.stable hx hy w.right (c := b-1) (.inr (by omega))
    exact ⟨b-1,s,by omega,u,v,hst⟩

end SymFun.HookRibbon.Circle
