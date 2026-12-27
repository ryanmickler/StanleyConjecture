import StanleyConj.HookRibbonConnectedOverlap

/-!
# A gap between successive common root points

In our contraction argument for Theorem S1, §2 of `shelling.md` at
`787214f`, take a longest tight prefix for either member of a line. No
tight interval can span its last common root point c and the next common
root point d.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U I : Finset ℕ} {x y : ℕ → ℕ} {z c d i : ℕ} {R : Finset ℕ → ℕ}

/-- Two successive common root points separated by a cut which no tight
interval for either partition can straddle at the two root points. -/
structure Window (A : Finset ℕ) (R : Finset ℕ → ℕ) (x y : ℕ → ℕ) (c d : ℕ) : Prop where
  /-- Left endpoint. -/
  left : Root A x y c
  /-- Right endpoint. -/
  right : Root A x y d
  /-- The endpoints are distinct and in order. -/
  lt : c < d
  /-- No other common root point lies strictly between them. -/
  next : ∀ i, Root A x y i → c < i → d ≤ i
  /-- No tight interval covers both. -/
  free : ∀ I, EitherLock A R x y I → c ∈ I → d ∈ I → False

/-- Interchanging the two partitions preserves a window. -/
theorem Window.symm (h : Window A R x y c d) : Window A R y x c d :=
  ⟨h.left.symm,h.right.symm,h.lt,fun i hi => h.next i hi.symm,
    fun I hi => h.free I (Or.symm hi)⟩

/-- A longest prefix tight in either partition supplies a window.
The singleton 0 already gives a tight prefix. -/
theorem Line.window (h : Line A U x y) (hr : Rank R) (h₀ : R {0} ≤ 1)
    (hx : Ready A z R x) (hy : Ready A z R y) : ∃ c d, Window A R x y c d := by
  classical
  have hz : Lock A R x {0} := by
    have sub := singleton_subset_iff.mpr hx.first
    have e := hx.bound _ sub
    simp [count] at e
    refine ⟨⟨sub,?_⟩,by simp [count,le_antisymm h₀ e]⟩
    intro a b t _ hb _ _ ht
    simp only [mem_singleton] at hb ⊢
    omega
  let prefs := A.powerset.filter fun I => 0 ∈ I ∧ EitherLock A R x y I
  have hs : {0} ∈ prefs := mem_filter.mpr ⟨mem_powerset.mpr hz.1.1,mem_singleton_self _,.inl hz⟩
  obtain ⟨I,hi,hm⟩ := exists_max_image prefs card ⟨_,hs⟩
  have hI : 0 ∈ I ∧ EitherLock A R x y I := (mem_filter.mp hi).2
  have gi := hI.2.gap
  have hn : z ∉ I := fun he => hI.2.elim (fun ht => ht.not_both hx hI.1 he)
    (fun ht => ht.not_both hy hI.1 he)
  let L := I.filter (Root A x y)
  let D := (A \ I).filter (Root A x y)
  have hL : 0 ∈ L := mem_filter.mpr ⟨hI.1,hx.first,rfl,rfl⟩
  have hD : z ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx.last,hn⟩,hx.last,hx.eq,hy.eq⟩
  obtain ⟨c,hc,hcmax⟩ := exists_max_image L id ⟨_,hL⟩
  obtain ⟨d,hd,hdmin⟩ := exists_min_image D id ⟨_,hD⟩
  obtain ⟨ci,cr⟩ := mem_filter.mp hc
  obtain ⟨dh,dr⟩ := mem_filter.mp hd
  have dn := (mem_sdiff.mp dh).2
  refine ⟨c,d,cr,dr,lt_of_not_ge (fun e => dn (gi.2 hI.1 ci dr.1 (Nat.zero_le _) e)),?_,?_⟩
  · intro i ir e
    apply hdmin
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ir.1,
      fun hi' => e.not_ge (hcmax i (mem_filter.mpr ⟨hi',ir⟩))⟩,ir⟩
  · intro J hj cj dj
    have eq := h.merge hr hx hy hI.2 hj cr ci cj
    have sub : I ⊂ I ∪ J :=
      (ssubset_iff_of_subset subset_union_left).mpr ⟨_,mem_union_right _ dj,dn⟩
    exact (card_lt_card sub).not_ge (hm (I ∪ J)
      (mem_filter.mpr ⟨mem_powerset.mpr eq.gap.1,mem_union_left _ hI.1,eq⟩))

/-- If the cut just after c fails in x, a tight interval meets c and
contains an additional point of the x-root block strictly in the window. -/
theorem Window.bad_left (h : Window A R x y c d) (hn : ¬ Permitted A R x c) :
    ∃ I, Lock A R x I ∧ c ∈ I ∧ ∃ i ∈ I, c < i ∧ i < d ∧ x i = x 0 := by
  unfold Permitted at hn
  push Not at hn
  obtain ⟨I,hi,a,ha,_,b,hb,eb,l,r,_⟩ := hn
  have hc := hi.1.2 ha hb h.left.1 l r.le
  have hd : d ∉ I := h.free _ (.inl hi) hc
  exact ⟨I,hi,hc,b,hb,r,lt_of_not_ge fun e =>
    hd (hi.1.2 hc hb h.right.1 h.lt.le e),eb⟩

/-- The symmetric obstruction for the cut just before d. -/
theorem Window.bad_right (h : Window A R x y c d) (hn : ¬ Permitted A R x (d-1)) :
    ∃ I, Lock A R x I ∧ d ∈ I ∧ ∃ i ∈ I, c < i ∧ i < d ∧ x i = x 0 := by
  unfold Permitted at hn
  push Not at hn
  obtain ⟨I,hi,a,ha,ea,b,hb,_,l,r,_⟩ := hn
  have := h.lt
  have hd := hi.1.2 ha hb h.right.1 (by omega) (by omega)
  have hc : c ∉ I := fun e => h.free _ (.inl hi) e hd
  exact ⟨I,hi,hd,a,ha,lt_of_not_ge (fun e => hc (hi.1.2 ha hd h.left.1 e h.lt.le)),
    by omega,ea⟩

end SymFun.HookRibbon.Circle
