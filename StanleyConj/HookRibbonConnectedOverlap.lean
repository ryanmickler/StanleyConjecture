import StanleyConj.HookRibbonConnectedLocks

/-!
# Overlap of tight intervals for two ends of a line

Our direct contraction step for Theorem S1 in §2 of `shelling.md` at
`787214f`. If two linear intervals overlap in a common point of the
identified block, the larger block count cannot occur strictly on opposite
sides of the line in the two intervals. Otherwise the two exclusive parts
contain moving points separated by a common root point. This contradicts
the arc condition or noncrossing.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U I J : Finset ℕ} {x y : ℕ → ℕ} {z d a b : ℕ} {R : Finset ℕ → ℕ}

/-- The two properties of the joint colours needed for separation. -/
theorem Line.separate (h : Line A U x y) (nx : NC A x) (ny : NC A y) (hz : 0 ∈ A)
    (hd : Root A x y d) (ha : a ∈ U) (hb : b ∈ U) (hl : a < d) (hr : d < b)
    (hea : joint x y a ≠ joint x y d) (heb : joint x y b ≠ joint x y d) : False := by
  have eq : joint x y 0 = joint x y d := Prod.ext hd.2.1.symm hd.2.2.symm
  have l : 0 < a := Nat.pos_of_ne_zero (fun e => hea (e ▸ eq))
  by_cases hu : 0 ∈ U
  · have hm := (h.1.first hd.1 hz hd.2.1).mpr hu
    rcases (h.2 hu ha hm hb l hl hr).1 eq with f | f
    · exact hea (f.trans eq)
    · exact heb (f.trans eq)
  have := h.1.inside nx ny hz hd.1 hu hd.2.1.symm ha hb ⟨l,hl⟩
  omega

/-- If one count is strictly larger, that partition sees two moving
blocks while the other sees just one. -/
theorem Splits.more (h : Splits A U x y) (hi : I ⊆ A) (he : count y I < count x I) :
    1 < count x (I ∩ U) ∧ count y (I ∩ U) ≤ 1 := by
  have hx := h.first.count_split hi
  have hy := h.second.count_split hi
  have eq := h.toSameOff.count_eq (G := I \ U) (sdiff_subset.trans hi)
    (disjoint_left.mpr fun _ hs => (mem_sdiff.mp hs).2)
  have up : count x (I ∩ U) ≤ 2 :=
    (card_le_card (image_mono x inter_subset_right)).trans h.two.le
  by_cases hn : (I ∩ U).Nonempty
  · have pos : 0 < count y (I ∩ U) := card_pos.mpr (hn.image _)
    omega
  have ex : count x (I ∩ U) = 0 := by simp [count,not_nonempty_iff_eq_empty.mp hn]
  omega

/-- An intersection in a common root point precludes strict opposite
inequalities for the two block counts. -/
theorem Line.compare (h : Line A U x y) (hx : Ready A z R x) (hy : Ready A z R y)
    (hi : Gap A I) (hj : Gap A J) (hd : Root A x y d) (di : d ∈ I) (dj : d ∈ J)
    (ei : count y I < count x I) (ej : count x J < count y J) : False := by
  obtain ⟨i₁,i₂⟩ := h.1.more hi.1 ei
  obtain ⟨j₁,j₂⟩ := h.1.symm.more hj.1 ej
  have find (s : ℕ → ℕ) (K : Finset ℕ) (e : 1 < count s (K ∩ U)) :
      ∀ u, ∃ i ∈ K ∩ U, s i ≠ u := by
    intro u
    by_contra! hh
    apply e.not_ge
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hb
    exact (hh _ hi').trans (hh _ hj').symm
  have one {s : ℕ → ℕ} {K : Finset ℕ} (e : count s (K ∩ U) ≤ 1) :
      ∃ u, ∀ i ∈ K ∩ U, s i = u := by
    by_cases ne : (K ∩ U).Nonempty
    · obtain ⟨i,h'⟩ := ne
      exact ⟨s i,fun j hj' => card_le_one.mp e _ (mem_image_of_mem s hj') _
        (mem_image_of_mem s h')⟩
    exact ⟨0,fun i hi' => (ne ⟨i,hi'⟩).elim⟩
  obtain ⟨u,hu⟩ := one j₂
  obtain ⟨v,hv⟩ := one i₂
  obtain ⟨a,ha,ea⟩ := find x I i₁ u
  obtain ⟨b,hb,eb⟩ := find y J j₁ v
  obtain ⟨ai,au⟩ := mem_inter.mp ha
  obtain ⟨bj,bu⟩ := mem_inter.mp hb
  have aj : a ∉ J := fun he => ea (hu _ (mem_inter.mpr ⟨he,au⟩))
  have bi : b ∉ I := fun he => eb (hv _ (mem_inter.mpr ⟨he,bu⟩))
  have ad : joint x y a ≠ joint x y d := by
    intro he
    have du := (h.1.first (h.1.sub au) hd.1 (Prod.mk.inj he).1).mp au
    exact ea ((Prod.mk.inj he).1.trans (hu _ (mem_inter.mpr ⟨dj,du⟩)))
  have bd : joint x y b ≠ joint x y d := by
    intro he
    have du := (h.1.second (h.1.sub bu) hd.1 (Prod.mk.inj he).2).mp bu
    exact eb ((Prod.mk.inj he).2.trans (hv _ (mem_inter.mpr ⟨di,du⟩)))
  rcases hi.separate hj di dj ai aj bj bi with ⟨l,r⟩ | ⟨l,r⟩
  · exact h.separate hx.nc hy.nc hx.first hd au bu l r ad bd
  · exact h.separate hx.nc hy.nc hx.first hd bu au l r bd ad

/-- A tight interval for either member of a line. -/
def EitherLock (A : Finset ℕ) (R : Finset ℕ → ℕ) (x y : ℕ → ℕ) (I : Finset ℕ) : Prop :=
  Lock A R x I ∨ Lock A R y I

/-- Both alternatives give a linear interval. -/
theorem EitherLock.gap (hi : EitherLock A R x y I) : Gap A I :=
  hi.elim And.left And.left

/-- Tight intervals for either member merge if they meet in a common
root point. The comparison ensures there is one partition in which
both intervals are tight. -/
theorem Line.merge (h : Line A U x y) (hr : Rank R) (hx : Ready A z R x)
    (hy : Ready A z R y) (hi : EitherLock A R x y I) (hj : EitherLock A R x y J)
    (hd : Root A x y d) (di : d ∈ I) (dj : d ∈ J) : EitherLock A R x y (I ∪ J) := by
  have i := hi.gap
  have j := hj.gap
  have ix := hx.bound _ i.1
  have iy := hy.bound _ i.1
  have jx := hx.bound _ j.1
  have jy := hy.bound _ j.1
  have ni := fun ei ej => h.compare hx hy i j hd di dj ei ej
  have nj := fun ej ei => h.compare hx hy j i hd dj di ej ei
  have ie : count x I = R I ∨ count y I = R I := hi.imp And.right And.right
  have je : count x J = R J ∨ count y J = R J := hj.imp And.right And.right
  by_cases he : count x I = R I ∧ count x J = R J
  · exact .inl (Lock.merge ⟨i,he.1⟩ ⟨j,he.2⟩ hr hx di dj hd.2.1)
  have hh : count y I = R I ∧ count y J = R J := by
    by_contra hn
    rcases not_and_or.mp hn with hh | hh
    · exact ni (by omega) (by omega)
    · exact nj (by omega) (by omega)
  exact .inr (Lock.merge ⟨i,hh.1⟩ ⟨j,hh.2⟩ hr hy di dj hd.2.2)

end SymFun.HookRibbon.Circle
