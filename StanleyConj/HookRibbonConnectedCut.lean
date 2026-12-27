import StanleyConj.HookRibbonConnectedWindow

/-!
# A common permissible cut

Our contraction argument for Theorem S1 in §2 of the unpublished
`shelling.md` at `787214f`. At the window from the longest tight prefix,
an obstruction at either end meets all three arcs. If both ends are
obstructed the two intervals meet in a root block and merge,
contradicting the window property.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U I J : Finset ℕ} {x y : ℕ → ℕ} {z a c d i : ℕ} {R : Finset ℕ → ℕ}

/-- A tight interval for both splittings that meets all three common arcs. -/
structure Full (A U : Finset ℕ) (R : Finset ℕ → ℕ) (x y : ℕ → ℕ) (I : Finset ℕ) : Prop where
  /-- Tightness in the first partition. -/
  left : Lock A R x I
  /-- Tightness in the second partition. -/
  right : Lock A R y I
  /-- Every class on U has a representative in the interval. -/
  hits : ∀ u ∈ U, ∃ v ∈ I ∩ U, joint x y v = joint x y u

/-- Interchanging the two partitions preserves the obstruction. -/
theorem Full.symm (h : Full A U R x y I) : Full A U R y x I := by
  refine ⟨h.right,h.left,?_⟩
  intro u hu
  obtain ⟨v,hv,he⟩ := h.hits u hu
  exact ⟨v,hv,congrArg Prod.swap he⟩

/-- In a tight interval containing a common root and an extra x-root,
both partitions must meet two moving blocks. The two root points and a
point of the other x-block then represent all three arcs. -/
theorem Line.full (h : Line A U x y) (hx : Ready A z R x) (hy : Ready A z R y)
    (hi : Lock A R x I) (ha : a ∈ I) (hr : Root A x y a)
    (hm : i ∈ I) (he : x i = x 0) (hn : y i ≠ y 0) :
    Full A U R x y I ∧ 0 ∈ U ∧ i ∈ U := by
  have u : 0 ∈ U := by
    by_contra e
    have v := mt (h.1.first (hi.1.1 hm) hx.first he).mp e
    exact hn ((h.1.eq _ (hi.1.1 hm) v).symm.trans (he.trans (h.1.eq _ hx.first e)))
  have iu := (h.1.first (hi.1.1 hm) hx.first he).mpr u
  have au := (h.1.first hr.1 hx.first hr.2.1).mpr u
  have hy₂ : 1 < count y (I ∩ U) := by
    by_contra! e
    exact hn ((card_le_one.mp e _ (mem_image_of_mem y (mem_inter.mpr ⟨hm,iu⟩)) _
      (mem_image_of_mem y (mem_inter.mpr ⟨ha,au⟩))).trans hr.2.2)
  have ey : count y I = R I := by
    apply le_antisymm (hy.bound _ hi.1.1)
    rw [← hi.2]
    exact le_of_not_gt fun e => hy₂.not_ge (h.1.more hi.1.1 e).2
  have hx₂ : 1 < count x (I ∩ U) := by
    have e := h.1.toSameOff.count_eq (G := I \ U) (sdiff_subset.trans hi.1.1)
      (disjoint_left.mpr fun _ hs => (mem_sdiff.mp hs).2)
    have := h.1.first.count_split hi.1.1
    have := h.1.second.count_split hi.1.1
    have := hi.2
    omega
  have ex : ∃ b ∈ I ∩ U, x b ≠ x 0 := by
    by_contra! bad
    apply hx₂.not_ge
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hk
    exact (bad b hb).trans (bad l hl).symm
  obtain ⟨b,hb,eb⟩ := ex
  let S := ({joint x y a,joint x y i,joint x y b} : Finset (ℕ × ℕ))
  have sub : S ⊆ (I ∩ U).image (joint x y) :=
    insert_subset (mem_image_of_mem _ (mem_inter.mpr ⟨ha,au⟩))
      (insert_subset (mem_image_of_mem _ (mem_inter.mpr ⟨hm,iu⟩))
        (singleton_subset_iff.mpr (mem_image_of_mem _ hb)))
  have sz : S.card = 3 := by
    exact card_eq_three.mpr ⟨_,_,_,fun e => hn ((Prod.mk.inj e).2.symm.trans hr.2.2),
      fun e => eb ((Prod.mk.inj e).1.symm.trans hr.2.1),
      fun e => eb ((Prod.mk.inj e).1.symm.trans he),rfl⟩
  have inc : (I ∩ U).image (joint x y) ⊆ U.image (joint x y) :=
    image_mono _ inter_subset_right
  have eq := eq_of_subset_of_card_le inc (h.1.three.le.trans (sz.ge.trans (card_le_card sub)))
  refine ⟨⟨hi,⟨hi.1,ey⟩,?_⟩,u,iu⟩
  intro j hj
  exact mem_image.mp (eq.symm ▸ mem_image_of_mem (joint x y) hj)

/-- Swapping the names of the two partitions preserves the arc condition. -/
theorem Line.symm (h : Line A U x y) : Line A U y x := by
  refine ⟨h.1.symm,?_⟩
  intro a b c d ha hb hc hd l m u
  have iff (i j : ℕ) : joint y x i = joint y x j ↔ joint x y i = joint x y j :=
    ⟨fun e => congrArg Prod.swap e,fun e => congrArg Prod.swap e⟩
  simp only [iff]
  exact h.2 ha hb hc hd l m u

/-- A non-root common arc cannot contain a point of a different arc
between two of its points, since 0 is in the root arc. -/
theorem Line.between (h : Line A U x y) (u : 0 ∈ U) {p q b : ℕ} (hp : p ∈ U)
    (hq : q ∈ U) (hb : b ∈ U) (he : joint x y p = joint x y q) (hn : y p ≠ y 0)
    (l : p < b) (r : b < q) : x b = x p := by
  have hz : p ≠ 0 := fun e => hn (by rw [e])
  rcases (h.2 u hp hb hq (Nat.pos_of_ne_zero hz) l r).2 he with e | e
  · exact (hn (Prod.mk.inj e).2.symm).elim
  exact (Prod.mk.inj e).1

/-- A full obstruction at each end is impossible. Pick a representative
of the left obstruction's extra root arc in the right interval. If neither
interval contains the other's representative, the opposite x-block would
straddle a point of the x-root. -/
theorem Window.conflict (w : Window A R x y c d) (h : Line A U x y)
    (hr : Rank R) (hx : Ready A z R x) (hy : Ready A z R y)
    (hi : Lock A R x I) (ci : c ∈ I) (pi : i ∈ I)
    (he : x i = x 0) (hn : y i ≠ y 0) (hj : Full A U R x y J) (dj : d ∈ J) : False := by
  obtain ⟨fi,u,iu⟩ := h.full hx hy hi ci w.left pi he hn
  obtain ⟨q,hq,eq⟩ := hj.hits i iu
  obtain ⟨qj,qu⟩ := mem_inter.mp hq
  have qe := (Prod.mk.inj eq).1.trans he
  have merge (s : ℕ) (si : s ∈ I) (sj : s ∈ J) (se : x s = x 0) : False :=
    w.free _ (.inl (hi.merge hj.left hr hx si sj se)) (mem_union_left _ ci) (mem_union_right _ dj)
  have ni : i ∉ J := fun e => merge i pi e he
  have nq : q ∉ I := fun e => merge q e qj qe
  have upper (t : ℕ) (ht : t ∈ I) : t < d := lt_of_not_ge fun e =>
    w.free _ (.inl hi) ci (hi.1.2 ci ht w.right.1 w.lt.le e)
  have lower (t : ℕ) (ht : t ∈ J) : c < t := lt_of_not_ge fun e =>
    w.free _ (.inl hj.left) (hj.left.1.2 ht dj w.left.1 e w.lt.le) dj
  have before (t : ℕ) (ht : t ∈ I) : t < q :=
    lt_of_not_ge fun e => nq (hi.1.2 ci ht (hj.left.1.1 qj) (lower _ qj).le e)
  have after (t : ℕ) (ht : t ∈ J) : i < t :=
    lt_of_not_ge fun e => ni (hj.left.1.2 ht dj (hi.1.1 pi) e (upper _ pi).le)
  have ex : ∃ b ∈ U, x b ≠ x 0 := by
    by_contra! e
    have sz : count x U ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      exact (e s hs).trans (e t ht).symm
    rw [h.1.two] at sz
    omega
  obtain ⟨b,hb,eb⟩ := ex
  obtain ⟨m,hm,em⟩ := fi.hits b hb
  obtain ⟨n,hn',en⟩ := hj.hits b hb
  obtain ⟨mi,mu⟩ := mem_inter.mp hm
  obtain ⟨nj,nu⟩ := mem_inter.mp hn'
  have me : x m ≠ x 0 := fun e => eb ((Prod.mk.inj em).1.symm.trans e)
  have ml : m < i := by
    rcases lt_trichotomy m i with l | l | l
    · exact l
    · exact (me (l ▸ he)).elim
    exact (me ((h.between u iu qu mu eq.symm hn l (before _ mi)).trans he)).elim
  exact me (hx.straddle (h.1.sub mu) (h.1.sub nu) (h.1.sub iu) he ml (after _ nj)
    ((Prod.mk.inj em).1.trans (Prod.mk.inj en).1.symm))

end SymFun.HookRibbon.Circle
