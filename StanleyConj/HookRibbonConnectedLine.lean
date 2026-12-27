import StanleyConj.HookRibbonConnectedDeletion

/-!
# Lines in the circle model

The source is §2 of the unpublished `shelling.md` at `787214f`,
definitions and Lemma D2. Name the unchanged blocks alike. On U each
partition has two blocks. A common cut gives three nonempty arcs,
distinguished by the pair of block names. We express the arc condition
by forbidding alternation between a common class and its complement on
U.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U I G : Finset ℕ} {x y : ℕ → ℕ} {a b i j : ℕ} {r : Finset ℕ → ℕ}

/-- The common refinement on the moving points. -/
def joint (x y : ℕ → ℕ) (i : ℕ) := (x i,y i)

/-- Each nonempty class of f on U is a cyclic interval of U. The
complementary points cannot alternate with two points of the class. -/
def Arcs {α : Type*} (U : Finset ℕ) (f : ℕ → α) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ U → b ∈ U → c ∈ U → d ∈ U → a < b → b < c → c < d →
    ((f a = f c → f b = f a ∨ f d = f a) ∧
     (f b = f d → f a = f b ∨ f c = f b))

/-- A pair of two-block splittings of U into three common classes.
The two partitions are taken with identical names outside U. -/
structure Splits (A U : Finset ℕ) (x y : ℕ → ℕ) : Prop extends SameOff A U x y where
  /-- The moving points belong to the ground set. -/
  sub : U ⊆ A
  /-- Two moving blocks in the first partition. -/
  two : count x U = 2
  /-- Two moving blocks in the second partition. -/
  other : count y U = 2
  /-- Three nonempty common classes. -/
  three : (U.image (joint x y)).card = 3

/-- Two noncrossing partitions are joined by a line on U if their two
moving blocks split into three cyclic intervals of U. In the cyclic
order of these three intervals the two distinct regroupings each cut
twice, hence share one cut. -/
def Line (A U : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  Splits A U x y ∧ Arcs U (joint x y)

/-- Reversing the partitions preserves the number of refinement classes. -/
theorem Splits.symm (h : Splits A U x y) : Splits A U y x := by
  refine ⟨h.toSameOff.symm,h.sub,h.other,h.two,?_⟩
  have eq : U.image (joint y x) = (U.image (joint x y)).image Prod.swap := by
    rw [image_image]
    rfl
  rw [eq, card_image_of_injective _ Prod.swap_injective, h.three]

/-- Among three moving points distinct in pairs of names, some point
outside two specified classes exists. -/
theorem Splits.third (h : Splits A U x y) (i j : ℕ) :
    ∃ t ∈ U, joint x y t ≠ joint x y i ∧ joint x y t ≠ joint x y j := by
  by_contra! hn
  have hs : U.image (joint x y) ⊆ {joint x y i,joint x y j} := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr (hn t ht)
  have := (card_le_card hs).trans card_le_two
  rw [h.three] at this
  omega

/-- Two different block names exhaust a two-block set. -/
theorem two_cases (h : count x U = 2) (ha : a ∈ U) (hb : b ∈ U) (he : x a ≠ x b)
    (hi : i ∈ U) : x i = x a ∨ x i = x b := by
  have sub : ({x a,x b} : Finset ℕ) ⊆ U.image x :=
    insert_subset (mem_image_of_mem _ ha) (singleton_subset_iff.mpr (mem_image_of_mem _ hb))
  have eq := eq_of_subset_of_card_le sub (le_of_eq (h.trans (card_pair he).symm))
  have hm := mem_image_of_mem x hi
  rw [← eq] at hm
  simpa only [mem_insert, mem_singleton] using hm

/-- The two partitions generate a single equivalence class on U.
Any predicate constant on blocks of both is constant throughout U. -/
theorem Splits.constant (h : Splits A U x y) {P : ℕ → Prop}
    (hx : ∀ ⦃s t⦄, s ∈ U → t ∈ U → x s = x t → P s → P t)
    (hy : ∀ ⦃s t⦄, s ∈ U → t ∈ U → y s = y t → P s → P t)
    (hi : i ∈ U) (hj : j ∈ U) (hp : P i) : P j := by
  by_contra hn
  have ex : x i ≠ x j := fun e => hn (hx hi hj e hp)
  have ey : y i ≠ y j := fun e => hn (hy hi hj e hp)
  obtain ⟨t,ht,ht₁,ht₂⟩ := h.third i j
  rcases two_cases h.two hi hj ex ht with ha | ha <;>
    rcases two_cases h.other hi hj ey ht with hb | hb
  · exact ht₁ (Prod.ext ha hb)
  · exact hn (hy ht hj hb (hx hi ht ha.symm hp))
  · exact hn (hx ht hj ha (hy hi ht hb.symm hp))
  · exact ht₂ (Prod.ext ha hb)

/-- A block that does not meet the endpoints of a chord in block names
cannot cross the chord. -/
theorem NC.inside (hn : NC A x) (ha : a ∈ A) (hb : b ∈ A) (hi : i ∈ A) (hj : j ∈ A)
    (hab : x a = x b) (he : x i = x j) (hne : x a ≠ x i)
    (hl : a < i ∧ i < b) : a < j ∧ j < b := by
  constructor
  · rcases lt_trichotomy j a with h | h | h
    · exact (hne (hn hj ha hi hb h hl.1 hl.2 he.symm hab |>.symm.trans he.symm)).elim
    · subst j
      exact (hne he.symm).elim
    · exact h
  · rcases lt_trichotomy j b with h | h | h
    · exact h
    · subst j
      exact (hne (hab.trans he.symm)).elim
    · exact (hne (hn ha hi hb hj hl.1 hl.2 h hab he)).elim

/-- A chord outside U cannot separate two points of U. -/
theorem Splits.inside (h : Splits A U x y) (nx : NC A x) (ny : NC A y)
    (ha : a ∈ A) (hb : b ∈ A) (hna : a ∉ U) (he : x a = x b)
    (hi : i ∈ U) (hj : j ∈ U) (hl : a < i ∧ i < b) : a < j ∧ j < b := by
  have hnb := mt (h.first ha hb he).mpr hna
  have e := (h.eq a ha hna).symm.trans (he.trans (h.eq b hb hnb))
  apply h.constant (P := fun t => a < t ∧ t < b) _ _ hi hj hl
  · intro s t hs ht f
    exact nx.inside ha hb (h.sub hs) (h.sub ht) he f
      (fun g => hna ((h.first ha (h.sub hs) g).mpr hs))
  · intro s t hs ht f
    exact ny.inside ha hb (h.sub hs) (h.sub ht) e f
      (fun g => hna ((h.second ha (h.sub hs) g).mpr hs))

/-- Block counts add inside and outside a union of blocks. -/
theorem Closed.count_split (h : Closed A U x) (hi : I ⊆ A) :
    count x I = count x (I \ U) + count x (I ∩ U) := by
  have hd : Disjoint ((I \ U).image x) ((I ∩ U).image x) := by
    rw [disjoint_left]
    intro z ha' hb'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha'
    obtain ⟨b,hb,e⟩ := mem_image.mp hb'
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hu⟩ := mem_inter.mp hb
    exact hn ((h (hi hb) (hi ha) e).mp hu)
  have e := card_union_of_disjoint hd
  rw [← image_union, sdiff_union_inter] at e
  exact e

/-- If a witness misses a moving block, it is common and meets at most
one refinement class on U. The other partition cannot meet two of its
moving blocks without violating the rank bound. -/
theorem Splits.common (h : Splits A U x y) (hy : Bounded A r y)
    (ht : Tight A r x G) (hi : i ∈ U) (hn : x i ∉ (A \ G).image x) :
    Tight A r y G ∧ ∀ a ∈ U, a ∉ G → ∀ b ∈ U, b ∉ G → joint x y a = joint x y b := by
  let I := (A \ G) ∩ U
  have small : count x I ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    by_contra hne
    rcases two_cases h.two (mem_inter.mp ha).2 (mem_inter.mp hb).2 hne hi with e | e
    · exact hn (mem_image.mpr ⟨a,(mem_inter.mp ha).1,e.symm⟩)
    · exact hn (mem_image.mpr ⟨b,(mem_inter.mp hb).1,e.symm⟩)
  have off := h.toSameOff.count_eq (G := (A \ G) \ U) (sdiff_subset.trans sdiff_subset)
    (disjoint_left.mpr fun _ hs => (mem_sdiff.mp hs).2)
  have le : count x I ≤ count y I := by
    by_cases e : I.Nonempty
    · exact small.trans (card_pos.mpr (e.image _))
    simp [count,not_nonempty_iff_eq_empty.mp e]
  have hx := h.first.count_split (I := A \ G) sdiff_subset
  have hy' := h.second.count_split (I := A \ G) sdiff_subset
  have h₁ := hy G ht.1.1
  have h₂ := ht.2
  change count x (A \ G) = _ + count x I at hx
  change count y (A \ G) = _ + count y I at hy'
  refine ⟨⟨ht.1,by omega⟩, ?_⟩
  intro a ha hna b hb hnb
  have hma : a ∈ I := mem_inter.mpr ⟨mem_sdiff.mpr ⟨h.sub ha,hna⟩,ha⟩
  have hmb : b ∈ I := mem_inter.mpr ⟨mem_sdiff.mpr ⟨h.sub hb,hnb⟩,hb⟩
  have same (z : ℕ → ℕ) (hs : count z I ≤ 1) : z a = z b :=
    card_le_one.mp hs _ (mem_image_of_mem z hma) _ (mem_image_of_mem z hmb)
  exact Prod.ext (same x small) (same y (by omega))

end SymFun.HookRibbon.Circle
