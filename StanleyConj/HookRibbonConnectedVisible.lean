import StanleyConj.HookRibbonConnectedWitness

/-!
# A common visible choice outside a witness gap

This is the existence step of Lemma D1 and case (A) of Lemma D2 in §2 of the
unpublished `shelling.md` at `787214f`. Given two partitions agreeing
outside U and a common witness missing U, maximize its complementary gap. A
longest enclosing chord over the next point gives a block valid for both
partitions. For one partition start at the empty gap.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U G H : Finset ℕ} {x y : ℕ → ℕ} {i a b : ℕ} {r : Finset ℕ → ℕ}

/-- U is a union of whole blocks of x on A. -/
def Closed (A U : Finset ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ ⦃u w⦄, u ∈ A → w ∈ A → x u = x w → (u ∈ U ↔ w ∈ U)

/-- The two partitions have the same named blocks outside U, which is
a union of blocks in each. Names can be chosen freely inside U. -/
structure SameOff (A U : Finset ℕ) (x y : ℕ → ℕ) : Prop where
  /-- No block of the first partition leaves U. -/
  first : Closed A U x
  /-- No block of the second partition leaves U. -/
  second : Closed A U y
  /-- Names agree at every point outside U. -/
  eq : ∀ i ∈ A, i ∉ U → x i = y i

/-- The same outside blocks in reverse order. -/
theorem SameOff.symm (h : SameOff A U x y) : SameOff A U y x :=
  ⟨h.second, h.first, fun i hi hu => (h.eq i hi hu).symm⟩

/-- Equality of block counts off U. -/
theorem SameOff.count_eq (h : SameOff A U x y) (hs : G ⊆ A) (hd : Disjoint G U) :
    count x G = count y G := by
  unfold count
  rw [image_congr (show Set.EqOn x y ↑G from
    fun i hi => h.eq i (hs hi) (fun hu => disjoint_left.mp hd hi hu))]

/-- A witness avoiding U works in either partition. -/
theorem SameOff.tight (h : SameOff A U x y) (hu : U ⊆ G) (ht : Tight A r x G) :
    Tight A r y G := by
  refine ⟨ht.1, ?_⟩
  rw [← h.count_eq (G := A \ G) sdiff_subset (disjoint_left.mpr fun _ hz he =>
    (mem_sdiff.mp hz).2 (hu he))]
  exact ht.2

/-- A chord enclosing a point outside a gap containing U cannot have an
endpoint in U. It is a chord of the other partition as well. -/
theorem SameOff.chord (h : SameOff A U x y) (hg : Gap A G) (hu : U ⊆ G)
    (hi : i ∈ A) (hn : i ∉ G) (ha : a ∈ A) (hb : b ∈ A) (hl : a ≤ i)
    (hr : i ≤ b) (he : x a = x b) : a ∉ U ∧ y a = y b := by
  have e := h.first ha hb he
  have hna : a ∉ U := fun hz => hn (hg.2 (hu hz) (hu (e.mp hz)) hi hl hr)
  exact ⟨hna, (h.eq a ha hna).symm.trans (he.trans (h.eq b hb (mt e.mpr hna)))⟩

/-- Transfer the outer chord at a point outside the gap to the second partition. -/
theorem SameOff.outer (h : SameOff A U x y) (hg : Gap A G) (hu : U ⊆ G)
    (hi : i ∈ A) (hn : i ∉ G) (ho : Outer A x i a b) : a ∉ U ∧ Outer A y i a b := by
  have e := h.chord hg hu hi hn ho.left ho.right ho.lower ho.upper ho.eq
  refine ⟨e.1, ho.left, ho.right, ho.lower, ho.upper, e.2, ?_⟩
  intro u w hl hr h₁ h₂ he
  exact ho.covers hl hr h₁ h₂ (h.symm.chord hg hu hi hn hl hr h₁ h₂ he).2

/-- If the outer block at an adjacent point is invalid, enlarge the
witness gap strictly. The empty gap can also be used to start this step. -/
theorem Outer.valid (ho : Outer A x i a b) (hr : GapRank A r) (hx : Bounded A r x)
    (hi : i ∈ A) (hn : i ∉ G) (he : Gap A (insert i G))
    (hg : G = ∅ ∨ Tight A r x G) (hm : ∀ H, G ⊆ H → Tight A r x H → H.card ≤ G.card) :
    Valid A r x a := by
  intro H ht
  by_contra h
  have hiH := ho.inside ht.1 h hi ho.lower ho.upper
  have hw : Tight A r x (G ∪ H) := by
    rcases hg with rfl | hg
    · simpa using ht
    exact hg.merge ht hr hx (hg.1.union ht.1 hiH he) (ho.noBridge hi he ht.1 h)
  have hs : G ⊂ G ∪ H :=
    (ssubset_iff_of_subset subset_union_left).mpr ⟨i,mem_union_right _ hiH,hn⟩
  exact (card_lt_card hs).not_ge (hm _ subset_union_left hw)

/-- Common choice for the two partitions when a witness avoids all moving
blocks. The empty initial gap is permitted for identical partitions. -/
theorem SameOff.choose (h : SameOff A U x y) (ha : A.Nonempty) (hr : GapRank A r)
    (nx : NC A x) (ny : NC A y) (hx : Bounded A r x) (hy : Bounded A r y)
    (hu : U ⊆ G) (hg : G = ∅ ∨ Tight A r x G) :
    ∃ j, j ∉ U ∧ Choice A r x j ∧ Choice A r y j := by
  classical
  let gaps := A.powerset.filter fun H => U ⊆ H ∧ (H = ∅ ∨ Tight A r x H)
  have gs : G ⊆ A := by
    rcases hg with rfl | hg
    · exact empty_subset _
    exact hg.1.1
  have start : G ∈ gaps := mem_filter.mpr ⟨mem_powerset.mpr gs,hu,hg⟩
  obtain ⟨H, hH, hmax⟩ := exists_max_image gaps card ⟨_,start⟩
  obtain ⟨_,hu',hw⟩ := mem_filter.mp hH
  have gp : Gap A H ∧ ¬ A ⊆ H := by
    rcases hw with rfl | hw
    · obtain ⟨i,hi⟩ := ha
      exact ⟨⟨empty_subset _, fun _ _ _ h => absurd h (notMem_empty _)⟩,
        fun h => notMem_empty _ (h hi)⟩
    exact ⟨hw.1, hw.proper hr⟩
  obtain ⟨i,hi,hn,he⟩ := gp.1.extend gp.2
  obtain ⟨a,b,ho⟩ := nx.outer hi
  obtain ⟨hne,ho'⟩ := h.outer gp.1 hu' hi hn ho
  have mx (K : Finset ℕ) (hsub : H ⊆ K) (ht : Tight A r x K) : K.card ≤ H.card :=
    hmax K (mem_filter.mpr ⟨mem_powerset.mpr ht.1.1,hu'.trans hsub,.inr ht⟩)
  have my (K : Finset ℕ) (hsub : H ⊆ K) (ht : Tight A r y K) : K.card ≤ H.card :=
    mx K hsub (h.symm.tight (hu'.trans hsub) ht)
  exact ⟨a,hne,⟨ho.left,ho.visible nx,ho.valid hr hx hi hn he hw mx⟩,
    ho'.left,ho'.visible ny,ho'.valid hr hy hi hn he (hw.imp_right (h.tight hu')) my⟩

/-- Lemma D1, existence of a visible block meeting every witness.
The remaining points are nonempty and v has positive singleton rank. -/
theorem visible_choice (ha : A.Nonempty) (hr : GapRank A r)
    (nx : NC A x) (hx : Bounded A r x) : ∃ j, Choice A r x j := by
  have h : SameOff A ∅ x x :=
    ⟨fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => by simp, fun _ _ _ => rfl⟩
  obtain ⟨j,_,hj,_⟩ := h.choose ha hr nx nx hx hx (Subset.refl ∅) (.inl rfl)
  exact ⟨j,hj⟩

end SymFun.HookRibbon.Circle
