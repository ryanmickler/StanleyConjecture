import StanleyConj.HookRibbonConnectedTransversal

/-!
# Deleting and inserting the first point

The circle model in §2 of the unpublished `shelling.md` at `787214f`,
Lemma D1. Use coordinates starting at v, numbered 0. Other points need not
be consecutive.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I G : Finset ℕ} {k i j : ℕ} {x y : ℕ → ℕ} {R : Finset ℕ → ℕ}

/-- The rank of the interval containing 0 with complementary gap G. -/
def atGap (A : Finset ℕ) (R : Finset ℕ → ℕ) (G : Finset ℕ) :=
  R (insert 0 (A \ G))

/-- Taking ranks of complements supplies the merging hypotheses. -/
theorem Rank.gaps (hr : Rank R) (hp : 0 < R {0}) (A : Finset ℕ) :
    GapRank A (atGap A R) := by
  refine ⟨by simpa [atGap] using hp, ?_⟩
  intro G H _ _
  have h := hr.sub (insert 0 (A \ G)) (insert 0 (A \ H))
  have hu : insert 0 (A \ G) ∪ insert 0 (A \ H) = insert 0 (A \ (G ∩ H)) := by
    ext i
    simp only [mem_union, mem_insert, mem_sdiff, mem_inter]
    tauto
  have hi : insert 0 (A \ G) ∩ insert 0 (A \ H) = insert 0 (A \ (G ∪ H)) := by
    ext i
    simp only [mem_union, mem_insert, mem_sdiff, mem_inter]
    tauto
  rw [hu, hi, add_comm] at h
  exact h

/-- The ranks with 0 included still bound the block counts after deletion. -/
theorem Family.bounded (h : Family A k R x) (hr : Rank R) :
    Bounded A (atGap A R) x := fun _ _ =>
  (h.2.2 _ sdiff_subset).trans (hr.mono (subset_insert _ _))

/-- Attach point 0 to the block containing j. -/
def attach (x : ℕ → ℕ) (j i : ℕ) := if i = 0 then x j else x i

/-- The inserted point has the chosen block name. -/
@[simp] theorem attach_zero (x : ℕ → ℕ) (j : ℕ) : attach x j 0 = x j := rfl

/-- Old names are unchanged on A. -/
theorem attach_old (ha : 0 ∉ A) (hi : i ∈ A) : attach x j i = x i := by
  have hn : i ≠ 0 := fun e => ha (e ▸ hi)
  simp [attach, hn]

/-- Adding the first point to a visible block preserves noncrossing. -/
theorem Visible.attach_nc (hv : Visible A x j) (hx : NC A x) (ha : 0 ∉ A) (hj : j ∈ A) :
    NC (insert 0 A) (attach x j) := by
  intro a b c d h₁ h₂ h₃ h₄ ab bc cd e f
  have hb := (mem_insert.mp h₂).resolve_left (by omega)
  have hc := (mem_insert.mp h₃).resolve_left (by omega)
  have hd := (mem_insert.mp h₄).resolve_left (by omega)
  rw [attach_old ha hc] at e
  rw [attach_old ha hb, attach_old ha hd] at f
  rw [attach_old ha hb]
  rcases mem_insert.mp h₁ with rfl | hu
  · rw [attach_zero] at e ⊢
    rcases lt_trichotomy j b with h | h | h
    · exact hx hj hb hc hd h bc cd e f
    · rw [h]
    rcases lt_trichotomy j d with h' | h' | h'
    · exact (hv hb hd h h' f).symm
    · rw [h', f]
    · exact e.trans (hx hb hc hd hj bc cd h' f e.symm).symm
  · rw [attach_old ha hu] at e ⊢
    exact hx hu hb hc hd ab bc cd e f

/-- Image on a subset of the old points is unchanged by insertion. -/
theorem image_attach (ha : 0 ∉ A) (hi : I ⊆ A) :
    I.image (attach x j) = I.image x :=
  image_congr fun _ hu => attach_old ha (hi hu)

/-- Insertion in an existing block preserves the number of blocks. -/
theorem count_attach (ha : 0 ∉ A) (hj : j ∈ A) :
    count (attach x j) (insert 0 A) = count x A := by
  rw [count, count, image_insert, image_attach ha (Subset.refl A), attach_zero,
    insert_eq_of_mem (mem_image_of_mem _ hj)]

/-- Classes of intervals after the cut at 0. A cyclic interval through 0
has an order-convex complement in the old points. -/
theorem Cyclic.gap (hi : Cyclic (insert 0 A) I) (hz : 0 ∈ I) :
    Gap A (A \ I) := by
  refine ⟨sdiff_subset, ?_⟩
  intro u w z hu hw hza hul hlw
  refine mem_sdiff.mpr ⟨hza,fun he => ?_⟩
  rcases hi.2 with h | h
  · exact (mem_sdiff.mp hu).2 (h.2 hz he (mem_insert_of_mem (mem_sdiff.mp hu).1)
      (Nat.zero_le _) hul)
  · have sub : A \ I ⊆ insert 0 A \ I :=
      fun _ hy => mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩
    exact (mem_sdiff.mp (h.2 (sub hu) (sub hw) (mem_insert_of_mem hza) hul hlw)).2 he

/-- A visible choice satisfies every cyclic interval inequality on insertion. -/
theorem Choice.intervals (h : Choice A (atGap A R) x j) (hx : Family A k R x)
    (hr : Rank R) (ha : 0 ∉ A) : IntervalFamily (insert 0 A) k R (attach x j) := by
  refine ⟨h.2.1.attach_nc hx.1 ha h.1, (count_attach ha h.1).trans hx.2.1, ?_⟩
  intro I hi
  by_cases hz : 0 ∈ I
  · let G := A \ I
    have hg : Gap A G := hi.gap hz
    have eq : I = insert 0 (A \ G) := by
      ext z
      simp only [G, mem_insert, mem_sdiff]
      have hsub : z ∈ I → z = 0 ∨ z ∈ A := fun he => mem_insert.mp (hi.1 he)
      by_cases e : z = 0
      · simp [e,hz]
      tauto
    rw [eq, count, image_insert, image_attach ha sdiff_subset, attach_zero]
    have hb := hx.bounded hr G hg.1
    change (insert (x j) ((A \ G).image x)).card ≤ atGap A R G
    by_cases hm : x j ∈ (A \ G).image x
    · rwa [insert_eq_of_mem hm]
    rw [card_insert_of_notMem hm]
    exact lt_of_le_of_ne hb (fun he => hm (h.2.2 G ⟨hg,he⟩))
  · have sub : I ⊆ A := fun z he =>
      (mem_insert.mp (hi.1 he)).resolve_left (fun e => hz (e ▸ he))
    rw [count, image_attach ha sub]
    exact hx.2.2 _ sub

end SymFun.HookRibbon.Circle
