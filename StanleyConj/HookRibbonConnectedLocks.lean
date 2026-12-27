import StanleyConj.HookRibbonConnectedPinTest

/-!
# Tight intervals for splitting a block

Our adjacent contraction argument for Theorem S1 in §2 of the unpublished
`shelling.md` at `787214f`. On the expanded ground set the contracted
block contains both endpoints. A split is forbidden when it splits that
block within a tight linear interval. Two tight intervals meeting in this
block merge by submodularity.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I J : Finset ℕ} {x y : ℕ → ℕ} {z d c : ℕ} {R : Finset ℕ → ℕ}

/-- A partition before splitting the block of the adjacent pair 0,z.
There is room for an extra block on every set containing both endpoints. -/
structure Ready (A : Finset ℕ) (z : ℕ) (R : Finset ℕ → ℕ) (x : ℕ → ℕ) : Prop where
  /-- First point. -/
  first : 0 ∈ A
  /-- Last point. -/
  last : z ∈ A
  /-- The original order ends at z. -/
  top : ∀ i ∈ A, i ≤ z
  /-- The identified points have the same name. -/
  eq : x z = x 0
  /-- The collapsed partition is noncrossing. -/
  nc : NC A x
  /-- Every block count is within rank. -/
  bound : ∀ I, I ⊆ A → count x I ≤ R I
  /-- Both endpoints will be separated in every lift. -/
  strict : ∀ I, I ⊆ A → 0 ∈ I → z ∈ I → count x I < R I

/-- An interval on which the count already equals rank. -/
def Lock (A : Finset ℕ) (R : Finset ℕ → ℕ) (x : ℕ → ℕ) (I : Finset ℕ) : Prop :=
  Gap A I ∧ count x I = R I

/-- A point in the block of 0 in both partitions. -/
def Root (A : Finset ℕ) (x y : ℕ → ℕ) (d : ℕ) : Prop :=
  d ∈ A ∧ x d = x 0 ∧ y d = y 0

/-- A split after c is permitted if no tight interval sees both parts
of the block of 0. -/
def Permitted (A : Finset ℕ) (R : Finset ℕ → ℕ) (x : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ I, Lock A R x I → ∀ i ∈ I, x i = x 0 → ∀ j ∈ I, x j = x 0 → i ≤ c → c < j → False

/-- Two intersecting linear intervals have convex union. -/
theorem Gap.overlap (hi : Gap A I) (hj : Gap A J) (di : d ∈ I) (dj : d ∈ J) :
    Gap A (I ∪ J) :=
  hi.union hj dj (by rw [insert_eq_of_mem di]; exact hi)

/-- The two exclusive parts of overlapping intervals are separated by
each point of the overlap. -/
theorem Gap.separate (hi : Gap A I) (hj : Gap A J) (di : d ∈ I) (dj : d ∈ J)
    {u w : ℕ} (ui : u ∈ I) (uj : u ∉ J) (wj : w ∈ J) (wi : w ∉ I) :
    u < d ∧ d < w ∨ w < d ∧ d < u := by
  rcases le_total u w with l | l
  · exact .inl ⟨lt_of_not_ge fun e => uj (hj.2 dj wj (hi.1 ui) e l),
      lt_of_not_ge fun e => wi (hi.2 ui di (hj.1 wj) l e)⟩
  · exact .inr ⟨lt_of_not_ge fun e => wi (hi.2 di ui (hj.1 wj) e l),
      lt_of_not_ge fun e => uj (hj.2 wj dj (hi.1 ui) l e)⟩

/-- A chord straddling a point of the block of 0 belongs to that block. -/
theorem Ready.straddle (h : Ready A z R x) {u w : ℕ} (hu : u ∈ A) (hw : w ∈ A)
    (hd : d ∈ A) (he : x d = x 0) (hl : u < d) (hr : d < w) (eq : x u = x w) :
    x u = x 0 := by
  by_cases hz : u = 0
  · rw [hz]
  exact (h.nc h.first hu hd hw (Nat.pos_of_ne_zero hz) hl hr he.symm eq).symm

/-- For intervals meeting in the block of 0, every block meeting both
meets their intersection. -/
theorem Ready.shared (h : Ready A z R x) (hi : Gap A I) (hj : Gap A J)
    (di : d ∈ I) (dj : d ∈ J) (he : x d = x 0) :
    I.image x ∩ J.image x = (I ∩ J).image x := by
  ext i
  constructor
  · intro hi'
    obtain ⟨a,b⟩ := mem_inter.mp hi'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp a
    obtain ⟨w,hw,eq⟩ := mem_image.mp b
    by_cases hj' : u ∈ J
    · exact mem_image_of_mem _ (mem_inter.mpr ⟨hu,hj'⟩)
    by_cases hi'' : w ∈ I
    · exact mem_image.mpr ⟨w,mem_inter.mpr ⟨hi'',hw⟩,eq⟩
    refine mem_image.mpr ⟨d,mem_inter.mpr ⟨di,dj⟩,he.trans ?_⟩
    rcases hi.separate hj di dj hu hj' hw hi'' with ⟨l,r⟩ | ⟨l,r⟩
    · exact (h.straddle (hi.1 hu) (hj.1 hw) (hi.1 di) he l r eq.symm).symm
    · exact (h.straddle (hj.1 hw) (hi.1 hu) (hi.1 di) he l r eq).symm.trans eq
  · intro h'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hu).1,mem_image_of_mem _ (mem_inter.mp hu).2⟩

/-- Submodularity merges two tight intervals meeting in the block of 0. -/
theorem Lock.merge (hi : Lock A R x I) (hj : Lock A R x J) (hr : Rank R)
    (h : Ready A z R x) (di : d ∈ I) (dj : d ∈ J) (he : x d = x 0) :
    Lock A R x (I ∪ J) := by
  have hu := hi.1.overlap hj.1 di dj
  have eq := card_union_add_card_inter (I.image x) (J.image x)
  rw [← image_union,h.shared hi.1 hj.1 di dj he] at eq
  change count x (I ∪ J) + count x (I ∩ J) = count x I + count x J at eq
  have := h.bound _ hu.1
  have := h.bound _ (show I ∩ J ⊆ A from inter_subset_left.trans hi.1.1)
  have := hr.sub I J
  have := hi.2
  have := hj.2
  exact ⟨hu,by omega⟩

/-- A tight interval cannot contain both endpoints. -/
theorem Lock.not_both (hi : Lock A R x I) (h : Ready A z R x)
    (h₀ : 0 ∈ I) (hz : z ∈ I) : False :=
  (h.strict I hi.1.1 h₀ hz).ne hi.2

/-- Reversing the order of the partitions preserves their common root points. -/
theorem Root.symm (h : Root A x y d) : Root A y x d := ⟨h.1,h.2.2,h.2.1⟩

end SymFun.HookRibbon.Circle
