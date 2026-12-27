import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image

/-!
# Deletion in a positroid family, the witness intervals

The source is the circle model in §2 of the unpublished `shelling.md` at
`787214f`, Lemmas D1 and D2. Cut at the deleted point v and order the
remaining points A from v. A partition x is specified by a block name x
i at each point i. A cyclic interval containing v is specified by its
complementary gap G, an order-convex subset of A. The value r G is the
rank of that interval, including v. A witness is an interval on which
the old blocks already attain the bound. We use submodularity only in
the merging argument.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A G H : Finset ℕ} {x : ℕ → ℕ} {i j : ℕ} {r : Finset ℕ → ℕ}

/-- The number of blocks meeting a set of points, with names read only on that set. -/
def count (x : ℕ → ℕ) (S : Finset ℕ) := (S.image x).card

/-- Noncrossing in the order starting just after the deleted point. -/
def NC (A : Finset ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ ⦃i j k l⦄, i ∈ A → j ∈ A → k ∈ A → l ∈ A →
    i < j → j < k → k < l → x i = x k → x j = x l → x i = x j

/-- The block of j can be joined to v without crossing an existing chord. -/
def Visible (A : Finset ℕ) (x : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ ⦃u w⦄, u ∈ A → w ∈ A → u < j → j < w → x u = x w → x u = x j

/-- An interval of remaining points, possibly empty. -/
def Gap (A G : Finset ℕ) : Prop :=
  G ⊆ A ∧ ∀ ⦃u w i⦄, u ∈ G → w ∈ G → i ∈ A → u ≤ i → i ≤ w → i ∈ G

/-- The rank at the singleton v is positive and interval ranks are submodular
on taking complements of gaps. -/
structure GapRank (A : Finset ℕ) (r : Finset ℕ → ℕ) : Prop where
  /-- The deleted point is not a loop. -/
  pos : 0 < r A
  /-- Complementation exchanges intersection and union in submodularity. -/
  sub : ∀ G H, G ⊆ A → H ⊆ A → r (G ∪ H) + r (G ∩ H) ≤ r G + r H

/-- All old block counts are bounded by the ranks with v included. -/
def Bounded (A : Finset ℕ) (r : Finset ℕ → ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ G, G ⊆ A → count x (A \ G) ≤ r G

/-- A gap representing a witness interval. -/
def Tight (A : Finset ℕ) (r : Finset ℕ → ℕ) (x : ℕ → ℕ) (G : Finset ℕ) : Prop :=
  Gap A G ∧ count x (A \ G) = r G

/-- The block of j meets every witness. -/
def Valid (A : Finset ℕ) (r : Finset ℕ → ℕ) (x : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ G, Tight A r x G → x j ∈ (A \ G).image x

/-- Noncrossing and all interval inequalities for inserting v into the block of j. -/
def Choice (A : Finset ℕ) (r : Finset ℕ → ℕ) (x : ℕ → ℕ) (j : ℕ) : Prop :=
  j ∈ A ∧ Visible A x j ∧ Valid A r x j

/-- The singleton v cannot witness a violation when v is a nonloop. -/
theorem Tight.proper (hg : Tight A r x G) (hr : GapRank A r) : ¬ A ⊆ G := by
  intro h
  have e := hg.2
  rw [Subset.antisymm hg.1.1 h, sdiff_self] at e
  have := hr.pos
  simp [count] at e
  omega

/-- If G omits some point, one can enlarge G by just one point and stay convex. -/
theorem Gap.extend (hg : Gap A G) (hne : ¬ A ⊆ G) :
    ∃ i ∈ A, i ∉ G ∧ Gap A (insert i G) := by
  classical
  have ex : ∃ i ∈ A, i ∉ G := by
    by_contra! h
    exact hne fun i hi => h i hi
  by_cases h : ∃ i ∈ A, i ∉ G ∧ ∀ j ∈ G, j < i
  · let B := A.filter fun i => i ∉ G ∧ ∀ j ∈ G, j < i
    obtain ⟨k, hk, hk'⟩ := h
    obtain ⟨i, hi, hmin⟩ := exists_min_image B id ⟨k, mem_filter.mpr ⟨hk,hk'⟩⟩
    obtain ⟨ha,hn,ht⟩ := mem_filter.mp hi
    refine ⟨i,ha,hn,insert_subset ha hg.1, ?_⟩
    intro u w j hu' hw hj huj hjw
    rcases mem_insert.mp hu' with rfl | hu
    · rcases mem_insert.mp hw with rfl | hw
      · exact mem_insert.mpr (.inl (by omega))
      · have := ht w hw
        omega
    rcases mem_insert.mp hw with rfl | hw
    · by_cases he : j ∈ G
      · exact mem_insert_of_mem he
      have hji : id w ≤ id j := hmin j (mem_filter.mpr ⟨hj, he, by
        intro z hz
        exact lt_of_not_ge fun h => he (hg.2 hu hz hj huj h)⟩)
      exact mem_insert.mpr (.inl (le_antisymm hjw hji))
    · exact mem_insert_of_mem (hg.2 hu hw hj huj hjw)
  · obtain ⟨k,hk,hk'⟩ := ex
    obtain ⟨i, hi, hmax⟩ := exists_max_image (A \ G) id ⟨k, mem_sdiff.mpr ⟨hk,hk'⟩⟩
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hi
    have small (z : ℕ) (hz : z ∈ G) : i < z := by
      by_contra! hzi
      apply h
      exact ⟨i, ha, hn, fun u hu => lt_of_not_ge fun h' => hn (hg.2 hz hu ha hzi h')⟩
    refine ⟨i,ha,hn,insert_subset ha hg.1, ?_⟩
    intro u w j hu hw hj huj hjw
    by_cases he : j ∈ G
    · exact mem_insert_of_mem he
    have hji : j ≤ i := hmax j (mem_sdiff.mpr ⟨hj,he⟩)
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_insert.mpr (.inl (le_antisymm hji huj))
    · have := small u hu
      omega

/-- A gap meeting a second gap at a new adjacent point has convex union
with the original one. -/
theorem Gap.union (hg : Gap A G) (hh : Gap A H) (hi : i ∈ H)
    (he : Gap A (insert i G)) : Gap A (G ∪ H) := by
  refine ⟨union_subset hg.1 hh.1, ?_⟩
  intro u w j hu hw hj huj hjw
  have side (a : ℕ) (ha : a ∈ G) (e : a ≤ j ∧ j ≤ i ∨ i ≤ j ∧ j ≤ a) : j ∈ G ∪ H := by
    have h : j ∈ insert i G := by
      rcases e with e | e
      · exact he.2 (mem_insert_of_mem ha) (mem_insert_self _ _) hj e.1 e.2
      · exact he.2 (mem_insert_self _ _) (mem_insert_of_mem ha) hj e.1 e.2
    rcases mem_insert.mp h with rfl | h
    · exact mem_union_right _ hi
    · exact mem_union_left _ h
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hw with hw | hw
  · exact mem_union_left _ (hg.2 hu hw hj huj hjw)
  · rcases le_total j i with h | h
    · exact side u hu (.inl ⟨huj,h⟩)
    · exact mem_union_right _ (hh.2 hi hw hj h hjw)
  · rcases le_total i j with h | h
    · exact side w hw (.inr ⟨h,hjw⟩)
    · exact mem_union_right _ (hh.2 hu hi hj huj h)
  · exact mem_union_right _ (hh.2 hu hw hj huj hjw)

end SymFun.HookRibbon.Circle
