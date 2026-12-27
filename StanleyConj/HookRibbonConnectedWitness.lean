import StanleyConj.HookRibbonConnectedGaps
import Mathlib.Data.Finset.Prod

/-!
# Merging two witness intervals

For Lemmas D1 and D2 in §2 of the unpublished `shelling.md` at `787214f`.
Instead of numbering the visible blocks, choose a gap maximal by inclusion.
At the next point outside it take a longest enclosing chord. A witness
invalidating the block of that chord has a gap which merges with the maximal
gap.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A G H : Finset ℕ} {x y : ℕ → ℕ} {i j a b : ℕ} {r : Finset ℕ → ℕ}

/-- No block joins the two exclusive parts of G and H. This suffices for
the correction term γ in the merging inequality to vanish. -/
def NoBridge (x : ℕ → ℕ) (G H : Finset ℕ) : Prop :=
  ∀ ⦃u w⦄, u ∈ G → u ∉ H → w ∈ H → w ∉ G → x u ≠ x w

/-- The block count is modular on the two complements when there is no bridge. -/
theorem NoBridge.count_eq (hn : NoBridge x G H) (A : Finset ℕ) :
    count x (A \ (G ∪ H)) + count x (A \ (G ∩ H)) =
      count x (A \ G) + count x (A \ H) := by
  have h₁ : ((A \ G).image x ∩ (A \ H).image x) = (A \ (G ∪ H)).image x := by
    ext z
    simp only [mem_inter, mem_image, mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨⟨w,⟨hw,hg⟩,rfl⟩,u,⟨hu,hh⟩,he⟩
      by_cases h : u ∈ G
      · exact ⟨w, ⟨hw,hg,fun e => hn h hh e hg he⟩,rfl⟩
      exact ⟨u,⟨hu,h,hh⟩,he⟩
    · rintro ⟨u,⟨hu,hg,hh⟩,rfl⟩
      exact ⟨⟨u,⟨hu,hg⟩,rfl⟩,u,⟨hu,hh⟩,rfl⟩
  have h₂ : (A \ G) ∪ (A \ H) = A \ (G ∩ H) := by
    ext z
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have e := card_union_add_card_inter ((A \ G).image x) ((A \ H).image x)
  rw [h₁, ← image_union, h₂, add_comm] at e
  exact e

/-- Two witnesses with convex union of gaps merge to a single witness if
there is no bridge between the exclusive parts. -/
theorem Tight.merge (hg : Tight A r x G) (hh : Tight A r x H)
    (hr : GapRank A r) (hb : Bounded A r x) (hu : Gap A (G ∪ H))
    (hn : NoBridge x G H) : Tight A r x (G ∪ H) := by
  refine ⟨hu, ?_⟩
  have := hn.count_eq A
  have := hr.sub G H hg.1.1 hh.1.1
  have := hb (G ∪ H) hu.1
  have := hb (G ∩ H) (Subset.trans inter_subset_left hg.1.1)
  have := hg.2
  have := hh.2
  omega

/-- A longest chord enclosing i, including a degenerate chord at a singleton. -/
structure Outer (A : Finset ℕ) (x : ℕ → ℕ) (i a b : ℕ) : Prop where
  /-- First endpoint. -/
  left : a ∈ A
  /-- Last endpoint. -/
  right : b ∈ A
  /-- The first endpoint is at or before i. -/
  lower : a ≤ i
  /-- The last endpoint is at or after i. -/
  upper : i ≤ b
  /-- Both endpoints belong to one block. -/
  eq : x a = x b
  /-- Every chord enclosing i lies in this span. -/
  covers : ∀ ⦃u w⦄, u ∈ A → w ∈ A → u ≤ i → i ≤ w → x u = x w → a ≤ u ∧ w ≤ b

/-- Among chords enclosing a point, a longest one contains all others by
noncrossing. In particular the outer span is uniquely determined. -/
theorem NC.outer (hx : NC A x) (hi : i ∈ A) : ∃ a b, Outer A x i a b := by
  let chords := (A ×ˢ A).filter fun z => z.1 ≤ i ∧ i ≤ z.2 ∧ x z.1 = x z.2
  have h : (i,i) ∈ chords := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hi⟩,le_rfl,le_rfl,rfl⟩
  obtain ⟨⟨a,b⟩, hab, hm⟩ := exists_max_image chords (fun z => z.2 - z.1) ⟨_,h⟩
  have bound (u w : ℕ) (hu : u ∈ A) (hw : w ∈ A) (hl : u ≤ i) (hr : i ≤ w) (e : x u = x w) :
      w - u ≤ b - a := hm (u,w) (mem_filter.mpr ⟨mem_product.mpr ⟨hu,hw⟩,hl,hr,e⟩)
  simp only [chords, mem_filter, mem_product] at hab
  obtain ⟨⟨ha,hb⟩,hl,hr,e⟩ := hab
  refine ⟨a,b,ha,hb,hl,hr,e,?_⟩
  intro u w hu hw hu' hw' he
  have := bound u w hu hw hu' hw' he
  constructor
  · by_contra! h
    have eq : x u = x a := by
      rcases (show a ≤ w by omega).eq_or_lt with h' | h'
      · rwa [h']
      exact hx hu ha hw hb h h' (by omega) he e
    have := bound u b hu hb hu' hr (eq.trans e)
    omega
  · by_contra! h
    have eq : x a = x u := by
      rcases (show u ≤ b by omega).eq_or_lt with h' | h'
      · rwa [h']
      exact hx ha hu hb hw (by omega) h' h e he
    have := bound a w ha hw hl hw' (eq.trans he)
    omega

/-- The first endpoint of an outer chord belongs to a visible block. -/
theorem Outer.visible (ho : Outer A x i a b) (hx : NC A x) : Visible A x a := by
  intro u w hu hw hl hr he
  by_cases h : i ≤ w
  · have := (ho.covers hu hw (hl.le.trans ho.lower) h he).1
    omega
  exact hx hu ho.left hw ho.right hl hr (lt_of_not_ge h |>.trans_le ho.upper) he ho.eq

/-- A gap invalidating the block of the chosen chord contains its whole span. -/
theorem Outer.inside (ho : Outer A x i a b) (hh : Gap A H)
    (he : x a ∉ (A \ H).image x) {z : ℕ} (hz : z ∈ A) (hl : a ≤ z) (hr : z ≤ b) :
    z ∈ H := by
  have ha : a ∈ H := by
    by_contra h
    exact he (mem_image_of_mem _ (mem_sdiff.mpr ⟨ho.left,h⟩))
  have hb : b ∈ H := by
    by_contra h
    exact he (mem_image.mpr ⟨b,mem_sdiff.mpr ⟨ho.right,h⟩,ho.eq.symm⟩)
  exact hh.2 ha hb hz hl hr

/-- At a point adjacent to G, a gap H invalidating the visible block
above the point has no bridge to G. Any such chord would enclose that
point, forcing its endpoints into H. -/
theorem Outer.noBridge (ho : Outer A x i a b) (hi : i ∈ A)
    (he : Gap A (insert i G)) (hh : Gap A H) (hn : x a ∉ (A \ H).image x) :
    NoBridge x G H := by
  intro u w hu hu' hw hw' eq
  have huA := he.1 (mem_insert_of_mem hu)
  have hwA := hh.1 hw
  have hiH := ho.inside hh hn hi ho.lower ho.upper
  have sep : (u ≤ i ∧ i ≤ w) ∨ (w ≤ i ∧ i ≤ u) := by
    by_contra! h
    rcases le_total u w with hu'₁ | hu'₁
    · by_cases h' : u ≤ i
      · have : w ∈ insert i G := he.2 (mem_insert_of_mem hu) (mem_insert_self _ _) hwA hu'₁ (by omega)
        simp [hw'] at this
        omega
      · exact hu' (hh.2 hiH hw huA (by omega) hu'₁)
    · by_cases h' : i ≤ u
      · have : w ∈ insert i G := he.2 (mem_insert_self _ _) (mem_insert_of_mem hu) hwA (by omega) hu'₁
        simp [hw'] at this
        omega
      · exact hu' (hh.2 hw hiH huA hu'₁ (by omega))
  apply hu'
  rcases sep with ⟨l,r⟩ | ⟨l,r⟩
  · exact ho.inside hh hn huA (ho.covers huA hwA l r eq).1 (l.trans ho.upper)
  · exact ho.inside hh hn huA (ho.lower.trans r) (ho.covers hwA huA l r eq.symm).2

end SymFun.HookRibbon.Circle
