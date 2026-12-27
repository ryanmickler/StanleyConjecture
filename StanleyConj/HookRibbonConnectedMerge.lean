import StanleyConj.HookRibbonConnectedTree

/-!
# Projecting a complementary partition through an adjacent pair

Theorem B, Case 2, in §2 of the unpublished `shelling.md` at `787214f`,
with the rank bounds for our direct proof of Theorem S1. Merge the last
block into the first, then omit the last point. Noncrossing recovers the
old partition by a cut at the last occurrence of the first name.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A I : Finset ℕ} {R : Finset ℕ → ℕ} {x p t : ℕ → ℕ} {z i j c k : ℕ}

/-- Merging the blocks containing 0 and z under the name of 0. -/
def mergeEnds (z : ℕ) (x : ℕ → ℕ) (i : ℕ) := if x i = x z then x 0 else x i

/-- The first block keeps its name. -/
@[simp] theorem mergeEnds_zero (z : ℕ) (x : ℕ → ℕ) : mergeEnds z x 0 = x 0 := by
  simp [mergeEnds]

/-- The last point acquires the first name. -/
@[simp] theorem mergeEnds_last (z : ℕ) (x : ℕ → ℕ) : mergeEnds z x z = x 0 := by
  simp [mergeEnds]

/-- The merged block is the union of the two endpoint blocks. -/
theorem mergeEnds_root :
    mergeEnds z x i = x 0 ↔ x i = x 0 ∨ x i = x z := by
  unfold mergeEnds
  split <;> simp_all

/-- A merged equality is either an old equality or identifies two points
of the merged block. -/
theorem mergeEnds_eq :
    mergeEnds z x i = mergeEnds z x j ↔
      x i = x j ∨ (mergeEnds z x i = x 0 ∧ mergeEnds z x j = x 0) := by
  unfold mergeEnds
  split_ifs <;> grind

/-- If a chord contains a point of either endpoint block, both ends of
the chord are in the merged block. -/
theorem Ends.chord (h : Ends A z) (hx : NC (insert z A) x)
    {a b i : ℕ} (ha : a ∈ insert z A) (hb : b ∈ insert z A) (hi : i ∈ insert z A)
    (l : a < i) (r : i < b) (e : x a = x b) (he : mergeEnds z x i = x 0) :
    mergeEnds z x a = x 0 := by
  rw [mergeEnds_root] at he ⊢
  rcases he with f | f
  · by_cases ha' : a = 0
    · exact .inl (by rw [ha'])
    exact .inl (hx h.zero ha hi hb (Nat.pos_of_ne_zero ha') l r f.symm e).symm
  · rcases (h.le hb).eq_or_lt with hb' | hb'
    · exact .inr (by rwa [← hb'])
    exact .inr ((hx ha hi hb (mem_insert_self _ _) l r hb' e f).trans f)

/-- Merging adjacent endpoint blocks preserves noncrossing. -/
theorem Ends.merge_nc (h : Ends A z) (hx : NC (insert z A) x) :
    NC (insert z A) (mergeEnds z x) := by
  intro a b u v ha hb hu hv l m r e f
  rcases mergeEnds_eq.mp e with e' | e' <;> rcases mergeEnds_eq.mp f with f' | f'
  · exact mergeEnds_eq.mpr (.inl (hx ha hb hu hv l m r e' f'))
  · exact (h.chord hx ha hu hb l m e' f'.1).trans f'.1.symm
  · exact e'.1.trans (h.chord hx hb hv hu m r f' e'.2).symm
  · exact e'.1.trans f'.1.symm

/-- A complementary partition is a split of its projection. The cut is
the last occurrence of the first block before z. -/
theorem Ends.split (h : Ends A z) (hx : NC (insert z A) x) (he : x z ≠ x 0) :
    ∃ c, c < z ∧ Split (insert z A) (mergeEnds z x) c x := by
  let B := (insert z A).filter fun a => x a = x 0
  have hz : 0 ∈ B := mem_filter.mpr ⟨h.zero,rfl⟩
  obtain ⟨a,ha,hm⟩ := exists_max_image B id ⟨_,hz⟩
  obtain ⟨ha',ea⟩ := mem_filter.mp ha
  have l : a < z := lt_of_le_of_ne (h.le ha') (fun e => he (e ▸ ea))
  have side (u : ℕ) (hu : u ∈ insert z A) (e : mergeEnds z x u = x 0) :
      u ≤ a ↔ x u = x 0 := by
    refine ⟨fun le => ?_,fun f => hm _ (mem_filter.mpr ⟨hu,f⟩)⟩
    rcases mergeEnds_root.mp e with f | f
    · exact f
    by_cases g : u = 0
    · rw [g]
    rcases le.eq_or_lt with rfl | e'
    · exact ea
    exact (hx h.zero hu ha' (mem_insert_self _ _) (Nat.pos_of_ne_zero g)
      e' l ea.symm f).symm
  refine ⟨a,l,?_⟩
  intro i j hi hj
  rw [mergeEnds_zero]
  constructor
  · intro e
    have hm' := (mergeEnds_eq (z := z)).mpr (.inl e)
    exact ⟨hm',fun g => (side _ hi g).trans ((by rw [e] : x i = x 0 ↔ x j = x 0).trans
      (side _ hj (hm'.symm.trans g)).symm)⟩
  · rintro ⟨e,f⟩
    rcases mergeEnds_eq.mp e with g | ⟨g,g'⟩
    · exact g
    have b := (side _ hi g).symm.trans ((f g).trans (side _ hj g'))
    have := mergeEnds_root.mp g
    have := mergeEnds_root.mp g'
    grind

/-- Identifying two block names never raises any block count. -/
theorem Split.le (hs : Split A p c x) (hi : I ⊆ A) : count p I ≤ count x I := by
  by_cases st : Straddles I p c
  · rw [hs.increment hi st]
    omega
  exact ((hs.unchanged hi st).count_eq (Subset.refl I)).ge

/-- The projected partition satisfies the new rank bounds. The bound
with one subtracted follows by adjoining both endpoints to the subset. -/
theorem Vertex.project (hx : Vertex (insert z A) (k+1) R t x) (h : Ends A z)
    (ht : t z = t 0) : Vertex A k (pin z R) t (mergeEnds z x) := by
  let p := mergeEnds z x
  obtain ⟨c,hc,hs⟩ := h.split hx.1.1 (hx.separates h ht)
  have eq : p z = p 0 := by simp [p]
  have inc (I : Finset ℕ) (hi : I ⊆ insert z A) (hz : z ∈ I) (h₀ : 0 ∈ I) :
      count x I = count p I + 1 :=
    hs.increment hi ⟨0,h₀,rfl,z,hz,eq,Nat.zero_le _,hc⟩
  have hk := inc _ (Subset.refl _) (mem_insert_self _ _) h.zero
  rw [h.count_drop eq,hx.1.2.1] at hk
  have nc := h.merge_nc hx.1.1
  have sub := subset_insert z A
  refine ⟨⟨fun _ _ _ _ a b u v => nc (sub a) (sub b) (sub u) (sub v),
    (Nat.succ.inj hk).symm,?_⟩,?_,(hs.joined_iff h ht eq hc).mp hx.2.2⟩
  · intro I hi
    apply le_min ((hs.le (hi.trans sub)).trans (hx.1.2.2 _ (hi.trans sub)))
    have old : both z I ⊆ insert z A := insert_subset h.zero (insert_subset_insert _ hi)
    have b := hx.1.2.2 _ old
    rw [inc _ old (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)] at b
    have e : count p I ≤ count p (both z I) :=
      card_le_card (image_mono p (show I ⊆ both z I from
        (subset_insert _ _).trans (subset_insert _ _)))
    exact e.trans (Nat.le_sub_of_add_le b)
  · have e := hx.2.1
    rw [h.count_drop ht,card_insert_of_notMem h.fresh] at e
    omega

end SymFun.HookRibbon.Circle
