import StanleyConj.Hook21FlowStaircase

/-!
# Staircase charts for lattice walls

For a prescribed lattice box b we order the rows and columns to place
b at the first row and last column. Its link is then the simplex on the
other boxes of its row and column. We use this chart to prove Mickler's
wall factorization. All indices concern the lattice diagram.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- The staircase condition in independently permuted row and column orders. -/
def OrderedFace (a c : Equiv.Perm (Fin n)) (S : Finset (Box n)) : Prop :=
  ∀ i j k l : Fin n, i < k → l < j → (a i,c j) ∈ S → (a k,c l) ∉ S

/-- The unique table of overlaps in arbitrary orders. Permuting the
indices preserves every sum in the margin equations. -/
theorem ordered_partition (a c : Equiv.Perm (Fin n)) (m : Pair n ℝ) (hm : InCone m) :
    ∃! T : Box n → ℝ, (∀ e, 0 ≤ T e) ∧ OrderedFace a c (support T) ∧ boundary T = m := by
  classical
  let u : Pair n ℝ := (m.1 ∘ a,m.2 ∘ c)
  have hu : InCone u := by
    refine ⟨fun i => hm.1 _,fun j => hm.2.1 _,?_⟩
    simp only [u,Function.comp_apply]
    rw [Equiv.sum_comp a,Equiv.sum_comp c,hm.2.2]
  obtain ⟨T,⟨ht,hs,he⟩,huniq⟩ := (staircase n).partition u hu
  have hst : StaircaseFace (support T) := (mem_filter.mp hs).2
  refine ⟨fun e => T (a.symm e.1,c.symm e.2),⟨fun e => ht _,?_,?_⟩,?_⟩
  · simpa only [OrderedFace,StaircaseFace,mem_support,Equiv.symm_apply_apply] using hst
  · apply Prod.ext
    · funext i
      change ∑ j, T (a.symm i,c.symm j) = m.1 i
      rw [Equiv.sum_comp c.symm (fun j => T (a.symm i,j))]
      simpa [boundary,u] using congrArg (fun v : Pair n ℝ => v.1 (a.symm i)) he
    · funext j
      change ∑ i, T (a.symm i,c.symm j) = m.2 j
      rw [Equiv.sum_comp a.symm (fun i => T (i,c.symm j))]
      simpa [boundary,u] using congrArg (fun v : Pair n ℝ => v.2 (c.symm j)) he
  · rintro S ⟨hs,ho,hb⟩
    have h : (fun e : Box n => S (a e.1,c e.2)) = T := by
      refine huniq _ ⟨fun _ => hs _,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · simpa only [OrderedFace,StaircaseFace,mem_support] using ho
      · apply Prod.ext
        · funext i
          change ∑ j, S (a i,c j) = m.1 (a i)
          rw [Equiv.sum_comp c (fun j => S (a i,j))]
          exact congrArg (fun v : Pair n ℝ => v.1 (a i)) hb
        · funext j
          change ∑ i, S (a i,c j) = m.2 (c j)
          rw [Equiv.sum_comp a (fun i => S (i,c j))]
          exact congrArg (fun v : Pair n ℝ => v.2 (c j)) hb
    funext ⟨i,j⟩
    simp [← h]

open Classical in
/-- The staircase triangulation with independently chosen orders. -/
def orderedStaircase (a c : Equiv.Perm (Fin n)) : Triangulation n where
  faces := univ.filter (OrderedFace a c)
  subface := by
    intro F G hf hg
    exact mem_filter.mpr ⟨mem_univ _,fun i j k l h g x y =>
      (mem_filter.mp hg).2 i j k l h g (hf x) (hf y)⟩
  partition := by
    intro m hm
    simpa only [mem_filter,mem_univ,true_and] using ordered_partition a c m hm

/-- The lattice row and column through b, with b itself omitted. -/
def arms (b : Box n) : Finset (Box n) :=
  univ.filter fun e => e ≠ b ∧ (e.1 = b.1 ∨ e.2 = b.2)

/-- A face through the chosen corner is the corner together with any
subset of its two arms. In this chart the link has no further constraints. -/
theorem corner_chart (b : Box n) : ∃ D : Triangulation n, ∀ G : Finset (Box n),
    b ∈ G → (G ∈ D.faces ↔ G.erase b ⊆ arms b) := by
  classical
  let p : Fin n := ⟨0,by have := b.1.isLt; omega⟩
  let q : Fin n := ⟨n-1,by have := b.1.isLt; omega⟩
  let a := Equiv.swap p b.1
  let c := Equiv.swap q b.2
  have ha : a p = b.1 := Equiv.swap_apply_left _ _
  have hc : c q = b.2 := Equiv.swap_apply_left _ _
  have hp (i : Fin n) : p ≤ i := Nat.zero_le _
  have hq (j : Fin n) : j ≤ q := by change j.val ≤ n-1; omega
  refine ⟨orderedStaircase a c,fun G hb => ?_⟩
  simp only [orderedStaircase,mem_filter,mem_univ,true_and]
  constructor
  · intro h e he
    obtain ⟨hne,he⟩ := mem_erase.mp he
    refine mem_filter.mpr ⟨mem_univ _,hne,?_⟩
    by_contra! h'
    have hi : p < a.symm e.1 := lt_of_le_of_ne (hp _) fun hh =>
      h'.1 (by rw [← ha,hh,Equiv.apply_symm_apply])
    have hj : c.symm e.2 < q := lt_of_le_of_ne (hq _) fun hh =>
      h'.2 (by rw [← hc,← hh,Equiv.apply_symm_apply])
    exact h p q _ _ hi hj (by simpa [ha,hc]) (by simpa)
  · intro h i j k l hik hlj hij hkl
    have hki : a k ≠ b.1 := fun he => (lt_of_le_of_lt (hp i) hik).ne
      (a.injective (ha.trans he.symm))
    have hlj' : c l ≠ b.2 := fun he => (lt_of_lt_of_le hlj (hq j)).ne
      (c.injective (he.trans hc.symm))
    have hne : (a k,c l) ≠ b := fun he => hki (congrArg Prod.fst he)
    exact ((mem_filter.mp (h (mem_erase.mpr ⟨hne,hkl⟩))).2.2).elim hki hlj'

end MacdonaldFlow.Hook
