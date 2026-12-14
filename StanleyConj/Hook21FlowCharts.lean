import StanleyConj.Hook21FlowStaircase

/-!
# Staircase charts for lattice walls

The boxes of the n × n lattice square are the pairs (i, j) of a sink i and a
source j (`Box`). For permutations a and c of the indices, a set S of boxes
satisfies the staircase condition in the orders a, c if S contains no two
boxes (a i, c j) and (a k, c l) with i < k and l < j. These sets are the
faces of a triangulation of Mickler's cone ∇ₙ, in the sense of
`Hook21FlowTriangulation`, obtained from the staircase triangulation
(`staircase`) by permuting rows and columns.

For a prescribed box b we choose the orders so that b is in the row of index
zero and the column of index n − 1. A face through b then consists of b and
an arbitrary set of other boxes of its lattice row and column. These boxes
form the window W_b ∖ {b} of Mickler's double star W_b at b (`def:triwall`),
and the Lean name of the window is `arms b`. `Hook21FlowWall` uses this chart
to prove Mickler's wall factorization. The construction of the chart is ours.
All indices refer to the lattice square, not to a physical diagram.

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via
congruences*, unpublished manuscript `hidden_structure_2/wall_factorization.tex`,
version of 5 September 2026 (Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`,
commit `340f07f6`), `eq:cone` and `def:triwall`.
-/

noncomputable section
open Finset

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- The staircase condition in the row order a and the column order c: S contains
no two boxes (a i, c j) and (a k, c l) with i < k and l < j. -/
def OrderedFace (a c : Equiv.Perm (Fin n)) (S : Finset (Box n)) : Prop :=
  ∀ i j k l : Fin n, i < k → l < j → (a i,c j) ∈ S → (a k,c l) ∉ S

/-- For any row and column orders a, c and any m in the real cone ∇ₙ, there is a
unique nonnegative table T whose row and column sums are m and whose support
satisfies the staircase condition in the orders a, c. The proof permutes the
entries of m, applies the partition property of the staircase triangulation and
permutes back. Permuting the indices preserves every row and column sum. -/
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
/-- The triangulation of ∇ₙ whose faces are the sets of boxes that satisfy the
staircase condition in the orders a, c. -/
def orderedStaircase (a c : Equiv.Perm (Fin n)) : Triangulation n where
  faces := univ.filter (OrderedFace a c)
  subface := by
    intro F G hf hg
    exact mem_filter.mpr ⟨mem_univ _,fun i j k l h g x y =>
      (mem_filter.mp hg).2 i j k l h g (hf x) (hf y)⟩
  partition := by
    intro m hm
    simpa only [mem_filter,mem_univ,true_and] using ordered_partition a c m hm

/-- The window at b: the boxes of the lattice row and column of b other than b.
Together with b they form Mickler's double star W_b (`def:triwall`). -/
def arms (b : Box n) : Finset (Box n) :=
  univ.filter fun e => e ≠ b ∧ (e.1 = b.1 ∨ e.2 = b.2)

/-- For every lattice box b there is a triangulation D of ∇ₙ in which a set G of
boxes containing b is a face exactly when G ∖ {b} lies in the window at b. The
triangulation is the staircase triangulation in orders that put b in the row of
index zero and the column of index n − 1. In these orders no box outside the row
and column of b shares a face with b. -/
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
