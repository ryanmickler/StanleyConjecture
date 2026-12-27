import StanleyConj.HookRibbonSmallTestLegal

/-!
# Soundness of the rooted check on the active disk

The return permutation of §6, Theorem 7, of *Integral mixed differences
for every hook by a shelling of the circular complex* (unpublished
`mixed_hook_tours.md` at `6a9e64d`) is indexed by Y rank. The abstract
test instead indexes the same return by the original X name. The orbit
starts with the X name reached at the fixed cut in both conventions.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Small

open Finset Equiv

variable {n h root : ℕ} {r g w X Y : ℕ → ℕ} {q t : Pattern}

/-- A legal pair of switches followed by the given bijection acts by a
bijection on the circle. Its inverse undoes the switches in reverse order. -/
theorem tour_bij (l : q.Legal (range n) X Y) (hr : Set.BijOn r ↑(range n) ↑(range n)) :
    Set.BijOn (r ∘ q.act) ↑(range n) ↑(range n) := by
  apply hr.comp
  refine ⟨fun _ hi => l.right.flip_mem (l.left.flip_mem hi),
    (q.second.flip.injective.comp q.first.flip.injective).injOn,?_⟩
  intro i hi
  refine ⟨q.first.flip (q.second.flip i),l.left.flip_mem (l.right.flip_mem hi),?_⟩
  simp [Pattern.act,Letter.flip]

/-- All winning patterns pass the unrooted orbit filter and both signs
for the actual cut. The tabulated return need only agree on the circle. -/
theorem passes (l : q.Legal (range n) X Y) (wq : q.Wins (range n) r root)
    (hr : Set.BijOn r ↑(range n) ↑(range n)) (cut : root ∈ range n)
    (eq : ∀ i ∈ range n, g i = r i) :
    complete n g (code q) = true ∧ wins n g root (code q) = true := by
  have bij := tour_bij l hr
  have same (i : ℕ) (hi : i ∈ range n) : (g ∘ q.act) i = (r ∘ q.act) i :=
    eq _ (l.right.flip_mem (l.left.flip_mem hi))
  have orbit : q.visits (range n) r root = walk (r ∘ q.act) root n := by
    rw [Pattern.visits,itinerary,card_range,walk_eq]
  rw [Pattern.Wins,orbit] at wq
  constructor
  · have pos := mem_range.mpr (Nat.zero_lt_of_lt (mem_range.mp cut))
    have no := no_early_return bij cut wq.1
    simp only [complete,act_code,same 0 pos,walk_congr bij.1 same (bij.1 pos)]
    cases e : (walk (r ∘ q.act) ((r ∘ q.act) 0) (n-1)).contains 0
    · rfl
    exact (no (List.contains_iff_mem.mp e)).elim
  simp only [wins,act_code,walk_congr bij.1 same cut,Bool.and_eq_true]
  have second := wq.2.2
  rw [← flip_names] at second
  exact ⟨decide_eq_true wq.2.1,decide_eq_true second⟩

/-- Overlap in the checked list supplies a common ordered comparison in
the original naming. -/
theorem overlap_of_mem {qs : List (Pair × Pair)} (ok : overlap qs = true)
    (a : code q ∈ qs) (b : code t ∈ qs) : (q.names ∩ t.names).Nonempty := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok _ a) _ b
  simp only [code,Bool.or_eq_true,beq_iff_eq] at e
  rcases e with ((e|e)|e)|e
  · exact ⟨q.first.names,by simp [Pattern.names,e]⟩
  · exact ⟨q.first.names,by simp [Pattern.names,e]⟩
  · exact ⟨q.second.names,by simp [Pattern.names,e]⟩
  · exact ⟨q.second.names,by simp [Pattern.names,e]⟩

/-- At each of the three stages of the check, an immediate overlap
certificate suffices. Otherwise both winners reach the next stage. -/
theorem diagram_overlap {W S : List ℕ} (d : diagram n h W = true)
    (ext : S ∈ returns n h)
    (hr : Set.BijOn r ↑(range n) ↑(range n)) (cut : root ∈ range n)
    (eq : ∀ i ∈ range n, (read S ∘ read W) i = r i)
    (cross : ∀ i ∈ range n, ∃ j ∈ range n,
      ¬ uncrossed (pos h i) ((pos (1-h) ∘ read W) i)
        (pos h j) ((pos (1-h) ∘ read W) j)) :
    Pattern.Overlap (range n) (pos h) (pos (1-h) ∘ read W) r root := by
  have live : ((List.range n).all fun i => (List.range n).any
      (crosses (pos h) (pos (1-h) ∘ read W) i)) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨j,hj,e⟩ := cross i (mem_names.mp hi)
    exact List.any_eq_true.mpr ⟨j,mem_names.mpr hj,crosses_iff.mpr e⟩
  intro q t l m u v
  have a := mem_options l
  have b := mem_options m
  obtain ⟨ac,aw⟩ := passes l u hr cut eq
  obtain ⟨bc,bw⟩ := passes m v hr cut eq
  simp only [diagram,live,Bool.not_true,Bool.false_or,Bool.or_eq_true] at d
  rcases d with done | nextTest
  · exact overlap_of_mem done a b
  have e := List.all_eq_true.mp nextTest _ ext
  have a' := List.mem_filter.mpr ⟨a,ac⟩
  have b' := List.mem_filter.mpr ⟨b,bc⟩
  rcases Bool.or_eq_true_iff.mp e with done | last
  · exact overlap_of_mem done a' b'
  exact overlap_of_mem (List.all_eq_true.mp last root (mem_names.mpr cut))
    (List.mem_filter.mpr ⟨a',aw⟩) (List.mem_filter.mpr ⟨b',bw⟩)

/-- The formula for Y of rank j in the two colour conventions agrees
when h is 0 or 1. -/
theorem y_position (flag : h ≤ 1) (w : ℕ → ℕ) (i : ℕ) :
    pos (1-h) (w i) = smallY h w i := by
  unfold pos smallY
  omega

/-- Reindex the exterior return by Y rank. Its permutation s has
s(w(i)) = r(i), and exterior planarity puts it in the tested list. -/
theorem exterior (flag : h ≤ 1) (hw : Set.BijOn w ↑(range n) ↑(range n))
    (hr : Set.BijOn r ↑(range n) ↑(range n))
    (pl : ∀ i ∈ range n, ∀ j ∈ range n, uncrossed (smallX h (r i)) (smallY h w i)
      (smallX h (r j)) (smallY h w j)) :
    ∃ S ∈ returns n h, ∀ i ∈ range n, read S (w i) = r i := by
  have inv := hw.invOn_invFunOn
  obtain ⟨S,mem,eq⟩ := tabulate (hr.comp (hw.symm inv.symm))
  have out (i : ℕ) (hi : i ∈ range n) : read S (w i) = r i := by
    rw [eq _ (hw.1 hi),Function.comp_apply,inv.1 hi]
  refine ⟨S,List.mem_filter.mpr ⟨mem,planar_of_uncrossed ?_⟩,out⟩
  intro a ha b hb _
  obtain ⟨i,hi,rfl⟩ := hw.2.2 ha
  obtain ⟨j,hj,rfl⟩ := hw.2.2 hb
  simp only [Function.comp_apply,out i hi,out j hj,y_position flag]
  exact pl i hi j hj

/-- Soundness for a fixed size and colour order. Off-circle values of w
and r are arbitrary. The identity renaming transports the endpoint tests
without changing the name at the cut. -/
theorem sound (flag : h ≤ 1) (ok : check n h = true)
    (hw : Set.BijOn w ↑(range n) ↑(range n)) (hr : Set.BijOn r ↑(range n) ↑(range n))
    (cross : ∀ i ∈ range n, ∃ j ∈ range n, ¬ uncrossed (smallX h i) (smallY h w i)
      (smallX h j) (smallY h w j))
    (pl : ∀ i ∈ range n, ∀ j ∈ range n, uncrossed (smallX h (r i)) (smallY h w i)
      (smallX h (r j)) (smallY h w j)) (cut : root ∈ range n) :
    Pattern.Overlap (range n) (smallX h) (smallY h w) r root := by
  obtain ⟨W,mem,eq⟩ := tabulate hw
  obtain ⟨S,ext,ret⟩ := exterior flag hw hr pl
  have same (i : ℕ) (hi : i ∈ range n) :
      (pos (1-h) ∘ read W) i = smallY h w i := by
    rw [Function.comp_apply,eq i hi,y_position flag]
  have idx : Reindex (range n) (range n) (smallX h) (smallY h w)
      (pos h) (pos (1-h) ∘ read W) (1 : Perm ℕ) := by
    refine ⟨Set.bijOn_id _, fun _ _ _ _ => Iff.rfl, ?_, ?_, ?_⟩
    · intro i hi j hj
      rw [Perm.one_apply,Perm.one_apply,same i hi,same j hj]
    · intro i _ j hj
      rw [Perm.one_apply,Perm.one_apply,same j hj]
      rfl
    intro i hi j _
    rw [Perm.one_apply,Perm.one_apply,same i hi]
    rfl
  apply idx.overlap
  refine diagram_overlap (List.all_eq_true.mp ok _ mem) ext hr cut ?_ ?_
  · intro i hi
    rw [Function.comp_apply,eq i hi,ret i hi]
    rfl
  intro i hi
  obtain ⟨j,hj,bad⟩ := cross i hi
  refine ⟨j,hj,?_⟩
  rw [same i hi,same j hj]
  exact bad

end SymFun.HookRibbon.Circular.Tours.LargeLink.Small
