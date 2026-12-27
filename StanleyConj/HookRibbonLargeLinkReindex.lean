import StanleyConj.HookRibbonLargeLinkLegal
import Mathlib.Logic.Equiv.Fintype

/-!
# Relabelling ordered comparisons

In §6, "The local calculation on one disk", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished),
each colour is indexed from zero. Transport the pattern test along
any bijection preserving all the comparisons of positions.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Equiv

variable {V W : Finset ℕ} {X Y A B r : ℕ → ℕ} {e : Perm ℕ} {u : Letter} {q : Pattern}

/-- Rename both inputs, keeping the square of the omitted letter. -/
def Letter.rename (u : Letter) (e : Perm ℕ) : Letter := ⟨e u.lo,e u.hi,u.early⟩

/-- Rename a pair of letters without changing their time order. -/
def Pattern.rename (q : Pattern) (e : Perm ℕ) : Pattern := ⟨q.first.rename e,q.second.rename e⟩

/-- Conjugate a return map, including its values at unused indices. -/
def renamed (e : Perm ℕ) (r : ℕ → ℕ) := e ∘ r ∘ e.symm

/-- The transposition commutes with simultaneous renaming. -/
theorem Letter.rename_flip (u : Letter) (e : Perm ℕ) (i : ℕ) :
    (u.rename e).flip (e i) = e (u.flip i) := by
  simp only [rename,flip,swap_apply_def,apply_eq_iff_eq]
  split_ifs <;> rfl

/-- The permutation at the join also commutes with renaming. -/
theorem Letter.rename_cut (u : Letter) (e : Perm ℕ) (i : ℕ) :
    (u.rename e).cut (e i) = e (u.cut i) := by
  unfold cut
  rw [show (u.rename e).early = u.early from rfl]
  split
  · exact u.rename_flip e i
  · rfl

/-- Both endpoints are transported by the renaming. -/
theorem Letter.rename_pair (u : Letter) (e : Perm ℕ) : (u.rename e).pair = u.pair.image e := by
  simp [pair,rename]

/-- The bijection of names and all comparisons of positions on the
two colours. -/
structure Reindex (V W : Finset ℕ) (X Y A B : ℕ → ℕ) (e : Perm ℕ) : Prop where
  bij : Set.BijOn e ↑V ↑W
  xx : ∀ i ∈ V, ∀ j ∈ V, X i < X j ↔ A (e i) < A (e j)
  yy : ∀ i ∈ V, ∀ j ∈ V, Y i < Y j ↔ B (e i) < B (e j)
  xy : ∀ i ∈ V, ∀ j ∈ V, X i < Y j ↔ A (e i) < B (e j)
  yx : ∀ i ∈ V, ∀ j ∈ V, Y i < X j ↔ B (e i) < A (e j)

namespace Reindex

variable (H : Reindex V W X Y A B e)
include H

/-- Planarity is unchanged for any two input-output pairs. -/
theorem uncross {i j k l : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hk : k ∈ V) (hl : l ∈ V) :
    uncrossed (X i) (Y j) (X k) (Y l) ↔ uncrossed (A (e i)) (B (e j)) (A (e k)) (B (e l)) := by
  unfold uncrossed insideArc
  rw [H.xx _ hi _ hk,H.xy _ hk _ hj,H.yx _ hj _ hk,H.xx _ hk _ hi,
    H.xy _ hi _ hl,H.yy _ hl _ hj,H.yy _ hj _ hl,H.yx _ hl _ hi]

/-- The original square and order tests are invariant under the
change of names. -/
theorem allowed (h : u.Allowed V X Y) : (u.rename e).Allowed W A B := by
  have x := H.xy _ h.left _ h.left
  have y := H.xy _ h.right _ h.right
  refine ⟨H.bij.1 h.left,H.bij.1 h.right,e.injective.ne h.ne,?_,?_,?_,?_⟩
  · exact fun m => (H.xx _ h.left _ h.right).mp (h.first
      (m.imp_right fun z => x.trans (z.trans y.symm)))
  · exact fun m => (H.yy _ h.left _ h.right).mp (h.last
      (m.imp_right fun z => x.trans (z.trans y.symm)))
  · exact fun m k => x.mp (h.before m (y.mpr k))
  · exact fun m k => y.mp (h.after m (x.mpr k))

/-- The at-most-three test transports by taking the image of the
covering set. -/
theorem few (a : u.Allowed V X Y) (f : u.Few V X Y) : (u.rename e).Few W A B := by
  obtain ⟨C,hc,cover⟩ := f
  refine ⟨C.image e,card_image_le.trans hc,?_⟩
  intro i mi j mj
  obtain ⟨i,hi,rfl⟩ := H.bij.2.2 mi
  obtain ⟨j,hj,rfl⟩ := H.bij.2.2 mj
  rw [u.rename_flip,u.rename_flip,← H.uncross hi (a.flip_mem hi) hj (a.flip_mem hj)]
  exact fun n m => mem_image_of_mem e (cover i hi j hj (fun eq => n (congrArg e eq)) m)


/-- All necessary endpoint tests hold after the renaming. -/
theorem legal (l : q.Legal V X Y) : (q.rename e).Legal W A B := by
  refine ⟨H.allowed l.left,H.allowed l.right,l.time,?_,?_,?_,?_⟩
  · simp only [Pattern.rename,Letter.rename_pair]
    intro eq
    exact l.different (image_injective e.injective eq)
  · intro i mi
    obtain ⟨i,hi,rfl⟩ := H.bij.2.2 mi
    have m := l.right.cut_mem (l.left.cut_mem hi)
    have a := l.right.flip_mem (l.left.flip_mem hi)
    simp only [Pattern.middle,Pattern.rename,Pattern.act,Letter.rename_cut,Letter.rename_flip,
      ← H.xy _ m _ m,← H.xy _ hi _ a]
    exact l.blocks i hi
  · intro i mi j mj ne
    obtain ⟨i,hi,rfl⟩ := H.bij.2.2 mi
    obtain ⟨j,hj,rfl⟩ := H.bij.2.2 mj
    simp only [Pattern.act,Pattern.rename,Letter.rename_flip]
    exact (H.uncross hi (l.right.flip_mem (l.left.flip_mem hi)) hj
      (l.right.flip_mem (l.left.flip_mem hj))).mp (l.planar _ hi _ hj (fun m => ne (congrArg e m)))
  · simp only [Pattern.rename,Letter.rename_pair]
    intro dis
    have h := l.disjoint (disjoint_left.mpr fun _ a b =>
      disjoint_left.mp dis (mem_image_of_mem e a) (mem_image_of_mem e b))
    exact ⟨H.few l.left h.1,H.few l.right h.2⟩

end Reindex

/-- A bijection preserves first-visit positions in any list of names. -/
theorem idxOf_rename (e : Perm ℕ) (i : ℕ) (L : List ℕ) :
    (L.map e).idxOf (e i) = L.idxOf i := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    by_cases h : z = i
    · subst z; simp
    simp [h,ih]

/-- The orbit after renaming is obtained by mapping each visit.
Conjugation is used on the full type, avoiding any restriction on
the root in this comparison. -/
theorem Pattern.rename_visits (q : Pattern) (e : Perm ℕ) (root : ℕ)
    (card : W.card = V.card) :
    (q.rename e).visits W (renamed e r) (e root) = (q.visits V r root).map e := by
  have eq : Function.Semiconj e (r ∘ q.act) (renamed e r ∘ (q.rename e).act) := by
    intro i
    simp [Function.comp_apply,Pattern.act,Pattern.rename,Letter.rename_flip,renamed]
  simp only [Pattern.visits,itinerary,card,List.map_map]
  congr 1
  funext i
  exact (eq.iterate_right i root).symm

namespace Reindex

variable (H : Reindex V W X Y A B e)
include H

/-- Both signs and the condition that all inputs are visited are
preserved in the smaller numbering. -/
theorem wins {root : ℕ} (w : q.Wins V r root) :
    (q.rename e).Wins W (renamed e r) (e root) := by
  have card : W.card = V.card := by
    exact (card_nbij e H.bij.1 H.bij.2.1 H.bij.2.2).symm
  rw [Pattern.Wins,q.rename_visits e root card]
  refine ⟨?_,?_,?_⟩
  · intro i mi
    obtain ⟨i,hi,rfl⟩ := H.bij.2.2 mi
    exact List.mem_map.mpr ⟨i,w.1 _ hi,rfl⟩
  · simpa only [Pattern.rename,Letter.rename,idxOf_rename] using w.2.1
  · rw [show (q.rename e).first.flip (q.rename e).second.lo =
          e (q.first.flip q.second.lo) from q.first.rename_flip e _,
        show (q.rename e).first.flip (q.rename e).second.hi =
          e (q.first.flip q.second.hi) from q.first.rename_flip e _,idxOf_rename,idxOf_rename]
    exact w.2.2

/-- Overlap of winning patterns on the compressed numbering implies
overlap on the actual active names. -/
theorem overlap {root : ℕ} (test : Pattern.Overlap W A B (renamed e r) (e root)) :
    Pattern.Overlap V X Y r root := by
  intro q t l m w v
  obtain ⟨z,hz⟩ := test _ _ (H.legal l) (H.legal m) (H.wins w) (H.wins v)
  refine ⟨(e.symm z.1,e.symm z.2),?_⟩
  have key (p : Pattern) (h : z ∈ (p.rename e).names) : (e.symm z.1,e.symm z.2) ∈ p.names := by
    simp only [Pattern.names,Pattern.rename,Letter.names,Letter.rename,mem_insert,mem_singleton] at *
    rcases h with rfl|rfl <;> simp
  exact mem_inter.mpr ⟨key q (mem_inter.mp hz).1,key t (mem_inter.mp hz).2⟩

end Reindex

end SymFun.HookRibbon.Circular.Tours.LargeLink
