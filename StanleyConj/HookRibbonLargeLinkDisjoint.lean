import StanleyConj.HookRibbonLargeLinkUsed

/-!
# Disjoint omissions force two changes of label

In §6, "Restricting to the interacting arcs", of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the
circular complex*, unpublished `mixed_hook_tours.md` at `6a9e64d`,
two disjoint transpositions have a unique factorization up to order.
Here we only need to compare two completions with one common site.
Disjointness means that undoing that site leaves both compared
names unchanged at every time.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Equiv Finset

variable {p a b : ℕ} {s : Bool} {T : Finset (Site p)} {x y z : Site p}
  {X : Finset (Finset (Site p))}

/-- Each of the compared inputs belongs to the pair at that time. -/
theorem entry_mem (T : Finset (Site p)) (y : Site p) (c : Bool) : entry T y c ∈ pairAt T y := by
  cases c <;> simp [pairAt]

/-- When a completed comparison uses a name outside an earlier or
later switch, that name is the original one. -/
theorem entry_outside (nx : x ∉ T) (same : side x = side y) (c : Bool)
    (miss : entry (insert x T) y c ∉ pairAt T x) :
    entry (insert x T) y c = entry T y c := by
  apply (pos T (side y) (time (localSite y))).injective
  rw [← insert_away nx same miss,pos_entry,pos_entry]

/-- A disjoint switch leaves both original input names unchanged. -/
theorem entry_disjoint (nx : x ∉ T) (same : side x = side y)
    (dis : Disjoint (pairAt T x) (pairAt T y)) (c : Bool) :
    entry (insert x T) y c = entry T y c := by
  have miss := disjoint_left.mp dis.symm (entry_mem T y c)
  apply (pos (insert x T) (side y) (time (localSite y))).injective
  rw [pos_entry,insert_away nx same miss,pos_entry]

/-- Two distinct used comparisons cannot give the very same ordered
pair of inputs. Repeated comparisons must be in different grids and
use different halves, forcing the opposite order. -/
theorem ShortGrid.entry_inj (H : ShortGrid X T s a b) (hx : x ∈ vertices X T)
    (hy : y ∈ vertices X T) (eq : ∀ c, entry T x c = entry T y c) : x = y := by
  have nx : x ∉ T := by obtain ⟨_,h⟩ := partner H.pure rfl hx; exact h.2.1
  have ny : y ∉ T := by obtain ⟨_,h⟩ := partner H.pure rfl hy; exact h.2.1
  by_contra ne
  have e : changeAt T x = changeAt T y := by rw [changeAt,changeAt,eq,eq]
  have diff := ((H.short.shortLine H.line).reduced x hx y hy ne e).1
  have f := (H.short.forced nx (H.line _ hx) rfl rfl).1
  have g := (H.short.forced ny (H.line _ hy) rfl rfl).1
  rw [pos_insert nx (H.line _ hx),pos_insert nx (H.line _ hx)] at f
  rw [pos_insert ny (H.line _ hy),pos_insert ny (H.line _ hy)] at g
  unfold renameAt changeAt at f g
  simp only [eq] at f
  split at f <;> split at g <;> simp only [Perm.one_apply,swap_apply_left,swap_apply_right] at f g <;>
    omega

/-- When the two original pairs are disjoint, replacing one omission
cannot preserve the label. Both sites are therefore changes. -/
theorem ShortGrid.disjoint_change (H : ShortGrid X T s a b) (j : Joins X T x y)
    (dis : Disjoint (pairAt T x) (pairAt T y)) : LabelChange X T s x := by
  obtain ⟨z,ne,k⟩ := j.alternative H.pure H.interior
  refine ⟨y,z,j,k,fun lab => ?_⟩
  let R := insert x T
  let F := insert y R
  let G := insert z R
  have nx := j.2.1
  have ny : y ∉ R := by simp [R,j.1.symm,j.2.2.1]
  have nz : z ∉ R := by simp [R,k.1.symm,k.2.2.1]
  have sx := H.line _ j.vertex
  have sy := H.line _ j.symm.vertex
  have sz := H.line _ k.symm.vertex
  have hf : lineSupport F s ∈ supports p a b := H.supp _ j.2.2.2
  have hg : lineSupport G s ∈ supports p a b := H.supp _ k.2.2.2
  have flip (c : Bool) : entry R y c = entry R z (!c) := by
    have h := opposite_entries_of_label_general
      (show lineSupport F (side y) ∈ supports p a b by rw [sy]; exact hf)
      (show lineSupport G (side z) ∈ supports p a b by rw [sz]; exact hg)
      (mem_insert_self _ _) (mem_insert_self _ _) ne (by rw [erase_insert ny,erase_insert nz])
      (sy.trans sz.symm) (by rw [sy,sz]; exact lab) c
    rwa [erase_insert ny] at h
  have left (c) : entry R y c = entry T y c := entry_disjoint nx (sx.trans sy.symm) dis c
  have right (c) : entry R z c = entry T y (!c) := by
    simpa only [Bool.not_not] using (flip (!c)).symm.trans (left (!c))
  have orig (c) : entry T z c = entry T y (!c) := by
    have miss : entry R z c ∉ pairAt T x := by
      rw [right]; exact disjoint_left.mp dis.symm (entry_mem _ _ _)
    exact (entry_outside nx (sx.trans sz.symm) c miss).symm.trans (right c)
  have swapEq : changeAt T y = changeAt T z := by
    simp only [changeAt,orig,Bool.not_true,Bool.not_false,swap_comm (entry T y true)]
  obtain ⟨cut,nontriv⟩ := (H.short.shortLine H.line).reduced y j.symm.vertex z k.symm.vertex ne swapEq
  have halves := topHalf_eq_of_label hf hg lab
  have moved : topHalf T s (entry T y false) ≠ topHalf T s (entry T y true) := by
    intro e
    apply nontriv
    funext i
    rw [Function.comp_apply,changeAt]
    rcases eq_or_ne i (entry T y false) with rfl|l
    · rw [swap_apply_left]; exact e.symm
    rcases eq_or_ne i (entry T y true) with rfl|r
    · rw [swap_apply_right]; exact e
    rw [swap_apply_of_ne_of_ne l r]
  have h := congrFun halves (entry T y false)
  have fix (c) (t) : pos R s t (entry T y c) = pos T s t (entry T y c) :=
    insert_away nx sx (disjoint_left.mp dis.symm (entry_mem _ _ _)) t
  change topHalf (insert y R) s _ = topHalf (insert z R) s _ at h
  unfold topHalf at h moved
  rw [pos_insert ny sy,pos_insert nz sz] at h
  simp only [renameAt,changeAt,left,right,Bool.not_true,Bool.not_false] at h
  split at h
  next hy =>
    split at h
    next hz => exact cut (iff_of_true hy hz)
    next =>
      simp only [Perm.one_apply,swap_apply_left,fix] at h
      exact moved h.symm
  next hy =>
    split at h
    next =>
      simp only [Perm.one_apply,swap_apply_right,fix] at h
      exact moved h
    next hz => exact cut (iff_of_false hy hz)

end SymFun.HookRibbon.Circular.Tours.LargeLink
