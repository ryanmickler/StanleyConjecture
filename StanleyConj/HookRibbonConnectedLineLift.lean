import StanleyConj.HookRibbonConnectedCommon

/-!
# Lifting a line through deletion

Lemma D2 in §2 of the unpublished `shelling.md` at `787214f`. A common
insertion outside U preserves the three arcs. At an endpoint of U it
duplicates the adjacent arc name in the cyclic order.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U : Finset ℕ} {x y : ℕ → ℕ} {i j k : ℕ} {R : Finset ℕ → ℕ}

/-- Adding 0 in the block of j preserves closedness when its membership
in V agrees with that of j in U. -/
theorem Closed.attach {V : Finset ℕ} (hc : Closed A U x) (ha : 0 ∉ A) (hj : j ∈ A)
    (hz : 0 ∈ V ↔ j ∈ U) (hv : ∀ i ∈ A, i ∈ V ↔ i ∈ U) :
    Closed (insert 0 A) V (Circle.attach x j) := by
  intro s t hs ht he
  rcases mem_insert.mp hs with rfl | h₁ <;> rcases mem_insert.mp ht with rfl | h₂
  · exact Iff.rfl
  · rw [attach_zero,attach_old ha h₂] at he
    exact hz.trans ((hc hj h₂ he).trans (hv _ h₂).symm)
  · rw [attach_old ha h₁,attach_zero] at he
    exact (hv _ h₁).trans ((hc h₁ hj he).trans hz.symm)
  · rw [attach_old ha h₁,attach_old ha h₂] at he
    exact (hv _ h₁).trans ((hc h₁ h₂ he).trans (hv _ h₂).symm)

/-- Common insertion either adds an outside point or enlarges the common
class containing j. In both cases there are still exactly three classes. -/
theorem Splits.attached (h : Splits A U x y) (ha : 0 ∉ A) (hj : j ∈ A) :
    Splits (insert 0 A) (if j ∈ U then insert 0 U else U) (attach x j) (attach y j) := by
  let V := if j ∈ U then insert 0 U else U
  have hu : 0 ∉ U := mt (@h.sub 0) ha
  have hz : 0 ∈ V ↔ j ∈ U := by by_cases e : j ∈ U <;> simp [V,e,hu]
  have hv (i : ℕ) (hi : i ∈ A) : i ∈ V ↔ i ∈ U := by
    have hn : i ≠ 0 := fun e => ha (e ▸ hi)
    by_cases e : j ∈ U <;> simp [V,e,hn]
  have sub : V ⊆ insert 0 A := by
    unfold V
    split
    · exact insert_subset_insert _ h.sub
    exact h.sub.trans (subset_insert _ _)
  have eq (i : ℕ) (hi : i ∈ insert 0 A) (hn : i ∉ V) : attach x j i = attach y j i := by
    rcases mem_insert.mp hi with rfl | he
    · exact h.eq _ hj (mt hz.mpr hn)
    rw [attach_old ha he, attach_old ha he]
    exact h.eq _ he (mt (hv _ he).mpr hn)
  refine ⟨⟨h.first.attach ha hj hz hv,h.second.attach ha hj hz hv,eq⟩,sub,?_,?_,?_⟩
  · split
    · next e => exact (count_attach hu e).trans h.two
    · rw [count,image_attach hu (Subset.refl U)]
      exact h.two
  · split
    · next e => exact (count_attach hu e).trans h.other
    · rw [count,image_attach hu (Subset.refl U)]
      exact h.other
  · have old : U.image (joint (attach x j) (attach y j)) = U.image (joint x y) := by
      apply image_congr
      intro z hz'
      simp only [joint,attach_old hu (show z ∈ U from hz')]
    split
    · next e =>
      rw [image_insert,old,show joint (attach x j) (attach y j) 0 = joint x y j from rfl,
        insert_eq_of_mem (mem_image_of_mem _ e)]
      exact h.three
    · rw [old,h.three]

/-- The alternation test rotates by one point. -/
theorem arcs_rotate {α : Type*} {a b c d : α}
    (h : (b = d → c = b ∨ a = b) ∧ (c = a → b = c ∨ d = c)) :
    (a = c → b = a ∨ d = a) ∧ (b = d → a = b ∨ c = b) := by
  constructor
  · rintro rfl
    exact h.2 rfl
  · exact fun e => (h.1 e).symm

/-- Repeating the first or last point's name at the new first point
preserves the cyclic arc condition. -/
theorem Arcs.insert_end {α : Type*} {f g : ℕ → α} (h : Arcs U f)
    (hj : EndPoint U j) (hz : g 0 = f j) (ho : ∀ i ∈ U, g i = f i) :
    Arcs (insert 0 U) g := by
  intro a b c d h₁ h₂ h₃ h₄ l m r
  have hb := (mem_insert.mp h₂).resolve_left (by omega)
  have hc := (mem_insert.mp h₃).resolve_left (by omega)
  have hd := (mem_insert.mp h₄).resolve_left (by omega)
  rw [ho _ hb,ho _ hc,ho _ hd]
  rcases mem_insert.mp h₁ with rfl | ha
  · rw [hz]
    rcases hj.2 with hmin | hmax
    · rcases (hmin b hb).eq_or_lt with e | e
      · subst j
        simp
      exact h hj.1 hb hc hd e m r
    · rcases (hmax d hd).eq_or_lt with e | e
      · subst j
        exact ⟨fun _ => .inr rfl, fun e => .inl e.symm⟩
      exact arcs_rotate (h hb hc hd hj.1 m r e)
  · rw [ho _ ha]
    exact h ha hb hc hd l m r

/-- Either insertion allowed in D2 gives a line on the enlarged set. -/
theorem Line.attached (h : Line A U x y) (ha : 0 ∉ A) (hj : j ∈ A)
    (he : j ∉ U ∨ EndPoint U j) :
    Line (insert 0 A) (if j ∈ U then insert 0 U else U) (attach x j) (attach y j) := by
  refine ⟨h.1.attached ha hj,?_⟩
  have eq (i : ℕ) (hi : i ∈ U) : joint (attach x j) (attach y j) i = joint x y i :=
    Prod.ext (attach_old ha (h.1.sub hi)) (attach_old ha (h.1.sub hi))
  split
  · next hm => exact h.2.insert_end (he.resolve_left (not_not.mpr hm)) rfl eq
  · intro a b c d a' b' c' d'
    rw [eq _ a',eq _ b',eq _ c',eq _ d']
    exact h.2 a' b' c' d'

/-- **Lemma D2.** Two members of the deletion family joined by a line
have lifts in the original family joined by a line. Both insertions use
the block of the same old point. This also specifies the enlarged moving
set, and the named partitions are unchanged away from 0. -/
theorem line_lift (hr : Positroid (insert 0 A) k R) (hp : 0 < R {0}) (ha : 0 ∉ A)
    (hx : Family A k R x) (hy : Family A k R y) (h : Line A U x y) :
    ∃ j ∈ A, Family (insert 0 A) k R (attach x j) ∧ Family (insert 0 A) k R (attach y j) ∧
      Line (insert 0 A) (if j ∈ U then insert 0 U else U) (attach x j) (attach y j) := by
  obtain ⟨j,he,vx,vy⟩ := h.1.liftChoice (hr.gaps hp A) hx.1 hy.1
    (hx.bounded hr.toRank) (hy.bounded hr.toRank)
  exact ⟨j,vx.1,vx.family hx hr ha,vy.family hy hr ha,h.attached ha vx.1 he⟩

end SymFun.HookRibbon.Circle
