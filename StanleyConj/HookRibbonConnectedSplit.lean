import StanleyConj.HookRibbonConnectedSharedCut

/-!
# Splitting the identified block

Our direct no-singleton argument for Theorem S1 in §2 of the unpublished
`shelling.md` at `787214f`. A cut gives the root block two names, one
old and one fresh. Two points remain together exactly when they were
together before and, if in the root, on the same side of the cut.
-/

namespace SymFun.HookRibbon.Circle

open Finset
open scoped Classical

variable {A I : Finset ℕ} {x y p : ℕ → ℕ} {i j z n c : ℕ} {s : Bool}

/-- A name unused on the ground set. -/
def Fresh (A : Finset ℕ) (x : ℕ → ℕ) (n : ℕ) := ∀ i ∈ A, x i ≠ n

/-- Two partitions on a finite ground set have a common unused name. -/
theorem exists_fresh (A : Finset ℕ) (x y : ℕ → ℕ) : ∃ n, Fresh A x n ∧ Fresh A y n := by
  let n := (A.image x ∪ A.image y).sup id + 1
  have bound (i : ℕ) (h : i ∈ A.image x ∪ A.image y) : i ≠ n :=
    (Nat.lt_succ_of_le (show i ≤ (A.image x ∪ A.image y).sup id from le_sup (f := id) h)).ne
  exact ⟨n,fun _ h => bound _ (mem_union_left _ (mem_image_of_mem _ h)),
    fun _ h => bound _ (mem_union_right _ (mem_image_of_mem _ h))⟩

/-- Give the stationary side of the block of 0 the name n. -/
noncomputable def paint (x : ℕ → ℕ) (c : ℕ) (s : Bool) (n i : ℕ) :=
  if x i = x 0 ∧ Side s c i then n else x i

/-- Splitting the root at c, expressed independently of block names. -/
def Split (A : Finset ℕ) (p : ℕ → ℕ) (c : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ A → j ∈ A →
    (x i = x j ↔ p i = p j ∧ (p i = p 0 → (i ≤ c ↔ j ≤ c)))

/-- A fresh name realizes the prescribed splitting relation. -/
theorem paint_split (hn : Fresh A p n) (c : ℕ) (s : Bool) :
    Split A p c (paint p c s n) := by
  intro i j hi hj
  have := hn _ hi
  have := hn _ hj
  unfold paint
  cases s <;> simp only [Side,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> grind

/-- Any two realizations of the same cut name the same partition. -/
theorem Split.same (hx : Split A p c x) (hy : Split A p c y) : Same A x y :=
  fun _ _ hi hj => (hx hi hj).trans (hy hi hj).symm

/-- Equivalent collapsed partitions have the same splittings. -/
theorem Split.rename {q : ℕ → ℕ} (h : Split A p c x) (hz : 0 ∈ A) (e : Same A p q) :
    Split A q c x := by
  intro i j hi hj
  rw [h hi hj,e hi hj,e hi hz]

/-- A split block remains noncrossing, since each side is convex in its order. -/
theorem Split.nc (h : Split A p c x) (hp : NC A p) : NC A x := by
  intro a b u v ha hb hu hv l m r e f
  obtain ⟨eq,cut⟩ := (h ha hu).mp e
  refine (h ha hb).mpr ⟨hp ha hb hu hv l m r eq ((h hb hv).mp f).1,?_⟩
  intro h₀
  have := cut h₀
  omega

/-- A pair on opposite sides of the cut in the root block of I. -/
def Straddles (I : Finset ℕ) (p : ℕ → ℕ) (c : ℕ) :=
  ∃ i ∈ I, p i = p 0 ∧ ∃ j ∈ I, p j = p 0 ∧ i ≤ c ∧ c < j

/-- Without a pair on opposite sides the partition on I is unchanged. -/
theorem Split.unchanged (h : Split A p c x) (hi : I ⊆ A) (hn : ¬ Straddles I p c) :
    Same I x p := by
  intro a b ha hb
  rw [h (hi ha) (hi hb)]
  refine ⟨And.left,fun e => ⟨e,fun f => ?_⟩⟩
  constructor
  · exact fun u => le_of_not_gt fun v => hn ⟨a,ha,f,b,hb,e.symm.trans f,u,v⟩
  · exact fun u => le_of_not_gt fun v => hn ⟨b,hb,e.symm.trans f,a,ha,f,u,v⟩

/-- If the root is split on I, the number of blocks meeting I increases
by exactly one. -/
theorem Split.increment (h : Split A p c x) (hi : I ⊆ A) (hs : Straddles I p c) :
    count x I = count p I + 1 := by
  obtain ⟨a,ha,ea,b,hb,eb,l,r⟩ := hs
  obtain ⟨m,hm,_⟩ := exists_fresh A p p
  rw [(h.same (paint_split hm c false)).count_eq hi]
  have left : paint p c false m a = p 0 := by simp [paint,ea,Side,not_lt.mpr l]
  have right : paint p c false m b = m := by simp [paint,eb,Side,r]
  have e : I.image (paint p c false m) = insert m (I.image p) := by
    ext v
    constructor
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      unfold paint
      split
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem _ hu)
    · intro hv
      rcases mem_insert.mp hv with rfl | hv'
      · exact mem_image.mpr ⟨b,hb,right⟩
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv'
      by_cases he : p u = p 0
      · exact mem_image.mpr ⟨a,ha,left.trans he.symm⟩
      exact mem_image.mpr ⟨u,hu,by simp [paint,he]⟩
  have out : m ∉ I.image p := by
    intro hh
    obtain ⟨u,hu,he⟩ := mem_image.mp hh
    exact hm u (hi hu) he
  rw [count,e,card_insert_of_notMem out,count]

/-- The split at an admissible cut satisfies all old interval bounds.
A wrapping interval containing both endpoints has a reserved extra unit. -/
theorem Split.family {R : Finset ℕ → ℕ} {k : ℕ} (h : Split (insert z A) p c x)
    (endpts : Ends A z) (hr : Positroid (insert z A) (k+1) R)
    (hp : Ready (insert z A) z R p) (hk : count p (insert z A) = k)
    (hc : c < z) (ok : Permitted (insert z A) R p c) :
    Family (insert z A) (k+1) R x := by
  have st : Straddles (insert z A) p c :=
    ⟨0,hp.first,rfl,z,hp.last,hp.eq,Nat.zero_le _,hc⟩
  apply (family_iff_intervals hr.unit hr.test).mpr
  refine ⟨h.nc hp.nc,by rw [h.increment (Subset.refl _) st,hk],?_⟩
  intro I hi
  by_cases e : Straddles I p c
  · rw [h.increment hi.1 e]
    apply lt_of_le_of_ne (hp.bound I hi.1)
    intro eq
    by_cases hh : 0 ∈ I ∧ z ∈ I
    · exact (hp.strict I hi.1 hh.1 hh.2).ne eq
    obtain ⟨u,hu,eu,v,hv,ev,l,r⟩ := e
    exact ok I ⟨hi.linear endpts (not_and_or.mp hh),eq⟩ u hu eu v hv ev l r
  rw [(h.unchanged hi.1 e).count_eq (Subset.refl I)]
  exact hp.bound I hi.1

/-- Every split that belongs to the old family uses an admissible cut. -/
theorem Split.permitted {k : ℕ} {R : Finset ℕ → ℕ} (h : Split A p c x)
    (hx : Family A k R x) : Permitted A R p c := by
  intro I ht a ha ea b hb eb l r
  have e := h.increment ht.1.1 ⟨a,ha,ea,b,hb,eb,l,r⟩
  have := hx.2.2 I ht.1.1
  have := ht.2
  omega

end SymFun.HookRibbon.Circle
