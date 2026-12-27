import StanleyConj.HookRibbonConnectedLineLift
import Mathlib.Logic.Relation

/-!
# The singleton reduction for complementary partitions

Theorem S1, §2 of the unpublished `shelling.md` at `787214f`. A common
invariant predicate is a union of blocks for each partition. Requiring
all such predicates to be constant says the generated equivalence
relation is indiscrete. The singleton of the fixed partition is a leaf.
Removing it preserves this condition and the required sum of the block
counts.
-/

namespace SymFun.HookRibbon.Circle

open Finset Relation

variable {A B : Finset ℕ} {x y t : ℕ → ℕ} {k j : ℕ} {R : Finset ℕ → ℕ}

/-- Two namings of the same partition on A. -/
def Same (A : Finset ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ ⦃i j⦄, i ∈ A → j ∈ A → (x i = x j ↔ y i = y j)

/-- A predicate constant on the blocks of x. -/
def Invariant (A : Finset ℕ) (x : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ ⦃i j⦄, i ∈ A → j ∈ A → x i = x j → (P i ↔ P j)

/-- The two partitions generate the indiscrete relation. -/
def Joined (A : Finset ℕ) (t x : ℕ → ℕ) : Prop :=
  ∀ P, Invariant A t P → Invariant A x P → ∀ i ∈ A, ∀ j ∈ A, P i ↔ P j

/-- A member of the family complementary to t, including the count condition. -/
def Vertex (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) (t x : ℕ → ℕ) : Prop :=
  Family A k R x ∧ k + count t A = A.card + 1 ∧ Joined A t x

/-- A line step within the complementary family. A change of names represents
a stationary step on the underlying partitions. -/
def Step (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) (t x y : ℕ → ℕ) : Prop :=
  Vertex A k R t x ∧ Vertex A k R t y ∧ (Same A x y ∨ ∃ U, Line A U x y)

/-- Connectivity in Theorem S1, for a specified rank function and opposite
partition. An empty family satisfies the assertion. -/
def S1 (A : Finset ℕ) (k : ℕ) (R : Finset ℕ → ℕ) (t : ℕ → ℕ) : Prop :=
  ∀ ⦃x y⦄, Vertex A k R t x → Vertex A k R t y → ReflTransGen (Step A k R t) x y

/-- Reversing a change of names still gives a change of names. -/
theorem Same.symm (h : Same A x y) : Same A y x := fun _ _ hi hj => (h hi hj).symm

/-- Attaching to the same point in two namings gives equivalent partitions. -/
theorem Same.attach_same (h : Same A x y) (hj : j ∈ A) :
    Same (insert 0 A) (attach x j) (attach y j) := by
  intro a b ha hb
  have sub (z : ℕ) (hz : z ∈ insert 0 A) : (if z = 0 then j else z) ∈ A := by
    split
    · exact hj
    · next he => exact (mem_insert.mp hz).resolve_left he
  simpa only [apply_ite, attach] using h (sub _ ha) (sub _ hb)

/-- Equal partitions have identical block counts on each subset. -/
theorem Same.count_eq (h : Same A x y) (hb : B ⊆ A) : count x B = count y B := by
  have le (u v : ℕ → ℕ) (hs : Same A u v) : count u B ≤ count v B := by
    obtain ⟨T,ht,hn⟩ := exists_transversal u (Subset.refl B)
    have inj : Set.InjOn v ↑T := by
      intro a ha b he e
      exact ht.2.2 ha he ((hs (hb (ht.1 ha)) (hb (ht.1 he))).mpr e)
    rw [inter_eq_left.mpr ht.1, ← card_image_of_injOn inj] at hn
    exact hn.trans (card_le_card (image_mono v ht.1))
  exact le_antisymm (le x y h) (le y x h.symm)

/-- Relabelling the blocks preserves all family conditions. -/
theorem Family.rename (hx : Family A k R x) (h : Same A x y) : Family A k R y := by
  refine ⟨?_, (h.count_eq (Subset.refl A)).symm.trans hx.2.1,
    fun I hi => (h.count_eq hi).symm.le.trans (hx.2.2 I hi)⟩
  intro a b c d ha hb hc hd l m u e f
  exact (h ha hb).mp (hx.1 ha hb hc hd l m u ((h ha hc).mpr e) ((h hb hd).mpr f))

/-- The vertex test depends only on the partition represented. -/
theorem Vertex.rename (hx : Vertex A k R t x) (h : Same A x y) : Vertex A k R t y := by
  refine ⟨hx.1.rename h,hx.2.1,fun P ht hy => hx.2.2 P ht ?_⟩
  exact fun _ _ hi hj he => hy hi hj ((h hi hj).mp he)

/-- When A is nonempty two joined partitions cannot share singleton 0. -/
theorem Joined.nonleaf (h : Joined (insert 0 A) t x) (ha : 0 ∉ A) (hne : A.Nonempty)
    (ht : t 0 ∉ A.image t) : x 0 ∈ A.image x := by
  by_contra hx
  have inv (z : ℕ → ℕ) (hz : z 0 ∉ A.image z) :
      Invariant (insert 0 A) z (fun i => i = 0) := by
    intro i j hi hj e
    constructor
    · rintro rfl
      exact (mem_insert.mp hj).resolve_right fun he => hz (mem_image.mpr ⟨_,he,e.symm⟩)
    · rintro rfl
      exact (mem_insert.mp hi).resolve_right fun he => hz (mem_image.mpr ⟨_,he,e⟩)
  obtain ⟨i,hi⟩ := hne
  have eq := (h _ (inv t ht) (inv x hx) 0 (mem_insert_self _ _) i (mem_insert_of_mem hi)).mp rfl
  exact ha (eq ▸ hi)

/-- Removing singleton 0 of t from a joined pair leaves the rest joined.
Extend any invariant predicate by its value at a neighbour in the x-block. -/
theorem Joined.delete (h : Joined (insert 0 A) t x) (ha : 0 ∉ A)
    (ht : t 0 ∉ A.image t) (hx : x 0 ∈ A.image x) : Joined A t x := by
  obtain ⟨s,hs,es⟩ := mem_image.mp hx
  intro P pt px i hi j hj
  let Q := fun u => if u = 0 then P s else P u
  have old (u : ℕ) (hu : u ∈ A) : Q u = P u := by
    simp [Q,show u ≠ 0 from fun e => ha (e ▸ hu)]
  have qt : Invariant (insert 0 A) t Q := by
    intro a b h₁ h₂ e
    rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
    · exact Iff.rfl
    · exact (ht (mem_image.mpr ⟨_,h₂',e.symm⟩)).elim
    · exact (ht (mem_image.mpr ⟨_,h₁',e⟩)).elim
    · rw [old a h₁',old b h₂']
      exact pt h₁' h₂' e
  have qx : Invariant (insert 0 A) x Q := by
    intro a b h₁ h₂ e
    have q0 : Q 0 = P s := by simp [Q]
    rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
    · exact Iff.rfl
    · rw [q0,old b h₂']
      exact px hs h₂' (es.trans e)
    · rw [q0,old a h₁']
      exact px h₁' hs (e.trans es.symm)
    · rw [old a h₁',old b h₂']
      exact px h₁' h₂' e
  rw [← old i hi, ← old j hj]
  exact h _ qt qx i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)

/-- A complementary partition restricts to one for the smaller circle when
0 is a singleton on the fixed side. -/
theorem Vertex.delete (h : Vertex (insert 0 A) k R t x) (ha : 0 ∉ A) (hne : A.Nonempty)
    (ht : t 0 ∉ A.image t) : Vertex A k R t x := by
  have hx := h.2.2.nonleaf ha hne ht
  refine ⟨h.1.delete hx,?_,h.2.2.delete ha ht hx⟩
  have e := h.2.1
  rw [count,image_insert,card_insert_of_notMem ht,card_insert_of_notMem ha] at e
  unfold count
  omega

/-- Any lift in the family obtained by attaching 0 to an old block is
complementary to t when t has singleton 0. -/
theorem Vertex.attach_vertex (h : Vertex A k R t x) (ha : 0 ∉ A) (ht : t 0 ∉ A.image t)
    (hj : j ∈ A) (hf : Family (insert 0 A) k R (attach x j)) :
    Vertex (insert 0 A) k R t (attach x j) := by
  refine ⟨hf,?_,?_⟩
  · have e := h.2.1
    rw [count,image_insert,card_insert_of_notMem ht,card_insert_of_notMem ha]
    unfold count at e
    omega
  intro P pt px a h₁ b h₂
  have sub := subset_insert 0 A
  have old : ∀ i ∈ A, ∀ s ∈ A, P i ↔ P s := by
    apply h.2.2 P (fun _ _ hi hs => pt (sub hi) (sub hs))
    intro i s hi hs e
    exact px (sub hi) (sub hs) (by rw [attach_old ha hi,attach_old ha hs,e])
  have e : P 0 ↔ P j :=
    px (mem_insert_self _ _) (sub hj) (by rw [attach_zero,attach_old ha hj])
  rcases mem_insert.mp h₁ with rfl | u <;> rcases mem_insert.mp h₂ with rfl | v
  · exact Iff.rfl
  · exact e.trans (old _ hj _ v)
  · exact (old _ u _ hj).trans e.symm
  · exact old _ u _ v

end SymFun.HookRibbon.Circle
