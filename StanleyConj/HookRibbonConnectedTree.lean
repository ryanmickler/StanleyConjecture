import StanleyConj.HookRibbonConnectedSplittings

/-!
# Contracting an adjacent pair in the graph of two partitions

The circle model, §2 of the unpublished `shelling.md` at `787214f`,
Theorem B, Case 2, and Theorem S1. A connected incidence graph has at
most one more vertex than edges. Thus a complementary partition
separates any two points of one opposite block. For adjacent points we
contract that pair by merging the two blocks and dropping one point.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A B I : Finset ℕ} {p q t x : ℕ → ℕ} {z c k : ℕ} {R : Finset ℕ → ℕ}

/-- If adding a point introduces no new block of x, the sum of the two
block counts rises by at most one. -/
theorem count_insert_bound {i : ℕ} (hi : i ∉ B) (he : x i ∈ B.image x)
    (h : count x B + count t B ≤ B.card + 1) :
    count x (insert i B) + count t (insert i B) ≤ (insert i B).card + 1 := by
  unfold count at *
  rw [image_insert,image_insert,insert_eq_of_mem he,card_insert_of_notMem hi]
  have := card_insert_le (t i) (B.image t)
  omega

/-- The connected incidence graph on the blocks has at most one more
vertex than edges. Grow a maximal subset with this bound. -/
theorem Joined.card_le (h : Joined A t x) (hne : A.Nonempty) :
    count x A + count t A ≤ A.card + 1 := by
  classical
  let good := A.powerset.filter fun B => count x B + count t B ≤ B.card + 1
  obtain ⟨a,ha⟩ := hne
  have start : {a} ∈ good := mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr ha),by simp [count]⟩
  obtain ⟨B,hb,hm⟩ := exists_max_image good card ⟨_,start⟩
  obtain ⟨hs,le⟩ := mem_filter.mp hb
  have sub := mem_powerset.mp hs
  have inv (u v : ℕ → ℕ) (e : count u B + count v B ≤ B.card + 1)
      (f : ∀ C, count u C + count v C = count x C + count t C) :
      Invariant A u (fun i => i ∈ B) := by
    have dir (i j : ℕ) (hj : j ∈ A) (eq : u i = u j) (hi : i ∈ B) : j ∈ B := by
      by_contra hn
      have b := count_insert_bound hn (mem_image.mpr ⟨i,hi,eq⟩ : u j ∈ B.image u) e
      rw [f] at b
      have hh := hm (insert j B) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hj sub),b⟩)
      rw [card_insert_of_notMem hn] at hh
      omega
    exact fun i j hi hj eq => ⟨dir i j hj eq, dir j i hi eq.symm⟩
  have pos := hm {a} start
  rw [card_singleton] at pos
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have it := inv t x (by rw [add_comm]; exact le) (fun _ => add_comm _ _)
  have ix := inv x t le (fun _ => rfl)
  have eq := Subset.antisymm sub (show A ⊆ B from
    fun j hj => (h _ it ix i (sub hi) j hj).mp hi)
  rwa [eq] at le

/-- Duplicating the value at 0 at the last point z. -/
def repeatZero (z : ℕ) (p : ℕ → ℕ) (i : ℕ) := if i = z then p 0 else p i

/-- The duplicate has the name of the first point. -/
@[simp] theorem repeatZero_last (z : ℕ) (p : ℕ → ℕ) : repeatZero z p z = p 0 := by
  simp [repeatZero]

/-- The duplicate leaves all retained names unchanged. -/
theorem Ends.old (h : Ends A z) {i : ℕ} (hi : i ∈ A) : repeatZero z p i = p i := by
  simp [repeatZero,(h.last _ hi).ne]

/-- Repeating an existing name leaves the block count unchanged. -/
theorem Ends.count_drop (h : Ends A z) (he : p z = p 0) :
    count p (insert z A) = count p A := by
  rw [count,image_insert,he,insert_eq_of_mem (mem_image_of_mem p h.first),count]

/-- When the last and first points agree in both partitions, deleting
the last one preserves connectedness. -/
theorem Joined.drop (hj : Joined (insert z A) t p) (h : Ends A z)
    (ht : t z = t 0) (hp : p z = p 0) : Joined A t p := by
  intro P pt pp i hi j hj'
  let Q := fun u => if u = z then P 0 else P u
  have old (u : ℕ) (hu : u ∈ A) : Q u = P u := by simp [Q,(h.last u hu).ne]
  have inv (x : ℕ → ℕ) (he : x z = x 0) (hx : Invariant A x P) :
      Invariant (insert z A) x Q := by
    intro a b ha hb e
    have qz : Q z = P 0 := by simp [Q]
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact Iff.rfl
    · rw [qz,old _ hb']
      exact hx h.first hb' (he.symm.trans e)
    · rw [old _ ha',qz]
      exact hx ha' h.first (e.trans he)
    · rw [old _ ha',old _ hb']
      exact hx ha' hb' e
  rw [← old _ hi,← old _ hj']
  exact hj Q (inv t ht pt) (inv p hp pp) i (mem_insert_of_mem hi) j (mem_insert_of_mem hj')

/-- Two complementary partitions cannot both put 0 and z together. -/
theorem Vertex.separates (hx : Vertex (insert z A) k R t x) (h : Ends A z)
    (ht : t z = t 0) : x z ≠ x 0 := by
  intro he
  have b := (hx.2.2.drop h ht he).card_le ⟨_,h.first⟩
  have e := hx.2.1
  have f := hx.1.2.1
  rw [h.count_drop ht,card_insert_of_notMem h.fresh] at e
  rw [h.count_drop he] at f
  omega

/-- Joining the endpoints in t makes connectivity independent of the
chosen split. The old block can be traversed via 0 and z. -/
theorem Split.joined_iff (hs : Split (insert z A) p c x) (h : Ends A z)
    (ht : t z = t 0) (hp : p z = p 0) (hc : c < z) :
    Joined (insert z A) t x ↔ Joined A t p := by
  have sub := subset_insert z A
  constructor
  · intro hj
    apply Joined.drop _ h ht hp
    intro P pt pp
    exact hj P pt (fun _ _ ha hb he => pp ha hb ((hs ha hb).mp he).1)
  intro hj P pt px
  have inv : Invariant (insert z A) p P := by
    intro i j hi hj' e
    by_cases hn : p i = p 0
    · have root (a : ℕ) (ha : a ∈ insert z A) (he : p a = p 0) : P a ↔ P 0 := by
        by_cases l : a ≤ c
        · exact px ha h.zero ((hs ha h.zero).mpr ⟨he,fun _ => by omega⟩)
        exact (px ha (mem_insert_self _ _) ((hs ha (mem_insert_self _ _)).mpr
          ⟨he.trans hp.symm,fun _ => by omega⟩)).trans (pt (mem_insert_self _ _) h.zero ht)
      exact (root i hi hn).trans (root j hj' (e.symm.trans hn)).symm
    exact px hi hj' ((hs hi hj').mpr ⟨e,fun g => (hn g).elim⟩)
  have old := hj P (fun _ _ a b => pt (sub a) (sub b)) (fun _ _ a b => inv (sub a) (sub b))
  have eq (a : ℕ) (ha : a ∈ insert z A) : P a ↔ P 0 := by
    rcases mem_insert.mp ha with rfl | ha'
    · exact pt (mem_insert_self _ _) h.zero ht
    exact old _ ha' _ h.first
  exact fun i hi j hj' => (eq i hi).trans (eq j hj').symm

end SymFun.HookRibbon.Circle
