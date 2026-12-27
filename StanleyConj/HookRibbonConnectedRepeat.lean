import StanleyConj.HookRibbonConnectedMerge

/-!
# Expanding a contracted partition before the split

The no-singleton argument for Theorem S1, §2 of the unpublished
`shelling.md` at `787214f`. Duplicate the first point at the end in the
same block. The rank conditions on the smaller circle give all the
bounds needed before the two copies are separated.
-/

namespace SymFun.HookRibbon.Circle

open Finset

variable {A U I : Finset ℕ} {x y t p : ℕ → ℕ} {k z c : ℕ} {R : Finset ℕ → ℕ}

/-- Repeating the first point preserves equivalence between namings. -/
theorem Same.repeat (e : Same A x y) (h : Ends A z) :
    Same (insert z A) (repeatZero z x) (repeatZero z y) := by
  intro i j hi hj
  rcases mem_insert.mp hi with rfl | a <;> rcases mem_insert.mp hj with rfl | b
  · simp
  · simp only [repeatZero_last,h.old b,e h.first b]
  · simp only [repeatZero_last,h.old a,e a h.first]
  · simp only [h.old a,h.old b,e a b]

/-- A partition that already identifies both endpoints is its own expansion. -/
theorem duplicate_eq (e : p z = p 0) : repeatZero z p = p := by
  funext i
  by_cases hi : i = z
  · rw [hi,repeatZero_last,e]
  simp [repeatZero,hi]

/-- Adding a duplicate at the end preserves noncrossing. -/
theorem NC.repeat (hn : NC A p) (h : Ends A z) :
    NC (insert z A) (repeatZero z p) := by
  intro a b i j ha hb hi hj l m r e f
  have le := h.le hj
  have au := (mem_insert.mp ha).resolve_left (by omega)
  have bu := (mem_insert.mp hb).resolve_left (by omega)
  have iu := (mem_insert.mp hi).resolve_left (by omega)
  rw [h.old au,h.old iu] at e
  rw [h.old bu] at f
  rw [h.old au,h.old bu]
  rcases mem_insert.mp hj with rfl | ju
  · rw [repeatZero_last] at f
    by_cases hz : a = 0
    · rw [hz,f]
    exact (hn h.first au bu iu (Nat.pos_of_ne_zero hz) l m f.symm e).symm.trans f.symm
  rw [h.old ju] at f
  exact hn au bu iu ju l m r e f

/-- Restricted block counts are unchanged when z is absent. -/
theorem Ends.old_count (h : Ends A z) (hi : I ⊆ A) :
    count (repeatZero z p) I = count p I := by
  unfold count
  rw [image_congr (show Set.EqOn (repeatZero z p) p ↑I from fun _ he => h.old (hi he))]

/-- The family of the contracted rank has the extra unit of slack on
every duplicated set containing both endpoints. -/
theorem Family.ready (hp : Family A k (pin z R) p) (h : Ends A z) (hr : Rank R) (u : UnitRank R)
    (hn : 0 < R {0,z}) : Ready (insert z A) z R (repeatZero z p) := by
  have pair (J : Finset ℕ) (hj : J ⊆ A) (hj₀ : 0 ∈ J) :
      count p J + 1 ≤ R (insert z J) := by
    have e := hp.2.2 J hj
    have pos := hr.both_pos hn J
    rw [pin,both,insert_eq_of_mem (mem_insert_of_mem hj₀)] at e
    rw [both,insert_eq_of_mem (mem_insert_of_mem hj₀)] at pos
    omega
  have bound (I : Finset ℕ) (hi : I ⊆ insert z A) (hz : z ∈ I) :
      count (repeatZero z p) I + 1 ≤ R (insert 0 I) := by
    let J := insert 0 (I.erase z)
    have sub : J ⊆ A :=
      insert_subset h.first (fun _ he => (mem_insert.mp (hi (mem_erase.mp he).2)).resolve_left
        (mem_erase.mp he).1)
    have e := pair J sub (mem_insert_self _ _)
    rw [show insert z J = insert 0 I by
      unfold J
      rw [insert_comm,insert_erase hz]] at e
    apply le_trans _ e
    apply Nat.add_le_add_right
    apply card_le_card
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    by_cases eq : u = z
    · rw [eq,repeatZero_last]
      exact mem_image_of_mem p (mem_insert_self _ _)
    · have hu' : u ∈ J := mem_insert_of_mem (mem_erase.mpr ⟨eq,hu⟩)
      rw [h.old (sub hu')]
      exact mem_image_of_mem p hu'
  refine ⟨h.zero,mem_insert_self _ _,fun _ hi => h.le hi,
    by rw [repeatZero_last,h.old h.first],hp.1.repeat h,?_,?_⟩
  · intro I hi
    by_cases hz : z ∈ I
    · have b := bound _ hi hz
      have := u.insert_le I 0
      omega
    have sub : I ⊆ A := fun _ he => (mem_insert.mp (hi he)).resolve_left (fun e => hz (e ▸ he))
    rw [h.old_count sub]
    exact (hp.2.2 _ sub).trans (min_le_left _ _)
  · intro I hi h₀ hz
    have e := bound _ hi hz
    rw [insert_eq_of_mem h₀] at e
    exact e

/-- A permitted split of the expanded member of the smaller family
is a complementary vertex in the original problem. -/
theorem Vertex.expand (hp : Vertex A k (pin z R) t p) (h : Ends A z)
    (hr : Positroid (insert z A) (k+1) R) (ht : t z = t 0)
    (rd : Ready (insert z A) z R (repeatZero z p))
    (hs : Split (insert z A) (repeatZero z p) c x) (hc : c < z)
    (ok : Permitted (insert z A) R (repeatZero z p) c) :
    Vertex (insert z A) (k+1) R t x := by
  have hk : count (repeatZero z p) (insert z A) = k := by
    rw [h.count_drop rd.eq,h.old_count (Subset.refl A),hp.1.2.1]
  refine ⟨hs.family h hr rd hk hc ok,?_,(hs.joined_iff h ht rd.eq hc).mpr ?_⟩
  · have e := hp.2.1
    rw [card_insert_of_notMem h.fresh,h.count_drop ht]
    omega
  · intro P pt px
    apply hp.2.2 P pt
    intro a b ha hb e
    exact px ha hb (by rw [h.old ha,h.old hb,e])

end SymFun.HookRibbon.Circle
