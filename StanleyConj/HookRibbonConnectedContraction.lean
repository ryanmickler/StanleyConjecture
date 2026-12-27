import StanleyConj.HookRibbonConnectedRepeatLine

/-!
# Adjacent contraction for Theorem S1

We extend Case 2 of Theorem B of the unpublished `shelling.md` at
`787214f`, §2, directly to positroid rank bounds. The smaller rank is
obtained by `pin`. The common cut argument lifts a line and any two
admissible splittings inside a fibre are adjacent up to naming. Thus
this step avoids a separate use of Kreweras duality.
-/

namespace SymFun.HookRibbon.Circle

open Finset Relation

variable {A : Finset ℕ} {x y t : ℕ → ℕ} {k z : ℕ} {R : Finset ℕ → ℕ}

/-- A complementary partition supplies positive rank on the endpoints. -/
theorem Vertex.pair_pos (hx : Vertex (insert z A) k R t x) (h : Ends A z) :
    0 < R {0,z} := by
  have sub : ({0,z} : Finset ℕ) ⊆ insert z A :=
    insert_subset h.zero (singleton_subset_iff.mpr (mem_insert_self _ _))
  exact lt_of_lt_of_le (card_pos.mpr ⟨_,mem_image_of_mem x (mem_insert_self _ _)⟩)
    (hx.1.2.2 _ sub)

/-- The original vertex is a splitting of the expansion of its projection. -/
theorem Vertex.split (hx : Vertex (insert z A) k R t x) (h : Ends A z)
    (ht : t z = t 0) :
    ∃ c, c < z ∧ Split (insert z A) (repeatZero z (mergeEnds z x)) c x := by
  rw [duplicate_eq (show mergeEnds z x z = mergeEnds z x 0 by simp)]
  exact h.split hx.1.1 (hx.separates h ht)

/-- Every path in the contracted family lifts between the specified
original vertices. The cuts at successive line lifts may differ. -/
theorem lift_contracted_path (h : Ends A z) (hr : Positroid (insert z A) (k+1) R)
    (ht : t z = t 0) (hx : Vertex (insert z A) (k+1) R t x)
    (hy : Vertex (insert z A) (k+1) R t y)
    (path : ReflTransGen (Step A k (pin z R) t) (mergeEnds z x) (mergeEnds z y)) :
    ReflTransGen (Step (insert z A) (k+1) R t) x y := by
  have hp := hx.pair_pos h
  have lift : ∀ q, ReflTransGen (Step A k (pin z R) t) (mergeEnds z x) q →
      ∃ c u, c < z ∧ Split (insert z A) (repeatZero z q) c u ∧
        Vertex (insert z A) (k+1) R t u ∧ ReflTransGen (Step (insert z A) (k+1) R t) x u := by
    intro q p
    induction p with
    | refl =>
      obtain ⟨c,hc,hs⟩ := hx.split h ht
      exact ⟨c,x,hc,hs,hx,.refl⟩
    | tail _ e ih =>
      obtain ⟨c,u,hc,hs,hu,prev⟩ := ih
      obtain ⟨hl,hq,he⟩ := e
      rcases he with he | ⟨U,l⟩
      · exact ⟨c,u,hc,hs.rename h.zero (he.repeat h),hu,prev⟩
      obtain ⟨d,v,w,hd,hv,hw,s⟩ := lift_contracted_line h hr hp ht hl hq l
      have mid := split_path (hl.1.ready h hr.toRank hr.unit hp) hc hd hs hv
        (fun _ _ _ _ => Iff.rfl) hu s.1
      exact ⟨d,w,hd,hw,s.2.1,(prev.trans mid).tail s⟩
  obtain ⟨c,u,hc,hs,hu,prev⟩ := lift _ path
  obtain ⟨d,hd,hy'⟩ := hy.split h ht
  have rd := (hy.project h ht).1.ready h hr.toRank hr.unit hp
  exact prev.trans (split_path rd hc hd hs hy' (fun _ _ _ _ => Iff.rfl) hu hy)

/-- **Theorem S1, adjacent induction step.** If the two endpoints are
in the same block of the fixed partition, identify them and decrease
the rank by one. Existence of an original vertex supplies all needed
nondegeneracy conditions. -/
theorem s1_adjacent (h : Ends A z) (hr : Positroid (insert z A) (k+1) R)
    (ht : t z = t 0)
    (ih : Positroid A k (pin z R) → S1 A k (pin z R) t) :
    S1 (insert z A) (k+1) R t := by
  intro x y hx hy
  have small := ih (hr.pin h (hx.pair_pos h))
  exact lift_contracted_path h hr ht hx hy (small (hx.project h ht) (hy.project h ht))

end SymFun.HookRibbon.Circle
