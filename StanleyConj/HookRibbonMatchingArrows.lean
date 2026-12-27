import StanleyConj.HookRibbonToursSize
import StanleyConj.HookRibbonToursOverlay
import StanleyConj.HookRibbonToursStack

/-!
# Matching arrows in physical matrix coordinates

The positive matching starts an `A`-arrow at an even position. The second matching is
reflected, so its `A`-arrows start at odd positions before reflection. We index both
by `(column, row)` of the same matrix. For a largest support on each line the two
counts equal the rank bound on `A`. This gives the global counts in *Exact prefix and
circular counts*, §5 (unpublished `prefix_count.md` at `6ea539c`).
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset

variable {p a b : ℕ} {S T : Finset (LSite p)}

/-- Physical `A`-arrows of the first matching. -/
def upperA (S : Finset (LSite p)) : Finset (Fin p × Fin p) :=
  univ.filter fun z => (2*z.1.val, 2*z.2.val+1) ∈ label S

/-- Physical `A`-arrows of the reflected matching. -/
def lowerA (T : Finset (LSite p)) : Finset (Fin p × Fin p) :=
  univ.filter fun z => (2*z.1.rev.val+1, 2*z.2.rev.val) ∈ label T

/-- The number of marked starts of a specified colour equals the
maximum chain length of that colour. -/
theorem card_marked_starts (S : Finset (LSite p)) (t : Bool) :
    ((range p).filter (fun i => 2*i+t.toNat ∈ marked S)).card = chainLenFrom S t 0 := by
  have partial_count (k : ℕ) (hk : k ≤ p) :
      ((range k).filter (fun i => 2*i+t.toNat ∈ marked S)).card + chainLenFrom S t k =
        chainLenFrom S t 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := ih (by omega)
      have hd := marked_iff_drop S t (show k < p by omega)
      have hs := chainLen_step S t k
      rw [range_add_one, filter_insert]
      split
      · rename_i he
        have hlt := hd.mp he
        rw [card_insert_of_notMem (fun he => notMem_range_self (mem_filter.mp he).1)]
        omega
      · rename_i he
        have hge := mt hd.mpr he
        omega
  have := chainLen_width S t p
  specialize partial_count p le_rfl
  omega

/-- Every marked even position gives exactly one first-line `A`-arrow. -/
theorem card_upperA_of_lineFace (h : LineFace a b S) :
    (upperA S).card = chainLenFrom S false 0 := by
  rw [← card_marked_starts]
  simp only [Bool.toNat_false, add_zero]
  apply card_bij (fun z _ => z.1.val)
  · intro z hz
    exact mem_filter.mpr ⟨mem_range.mpr z.1.isLt, (marked_iff_start h _).mpr
      (List.mem_map.mpr ⟨_, (mem_filter.mp hz).2, rfl⟩)⟩
  · rintro ⟨i,j⟩ hx ⟨u,v⟩ hy eq
    change i.val = u.val at eq
    have e := List.inj_on_of_nodup_map (label_matching S).starts
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp only [eq])
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Fin.ext eq) (Fin.ext (by dsimp at *; omega))
  · intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := List.mem_map.mp ((marked_iff_start h _).mp hm)
    have ⟨_,hb,hpar,_⟩ := (label_matching S).arc _ hx
    simp only at hb hpar
    refine ⟨(⟨i, mem_range.mp hi⟩,⟨y/2,by omega⟩), ?_, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa only [show 2*(y/2)+1 = y by omega] using hx⟩

/-- Every marked odd position gives exactly one reflected `A`-arrow. -/
theorem card_lowerA_of_lineFace (h : LineFace a b T) :
    (lowerA T).card = chainLenFrom T true 0 := by
  rw [← card_marked_starts]
  simp only [Bool.toNat_true]
  apply card_bij (fun z _ => z.1.rev.val)
  · intro z hz
    exact mem_filter.mpr ⟨mem_range.mpr z.1.rev.isLt, (marked_iff_start h _).mpr
      (List.mem_map.mpr ⟨_, (mem_filter.mp hz).2, rfl⟩)⟩
  · rintro ⟨i,j⟩ hx ⟨u,v⟩ hy eq
    change i.rev.val = u.rev.val at eq
    have e := List.inj_on_of_nodup_map (label_matching T).starts
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (by simp only [eq])
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Fin.rev_injective (Fin.ext eq))
      (Fin.rev_injective (Fin.ext (by dsimp at *; omega)))
  · intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := List.mem_map.mp ((marked_iff_start h _).mp hm)
    have ⟨_,hb,hpar,_⟩ := (label_matching T).arc _ hx
    simp only at hb hpar
    refine ⟨((⟨i, mem_range.mp hi⟩ : Fin p).rev,(⟨y/2,by omega⟩ : Fin p).rev), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, by
        simp only [Fin.rev_rev, show 2*(y/2) = y by omega]
        exact hx⟩
    · simp

/-- Largest supports with complementary rank bounds give two lists
of `a` physical arrows, including at a zero rank. -/
theorem matchingA_card (hp : p = a+b+1) (hs : S ∈ supports p a b) (ht : T ∈ supports p b a) :
    (upperA S).card = a ∧ (lowerA T).card = a :=
  ⟨(card_upperA_of_lineFace (mem_filter.mp hs).2).trans (support_equality hp hs).1,
    (card_lowerA_of_lineFace (mem_filter.mp ht).2).trans
      (support_equality (by omega) ht).2.1⟩

end SymFun.HookRibbon.Circular.Tours
