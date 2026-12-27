import StanleyConj.HookRibbonLargeLinkRestrict
import StanleyConj.HookRibbonLargeLinkBoundary

/-!
# A signed comparison formula for projected returns

This is a finite substitute for the exterior-disk argument in §6 of
GPT Astra 6.3, *Integral mixed differences for every hook by a shelling
of the circular complex*, `mixed_hook_tours.md` at `6a9e64d` (unpublished).
Label all the segments of a return by its terminal active input. On
an inactive chord both ends have the same label. We can therefore
compute the comparison sum on the full planar matching, and then
remove all inactive chords whenever the active endpoint weights
balance across each of them.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink

open Finset Boundary

/-- Weighted endpoint differences for chords running from `Y` to `X`. -/
def charge (V : Finset ℕ) (Y X w : ℕ → ℕ) (t f : ℕ → ℤ) :=
  ∑ i ∈ V, t (w i) * (f (Y i) - f (X i))

/-- Algebraic noninterleaving, also valid for a chord with itself. -/
def Flat (V : Finset ℕ) (Y X : ℕ → ℕ) : Prop :=
  ∀ i ∈ V, ∀ j ∈ V, Boundary.cmp (Y i) (Y j) - Boundary.cmp (X i) (Y j) =
    Boundary.cmp (Y i) (X j) - Boundary.cmp (X i) (X j)

variable {V W : Finset ℕ} {Y X r k u : ℕ → ℕ}

/-- The comparison sum vanishes when the test function agrees at
the two ends of each chord. -/
theorem charge_zero {f : ℕ → ℤ} (h : ∀ i ∈ V, f (Y i) = f (X i)) (r : ℕ → ℕ) (t : ℕ → ℤ) :
    charge V Y X r t f = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [h i hi,sub_self,mul_zero]

/-- A planar set of chords has zero comparison pairing for every
choice of weights. -/
theorem Flat.zero (h : Flat V Y X) (r : ℕ → ℕ) (t w : ℕ → ℤ) :
    charge V Y X r t (fun z => charge V Y X r w (Boundary.cmp z)) = 0 := by
  apply charge_zero
  intro i hi
  apply sum_congr rfl
  intro j hj
  congr 1
  have := h i hi j hj
  omega

namespace Restriction

variable (R : Restriction V W r k u)
include R

/-- Summing over exterior edges is the same as summing over the
projected edges and adding the endpoint differences at inactive
inputs. This uses both return bijections. -/
theorem total (Y X : ℕ → ℕ) (t f : ℕ → ℤ) :
    charge W Y (X ∘ u) r t f =
      charge V Y (X ∘ r) r t f + charge (W \ V) Y X r t f := by
  have full : (∑ i ∈ W, t (r i) * f ((X ∘ u) i)) = ∑ i ∈ W, t (k i) * f (X i) := by
    apply sum_bij (fun i _ => u i)
    · exact fun i hi => R.full.1 hi
    · exact fun _ hi _ hj e => R.full.2.1 hi hj e
    · intro i hi
      obtain ⟨j,hj,eq⟩ := R.full.2.2 hi
      exact ⟨j,hj,eq⟩
    · intro i hi
      rw [R.exit i hi,Function.comp_apply]
  have act : (∑ i ∈ V, t (r i) * f ((X ∘ r) i)) = ∑ i ∈ V, t (k i) * f (X i) := by
    apply sum_bij (fun i _ => r i)
    · exact fun i hi => R.active.1 hi
    · exact fun _ hi _ hj e => R.active.2.1 hi hj e
    · intro i hi
      obtain ⟨j,hj,eq⟩ := R.active.2.2 hi
      exact ⟨j,hj,eq⟩
    · intro i hi
      rw [R.enter _ (R.active.1 hi),Function.comp_apply]
  have rest : (∑ i ∈ W \ V, t (r i) * f (X i)) = ∑ i ∈ W \ V, t (k i) * f (X i) := by
    apply sum_congr rfl
    intro i hi
    rw [R.skip i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]
  simp only [charge,mul_sub,sum_sub_distrib,full,act,rest]
  rw [← sum_inter_add_sum_sdiff W V (fun i => t (r i) * f (Y i)),
    ← sum_inter_add_sum_sdiff W V (fun i => t (k i) * f (X i)),inter_eq_right.mpr R.sub]
  omega

end Restriction

/-- The signed comparison pairing changes sign when the two weighted
families of chords are interchanged. -/
theorem charge_skew (V W : Finset ℕ) (A B C D r u : ℕ → ℕ) (t w : ℕ → ℤ) :
    charge V A B r t (fun z => charge W C D u w (Boundary.cmp z)) =
      -charge W C D u w (fun z => charge V A B r t (Boundary.cmp z)) := by
  simp only [charge,← sum_sub_distrib,mul_sum,← sum_neg_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [skew (C j) (A i),skew (C j) (B i),skew (D j) (A i),skew (D j) (B i)]
  ring

/-- A weighting of the projected return is balanced when its signed
comparison sum agrees at both ends of each inactive chord. -/
def Balanced (V W : Finset ℕ) (Y X r : ℕ → ℕ) (w : ℕ → ℤ) : Prop :=
  ∀ i ∈ W \ V, charge V Y (X ∘ r) r w (Boundary.cmp (Y i)) = charge V Y (X ∘ r) r w (Boundary.cmp (X i))

/-- For a planar exterior and pairwise noninterleaving inactive paths
the projected comparison pairing vanishes on balanced weights. -/
theorem Restriction.cancel (R : Restriction V W r k u)
    (ext : Flat W Y (X ∘ u)) (rest : Flat (W \ V) Y X)
    {t w : ℕ → ℤ} (ht : Balanced V W Y X r t) (hw : Balanced V W Y X r w) :
    charge V Y (X ∘ r) r t (fun z => charge V Y (X ∘ r) r w (Boundary.cmp z)) = 0 := by
  have shrink (a b : ℕ → ℤ) (hb : Balanced V W Y X r b) :
      charge W Y (X ∘ u) r a (fun z => charge W Y (X ∘ u) r b (Boundary.cmp z)) =
      charge V Y (X ∘ r) r a (fun z => charge W Y (X ∘ u) r b (Boundary.cmp z)) := by
    rw [R.total,charge_zero (V := W \ V) _ r a,add_zero]
    intro i hi
    rw [R.total,R.total,hb i hi]
    congr 1
    apply sum_congr rfl
    intro j hj
    congr 1
    have := rest i hi j hj
    omega
  have h := ext.zero r t w
  have vanish : charge (W \ V) Y X r w (fun z => charge V Y (X ∘ r) r t (Boundary.cmp z)) = 0 :=
    charge_zero (f := fun z => charge V Y (X ∘ r) r t (Boundary.cmp z)) ht r w
  rw [shrink t w hw,charge_skew,R.total,vanish,add_zero,← charge_skew] at h
  exact h

end SymFun.HookRibbon.Circular.Tours.LargeLink
