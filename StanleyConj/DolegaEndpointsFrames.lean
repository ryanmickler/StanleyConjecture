import StanleyConj.DolegaEndpointsEvaluation
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin

/-!
# Counting bijections by allocations

A bijection between the labels of the blocks and the set of all labels is the same as an allocation
together with one bijection for each block. This file uses this to rewrite an average over
bijections as a sum over the allocations fixed by a permutation. Each allocation occurs once for
every element of the group of permutations that preserve the blocks, which cancels the order of that
group in the average.
-/

namespace Dolega.Endpoints
noncomputable section
open Classical Equiv Refinement

variable {I L : Type} {c : L → I} {π : Setoid I} {Y : Quotient π → Type}

/-- A bijection for each block between a given set and the labels of the block. -/
abbrev Frame (Y : Quotient π → Type) (a : Allocation c π) :=
  ∀ i, Y i ≃ {l // a.val l = i}

namespace Frame
variable {a : Allocation c π} (e : Frame Y a)

/-- The bijection onto all labels given by the bijections of the blocks. -/
def join : (Σ i, Y i) ≃ L :=
  (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a.val)

/-- It maps the set of the block i to the labels of the block i. -/
theorem belongs (i) (x : Y i) : a.val (e.join ⟨i,x⟩) = i := (e i x).property

/-- Every bijection onto all labels determines an allocation. -/
theorem alloc_of_join (ref : Frame Y (alloc c π 1)) (w : (Σ i, Y i) ≃ L) :
    ∃ a : Allocation c π, ∀ i (x : Y i), a.val (w ⟨i,x⟩) = i := by
  refine ⟨alloc c π (w.symm.trans ref.join), fun i x => ?_⟩
  change (alloc c π 1).val (ref.join (w.symm (w ⟨i,x⟩))) = _
  rw [Equiv.symm_apply_apply, ref.belongs]

/-- Its restrictions to the blocks. -/
def ofJoin (a : Allocation c π) (w : (Σ i, Y i) ≃ L)
    (h : ∀ i (x : Y i), a.val (w ⟨i,x⟩) = i) : Frame Y a := fun i =>
  Equiv.ofBijective (fun x => (⟨w ⟨i,x⟩, h i x⟩ : {l // a.val l = i})) (by
    constructor
    · intro x y he
      exact sigma_mk_injective (w.injective (congrArg Subtype.val he))
    · rintro ⟨l, hl⟩
      obtain ⟨⟨j,y⟩, rfl⟩ := w.surjective l
      rw [h] at hl
      subst j
      exact ⟨y, rfl⟩)

/-- Bijections onto all labels correspond to allocations with one bijection for each block. -/
def equiv (ref : Frame Y (alloc c π 1)) :
    (Σ a : Allocation c π, Frame Y a) ≃ ((Σ i, Y i) ≃ L) :=
  Equiv.ofBijective (fun p => p.2.join) (by
    constructor
    · rintro ⟨a,e⟩ ⟨b,f⟩ he
      change e.join = f.join at he
      have hab : a = b := by
        apply Subtype.ext
        funext l
        obtain ⟨⟨i,y⟩, rfl⟩ := e.join.surjective l
        rw [e.belongs, he, f.belongs]
      subst b
      have hef : e = f := by
        funext i
        exact Equiv.ext fun x => Subtype.ext (Equiv.congr_fun he ⟨i,x⟩)
      rw [hef]
    · intro w
      obtain ⟨a,h⟩ := alloc_of_join ref w
      refine ⟨⟨a, ofJoin a w h⟩, ?_⟩
      apply Equiv.ext
      rintro ⟨i,x⟩
      rfl)

/-- The number of tuples of bijections for a given allocation is the number of tuples of
permutations of the blocks. -/
theorem card [Fintype (Frame Y a)] [Fintype (∀ i, Perm (Y i))] (e : Frame Y a) :
    Fintype.card (Frame Y a) = Fintype.card (∀ i, Perm (Y i)) :=
  Fintype.card_congr (Equiv.piCongrRight fun i =>
    (Equiv.equivCongr (Equiv.refl (Y i)) (e i)).symm)

/-- A tuple of permutations of the blocks corresponds to k under the bijection exactly when it does
so on each block. -/
theorem conjugate_iff (k : Perm L) (g : ∀ i, Perm (Y i)) :
    e.join.permCongr (Perm.sigmaCongrRight g) = k ↔
      ∀ i x, (e i (g i x)).val = k (e i x).val := by
  constructor
  · intro h i x
    have he := Equiv.congr_fun h (e.join ⟨i,x⟩)
    rw [permCongr_apply, symm_apply_apply] at he
    exact he
  · intro h
    apply Equiv.ext
    intro l
    obtain ⟨⟨i,x⟩, rfl⟩ := e.join.surjective l
    rw [permCongr_apply, symm_apply_apply]
    exact h i x

/-- If k corresponds to a tuple of permutations of the blocks, it fixes the allocation. -/
theorem fixes {k : Perm L} {g : ∀ i, Perm (Y i)}
    (h : e.join.permCongr (Perm.sigmaCongrRight g) = k) : Fixes a k := by
  intro l
  obtain ⟨⟨i,x⟩, rfl⟩ := e.join.surjective l
  change a.val (k (e i x).val) = a.val (e i x).val
  rw [← (e.conjugate_iff k g).mp h i x, (e i _).property, (e i _).property]

/-- If k fixes the allocation, exactly one tuple of permutations of the blocks corresponds to it. -/
theorem unique {k : Perm L} (hk : Fixes a k) (g : ∀ i, Perm (Y i)) :
    e.join.permCongr (Perm.sigmaCongrRight g) = k ↔
      g = fun i => (e i).symm.permCongr (hk.perm i) := by
  rw [e.conjugate_iff]
  have he (i) (x : Y i) :
      (e i (((e i).symm.permCongr (hk.perm i)) x)).val = k (e i x).val := by
    rw [permCongr_apply, symm_symm, apply_symm_apply]
    rfl
  constructor
  · intro h
    funext i
    exact Equiv.ext fun x => (e i).injective (Subtype.ext ((h i x).trans (he i x).symm))
  · rintro rfl
    exact he

/-- The average over bijections and tuples of permutations of the blocks that correspond to g is the
sum over the allocations fixed by g. The function χ must not depend on the choice of the bijections.
-/
theorem average {D : Type} (d : D ≃ L) (g : Perm D)
    [Fintype (Allocation c π)] [∀ a : Allocation c π, Fintype (Frame Y a)]
    [Fintype ((Σ i, Y i) ≃ D)] [Fintype (∀ i, Perm (Y i))]
    [DecidableEq (Perm D)]
    (ref : ∀ a : Allocation c π, Frame Y a)
    (χ : (∀ i, Perm (Y i)) → ℂ)
    (t : ∀ a : Allocation c π, Fixes a (d.permCongr g) → ℂ)
    (ht : ∀ a (e : Frame Y a) (hk : Fixes a (d.permCongr g)),
      χ (fun i => (e i).symm.permCongr (hk.perm i)) = t a hk) :
    (∑ a : Allocation c π, if hk : Fixes a (d.permCongr g) then t a hk else 0) =
      (Fintype.card (∀ i, Perm (Y i)) : ℂ)⁻¹ *
        ∑ w : (Σ i, Y i) ≃ D, ∑ h : ∀ i, Perm (Y i),
          if w.permCongr (Perm.sigmaCongrRight h) = g then χ h else 0 := by
  let X := fun a : Allocation c π => if hk : Fixes a (d.permCongr g) then t a hk else 0
  let U := fun w : (Σ i, Y i) ≃ D => ∑ h : ∀ i, Perm (Y i),
    if w.permCongr (Perm.sigmaCongrRight h) = g then χ h else 0
  have he (a : Allocation c π) (e : Frame Y a) : U (e.join.trans d.symm) = X a := by
    have cond (h : ∀ i, Perm (Y i)) :
        (e.join.trans d.symm).permCongr (Perm.sigmaCongrRight h) = g ↔
        e.join.permCongr (Perm.sigmaCongrRight h) = d.permCongr g :=
      by
        change d.permCongr.symm (e.join.permCongr (Perm.sigmaCongrRight h)) = g ↔ _
        exact d.permCongr.symm_apply_eq
    unfold U X
    split
    · next hk =>
      simp only [cond, e.unique hk, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact ht a e hk
    · next hk =>
      exact Finset.sum_eq_zero fun h _ => ite_eq_right
        (fun h' => hk (e.fixes ((cond h).mp h')))
  let E := (equiv (ref (alloc c π 1))).trans
    (Equiv.equivCongr (Equiv.refl (Σ i, Y i)) d.symm)
  have eq : ∑ w, U w = (Fintype.card (∀ i, Perm (Y i)) : ℂ) * ∑ a, X a := by
    rw [← E.sum_comp U, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change ∑ e : Frame Y a, U (e.join.trans d.symm) = _
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, (ref a).card]
  change ∑ a, X a = _ * ∑ w, U w
  rw [eq, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_pos.ne')]

end Frame
end
end Dolega.Endpoints
