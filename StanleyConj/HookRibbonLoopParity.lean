import StanleyConj.HookRibbonLoopParityPhysical
import Mathlib.Logic.Equiv.Fintype

/-!
# A witness to incompatibility of two stack labels

This applies the closed-curve obstruction from *Exact prefix and circular counts*, §5
(unpublished `prefix_count.md` at `6ea539c`), to the Boolean compatibility test. We
use the partial matches on the physical vertices only. No full-size support or rank
hypothesis is needed.
-/

namespace SymFun.HookRibbon.Circular.Tours.LoopParity

open Finset Equiv Equiv.Perm

variable {p n a b c : ℕ} {f : ℕ → Bool} {L : List (ℕ × ℕ)} {S T : Finset (LSite p)}

/-- At a paired position there is only one possible partner, regardless
of which endpoint of the stored arc is that position. -/
theorem partner_unique (h : Matching f n L)
    (ab : (a,b) ∈ L ∨ (b,a) ∈ L) (ac : (a,c) ∈ L ∨ (c,a) ∈ L) : b = c := by
  rcases ab with e | e <;> rcases ac with d | d
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map h.starts e d rfl)
  · have left : f a = true := (h.arc _ e).2.2.2.1
    have right : f a = false := (h.arc _ d).2.2.2.2
    simp [left] at right
  · have left : f a = true := (h.arc _ d).2.2.2.1
    have right : f a = false := (h.arc _ e).2.2.2.2
    simp [left] at right
  exact congrArg Prod.fst (List.inj_on_of_nodup_map h.ends e d rfl)

/-- Extend the physical arcs to a permutation of all p input indices.
The values placed at unmatched inputs will never serve as edges. -/
theorem extend_matching (h : Matching f (2*p) L) :
    ∃ P : Perm (Fin p), ∀ i j : Fin p, arcAt p L i.val j.val → P i = j := by
  let D := {z : Fin p × Fin p // arcAt p L z.1.val z.2.val}
  have first : Function.Injective (fun z : D => z.val.1) := by
    rintro ⟨⟨i,j⟩,e⟩ ⟨⟨u,v⟩,d⟩ eq
    change i = u at eq
    subst u
    have ev : 2*p-1-2*j.val = 2*p-1-2*v.val := partner_unique h e d
    have : j = v := Fin.ext (by omega)
    subst v
    rfl
  have second : Function.Injective (fun z : D => z.val.2) := by
    rintro ⟨⟨i,j⟩,e⟩ ⟨⟨u,v⟩,d⟩ eq
    change j = v at eq
    subst v
    have ev : 2*i.val = 2*u.val := partner_unique h e.symm d.symm
    have : i = u := Fin.ext (by omega)
    subst u
    rfl
  obtain ⟨P,m⟩ := Perm.exists_extending_pair _ _ first second
  exact ⟨P,fun i j e => m ⟨(i,j),e⟩⟩

/-- A step of the completed permutation uses actual arcs on both lines. -/
def pairedStep (S T : Finset (LSite p)) (P Q : Perm (Fin p)) (i : Fin p) : Prop :=
  arcAt p (label S) i.val (P i).val ∧ arcAt p (label T) (P i).val (Q (P i)).val

/-- If every orbit of a completion encounters a missing edge, then the
distance to the next missing edge gives a descending height. Thus a
failure of compatibility forces an entire orbit of physical arcs. -/
theorem full_orbit_of_incompatible (bad : compatible p (label S) (label T) ≠ true)
    {P Q : Perm (Fin p)}
    (left : ∀ i j : Fin p, arcAt p (label S) i.val j.val → P i = j)
    (right : ∀ i j : Fin p, arcAt p (label T) i.val j.val → Q i = j) :
    ∃ x, ∀ i, (Q * P).SameCycle x i → pairedStep S T P Q i := by
  classical
  by_contra! no
  have missing (i : Fin p) : ∃ k : ℕ, ¬ pairedStep S T P Q (((Q * P)^k) i) := by
    obtain ⟨j,hj,out⟩ := no i
    obtain ⟨k,rfl⟩ := hj.exists_nat_pow_eq
    exact ⟨k,out⟩
  let dist (i : Fin p) := Nat.find (missing i)
  have dec (i : Fin p) (step : pairedStep S T P Q i) : dist (Q (P i)) < dist i := by
    have out := Nat.find_spec (missing i)
    change ¬pairedStep S T P Q (((Q * P)^dist i) i) at out
    generalize dist i = k at out ⊢
    cases k with
    | zero => exact (out step).elim
    | succ k =>
      rw [pow_succ,mul_apply,mul_apply] at out
      exact Nat.lt_succ_of_le (Nat.find_min' (missing (Q (P i))) out)
  let vertex (z : Blank p) := physicalX p z.1 z.2.val
  let value (z : Blank p) := if z.1 then
      if arcAt p (label T) z.2.val (Q z.2).val then 2*dist (Q z.2)+2 else 0
    else 2*dist z.2+1
  apply bad
  apply compatible_of_height S T (Function.extend vertex value (fun _ => 0))
  intro s i j arc
  change Function.extend vertex value _ (vertex (!s,j)) <
    Function.extend vertex value _ (vertex (s,i))
  have inj : Function.Injective vertex := physicalX_injective
  rw [inj.extend_apply,inj.extend_apply]
  cases s
  · change arcAt p (label S) i.val j.val at arc
    obtain rfl := left i j arc
    by_cases m : arcAt p (label T) (P i).val (Q (P i)).val
    · have := dec i ⟨arc,m⟩
      simp [value,m]
      omega
    simp [value,m]
  change arcAt p (label T) i.val j.val at arc
  obtain rfl := right i j arc
  simp [value,arc]

/-- A failed compatibility test exhibits a nonempty closed component
with an odd sum of A counts. C indexes its X positions, J gives the
partners on the top line, and σ returns along the reflected bottom.
This includes a singleton C when the same arc occurs twice. -/
theorem incompatible_witness (bad : compatible p (label S) (label T) ≠ true) :
    ∃ (C : Finset (Fin p)) (J : ↥C → Fin p) (σ : Perm ↥C),
      C.Nonempty ∧ Function.Injective J ∧ σ.IsCycleOn Set.univ ∧
      (∀ i : ↥C, arcAt p (label S) i.val.val (J i).val) ∧
      (∀ i : ↥C, arcAt p (label T) (J i).val (σ i).val.val) ∧
      Odd ((univ.filter fun i : ↥C => i.val.val + (J i).val < p).card +
        (univ.filter fun i : ↥C => p ≤ (J i).val + (σ i).val.val).card) := by
  classical
  obtain ⟨P,left⟩ := extend_matching (label_matching S)
  obtain ⟨Q,right⟩ := extend_matching (label_matching T)
  obtain ⟨x,steps⟩ := full_orbit_of_incompatible bad left right
  let C := univ.filter ((Q * P).SameCycle x)
  have mem (i : Fin p) : i ∈ C ↔ (Q * P).SameCycle x i := by simp [C]
  have hx := (mem x).mpr SameCycle.rfl
  have cycle : (Q * P).IsCycleOn ↑C := by
    refine ⟨⟨fun i hi => (mem _).mpr (sameCycle_apply_right.mpr ((mem i).mp hi)),
      (Q * P).injective.injOn,?_⟩,fun a ha b hb =>
        ((mem a).mp ha).symm.trans ((mem b).mp hb)⟩
    intro i hi
    exact ⟨(Q * P).symm i,(mem _).mpr (sameCycle_symm_apply_right.mpr ((mem i).mp hi)),
      apply_symm_apply _ i⟩
  let J : ↥C → Fin p := P ∘ Subtype.val
  let σ : Perm ↥C := (Q * P).subtypePerm fun _ => cycle.apply_mem_iff
  have inj : Function.Injective J := P.injective.comp Subtype.val_injective
  have top (i : ↥C) : arcAt p (label S) i.val.val (J i).val :=
    (steps _ ((mem _).mp i.property)).1
  have bot (i : ↥C) : arcAt p (label T) (J i).val (σ i).val.val :=
    (steps _ ((mem _).mp i.property)).2
  exact ⟨C,J,σ,⟨x,hx⟩,inj,cycle.subtypePerm,top,bot,
    odd_of_arcs (label_matching S) (label_matching T) Subtype.val_injective inj
      cycle.subtypePerm ⟨x,hx⟩ top bot⟩

/-- Componentwise equality of the marked A counts, as obtained from
a block-diagonal lift in §5 of *Exact prefix and circular counts*,
implies compatibility. It suffices to give the equality only on closed
traversals of the two labels, with a common cut at an X vertex. -/
theorem compatible_of_balance
    (balance : ∀ (C : Finset (Fin p)) (J : ↥C → Fin p) (σ : Perm ↥C),
      C.Nonempty → Function.Injective J → σ.IsCycleOn Set.univ →
      (∀ i : ↥C, arcAt p (label S) i.val.val (J i).val) →
      (∀ i : ↥C, arcAt p (label T) (J i).val (σ i).val.val) →
      (univ.filter fun i : ↥C => i.val.val + (J i).val < p).card =
        (univ.filter fun i : ↥C => p ≤ (J i).val + (σ i).val.val).card) :
    compatible p (label S) (label T) = true := by
  by_contra bad
  obtain ⟨C,J,σ,ne,inj,cy,top,bot,odd⟩ := incompatible_witness bad
  rw [balance C J σ ne inj cy top bot,Nat.odd_iff] at odd
  omega

end SymFun.HookRibbon.Circular.Tours.LoopParity
