import StanleyConj.HookRibbonLoopParitySign
import StanleyConj.HookRibbonToursSwapCycles

/-!
# Opposite parities on a closed component

This is the last paragraph of *Exact prefix and circular counts*,
`prefix_count.md` at `6ea539c`, §5, with the two arrow directions from
Codex, *The components of the circular degeneration for hooks*,
`bdd_circular_loops.md` at `52e4bc7`, §§1–4 (both unpublished). We prove
the parity obstruction for arbitrary noncrossing bipartite perfect
matchings on distinct physical positions.
-/

namespace SymFun.HookRibbon.Circular.Tours.LoopParity

open Finset Equiv Equiv.Perm

variable {α β : Type} {X : α → ℕ} {Y : β → ℕ} {P Q : α ≃ β}

/-- Noncrossing on the physical line for the bijection from X to Y.
Positions of vertices outside the component are unrestricted. -/
def Planar (X : α → ℕ) (Y : β → ℕ) (P : α ≃ β) : Prop :=
  ∀ i j, i ≠ j → uncrossed (X i) (Y (P i)) (X j) (Y (P j))

/-- One step of the traversal on X vertices goes along P and returns
along Q. Both matching bijections are written from X to Y. -/
def relative (P Q : α ≃ β) : Perm α := P.trans Q.symm

variable [Fintype α]

/-- The rightward A arrows in the top matching. -/
def topA (X : α → ℕ) (Y : β → ℕ) (P : α ≃ β) : ℕ :=
  (univ.filter fun i => X i < Y (P i)).card

/-- The leftward A arrows in the bottom matching. -/
def bottomA (X : α → ℕ) (Y : β → ℕ) (Q : α ≃ β) : ℕ :=
  (univ.filter fun i => Y (Q i) < X i).card

/-- Printing the top matching puts the Y endpoint first in physical
order precisely on the complement of the A arrows. -/
theorem topA_add_yBefore (dis : ∀ i j, X i ≠ Y j) (P : α ≃ β) :
    topA X Y P + yBefore X (Y ∘ P) = Fintype.card α := by
  have comp : (univ.filter fun i => (Y ∘ P) i < X i) =
      (univ.filter fun i => ¬ X i < Y (P i)) := by
    ext i
    have := dis i (P i)
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    omega
  rw [topA,yBefore,comp,card_filter_add_card_filter_not,card_univ]

/-- Printing the pairs after any enumeration of the X vertices gives
the same sign. Only the Y-before-X comparisons contribute. -/
theorem Planar.printed_enum (h : Planar X Y P) (ix : Function.Injective X)
    (iy : Function.Injective Y) (dis : ∀ i j, X i ≠ Y j)
    {m : ℕ} (e : Fin m ≃ α) :
    printed (X ∘ e) (Y ∘ P ∘ e) = (-1 : ℤ) ^ yBefore X (Y ∘ P) := by
  have planar (i j : Fin m) (ne : i ≠ j) := h (e i) (e j) (e.injective.ne ne)
  rw [printed_eq (ix.comp e.injective) (iy.comp (P.injective.comp e.injective))
    (fun i j => dis (e i) (P (e j))) planar,
    ← within_pairs (X := X ∘ e) (Y := Y ∘ P ∘ e) (fun i => dis (e i) (P (e i))),
    ← within_pairs (X := X) (Y := Y ∘ P) (fun i => dis i (P i))]
  exact e.prod_comp (fun i => orderSign (X i) (Y (P i)))

/-- The relative sign of two noncrossing matching lists is the sign
of the relative permutation of X vertices. The two Y-before-X counts
give the ratio without any order on the vertex names. -/
theorem relative_sign [DecidableEq α] (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j) (hp : Planar X Y P) (hq : Planar X Y Q) :
    (-1 : ℤ) ^ yBefore X (Y ∘ P) =
      (sign (relative P Q) : ℤ) * (-1) ^ yBefore X (Y ∘ Q) := by
  let e := Fintype.equivFin α
  have eq : (Y ∘ Q ∘ e.symm) ∘ (e.permCongr (relative P Q)) = Y ∘ P ∘ e.symm := by
    funext i
    simp [Equiv.permCongr_apply,relative]
  have formula := printed_perm (X ∘ e.symm) (Y ∘ Q ∘ e.symm) (e.permCongr (relative P Q))
  rwa [eq,sign_permCongr,hp.printed_enum ix iy dis,hq.printed_enum ix iy dis] at formula

/-- The sign identity for the two A counts, without connectivity.
The factor of minus one per X vertex accounts for reversing the
bottom arrow convention. -/
theorem arrow_sign [DecidableEq α] (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j) (hp : Planar X Y P) (hq : Planar X Y Q) :
    (-1 : ℤ) ^ (topA X Y P + bottomA X Y Q) =
      (sign (relative P Q) : ℤ) * (-1) ^ Fintype.card α := by
  have eq := relative_sign ix iy dis hp hq
  change (-1 : ℤ) ^ (topA X Y P + yBefore X (Y ∘ Q)) = _
  rw [← topA_add_yBefore dis P,pow_add,pow_add,eq]
  have sq : (sign (relative P Q) : ℤ) * (sign (relative P Q) : ℤ) = 1 := by
    rcases Int.units_eq_one_or (sign (relative P Q)) with e | e <;> simp [e]
  calc
    _ = ((sign (relative P Q) : ℤ) * (sign (relative P Q) : ℤ)) *
        ((-1) ^ topA X Y P * (-1) ^ yBefore X (Y ∘ Q)) := by rw [sq,one_mul]
    _ = _ := by ring

/-- On a single nonempty component the two A counts have opposite
parities. A fixed point of the relative permutation is allowed, so
this covers a repeated edge on two vertices. -/
theorem odd_of_cycle (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j) (hp : Planar X Y P) (hq : Planar X Y Q)
    (cy : (relative P Q).IsCycleOn Set.univ) (x : α) :
    Odd (topA X Y P + bottomA X Y Q) := by
  classical
  have eq := arrow_sign ix iy dis hp hq
  have sg := full_sign (σ := relative P Q) (by rwa [coe_univ]) x
  apply (neg_one_pow_eq_neg_one_iff_odd (show (-1 : ℤ) ≠ 1 by decide)).mp
  rw [eq,sg,Units.val_neg,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,
    neg_mul,← mul_pow]
  simp

/-- Equal componentwise A counts exclude a closed curve, including the
two copies of a repeated arc. -/
theorem ne_of_cycle (ix : Function.Injective X) (iy : Function.Injective Y)
    (dis : ∀ i j, X i ≠ Y j) (hp : Planar X Y P) (hq : Planar X Y Q)
    (cy : (relative P Q).IsCycleOn Set.univ) (x : α) :
    topA X Y P ≠ bottomA X Y Q := by
  intro same
  have odd := odd_of_cycle ix iy dis hp hq cy x
  rw [same,Nat.odd_iff] at odd
  omega

end SymFun.HookRibbon.Circular.Tours.LoopParity
