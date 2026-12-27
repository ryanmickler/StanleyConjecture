import StanleyConj.HookRibbonLargeLinkBoundary

/-!
# Identifying the two half turns across the annulus

The last step of the two-disk argument in GPT Astra 6.3, *Integral mixed
differences for every hook by a shelling of the circular complex*,
`mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6, and *A Boolean interval
partition of the residual circular complex*, `residual_tour.md` at
`559f43b`, §5 (unpublished). Only the turns of two inputs and one
output, and the opposite triples, are needed. Each output is opposite
its input in the order of the six ends.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Boundary

open Hexagon

/-- Positions of the three inputs in the cyclic order starting at input zero. -/
def pin (i : Fin 3) := 2*i.val

/-- Positions of the three diametrically opposite outputs. -/
def pout (i : Fin 3) := (2*i.val+3)%6

/-- The names of the incoming ends on side `s` are `(s,i)` and those of
the outgoing ends are given by the first return `r`. These two families
of cyclic comparisons express the local order of the diameters. -/
structure Diameters (R : Rim) (r : Input → Input) (s : Bool) : Prop where
  xxy : ∀ i j k,
    turn (R.pos (s,i)) (R.pos (s,j)) (R.pos (r (s,k))) = turn (pin i) (pin j) (pout k)
  yyx : ∀ i j k,
    turn (R.pos (r (s,i))) (R.pos (r (s,j))) (R.pos (s,k)) = turn (pout i) (pout j) (pin k)

/-- Read a map on three letters from its values. -/
private def lookup (a b c i : Fin 3) : Fin 3 :=
  if i = 0 then a else if i = 1 then b else c

/-- Nine turn comparisons force two maps on the three letters to be
one and the same reflection. No classification of ambient matchings
or assumption of an involution of the six ends is used. -/
private theorem nine (f g : Fin 3 → Fin 3) (inj : Function.Injective f)
    (inj' : Function.Injective g)
    (compare : ∀ i j,
      turn (pout i) (pout (Hexagon.next i)) (pin (f j)) =
        -turn (pin (g i)) (pin (g (Hexagon.next i))) (pout j)) :
    ∃ k : Fin 3, ∀ i, f i = (reflect k (false,i)).2 ∧ g i = (reflect k (true,i)).2 := by
  have test : ∀ a b c d e l : Fin 3,
      a ≠ b → a ≠ c → b ≠ c → d ≠ e → d ≠ l → e ≠ l →
      (∀ i j, turn (pout i) (pout (Hexagon.next i)) (pin (lookup a b c j)) =
        -turn (pin (lookup d e l i)) (pin (lookup d e l (Hexagon.next i))) (pout j)) →
      ∃ k : Fin 3, ∀ i, lookup a b c i = (reflect k (false,i)).2 ∧
        lookup d e l i = (reflect k (true,i)).2 := by decide +kernel
  have eq (h : Fin 3 → Fin 3) : lookup (h 0) (h 1) (h 2) = h := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> rfl
  have t := test (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj'.ne (by decide)) (inj'.ne (by decide)) (inj'.ne (by decide))
  rw [eq f,eq g] at t
  exact t compare

/-- The two outside connections reverse cyclic order and cancel the
two half turns. The same reflection parameter is forced on both sides. -/
theorem Glued.reflect_eq {R S : Rim} (G : Glued R S) {r : Input → Input}
    (between : ∀ u, (r u).1 ≠ u.1) (inj : Function.Injective r)
    (left : Diameters R r false) (right : Diameters S r true) :
    ∃ k, r = reflect k := by
  let f := fun i => (r (false,i)).2
  let g := fun i => (r (true,i)).2
  have l (i) : r (false,i) = (true,f i) :=
    Prod.ext (Bool.eq_true_of_not_eq_false (between (false,i))) rfl
  have m (i) : r (true,i) = (false,g i) :=
    Prod.ext (Bool.eq_false_iff.mpr (between (true,i))) rfl
  have fi : Function.Injective f := fun i j e =>
    (Prod.mk.inj (inj (by rw [l i,l j,e]))).2
  have gi : Function.Injective g := fun i j e =>
    (Prod.mk.inj (inj (by rw [m i,m j,e]))).2
  have h (i j) := G.reverse (r (true,i)) (r (true,Hexagon.next i)) (r (false,j))
  obtain ⟨k,hk⟩ := nine f g fi gi (by
    intro i j
    rw [← right.yyx, ← left.xxy]
    have e := h i j
    rw [l j,m i,m (Hexagon.next i)] at e
    rw [l j,m i,m (Hexagon.next i)]
    exact e)
  refine ⟨k,?_⟩
  funext u
  rcases u with ⟨_ | _,i⟩
  · rw [l]; exact Prod.ext rfl (hk i).1
  · rw [m]; exact Prod.ext rfl (hk i).2

end SymFun.HookRibbon.Circular.Tours.LargeLink.Boundary
