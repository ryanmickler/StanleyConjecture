import StanleyConj.HookRibbonLargeLinkHexagon
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Cyclic order by signed endpoint sums

This is a combinatorial proof of the annulus step of GPT Astra 6.3,
*Integral mixed differences for every hook by a shelling of the circular
complex*, `mixed_hook_tours.md` at `6a9e64d`, Theorem 7, §6, "Two disks"
and *A Boolean interval partition of the residual circular complex*,
`residual_tour.md` at `559f43b`, §5 (unpublished).

Charge a named input and follow the charge back along the exterior.
Endpoints of an inactive arc have opposite charges. For charges of
total zero the skew comparison sum is unchanged on removing all the
inactive arcs. This uses just local interval tests, even for nested
arcs. Opposite boundary orders negate the sum. Applying this to two
differences of point charges gives the cyclic order of three names.
-/

namespace SymFun.HookRibbon.Circular.Tours.LargeLink.Boundary

open Finset Hexagon

/-- Signed comparison in the linear order, with zero on the diagonal. -/
def cmp (x y : ℕ) : ℤ := if x < y then 1 else if y < x then -1 else 0

/-- Interchanging the two positions negates the signed comparison. -/
theorem skew (x y : ℕ) : cmp x y = -cmp y x := by
  unfold cmp
  split_ifs <;> omega

/-- The cyclic order of three points in a line closed into a circle. -/
def turn (x y z : ℕ) : ℤ := cmp x y + cmp y z + cmp z x

/-- Chords with distinct endpoints that do not interleave give equal
comparison differences at the two ends of the second chord. -/
theorem same_diff {x y u v : ℕ} (xu : x ≠ u) (xv : x ≠ v) (yu : y ≠ u) (yv : y ≠ v)
    (h : ((x < u ∧ u < y) ∨ (y < u ∧ u < x)) ↔ ((x < v ∧ v < y) ∨ (y < v ∧ v < x))) :
    cmp x u - cmp y u = cmp x v - cmp y v := by
  unfold cmp
  split_ifs <;> omega

/-- Boundary data after cutting the three diameters. `pos` locates the
six exterior strands by their names, and `arcs` indexes the remaining
arcs on this side. An inactive arc separates no two named ends.
Its comparison difference is constant on every other inactive arc. -/
structure Rim where
  pos : Input → ℕ
  arcs : Finset ℕ
  x : ℕ → ℕ
  y : ℕ → ℕ
  charge : (Input → ℤ) → ℕ → ℤ
  gap : ∀ i ∈ arcs, ∃ k, ∀ u, cmp (x i) (pos u) - cmp (y i) (pos u) = k
  planar : ∀ i ∈ arcs, ∀ j ∈ arcs,
    cmp (x i) (x j) - cmp (y i) (x j) = cmp (x i) (y j) - cmp (y i) (y j)

namespace Rim

variable (R : Rim) {w t : Input → ℤ}

/-- Sum a test function on the boundary with the given signed weights.
Each inactive arc contributes its weight times an endpoint difference. -/
def total (w : Input → ℤ) (f : ℕ → ℤ) : ℤ :=
  (∑ u, w u * f (R.pos u)) + ∑ i ∈ R.arcs, R.charge w i * (f (R.x i) - f (R.y i))

/-- The comparison with all endpoints is the same at the two ends of
each inactive arc. The six named ends contribute a common multiple of
the total charge, which is zero. -/
theorem inactive (ht : ∑ u, t u = 0) {i} (hi : i ∈ R.arcs) :
    R.total t (cmp (R.x i)) = R.total t (cmp (R.y i)) := by
  obtain ⟨k,hk⟩ := R.gap i hi
  unfold total
  congr 1
  · apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub, hk]
    rw [← sum_mul,ht,zero_mul]
  · apply sum_congr rfl
    intro j hj
    have := R.planar i hi j hj
    congr 1
    omega

/-- At the named ends an inactive arc contributes a constant to the field. -/
theorem constant (t : Input → ℤ) :
    ∃ k, ∀ u, R.total t (cmp (R.pos u)) =
      (∑ v, t v * cmp (R.pos u) (R.pos v)) + k := by
  let c := fun i => cmp (R.pos (false,0)) (R.x i) - cmp (R.pos (false,0)) (R.y i)
  refine ⟨∑ i ∈ R.arcs, R.charge t i * c i, fun u => ?_⟩
  unfold total
  congr 1
  apply sum_congr rfl
  intro i hi
  obtain ⟨k,hk⟩ := R.gap i hi
  congr 1
  unfold c
  rw [skew (R.pos u) _, skew (R.pos u) _, skew (R.pos (false,0)) _, skew (R.pos (false,0)) _]
  have := hk u
  have := hk (false,0)
  omega

/-- The skew comparison sum for two assignments of weights. -/
def area (w t : Input → ℤ) : ℤ := R.total w (fun x => R.total t (cmp x))

/-- All inactive arcs cancel when both assignments have total zero. -/
theorem cancel (hw : ∑ u, w u = 0) (ht : ∑ u, t u = 0) :
    R.area w t = ∑ u, w u * ∑ v, t v * cmp (R.pos u) (R.pos v) := by
  obtain ⟨k,hk⟩ := R.constant t
  unfold area
  rw [total, sum_eq_zero (s := R.arcs) (by
    intro i hi
    rw [R.inactive ht hi, sub_self, mul_zero]), add_zero]
  simp_rw [hk, mul_add]
  rw [sum_add_distrib, ← sum_mul, hw, zero_mul, add_zero]

end Rim

/-- Unit weight at one name and its opposite at another. -/
def diff (a b u : Input) : ℤ := (if a = u then 1 else 0) - (if b = u then 1 else 0)

/-- A difference of two point charges has total zero. -/
theorem diff_sum (a b : Input) : ∑ u, diff a b u = 0 := by
  simp [diff, sum_sub_distrib]

/-- Two differences based at the third point read the cyclic order
of the three names on this disk. -/
theorem Rim.area_diff (R : Rim) (a b c : Input) :
    R.area (diff a c) (diff b c) = turn (R.pos a) (R.pos b) (R.pos c) := by
  rw [R.cancel (diff_sum _ _) (diff_sum _ _)]
  have eval (x y : Input) (f : Input → ℤ) : (∑ u, diff x y u * f u) = f x - f y := by
    simp [diff, sub_mul, sum_sub_distrib, ite_mul]
  simp_rw [eval]
  have := skew (R.pos c) (R.pos c)
  unfold turn
  have := skew (R.pos c) (R.pos b)
  have := skew (R.pos a) (R.pos c)
  omega


/-- At the outside boundary, positions 0 and 1 are the two extra
positions and the remaining positions are physical. -/
structure Line where
  positions : Finset ℕ
  coord : ℕ → ℕ
  physical : ∀ i ∈ positions, 1 < coord i
  m : (Input → ℤ) → ℕ → ℤ
  a : (Input → ℤ) → ℤ
  b : (Input → ℤ) → ℤ

namespace Line

variable (L : Line)

/-- The outside evaluation, including the two extra positions. -/
def eval (w : Input → ℤ) (f : ℕ → ℤ) : ℤ :=
  L.a w * f 0 + L.b w * f 1 + ∑ i ∈ L.positions, L.m w i * f (L.coord i)

/-- The physical contribution to the comparison sum. -/
def physicalArea (w t : Input → ℤ) : ℤ :=
  ∑ i ∈ L.positions, L.m w i * ∑ j ∈ L.positions, L.m t j * cmp (L.coord i) (L.coord j)

/-- Total zero on the inside implies total zero on the outside when
the charged endpoints agree as measures. -/
theorem balance {R : Rim} (h : ∀ w f, R.total w f = L.eval w f)
    {w : Input → ℤ} (hw : ∑ u, w u = 0) :
    ∑ i ∈ L.positions, L.m w i = -(L.a w + L.b w) := by
  have e := h w (fun _ => 1)
  simp [Rim.total,eval,hw] at e
  omega

/-- The terms comparing physical and extra ends cancel. The only
correction is the signed comparison of the two extra positions. -/
theorem area_eq {R : Rim} (h : ∀ w f, R.total w f = L.eval w f)
    {w t : Input → ℤ} (hw : ∑ u, w u = 0) (ht : ∑ u, t u = 0) :
    R.area w t = L.physicalArea w t + L.a w * L.b t - L.b w * L.a t := by
  have low (j) (hj : j ≤ 1) : (∑ i ∈ L.positions, L.m t i * cmp j (L.coord i)) =
      -(L.a t + L.b t) := by
    rw [← L.balance h ht]
    exact sum_congr rfl fun i hi => by simp [cmp, hj.trans_lt (L.physical i hi)]
  have high : (∑ i ∈ L.positions, L.m w i * L.eval t (cmp (L.coord i))) =
      -(L.a w + L.b w) * (-L.a t - L.b t) + L.physicalArea w t := by
    rw [← L.balance h hw, sum_mul, physicalArea, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have c0 : cmp (L.coord i) 0 = -1 := by have := L.physical i hi; unfold cmp; split_ifs <;> omega
    have c1 : cmp (L.coord i) 1 = -1 := by have := L.physical i hi; unfold cmp; split_ifs <;> omega
    rw [eval, c0, c1]
    ring
  rw [Rim.area]
  simp_rw [h]
  rw [eval, high, eval, eval, low 0 (by decide), low 1 le_rfl]
  rw [show cmp 0 0 = 0 by rfl, show cmp 1 1 = 0 by rfl, show cmp 0 1 = 1 by rfl,
    show cmp 1 0 = -1 by rfl]
  ring

end Line

/-- The two outside lists have opposite physical orders and equal
charges at glued ends. Either each extra pair closes on its own side
or the two extra pairs close across the sides in reversed order. -/
structure Glued (R S : Rim) where
  left : Line
  right : Line
  first : ∀ w f, R.total w f = left.eval w f
  second : ∀ w f, S.total w f = right.eval w f
  same : left.positions = right.positions
  opposite : ∀ i ∈ left.positions, ∀ j ∈ left.positions,
    cmp (right.coord i) (right.coord j) = -cmp (left.coord i) (left.coord j)
  weight : ∀ w i, i ∈ left.positions → right.m w i = left.m w i
  extras : (∀ w, left.b w = -left.a w ∧ right.b w = -right.a w) ∨
    (∀ w, right.a w = left.b w ∧ right.b w = left.a w)

variable {R S : Rim}

/-- Gluing reverses the comparison sum in both conventions for the
extra pair. -/
theorem Glued.opposite_area (G : Glued R S) {w t : Input → ℤ}
    (hw : ∑ u, w u = 0) (ht : ∑ u, t u = 0) : S.area w t = -R.area w t := by
  have phys : G.right.physicalArea w t = -G.left.physicalArea w t := by
    rw [Line.physicalArea, Line.physicalArea, ← G.same, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [G.weight w i hi, ← mul_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [G.weight t j hj, G.opposite i hi j hj, mul_neg]
  rw [G.left.area_eq G.first hw ht, G.right.area_eq G.second hw ht, phys]
  rcases G.extras with e | e <;>
    rw [(e w).1,(e w).2,(e t).1,(e t).2] <;> ring

/-- **Annulus order.** For any three strand labels, local noncrossing
on the two sides and the endpoint gluing reverse their cyclic order. -/
theorem Glued.reverse (G : Glued R S) (a b c : Input) :
    turn (S.pos a) (S.pos b) (S.pos c) = -turn (R.pos a) (R.pos b) (R.pos c) := by
  rw [← R.area_diff, ← S.area_diff]
  exact G.opposite_area (diff_sum _ _) (diff_sum _ _)

end SymFun.HookRibbon.Circular.Tours.LargeLink.Boundary
