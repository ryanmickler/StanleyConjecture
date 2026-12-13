import Mathlib.Algebra.BigOperators.Field
import StanleyConj.MacdonaldBoardKernel
import StanleyConj.MacdonaldJointWall

/-!
# Two-position kernels from a single crossing sum

*Wall factorization on a single route triangulation*,
`b0e09dd:notes/bdd_route_walls.md`, §2, (5)–(6), and
*The kernel on each open face of a route triangulation*,
`6a0db2d:notes/bdd_route_faces.md`, §4, (11)–(12).
We evaluate the two expressions defined there from a forest polynomial.
The complete-board residue sum enters as the scalar K. The normalization
hypothesis is the equality K² = ∑ PⱼQᵢ. These are identities of the
board expressions, independent of the open operator comparison.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Crossing

variable {E K : Type} [Fintype E] [DecidableEq E] [Field K]

/-- Positive crossing part divided by η. The same function is used at z
for a single two-position block and at u,z for two singleton blocks. -/
def crossing (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (z : K) (v : E → K) (t : K) : K :=
  crossingSum A C f (1-z) v t / (1-z)

/-- The normalization removes exactly the factor η of the star formula. -/
theorem crossing_eq {A : Finset (Finset E)} {C : Finset E} {f : Finset E → K}
    {z : K} {v : E → K} (data : Data A C f (1-z) v) (hη : 1-z ≠ 0)
    (hv : ∀ e, v e ≠ 0) (hinj : Set.InjOn v ↑C) (hd : ∀ e ∉ C, v e ≠ 1)
    (t : K) (ht : ∀ e ∈ C, t * v e ≠ 1) :
    crossing A C f z v t =
      ∑ e ∈ C.attach, windowValue C (1-z) v e.val (data.board e e.property) *
        series (1-z) (v e.val) t := by
  rw [crossing, crossingSum_eq data hv hinj hd t ht, mul_div_cancel_left₀ _ hη]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- The double-pole terms of both board expressions vanish by the
joint-wall factor of (5), including the correction in the divided difference. -/
theorem double_pole_cancel {z u : K} (hz : z ≠ 0) (hη : 1-z ≠ 0)
    (hu : 1-u ≠ 0) (huz : u-z ≠ 0) (W : K) :
    W^2 - W^2 * series (1-z) z 1 / z = 0 ∧
    W^2 + (u-1) * (W^2 * series (1-z) u 1 - W^2 * series (1-z) z 1) / (u-z) = 0 := by
  simp only [series, one_mul]
  constructor <;> field_simp <;> ring

/-- The two scalar evaluations that remove the crossing variable.
The displayed fractions are 1/Ω(m) and Ω(um)/Ω(m), respectively. -/
theorem two_ratios {z u m : K} (hz : z ≠ 0) (huz : u-z ≠ 0)
    (hzm : 1-z*m ≠ 0) (hum : 1-u*m ≠ 0) :
    1 - series (1-z) m z / z = (1-m)/(1-z*m) ∧
    1 + (u-1) * (series (1-z) m u - series (1-z) m z) / (u-z) =
      (1-z*(u*m))*(1-m)/((1-u*m)*(1-z*m)) := by
  unfold series
  constructor <;> field_simp <;> ring

/-- Both formulas (6) at once, in the per-crossing window weights.
The additional scalar d is z^(n−1) for n rows. At a repeated alphabet
the window at (i,j) consists of the factors of Pⱼ and Qᵢ. -/
theorem two_position {A : Finset (Finset E)} {C : Finset E} {f : Finset E → K}
    {z : K} {v : E → K} (data : Data A C f (1-z) v) (hη : 1-z ≠ 0)
    (hv : ∀ e, v e ≠ 0) (hinj : Set.InjOn v ↑C) (hd : ∀ e ∉ C, v e ≠ 1)
    (u d k : K) (hz : z ≠ 0) (huz : u-z ≠ 0)
    (hzv : ∀ e ∈ C, z * v e ≠ 1) (huv : ∀ e ∈ C, u * v e ≠ 1)
    (hk : k^2 = ∑ e ∈ C.attach, windowValue C (1-z) v e.val (data.board e e.property)) :
    let F := crossing A C f z v
    let w := fun e : ↥C => windowValue C (1-z) v e.val (data.board e e.property)
    k * (k-d) - F z / z = (∑ e ∈ C.attach, w e * ((1-v e)/(1-z*v e))) - d*k ∧
    k^2 + (u-1) * (F u - F z) / (u-z) =
      ∑ e ∈ C.attach, w e * ((1-z*(u*v e))*(1-v e)/((1-u*v e)*(1-z*v e))) := by
  dsimp only
  have hrat (e : ↥C) := two_ratios hz huz
    (sub_ne_zero.mpr (hzv e e.property).symm) (sub_ne_zero.mpr (huv e e.property).symm)
  rw [crossing_eq data hη hv hinj hd z hzv, crossing_eq data hη hv hinj hd u huv]
  constructor
  · rw [show k * (k-d) = k^2 - d*k by ring, sub_right_comm, hk, sum_div, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun e _ => ?_
    rw [← (hrat e).1]
    ring
  · rw [hk, ← sum_sub_distrib, mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [← (hrat e).2]
    ring

end Crossing

end MacdonaldFlow.Wall
