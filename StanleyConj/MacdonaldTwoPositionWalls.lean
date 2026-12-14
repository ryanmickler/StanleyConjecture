import Mathlib.Algebra.BigOperators.Field
import StanleyConj.MacdonaldCrossingWindowSum
import StanleyConj.MacdonaldJointWall

/-!
# The two-position formulas from one crossing sum

This module evaluates the two board expressions of the two-position board, the right sides of
(11) and (12) in the route-face note cited below, in terms of the window values at the crossing
boxes, `MacdonaldFlow.Wall.Crossing.two_position`. It also proves the scalar identities that
cancel the double poles, `MacdonaldFlow.Wall.Crossing.double_pole_cancel`.

**The two-position board.** The board has two copies of the n sink labels as rows and two
copies of the n source labels as columns. With M_{ij} := Z_i X_j, its blocks have entries M,
s M and M, and the fourth block is forbidden. The boxes of the block s M are the crossing
boxes, and s is the crossing parameter. The note puts z := t/q, η := 1 − z and u := t⁻¹. In
this module z and u are arbitrary elements of a field K, η := 1 − z, x(m) := η m/(1 − m) and
Ω(m) := 1 + x(m) = (1 − z m)/(1 − m). For a triangulation Δ the crossing function F_Δ(s) is
the sum, over the faces G using a crossing box, of η^{c(G)−1} ∏_{P ∈ G} x_P(s), where c(G) is
the number of components of G and x_P(s) := x(m_P(s)) for the monomial m_P(s) of the box P
with the crossing block scaled by s. For n ≥ 2 the route-face note (Corollary in §4) expresses
the normalized kernels of the words e₂ and e₁² on this board as

  K_{e₂} = K (K − z^{n−1}) − F_Δ(z)/z,  K_{e₁²} = K² + (u − 1)(F_Δ(u) − F_Δ(z))/(u − z),

where K is the normalized kernel of e₁. That corollary has a written proof. Section 5 of the
note records exact rational checks of (11) and (12) against the operators at one numerical
point (`sage -python -B tools/bdd_route_faces.py` in the research checkout). It is not proved
in Lean. The wall note, §2, writes K = ∑_j P_j = ∑_i Q_i with the column and row products P_j
and Q_i, by Lemma `lem:residues` of the manuscript, and then K² = ∑_{i,j} P_j Q_i.

**Lean form.** For a value s of the crossing parameter, the crossing function
F(s) := Σ_C(s)/(1 − z) (`MacdonaldFlow.Wall.Crossing.crossing A C f z v s`) is the crossing sum
Σ_C(s) of `MacdonaldWallInterpolation` with η = 1 − z, divided by η. It plays the role of
F_Δ(s). The window values w_e are those of `MacdonaldFlow.Wall.Crossing.windowValue` for the
data `MacdonaldFlow.Wall.Crossing.Data A C f (1 − z) v` of `MacdonaldCrossingWindowSum`. At the
crossing box (i, j) of the two-position board w_e is P_j Q_i.

**Main results.**

* `MacdonaldFlow.Wall.Crossing.two_position`: given the data and scalars u, d, k with
  k² = ∑_e w_e, under nonvanishing hypotheses,
  k (k − d) − F(z)/z = ∑_e w_e (1 − v_e)/(1 − z v_e) − d k and
  k² + (u − 1)(F(u) − F(z))/(u − z) = ∑_e w_e (1 − z u v_e)(1 − v_e)/((1 − u v_e)(1 − z v_e)).
  With k = K and d = z^{n−1} these are the two formulas (6) of the wall note,
  K_{e₂} = ∑ P_j Q_i/Ω(M_{ij}) − z^{n−1} K and K_{e₁²} = ∑ P_j Q_i Ω(u M_{ij})/Ω(M_{ij}), for
  the board expressions on the right of (11) and (12).
* `MacdonaldFlow.Wall.Crossing.double_pole_cancel`: W² − W² x(z)/z = 0 and
  W² + (u − 1)(W² x(u) − W² x(z))/(u − z) = 0. By (5) of the wall note the coefficient of the
  double pole of F_Δ(s) at M_{ij} = 1 is W² x(s), and that of K² is W², where W is the product
  of Ω(M_e) over the boxes e ≠ (i, j) in row i and column j of M. These identities give the
  cancellation of the double poles in (11) and (12).

**Scope.** The hypothesis k² = ∑_e w_e and the data of `MacdonaldCrossingWindowSum` are explicit.
Identifying the two expressions with the operators of e₂ and e₁² requires the Corollary of the
route-face note, which is not in Lean.

**Sources.** Equations (5)–(6) in §2 of the note *Wall factorization on a single route
triangulation*, `bdd_route_walls.md` (commit `b0e09dd`), and the Corollary, equations
(11)–(12), in §4 of the note *The kernel on each open face of a route triangulation*,
`bdd_route_faces.md` (commit `6a0db2d`). Both notes are on the unpushed branch
`codex/bdd-circular-lattice`. On this branch the subsection "One integral triangulation" of
§3, "Wall restrictions", in `notes/inprogress/macdonald_flow_polytope/construction_record.md`
records the Lean results.
-/

noncomputable section

open Finset

namespace MacdonaldFlow.Wall

namespace Crossing

variable {E K : Type} [Fintype E] [DecidableEq E] [Field K]

/-- The crossing function F(s): the crossing sum with η = 1 − z at the crossing parameter s,
divided by 1 − z. It plays the role of F_Δ(s) in (11)–(12) of the note `bdd_route_faces.md`, §4
(unpushed branch `codex/bdd-circular-lattice`, commit `6a0db2d`). The formulas use it at s = z
and s = u. -/
def crossing (A : Finset (Finset E)) (C : Finset E) (f : Finset E → K)
    (z : K) (v : E → K) (t : K) : K :=
  crossingSum A C f (1-z) v t / (1-z)

/-- Given the data `Data A C f (1 − z) v` with 1 − z ≠ 0, v_e ≠ 0 for all boxes, distinct values
on C, v_e ≠ 1 off C and s v_e ≠ 1 on C, the crossing function satisfies
F(s) = ∑_{e ∈ C} w_e x(s v_e), where w_e is the window value at e. The division by 1 − z
removes the factor η of `crossingSum_eq`. -/
theorem crossing_eq {A : Finset (Finset E)} {C : Finset E} {f : Finset E → K}
    {z : K} {v : E → K} (data : Data A C f (1-z) v) (hη : 1-z ≠ 0)
    (hv : ∀ e, v e ≠ 0) (hinj : Set.InjOn v ↑C) (hd : ∀ e ∉ C, v e ≠ 1)
    (t : K) (ht : ∀ e ∈ C, t * v e ≠ 1) :
    crossing A C f z v t =
      ∑ e ∈ C.attach, windowValue C (1-z) v e.val (data.board e e.property) *
        series (1-z) (v e.val) t := by
  rw [crossing, crossingSum_eq data hv hinj hd t ht, mul_div_cancel_left₀ _ hη]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Two scalar identities for arbitrary W, assuming z ≠ 0, 1 − z ≠ 0, 1 − u ≠ 0 and u − z ≠ 0:
W² − W² x(z)/z = 0 and W² + (u − 1)(W² x(u) − W² x(z))/(u − z) = 0, with x(m) = (1 − z) m/(1 − m).
By (5) in §2 of the note `bdd_route_walls.md` (unpushed branch `codex/bdd-circular-lattice`,
commit `b0e09dd`), the double pole of F_Δ(s) at a diagonal wall has coefficient W² x(s) and that
of K² has coefficient W². These identities show that the double poles cancel in (11) and
(12). -/
theorem double_pole_cancel {z u : K} (hz : z ≠ 0) (hη : 1-z ≠ 0)
    (hu : 1-u ≠ 0) (huz : u-z ≠ 0) (W : K) :
    W^2 - W^2 * series (1-z) z 1 / z = 0 ∧
    W^2 + (u-1) * (W^2 * series (1-z) u 1 - W^2 * series (1-z) z 1) / (u-z) = 0 := by
  simp only [series, one_mul]
  constructor <;> field_simp <;> ring

/-- The two scalar evaluations that remove the crossing variable. If z ≠ 0, u − z ≠ 0,
1 − z m ≠ 0 and 1 − u m ≠ 0, then 1 − x(z m)/z = (1 − m)/(1 − z m), which is 1/Ω(m), and
1 + (u − 1)(x(u m) − x(z m))/(u − z) = (1 − z u m)(1 − m)/((1 − u m)(1 − z m)), which is
Ω(u m)/Ω(m). -/
theorem two_ratios {z u m : K} (hz : z ≠ 0) (huz : u-z ≠ 0)
    (hzm : 1-z*m ≠ 0) (hum : 1-u*m ≠ 0) :
    1 - series (1-z) m z / z = (1-m)/(1-z*m) ∧
    1 + (u-1) * (series (1-z) m u - series (1-z) m z) / (u-z) =
      (1-z*(u*m))*(1-m)/((1-u*m)*(1-z*m)) := by
  unfold series
  constructor <;> field_simp <;> ring

/-- The two formulas (6) in §2 of the note `bdd_route_walls.md` (unpushed branch
`codex/bdd-circular-lattice`, commit `b0e09dd`), for the board expressions on the right of (11)
and (12) of the route-face note. Let `Data A C f (1 − z) v` be given with 1 − z ≠ 0, v_e ≠ 0
for all boxes, distinct values on C and v_e ≠ 1 off C. Let z ≠ 0, u − z ≠ 0, z v_e ≠ 1 and
u v_e ≠ 1 on C, and let k satisfy k² = ∑_e w_e, where w_e is the window value at e and F is
the crossing function. Then

  k (k − d) − F(z)/z = ∑_e w_e (1 − v_e)/(1 − z v_e) − d k,
  k² + (u − 1)(F(u) − F(z))/(u − z) = ∑_e w_e (1 − z u v_e)(1 − v_e)/((1 − u v_e)(1 − z v_e)).

In the note d = z^{n−1}, k = K and w_e = P_j Q_i at the crossing box e = (i, j). The proof
substitutes `crossing_eq` and `two_ratios`. -/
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
