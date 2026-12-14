import StanleyConj.S6Gr36Standard

/-!
# The 35 straightening rules for the Plücker cone of Gr(3,6)

This module lists the 35 quadratic Plücker relations that form the first differential of the
resolution of the cone over Gr(3,6), and proves each of them by expanding determinants. It is
the second step of `notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2. The
notation R, S, Δ_J for the minors and φ : R → S is that of `S6Gr36Standard`.

**Notation.**
* The twenty increasing triples of labels are numbered 0, …, 19 in lexicographic order
  012, 013, …, 345, and `Gr36.lexCoord k` is the Plücker coordinate of the k-th triple. In this
  module p_k denotes the variable of `Gr36.lexCoord k`, and [abc] the minor in the columns
  a < b < c.
* A pair (i, j) of numbers stands for the monomial p_i p_j (`Gr36.product`). The pair is
  *incomparable* when neither triple is componentwise at most the other.
* For each k < 35, rule k consists of an incomparable pair (i, j) with i < j (`Gr36.lhs k`) and a
  signed list of comparable pairs (a, b) (`Gr36.rhs k`). The k-th quadric is
  q_k := p_i p_j − Σ ± p_a p_b (`Gr36.quad k`). It has coefficient 1 at the incomparable pair.
* The cost of a coordinate whose triple has label sum h is 144 − h² (`Gr36.cost`), and the cost
  of a monomial is the sum over its factors.

**Main results.**
* `Gr36.lhs_complete` and `Gr36.lhs_injective`: every incomparable pair i < j is the incomparable
  pair of exactly one rule k.
* `Gr36.rhs_good`: every pair on the right of a rule is comparable and has strictly smaller cost
  than the incomparable pair, so repeated replacement terminates.
* `Gr36.pull_quad`: each quadric lies in the kernel of φ, that is, in the cone ideal I.

The finite conditions are decided by evaluation in the Lean kernel, and the 35 identities are
proved by expanding the minors as polynomials in S. The checker `checks/check_gr36_schreyer.py`
recomputes the expansions from generic minors and compares them with this table
(`plucker_resolution.md`, §3).

**Sources.** `plucker_resolution.md`, §2, and
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §1 "Presentation and the
Schreyer criterion".
-/

noncomputable section

open MvPolynomial UnionCorr.S6

namespace Gr36

/-- The Plücker coordinates in the lexicographic order of their triples: the k-th entry is the
coordinate of the k-th triple among 012, 013, …, 345, counting from 0. -/
def lexCoord : Fin 20 → Col := ![
  .ap, .c (.A 2 0), .c (.A 2 1), .c (.A 2 2),
  .c (.A 1 0), .c (.A 1 1), .c (.A 1 2), .c (.B 2 0),
  .c (.B 1 0), .c (.B 0 0), .c (.A 0 0), .c (.A 0 1),
  .c (.A 0 2), .c (.B 2 1), .c (.B 1 1), .c (.B 0 1),
  .c (.B 2 2), .c (.B 1 2), .c (.B 0 2), .c .Bp]

/-- Different numbers give different coordinates. -/
theorem lexCoord_injective : Function.Injective lexCoord := by decide

/-- Every Plücker coordinate is the coordinate of the k-th triple for some k. -/
theorem lexCoord_surjective : Function.Surjective lexCoord := by decide

/-- A pair (i, j) of triple numbers, standing for the monomial p_i p_j. -/
abbrev Pair := Fin 20 × Fin 20

/-- The 35 incomparable pairs (i, j) with i < j, listed in increasing lexicographic order. Pair k
is the leading monomial of the k-th quadric. -/
def lhs : Fin 35 → Pair := ![
  (2, 4), (2, 10), (3, 4), (3, 5), (3, 7),
  (3, 10), (3, 11), (3, 13), (3, 16), (5, 10),
  (6, 7), (6, 10), (6, 11), (6, 13), (6, 16),
  (7, 10), (7, 11), (7, 12), (8, 10), (8, 11),
  (8, 12), (8, 13), (8, 16), (9, 10), (9, 11),
  (9, 12), (9, 13), (9, 14), (9, 16), (9, 17),
  (12, 13), (12, 16), (14, 16), (15, 16), (15, 17)]

/-- For each rule k, the signed list of comparable pairs on its right side. An entry (true, p)
contributes the product p with sign +, and (false, p) with sign −. -/
def rhs : Fin 35 → List (Bool × Pair) := ![
  [(true, 1, 5), (false, 0, 7)],
  [(true, 1, 11), (false, 0, 13)],
  [(true, 1, 6), (false, 0, 8)],
  [(true, 2, 6), (false, 0, 9)],
  [(true, 2, 8), (false, 1, 9)],
  [(true, 1, 12), (false, 0, 14)],
  [(true, 2, 12), (false, 0, 15)],
  [(true, 2, 14), (false, 1, 15)],
  [(true, 2, 17), (false, 1, 18), (true, 0, 19)],
  [(true, 4, 11), (false, 0, 16)],
  [(true, 5, 8), (false, 4, 9)],
  [(true, 4, 12), (false, 0, 17)],
  [(true, 5, 12), (false, 0, 18)],
  [(true, 5, 14), (false, 4, 15), (false, 0, 19)],
  [(true, 5, 17), (false, 4, 18)],
  [(true, 4, 13), (false, 1, 16)],
  [(true, 5, 13), (false, 2, 16)],
  [(true, 5, 14), (false, 4, 15), (false, 2, 17), (true, 1, 18), (false, 0, 19)],
  [(true, 4, 14), (false, 1, 17)],
  [(true, 5, 14), (false, 2, 17), (false, 0, 19)],
  [(true, 6, 14), (false, 3, 17)],
  [(true, 7, 14), (false, 1, 19)],
  [(true, 7, 17), (false, 4, 19)],
  [(true, 4, 15), (false, 1, 18), (true, 0, 19)],
  [(true, 5, 15), (false, 2, 18)],
  [(true, 6, 15), (false, 3, 18)],
  [(true, 7, 15), (false, 2, 19)],
  [(true, 8, 15), (false, 3, 19)],
  [(true, 7, 18), (false, 5, 19)],
  [(true, 8, 18), (false, 6, 19)],
  [(true, 11, 14), (false, 10, 15)],
  [(true, 11, 17), (false, 10, 18)],
  [(true, 13, 17), (false, 10, 19)],
  [(true, 13, 18), (false, 11, 19)],
  [(true, 14, 18), (false, 12, 19)]]

/-- The exponent vector of the monomial p_i p_j. -/
def pairExp (p : Pair) : Exp :=
  Finsupp.single (lexCoord p.1) 1 + Finsupp.single (lexCoord p.2) 1

/-- The monomial p_i p_j of R. -/
def product (p : Pair) : R := X (lexCoord p.1) * X (lexCoord p.2)

/-- The signed sum Σ ± p_a p_b of the pairs in a list, with signs as in `Gr36.rhs`. -/
def expansion : List (Bool × Pair) → R
  | [] => 0
  | (s, p) :: t => (if s then product p else -product p) + expansion t

/-- The k-th quadric q_k := p_i p_j − Σ ± p_a p_b, where (i, j) is the incomparable pair of rule
k and the sum is over its signed list of comparable pairs. It is a quadratic Plücker relation in
unsigned coordinates, with coefficient 1 at the incomparable pair. -/
def quad (k : Fin 35) : R := product (lhs k) - expansion (rhs k)

/-- The incomparable pair (i, j) of each rule has i < j, and its two triples are incomparable in
the componentwise order. -/
theorem lhs_bad : ∀ k, (lhs k).1 < (lhs k).2 ∧
    ¬ (∀ r, plT (lexCoord (lhs k).1) r ≤ plT (lexCoord (lhs k).2) r) ∧
    ¬ (∀ r, plT (lexCoord (lhs k).2) r ≤ plT (lexCoord (lhs k).1) r) := by decide

/-- Different rules have different incomparable pairs. -/
theorem lhs_injective : Function.Injective lhs := by decide

set_option maxHeartbeats 2000000 in
/-- For all i < j, either the triple i is componentwise at most the triple j, or (i, j) is the
incomparable pair of some rule. -/
theorem lhs_complete : ∀ i j : Fin 20, i < j →
    (∀ r, plT (lexCoord i) r ≤ plT (lexCoord j) r) ∨ ∃ k, lhs k = (i, j) := by decide

/-- The cost 144 − h² of a coordinate whose triple has label sum h (`Gr36.height`). Since
h ≤ 3 + 4 + 5 = 12, the subtraction is exact. Costs of monomials are additive, and
straightening strictly lowers them. -/
def cost (i : Col) : ℕ := 144 - height i ^ 2

/-- The cost of the monomial p_i p_j: the sum of the costs of its two coordinates. -/
def pairCost (p : Pair) := cost (lexCoord p.1) + cost (lexCoord p.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- In each pair (a, b) on the right of rule k, the triple a is componentwise at most the triple
b, and the cost of p_a p_b is strictly smaller than that of the incomparable pair. -/
theorem rhs_good : ∀ k, ∀ a ∈ rhs k,
    (∀ r, plT (lexCoord a.2.1) r ≤ plT (lexCoord a.2.2) r) ∧ pairCost a.2 < pairCost (lhs k) := by decide

/-- The image in S of a signed list of pairs: each pair (a, b) contributes the product of minors
[a][b] with its sign. -/
private def evaluated : List (Bool × Pair) → S
  | [] => 0
  | (s, p) :: t =>
    (if s then minor (lexCoord p.1) * minor (lexCoord p.2) else -(minor (lexCoord p.1) * minor (lexCoord p.2))) +
      evaluated t

/-- The map φ sends the signed sum of a list to the signed sum of the corresponding products of
minors. -/
private theorem pull_expansion (l : List (Bool × Pair)) : pull (expansion l) = evaluated l := by
  induction l with
  | nil => simp [expansion, evaluated]
  | cons a t ih =>
    rcases a with ⟨s, p⟩
    cases s <;> simp [expansion, evaluated, ih, product, show ∀ i, pull (X i) = minor i from aeval_X _]

/-- The image of the k-th quadric under φ is the product of the two minors of the incomparable
pair minus the image of the right side. -/
private theorem pull_quad_eq (k : Fin 35) : pull (quad k) =
    minor (lexCoord (lhs k).1) * minor (lexCoord (lhs k).2) - evaluated (rhs k) := by
  rw [quad, map_sub, pull_expansion, product, map_mul]
  simp only [pull, aeval_X]

set_option maxHeartbeats 3000000 in
/-- Rule 0: the identity
[014][023] = [013][024] − [012][034]
among unsigned minors, so that φ(q_0) = 0. The proof expands every minor in S. -/
private theorem pull_quad_0 : pull (quad 0) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 4 * bracket 0 2 3 -
    (bracket 0 1 3 * bracket 0 2 4 + (-(bracket 0 1 2 * bracket 0 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 1: the identity
[014][123] = [013][124] − [012][134]
among unsigned minors, so that φ(q_1) = 0. The proof expands every minor in S. -/
private theorem pull_quad_1 : pull (quad 1) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 4 * bracket 1 2 3 -
    (bracket 0 1 3 * bracket 1 2 4 + (-(bracket 0 1 2 * bracket 1 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 2: the identity
[015][023] = [013][025] − [012][035]
among unsigned minors, so that φ(q_2) = 0. The proof expands every minor in S. -/
private theorem pull_quad_2 : pull (quad 2) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 0 2 3 -
    (bracket 0 1 3 * bracket 0 2 5 + (-(bracket 0 1 2 * bracket 0 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 3: the identity
[015][024] = [014][025] − [012][045]
among unsigned minors, so that φ(q_3) = 0. The proof expands every minor in S. -/
private theorem pull_quad_3 : pull (quad 3) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 0 2 4 -
    (bracket 0 1 4 * bracket 0 2 5 + (-(bracket 0 1 2 * bracket 0 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 4: the identity
[015][034] = [014][035] − [013][045]
among unsigned minors, so that φ(q_4) = 0. The proof expands every minor in S. -/
private theorem pull_quad_4 : pull (quad 4) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 0 3 4 -
    (bracket 0 1 4 * bracket 0 3 5 + (-(bracket 0 1 3 * bracket 0 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 5: the identity
[015][123] = [013][125] − [012][135]
among unsigned minors, so that φ(q_5) = 0. The proof expands every minor in S. -/
private theorem pull_quad_5 : pull (quad 5) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 1 2 3 -
    (bracket 0 1 3 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 1 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 6: the identity
[015][124] = [014][125] − [012][145]
among unsigned minors, so that φ(q_6) = 0. The proof expands every minor in S. -/
private theorem pull_quad_6 : pull (quad 6) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 1 2 4 -
    (bracket 0 1 4 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 1 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 7: the identity
[015][134] = [014][135] − [013][145]
among unsigned minors, so that φ(q_7) = 0. The proof expands every minor in S. -/
private theorem pull_quad_7 : pull (quad 7) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 1 3 4 -
    (bracket 0 1 4 * bracket 1 3 5 + (-(bracket 0 1 3 * bracket 1 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 8: the identity
[015][234] = [014][235] − [013][245] + [012][345]
among unsigned minors, so that φ(q_8) = 0. The proof expands every minor in S. -/
private theorem pull_quad_8 : pull (quad 8) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 2 3 4 -
    (bracket 0 1 4 * bracket 2 3 5 + (-(bracket 0 1 3 * bracket 2 4 5) + (bracket 0 1 2 * bracket 3 4 5 + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 9: the identity
[024][123] = [023][124] − [012][234]
among unsigned minors, so that φ(q_9) = 0. The proof expands every minor in S. -/
private theorem pull_quad_9 : pull (quad 9) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 4 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 2 4 + (-(bracket 0 1 2 * bracket 2 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 10: the identity
[025][034] = [024][035] − [023][045]
among unsigned minors, so that φ(q_10) = 0. The proof expands every minor in S. -/
private theorem pull_quad_10 : pull (quad 10) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 0 3 4 -
    (bracket 0 2 4 * bracket 0 3 5 + (-(bracket 0 2 3 * bracket 0 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 11: the identity
[025][123] = [023][125] − [012][235]
among unsigned minors, so that φ(q_11) = 0. The proof expands every minor in S. -/
private theorem pull_quad_11 : pull (quad 11) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 2 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 12: the identity
[025][124] = [024][125] − [012][245]
among unsigned minors, so that φ(q_12) = 0. The proof expands every minor in S. -/
private theorem pull_quad_12 : pull (quad 12) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 13: the identity
[025][134] = [024][135] − [023][145] − [012][345]
among unsigned minors, so that φ(q_13) = 0. The proof expands every minor in S. -/
private theorem pull_quad_13 : pull (quad 13) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 1 3 4 -
    (bracket 0 2 4 * bracket 1 3 5 + (-(bracket 0 2 3 * bracket 1 4 5) + (-(bracket 0 1 2 * bracket 3 4 5) + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 14: the identity
[025][234] = [024][235] − [023][245]
among unsigned minors, so that φ(q_14) = 0. The proof expands every minor in S. -/
private theorem pull_quad_14 : pull (quad 14) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 2 3 4 -
    (bracket 0 2 4 * bracket 2 3 5 + (-(bracket 0 2 3 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 15: the identity
[034][123] = [023][134] − [013][234]
among unsigned minors, so that φ(q_15) = 0. The proof expands every minor in S. -/
private theorem pull_quad_15 : pull (quad 15) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 4 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 3 4 + (-(bracket 0 1 3 * bracket 2 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 16: the identity
[034][124] = [024][134] − [014][234]
among unsigned minors, so that φ(q_16) = 0. The proof expands every minor in S. -/
private theorem pull_quad_16 : pull (quad 16) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 4 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 3 4 + (-(bracket 0 1 4 * bracket 2 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 17: the identity
[034][125] = [024][135] − [023][145] − [014][235] + [013][245] − [012][345]
among unsigned minors, so that φ(q_17) = 0. The proof expands every minor in S. -/
private theorem pull_quad_17 : pull (quad 17) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 4 * bracket 1 2 5 -
    (bracket 0 2 4 * bracket 1 3 5 + (-(bracket 0 2 3 * bracket 1 4 5) + (-(bracket 0 1 4 * bracket 2 3 5) + (bracket 0 1 3 * bracket 2 4 5 + (-(bracket 0 1 2 * bracket 3 4 5) + 0))))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 18: the identity
[035][123] = [023][135] − [013][235]
among unsigned minors, so that φ(q_18) = 0. The proof expands every minor in S. -/
private theorem pull_quad_18 : pull (quad 18) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 3 5 + (-(bracket 0 1 3 * bracket 2 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 19: the identity
[035][124] = [024][135] − [014][235] − [012][345]
among unsigned minors, so that φ(q_19) = 0. The proof expands every minor in S. -/
private theorem pull_quad_19 : pull (quad 19) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 3 5 + (-(bracket 0 1 4 * bracket 2 3 5) + (-(bracket 0 1 2 * bracket 3 4 5) + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 20: the identity
[035][125] = [025][135] − [015][235]
among unsigned minors, so that φ(q_20) = 0. The proof expands every minor in S. -/
private theorem pull_quad_20 : pull (quad 20) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 2 5 -
    (bracket 0 2 5 * bracket 1 3 5 + (-(bracket 0 1 5 * bracket 2 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 21: the identity
[035][134] = [034][135] − [013][345]
among unsigned minors, so that φ(q_21) = 0. The proof expands every minor in S. -/
private theorem pull_quad_21 : pull (quad 21) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 3 4 -
    (bracket 0 3 4 * bracket 1 3 5 + (-(bracket 0 1 3 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 22: the identity
[035][234] = [034][235] − [023][345]
among unsigned minors, so that φ(q_22) = 0. The proof expands every minor in S. -/
private theorem pull_quad_22 : pull (quad 22) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 2 3 4 -
    (bracket 0 3 4 * bracket 2 3 5 + (-(bracket 0 2 3 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 23: the identity
[045][123] = [023][145] − [013][245] + [012][345]
among unsigned minors, so that φ(q_23) = 0. The proof expands every minor in S. -/
private theorem pull_quad_23 : pull (quad 23) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 4 5 + (-(bracket 0 1 3 * bracket 2 4 5) + (bracket 0 1 2 * bracket 3 4 5 + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 24: the identity
[045][124] = [024][145] − [014][245]
among unsigned minors, so that φ(q_24) = 0. The proof expands every minor in S. -/
private theorem pull_quad_24 : pull (quad 24) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 4 5 + (-(bracket 0 1 4 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 25: the identity
[045][125] = [025][145] − [015][245]
among unsigned minors, so that φ(q_25) = 0. The proof expands every minor in S. -/
private theorem pull_quad_25 : pull (quad 25) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 2 5 -
    (bracket 0 2 5 * bracket 1 4 5 + (-(bracket 0 1 5 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 26: the identity
[045][134] = [034][145] − [014][345]
among unsigned minors, so that φ(q_26) = 0. The proof expands every minor in S. -/
private theorem pull_quad_26 : pull (quad 26) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 3 4 -
    (bracket 0 3 4 * bracket 1 4 5 + (-(bracket 0 1 4 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 27: the identity
[045][135] = [035][145] − [015][345]
among unsigned minors, so that φ(q_27) = 0. The proof expands every minor in S. -/
private theorem pull_quad_27 : pull (quad 27) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 3 5 -
    (bracket 0 3 5 * bracket 1 4 5 + (-(bracket 0 1 5 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 28: the identity
[045][234] = [034][245] − [024][345]
among unsigned minors, so that φ(q_28) = 0. The proof expands every minor in S. -/
private theorem pull_quad_28 : pull (quad 28) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 2 3 4 -
    (bracket 0 3 4 * bracket 2 4 5 + (-(bracket 0 2 4 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 29: the identity
[045][235] = [035][245] − [025][345]
among unsigned minors, so that φ(q_29) = 0. The proof expands every minor in S. -/
private theorem pull_quad_29 : pull (quad 29) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 2 3 5 -
    (bracket 0 3 5 * bracket 2 4 5 + (-(bracket 0 2 5 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 30: the identity
[125][134] = [124][135] − [123][145]
among unsigned minors, so that φ(q_30) = 0. The proof expands every minor in S. -/
private theorem pull_quad_30 : pull (quad 30) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 2 5 * bracket 1 3 4 -
    (bracket 1 2 4 * bracket 1 3 5 + (-(bracket 1 2 3 * bracket 1 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 31: the identity
[125][234] = [124][235] − [123][245]
among unsigned minors, so that φ(q_31) = 0. The proof expands every minor in S. -/
private theorem pull_quad_31 : pull (quad 31) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 2 5 * bracket 2 3 4 -
    (bracket 1 2 4 * bracket 2 3 5 + (-(bracket 1 2 3 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 32: the identity
[135][234] = [134][235] − [123][345]
among unsigned minors, so that φ(q_32) = 0. The proof expands every minor in S. -/
private theorem pull_quad_32 : pull (quad 32) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 3 5 * bracket 2 3 4 -
    (bracket 1 3 4 * bracket 2 3 5 + (-(bracket 1 2 3 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 33: the identity
[145][234] = [134][245] − [124][345]
among unsigned minors, so that φ(q_33) = 0. The proof expands every minor in S. -/
private theorem pull_quad_33 : pull (quad 33) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 4 5 * bracket 2 3 4 -
    (bracket 1 3 4 * bracket 2 4 5 + (-(bracket 1 2 4 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- Rule 34: the identity
[145][235] = [135][245] − [125][345]
among unsigned minors, so that φ(q_34) = 0. The proof expands every minor in S. -/
private theorem pull_quad_34 : pull (quad 34) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 4 5 * bracket 2 3 5 -
    (bracket 1 3 5 * bracket 2 4 5 + (-(bracket 1 2 5 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

/-- Each of the 35 quadrics lies in the kernel of φ, the cone ideal I. By
`Gr36.mem_coneIdeal_iff` it vanishes on every decomposable vector. -/
theorem pull_quad (k : Fin 35) : pull (quad k) = 0 := by
  fin_cases k
  · exact pull_quad_0
  · exact pull_quad_1
  · exact pull_quad_2
  · exact pull_quad_3
  · exact pull_quad_4
  · exact pull_quad_5
  · exact pull_quad_6
  · exact pull_quad_7
  · exact pull_quad_8
  · exact pull_quad_9
  · exact pull_quad_10
  · exact pull_quad_11
  · exact pull_quad_12
  · exact pull_quad_13
  · exact pull_quad_14
  · exact pull_quad_15
  · exact pull_quad_16
  · exact pull_quad_17
  · exact pull_quad_18
  · exact pull_quad_19
  · exact pull_quad_20
  · exact pull_quad_21
  · exact pull_quad_22
  · exact pull_quad_23
  · exact pull_quad_24
  · exact pull_quad_25
  · exact pull_quad_26
  · exact pull_quad_27
  · exact pull_quad_28
  · exact pull_quad_29
  · exact pull_quad_30
  · exact pull_quad_31
  · exact pull_quad_32
  · exact pull_quad_33
  · exact pull_quad_34


end Gr36
