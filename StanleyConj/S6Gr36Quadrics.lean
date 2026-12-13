import StanleyConj.S6Gr36Standard

/-!
# The 35 straightening rules for Gr(3,6)

Triple indices are zero-based in lexicographic order. Each rule expresses an
incomparable pair as a signed sum of standard products of the same content.
The finite table is checked below in Lean, including the determinant identities.
-/

noncomputable section

open MvPolynomial UnionCorr.S6

namespace Gr36

/-- The lexicographic list 012, 013, …, 345 as indices of the matrix chart. -/
def col : Fin 20 → Col := ![
  .ap, .c (.A 2 0), .c (.A 2 1), .c (.A 2 2),
  .c (.A 1 0), .c (.A 1 1), .c (.A 1 2), .c (.B 2 0),
  .c (.B 1 0), .c (.B 0 0), .c (.A 0 0), .c (.A 0 1),
  .c (.A 0 2), .c (.B 2 1), .c (.B 1 1), .c (.B 0 1),
  .c (.B 2 2), .c (.B 1 2), .c (.B 0 2), .c .Bp]

/-- The twenty entries in the list are distinct. -/
theorem col_injective : Function.Injective col := by decide

/-- Every chart coordinate occurs in the list. -/
theorem col_surjective : Function.Surjective col := by decide

/-- A product of two Plücker variables specified by their indices. -/
abbrev Pair := Fin 20 × Fin 20

/-- The leading pairs, in increasing lexicographic order. -/
def lhs : Fin 35 → Pair := ![
  (2, 4), (2, 10), (3, 4), (3, 5), (3, 7),
  (3, 10), (3, 11), (3, 13), (3, 16), (5, 10),
  (6, 7), (6, 10), (6, 11), (6, 13), (6, 16),
  (7, 10), (7, 11), (7, 12), (8, 10), (8, 11),
  (8, 12), (8, 13), (8, 16), (9, 10), (9, 11),
  (9, 12), (9, 13), (9, 14), (9, 16), (9, 17),
  (12, 13), (12, 16), (14, 16), (15, 16), (15, 17)]

/-- The signed standard products. True denotes a positive term. -/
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

/-- The exponent of a two-column monomial. -/
def pairExp (p : Pair) : Exp :=
  Finsupp.single (col p.1) 1 + Finsupp.single (col p.2) 1

/-- The monomial for a pair of triples. -/
def product (p : Pair) : R := X (col p.1) * X (col p.2)

/-- A signed sum of two-column monomials. -/
def expansion : List (Bool × Pair) → R
  | [] => 0
  | (s, p) :: t => (if s then product p else -product p) + expansion t

/-- A monic quadratic Plücker relation in unsigned coordinates. -/
def quad (k : Fin 35) : R := product (lhs k) - expansion (rhs k)

/-- The leading pairs are ordered and incomparable. -/
theorem lhs_bad : ∀ k, (lhs k).1 < (lhs k).2 ∧
    ¬ (∀ r, plT (col (lhs k).1) r ≤ plT (col (lhs k).2) r) ∧
    ¬ (∀ r, plT (col (lhs k).2) r ≤ plT (col (lhs k).1) r) := by decide

/-- The leading pair identifies the relation. -/
theorem lhs_injective : Function.Injective lhs := by decide

set_option maxHeartbeats 2000000 in
/-- Every ordered pair that fails the chain condition has a rule. -/
theorem lhs_complete : ∀ i j : Fin 20, i < j →
    (∀ r, plT (col i) r ≤ plT (col j) r) ∨ ∃ k, lhs k = (i, j) := by decide

/-- A nonnegative additive weight for termination of straightening. -/
def cost (i : Col) : ℕ := 144 - height i ^ 2

/-- The cost of a pair of columns. -/
def pairCost (p : Pair) := cost (col p.1) + cost (col p.2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- All right-hand products are standard and strictly decrease the cost. -/
theorem rhs_good : ∀ k, ∀ a ∈ rhs k,
    (∀ r, plT (col a.2.1) r ≤ plT (col a.2.2) r) ∧ pairCost a.2 < pairCost (lhs k) := by decide

/-- The signed list of products interpreted in the matrix coordinate ring. -/
private def evaluated : List (Bool × Pair) → S
  | [] => 0
  | (s, p) :: t =>
    (if s then minor (col p.1) * minor (col p.2) else -(minor (col p.1) * minor (col p.2))) +
      evaluated t

/-- Substitution of the minors into a signed sum. -/
private theorem pull_expansion (l : List (Bool × Pair)) : pull (expansion l) = evaluated l := by
  induction l with
  | nil => simp [expansion, evaluated]
  | cons a t ih =>
    rcases a with ⟨s, p⟩
    cases s <;> simp [expansion, evaluated, ih, product, show ∀ i, pull (X i) = minor i from aeval_X _]

/-- Substitution into one of the 35 relations. -/
private theorem pull_quad_eq (k : Fin 35) : pull (quad k) =
    minor (col (lhs k).1) * minor (col (lhs k).2) - evaluated (rhs k) := by
  rw [quad, map_sub, pull_expansion, product, map_mul]
  simp only [pull, aeval_X]

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 0. -/
private theorem pull_quad_0 : pull (quad 0) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 4 * bracket 0 2 3 -
    (bracket 0 1 3 * bracket 0 2 4 + (-(bracket 0 1 2 * bracket 0 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 1. -/
private theorem pull_quad_1 : pull (quad 1) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 4 * bracket 1 2 3 -
    (bracket 0 1 3 * bracket 1 2 4 + (-(bracket 0 1 2 * bracket 1 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 2. -/
private theorem pull_quad_2 : pull (quad 2) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 0 2 3 -
    (bracket 0 1 3 * bracket 0 2 5 + (-(bracket 0 1 2 * bracket 0 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 3. -/
private theorem pull_quad_3 : pull (quad 3) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 0 2 4 -
    (bracket 0 1 4 * bracket 0 2 5 + (-(bracket 0 1 2 * bracket 0 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 4. -/
private theorem pull_quad_4 : pull (quad 4) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 0 3 4 -
    (bracket 0 1 4 * bracket 0 3 5 + (-(bracket 0 1 3 * bracket 0 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 5. -/
private theorem pull_quad_5 : pull (quad 5) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 1 2 3 -
    (bracket 0 1 3 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 1 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 6. -/
private theorem pull_quad_6 : pull (quad 6) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 1 2 4 -
    (bracket 0 1 4 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 1 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 7. -/
private theorem pull_quad_7 : pull (quad 7) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 1 3 4 -
    (bracket 0 1 4 * bracket 1 3 5 + (-(bracket 0 1 3 * bracket 1 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 8. -/
private theorem pull_quad_8 : pull (quad 8) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 1 5 * bracket 2 3 4 -
    (bracket 0 1 4 * bracket 2 3 5 + (-(bracket 0 1 3 * bracket 2 4 5) + (bracket 0 1 2 * bracket 3 4 5 + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 9. -/
private theorem pull_quad_9 : pull (quad 9) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 4 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 2 4 + (-(bracket 0 1 2 * bracket 2 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 10. -/
private theorem pull_quad_10 : pull (quad 10) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 0 3 4 -
    (bracket 0 2 4 * bracket 0 3 5 + (-(bracket 0 2 3 * bracket 0 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 11. -/
private theorem pull_quad_11 : pull (quad 11) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 2 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 12. -/
private theorem pull_quad_12 : pull (quad 12) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 2 5 + (-(bracket 0 1 2 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 13. -/
private theorem pull_quad_13 : pull (quad 13) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 1 3 4 -
    (bracket 0 2 4 * bracket 1 3 5 + (-(bracket 0 2 3 * bracket 1 4 5) + (-(bracket 0 1 2 * bracket 3 4 5) + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 14. -/
private theorem pull_quad_14 : pull (quad 14) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 2 5 * bracket 2 3 4 -
    (bracket 0 2 4 * bracket 2 3 5 + (-(bracket 0 2 3 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 15. -/
private theorem pull_quad_15 : pull (quad 15) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 4 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 3 4 + (-(bracket 0 1 3 * bracket 2 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 16. -/
private theorem pull_quad_16 : pull (quad 16) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 4 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 3 4 + (-(bracket 0 1 4 * bracket 2 3 4) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 17. -/
private theorem pull_quad_17 : pull (quad 17) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 4 * bracket 1 2 5 -
    (bracket 0 2 4 * bracket 1 3 5 + (-(bracket 0 2 3 * bracket 1 4 5) + (-(bracket 0 1 4 * bracket 2 3 5) + (bracket 0 1 3 * bracket 2 4 5 + (-(bracket 0 1 2 * bracket 3 4 5) + 0))))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 18. -/
private theorem pull_quad_18 : pull (quad 18) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 3 5 + (-(bracket 0 1 3 * bracket 2 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 19. -/
private theorem pull_quad_19 : pull (quad 19) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 3 5 + (-(bracket 0 1 4 * bracket 2 3 5) + (-(bracket 0 1 2 * bracket 3 4 5) + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 20. -/
private theorem pull_quad_20 : pull (quad 20) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 2 5 -
    (bracket 0 2 5 * bracket 1 3 5 + (-(bracket 0 1 5 * bracket 2 3 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 21. -/
private theorem pull_quad_21 : pull (quad 21) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 1 3 4 -
    (bracket 0 3 4 * bracket 1 3 5 + (-(bracket 0 1 3 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 22. -/
private theorem pull_quad_22 : pull (quad 22) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 3 5 * bracket 2 3 4 -
    (bracket 0 3 4 * bracket 2 3 5 + (-(bracket 0 2 3 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 23. -/
private theorem pull_quad_23 : pull (quad 23) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 2 3 -
    (bracket 0 2 3 * bracket 1 4 5 + (-(bracket 0 1 3 * bracket 2 4 5) + (bracket 0 1 2 * bracket 3 4 5 + 0))) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 24. -/
private theorem pull_quad_24 : pull (quad 24) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 2 4 -
    (bracket 0 2 4 * bracket 1 4 5 + (-(bracket 0 1 4 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 25. -/
private theorem pull_quad_25 : pull (quad 25) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 2 5 -
    (bracket 0 2 5 * bracket 1 4 5 + (-(bracket 0 1 5 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 26. -/
private theorem pull_quad_26 : pull (quad 26) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 3 4 -
    (bracket 0 3 4 * bracket 1 4 5 + (-(bracket 0 1 4 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 27. -/
private theorem pull_quad_27 : pull (quad 27) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 1 3 5 -
    (bracket 0 3 5 * bracket 1 4 5 + (-(bracket 0 1 5 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 28. -/
private theorem pull_quad_28 : pull (quad 28) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 2 3 4 -
    (bracket 0 3 4 * bracket 2 4 5 + (-(bracket 0 2 4 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 29. -/
private theorem pull_quad_29 : pull (quad 29) = 0 := by
  rw [pull_quad_eq]
  change bracket 0 4 5 * bracket 2 3 5 -
    (bracket 0 3 5 * bracket 2 4 5 + (-(bracket 0 2 5 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 30. -/
private theorem pull_quad_30 : pull (quad 30) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 2 5 * bracket 1 3 4 -
    (bracket 1 2 4 * bracket 1 3 5 + (-(bracket 1 2 3 * bracket 1 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 31. -/
private theorem pull_quad_31 : pull (quad 31) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 2 5 * bracket 2 3 4 -
    (bracket 1 2 4 * bracket 2 3 5 + (-(bracket 1 2 3 * bracket 2 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 32. -/
private theorem pull_quad_32 : pull (quad 32) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 3 5 * bracket 2 3 4 -
    (bracket 1 3 4 * bracket 2 3 5 + (-(bracket 1 2 3 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 33. -/
private theorem pull_quad_33 : pull (quad 33) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 4 5 * bracket 2 3 4 -
    (bracket 1 3 4 * bracket 2 4 5 + (-(bracket 1 2 4 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

set_option maxHeartbeats 3000000 in
/-- The determinant identity for straightening rule 34. -/
private theorem pull_quad_34 : pull (quad 34) = 0 := by
  rw [pull_quad_eq]
  change bracket 1 4 5 * bracket 2 3 5 -
    (bracket 1 3 5 * bracket 2 4 5 + (-(bracket 1 2 5 * bracket 3 4 5) + 0)) = 0
  simp only [bracket, term]
  ring

/-- Each of the 35 monic quadrics vanishes on the decomposable cone. -/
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
