import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# The slot table for a length-ten resolution of the Plücker cone

This module contains the finite data and the two finite checks behind the bound of ten on the
length of the resolution of the Plücker cone in `S6Gr36ConeResolution`. It is the slot table of
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2. It uses only the numbers
0, …, 19 of the triples from `S6Gr36Quadrics`, not polynomials.

**Data.**
* The reordering ι (`Gr36.LengthTen.idx`) of the 35 straightening rules: position j of the
  reordered list holds rule ι(j).
* E(j) = (a, b) (`Gr36.LengthTen.edge j`) is the incomparable pair of triple numbers of the rule
  at position j, so that the leading monomial of the reordered column j is p_a p_b.
  `Gr36.LengthTen.edge_eq` in `S6Gr36ConeResolution` proves that E(j) is the incomparable pair of
  rule ι(j) (`Gr36.lhs`).
* Row j of the slot table (`Gr36.LengthTen.prev j`) has ten slots numbered 0, …, 9, with entries
  P(j, k). A slot k with P(j, k) < j selects the earlier column P(j, k), and the value j marks an
  unused slot. The selected pairs of columns give the leading terms of the second matrix of the
  resolution.
* The containment check C(a; i, j, k) (`Gr36.LengthTen.inside a i j k`) tests whether both
  triples of E(a) occur among the triples of E(i), E(j) and E(k). Since the leading monomials are
  products of two distinct variables, this says that the leading monomial of column a divides the
  least common multiple of those of columns i, j and k.

**Main results.** Both are finite checks evaluated by the Lean kernel.
* `Gr36.LengthTen.first_pass`: for all positions i < j, some used slot of row j selects a column
  whose leading monomial divides the least common multiple of those of i and j.
* `Gr36.LengthTen.second_pass`: in each row j with slot 9 used, slot 7 is used, and the leading
  monomial of its column divides the least common multiple of those of the columns in slots 8
  and 9 and of column j.

`Gr36LeadingTerms` turns these checks into the leading terms of the second and third matrices.

**Sources.** `plucker_resolution.md`, §2.
-/

namespace Gr36.LengthTen

/-- The order ι of the 35 straightening rules used for the length bound: position j holds rule
ι(j). It is a bijection (`Gr36.LengthTen.onto`). With this order, ten slots for each column
suffice for `Gr36.LengthTen.first_pass`. -/
def idx : Fin 35 → Fin 35 :=
  ![10, 16, 22, 32, 0, 33, 4, 17, 28, 15, 29, 34, 1, 9, 11, 5, 31,
    20, 30, 23, 27, 26, 8, 2, 3, 25, 24, 6, 18, 7, 14, 21, 19, 13, 12]

/-- The incomparable pair E(j) of triple numbers of the rule at position j of the reordered list.
`Gr36.LengthTen.edge_eq` proves that E(j) is the incomparable pair of rule ι(j). -/
def edge : Fin 35 → Fin 20 × Fin 20 := ![
  (6, 7), (7, 11), (8, 16), (14, 16), (2, 4), (15, 16),
  (3, 7), (7, 12), (9, 16), (7, 10), (9, 17), (15, 17),
  (2, 10), (5, 10), (6, 10), (3, 10), (12, 16), (8, 12),
  (12, 13), (9, 10), (9, 14), (9, 13), (3, 16), (3, 4),
  (3, 5), (9, 12), (9, 11), (3, 11), (8, 10), (3, 13),
  (6, 16), (8, 13), (8, 11), (6, 13), (6, 11)]

/-- The slot table: row j lists ten slots for column j, with entries P(j, k). An entry
P(j, k) < j selects the earlier column P(j, k), and the entry j marks an unused slot. -/
def prev : Fin 35 → Fin 10 → Fin 35 := ![
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![0, 1, 2, 2, 2, 2, 2, 2, 2, 2],
  ![2, 0, 1, 3, 3, 3, 3, 3, 3, 3],
  ![0, 1, 2, 3, 4, 4, 4, 4, 4, 4],
  ![2, 3, 4, 0, 1, 5, 5, 5, 5, 5],
  ![0, 1, 4, 2, 3, 5, 6, 6, 6, 6],
  ![6, 0, 1, 4, 2, 3, 5, 7, 7, 7],
  ![2, 3, 5, 4, 6, 0, 1, 7, 8, 8],
  ![6, 0, 1, 7, 4, 2, 8, 3, 5, 9],
  ![8, 4, 6, 0, 9, 1, 7, 10, 10, 10],
  ![10, 5, 4, 6, 0, 9, 1, 7, 11, 11],
  ![4, 9, 2, 8, 10, 3, 5, 11, 12, 12],
  ![12, 9, 2, 8, 10, 3, 5, 11, 13, 13],
  ![12, 13, 0, 2, 8, 10, 3, 5, 11, 14],
  ![12, 13, 14, 6, 3, 5, 11, 8, 2, 10],
  ![7, 2, 8, 3, 5, 13, 14, 12, 4, 15],
  ![7, 2, 4, 12, 15, 13, 14, 10, 11, 17],
  ![7, 17, 16, 13, 14, 10, 11, 12, 4, 15],
  ![12, 15, 13, 14, 9, 8, 10, 17, 18, 19],
  ![19, 3, 10, 4, 0, 1, 18, 7, 6, 17],
  ![19, 18, 20, 8, 10, 4, 6, 0, 1, 21],
  ![6, 2, 8, 15, 16, 3, 5, 4, 22, 22],
  ![4, 6, 15, 22, 17, 10, 11, 21, 20, 18],
  ![23, 6, 13, 22, 17, 10, 11, 21, 20, 18],
  ![7, 17, 19, 18, 20, 8, 10, 23, 4, 24],
  ![1, 19, 25, 21, 20, 8, 10, 23, 4, 24],
  ![23, 24, 1, 26, 15, 22, 17, 18, 11, 27],
  ![12, 15, 13, 14, 9, 19, 17, 2, 11, 28],
  ![23, 24, 6, 21, 15, 27, 18, 22, 11, 29],
  ![22, 0, 2, 8, 14, 16, 3, 5, 4, 30],
  ![29, 21, 28, 17, 2, 4, 0, 1, 11, 31],
  ![27, 1, 26, 28, 17, 31, 2, 4, 11, 32],
  ![29, 0, 31, 21, 14, 18, 30, 4, 11, 33],
  ![27, 0, 32, 26, 14, 33, 30, 4, 11, 34]]

/-- The triple numbered v is one of the two triples of E(i). -/
def hits (i : Fin 35) (v : Fin 20) : Bool := (edge i).1 == v || (edge i).2 == v

/-- The check C(a; i, j, k): both triples of E(a) occur among the triples of E(i), E(j) and
E(k). -/
def inside (a i j k : Fin 35) : Bool :=
  let good := fun v => hits i v || hits j v || hits k v
  good (edge a).1 && good (edge a).2

/-- Every rule occurs in the reordered list: ι is surjective. -/
theorem onto : Function.Surjective idx := by decide

set_option maxHeartbeats 4000000 in
/-- For all positions i < j, some slot k of row j is used, P(j, k) < j, and both triples of
E(P(j, k)) occur among those of E(i) and E(j). So a selected earlier column has a leading
monomial dividing the least common multiple of those of columns i and j. -/
theorem first_pass : ∀ j i, i < j → ∃ k,
    prev j k < j ∧ inside (prev j k) i j j = true := by decide +kernel

/-- In every row j whose slot 9 is used, slot 7 is used, and both triples of E(P(j, 7)) occur
among those of E(P(j, 8)), E(P(j, 9)) and E(j). This makes the pair of
slots 8 and 9 of row j unnecessary for the third matrix (`Gr36.LengthTen.InsideLe.third_list`). -/
theorem second_pass : ∀ j, prev j 9 < j → prev j 7 < j ∧
    inside (prev j 7) (prev j 8) (prev j 9) j = true := by decide

end Gr36.LengthTen
