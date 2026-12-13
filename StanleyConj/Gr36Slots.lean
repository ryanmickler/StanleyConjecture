import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# Finite choices for a length-ten resolution of the Plücker cone

The slots give the earlier indices used at the second differential. At
the third we use all pairs of slots over a fixed generator except the
last pair. The two checks below are over the twenty variable labels.
All finite computations here are checked by the Lean kernel.
-/

namespace Gr36.Short

/-- A permutation of the rows of the straightening table, chosen to limit
the number of lcm quotients needed over each position. -/
def idx : Fin 35 → Fin 35 :=
  ![10, 16, 22, 32, 0, 33, 4, 17, 28, 15, 29, 34, 1, 9, 11, 5, 31,
    20, 30, 23, 27, 26, 8, 2, 3, 25, 24, 6, 18, 7, 14, 21, 19, 13, 12]

/-- Leading pairs in the permuted order. -/
def edge : Fin 35 → Fin 20 × Fin 20 := ![
  (6, 7), (7, 11), (8, 16), (14, 16), (2, 4), (15, 16),
  (3, 7), (7, 12), (9, 16), (7, 10), (9, 17), (15, 17),
  (2, 10), (5, 10), (6, 10), (3, 10), (12, 16), (8, 12),
  (12, 13), (9, 10), (9, 14), (9, 13), (3, 16), (3, 4),
  (3, 5), (9, 12), (9, 11), (3, 11), (8, 10), (3, 13),
  (6, 16), (8, 13), (8, 11), (6, 13), (6, 11)]

/-- In row j each entry strictly below j is a selected earlier divisor.
The value j marks an unused slot. -/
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

/-- Membership of a variable in a leading pair. -/
def hits (i : Fin 35) (v : Fin 20) : Bool := (edge i).1 == v || (edge i).2 == v

/-- The pair a divides the least common multiple of the other three. -/
def inside (a i j k : Fin 35) : Bool :=
  let good := fun v => hits i v || hits j v || hits k v
  good (edge a).1 && good (edge a).2

/-- Each generator occurs in the proposed order. -/
theorem onto : Function.Surjective idx := by decide

set_option maxHeartbeats 4000000 in
/-- Every pair has a selected earlier divisor of its product. -/
theorem first_pass : ∀ j i, i < j → ∃ k,
    prev j k < j ∧ inside (prev j k) i j j = true := by decide +kernel

/-- When all ten slots are used the pair of slots 8 and 9 is redundant.
Slot 7 divides its product after taking the lcm quotients. -/
theorem second_pass : ∀ j, prev j 9 < j → prev j 7 < j ∧
    inside (prev j 7) (prev j 8) (prev j 9) j = true := by decide

end Gr36.Short
