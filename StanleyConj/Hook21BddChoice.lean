import StanleyConj.Hook21BddRational

/-!
# The minimizing representation of a hook demand

The weights of §5 in our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026)
distinguish the two signs of the physical labels. After attaining the
two cost minima, prefer the most negative sum of negative weights.
The last comparison of individual coordinates only ensures uniqueness.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset Subdivision

variable {m n : ℕ}

/-- The additive weight from giving every adjacent node ratio weight
one and `β` weight zero. Its sign is the sign used in §5. -/
def weight : Index m → ℤ
  | .inl ij => if ij = corner m then -((m:ℤ) + 1) else
      2 * ((ij.1.val:ℤ) - ij.2.val) + 1
  | .inr (.inl _) => -1
  | .inr (.inr _) => 1

/-- Only the negative part of the weight enters the tie breaking. -/
def penalty (i : Index m) := min (weight i) 0

/-- A coefficient vector selecting a single generator. -/
def atom (i : Index m) : Index m → ℚ := Pi.single i 1

/-- The unit coefficient at a label selects its projected vector. -/
@[simp] theorem project_atom (i : Index m) : project m (atom i) = ray i := by
  simp [atom, project, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

/-- A unit coefficient evaluates any integral price at that label. -/
@[simp] theorem price_atom (f : Index m → ℤ) (i : Index m) :
    price f (atom i) = (f i : ℚ) := by
  simp [atom, price, Fintype.linearCombination_apply, Pi.single_apply]

/-- A square decreases the common total by one. -/
theorem total_square (i j : Fin n) : total (squareVec i j) = -1 := by
  simp [squareVec, pairVec, unit, total, Pi.single_apply]

/-- Each even edge increases the common total by one. -/
theorem total_even (i : Fin n) : total (evenVec i) = 1 := by
  simp [evenVec, pairVec, unit, total, Pi.single_apply]

/-- Each odd edge increases the common total by one. -/
theorem total_odd (i : Fin m) : total (oddVec i) = 1 := by
  simp [oddVec, pairVec, unit, total, Pi.single_apply]

/-- The pivot increases the total by the number of columns. -/
theorem total_pivot (m : ℕ) : total (uniform (m+1) 1) = (m : ℤ) + 1 := by
  simp [uniform, total]

/-- Ordinary squares have primary price one. -/
theorem primary_square {ij : Fin (m+1) × Fin (m+1)} (h : ij ≠ corner m) :
    primary m (atom (.inl ij)) = 1 := by
  simp [primary_apply, second, vector, cost, h, total_square]

/-- Each edge has primary price two. -/
theorem primary_edge (e : Fin (m+1) ⊕ Fin m) :
    primary m (atom (.inr e)) = 2 := by
  cases e <;> simp [primary_apply, second, vector, cost, total_even, total_odd]

/-- The pivot has primary price one less than twice the number of
interior pairs. -/
theorem primary_pivot (m : ℕ) :
    primary m (atom (.inl (corner m))) = 2 * (m:ℚ) - 1 := by
  simp [primary_apply, second, vector, cost, total_pivot]
  ring

/-- Every generator has strictly positive primary price when the
interior path is nonempty. -/
theorem primary_atom_pos (i : Index (m+1)) : 0 < primary (m+1) (atom i) := by
  rcases i with ij | e
  · by_cases h : ij = corner (m+1)
    · subst ij
      rw [primary_pivot]
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) m]
    · rw [primary_square h]; exact one_pos
  · rw [primary_edge]; norm_num

/-- The primary objective is strictly positive off the origin on the
nonnegative orthant. -/
theorem primary_pos (x : Index (m+1) → ℚ) (hx : 0 ≤ x) (hne : x ≠ 0) :
    0 < primary (m+1) x := by
  have he : ∑ i, x i • atom i = x := by
    ext i
    simp [atom, Finset.sum_apply, Pi.single_apply]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [← he, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact sum_pos' (fun j _ => mul_nonneg (hx j) (primary_atom_pos j).le)
    ⟨i, mem_univ i, mul_pos (lt_of_le_of_ne (hx i) hi.symm) (primary_atom_pos i)⟩

/-- The two costs have simultaneous minima, so we can combine them
with positive coefficients before comparing the negative weights. -/
def objective (m : ℕ) : Objective (Index (m+1)) :=
  ⟨primary (m+1), price penalty, primary_pos⟩

/-- Every rational interior demand has an optimal representation. -/
theorem minimizing (r : Vertex (m+1) → ℚ) :
    ∃ x, Optimal (project (m+1)) (objective m) x ∧ project (m+1) x = r :=
  exists_optimal _ _ (project_surjective r)

/-- The preferred representation of an integral demand has precisely
the two exponents from the balanced graph. -/
theorem minimizing_costs {p : Demands (m+2)} {x : Index (m+1) → ℚ}
    (hb : Balanced p) (hp : total p = target (interior m p))
    (hx : Optimal (project (m+1)) (objective m) x)
    (h : project (m+1) x = rational (m+1) (trim (m+1) p)) :
    price cost x = ((interior m p).data.T : ℚ) ∧
    price second x = ((interior m p).data.T : ℚ) - total p := by
  apply optimal_costs hb hp hx.1 h
  intro y hy he
  by_contra! hl
  exact ((objective m).primary_lt hl).not_ge (hx.2 y hy he)

end UnionCorr.Zeta.HookFan.Lattice
