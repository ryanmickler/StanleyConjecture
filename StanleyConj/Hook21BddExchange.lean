import StanleyConj.Hook21BddPartition

/-!
# Local exchanges on a minimizing support

Section 5 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026) compares
small combinations on a support with alternatives of the same projected
demand. A replacement at lower primary price is impossible. At equal
price we compare the sum of the negative parts of the weights.
The missing square corner may occur in a replacement and contributes
zero to all three quantities.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice.Balance

open Finset Subdivision

variable {m : ℕ} {F : Finset (Index m)}

/-- The two comparisons used in the balance argument. -/
def Valid (F : Finset (Index m)) : Prop :=
  ∀ x y, 0 ≤ x → active x ⊆ F → 0 ≤ y → project m x = project m y →
    primary m x ≤ primary m y ∧ (primary m x = primary m y → price penalty x ≤ price penalty y)

/-- All combinations supported on a minimizing cell obey both comparisons. -/
theorem valid_cell {F : Finset (Index (m+1))}
    (hf : Subdivision.Cell (project (m+1)) (objective m) F) : Valid F := by
  intro x y hx hs hy he
  have hh := (hf.optimal hx hs).2 y hy he.symm
  constructor
  · exact le_of_not_gt fun h => ((objective m).primary_lt h).not_ge hh
  · intro ha
    exact le_of_not_gt fun h => ((objective m).secondary_lt ha.symm h).not_ge hh

/-- The displacement of one row vertex, zero at the omitted endpoint. -/
def row (i : Fin (m+1)) := rational m (trim m (unit (.inl i)))

/-- The displacement of one column vertex, zero at the omitted endpoint. -/
def col (j : Fin (m+1)) := rational m (trim m (unit (.inr j)))

/-- The omitted row is invisible after projection. -/
@[simp] theorem row_last (m : ℕ) : row (Fin.last m) = 0 := by
  ext i
  cases i <;> simp [row, rational, trim, coord, unit]

/-- The omitted column is invisible after projection. -/
@[simp] theorem col_zero (m : ℕ) : col (0 : Fin (m+1)) = 0 := by
  ext i
  cases i <;> simp [col, rational, trim, coord, unit]

/-- A replacement square, with the missing corner omitted. -/
def square (i j : Fin (m+1)) : Index m → ℚ :=
  if (i,j) = corner m then 0 else atom (.inl (i,j))

/-- A single label uses nonnegative coefficients. -/
theorem atom_nonneg (i : Index m) : 0 ≤ atom i := by
  intro j
  simp [atom, Pi.single_apply]
  split <;> norm_num

/-- A replacement square has nonnegative coefficients. -/
theorem square_nonneg (i j : Fin (m+1)) : 0 ≤ square i j := by
  unfold square
  split
  · exact le_rfl
  · exact atom_nonneg _

/-- Two labels of the same support may be compared against any
nonnegative replacement, including if they coincide. -/
theorem Valid.pair (h : Valid F) {i j : Index m} (hi : i ∈ F) (hj : j ∈ F)
    {y : Index m → ℚ} (hy : 0 ≤ y) (he : project m (atom i + atom j) = project m y) :
    primary m (atom i + atom j) ≤ primary m y ∧
      (primary m (atom i + atom j) = primary m y →
        price penalty (atom i + atom j) ≤ price penalty y) := by
  apply h _ _ (add_nonneg (atom_nonneg _) (atom_nonneg _)) _ hy he
  refine active_subset.mpr fun k hk => ?_
  have hki : k ≠ i := by rintro rfl; contradiction
  have hkj : k ≠ j := by rintro rfl; contradiction
  simp [atom, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]

/-- The projected displacement of an ordinary square. -/
theorem project_square_atom {i j : Fin (m+1)} (h : (i,j) ≠ corner m) :
    project m (atom (.inl (i,j))) = -(row i + col j) := by
  simp [project_atom, ray, vector, h, squareVec, pairVec, row, col]

/-- The same displacement formula includes the missing corner. -/
theorem project_square (i j : Fin (m+1)) :
    project m (square i j) = -(row i + col j) := by
  rw [square]
  split
  next h =>
    simp only [corner, Prod.mk.injEq] at h
    simp [h.1, h.2]
  next h => exact project_square_atom h

/-- An even edge has both vertices at the same column index. -/
theorem project_even (i : Fin (m+1)) :
    project m (atom (.inr (.inl i))) = row i + col i := by
  simp [ray, vector, evenVec, pairVec, row, col]

/-- An odd edge joins consecutive column indices. -/
theorem project_odd (i : Fin m) :
    project m (atom (.inr (.inr i))) = row i.castSucc + col i.succ := by
  simp [ray, vector, oddVec, pairVec, row, col, add_comm]

/-- A replacement square costs one unless it is the missing corner. -/
theorem square_price (i j : Fin (m+1)) :
    primary m (square i j) = if (i,j) = corner m then 0 else 1 := by
  rw [square]
  split
  · exact map_zero _
  next h => exact primary_square h

/-- The secondary price of an ordinary square is zero below the
diagonal and strictly negative above it. -/
theorem square_penalty {i j : Fin (m+1)} (h : (i,j) ≠ corner m) :
    price penalty (atom (.inl (i,j))) = ((min (2 * ((i.val : ℤ) - j.val) + 1) 0 : ℤ) : ℚ) := by
  rw [price_atom, penalty, weight, if_neg h]

/-- The missing corner also has zero secondary price. -/
theorem replacement_penalty (i j : Fin (m+1)) :
    price penalty (square i j) = ((min (2 * ((i.val : ℤ) - j.val) + 1) 0 : ℤ) : ℚ) := by
  rw [square]
  split
  next h =>
    simp only [corner, Prod.mk.injEq] at h
    rw [map_zero, h.1, h.2, min_eq_right (by simp; omega), Int.cast_zero]
  next h => exact square_penalty h

/-- Exchanging the columns of two ordinary squares cannot produce
the missing corner or decrease the sum of their negative weights. -/
theorem Valid.swap (h : Valid F) {i j k l : Fin (m+1)}
    (ha : (i,j) ≠ corner m) (hb : (k,l) ≠ corner m)
    (hi : Sum.inl (i,j) ∈ F) (hk : Sum.inl (k,l) ∈ F) :
    (i,l) ≠ corner m ∧ (k,j) ≠ corner m ∧
    min (2 * ((i.val:ℤ) - j.val) + 1) 0 + min (2 * ((k.val:ℤ) - l.val) + 1) 0 ≤
      min (2 * ((i.val:ℤ) - l.val) + 1) 0 + min (2 * ((k.val:ℤ) - j.val) + 1) 0 := by
  obtain ⟨hp, ht⟩ := h.pair hi hk (add_nonneg (square_nonneg i l) (square_nonneg k j))
    (by rw [map_add, map_add, project_square_atom ha, project_square_atom hb, project_square,
      project_square]; abel)
  rw [map_add, map_add, primary_square ha, primary_square hb, square_price, square_price] at hp
  have h₁ : (i,l) ≠ corner m := by intro he; rw [if_pos he] at hp; split at hp <;> norm_num at hp
  have h₂ : (k,j) ≠ corner m := by intro he; rw [if_pos he, if_neg h₁] at hp; norm_num at hp
  specialize ht (by rw [map_add, map_add, primary_square ha, primary_square hb,
    square_price, square_price, if_neg h₁, if_neg h₂])
  rw [map_add, map_add, square_penalty ha, square_penalty hb, replacement_penalty,
    replacement_penalty] at ht
  exact ⟨h₁, h₂, by exact_mod_cast ht⟩

end UnionCorr.Zeta.HookFan.Lattice.Balance
