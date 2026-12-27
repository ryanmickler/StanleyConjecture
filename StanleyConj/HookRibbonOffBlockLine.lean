import StanleyConj.HookRibbonOffBlockShear
import StanleyConj.HookRibbonLineVariation

/-!
# Coordinates of the strict shear sum on each line

In *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c`, the parameter exponent vanishes exactly for a path through an
intermediate vertex on the same line. Use the rightward order on each
line. The negative line reverses both indices and interchanges the
colours.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open Geo Circular Circular.Tours MvPolynomial Finset

variable {p : ℕ}

/-- The physical index for a given local index on either oriented line. -/
def physicalIndex (pos : Bool) (i : Fin p) : Fin p := if pos then i else i.rev

/-- The colour of a local vertex in the original coordinates. -/
def physicalColour (pos c : Bool) : Bool := if pos then c else !c

/-- Distance of an entry in the full square, including the part on the
opposite line. -/
theorem entry_length (pos c : Bool) (s t : Fin p) :
    arrowLength (lineEntry pos c s t) = Nat.dist (vertexPos c s) (vertexPos (!c) t) := by
  have h := signedStep_entry pos c s t
  cases c <;> simp only [signedStep, vertexPos, Nat.dist, Bool.not_true, Bool.not_false,
    Bool.toNat_true, Bool.toNat_false] at h ⊢ <;> split at h <;> omega

/-- Reflection leaves the distance between vertices of one colour unchanged. -/
theorem physical_shearLength (pos : Bool) (i j : Fin p) :
    shearLength (physicalIndex pos i) (physicalIndex pos j) =
      Nat.dist (2 * i.val) (2 * j.val) := by
  cases pos <;> simp [shearLength, physicalIndex, Nat.dist, Fin.val_rev]
  omega

/-- The local row unit contributes to the row of its local colour. -/
theorem shear_row_entry (pos c : Bool) (i j s t : Fin p) :
    shear (physicalColour pos (!c)) (physicalIndex pos i) (physicalIndex pos j)
      (some (lineEntry pos c s t)) =
      rowShift (physicalIndex pos i) (physicalIndex pos j) (physicalIndex pos t)
        (lineEntry pos c s t) (lineEntry pos c s j) := by
  cases pos <;> cases c <;> rfl

/-- A local column operation contributes with the inverse sign. -/
theorem shear_col_entry (pos c : Bool) (i j s t : Fin p) :
    shear (physicalColour pos c) (physicalIndex pos i) (physicalIndex pos j)
      (some (lineEntry pos c s t)) =
      colShift (physicalIndex pos i) (physicalIndex pos j) (physicalIndex pos s)
        (lineEntry pos c s t) (lineEntry pos c i t) := by
  cases pos <;> cases c <;> rfl

/-- Reflection preserves equality of indices. -/
theorem physicalIndex_eq (pos : Bool) (i j : Fin p) :
    physicalIndex pos i = physicalIndex pos j ↔ i = j := by
  cases pos <;> simp [physicalIndex]

variable {w : Option (NCoord p) → ℂ}

/-- At parameter zero the row contribution uses the matching entry at
the same source and an intermediate target. -/
theorem eval_shear_row (hw : w none = 0) (pos c : Bool) (i j s t : Fin p)
    (hst : s.val + c.toNat ≤ t.val) :
    aeval w (shear (physicalColour pos (!c)) (physicalIndex pos i) (physicalIndex pos j)
      (some (lineEntry pos c s t))) =
    if t = i then if j ≤ t then
      lineVariation pos (fun k => w (some k)) (vertexPos c s) (vertexPos (!c) j)
    else 0 else 0 := by
  simp only [shear_row_entry, rowShift, physicalIndex_eq]
  by_cases h : t = i
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl, map_mul, map_pow, aeval_X, aeval_X, hw,
      lineVariation_apply, physical_shearLength, entry_length, entry_length]
    have he : Nat.dist (2*t.val) (2*j.val) +
        Nat.dist (vertexPos c s) (vertexPos (!c) j) -
        Nat.dist (vertexPos c s) (vertexPos (!c) t) = 0 ↔
        j ≤ t ∧ s.val + c.toNat ≤ j.val := by
      cases c <;> simp [Nat.dist, vertexPos] at * <;> omega
    rw [zero_pow_eq]
    by_cases h1 : j ≤ t <;> by_cases h2 : s.val + c.toNat ≤ j.val <;> simp [he, h1, h2]
  · rw [ite_eq_right h, map_zero, ite_eq_right h]

/-- At parameter zero the column contribution uses the matching entry
at the same target and an intermediate source. -/
theorem eval_shear_col (hw : w none = 0) (pos c : Bool) (i j s t : Fin p)
    (hst : s.val + c.toNat ≤ t.val) :
    aeval w (shear (physicalColour pos c) (physicalIndex pos i) (physicalIndex pos j)
      (some (lineEntry pos c s t))) =
    if s = j then if s ≤ i then
      -lineVariation pos (fun k => w (some k)) (vertexPos c i) (vertexPos (!c) t)
    else 0 else 0 := by
  simp only [shear_col_entry, colShift, physicalIndex_eq]
  by_cases h : s = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, map_neg, map_mul, map_pow, aeval_X, aeval_X, hw,
      lineVariation_apply, physical_shearLength, entry_length, entry_length]
    have he : Nat.dist (2*i.val) (2*s.val) +
        Nat.dist (vertexPos c i) (vertexPos (!c) t) -
        Nat.dist (vertexPos c s) (vertexPos (!c) t) = 0 ↔
        s ≤ i ∧ i.val + c.toNat ≤ t.val := by
      cases c <;> simp [Nat.dist, vertexPos] at * <;> omega
    rw [zero_pow_eq]
    by_cases h1 : s ≤ i <;> by_cases h2 : i.val + c.toNat ≤ t.val <;> simp [he, h1, h2]
  · rw [ite_eq_right h, map_zero, ite_eq_right h]

end SymFun.HookRibbon.OffBlock
