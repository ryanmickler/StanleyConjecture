import StanleyConj.HookRibbonOffBlockDistance

/-!
# Lifting the colour-preserving shears

For *Exact prefix and circular counts*, §5 at `prefix_count.md` at
`6ea539c`, we construct the polynomial directions obtained by
conjugating with elementary transvections of the two colours. The
triangle inequality makes each exponent nonnegative. In the original
matrices these lines are actual changes of basis, so they preserve the
whole punctured family.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open Geo Circular MvPolynomial

variable {p a b : ℕ}

/-- The distance between two vertices of the same colour. The uniform
translation by one for the second colour leaves this unchanged. -/
def shearLength (i j : Fin p) : ℕ := Nat.dist (2 * i.val) (2 * j.val)

/-- A row addition on rescaled entries, before inserting the matrix
coordinate. The exponent is the excess length of the two-step path. -/
def rowShift (i j : Fin p) (r : Fin p) (c c' : NCoord p) :
    MvPolynomial (Option (NCoord p)) ℂ :=
  if r = i then
    X none ^ (shearLength i j + arrowLength c' - arrowLength c) * X (some c')
  else 0

/-- The inverse column operation uses the opposite sign. -/
def colShift (i j : Fin p) (s : Fin p) (c c' : NCoord p) :
    MvPolynomial (Option (NCoord p)) ℂ :=
  if s = j then
    -(X none ^ (shearLength i j + arrowLength c' - arrowLength c) * X (some c'))
  else 0

/-- The direction for an elementary change on the `Y` space when the
colour is true, and on the `X` space otherwise. It fixes the parameter. -/
def shear (colour : Bool) (i j : Fin p) :
    Option (NCoord p) → MvPolynomial (Option (NCoord p)) ℂ
  | none => 0
  | some (.A r s) => if colour then rowShift i j r (.A r s) (.A j s)
      else colShift i j s (.A r s) (.A r i)
  | some (.B r s) => if colour then colShift i j s (.B r s) (.B r i)
      else rowShift i j r (.B r s) (.B j s)

/-- Multiplying back by the direct distance gives the original matrix
increment, including the power on the transvection parameter. -/
theorem undo_shift (t u z w : ℂ) (d e f : ℕ) (h : d ≤ e + f) :
    t ^ d * (z + u * (t ^ (e + f - d) * w)) =
      t ^ d * z + (u * t ^ e) * (t ^ f * w) := by
  have he : t ^ d * t ^ (e + f - d) = t ^ e * t ^ f := by
    rw [← pow_add, Nat.add_sub_of_le h, pow_add]
  linear_combination u * w * he

/-- On a row block, restoring the distances turns the rescaled line
into left multiplication by the transvection. -/
theorem row_line (z : Option (NCoord p) → ℂ) (u : ℂ) (i j : Fin p)
    (V : Option (NCoord p) → MvPolynomial (Option (NCoord p)) ℂ)
    (c : Fin p → Fin p → NCoord p) (ht : V none = 0)
    (hv : ∀ r s, V (some (c r s)) = rowShift i j r (c r s) (c j s))
    (hd : ∀ s, arrowLength (c i s) ≤ shearLength i j + arrowLength (c j s)) :
    (Matrix.of fun r s => distanceData (fun k => z k + u * aeval z (V k)) (c r s)) =
      Matrix.transvection i j (u * z none ^ shearLength i j) *
      (Matrix.of fun r s => distanceData z (c r s)) := by
  ext r s
  by_cases hr : r = i
  · subst r
    rw [Matrix.transvection_mul_apply_same]
    simp only [Matrix.of_apply, distanceData, ht, map_zero, mul_zero, add_zero, hv,
      rowShift, ↓reduceIte, map_mul, map_pow, aeval_X]
    exact undo_shift _ _ _ _ _ _ _ (hd s)
  · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hr]
    simp [distanceData, ht, hv, rowShift, hr]

/-- On a column block, restoring the distances turns the rescaled line
into right multiplication by the inverse transvection. -/
theorem col_line (z : Option (NCoord p) → ℂ) (u : ℂ) (i j : Fin p)
    (V : Option (NCoord p) → MvPolynomial (Option (NCoord p)) ℂ)
    (c : Fin p → Fin p → NCoord p) (ht : V none = 0)
    (hv : ∀ r s, V (some (c r s)) = colShift i j s (c r s) (c r i))
    (hd : ∀ r, arrowLength (c r j) ≤ shearLength i j + arrowLength (c r i)) :
    (Matrix.of fun r s => distanceData (fun k => z k + u * aeval z (V k)) (c r s)) =
      (Matrix.of fun r s => distanceData z (c r s)) *
      Matrix.transvection i j (-(u * z none ^ shearLength i j)) := by
  ext r s
  by_cases hs : s = j
  · subst s
    rw [Matrix.mul_transvection_apply_same]
    simp only [Matrix.of_apply, distanceData, ht, map_zero, mul_zero, add_zero, hv,
      colShift, ↓reduceIte, map_neg, map_mul, map_pow, aeval_X]
    simpa only [neg_mul, mul_neg] using
      undo_shift (z none) (-u) (z (some (c r j))) (z (some (c r i))) _ _ _ (hd r)
  · rw [Matrix.mul_transvection_apply_of_ne _ _ _ _ hs]
    simp [distanceData, ht, hv, colShift, hs]

/-- Both colour-preserving shears preserve every punctured distance fibre.
No equations for the initial ideal are used. -/
theorem shear_preservesLines (colour : Bool) (i j : Fin (a+b+1)) (hij : i ≠ j) :
    PreservesLines (distanceFamily a b) (shear colour i j) := by
  intro z hz u
  refine ⟨by simpa [shear] using hz.1, ?_⟩
  let s := u * z none ^ shearLength i j
  have hi : Matrix.transvection i j (-s) * Matrix.transvection i j s = 1 := by
    rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
      Matrix.transvection_zero]
  have ho : (1 : Matrix (Fin (a+b+1)) (Fin (a+b+1)) ℂ) * 1 = 1 := one_mul _
  cases colour
  · refine mem_Zset_of_change hz.2 _ _ _ _ ho hi ?_ ?_
    · rw [Matrix.one_mul]
      exact col_line z u i j (shear false i j) NCoord.A rfl (fun _ _ => rfl)
        (fun r => by rw [arrowLength_A, arrowLength_A]; unfold shearLength Nat.dist; omega)
    · rw [Matrix.mul_one]
      exact row_line z u i j (shear false i j) NCoord.B rfl (fun _ _ => rfl)
        (fun r => by rw [arrowLength_B, arrowLength_B]; unfold shearLength Nat.dist; omega)
  · refine mem_Zset_of_change hz.2 _ _ _ _ hi ho ?_ ?_
    · rw [Matrix.mul_one]
      exact row_line z u i j (shear true i j) NCoord.A rfl (fun _ _ => rfl)
        (fun r => by rw [arrowLength_A, arrowLength_A]; unfold shearLength Nat.dist; omega)
    · rw [Matrix.one_mul]
      exact col_line z u i j (shear true i j) NCoord.B rfl (fun _ _ => rfl)
        (fun r => by rw [arrowLength_B, arrowLength_B]; unfold shearLength Nat.dist; omega)

/-- A strict matrix unit on one of the two colours. True is `Y`, false
is `X`. The first index is the row and the second the column. -/
abbrev ShearIndex (p : ℕ) := Bool × {ij : Fin p × Fin p // ij.1 ≠ ij.2}

/-- All the strict conjugation directions of the distance family.
Diagonal directions are excluded. -/
def shearField (k : ShearIndex p) :
    Option (NCoord p) → MvPolynomial (Option (NCoord p)) ℂ :=
  shear k.1 k.2.val.1 k.2.val.2

/-- The field specialization for the actual distance family. The two
geometric inputs are membership of the matching point in the affine
closure and spanning on the crossing entries by the strict shear vectors.
All crossing coordinates must vanish at the matching point. -/
theorem exists_field_of_distanceFamily
    (w : Option (NCoord (a+b+1)) → ℂ)
    (hw : ∀ f ∈ vanishingIdeal ℂ (distanceFamily a b), aeval w f = 0) (hwu : w none = 0)
    (x y : Fin (a+b+1) → Bool) (hb : ∀ i, crossing x y i → w i = 0)
    (hspan : VectorSpanOn (vanishingIdeal ℂ (distanceFamily a b)) w none
      (crossing x y) shearField) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (z : Option (NCoord (a+b+1)) → F),
      (∀ f ∈ vanishingIdeal ℂ (distanceFamily a b), aeval z f = 0) ∧
      (∀ i, crossing x y i → z i = 0) ∧ z none ≠ 0 ∧
      ∀ f : MvPolynomial (Option (NCoord (a+b+1))) ℂ, aeval w f ≠ 0 → aeval z f ≠ 0 :=
  exists_field_of_closure_on none (fun _ hx => hx.1) w hw hwu (crossing x y) rfl hb
    (changeSign_mem_distanceFamily x y) shearField
    (fun k => shear_preservesLines _ _ _ k.2.property) (fun _ => rfl) hspan

end SymFun.HookRibbon.OffBlock
