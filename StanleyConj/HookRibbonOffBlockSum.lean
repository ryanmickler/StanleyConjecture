import StanleyConj.HookRibbonOffBlockLine

/-!
# Reindexing strict shears on the two lines

In the off-block calculation of *Exact prefix and circular counts*, §5 at
`prefix_count.md` at `6ea539c`, two strictly triangular arrays determine
a single coefficient for each physical matrix unit. At the special fibre
the shear sum on a line is the row sum minus the column sum for that
line.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open Geo Circular Circular.Tours MvPolynomial Finset

variable {p : ℕ} (E : Bool → ℕ → ℕ → ℂ)

/-- Coefficient of a physical unit in row `i`, column `j`. For strict
arrays at most one of the two summands is nonzero. -/
def unitCoeff (c : Bool) (i j : Fin p) : ℂ :=
  E true (vertexPos c j) (vertexPos c i) +
    E false (vertexPos (!c) j.rev) (vertexPos (!c) i.rev)

/-- Restrict the coefficients to the strict units used by the lifts. -/
def shearCoeff (k : ShearIndex p) : ℂ := unitCoeff E k.1 k.2.val.1 k.2.val.2

variable (hE : ∀ pos i j, j ≤ i → E pos i j = 0)

include hE in
/-- On a rightward local unit only the corresponding line contributes. -/
theorem unitCoeff_local (pos c : Bool) (i j : Fin p) (hij : j ≤ i) :
    unitCoeff E (physicalColour pos c) (physicalIndex pos i) (physicalIndex pos j) =
      E pos (vertexPos c j) (vertexPos c i) := by
  have h : E false (vertexPos (!c) j.rev) (vertexPos (!c) i.rev) = 0 :=
    hE _ _ _ (by simp only [vertexPos, Fin.val_rev]; omega)
  have h' : E true (vertexPos (!c) j.rev) (vertexPos (!c) i.rev) = 0 :=
    hE _ _ _ (by simp only [vertexPos, Fin.val_rev]; omega)
  cases pos <;> simp [unitCoeff, physicalIndex, physicalColour, h, h']

/-- Reversing all indices is a permutation on each colour. -/
theorem sum_physicalIndex (pos : Bool) (f : Fin p → ℂ) :
    (∑ i, f i) = ∑ i, f (physicalIndex pos i) := by
  let e : Equiv.Perm (Fin p) := ⟨physicalIndex pos, physicalIndex pos,
    by intro i; cases pos <;> simp [physicalIndex],
    by intro i; cases pos <;> simp [physicalIndex]⟩
  exact (Equiv.sum_comp e f).symm

include hE in
/-- Extend by the zero diagonal and express the physical sum in local
indices, separating the row and column colours. -/
theorem sum_strict (pos c : Bool) (f : Bool → Fin p → Fin p → ℂ) :
    (∑ k : ShearIndex p, shearCoeff E k * f k.1 k.2.val.1 k.2.val.2) =
      (∑ i, ∑ j, unitCoeff E (physicalColour pos (!c)) (physicalIndex pos i)
        (physicalIndex pos j) * f (physicalColour pos (!c)) (physicalIndex pos i)
          (physicalIndex pos j)) +
      (∑ i, ∑ j, unitCoeff E (physicalColour pos c) (physicalIndex pos i)
        (physicalIndex pos j) * f (physicalColour pos c) (physicalIndex pos i)
          (physicalIndex pos j)) := by
  let g := fun b (k : Fin p × Fin p) => unitCoeff E b k.1 k.2 * f b k.1 k.2
  have hs (b : Bool) :
      (∑ k : {ij : Fin p × Fin p // ij.1 ≠ ij.2}, g b k.val) =
        ∑ i, ∑ j, g b (physicalIndex pos i, physicalIndex pos j) := by
    trans ∑ k : Fin p × Fin p, g b k
    · rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin p × Fin p => k.1 ≠ k.2) (g b)]
      symm
      apply add_eq_left.mpr
      refine sum_eq_zero fun k _ => ?_
      have he : k.val.1 = k.val.2 := not_not.mp k.property
      simp only [g, he, unitCoeff, hE _ _ _ le_rfl, add_zero, zero_mul]
    · rw [Fintype.sum_prod_type, sum_physicalIndex pos]
      exact sum_congr rfl fun i _ => sum_physicalIndex pos _
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ k : {ij : Fin p × Fin p // ij.1 ≠ ij.2}, g true k.val) +
      (∑ k : {ij : Fin p × Fin p // ij.1 ≠ ij.2}, g false k.val) = _
  rw [hs, hs]
  cases pos <;> cases c <;> simp [physicalColour, g, add_comm]

include hE in
/-- Each line sees exactly the commutator for its strictly triangular
array. The column operation has the sign from the inverse change of basis. -/
theorem shear_sum_entry {w : Option (NCoord p) → ℂ} (hw : w none = 0)
    (pos c : Bool) (s t : Fin p) (hst : s.val + c.toNat ≤ t.val) :
    (∑ k : ShearIndex p, shearCoeff E k * aeval w (shearField k (some (lineEntry pos c s t)))) =
      (∑ j : Fin p, E pos (vertexPos (!c) j) (vertexPos (!c) t) *
        lineVariation pos (fun k => w (some k)) (vertexPos c s) (vertexPos (!c) j)) -
      ∑ i : Fin p, E pos (vertexPos c s) (vertexPos c i) *
        lineVariation pos (fun k => w (some k)) (vertexPos c i) (vertexPos (!c) t) := by
  let f := fun b i j => aeval w (shear b i j (some (lineEntry pos c s t)))
  refine (sum_strict E hE pos c f).trans ?_
  unfold f
  simp only [eval_shear_row hw pos c _ _ s t hst, eval_shear_col hw pos c _ _ s t hst,
    mul_ite, mul_zero]
  rw [sum_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single t]
    · by_cases hj : j ≤ t
      · simp [hj, unitCoeff_local E hE pos (!c) t j hj]
      · have h0 := hE pos (vertexPos (!c) j) (vertexPos (!c) t) (by unfold vertexPos; omega)
        simp [hj, h0]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single s]
    · by_cases hi : s ≤ i
      · simp [hi, unitCoeff_local E hE pos c i s hi]
      · have h0 := hE pos (vertexPos c s) (vertexPos c i) (by unfold vertexPos; omega)
        simp [hi, h0]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp

end SymFun.HookRibbon.OffBlock
