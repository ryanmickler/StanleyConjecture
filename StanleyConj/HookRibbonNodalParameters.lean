import StanleyConj.HookRibbonNodalChanges
import StanleyConj.HookRibbonNodalDifferential

/-!
# The universal family of plane matrices at a hook

For the map in §2 of Codex, `bdd_hook_germ.md` at `52e4bc7`, the two
physical multiplication matrices are polynomial functions of the
coefficients of `P,Q,U,V,C,D` in this order. Their constant values are
the two shifts of the monomial chart. The degree restrictions are
encoded by the finite index sets, also when a polynomial list is empty.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA
open MvPolynomial (X eval)
variable {σ ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- An evaluation with all coefficients parameter variables vanishes at the origin. -/
theorem atZero_terms (r : Fin n → σ) (A : Family σ ι) :
    atZero (terms (fun i => X (r i) : Fin n → MvPolynomial σ ℂ) A) = 0 := by
  simp only [terms, map_sum, atZero_smul, MvPolynomial.eval_X, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero]

/-- At zero only the variations of the coefficients contribute to a
polynomial whose coefficients are parameters. -/
theorem variation_terms [Fintype σ] (v : σ → ℂ) (S : Matrix ι ι ℂ)
    (r : Fin n → σ) (A : Family σ ι) :
    variation v S (terms (fun i => X (r i) : Fin n → MvPolynomial σ ℂ) A) =
      terms (fun i => v (r i)) (atZero A) := by
  simp only [terms, map_sum, variation_X_smul, map_pow]

/-- The full plane parameter list, with the two changes ordered as in `chartChanges`. -/
abbrev Param (a b : ℕ) := ((Fin a ⊕ Fin b) ⊕ (Unit ⊕ Unit)) ⊕ (Fin b ⊕ Fin a)

variable {a b : ℕ} {R : Type}

/-- The coefficients and pivots of (6) in a full list of parameters. -/
def dataOf (r : Param a b → R) : Data R a b :=
  ⟨fun i => r (.inl (.inl (.inl i))), fun j => r (.inl (.inl (.inr j))),
   r (.inl (.inr (.inl ()))), r (.inl (.inr (.inr ())))⟩

/-- The coefficients of `C,D` in a full list of parameters. -/
def changesOf (r : Param a b → R) : Changes R a b := r ∘ Sum.inr

variable (a b : ℕ)

/-- The generic nodal parameters over the polynomial ring of the whole family. -/
def generic : Data (MvPolynomial (Param a b) ℂ) a b := dataOf X

/-- The generic pair of triangular coordinate changes. -/
def genericChanges : Changes (MvPolynomial (Param a b) ℂ) a b := changesOf X

/-- Multiplication by the original plane abscissa in the generic transported basis. -/
def planeX := (generic a b).physicalX (genericChanges a b)

/-- Multiplication by the original plane ordinate in the generic transported basis. -/
def planeY := (generic a b).physicalY (genericChanges a b)

/-- The generic nodal border coefficients vanish at the parameter origin. -/
theorem generic_chart_zero :
    eval (0 : Param a b → ℂ) ∘ (generic a b).chart = 0 := by
  funext k
  simp only [Function.comp_apply, Data.chart]
  split <;> split <;>
    simp only [Data.endX, Data.endY, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, map_sub, map_neg, map_sum, map_mul, generic, dataOf,
      MvPolynomial.eval_X, Pi.zero_apply, zero_mul, neg_zero, sub_zero, Finset.sum_const_zero]

/-- The horizontal nodal matrix at zero is the horizontal shift. -/
theorem atZero_matX : atZero (generic a b).matX = mat0 (hookShape a b) .x := by
  rw [Data.matX, atZero, UnionCorr.map_mulMat, generic_chart_zero]
  rfl

/-- The vertical nodal matrix at zero is the vertical shift. -/
theorem atZero_matY : atZero (generic a b).matY = mat0 (hookShape a b) .y := by
  rw [Data.matY, atZero, UnionCorr.map_mulMat, generic_chart_zero]
  rfl

/-- The original ordinate at zero is the vertical shift of the hook. -/
theorem atZero_planeY : atZero (planeY a b) = mat0 (hookShape a b) .y := by
  erw [planeY, Data.physicalY, map_add, atZero_matY,
    atZero_terms (fun i : Fin a => (Sum.inr (.inr i) : Param a b)), add_zero]

/-- The original abscissa at zero is the horizontal shift of the hook. -/
theorem atZero_planeX : atZero (planeX a b) = mat0 (hookShape a b) .x := by
  erw [planeX, Data.physicalX, map_add, atZero_matX,
    atZero_terms (fun j : Fin b => (Sum.inr (.inl j) : Param a b)), add_zero]

end SymFun.HookRibbon.Nodal
