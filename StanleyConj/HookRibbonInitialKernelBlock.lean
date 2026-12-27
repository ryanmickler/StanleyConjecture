import StanleyConj.HookRibbonInitialKernelTilt

/-!
# Regular extension of the selected columns

Codex, `bdd_circular_facets.md` §4 (5)–(6), at 52e4bc7 (unpublished).
Use the adjugate of the source basis to extend the incoming values. On
each nonzero fibre the normalized basis changes conjugate the two-sided
endpoint rescaling to an entrywise rescaling of the matrix of free
coefficients.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.KernelTilt

open Finset Matrix Polynomial

variable {p : ℕ} (U V : KernelTilt p) (w : Fin p → ℕ) (A : Matrix (Fin p) (Fin p) ℂ)

/-- The regular block W of (6), from source basis U to target basis V. -/
def block : Matrix (Fin p) (Fin p) (Polynomial ℂ) :=
  V.incoming w * A.map C * (U.basis w).adjugate

/-- Multiplication by the source basis recovers the prescribed values
on that basis, over the entire parameter line. -/
theorem block_mul_basis : block U V w A * U.basis w = V.incoming w * A.map C := by
  rw [block,Matrix.mul_assoc,Matrix.adjugate_mul,U.basis_det,one_smul,Matrix.mul_one]

/-- Entrywise form of (6) evaluated at any parameter. -/
theorem block_mul_basis_eval (z : ℂ) (r x : Fin p) :
    ∑ j, (block U V w A r j).eval z * (U.basis w j x).eval z =
      ∑ i, (V.incoming w r i).eval z * A i x := by
  have h := congrArg (fun M => Polynomial.eval z (M r x)) (block_mul_basis U V w A)
  simpa only [Matrix.mul_apply,Matrix.map_apply,eval_finsetSum,eval_mul,eval_C] using h

/-- Equation (5) on the source basis. The value at zero annihilates
columns with zero coefficients and otherwise has the selected values. -/
theorem block_zero (hw : StrictMono w) (r x : Fin p) :
    ∑ j, (block U V w A r j).eval 0 * U.K j x =
      ∑ i, V.g r (V.last i) * V.K (V.last i) i * A i x := by
  simpa only [U.basis_zero hw,V.incoming_zero hw] using block_mul_basis_eval U V w A 0 r x

/-- The arrow coefficients in the normalized bases on a nonzero fibre. -/
def scaledCoeffs (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i x => z ^ (2*w (V.last i)) * A i x * z ^ w x / z ^ w i

/-- The two-sided rescaling T W T on the full square. -/
def scaledBlock (z : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun r x => z ^ (w x + w r) * (block U V w A r x).eval z

/-- **Endpoint conjugacy in every size.** In the normalized triangular
bases, T W T only uses the entries allowed by A. The same choice of
basis on each colour works for its incoming and outgoing blocks. -/
theorem scaledBlock_mul (hw : StrictMono w) {z : ℂ} (hz : z ≠ 0) :
    scaledBlock U V w A z * U.normalized w z =
      V.normalized w z * scaledCoeffs V w A z := by
  ext r x
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _ = (∑ j, (block U V w A r j).eval z * (U.basis w j x).eval z) * (z ^ w r * z ^ w x) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      simp only [scaledBlock,normalized,Matrix.of_apply,pow_add]
      field_simp
    _ = _ := by
      rw [block_mul_basis_eval,sum_mul]
      apply sum_congr rfl
      intro i _
      simp only [normalized,scaledCoeffs,Matrix.of_apply]
      have he := V.incoming_scale hw.monotone z r i
      rw [two_mul,pow_add] at he
      field_simp
      linear_combination A i x * he

end SymFun.HookRibbon.Circular.KernelTilt
