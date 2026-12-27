import StanleyConj.HookRibbonOffBlockClosure
import StanleyConj.HookRibbonInitialLine
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The distance family of circular complexes

Use the equally spaced physical positions of *Exact prefix and circular
counts*, §5 at `prefix_count.md` at `6ea539c`, and *The components of the
circular degeneration for hooks*, §§2–3 at `bdd_circular_loops.md` at
`52e4bc7`. The coordinate `none` is the parameter and `some c` is the
entry in the rescaled matrix. We use `Circular.arrowLength` so that the
costs agree with the prefix order.
-/

noncomputable section

namespace SymFun.HookRibbon.OffBlock

open Geo Circular MvPolynomial

variable {p a b : ℕ}

/-- Cost of the arrow from the column position `X j` to row `Y i`. -/
theorem arrowLength_A (i j : Fin p) :
    arrowLength (.A i j) = Nat.dist (2 * i.val + 1) (2 * j.val) := by
  have h := signedStep_entry true false j i
  change signedStep true (.A i j) = _ at h
  simp only [signedStep, Bool.toNat_false, Nat.dist] at h ⊢
  split at h <;> omega

/-- Reversing an arrow preserves its unsigned physical distance. -/
theorem arrowLength_B (j i : Fin p) :
    arrowLength (.B j i) = Nat.dist (2 * j.val) (2 * i.val + 1) := by
  have h := signedStep_entry true true i j
  change signedStep true (.B j i) = _ at h
  simp only [signedStep, Bool.toNat_true, Nat.dist] at h ⊢
  split at h <;> omega

/-- The unscaled entries at a point of the distance family over any field. -/
def distanceData {K : Type*} [Field K] (x : Option (NCoord p) → K) (c : NCoord p) : K :=
  x none ^ arrowLength c * x (some c)

/-- The punctured distance family. Its vanishing ideal defines the affine
closure used for specialization. -/
def distanceFamily (a b : ℕ) : Set (Option (NCoord (a+b+1)) → ℂ) :=
  {x | x none ≠ 0 ∧ distanceData x ∈ Zset a b}

/-- Select exactly the entries crossing between the block and its complement.
The functions `x` and `y` indicate membership of the two colours in the block. -/
def crossing (x y : Fin p → Bool) : Option (NCoord p) → Bool
  | none => false
  | some (.A i j) => y i != x j
  | some (.B j i) => x j != y i

/-- Independent changes on the two colours preserve both zero products
and the rank bounds. We only use the inverse identities occurring between
the middle factors of the two products. -/
theorem mem_Zset_of_change {x z : NCoord (a+b+1) → ℂ} (hx : x ∈ Zset a b)
    (P P' Q Q' : Matrix (Fin (a+b+1)) (Fin (a+b+1)) ℂ)
    (hp : P' * P = 1) (hq : Q' * Q = 1)
    (ha : matA z = P * matA x * Q') (hb : matB z = Q * matB x * P') :
    z ∈ Zset a b := by
  obtain ⟨hab, hba, hra, hrb⟩ := hx
  change matA z * matB z = 0 ∧ matB z * matA z = 0 ∧
    (matA z).rank ≤ a ∧ (matB z).rank ≤ b
  rw [ha, hb]
  refine ⟨?_, ?_, (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans hra), (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans hrb)⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q', ← Matrix.mul_assoc Q', hq,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matA x), hab,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc P', ← Matrix.mul_assoc P', hp,
      Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (matB x), hba,
      Matrix.zero_mul, Matrix.mul_zero]

/-- Conjugation by minus one on the chosen block is exactly the sign
of the crossing entries, also after rescaling by the physical distances. -/
theorem changeSign_mem_distanceFamily (x y : Fin (a+b+1) → Bool)
    (z : Option (NCoord (a+b+1)) → ℂ) (hz : z ∈ distanceFamily a b) :
    changeSign (crossing x y) z ∈ distanceFamily a b := by
  let diag := fun s : Fin (a+b+1) → Bool =>
    Matrix.diagonal fun i => if s i then (-1 : ℂ) else 1
  have hdiag (s : Fin (a+b+1) → Bool) : diag s * diag s = 1 := by
    unfold diag
    rw [Matrix.diagonal_mul_diagonal]
    refine Eq.trans ?_ (Matrix.diagonal_one (n := Fin (a+b+1)) (α := ℂ))
    apply congrArg Matrix.diagonal
    funext i
    cases s i <;> simp
  refine ⟨hz.1, mem_Zset_of_change hz.2 _ _ _ _ (hdiag y) (hdiag x) ?_ ?_⟩
  · ext i j
    unfold diag
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    cases hy : y i <;> cases hx : x j <;>
      simp [matA, distanceData, changeSign, crossing, hy, hx]
  · ext j i
    unfold diag
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    cases hx : x j <;> cases hy : y i <;>
      simp [matB, distanceData, changeSign, crossing, hy, hx]

end SymFun.HookRibbon.OffBlock
