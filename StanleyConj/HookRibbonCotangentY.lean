import StanleyConj.HookRibbonFibre
import StanleyConj.UnionTCFiltration

/-!
# The cotangent space of the hook matrix germ at the origin

We use the open equations (1) and the rank bounds (3) of Codex,
*The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md`, §1 at `52e4bc7` (unpublished).
Every equation of the scheme tangent cone has zero constant term. When
both ranks are positive its linear part vanishes as well. We prove this
directly from the vanishing ideal. Matrix axes lie in the zero-pivot
fibre and two diagonal paths separate the pivots.
No scheme-theoretic identification of the fibre is required.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo MvPolynomial UnionCorr

variable {p a b : ℕ}

namespace CotangentY

local notation "T" => (Polynomial.X : Polynomial ℂ)

/-- If coordinate `i` equals `T^k` and every other coordinate has higher order,
the coefficient at order `k > 0` after substitution is the linear coefficient
of `i`. The coefficient at zero is preserved as well. -/
theorem coeff_path {σ : Type*} [DecidableEq σ] (P : σ → Polynomial ℂ)
    (i : σ) {k : ℕ} (hk : 0 < k) (hi : P i = T ^ k)
    (ho : ∀ j, j ≠ i → T ^ (k + 1) ∣ P j) (f : MvPolynomial σ ℂ) :
    (aeval P f).coeff 0 = coeff 0 f ∧
    (aeval P f).coeff k = coeff (Finsupp.single i 1) f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hn : (0 : σ →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [Polynomial.coeff_C, coeff_C, hk.ne', hn]
  | add f g hf hg =>
    simp only [map_add, Polynomial.coeff_add, coeff_add, hf.1, hf.2, hg.1, hg.2, and_self]
  | mul_X f j hf =>
    rw [map_mul, aeval_X, coeff_mul_X', coeff_mul_X']
    by_cases h : j = i
    · subst j
      simp [hi, Polynomial.coeff_mul_X_pow', hk.ne, hf.1]
    · have hd := Polynomial.X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (ho j h) (aeval P f))
      simp [hd 0 (by omega), hd k (by omega), h]

/-- A matrix with a single possibly nonzero entry has rank at most one. -/
theorem rank_entry (i j : Fin p) (t : ℂ) :
    (Matrix.of fun l m : Fin p => if l = i ∧ m = j then t else 0).rank ≤ 1 := by
  let w : Fin p → ℂ := fun l => if l = i then t else 0
  let v : Fin p → ℂ := fun m => if m = j then 1 else 0
  have he : (Matrix.of fun l m : Fin p => if l = i ∧ m = j then t else 0) =
      Matrix.vecMulVec w v := by
    ext l m
    by_cases hl : l = i <;> by_cases hm : m = j <;> simp [Matrix.vecMulVec_apply, w, v, hl, hm]
  rw [he]
  exact Matrix.rank_vecMulVec_le _ _

/-- A coordinate line in either matrix satisfies the two zero-product
equations and the rank bounds when both ranks are positive. -/
theorem axis_mem_Zset (ha : 0 < a) (hb : 0 < b) (i : NCoord (a+b+1)) (t : ℂ) :
    (fun j => if j = i then t else 0) ∈ Zset a b := by
  cases i with
  | A i j =>
    let x : NCoord (a+b+1) → ℂ := fun l => if l = .A i j then t else 0
    have hB : matB x = 0 := by ext; simp [matB, x]
    have hA : matA x = Matrix.of (fun l m => if l = i ∧ m = j then t else 0) := by
      ext l m
      simp [matA, x]
    change x ∈ Zset a b
    simp only [Zset, Set.mem_ofPred_eq, hA, hB, mul_zero, zero_mul, Matrix.rank_zero,
      Nat.zero_le, true_and, and_true]
    exact (rank_entry i j t).trans ha
  | B i j =>
    let x : NCoord (a+b+1) → ℂ := fun l => if l = .B i j then t else 0
    have hA : matA x = 0 := by ext; simp [matA, x]
    have hB : matB x = Matrix.of (fun l m => if l = i ∧ m = j then t else 0) := by
      ext l m
      simp [matB, x]
    change x ∈ Zset a b
    simp only [Zset, Set.mem_ofPred_eq, hB, hA, mul_zero, zero_mul, Matrix.rank_zero,
      Nat.zero_le, true_and]
    exact (rank_entry i j t).trans hb

/-- Vanishing along an entire coordinate line kills the corresponding
linear coefficient, by taking the coefficient of the parameter. -/
theorem coeff_axis {σ : Type*} [DecidableEq σ] (i : σ) (f : MvPolynomial σ ℂ)
    (h : ∀ t : ℂ, aeval (fun j => if j = i then t else 0) f = 0) :
    coeff (Finsupp.single i 1) f = 0 := by
  let P : σ → Polynomial ℂ := fun j => if j = i then T else 0
  have hP : aeval P f = 0 := by
    apply Polynomial.funext
    intro t
    have he := comp_aeval_apply P (Polynomial.aeval t) f
    simp only [Polynomial.coe_aeval_eq_eval] at he
    rw [he, Polynomial.eval_zero]
    simpa [P, apply_ite] using h t
  rw [← (coeff_path P i (k := 1) (by decide) (by simp [P])
    (by intro j hj; simp [P, hj]) f).2, hP, Polynomial.coeff_zero]

/-- A diagonal polynomial path with matrices `-T^x I`, `-T^y I` and pivots
`T^r`, `T^s`. The minus signs give the determinant sign in (1). -/
def diagonalPath (x y r s : ℕ) : YCoord p → Polynomial ℂ
  | .A i j => if i = j then -(T ^ x) else 0
  | .B i j => if i = j then -(T ^ y) else 0
  | .U => T ^ r
  | .V => T ^ s

/-- The product and determinant conditions on the exponents suffice to put
the punctured diagonal path in the defining open set. -/
theorem diagonalPath_mem {x y r s : ℕ} (hxy : x+y = r+s)
    (hdet : x * (a+b+1) = r + (r+s)*b) (t : ℂ) (ht : t ≠ 0) :
    Fibre.point (diagonalPath x y r s) t ∈ Yopen a b := by
  let z : YCoord (a+b+1) → ℂ := Fibre.point (diagonalPath x y r s) t
  have hA : ymatA z = (-(t ^ x)) • (1 : Matrix _ _ ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [ymatA, z, Fibre.point, diagonalPath, h]
  have hB : ymatB z = (-(t ^ y)) • (1 : Matrix _ _ ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [ymatB, z, Fibre.point, diagonalPath, h]
  have hU : z .U = t ^ r := by simp [z, Fibre.point, diagonalPath]
  have hV : z .V = t ^ s := by simp [z, Fibre.point, diagonalPath]
  change z ∈ Yopen a b
  rw [Yopen, Set.mem_ofPred_eq, hA, hB, hU, hV, ← pow_add]
  refine ⟨pow_ne_zero _ ht, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, one_mul, smul_smul, neg_mul_neg, ← pow_add, hxy]
  · rw [Matrix.smul_mul, one_mul, smul_smul, neg_mul_neg, ← pow_add, Nat.add_comm y, hxy]
  · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, neg_pow, ← pow_mul,
      hdet, pow_add t, pow_mul t, mul_assoc]

/-- A diagonal entry of exponent greater than `k`, or a zero off-diagonal
entry, contributes nothing through order `k`. -/
theorem dvd_entry {x k : ℕ} (h : k < x) (i j : Fin p) :
    T ^ (k+1) ∣ if i = j then -(T ^ x) else 0 := by
  split
  · exact dvd_neg.mpr (pow_dvd_pow _ h)
  · exact dvd_zero _

/-- When `b > 0` the first pivot is the unique coordinate of order `p` on
a diagonal path with product `T^(p*(p+2))`. -/
theorem coeff_U (hb : 0 < b) {f : MvPolynomial (YCoord (a+b+1)) ℂ}
    (hf : f ∈ Yideal a b) : coeff (Finsupp.single YCoord.U 1) f = 0 := by
  let n := a+b+1
  let x := b*(n+2)+1
  let y := a*(n+2)+n+1
  let s := n*(n+1)
  have hn : 0 < n := Nat.succ_pos _
  have hx : n < x := by
    have := Nat.le_mul_of_pos_left (n+2) hb
    omega
  have hy : n < y := by omega
  have hs : n < s := lt_mul_of_one_lt_right hn (by omega : 1 < n+1)
  have hp := Fibre.vanishes_on_path
    (diagonalPath_mem (x := x) (y := y) (r := n) (s := s)
      (by unfold x y s n; ring) (by unfold x s n; ring)) hf
  have ho : ∀ j : YCoord (a+b+1), j ≠ .U → T ^ (n+1) ∣ diagonalPath x y n s j := by
    intro j hj
    cases j with
    | A i j => exact dvd_entry hx i j
    | B i j => exact dvd_entry hy i j
    | U => exact (hj rfl).elim
    | V => exact pow_dvd_pow _ hs
  rw [← (coeff_path _ .U hn rfl ho f).2, hp, Polynomial.coeff_zero]

/-- When `a > 0` the complementary exponents isolate the second pivot
at the same order `p`. -/
theorem coeff_V (ha : 0 < a) {f : MvPolynomial (YCoord (a+b+1)) ℂ}
    (hf : f ∈ Yideal a b) : coeff (Finsupp.single YCoord.V 1) f = 0 := by
  let n := a+b+1
  let x := b*(n+2)+n+1
  let y := a*(n+2)+1
  let r := n*(n+1)
  have hn : 0 < n := Nat.succ_pos _
  have hx : n < x := by omega
  have hy : n < y := by
    have := Nat.le_mul_of_pos_left (n+2) ha
    omega
  have hr : n < r := lt_mul_of_one_lt_right hn (by omega : 1 < n+1)
  have hp := Fibre.vanishes_on_path
    (diagonalPath_mem (x := x) (y := y) (r := r) (s := n)
      (by unfold x y r n; ring) (by unfold x r n; ring)) hf
  have ho : ∀ j : YCoord (a+b+1), j ≠ .V → T ^ (n+1) ∣ diagonalPath x y r n j := by
    intro j hj
    cases j with
    | A i j => exact dvd_entry hx i j
    | B i j => exact dvd_entry hy i j
    | U => exact pow_dvd_pow _ hr
    | V => exact (hj rfl).elim
  rw [← (coeff_path _ .V hn rfl ho f).2, hp, Polynomial.coeff_zero]

/-- Every polynomial vanishing on the open germ has zero linear part
for positive ranks. Matrix entries are detected on the zero-pivot
fibre and the two pivots on separate polynomial paths. -/
theorem no_linear (ha : 0 < a) (hb : 0 < b)
    {f : MvPolynomial (YCoord (a+b+1)) ℂ} (hf : f ∈ Yideal a b)
    (i : YCoord (a+b+1)) : coeff (Finsupp.single i 1) f = 0 := by
  cases i with
  | U => exact coeff_U hb hf
  | V => exact coeff_V ha hf
  | A i j =>
    apply coeff_axis
    intro t
    have he : (fun l : YCoord (a+b+1) => if l = .A i j then t else 0) =
        Fibre.zeroPivots (fun l => if l = .A i j then t else 0) := by
      funext l
      cases l <;> simp [Fibre.zeroPivots]
    rw [he]
    exact Fibre.zeroPivots_mem (axis_mem_Zset ha hb (.A i j) t) f hf
  | B i j =>
    apply coeff_axis
    intro t
    have he : (fun l : YCoord (a+b+1) => if l = .B i j then t else 0) =
        Fibre.zeroPivots (fun l => if l = .B i j then t else 0) := by
      funext l
      cases l <;> simp [Fibre.zeroPivots]
    rw [he]
    exact Fibre.zeroPivots_mem (axis_mem_Zset ha hb (.B i j) t) f hf

end CotangentY

/-- At all ranks the origin belongs to the hook germ. Every polynomial
in its scheme tangent cone ideal has zero constant coefficient. -/
theorem tangentCone_Y_no_constant (f : MvPolynomial (YCoord (a+b+1)) ℂ)
    (hf : f ∈ tangentConeIdeal (Yideal a b)) : coeff 0 f = 0 := by
  obtain ⟨g, hg, _, he⟩ := (StairTC.mem_tangentConeIdeal_iff _ _).mp hf 0
  have hZ : (0 : NCoord (a+b+1) → ℂ) ∈ Zset a b := by
    have hA : matA (0 : NCoord (a+b+1) → ℂ) = 0 := rfl
    have hB : matB (0 : NCoord (a+b+1) → ℂ) = 0 := rfl
    simp [Zset, hA, hB]
  have h0 := Fibre.zeroPivots_mem hZ g hg
  have hz : Fibre.zeroPivots (0 : NCoord (a+b+1) → ℂ) = 0 := by
    funext i
    cases i <;> rfl
  rw [hz, aeval_eq_eval, eval_zero, constantCoeff_eq] at h0
  simpa [coeff_homogeneousComponent, h0] using congrArg (coeff 0) he.symm

/-- For positive ranks `a,b`, every linear coefficient of every polynomial
in the scheme tangent cone ideal of `Y_{a,b}` vanishes. Thus the full list
of matrix entries and pivots is independent in the cotangent space. -/
theorem tangentCone_Y_no_linear (ha : 0 < a) (hb : 0 < b)
    (f : MvPolynomial (YCoord (a+b+1)) ℂ) (hf : f ∈ tangentConeIdeal (Yideal a b))
    (i : YCoord (a+b+1)) : coeff (Finsupp.single i 1) f = 0 := by
  obtain ⟨g, hg, _, he⟩ := (StairTC.mem_tangentConeIdeal_iff _ _).mp hf 1
  simpa [coeff_homogeneousComponent, Finsupp.degree_single, CotangentY.no_linear ha hb hg i]
    using congrArg (coeff (Finsupp.single i 1)) he.symm

end SymFun.HookRibbon
