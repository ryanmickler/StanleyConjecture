import StanleyConj.HookRibbonFibrePath

/-!
# Polynomial paths with prescribed relative orders of the pivots

This extends the residual-block argument in `HookRibbonFibrePath` for
Codex, `bdd_hook_germ.md` at `52e4bc7`, §§3–4. Given an arbitrary natural
number `m`, put `k = m+2`. The two pivots have orders `(m+1)n` and `n`,
so the order of `U` is strictly greater than `m` times the order of `V`.
On the residual block of dimension `n = i+j+1`, we use exponents
`k(j+1)-1` and `ki+1`. The determinant identity fixes the first pivot.
-/

noncomputable section

namespace SymFun.HookRibbon.Fibre

open Module LinearMap Geo

variable {a b p n : ℕ}

section Path

variable {R S : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup S] [Module ℂ S]
variable (e d : (R × S × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin p → ℂ))

/-- A polynomial path with the ratio of the pivot orders equal to `m+1`.
The first residual exponent is written as `(m+2)j+(m+1)` to avoid subtraction. -/
def orderPath (i j m : ℕ) : YCoord p → Polynomial ℂ
  | .A l r => blockPoly e d 0 ((m+2)*n) ((m+2)*j+(m+1)) l r
  | .B l r => blockPoly d e ((m+2)*n) 0 ((m+2)*i+1) l r
  | .U => Polynomial.C (pivotUnit e d) * Polynomial.X ^ ((m+1)*n)
  | .V => Polynomial.C (pivotUnit e d)⁻¹ * Polynomial.X ^ n

/-- The first matrix on the path in the independent coordinates. -/
theorem ymatA_orderPath (i j m : ℕ) (t : ℂ) :
    ymatA (point (orderPath e d i j m) t) =
      blockMatrix e d 1 (t^((m+2)*n)) (t^((m+2)*j+(m+1))) := by
  ext l r
  simpa only [pow_zero, ymatA, point, orderPath] using
    eval_blockPoly e d 0 ((m+2)*n) ((m+2)*j+(m+1)) t l r

/-- The second matrix has the complementary exponents. -/
theorem ymatB_orderPath (i j m : ℕ) (t : ℂ) :
    ymatB (point (orderPath e d i j m) t) =
      blockMatrix d e (t^((m+2)*n)) 1 (t^((m+2)*i+1)) := by
  ext l r
  simpa only [pow_zero, ymatB, point, orderPath] using
    eval_blockPoly d e ((m+2)*n) 0 ((m+2)*i+1) t l r

/-- The constant factors in the two pivots cancel and their orders sum to `(m+2)n`. -/
theorem orderPath_product (i j m : ℕ) (t : ℂ) :
    point (orderPath e d i j m) t .U * point (orderPath e d i j m) t .V = t^((m+2)*n) := by
  simp only [point, orderPath, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pivotUnit_ne_zero e d), one_mul, ← pow_add,
    Nat.succ_mul (m+1) n]

/-- With `j` the residual second rank, the total determinant exponent is
`(m+1)n + (m+2)nb`. The scalar unit in the first pivot gives the prescribed sign. -/
theorem det_ymatA_orderPath [FiniteDimensional ℂ R] [FiniteDimensional ℂ S]
    (i j m : ℕ) (hb : finrank ℂ S + j = b) (t : ℂ) :
    (ymatA (point (orderPath e d i j m) t)).det =
      (-1 : ℂ)^p * point (orderPath e d i j m) t .U * (t^((m+2)*n))^b := by
  rw [ymatA_orderPath, det_blockMatrix, one_pow, one_mul, finrank_fintype_fun_eq_card,
    Fintype.card_fin]
  have hsign : (-1 : ℂ)^p * pivotUnit e d = ↑(changeDet e d) :=
    mul_div_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hexp : (m+2)*n * finrank ℂ S + ((m+2)*j+(m+1))*n =
      (m+1)*n + (m+2)*n*b := by rw [← hb]; ring
  simp only [point, orderPath, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← mul_assoc ((-1 : ℂ)^p), hsign, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, hexp]

end Path

/-- The higher-order path has its punctured line in the defining open set
for every natural `m`. -/
theorem orderPath_mem_Yopen {R S : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup S]
    [Module ℂ S] [FiniteDimensional ℂ R] [FiniteDimensional ℂ S]
    (e d : (R × S × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (a+b+1) → ℂ))
    (i j m : ℕ) (hn : i + j + 1 = n) (hb : finrank ℂ S + j = b) {t : ℂ} (ht : t ≠ 0) :
    point (orderPath e d i j m) t ∈ Yopen a b := by
  have hpow : t^((m+2)*j+(m+1)) * t^((m+2)*i+1) = t^((m+2)*n) := by
    rw [← pow_add, ← hn]
    congr 1
    ring
  unfold Yopen
  simp only [Set.mem_ofPred_eq, orderPath_product]
  refine ⟨pow_ne_zero _ ht, ?_, ?_, det_ymatA_orderPath e d i j m hb t⟩
  · rw [ymatA_orderPath, ymatB_orderPath]
    exact blockMatrix_mul e d (one_mul _) (mul_one _) hpow
  · rw [ymatB_orderPath, ymatA_orderPath]
    exact blockMatrix_mul d e (mul_one _) (one_mul _) ((mul_comm _ _).trans hpow)

/-- Every point of the rank-bounded circular complex admits paths on which
`V` has positive order `n` and `U` has order `(m+1)n`, for arbitrary `m`.
The two leading coefficients are inverse units. -/
theorem exists_orderPath {x : NCoord (a+b+1) → ℂ} (hx : x ∈ Zset a b) (m : ℕ) :
    ∃ (P : YCoord (a+b+1) → Polynomial ℂ) (n : ℕ) (c : ℂ),
      n ≠ 0 ∧ c ≠ 0 ∧ point P 0 = zeroPivots x ∧
      (∀ t : ℂ, t ≠ 0 → point P t ∈ Yopen a b) ∧
      P .U = Polynomial.C c * Polynomial.X ^ ((m+1)*n) ∧
      P .V = Polynomial.C c⁻¹ * Polynomial.X ^ n := by
  obtain ⟨hAB, hBA, hr, hs⟩ := hx
  let f := (matA x).mulVecLin
  let g := (matB x).mulVecLin
  let i := a - (matA x).rank
  let j := b - (matB x).rank
  let n := i + j + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have hdim : finrank ℂ (range f) + finrank ℂ (range g) + n =
      finrank ℂ (Fin (a+b+1) → ℂ) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin]
    change (matA x).rank + (matB x).rank + (i + j + 1) = _
    unfold i j
    omega
  have hfg : f.comp g = 0 := by
    rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_zero]
  have hgf : g.comp f = 0 := by
    rw [← Matrix.mulVecLin_mul, hBA, Matrix.mulVecLin_zero]
  obtain ⟨e, d, hf, hg⟩ := simultaneous_blocks f g hfg hgf hdim
  refine ⟨orderPath e d i j m, n, pivotUnit e d, hn, pivotUnit_ne_zero e d, ?_,
    fun _ ht => orderPath_mem_Yopen e d i j m rfl (Nat.add_sub_of_le hs) ht, rfl, rfl⟩
  have hz : (m+2)*n ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) hn
  have hA : ymatA (point (orderPath e d i j m) 0) = matA x := by
    rw [ymatA_orderPath, zero_pow hz, zero_pow (by omega : (m+2)*j+(m+1) ≠ 0)]
    apply Matrix.toLin'.injective
    rw [blockMatrix, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro y
    have h := hf (d.symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    change e (blocks 1 0 0 (d.symm y)) = f y
    rw [blocks_apply, one_smul, zero_smul, zero_smul, h]
  have hB : ymatB (point (orderPath e d i j m) 0) = matB x := by
    rw [ymatB_orderPath, zero_pow hz, zero_pow (Nat.succ_ne_zero _)]
    apply Matrix.toLin'.injective
    rw [blockMatrix, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro y
    have h := hg (e.symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    change d (blocks 0 1 0 (e.symm y)) = g y
    rw [blocks_apply, one_smul, zero_smul, zero_smul, h]
  funext c
  cases c with
  | A l r => exact congrArg (fun M => M l r) hA
  | B l r => exact congrArg (fun M => M l r) hB
  | U | V => simp [point, orderPath, zeroPivots, zero_pow hn,
      zero_pow (mul_ne_zero (Nat.succ_ne_zero m) hn)]

end SymFun.HookRibbon.Fibre
