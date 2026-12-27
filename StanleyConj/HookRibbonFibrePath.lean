import StanleyConj.HookRibbonFibreBasis

/-!
# Polynomial paths in the two-pivot hook germ

For a point of ranks `r,s` put `n = p-r-s`. Apply the origin path of
Codex, `bdd_hook_germ.md` at `52e4bc7`, §3, to the remaining block of §4
with ranks `a-r,b-s`. We use positive signs on its two diagonal scalars
and absorb the sign in (1) into the pivots. The calculation here gives a
single polynomial path in the original coordinates. Each nonzero
parameter gives a point of `Yopen`, and the parameter zero gives the
original pair with both pivots zero.
-/

noncomputable section

namespace SymFun.HookRibbon.Fibre

open Module LinearMap Geo

variable {p a b n : ℕ}

section Blocks

variable {R S T : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup S] [Module ℂ S]
  [AddCommGroup T] [Module ℂ T]

/-- The endomorphism acting by the three specified scalars on the three blocks. -/
def blocks (u v w : ℂ) : Module.End ℂ (R × S × T) :=
  prodMap (u • LinearMap.id) (prodMap (v • LinearMap.id) (w • LinearMap.id))

/-- Evaluation of a block scalar map on a tuple. -/
theorem blocks_apply (u v w : ℂ) (x : R × S × T) :
    blocks u v w x = (u • x.1, v • x.2.1, w • x.2.2) := rfl

variable (e d : (R × S × T) ≃ₗ[ℂ] (Fin p → ℂ))

/-- A block scalar map in the independent target and source coordinates `e,d`. -/
def blockMatrix (u v w : ℂ) : Matrix (Fin p) (Fin p) ℂ :=
  toMatrix' (e.toLinearMap ∘ₗ blocks u v w ∘ₗ d.symm.toLinearMap)

/-- Complementary scalar blocks give a scalar product in the original coordinates. -/
theorem blockMatrix_mul {u v w u' v' w' z : ℂ} (hu : u * u' = z)
    (hv : v * v' = z) (hw : w * w' = z) :
    blockMatrix e d u v w * blockMatrix d e u' v' w' = z • (1 : Matrix _ _ ℂ) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, blockMatrix, blockMatrix, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', map_smul, Matrix.toLin'_one]
  apply LinearMap.ext
  intro x
  simp only [comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, blocks_apply,
    smul_smul, hu, hv, hw, LinearMap.smul_apply, id_apply]
  exact (e.map_smul z (e.symm x)).trans (by rw [LinearEquiv.apply_symm_apply])

/-- The determinant of the change from source coordinates to target coordinates. -/
def changeDet : ℂˣ := LinearEquiv.det (d.symm.trans e)

/-- The independent coordinate changes contribute a constant unit to the determinant.
The remaining factors are the scalar powers for each block. -/
theorem det_blockMatrix [FiniteDimensional ℂ R] [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ T] (u v w : ℂ) :
    (blockMatrix e d u v w).det =
      ↑(changeDet e d) * (u ^ finrank ℂ R * (v ^ finrank ℂ S * w ^ finrank ℂ T)) := by
  have he : e.toLinearMap ∘ₗ blocks u v w ∘ₗ d.symm.toLinearMap =
      (d.symm.trans e).toLinearMap ∘ₗ
        (d.toLinearMap ∘ₗ blocks u v w ∘ₗ d.symm.toLinearMap) := by
    apply LinearMap.ext
    intro x
    simp
  rw [blockMatrix, det_toMatrix', he, det_comp, det_conj, changeDet, LinearEquiv.coe_det]
  simp only [blocks, det_prodMap, det_smul, det_id, mul_one]

/-- Polynomial entries of a block matrix with monomial block scalars. The
three coefficients are the coordinate images of the three projections. -/
def blockPoly (i j k : ℕ) (l m : Fin p) : Polynomial ℂ :=
  let x := d.symm (Pi.single m 1)
  Polynomial.X ^ i * Polynomial.C (e (x.1, 0, 0) l) +
    Polynomial.X ^ j * Polynomial.C (e (0, x.2.1, 0) l) +
    Polynomial.X ^ k * Polynomial.C (e (0, 0, x.2.2) l)

/-- Evaluating the polynomial entries recovers the block matrix at the same parameter. -/
theorem eval_blockPoly (i j k : ℕ) (t : ℂ) (l m : Fin p) :
    (blockPoly e d i j k l m).eval t = blockMatrix e d (t^i) (t^j) (t^k) l m := by
  let x := d.symm (Pi.single m 1)
  have hx : blocks (t^i) (t^j) (t^k) x =
      t^i • (x.1, (0 : S), (0 : T)) + t^j • ((0 : R), x.2.1, (0 : T)) +
        t^k • ((0 : R), (0 : S), x.2.2) := by
    ext <;> simp [blocks_apply]
  rw [blockMatrix, toMatrix'_apply]
  change _ = e (blocks (t^i) (t^j) (t^k) x) l
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [blockPoly, x, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end Blocks

/-- The ambient point of the two-pivot germ above a pair of matrices,
with both pivots set to zero. -/
def zeroPivots (x : NCoord p → ℂ) : YCoord p → ℂ
  | .A i j => x (.A i j)
  | .B i j => x (.B i j)
  | .U | .V => 0

/-- Evaluate all coordinates of a polynomial path at the same parameter. -/
def point (P : YCoord p → Polynomial ℂ) (t : ℂ) (i : YCoord p) : ℂ :=
  (P i).eval t

section Path

variable {R S : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup S] [Module ℂ S]
variable (e d : (R × S × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin p → ℂ))

/-- The constant in the first pivot compensates for the sign in the
determinant equation and the two independent changes of coordinates. -/
def pivotUnit : ℂ := ↑(changeDet e d) / (-1 : ℂ)^p

/-- The determinant adjustment is nonzero in every rank. -/
theorem pivotUnit_ne_zero : pivotUnit e d ≠ 0 :=
  div_ne_zero (changeDet e d).ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- For residual ranks `i,j` and residual size `n=i+j+1`, keep the original
identity blocks in the two arrows. Put powers `2j+1,2i+1` on the remaining
block, and use reciprocal constant factors in the two pivots. -/
def path (i j : ℕ) : YCoord p → Polynomial ℂ
  | .A l m => blockPoly e d 0 (2*n) (2*j+1) l m
  | .B l m => blockPoly d e (2*n) 0 (2*i+1) l m
  | .U => Polynomial.C (pivotUnit e d) * Polynomial.X ^ n
  | .V => Polynomial.C (pivotUnit e d)⁻¹ * Polynomial.X ^ n

/-- The first matrix on the path has scalar blocks `1,t^(2n),t^(2j+1)`. -/
theorem ymatA_path (i j : ℕ) (t : ℂ) :
    ymatA (point (path e d i j) t) = blockMatrix e d 1 (t^(2*n)) (t^(2*j+1)) := by
  ext l m
  simpa only [pow_zero, ymatA, point, path] using eval_blockPoly e d 0 (2*n) (2*j+1) t l m

/-- The second matrix on the path has complementary scalar blocks. -/
theorem ymatB_path (i j : ℕ) (t : ℂ) :
    ymatB (point (path e d i j) t) = blockMatrix d e (t^(2*n)) 1 (t^(2*i+1)) := by
  ext l m
  simpa only [pow_zero, ymatB, point, path] using eval_blockPoly d e (2*n) 0 (2*i+1) t l m

/-- The pivot product on the path is exactly `t^(2n)`. -/
theorem pivot_product (i j : ℕ) (t : ℂ) :
    point (path e d i j) t .U * point (path e d i j) t .V = t^(2*n) := by
  simp only [point, path, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (pivotUnit_ne_zero e d), one_mul, ← pow_add, two_mul]

/-- The determinant exponent on the first matrix is `n+2nb`, where the
original second rank and the residual second rank sum to `b`. -/
theorem det_ymatA_path [FiniteDimensional ℂ R] [FiniteDimensional ℂ S]
    (i j : ℕ) (hb : finrank ℂ S + j = b) (t : ℂ) :
    (ymatA (point (path e d i j) t)).det =
      (-1 : ℂ)^p * point (path e d i j) t .U * (t^(2*n))^b := by
  rw [ymatA_path, det_blockMatrix, one_pow, one_mul, finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hsign : (-1 : ℂ)^p * pivotUnit e d = ↑(changeDet e d) :=
    mul_div_cancel₀ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hexp : 2*n * finrank ℂ S + (2*j+1)*n = n + 2*n*b := by rw [← hb]; ring
  simp only [point, path, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  rw [← mul_assoc ((-1 : ℂ)^p), hsign, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, hexp]

end Path

/-- Every nonzero parameter on the path gives a point of the defining open
set, including when one or both original ranks are zero. -/
theorem path_mem_Yopen {R S : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup S]
    [Module ℂ S] [FiniteDimensional ℂ R] [FiniteDimensional ℂ S]
    (e d : (R × S × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (a+b+1) → ℂ))
    (i j : ℕ) (hn : i + j + 1 = n) (hb : finrank ℂ S + j = b) {t : ℂ} (ht : t ≠ 0) :
    point (path e d i j) t ∈ Yopen a b := by
  have hpow : t^(2*j+1) * t^(2*i+1) = t^(2*n) := by rw [← pow_add]; congr 1; omega
  unfold Yopen
  simp only [Set.mem_ofPred_eq, pivot_product]
  refine ⟨pow_ne_zero _ ht, ?_, ?_, det_ymatA_path e d i j hb t⟩
  · rw [ymatA_path, ymatB_path]
    exact blockMatrix_mul e d (one_mul _) (mul_one _) hpow
  · rw [ymatB_path, ymatA_path]
    exact blockMatrix_mul d e (mul_one _) (one_mul _) ((mul_comm _ _).trans hpow)

/-- Every rank-bounded circular complex lifts at zero to a polynomial path
whose entire punctured line is in the defining open set of the hook germ.
The two matrices at zero are in their original coordinates. -/
theorem exists_path {x : NCoord (a+b+1) → ℂ} (hx : x ∈ Zset a b) :
    ∃ P : YCoord (a+b+1) → Polynomial ℂ,
      point P 0 = zeroPivots x ∧ ∀ t : ℂ, t ≠ 0 → point P t ∈ Yopen a b := by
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
  refine ⟨path e d i j, ?_, fun _ ht =>
    path_mem_Yopen e d i j rfl (Nat.add_sub_of_le hs) ht⟩
  have hA : ymatA (point (path e d i j) 0) = matA x := by
    rw [ymatA_path, zero_pow (mul_ne_zero (by decide) hn), zero_pow (Nat.succ_ne_zero _)]
    apply Matrix.toLin'.injective
    rw [blockMatrix, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro y
    have h := hf (d.symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    change e (blocks 1 0 0 (d.symm y)) = f y
    rw [blocks_apply, one_smul, zero_smul, zero_smul, h]
  have hB : ymatB (point (path e d i j) 0) = matB x := by
    rw [ymatB_path, zero_pow (mul_ne_zero (by decide) hn), zero_pow (Nat.succ_ne_zero _)]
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
  | A l m => exact congrArg (fun M => M l m) hA
  | B l m => exact congrArg (fun M => M l m) hB
  | U | V => simp [point, path, zeroPivots, zero_pow hn]

end SymFun.HookRibbon.Fibre
