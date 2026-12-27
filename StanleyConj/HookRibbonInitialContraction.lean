import StanleyConj.HookRibbonInitialPath

/-!
# Contraction of two circular rank minors

Codex, `bdd_circular_chains.md`, §2, Lemma 3, and
`bdd_circular_heights.md`, §2 (4), at 52e4bc7. Keep the two replacement
slots fixed. Multilinearity then gives the relation before sorting the
indices and introducing the sorting signs.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset Matrix MvPolynomial

variable {p k l a b : ℕ}

/-- Contracting a varying column of one matrix with a varying row of
another gives zero if the two families have zero matrix product.
This holds over any commutative ring, even for singular matrices. -/
theorem sum_det_update_mul_eq_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin l) (Fin l) R)
    (i : Fin k) (j : Fin l) (u : Fin p → Fin k → R) (v : Fin p → Fin l → R)
    (h : ∀ r s, ∑ q, u q r * v q s = 0) :
    ∑ q, (A.updateCol i (u q)).det * (B.updateRow j (v q)).det = 0 := by
  let f : (Fin k → R) →ₗ[R] R := (LinearMap.proj i).comp A.cramer
  let g : (Fin l → R) →ₗ[R] R := (LinearMap.proj j).comp B.transpose.cramer
  have hg (w : Fin l → R) : g w = (B.updateRow j w).det := by
    change B.transpose.cramer w j = _
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have he (r : Fin k) : ∑ q, u q r • v q = 0 := by
    funext s
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h r s
  have hf : ∑ q, g (v q) • u q = 0 := by
    funext r
    have hh := congrArg g (he r)
    rw [map_sum, map_zero] at hh
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa only [map_smul, smul_eq_mul, mul_comm] using hh
  have hh := congrArg f hf
  rw [map_sum, map_zero] at hh
  refine (sum_congr rfl fun q _ => ?_).trans hh
  rw [map_smul, smul_eq_mul, hg, mul_comm]
  rfl

/-- Evaluation of the full minor is the determinant of the indicated
submatrix in the chosen line indexing. -/
theorem aeval_rankMinor (z : NCoord p → ℂ) (pos t : Bool) (s r : Fin k → Fin p) :
    aeval z (rankMinor pos t s r) =
      (Matrix.of fun i j => z (lineEntry pos t (s j) (r i))).det := by
  rw [rankMinor, AlgHom.map_det]
  refine congrArg Matrix.det ?_
  apply Matrix.ext
  intro i j
  exact aeval_X z _

/-- **The contraction relation before sorting.** Replace one outgoing
source and one incoming target by the same index and sum over the
whole line. The resulting sum belongs to the scheme fibre ideal for all
sizes and both orientations, with no distinctness or rank assumptions
on the lists. -/
theorem sum_rankMinor_mul_mem_fibre (pos t : Bool)
    (s r : Fin k → Fin (a+b+1)) (u v : Fin l → Fin (a+b+1)) (i : Fin k) (j : Fin l) :
    (∑ q, rankMinor pos t (Function.update s i q) r *
      rankMinor pos (!t) u (Function.update v j q)) ∈ Pivot.fibreIdeal a b := by
  let π := Ideal.Quotient.mk (Pivot.fibreIdeal a b)
  let z := fun c => π (X c)
  have hminor {n : ℕ} (c : Bool) (x y : Fin n → Fin (a+b+1)) :
      π (rankMinor pos c x y) = (Matrix.of fun d e => z (lineEntry pos c (x e) (y d))).det := by
    rw [rankMinor, RingHom.map_det]
    rfl
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  let A := Matrix.of fun d c => z (lineEntry pos t (s c) (r d))
  let B := Matrix.of fun d c => z (lineEntry pos (!t) (u c) (v d))
  let U := fun q d => z (lineEntry pos t q (r d))
  let V := fun q c => z (lineEntry pos (!t) (u c) q)
  have he (d c) : ∑ q, U q d * V q c = 0 := by
    have h : π (∑ q, pathTerm pos t (u c) q (r d)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (pathSum_mem_fibre pos t _ _)
    simpa only [pathTerm, map_sum, map_mul, U, V, z] using h
  rw [map_sum]
  refine (sum_congr rfl fun q _ => ?_).trans (sum_det_update_mul_eq_zero A B i j U V he)
  rw [map_mul, hminor, hminor]
  apply congrArg₂ (· * ·)
  · refine congrArg Matrix.det ?_
    apply Matrix.ext
    intro d c
    by_cases hc : c = i <;> simp [A, U, Function.update_apply, hc]
  · refine congrArg Matrix.det ?_
    apply Matrix.ext
    intro d c
    by_cases hd : d = j <;> simp [B, V, updateRow_apply, Function.update_apply, hd]

/-- The same contraction vanishes on the reduced circular complex by
the inclusion of the fibre ideal. -/
theorem sum_rankMinor_mul_mem (pos t : Bool)
    (s r : Fin k → Fin (a+b+1)) (u v : Fin l → Fin (a+b+1)) (i : Fin k) (j : Fin l) :
    (∑ q, rankMinor pos t (Function.update s i q) r *
      rankMinor pos (!t) u (Function.update v j q)) ∈ Zideal a b :=
  pivotFibre_le_Zideal a b (sum_rankMinor_mul_mem_fibre pos t s r u v i j)

end SymFun.HookRibbon.Circular
