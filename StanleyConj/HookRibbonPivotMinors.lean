import StanleyConj.HookRibbonSection

/-!
# Complementary minors on the hook matrix germ

For `p = a+b+1`, the open equations of `Yopen a b` imply that each
minor of `A` of size `a+1` is `U` times the complementary minor of
`B`, up to the two ordering signs and `(-1)^p`. The identity with
`A,B` and `U,V` exchanged holds in size `b+1`. These are polynomial
relations, so they hold in the scheme closure and can be used before
taking radicals of the pivot sections.

We prove the determinant identity by multiplying two block matrices. The
notation and the application to the two sections follow
`bdd_hook_germ.md`, §§3–4 at `52e4bc7` (unpublished).
-/

noncomputable section

namespace SymFun.HookRibbon.Pivot

open Matrix

variable {p k l a b : ℕ}

/-- A block determinant identity for two square matrices whose product
is a scalar. The first block has size `k` and the second size `l`. No
invertibility is needed for the identity with the scalar power present. -/
theorem block_minor {R : Type*} [CommRing R]
    (A B : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) (t : R) (h : A * B = t • 1) :
    A.toBlocks₁₁.det * t ^ l = A.det * B.toBlocks₂₂.det := by
  have hblocks := h
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at hblocks
  have he : A * fromBlocks 1 B.toBlocks₁₂ 0 B.toBlocks₂₂ =
      fromBlocks A.toBlocks₁₁ 0 A.toBlocks₂₁ (t • 1) := by
    calc
      _ = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ *
          fromBlocks 1 B.toBlocks₁₂ 0 B.toBlocks₂₂ := by rw [fromBlocks_toBlocks]
      _ = _ := by
        rw [fromBlocks_multiply, hblocks.2.1, hblocks.2.2.2]
        simp
  have hd := congrArg det he
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_smul] at hd
  simpa using hd.symm

/-- The ordering factor of independent row and column lists. Defining
it as a determinant keeps both orderings in the same formula. -/
def orderFactor (e f : Fin k ⊕ Fin l ≃ Fin p) : ℂ :=
  ((1 : Matrix (Fin p) (Fin p) ℂ).submatrix e f).det

/-- Independent reindexings change a determinant by the ordering factor. -/
theorem det_reordered (e f : Fin k ⊕ Fin l ≃ Fin p)
    (A : Matrix (Fin p) (Fin p) ℂ) :
    (A.submatrix e f).det = A.det * orderFactor e f := by
  unfold orderFactor
  rw [← det_submatrix_equiv_self e A, ← det_mul, submatrix_mul_equiv, Matrix.mul_one]

/-- For a nonzero scalar `t` the factor `t^l` in the full determinant
cancels, leaving the complementary minor and the ordering factor. -/
theorem complementary_minor (e f : Fin k ⊕ Fin l ≃ Fin p)
    (A B : Matrix (Fin p) (Fin p) ℂ) {t u : ℂ}
    (ht : t ≠ 0) (h : A * B = t • 1) (hd : A.det = u * t ^ l) :
    (A.submatrix (e ∘ Sum.inl) (f ∘ Sum.inl)).det =
      u * orderFactor e f * (B.submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  have hs : A.submatrix e f * B.submatrix f e = t • 1 := by
    rw [submatrix_mul_equiv, h]
    change t • ((1 : Matrix (Fin p) (Fin p) ℂ).submatrix e e) = _
    rw [submatrix_one_equiv]
  have hc := block_minor _ _ _ hs
  rw [det_reordered, hd] at hc
  apply mul_right_cancel₀ (pow_ne_zero l ht)
  refine hc.trans ?_
  change u * t ^ l * orderFactor e f * (B.submatrix (f ∘ Sum.inr) (e ∘ Sum.inr)).det = _
  ring

/-- Complete an injective list to a full permutation, keeping the given order. -/
theorem complete_list (h : k + l = p) (r : Fin k → Fin p) (hr : Function.Injective r) :
    ∃ e : Fin k ⊕ Fin l ≃ Fin p, (e ∘ Sum.inl) = r := by
  let d : Fin k ⊕ Fin l ≃ Fin p := finSumFinEquiv.trans (finCongr h)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (d ∘ Sum.inl) r
    (d.injective.comp Sum.inl_injective) hr
  exact ⟨d.trans σ, funext hσ⟩

/-- The second determinant on the open germ. Its exponent is the
complementary rank `a` and its additional pivot is `V`. -/
theorem det_B {z : YCoord (a+b+1) → ℂ} (hz : z ∈ Yopen a b) :
    (ymatB z).det = (-1) ^ (a+b+1) * z .V * (z .U * z .V) ^ a := by
  obtain ⟨ht, h, _, hd⟩ := hz
  have he := congrArg det h
  rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, hd] at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))
    (left_ne_zero_of_mul ht)) (pow_ne_zero b ht))
  rw [he]
  have hp : ((-1 : ℂ) ^ (a+b+1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [pow_succ, pow_add]
  linear_combination - (z .U * z .V) ^ a * (z .U * z .V) ^ b * (z .U * z .V) * hp

end SymFun.HookRibbon.Pivot
