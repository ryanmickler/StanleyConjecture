import StanleyConj.MacdonaldColumnSupport
import StanleyConj.MacAtZero

/-!
# Removing the same first column from one input and the output

For ℓ(μ) = ℓ(λ), the total coefficient and the coefficient at j = 0 reduce to
the same smaller coefficient. They differ only in which upper first-column
hooks are used. The second input is arbitrary. We use the product rule and
lowerings of `column_lowering.md`, §2, (5)–(8), 16 December 2026. The
calculation of the ratio at j = 0 in our `axis_hook_endpoint.md`, §1 (2), at
`d5e9f6b` is the residual-leg-zero hook instance.

The finite determinant factor shifts the generating parameter of the
Macdonald operator from 1 to q. Its eigenvalue on the shortened
output gives exactly the upper hooks removed from λ.
-/

noncomputable section
open Finset MvPolynomial YoungDiagram MacCongruence
namespace SymFun.ColumnSplit

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram} {n : ℕ}

/-- Specializing any stable function to the output alphabet retains
its scalar product with the shortened output. Basis labels too tall
for that alphabet contribute zero on both sides. -/
theorem value_stable (hp : IsMacdonaldP macQ macT P) (f : SymFun QQt) (lam : YoungDiagram) :
    HasValue P lam (algebraMap (Alphabet lam.length) (Localized lam.length) (toPoly lam.length f))
      (macForm macQ macT f (macJ macQ macT P (shortened lam))) := by
  induction macJ_span hp (show f ∈ (⊤ : Submodule QQt (SymFun QQt)) from trivial)
      using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ,rfl⟩ := hx
    rcases le_or_gt ρ.length lam.length with h | h
    · exact value_integral h
    have hn : ρ ≠ shortened lam := fun he => h.not_ge (he.symm ▸ shortened_length lam)
    rw [macJ_orthogonal hp hn,macJ,map_smul (toPoly _),
      macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp h,smul_zero,map_zero]
    exact HasValue.zero
  | zero =>
    rw [map_zero,map_zero,macForm_zero_left]
    exact HasValue.zero
  | add x y _ _ hx hy =>
    rw [map_add,map_add,form_add]
    exact hx.add hy
  | smul c x _ hx =>
    rw [map_smul (toPoly _),smul_eq_C_mul,map_mul,macForm_smul_left]
    exact hx.smul c

/-- A simultaneous shift multiplies the determinant monomial by one q
per shifted letter. -/
theorem shift_letter_product (I : Finset (Fin n)) :
    shiftOp macQ I (∏ i : Fin n, (X i : Alphabet n)) =
      C macQ ^ I.card * ∏ i : Fin n, X i := by
  have h (i : Fin n) : shiftOp macQ I (X i) =
      (if i ∈ I then C macQ else 1) * X i := by
    by_cases hi : i ∈ I <;> simp [shiftOp_X,hi]
  rw [map_prod]
  simp only [h,prod_mul_distrib,prod_ite_mem,univ_inter,prod_const]

/-- Lowering a polynomial times the determinant is the generating
difference operator at q on the polynomial itself. -/
theorem lower_letter_product (f : Alphabet n) :
    lower univ ((∏ i : Fin n, X i) * f) =
      difference (scalar n macQ) univ (shifted f) := by
  have hd : denominator (univ : Finset (Fin n)) ≠ 0 := by
    rw [denominator,map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => letter_ne_zero i
  rw [lower_eq_difference,div_eq_iff hd,difference,difference,sum_mul]
  refine sum_congr rfl fun I _ => ?_
  rw [show -(scalar n macQ) = (-1 : Localized n) * scalar n macQ by rw [neg_one_mul],mul_pow]
  simp only [shifted, map_mul,shift_letter_product,map_pow,
    scalar,RingHom.comp_apply,denominator]
  ring

/-- On a monic label ρ of height at most n the lowered product is
the generating eigenvalue at q times the specialization of P_ρ. -/
theorem lower_letter_product_monic (hp : IsMacdonaldP macQ macT P)
    {ρ : YoungDiagram} (hρ : ρ.length ≤ n) :
    lower univ ((∏ i : Fin n, X i) * toPoly n (P ρ)) =
      scalar n (∏ i : Fin n, (1-macQ^(ρ.rowLen i+1)*macT^(n-1-(i : ℕ)))) *
        algebraMap (Alphabet n) (Localized n) (toPoly n (P ρ)) := by
  rw [lower_letter_product,difference_P hp _ hρ,map_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [pow_succ',mul_assoc,map_sub,map_one]
  simp only [map_mul]

/-- The functional with shortened output is a left eigenvector of the
operator at q. Its eigenvalue is the upper product of column zero of λ. -/
theorem value_letter_product (hp : IsMacdonaldP macQ macT P)
    (f : SymFun QQt) (lam : YoungDiagram) :
    HasValue P lam (lower univ ((∏ i : Fin lam.length, X i) * toPoly lam.length f))
      (firstHooks (macUpper macQ macT) lam *
        macForm macQ macT f (macJ macQ macT P (shortened lam))) := by
  induction mem_span_macP hp f using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ρ,rfl⟩ := hx
    have hz (hne : ρ ≠ shortened lam) :
        macForm macQ macT (P ρ) (macJ macQ macT P (shortened lam)) = 0 := by
      rw [macJ,macForm_smul_right,hp.orthogonal _ _ hne,mul_zero]
    rcases le_or_gt ρ.length lam.length with hρ | hρ
    · rw [lower_letter_product_monic hp hρ]
      let c := ∏ i : Fin lam.length,
        (1-macQ^(ρ.rowLen i+1)*macT^(lam.length-1-(i : ℕ)))
      have hv := (value_stable hp (P ρ) lam).smul c
      suffices he : c * macForm macQ macT (P ρ) (macJ macQ macT P (shortened lam)) =
          firstHooks (macUpper macQ macT) lam *
            macForm macQ macT (P ρ) (macJ macQ macT P (shortened lam)) from he ▸ hv
      by_cases hh : ρ = shortened lam
      · congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [hh]
        change (1-macQ^((MacdonaldFlow.remainder lam).rowLen i+1)*
          macT^(lam.length-1-(i : ℕ))) = _
        rw [MacdonaldFlow.rowLen_remainder]
        simp only [macUpper,YoungDiagram.arm,YoungDiagram.leg,Nat.sub_zero]
        rw [show lam.colLen 0 - i.val - 1 = lam.length - 1 - i.val by
          unfold YoungDiagram.length; omega]
      rw [hz hh,mul_zero,mul_zero]
    · have hn : ρ ≠ shortened lam := fun he => hρ.not_ge (he.symm ▸ shortened_length lam)
      rw [hz hn,mul_zero,macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp hρ,mul_zero,
        show lower (univ : Finset (Fin lam.length)) 0 = 0 by simp [lower]]
      exact HasValue.zero
  | zero =>
    rw [map_zero,mul_zero,macForm_zero_left,mul_zero,
      show lower (univ : Finset (Fin lam.length)) 0 = 0 by simp [lower]]
    exact HasValue.zero
  | add x y _ _ hx hy =>
    rw [map_add,mul_add,lower_add,form_add,mul_add]
    exact hx.add hy
  | smul c x _ hx =>
    rw [map_smul,mul_smul_comm,lower_smul,macForm_smul_left,mul_left_comm _ c]
    exact hx.smul c

/-- Removing a common full first column from μ and λ contributes the
lower first-column hooks of μ and the upper first-column hooks of λ.
The size, support and second input are unrestricted. -/
theorem macPair_equal_height (hp : IsMacdonaldP macQ macT P)
    (hl : μ.length = lam.length) (ν : YoungDiagram) :
    macPair macQ macT P μ ν lam =
      firstHooks (macLower macQ macT) μ * firstHooks (macUpper macQ macT) lam *
        macPair macQ macT P (shortened μ) ν (shortened lam) := by
  have hv := value_lower hp (macJ macQ macT P μ * macJ macQ macT P ν) lam
  have he : toPoly lam.length (macJ macQ macT P μ) =
      firstHooks (macLower macQ macT) μ •
        ((∏ i : Fin lam.length, X i) * toPoly lam.length (macJ macQ macT P (shortened μ))) := by
    rw [macJ,macJ,map_smul,map_smul,determinant_shift hp hl,macC_column μ,
      mul_smul_comm,smul_smul]
  rw [map_mul,he,smul_mul_assoc,mul_assoc,← map_mul,lower_smul] at hv
  rw [mul_assoc]
  exact hv.unique hp ((value_letter_product hp _ lam).smul _)

/-- Assigning the whole column to the first input removes it with both
sets of first-column hooks of μ. Compare with `macPair_equal_height`
where the upper hooks come from λ. -/
theorem coefficient_zero_equal_height (hp : IsMacdonaldP macQ macT P)
    (hl : μ.length = lam.length) (ν : YoungDiagram) :
    IsCoefficient P μ ν lam 0
      (firstHooks (macLower macQ macT) μ * firstHooks (macUpper macQ macT) μ *
        macPair macQ macT P (shortened μ) ν (shortened lam)) := by
  have hv := (value_stable hp
    (macJ macQ macT P (shortened μ) * macJ macQ macT P ν) lam).smul
    (macNorm macQ macT μ / macNorm macQ macT (shortened μ))
  rw [norm_column,mul_comm (firstHooks (macUpper macQ macT) μ),
    map_mul (toPoly _),map_mul (algebraMap (Alphabet lam.length) (Localized lam.length)),
    ← mul_assoc] at hv
  unfold IsCoefficient
  dsimp only
  rw [split,powersetCard_zero,sum_singleton,compl_empty,empty_shift,lower_integral hp hl]
  have h0 (g : Alphabet lam.length) : lower ∅ g =
      algebraMap (Alphabet lam.length) (Localized lam.length) g := by
    simp [lower,crossing,empty_shift]
  rw [h0,show crossing (∅ : Finset (Fin lam.length)) univ = 1 by simp [crossing],one_mul]
  rw [norm_column,mul_comm (firstHooks (macUpper macQ macT) μ),macPair]
  exact hv

/-- The Schur coefficient is unchanged by deleting the common column.
This follows by taking the regular value at q = t = 0, where all the
extra hooks have value one. -/
theorem lrCoeff_equal_height (hp : IsMacdonaldP macQ macT P)
    (hl : μ.length = lam.length) (ν : YoungDiagram) :
    lrCoeff μ ν lam = lrCoeff (shortened μ) ν (shortened lam) := by
  have h := MacZero.hasRes_macPair hp μ ν lam
  rw [macPair_equal_height hp hl] at h
  have hlower : MacZero.HasRes (firstHooks (macLower macQ macT) μ) 1 := by
    simpa [firstHooks,macLower] using MacZero.hasRes_prod (univ : Finset (Fin μ.length))
      fun i _ => MacZero.hasRes_one_sub (μ.arm (i,0)) (μ.leg (i,0)+1) (Or.inr (by omega))
  have hupper : MacZero.HasRes (firstHooks (macUpper macQ macT) lam) 1 := by
    simpa [firstHooks,macUpper] using MacZero.hasRes_prod (univ : Finset (Fin lam.length))
      fun i _ => MacZero.hasRes_one_sub (lam.arm (i,0)+1) (lam.leg (i,0)) (Or.inl (by omega))
  simpa using h.unique ((hlower.mul hupper).mul
    (MacZero.hasRes_macPair hp (shortened μ) ν (shortened lam)))

end SymFun.ColumnSplit
