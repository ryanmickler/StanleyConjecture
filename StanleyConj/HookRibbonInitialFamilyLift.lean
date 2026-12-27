import StanleyConj.HookRibbonInitialFamilySlice

/-!
# Lifting equations from the least-weight ideal

Codex, `bdd_circular_loops.md` §3 (3)–(4) at 52e4bc7 (unpublished).
Divide each substituted original relation by the common parameter power
term by term. Together with grade extraction this computes the image
ideal of the parameter-zero homomorphism.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial

variable {E : Type} {w : E → ℕ} {Y : Set (E → ℂ)} {f : MvPolynomial E ℂ} {n : ℕ}

/-- Equation obtained after removing the common parameter power n
when every weight of f is at least n. -/
def liftWeightPiece (w : E → ℕ) (n : ℕ) (f : MvPolynomial E ℂ) :=
  ∑ d ∈ f.support, (X none) ^ (Finsupp.weight w d - n) *
    rename some (monomial d (coeff d f))

/-- The inclusion of the variables other than the parameter splits
the specialization homomorphism. -/
theorem atParameterZero_rename (f : MvPolynomial E ℂ) :
    atParameterZero E (rename some f) = f := by
  rw [atParameterZero,aeval_rename]
  change aeval (X : E → MvPolynomial E ℂ) f = f
  simp

/-- Setting the parameter to zero leaves just the weight n part. -/
theorem atParameterZero_lift (h : ∀ d ∈ f.support, n ≤ Finsupp.weight w d) :
    atParameterZero E (liftWeightPiece w n f) = weightPiece w n f := by
  rw [liftWeightPiece,map_sum,weightPiece,sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [map_mul,map_pow,atParameterZero_rename]
  have hz : atParameterZero E (X none) = 0 := by simp [atParameterZero]
  rw [hz]
  rcases (h d hd).eq_or_lt with he|he
  · rw [he,tsub_self,pow_zero,one_mul,ite_eq_left rfl]
  · rw [zero_pow (Nat.sub_pos_of_lt he).ne',zero_mul,ite_eq_right he.ne']

variable [Fintype E]

/-- The lifted polynomial is a relation on the whole punctured family. -/
theorem liftWeightPiece_mem (hf : f ∈ vanishingIdeal ℂ Y)
    (h : ∀ d ∈ f.support, n ≤ Finsupp.weight w d) :
    liftWeightPiece w n f ∈ vanishingIdeal ℂ (puncturedFamily w Y) := by
  apply mem_vanishingIdeal_iff.mpr
  rintro x ⟨hx,hy⟩
  have he := mem_vanishingIdeal_iff.mp hf _ hy
  rw [aeval_eq_eval] at he
  conv at he => lhs; arg 2; rw [f.as_sum]
  rw [map_sum] at he
  apply mul_left_cancel₀ (pow_ne_zero n hx)
  rw [aeval_eq_eval,liftWeightPiece,map_sum,mul_sum,mul_zero,← he]
  apply sum_congr rfl
  intro d hd
  rw [_root_.map_mul,map_pow,eval_X,eval_rename,eval_monomial,eval_monomial,
    Finsupp.prod_pow,Finsupp.prod_pow,← mul_assoc,← pow_add,Nat.add_sub_of_le (h d hd)]
  change x none ^ Finsupp.weight w d * (coeff d f * powerValue d (x ∘ some)) =
    coeff d f * powerValue d (fun c => x none ^ w c * (x ∘ some) c)
  rw [powerValue_weight]
  ring

/-- **Scheme-theoretic special fibre.** The image of the vanishing
ideal of the punctured weight family is the least-weight ideal.
Neither ideal on the special fibre is replaced by its radical. -/
theorem map_atParameterZero_family (w : E → ℕ) (Y : Set (E → ℂ)) :
    Ideal.map (atParameterZero E) (vanishingIdeal ℂ (puncturedFamily w Y)) =
      leastWeightIdeal w (vanishingIdeal ℂ Y) := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr fun _ hf => atParameterZero_mem_leastWeightIdeal hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨g,hg,m,hm,rfl⟩
    rw [← atParameterZero_lift hm]
    exact Ideal.mem_map_of_mem _ (liftWeightPiece_mem hg hm)

/-- Every special fibre equation has a polynomial lift. This form
also applies to arbitrary sums and multiples of the least forms. -/
theorem exists_family_relation (hf : f ∈ leastWeightIdeal w (vanishingIdeal ℂ Y)) :
    ∃ g ∈ vanishingIdeal ℂ (puncturedFamily w Y), atParameterZero E g = f := by
  rw [← map_atParameterZero_family] at hf
  exact (Ideal.mem_map_iff_of_surjective (atParameterZero E)
    (fun g => ⟨_,atParameterZero_rename g⟩)).mp hf

end SymFun.HookRibbon.Circular
