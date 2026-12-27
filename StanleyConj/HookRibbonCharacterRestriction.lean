import StanleyConj.HookRibbonCharacterShelling
import StanleyConj.HookRibbonSection
import StanleyConj.GenKPolyLinear
import StanleyConj.UnionMacEquivariant

/-!
# Restriction of an equivariant tangent cone character

We evaluate a multigraded K-polynomial on any list of torus directions.
The index type `σ` labels the directions, and a lattice homomorphism records
the exponent of each direction on each character of the grading torus.
The evaluation is taken after forming the finite numerator. The chosen
directions need not define a positive grading.

The formulas for linear equations and for restriction of the grading extend
`UnionCorr.StairTC.kEval_altSumM` and its use of `finsum_push` to all these
directions simultaneously.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {σ L G : Type} [Fintype σ]

/-- Evaluate a finitely supported integral character after restricting its weights.
A direction may in particular be the weighted dilation or one of the two plane axes. -/
def evaluate (u : (L →₀ ℤ) →+ (σ → ℤ)) (f : (L →₀ ℤ) → ℤ) : Rat σ :=
  ∑ᶠ γ, (f γ : Rat σ) * laurent (u γ)

/-- Multiplication by one Euler factor commutes with restriction. -/
theorem evaluate_dOp (u : (L →₀ ℤ) →+ (σ → ℤ)) (γ : L →₀ ℤ)
    (f : (L →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    evaluate u (Geo.dOp γ f) = (1 - laurent (u γ)) * evaluate u f := by
  have hs : (Function.support fun δ => f (δ - γ)).Finite :=
    (hf.image (· + γ)).subset fun δ hδ => ⟨δ - γ, hδ, by simp⟩
  have h₁ : (Function.support fun δ => (f δ : Rat σ) * laurent (u δ)).Finite :=
    hf.subset fun δ hδ h => hδ (by simp [h])
  have h₂ : (Function.support fun δ => (f (δ - γ) : Rat σ) * laurent (u δ)).Finite :=
    hs.subset fun δ hδ h => hδ (by simp [h])
  have shift : ∑ᶠ δ, (f (δ - γ) : Rat σ) * laurent (u δ) =
      ∑ᶠ δ, laurent (u γ) * ((f δ : Rat σ) * laurent (u δ)) := by
    rw [← finsum_comp_equiv (Equiv.addRight γ)]
    refine finsum_congr fun δ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, map_add, laurent_add]
    ring
  unfold evaluate
  simp only [Geo.dOp, Int.cast_sub, sub_mul]
  rw [finsum_sub_distrib h₁ h₂, shift, ← mul_finsum' _ _ h₁]
  ring

/-- The contribution of a list of linear equations is its Euler product. -/
theorem evaluate_altSumM (u : (L →₀ ℤ) →+ (σ → ℤ)) (M : Multiset (L →₀ ℤ))
    (f : (L →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    evaluate u (altSumM M f) =
      (M.map fun γ => 1 - laurent (u γ)).prod * evaluate u f := by
  induction M using Multiset.induction_on with
  | empty => rw [altSumM_zero, Multiset.map_zero, Multiset.prod_zero, one_mul]
  | cons a M ih =>
    rw [altSumM_cons, evaluate_dOp u a _ (altSumM_support_finite M f hf), ih,
      Multiset.map_cons, Multiset.prod_cons, mul_assoc]

/-- Compare two gradings before evaluation. Positivity is needed for the two
gradings in which the Hilbert series are taken. The final specialization `u` is arbitrary. -/
theorem evaluate_regrade {A : Type} [Fintype A] [DecidableEq A]
    (u : (G →₀ ℤ) →+ (σ → ℤ)) (ρ : (L →₀ ℤ) →+ (G →₀ ℤ))
    (w : A → L →₀ ℤ) (J : Ideal (MvPolynomial A ℂ)) (hw : IsPositiveGrading w)
    (hρ : IsPositiveGrading (fun i => ρ (w i))) (hJ : IsHomogeneousIdeal w J) :
    evaluate u (kPoly (fun i => ρ (w i)) J) = evaluate (u.comp ρ) (kPoly w J) := by
  rw [kPoly_comp w ρ hw hρ J hJ]
  exact finsum_push ρ _ (kPoly_support_finite _ hw J hJ) (fun δ => laurent (u δ))

omit [Fintype σ] in
/-- An equivariant change of ambient coordinates taking one ideal to the other
preserves the numerator. The multiset condition identifies the ambient Euler factors
even when the coordinates within a weight space are mixed by the change. -/
theorem kPoly_of_graded_equiv {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (u : A → L →₀ ℤ) (v : B → L →₀ ℤ)
    (I : Ideal (MvPolynomial A ℂ)) (J : Ideal (MvPolynomial B ℂ))
    (φ : MvPolynomial A ℂ ≃ₐ[ℂ] MvPolynomial B ℂ)
    (hφ : ∀ γ f, IsWeightedHomogeneous u f γ → IsWeightedHomogeneous v (φ f) γ)
    (hφ' : ∀ γ f, IsWeightedHomogeneous v f γ → IsWeightedHomogeneous u (φ.symm f) γ)
    (hI : I.map φ = J)
    (hw : (Finset.univ : Finset A).val.map u = (Finset.univ : Finset B).val.map v) :
    kPoly u I = kPoly v J := by
  subst J
  rw [kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM, hw]
  simp_rw [KWReverse.hilb_map_equiv u v φ hφ hφ' I]

variable {A H E : Type} [Fintype A] [Fintype H] [Fintype E]
  [DecidableEq A] [DecidableEq H] [DecidableEq E]

/-- The product of an affine cone with a free factor, embedded with the
additional linear equations indexed by `E`. -/
def embeddedProduct (H E : Type) (I : Ideal (MvPolynomial A ℂ)) :
    Ideal (MvPolynomial ((A ⊕ H) ⊕ E) ℂ) :=
  (I.map (rename (Sum.inl : A → A ⊕ H))).map (rename Sum.inl) ⊔
    Ideal.span (Set.range fun e : E => X (Sum.inr e))

/-- Free coordinates contribute no factor to the numerator. Linear equations
contribute the Euler product of their characters. -/
theorem evaluate_embeddedProduct (u : (G →₀ ℤ) →+ (σ → ℤ))
    (w : A → G →₀ ℤ) (f : H → G →₀ ℤ) (v : E → G →₀ ℤ)
    (I : Ideal (MvPolynomial A ℂ)) (hw : IsPositiveGrading w)
    (hwf : IsPositiveGrading (Sum.elim w f)) (hI : IsHomogeneousIdeal w I) :
    evaluate u (kPoly (Sum.elim (Sum.elim w f) v) (embeddedProduct H E I)) =
      (∏ i, (1 - laurent (u (v i)))) * evaluate u (kPoly w I) := by
  classical
  rw [embeddedProduct, kPoly_map_inl_sup_span, kPoly_map_rename_inl w f hwf I hI,
    evaluate_altSumM u _ _ (kPoly_support_finite w hw I hI), Multiset.map_map]
  rfl

end SymFun.HookRibbon.Characters
