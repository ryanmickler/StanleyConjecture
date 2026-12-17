import StanleyConj.UnionMacTorAugment
import StanleyConj.UnionMacTorAction

/-!
# Equivariance of the resolution at the origin

The stabilizer acts on the free complex by the same formula as on its
specialization. At the augmented end the determinant twist cancels the
action on the top alternating form. The resolved residue field therefore
has the trivial action.
-/

open Module MvPolynomial
namespace UnionCorr.ConeTor
open MonSymm
noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ] (I : Ideal (MvPolynomial σ ℂ))
local notation "P" => MvPolynomial σ ℂ
local notation "F" => (⊥ : Ideal P)
local notation "O" => variablesIdeal (Finset.univ : Finset σ)
local notation "m" => Fintype.card σ

/-- Forget the ideal constraint to act on the entire polynomial algebra. -/
def onAmbient : linSymm I →* linSymm F where
  toFun g := ⟨g.val, by change Ideal.map _ ⊥ ≤ _; rw [Ideal.map_bot]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Reduction from the polynomial complex to a cone commutes with its
stabilizer action. -/
theorem reduce_equivariant (n : ℕ) (g : linSymm I) (a : Cochain F n) :
    reduce (bot_le : ⊥ ≤ I) n ((onForms F n).op (onAmbient I g) a) =
      (onForms I n).op g (reduce (bot_le : ⊥ ≤ I) n a) := by
  have he (x : P ⧸ F) : Ideal.Quotient.factorₐ ℂ (bot_le : ⊥ ≤ I)
      (subst F (onAmbient I g) x) =
      subst I g (Ideal.Quotient.factorₐ ℂ (bot_le : ⊥ ≤ I) x) := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  ext v
  rw [reduce_apply, onForms_apply, onForms_apply, reduce_apply]
  change Ideal.Quotient.factorₐ ℂ (bot_le : ⊥ ≤ I)
    (g.val.val.det • subst F (onAmbient I g) (a (direction I g⁻¹ ∘ v))) = _
  rw [map_smul, he]
  rfl

/-- The matrix on linear forms is the transpose of the matrix acting on
points, so their determinants agree. -/
theorem det_direction (g : linSymm I) : LinearMap.det (direction I g) = g.val.val.det := by
  let e : Basis σ ℂ (σ →₀ ℂ) := Finsupp.basisSingleOne
  have he : LinearMap.toMatrix e e (direction I g) = g.val.val.transpose := by
    ext i j
    simp [e, LinearMap.toMatrix_apply, direction_single, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
  rw [← LinearMap.det_toMatrix e, he, Matrix.det_transpose]

/-- Evaluation at the origin on the polynomial presentation. -/
def atZero (σ : Type) [Fintype σ] :
    (MvPolynomial σ ℂ ⧸ (⊥ : Ideal (MvPolynomial σ ℂ))) →ₗ[ℂ] ℂ :=
  (residueEquiv σ).toLinearMap.comp (Ideal.Quotient.factorₐ ℂ
    (bot_le : ⊥ ≤ variablesIdeal (Finset.univ : Finset σ))).toLinearMap

omit [DecidableEq σ] in
/-- The residue of a polynomial is its constant coefficient. -/
theorem atZero_mk (p : P) : atZero σ (Ideal.Quotient.mk F p) = constantCoeff p := by
  apply (residueEquiv σ).symm.injective
  change (residueEquiv σ).symm (residueEquiv σ (Ideal.Quotient.mk O p)) = _
  rw [LinearEquiv.symm_apply_apply]
  change Ideal.Quotient.mk O p = Ideal.Quotient.mk O (C (constantCoeff p))
  rw [Ideal.Quotient.eq, mem_origin, map_sub, constantCoeff_C, sub_self]

/-- Linear substitution fixes the origin. -/
theorem atZero_subst (g : linSymm F) (x : P ⧸ F) : atZero σ (subst F g x) = atZero σ x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  change atZero σ (Ideal.Quotient.mk F (linSubst g.val p)) = _
  rw [atZero_mk, atZero_mk]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ => simp [linSubst_X]

/-- The action on the augmented term is trivial. Evaluation on a top form
contributes the inverse determinant, which cancels the chosen volume factor. -/
theorem augmentation_invariant (g : linSymm F) (a : Cochain F m) :
    reduce (bot_le : ⊥ ≤ O) m ((onForms F m).op g a) = reduce (bot_le : ⊥ ≤ O) m a := by
  ext v
  apply (residueEquiv σ).injective
  change atZero σ ((onForms F m).op g a v) = atZero σ (a v)
  rw [onForms_apply, map_smul, atZero_subst]
  let b := (atZero σ).compAlternatingMap a
  let e := (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).reindex (Fintype.equivFin σ)
  change g.val.val.det • b (direction F g⁻¹ ∘ v) = b v
  have he : g.val.val.det * (g⁻¹).val.val.det = 1 := by
    rw [← Matrix.det_mul]
    change ((g * g⁻¹).val.val).det = 1
    simp
  rw [b.eq_smul_basis_det e]
  simp only [AlternatingMap.smul_apply, Basis.det_comp, det_direction, smul_eq_mul]
  calc
    _ = (g.val.val.det * (g⁻¹).val.val.det) * (b e * e.det v) := by ring
    _ = _ := by rw [he, one_mul]

end
end UnionCorr.ConeTor
