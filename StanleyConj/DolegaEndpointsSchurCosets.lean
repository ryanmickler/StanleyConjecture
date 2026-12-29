import StanleyConj.DolegaEndpointsSchurFrobenius

/-!
# Representations for products of complete functions

A product of complete functions is the Frobenius characteristic of a permutation representation, the
functions on the cosets of a Young subgroup. This file proves it by an average over the group. The
number of fixed cosets reduces the average to one over the subgroup, which factors into one average
for each block.
-/

namespace Dolega.Endpoints.Schur
noncomputable section

open Equiv SymFun UnionCorr.Isospectral Finset
open scoped Classical

section Cosets

variable {G : Type} [Group G] [Fintype G] (H : Subgroup G)

/-- The action of G on the functions on the cosets of H. -/
def cosetAction : Representation ℂ G (G ⧸ H → ℂ) where
  toFun g := {
    toFun f x := f (g⁻¹ • x)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by apply LinearMap.ext; intro f; funext x; change f ((1 : G)⁻¹ • x) = f x; simp
  map_mul' g h := by
    apply LinearMap.ext; intro f; funext x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

/-- The representation of G on the functions on the cosets of H. -/
def cosets : FDRep ℂ G := FDRep.of (cosetAction H)

/-- Its character at g is the number of cosets fixed by g. -/
theorem char_cosets (g : G) :
    (cosets H).character g = ∑ x : G ⧸ H, if x = g • x then (1 : ℂ) else 0 := by
  change LinearMap.trace ℂ _ ((cosetAction H) g) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (G ⧸ H)), Matrix.trace]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  change (Pi.single x 1 : G ⧸ H → ℂ) (g⁻¹ • x) = _
  simp only [Pi.single_apply, inv_smul_eq_iff]

/-- For a class function, the sum over the stabilizer of any coset is the sum over H. -/
theorem stabilizer_sum (F : G → SymFun ℂ)
    (hF : ∀ g k, F (k * g * k⁻¹) = F g) (x : G ⧸ H) :
    (∑ g : G, if x = g • x then F g else 0) = ∑ g : H, F g := by
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← (MulAut.conj k).toEquiv.sum_comp (fun g : G =>
    if (k : G ⧸ H) = g • (k : G ⧸ H) then F g else 0)]
  have h (g : G) : (k : G ⧸ H) = (k * g * k⁻¹) • (k : G ⧸ H) ↔ g ∈ H := by
    change (k : G ⧸ H) = (↑((k * g * k⁻¹) * k) : G ⧸ H) ↔ _
    rw [QuotientGroup.eq]
    simp [mul_assoc]
  change (∑ g : G, if (k : G ⧸ H) = (k * g * k⁻¹) • (k : G ⧸ H) then F (k * g * k⁻¹) else 0) = _
  simp only [h, hF]
  rw [← sum_filter]
  exact sum_subtype _ (p := fun g => g ∈ H) (by simp) F

/-- The average of a class function weighted by the character of the coset representation is its
average over H. -/
theorem average_cosets (F : G → SymFun ℂ)
    (hF : ∀ g k, F (k * g * k⁻¹) = F g) :
    (Fintype.card G : ℂ)⁻¹ • (∑ g, (cosets H).character g • F g) =
      (Fintype.card H : ℂ)⁻¹ • ∑ g : H, F g := by
  simp only [char_cosets, sum_smul, ite_smul, one_smul, zero_smul]
  rw [sum_comm]
  simp_rw [stabilizer_sum H F hF]
  have hc := Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s := H))
  rw [Fintype.card_prod] at hc
  have hn : (Fintype.card (G ⧸ H) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hc, Nat.cast_mul,
    mul_inv_rev, mul_smul, inv_smul_smul₀ hn]

end Cosets

variable {I L : Type} [Fintype I] [Fintype L]

/-- The characteristic of the coset representation is the average of the power-sum monomials over
the subgroup. -/
theorem ch_cosets {B : Type} [Group B] [Fintype B]
    (j : B →* Perm L) (hj : Function.Injective j) :
    ch (cosets j.range) = (Fintype.card B : ℂ)⁻¹ •
      ∑ b, (pMon (permutationPowerType (j b)) : SymFun ℂ) := by
  let F := fun g : Perm L => (pMon (permutationPowerType g) : SymFun ℂ)
  have hF (g k : Perm L) : F (k * g * k⁻¹) = F g := by
    rw [← Equiv.permCongr_eq_mul]
    exact congrArg pMon (permutationPowerType_relabel k g)
  let e : B ≃ j.range := Equiv.ofInjective j hj
  refine (average_cosets j.range F hF).trans ?_
  have hreindex (H : Subgroup (Perm L)) (a : B ≃ H) :
      (Fintype.card H : ℂ)⁻¹ • (∑ g : H, F g) =
        (Fintype.card B : ℂ)⁻¹ • ∑ b, F (a b) := by
    rw [← Fintype.card_congr a, a.sum_comp (fun g : H => F g)]
  exact hreindex j.range e

/-- The average of the power-sum monomials over the permutations that preserve each block is the
product of the complete functions of the block sizes. -/
theorem average_blocks (m : I → ℕ) :
    (Fintype.card (∀ i, Perm (Fin (m i))) : ℂ)⁻¹ •
      ∑ g : ∀ i, Perm (Fin (m i)),
        (pMon (permutationPowerType (Perm.sigmaCongrRight g)) : SymFun ℂ) =
      ∏ i, hFun (m i) := by
  symm
  simp_rw [← average_pMon]
  rw [prod_smul, prod_inv_distrib, Fintype.card_pi, Nat.cast_prod]
  congr 1
  refine (Fintype.prod_sum (fun i (g : Perm (Fin (m i))) =>
    (pMon (permutationPowerType g) : SymFun ℂ))).trans ?_
  refine sum_congr rfl fun g _ => ?_
  rw [permutationPowerType_sigma]
  exact prod_pMon _

/-- A product of complete functions is the characteristic of a representation. The degrees may be
zero. -/
theorem complete_product (m : I → ℕ) (h : Fintype.card L = ∑ i, m i) :
    ∃ V : FDRep ℂ (Perm L), ch V = ∏ i, hFun (m i) := by
  let e : (Σ i, Fin (m i)) ≃ L := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, h])
  let j := e.permCongrHom.toMonoidHom.comp (Perm.sigmaCongrRightHom fun i => Fin (m i))
  have hj : Function.Injective j := e.permCongrHom.injective.comp Perm.sigmaCongrRightHom_injective
  refine ⟨cosets j.range, (ch_cosets j hj).trans ?_⟩
  rw [← average_blocks m]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  exact congrArg pMon (permutationPowerType_relabel e _)

end
end Dolega.Endpoints.Schur
