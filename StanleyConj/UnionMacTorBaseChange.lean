import StanleyConj.UnionMacTorFinite

/-!
# The free coordinate Koszul complex and its specialization

Over the zero ideal the terms are free over the polynomial algebra.
Passing to any quotient reduces their coefficients modulo its ideal.
The reduction is surjective and has kernel the product of the ideal with
the free term, so the complex used for Tor is the termwise base change.
-/

open Module MvPolynomial UnionCorr.Isospectral
namespace UnionCorr.ConeTor
noncomputable section
variable {σ : Type}
local notation "P" => MvPolynomial σ ℂ
variable {I J : Ideal (MvPolynomial σ ℂ)}

/-- Polynomial multiplication commutes with the Koszul differential. -/
theorem d_smul (I : Ideal P) (n : ℕ) (r : P) (a : Cochain I n) :
    d I n (r • a) = r • d I n a := by
  rw [smul_form, smul_form, d, koszulCochainDifferential_comp_coeff]
  intro v
  ext x
  exact mul_left_comm (Ideal.Quotient.mk I r) (coord I v) x

/-- The differential regarded as a polynomial-linear map. -/
def polynomialDifferential (I : Ideal P) (n : ℕ) :
    Cochain I n →ₗ[P] Cochain I (n+1) where
  toFun := d I n
  map_add' := map_add _
  map_smul' := d_smul I n

/-- Specialization of a Koszul term along an inclusion of ideals. -/
def reduce (h : I ≤ J) (n : ℕ) : Cochain I n →ₗ[P] Cochain J n where
  toFun a := (Ideal.Quotient.factorₐ ℂ h).toLinearMap.compAlternatingMap a
  map_add' a b := by ext; simp
  map_smul' r a := by
    ext v
    change Ideal.Quotient.factor h (Ideal.Quotient.mk I r * a v) =
      Ideal.Quotient.mk J r * Ideal.Quotient.factor h (a v)
    rw [map_mul, Ideal.Quotient.factor_mk]

/-- A specialized form evaluates by reducing its value. -/
theorem reduce_apply (h : I ≤ J) (n : ℕ) (a : Cochain I n) (v : Fin n → σ →₀ ℂ) :
    reduce h n a v = Ideal.Quotient.factor h (a v) := rfl

/-- The linear coordinate forms specialize compatibly with their labels. -/
theorem reduce_coord (h : I ≤ J) (v : σ →₀ ℂ) :
    Ideal.Quotient.factor h (coord I v) = coord J v := by
  have eq : (Ideal.Quotient.factorₐ ℂ h).toLinearMap.comp (coord I) = coord J := by
    apply (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).ext
    intro i
    simp [coord]
  exact LinearMap.congr_fun eq v

/-- Reduction is a map of Koszul complexes. -/
theorem reduce_d (h : I ≤ J) (n : ℕ) (a : Cochain I n) :
    reduce h (n+1) (d I n a) = d J n (reduce h n a) := by
  ext v
  simp only [reduce_apply, d, koszulCochainDifferential_apply, operators, LinearMap.comp_apply,
    LinearMap.mul_apply', map_sum, Units.smul_def, map_zsmul, map_mul, reduce_coord]

/-- Every alternating form lifts through reduction of the coefficients.
A complex-linear section on the coefficient algebra suffices. -/
theorem reduce_surjective (h : I ≤ J) (n : ℕ) : Function.Surjective (reduce h n) := by
  let p := (Ideal.Quotient.factorₐ ℂ h).toLinearMap
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I q, rfl⟩
  obtain ⟨l, hl⟩ := LinearMap.exists_rightInverse_of_surjective p
    (LinearMap.range_eq_top.mpr hs)
  intro a
  exact ⟨l.compAlternatingMap a, AlternatingMap.ext fun v => LinearMap.congr_fun hl (a v)⟩

/-- The zero ideal presents the polynomial algebra itself. -/
def zeroEquiv (σ : Type) :
    MvPolynomial σ ℂ ≃ₗ[MvPolynomial σ ℂ] (MvPolynomial σ ℂ ⧸ (⊥ : Ideal (MvPolynomial σ ℂ))) :=
  LinearEquiv.ofBijective (Ideal.Quotient.mkₐ _ (⊥ : Ideal (MvPolynomial σ ℂ))).toLinearMap
    ⟨fun x y h => sub_eq_zero.mp (show x - y ∈ (⊥ : Ideal (MvPolynomial σ ℂ)) from
      Ideal.Quotient.eq.mp h), Ideal.Quotient.mk_surjective⟩

variable [Fintype σ]

/-- Exterior coordinates give a free basis of each polynomial Koszul term. -/
def freeCoordinates [LinearOrder σ] (n : ℕ) :
    Cochain (⊥ : Ideal P) n ≃ₗ[P] (Set.powersetCard σ n → P) :=
  let e := (coefficients (⊥ : Ideal P) n).trans
    (LinearEquiv.piCongrRight fun _ => (zeroEquiv σ).symm.restrictScalars ℂ)
  { toFun := e
    invFun := e.symm
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply
    map_add' := map_add _
    map_smul' := by
      intro r a
      funext u
      change (zeroEquiv σ).symm (coefficients ⊥ n (r • a) u) =
        r • (zeroEquiv σ).symm (coefficients ⊥ n a u)
      rw [← map_smul, coefficients_apply, coefficients_apply]
      rfl }

/-- The Koszul terms before specialization are free over the polynomial ring. -/
instance free_cochain (n : ℕ) : Module.Free P (Cochain (⊥ : Ideal P) n) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact Module.Free.of_equiv (freeCoordinates (σ := σ) n).symm

/-- A free form reduces to zero exactly when it belongs to the ideal times
the free module. Expand in the exterior basis for the reverse implication. -/
theorem ker_reduce (J : Ideal P) (n : ℕ) :
    LinearMap.ker (reduce (bot_le : ⊥ ≤ J) n) = J • (⊤ : Submodule P (Cochain (⊥ : Ideal P) n)) := by
  classical
  let : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let e := freeCoordinates (σ := σ) n
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have he : (∑ u, e a u • e.symm (Pi.single u 1)) = a := by
      apply e.injective
      rw [map_sum]
      funext v
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply Submodule.sum_mem
    intro u _
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hq : Ideal.Quotient.factor (bot_le : ⊥ ≤ J) (coefficients ⊥ n a u) = 0 := by
      rw [coefficients_apply, ← reduce_apply, h]
      rfl
    change Ideal.Quotient.factor (bot_le : ⊥ ≤ J)
      (zeroEquiv σ ((zeroEquiv σ).symm (coefficients ⊥ n a u))) = 0
    rwa [LinearEquiv.apply_symm_apply]
  · intro h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro r hr a _
      rw [map_smul, smul_form, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      ext
      simp
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]

end
end UnionCorr.ConeTor
