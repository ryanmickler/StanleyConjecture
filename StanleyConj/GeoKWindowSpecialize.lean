import StanleyConj.GeoMoments
import StanleyConj.GeoKPolyFinite

/-!
# `KWindowNonneg` at a character

`KWindowNonneg n` (`GeoStatements.lean`) is an identity between Laurent polynomials in the
characters `row_i`, `col_j`, `β`, written in the fraction field `SymFrac n`. This file proves that
the Laurent polynomial ring `ℚ[Wt n]` embeds in `SymFrac n` (`laurentHom_injective`). So the
identity holds in `ℚ[Wt n]`, and every character of `Wt n` with values in a field gives an
identity of values (`kWindowNonneg_specialize`).

The argument is elementary and ours. Multiplying a Laurent polynomial by a monomial `e^D` with
`D` large makes all of its exponents nonnegative, and `MvPolynomial (GBasis n) ℚ` embeds in its
fraction field.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

section Laurent

/-- The Laurent monomials `γ ↦ e^γ = expW γ` as a monoid homomorphism. -/
def expWHom : Multiplicative (Wt n) →* SymFrac n where
  toFun γ := expW γ.toAdd
  map_one' := expW_zero
  map_mul' a b := expW_add a.toAdd b.toAdd

/-- **The Laurent polynomial ring in `SymFrac n`**: the `ℚ`-algebra homomorphism
`ℚ[Wt n] → SymFrac n` with `single γ c ↦ c e^γ`. -/
def laurentHom : AddMonoidAlgebra ℚ (Wt n) →ₐ[ℚ] SymFrac n :=
  AddMonoidAlgebra.lift ℚ (SymFrac n) (Wt n) expWHom

theorem laurentHom_single (γ : Wt n) (c : ℚ) :
    laurentHom (AddMonoidAlgebra.single γ c) = algebraMap ℚ (SymFrac n) c * expW γ := by
  rw [laurentHom, AddMonoidAlgebra.lift_single, Algebra.smul_def]
  rfl

theorem laurentHom_apply (a : AddMonoidAlgebra ℚ (Wt n)) :
    laurentHom a = ∑ γ ∈ a.coeff.support, algebraMap ℚ (SymFrac n) (a.coeff γ) * expW γ := by
  rw [laurentHom, AddMonoidAlgebra.lift_apply']
  rfl

/-- **`ℚ[Wt n]` embeds in `SymFrac n`.** For `a` in the kernel, choose `D` with `γ + D ≥ 0` on the
support of `a`. Then `e^D · laurentHom a` is the image of the polynomial
`∑_γ a_γ x^{γ + D}`, which is therefore `0`, and its coefficients are those of `a`. -/
theorem laurentHom_injective : Function.Injective (laurentHom (n := n)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  set S := a.coeff.support
  let D : Wt n := ∑ γ ∈ S, Finsupp.mapRange (fun z : ℤ => |z|) abs_zero γ
  have hD : ∀ γ ∈ S, ∀ b, 0 ≤ γ b + D b := by
    intro γ hγ b
    have h1 : |γ b| ≤ D b := by
      have := Finset.single_le_sum (s := S)
        (f := fun γ' : Wt n => Finsupp.mapRange (fun z : ℤ => |z|) abs_zero γ' b)
        (fun γ' _ => abs_nonneg _) hγ
      simpa [D, Finsupp.finsetSum_apply] using this
    linarith [neg_abs_le (γ b)]
  let e : Wt n → (GBasis n →₀ ℕ) := fun γ => Finsupp.mapRange Int.toNat Int.toNat_zero (γ + D)
  have he : ∀ γ ∈ S, ∀ γ' ∈ S, e γ = e γ' → γ = γ' := by
    intro γ hγ γ' hγ' h
    ext b
    have h2 := congrArg (fun f : GBasis n →₀ ℕ => ((f b : ℕ) : ℤ)) h
    simp only [e, Finsupp.mapRange_apply, Finsupp.add_apply] at h2
    rw [Int.toNat_of_nonneg (hD γ hγ b), Int.toNat_of_nonneg (hD γ' hγ' b)] at h2
    linarith
  have hp : algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n)
      (∑ γ ∈ S, monomial (e γ) (a.coeff γ)) = laurentHom a * expW D := by
    rw [laurentHom_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hmono : (monomial (e γ) (a.coeff γ) : MvPolynomial (GBasis n) ℚ) =
        C (a.coeff γ) * monomial (e γ) 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hmono, map_mul, mul_assoc, ← expW_add,
      Moments.expW_of_nonneg (γ + D) (fun b => by simpa using hD γ hγ b),
      IsScalarTower.algebraMap_apply ℚ (MvPolynomial (GBasis n) ℚ) (SymFrac n),
      MvPolynomial.algebraMap_eq]
  have hp0 : (∑ γ ∈ S, monomial (e γ) (a.coeff γ) : MvPolynomial (GBasis n) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (GBasis n) ℚ) (SymFrac n)
    rw [hp, ha, zero_mul, map_zero]
  ext γ₀
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hne
  have hγ₀ : γ₀ ∈ S := Finsupp.mem_support_iff.2 hne
  have hc := congrArg (MvPolynomial.coeff (e γ₀)) hp0
  rw [coeff_sum, coeff_zero, Finset.sum_eq_single γ₀] at hc
  · simp only [coeff_monomial, ite_true] at hc
    exact hne hc
  · intro γ hγ hne'
    have : e γ ≠ e γ₀ := fun h => hne' (he γ hγ γ₀ hγ₀ h)
    simp [coeff_monomial, this]
  · intro h
    exact absurd hγ₀ h

end Laurent

/-- **`KWindowNonneg` at a character.** Let `χ` be a character of `Wt n` with values in a field `K`
with an algebra structure over `ℚ`. If `KWindowNonneg n` holds with `n ≥ 2`, then the same terms
give the identity of values

`(-1)^{n²+1} ε χ(E_W + hookLp) Σ_γ 𝒦(𝒫)_γ χ(γ) = Σ_p c_p χ(E_p) ∏_{m ∈ S_p} (χ(hookOf m) - 1)`

in `K`. The identity of `KWindowNonneg n` lies in the image of `ℚ[Wt n]`, on which `laurentHom` is
injective (`laurentHom_injective`), and `χ` extends to `ℚ[Wt n]`. -/
theorem kWindowNonneg_specialize (hn : 2 ≤ n) (h : KWindowNonneg n) {K : Type*} [Field K]
    [Algebra ℚ K] (χ : Multiplicative (Wt n) →* K) :
    ∃ (s : Finset (Wt n × Finset (Coord n))) (c : Wt n × Finset (Coord n) → ℕ),
      (∀ p ∈ s, IsGapNonneg p.1 ∧
        (p.2.filter (fun m => isPlus m = true)).card = (n + 1).choose 2 - 1 ∧
        (p.2.filter (fun m => isPlus m = false)).card = n.choose 2 + 2) ∧
      (-1 : K) ^ (n ^ 2 + 1) * (eps n : K) * χ (.ofAdd (EW n + hookLp n)) *
          ∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : K) * χ (.ofAdd γ) =
        ∑ p ∈ s, (c p : K) * χ (.ofAdd p.1) * ∏ m ∈ p.2, (χ (.ofAdd (hookOf m)) - 1) := by
  classical
  obtain ⟨s, c, hs, hEq⟩ := h
  refine ⟨s, c, hs, ?_⟩
  have hfin := kPoly_support_finite (wP (n := n)) (wP_positive hn) (Pideal n) Pideal_homogeneous
  set S := hfin.toFinset
  let sg : Wt n → AddMonoidAlgebra ℚ (Wt n) := fun γ => AddMonoidAlgebra.single γ 1
  let kA : AddMonoidAlgebra ℚ (Wt n) :=
    ∑ γ ∈ S, (kPoly wP (Pideal n) γ : AddMonoidAlgebra ℚ (Wt n)) * sg γ
  have hsg : ∀ γ, laurentHom (sg γ) = expW γ := fun γ => by
    rw [laurentHom_single, map_one, one_mul]
  have hsubS : Function.support (fun γ => (kPoly wP (Pideal n) γ : SymFrac n) * expW γ) ⊆
      (S : Set (Wt n)) := by
    intro γ hγ
    rw [Set.Finite.coe_toFinset]
    intro h0
    apply hγ
    simp only [h0, Int.cast_zero, zero_mul]
  have hsubK : Function.support (fun γ => (kPoly wP (Pideal n) γ : K) * χ (.ofAdd γ)) ⊆
      (S : Set (Wt n)) := by
    intro γ hγ
    rw [Set.Finite.coe_toFinset]
    intro h0
    apply hγ
    simp only [h0, Int.cast_zero, zero_mul]
  have hk : laurentHom kA = kSum wP (Pideal n) := by
    rw [kSum, finsum_eq_sum_of_support_subset _ hsubS]
    simp only [kA, map_sum, map_mul, map_intCast, hsg]
  have hlr : (-1 : AddMonoidAlgebra ℚ (Wt n)) ^ (n ^ 2 + 1) * (eps n : AddMonoidAlgebra ℚ (Wt n)) *
        sg (EW n + hookLp n) * kA =
      ∑ p ∈ s, (c p : AddMonoidAlgebra ℚ (Wt n)) * sg p.1 * ∏ m ∈ p.2, (sg (hookOf m) - 1) := by
    apply laurentHom_injective
    simp only [map_mul, map_pow, map_neg, map_one, map_intCast, map_sum, map_prod, map_sub,
      map_natCast, hsg, hk]
    exact hEq
  have hχ := congrArg (AddMonoidAlgebra.lift ℚ K (Wt n) χ) hlr
  have hsgχ : ∀ γ, AddMonoidAlgebra.lift ℚ K (Wt n) χ (sg γ) = χ (.ofAdd γ) := fun γ => by
    simp [sg]
  simp only [kA, map_mul, map_pow, map_neg, map_one, map_intCast, map_sum, map_prod, map_sub,
    map_natCast, hsgχ] at hχ
  rw [finsum_eq_sum_of_support_subset _ hsubK]
  exact hχ

end

end Geo
