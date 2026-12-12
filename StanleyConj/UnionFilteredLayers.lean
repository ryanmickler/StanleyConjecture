import StanleyConj.UnionFilteredWeights

/-!
# Summing tangent-cone layers on a finite jet

The difference of two consecutive truncation dimensions is the Hilbert
function of the corresponding tangent-cone layer. The trace version
sums over all plane weights, dropping the auxiliary degree character.
-/

open MvPolynomial Geo
namespace UnionCorr.FilteredTrace
open StairTC
noncomputable section
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {w : σ → TBasis →₀ ℤ} {J : Ideal (MvPolynomial σ ℂ)}
local notation "e" => Finsupp.single TBasis.deg (1 : ℤ)

omit [Fintype σ] [DecidableEq σ] in
/-- Plane weights of jet monomials have zero auxiliary degree. Thus
the original truncation has no component in any other degree. -/
theorem truncDim_of_nonzero_degree (hw : ∀ i, w i .deg = 0)
    (J : Ideal (MvPolynomial σ ℂ)) {γ : TBasis →₀ ℤ} (hγ : γ .deg ≠ 0) (n : ℕ) :
    truncDim w J γ n = 0 := by
  apply truncDim_of_missing_weight _ J
  rintro ⟨a,_,rfl⟩
  apply hγ
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.smul_apply, hw, smul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The character of the jet modulo degree `n` equals the cumulative
character of the tangent cone below degree `n`. The original ideal
is homogeneous only for the plane weights, and the character ignores
the supplementary total-degree component. -/
theorem truncDim_sum_eq_hilbertPrefix (hw : ∀ i, w i .deg = 0)
    (hJ : IsHomogeneousIdeal w J) (χ : (TBasis →₀ ℤ) → ℂ)
    (hχ : ∀ γ (n : ℕ), χ (γ + (n : ℤ) • e) = χ γ) (n : ℕ) :
    (∑ᶠ γ, (truncDim w J γ n : ℂ) * χ γ) =
      hilbertPrefix (refineW TBasis.deg w) (tangentConeIdeal J) (Finsupp.applyAddHom TBasis.deg) χ n := by
  let H := hilb (refineW TBasis.deg w) (tangentConeIdeal J)
  let f := fun (k : ℕ) (γ : TBasis →₀ ℤ) =>
    if γ .deg < (k : ℤ) then (H γ : ℂ) * χ γ else 0
  have hf (k : ℕ) : Function.HasFiniteSupport (f k) :=
    hilbertPrefix_finite (deg := Finsupp.applyAddHom TBasis.deg)
      (w := refineW TBasis.deg w) (fun i => by simp [refineW, hw]) (tangentConeIdeal J) χ k
  change _ = ∑ᶠ γ, f n γ
  induction n with
  | zero =>
    apply finsum_congr
    intro γ
    simp only [truncDim_zero, Nat.cast_zero, zero_mul, f]
    by_cases h : γ .deg < 0
    · have hz : H γ = 0 := hilb_refineW_eq_zero TBasis.deg w hw (tangentConeIdeal J) γ h
      simp only [if_pos h, hz, Nat.cast_zero, zero_mul]
    · exact (if_neg h).symm
  | succ n ih =>
    have hj := truncDim_finite w J χ
    apply (sub_left_inj (a := ∑ᶠ γ, f n γ)).mp
    conv_lhs => rhs; rw [← ih]
    rw [← finsum_sub_distrib (hj (n+1)) (hj n), ← finsum_sub_distrib (hf (n+1)) (hf n)]
    conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight ((n : ℤ) • e))]
    apply finsum_congr
    intro γ
    let δ := γ + (n : ℤ) • e
    change _ = f (n+1) δ - f n δ
    have hd : δ .deg = γ .deg + n := by simp [δ]
    by_cases hγ : γ .deg = 0
    · have hl : H δ + truncDim w J γ n = truncDim w J γ (n+1) :=
        hilb_tangentCone_add_truncDim TBasis.deg w hw J hJ γ hγ n
      have hv : χ δ = χ γ := hχ γ n
      rw [← hl, Nat.cast_add, add_mul, add_sub_cancel_right]
      simp only [f, if_pos (show δ .deg < ((n+1 : ℕ) : ℤ) by omega),
        if_neg (show ¬ δ .deg < (n : ℤ) by omega), hv, sub_zero]
    · rw [truncDim_of_nonzero_degree hw J hγ, truncDim_of_nonzero_degree hw J hγ]
      simp only [Nat.cast_zero, zero_mul, sub_self, f]
      have he : δ .deg < ((n+1 : ℕ) : ℤ) ↔ δ .deg < (n : ℤ) := by omega
      simp only [he, sub_self]

end
end UnionCorr.FilteredTrace
