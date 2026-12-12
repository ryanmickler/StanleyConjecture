import StanleyConj.UnionFilteredNumerator
import StanleyConj.UnionTCFiltration

/-!
# Characters of polynomial jets by weight

At finite order, only weights of monomials of bounded degree can occur.
Projection onto a single weight therefore computes the trace via a finite
sum, even if the plane weights alone admit infinitely many monomials of
one weight. Adding the degree variable recovers the tangent-cone layers.
-/

open MvPolynomial Geo
namespace UnionCorr.FilteredTrace
open StairTC
noncomputable section
variable {σ : Type*} [Fintype σ]
variable {w : σ → TBasis →₀ ℤ} {J : Ideal (MvPolynomial σ ℂ)}

/-- The set of possible weights of monomials of degree less than `n`
is finite, with no positivity requirement on the plane weights. -/
theorem finite_jet_weights (w : σ → TBasis →₀ ℤ) (n : ℕ) :
    (Finsupp.weight w '' {e : σ →₀ ℕ | e.degree < n}).Finite :=
  Set.Finite.image _ ((Finsupp.finite_of_degree_le n).subset (fun _ he => Nat.le_of_lt he))

omit [Fintype σ] in
/-- A component whose weight does not occur below the cutoff is zero
in the polynomial jet. -/
theorem mem_degGe_of_missing_weight {n : ℕ} {γ : TBasis →₀ ℤ}
    (hγ : γ ∉ Finsupp.weight w '' {e : σ →₀ ℕ | e.degree < n})
    {f : MvPolynomial σ ℂ} (hf : f ∈ gradedPiece w γ) : f ∈ degGe n := by
  intro e he
  exact le_of_not_gt fun h => hγ ⟨e,h,hf (mem_support_iff.mp he)⟩

omit [Fintype σ] in
/-- The dimension of a jet weight space is zero outside the weights
of monomials below its cutoff. -/
theorem truncDim_of_missing_weight {n : ℕ} {γ : TBasis →₀ ℤ}
    (hγ : γ ∉ Finsupp.weight w '' {e : σ →₀ ℕ | e.degree < n})
    (J : Ideal (MvPolynomial σ ℂ)) : truncDim w J γ n = 0 :=
  Geo.KTheory.hilb_eq_zero_of_le w (J ⊔ degGe n) γ
    fun _ hf => Ideal.mem_sup_right (mem_degGe_of_missing_weight hγ hf)

/-- Only finitely many weights contribute to the character of a jet. -/
theorem truncDim_finite (w : σ → TBasis →₀ ℤ) (J : Ideal (MvPolynomial σ ℂ))
    (χ : (TBasis →₀ ℤ) → ℂ) (n : ℕ) :
    Function.HasFiniteSupport (fun γ => (truncDim w J γ n : ℂ) * χ γ) := by
  apply (finite_jet_weights w n).subset
  intro γ h
  by_contra hn
  exact h (by simp [truncDim_of_missing_weight hn J])

omit [Fintype σ] in
/-- For a plane-homogeneous ideal each weight projection preserves the
ideal of the jet. Total-degree truncation respects every plane grading. -/
theorem jet_homogeneous (hJ : IsHomogeneousIdeal w J) (n : ℕ) :
    IsHomogeneousIdeal w (J ⊔ degGe n) := by
  intro f hf γ
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (hJ _ ha γ))
    (Ideal.mem_sup_right (weightedHomogeneousComponent_mem_degGe _ _ hb))

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- Let a finite-dimensional vector space be presented as the quotient
by the jet ideal. If each weight vector transforms by the prescribed
character, its trace is the sum of the weighted truncation dimensions.
The proof constructs the projections using any linear lift to polynomials. -/
theorem trace_polynomial_jet (hJ : IsHomogeneousIdeal w J) (n : ℕ)
    (q : MvPolynomial σ ℂ →ₗ[ℂ] V) (hq : Function.Surjective q)
    (hk : ∀ f, q f = 0 ↔ f ∈ J ⊔ degGe n)
    (T : V →ₗ[ℂ] V) (χ : (TBasis →₀ ℤ) → ℂ)
    (hT : ∀ γ, ∀ f ∈ gradedPiece w γ, T (q f) = χ γ • q f) :
    LinearMap.trace ℂ V T = ∑ᶠ γ, (truncDim w J γ n : ℂ) * χ γ := by
  classical
  let s := (finite_jet_weights w n).toFinset
  obtain ⟨u, hu⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hu' (v : V) : q (u v) = v := LinearMap.congr_fun hu v
  let c := fun γ => weightedHomogeneousComponent (R := ℂ) w γ
  let p := fun γ => q.comp ((c γ).comp u)
  have hproj (γ : TBasis →₀ ℤ) :
      LinearMap.IsProj (q.comp (gradedPiece w γ).subtype).range (p γ) := by
    constructor
    · intro v
      exact ⟨⟨_,weightedHomogeneousComponent_mem w (u v) γ⟩,rfl⟩
    rintro _ ⟨f,rfl⟩
    have hmem : u (q f) - f.val ∈ J ⊔ degGe n :=
      (hk _).mp (by rw [map_sub, hu', sub_self])
    have h := (hk _).mpr (jet_homogeneous hJ n _ hmem γ)
    rw [map_sub, weightedHomogeneousComponent_eq_self (show IsWeightedHomogeneous w f.val γ from f.property),
      map_sub, sub_eq_zero] at h
    exact h
  have tr (γ : TBasis →₀ ℤ) :
      LinearMap.trace ℂ V (p γ) = (truncDim w J γ n : ℂ) := by
    rw [(hproj γ).trace, ← (q.comp (gradedPiece w γ).subtype).quotKerEquivRange.finrank_eq]
    have he : q.ker = (J ⊔ degGe n).restrictScalars ℂ :=
      Submodule.ext fun f => hk f
    rw [LinearMap.ker_comp, he]
    rfl
  have split (v : V) : ∑ γ ∈ s, p γ v = v := by
    have hh : (Function.support (fun γ => c γ (u v))).Finite :=
      weightedHomogeneousComponent_finsupp (w := w) (u v)
    have hsum : ∑ γ ∈ hh.toFinset, c γ (u v) = u v := by
      rw [← finsum_eq_sum _ hh]
      exact finsum_weightedHomogeneousComponent _ _
    have hs : ∑ γ ∈ hh.toFinset, q (c γ (u v)) = v := by rw [← map_sum, hsum, hu']
    have ha : ∑ γ ∈ hh.toFinset, q (c γ (u v)) = ∑ γ ∈ s ∪ hh.toFinset, q (c γ (u v)) := by
      apply Finset.sum_subset Finset.subset_union_right
      intro γ _ hγ
      have hzero : c γ (u v) = 0 := by
        by_contra hn
        exact hγ (hh.mem_toFinset.mpr hn)
      rw [hzero, map_zero]
    refine Eq.trans ?_ (ha.symm.trans hs)
    apply Finset.sum_subset Finset.subset_union_left
    intro γ _ hγ
    apply (hk _).mpr
    exact Ideal.mem_sup_right (mem_degGe_of_missing_weight
      (by simpa [s] using hγ) (weightedHomogeneousComponent_mem w (u v) γ))
  have he : T = ∑ γ ∈ s, χ γ • p γ := by
    apply LinearMap.ext
    intro v
    conv_lhs => rw [← split v, map_sum]
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro γ _
    exact hT γ _ (weightedHomogeneousComponent_mem w (u v) γ)
  rw [he, map_sum, finsum_eq_sum_of_support_subset _ (s := s) (by
    intro γ hγ
    simp only [s, Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hn
    exact hγ (by simp [truncDim_of_missing_weight hn J]))]
  apply Finset.sum_congr rfl
  intro γ _
  rw [map_smul, tr, smul_eq_mul, mul_comm]

end
end UnionCorr.FilteredTrace
