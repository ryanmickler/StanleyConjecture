import StanleyConj.GeoOrbitRank
import StanleyConj.GeoPLemmas

/-!
# Sharpness of the orbit rank bound for full-dimensional torus orbits

The last assertion of `notes/geometric_symmetries/orbit_rank.md`, §1 (12 December 2026, commit
`3dbab7d`), follows by bounding the rank of a point of a coordinate slice by
the dimension of its orbit closure. The latter bound uses the kernel of the
coaction at the point, so the slice itself need not be irreducible.
-/

open MvPolynomial

namespace Geo
noncomputable section

variable {σ τ G : Type*} {w : σ → G →₀ ℤ} {v : τ → G →₀ ℤ}
    {I : Ideal (MvPolynomial σ ℂ)}

namespace OrbitRank

open PLem

/-- The orbit closure ideal of a point is homogeneous. Its equations are the
polynomials all of whose homogeneous components vanish at the point. -/
private lemma homogeneous_ker_coact (x : τ → ℂ) (v : τ → G →₀ ℤ) :
    IsHomogeneousIdeal v (RingHom.ker (coact (aeval x) v)) := by
  classical
  intro f hf γ
  rw [RingHom.mem_ker] at hf ⊢
  apply AddMonoidAlgebra.ext
  ext δ
  rw [coact_apply, weightedHomogeneousComponent_of_mem
    (weightedHomogeneousComponent_mem v f γ)]
  split_ifs
  · rw [← coact_apply, hf, AddMonoidAlgebra.coeff_zero]
    rfl
  · simp

/-- A coordinate restriction preserving the surviving weights maps the cone
ideal into the orbit closure ideal of every point of the slice. -/
private lemma map_le_ker_coact (hI : IsHomogeneousIdeal w I)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hφ : ∀ i, φ (X i) = 0 ∨ ∃ j, φ (X i) = X j ∧ w i = v j)
    {x : τ → ℂ} (hx : x ∈ zeroLocus ℂ (I.map φ)) :
    I.map φ ≤ RingHom.ker (coact (aeval x) v) := by
  classical
  have heq : (coact (aeval x) v).comp φ.toRingHom = coact ((aeval x).comp φ) w := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [coact, MvPolynomial.algHom_C]
    · intro i
      rcases hφ i with hi | ⟨j, hi, hw⟩ <;> simp [coact, *]
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  change (coact (aeval x) v).comp φ.toRingHom f = 0
  rw [heq]
  apply AddMonoidAlgebra.ext
  ext γ
  rw [coact_apply]
  exact hx _ (Ideal.mem_map_of_mem φ (hI f hf γ))

end OrbitRank

variable [Finite G] [Fintype τ] [DecidableEq τ]

/-- The maximum orbit rank of a coordinate slice is at most its dimension.
The image ideal can be reducible or nonreduced. -/
theorem maxOrbitRank_map_le (hI : IsHomogeneousIdeal w I)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (hφ : ∀ i, φ (X i) = 0 ∨ ∃ j, φ (X i) = X j ∧ w i = v j)
    {d : ℕ} (hd : krullDim (I.map φ) = d) :
    maxOrbitRank v (I.map φ) ≤ d := by
  classical
  refine Finset.sup_le fun T hT => ?_
  obtain ⟨x, hx, hTx⟩ := (Finset.mem_filter.mp hT).2
  let J := RingHom.ker (PLem.coact (aeval x) v)
  have hp : J.IsPrime := RingHom.ker_isPrime _
  have hJ : I.map φ ≤ J := OrbitRank.map_le_ker_coact hI φ hφ hx
  obtain ⟨n, hn⟩ := KrullAux.krullDim_eq_nat J hp.ne_top
  have hnd : n ≤ d := by
    have h := Degeneration.krullDim_anti hJ
    rw [hn, hd] at h
    exact_mod_cast h
  have he : OrbitRank.Independent J ∅ := by
    obtain ⟨U, _, hU⟩ := KrullAux.exists_indep_of_le_krullDim J n hn.ge
    exact fun f hf hs => hU f hf (supported_mono (by simp) hs)
  have hbound := he.card_add_maxOrbitRank_le (OrbitRank.homogeneous_ker_coact x v) hp hn
  have hz : weightRank v ∅ = 0 := by
    have hs : weightSpan v ∅ = ⊥ := by simp [weightSpan]
    rw [weightRank, hs, finrank_bot]
  rw [hz, Finset.card_empty, zero_add, add_zero] at hbound
  refine le_trans ?_ (hbound.trans hnd)
  apply OrbitRank.weightRank_le_of_prod_notMem
  rintro ⟨k, hk⟩
  obtain ⟨i, hi, hxi⟩ := Ideal.IsPrime.prod_mem_iff.mp (hp.mem_of_pow_mem k hk)
  exact hTx i hi (by simpa [J, RingHom.mem_ker, PLem.coact] using hxi)

variable [Fintype σ] [DecidableEq σ]

/-- If the ambient rank equals the dimension of the prime cone, the dimension
of each coordinate slice equals the maximum rank on the slice. -/
theorem slice_dim_eq_maxOrbitRank (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (e : τ ↪ σ) (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (he : ∀ i, φ (X (e i)) = X i)
    (hφ : ∀ i, φ (X i) = 0 ∨ ∃ j, i = e j)
    (hm : krullDim I = maxOrbitRank w I) (hne : I.map φ ≠ ⊤) :
    krullDim (I.map φ) = maxOrbitRank (w ∘ e) (I.map φ) := by
  obtain ⟨d, hd⟩ := KrullAux.krullDim_eq_nat _ hne
  have h := slice_dim_add_maxOrbitRank_le w hI hp e φ he hm hd
  have hr : maxOrbitRank (w ∘ e) (I.map φ) ≤ d := by
    refine maxOrbitRank_map_le hI φ (fun i => ?_) hd
    rcases hφ i with hi | ⟨j, rfl⟩
    · exact .inl hi
    · exact .inr ⟨j, he j, rfl⟩
  rw [hd, show d = maxOrbitRank (w ∘ e) (I.map φ) by omega]

/-- For a prime cone with an orbit of full dimension the rank test is equivalent
to the dimension equality for the two sign slices. This is an equivalence of
geometric tests, without a converse assertion about Stanley nonnegativity. -/
theorem orbitRankCriterion_iff_of_full_rank {H : Type*} {u : σ → H →₀ ℤ}
    {pos : σ → Bool} {χ : (H →₀ ℤ) →+ ℤ} {m : ℕ}
    (hu : IsPositiveGrading u) (hχ : IsChamber u pos χ) (hI : IsHomogeneousIdeal u I)
    (hp : I.IsPrime) (hw : IsHomogeneousIdeal w I)
    (hm : krullDim I = m) (hr : maxOrbitRank w I = m) :
    OrbitRankCriterion w pos I m ↔
      krullDim (idealPlus pos I) + krullDim (idealMinus pos I) = krullDim I := by
  refine ⟨krullDim_add_eq_of_orbitRank hu hχ hI hp hw hm, fun h => ?_⟩
  have heq : krullDim I = maxOrbitRank w I := by rw [hr, hm]
  have hdp : krullDim (idealPlus pos I) =
      maxOrbitRank (fun i : PlusC pos => w i) (idealPlus pos I) := by
    refine slice_dim_eq_maxOrbitRank hw hp
      (⟨Subtype.val, Subtype.val_injective⟩ : PlusC pos ↪ σ) (restrictPlus pos)
      (fun i => by simp [restrictPlus, i.property]) (fun i => ?_) heq
      (Degeneration.idealPlus_ne_top u hu pos hI hp.ne_top)
    by_cases hi : pos i = true
    · exact .inr ⟨⟨i, hi⟩, rfl⟩
    · exact .inl (by simp [restrictPlus, hi])
  have hdm : krullDim (idealMinus pos I) =
      maxOrbitRank (fun i : MinusC pos => w i) (idealMinus pos I) := by
    refine slice_dim_eq_maxOrbitRank hw hp
      (⟨Subtype.val, Subtype.val_injective⟩ : MinusC pos ↪ σ) (restrictMinus pos)
      (fun i => by simp [restrictMinus, i.property]) (fun i => ?_) heq
      (Degeneration.idealMinus_ne_top u hu pos hI hp.ne_top)
    by_cases hi : pos i = false
    · exact .inr ⟨⟨i, hi⟩, rfl⟩
    · exact .inl (by simp [restrictMinus, hi])
  rw [hdp, hdm, hm] at h
  have he : maxOrbitRank (fun i : PlusC pos => w i) (idealPlus pos I) +
      maxOrbitRank (fun i : MinusC pos => w i) (idealMinus pos I) = m := by exact_mod_cast h
  unfold OrbitRankCriterion
  omega

end
end Geo
