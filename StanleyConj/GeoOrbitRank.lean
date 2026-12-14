import StanleyConj.GeoDegeneration
import StanleyConj.GeoZeroLocus
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of coordinate slices from torus ranks

We prove the sufficient rank inequality of `notes/geometric_symmetries/orbit_rank.md`, §1 (12 December
2026, commit `3dbab7d`). We use the character-span definition of orbit rank there.
The slice ideal can be reducible or nonreduced. Only the ambient ideal must be prime.

Instead of choosing an irreducible component and lifting functions invariant under its
generic stabilizer, choose independent coordinates on the slice using `Geo.KrullAux`.
They remain independent on the cone. Adjoining a nonvanishing coordinate of weight
outside their rational span preserves independence. The process uses one dimension of
the cone per extra rank. The reverse dimension inequality for the two sign slices is
`Geo.krullDim_le_add`.
-/

open MvPolynomial

namespace Geo
noncomputable section

variable {σ G : Type*}

/-- A character in rational coordinates, so finite kernels do not affect the rank. -/
def rationalWeight (u : G →₀ ℤ) : G → ℚ := fun g => u g

/-- The rational span of the characters on a set of coordinates. -/
def weightSpan (w : σ → G →₀ ℤ) (T : Finset σ) : Submodule ℚ (G → ℚ) :=
  Submodule.span ℚ ((rationalWeight ∘ w) '' (T : Set σ))

/-- The rank of the characters of the coordinates in `T`. -/
def weightRank (w : σ → G →₀ ℤ) (T : Finset σ) : ℕ :=
  Module.finrank ℚ (weightSpan w T)

open Classical in
/-- Maximum orbit rank on the zero locus of `I`. We take the maximum rational rank
of the characters of coordinates simultaneously nonzero at a complex point. For a
diagonal torus action this ignores any subtorus acting trivially. -/
def maxOrbitRank [Fintype σ] (w : σ → G →₀ ℤ) (I : Ideal (MvPolynomial σ ℂ)) : ℕ :=
  (Finset.univ.filter fun T : Finset σ =>
    ∃ x ∈ zeroLocus ℂ I, ∀ i ∈ T, x i ≠ 0).sup (weightRank w)

namespace OrbitRank

/-- The coordinates in `T` are algebraically independent modulo `I`. -/
def Independent (I : Ideal (MvPolynomial σ ℂ)) (T : Finset σ) : Prop :=
  ∀ f ∈ I, f ∈ supported ℂ (T : Set σ) → f = 0

variable {w : σ → G →₀ ℤ} {I : Ideal (MvPolynomial σ ℂ)} {T : Finset σ}

/-- The product of the coordinates avoids the radical exactly when the coordinates
are simultaneously nonzero at some point. This direction gives a lower rank bound. -/
theorem weightRank_le_of_prod_notMem [Fintype σ] (w : σ → G →₀ ℤ)
    (hT : (∏ i ∈ T, X i) ∉ I.radical) :
    weightRank w T ≤ maxOrbitRank w I := by
  classical
  apply Finset.le_sup (f := weightRank w)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hn
  let f : MvPolynomial σ ℂ := ∏ i ∈ T, X i
  have hf : f ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
    refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
    by_contra h
    simp only [f, map_prod, aeval_X] at h
    exact hn ⟨x, hx, Finset.prod_ne_zero_iff.mp h⟩
  rw [vanishingIdeal_zeroLocus_eq_radical] at hf
  exact hT hf

/-- Independent coordinates are simultaneously nonzero somewhere, even for a
nonradical ideal. Otherwise a power of their product would give a relation. -/
theorem Independent.weightRank_le [Fintype σ] (hT : Independent I T) (w : σ → G →₀ ℤ) :
    weightRank w T ≤ maxOrbitRank w I := by
  apply weightRank_le_of_prod_notMem
  let f : MvPolynomial σ ℂ := ∏ i ∈ T, X i
  rintro ⟨n, hn⟩
  have hmem : f ∈ supported ℂ (T : Set σ) :=
    Subalgebra.prod_mem _ fun _ hi => X_mem_supported.mpr hi
  have hne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i
  exact pow_ne_zero n hne (hT _ hn (pow_mem hmem n))

/-- The rational character of a monomial is the sum with its exponents as coefficients. -/
private lemma rationalWeight_weight (w : σ → G →₀ ℤ) (d : σ →₀ ℕ) :
    rationalWeight (Finsupp.weight w d) =
      ∑ j ∈ d.support, (d j : ℚ) • rationalWeight (w j) := by
  ext g
  simp [Finsupp.weight_apply, Finsupp.sum, rationalWeight, Finset.sum_apply,
    Finsupp.finsetSum_apply]

/-- If a monomial uses only coordinates whose weights lie in a rational subspace,
its weight lies in that subspace as well. -/
private lemma weight_mem {d : σ →₀ ℕ} {S : Submodule ℚ (G → ℚ)}
    (h : ∀ j ∈ d.support, rationalWeight (w j) ∈ S) :
    rationalWeight (Finsupp.weight w d) ∈ S := by
  rw [rationalWeight_weight]
  exact S.sum_mem fun j hj => S.smul_mem _ (h j hj)

/-- On adjoining a weight outside the old span, a monomial involving that
coordinate cannot have weight in the old span. -/
private lemma mem_of_weight_mem [DecidableEq σ] {i : σ} {d : σ →₀ ℕ}
    (hi : rationalWeight (w i) ∉ weightSpan w T)
    (hd : d.support ⊆ insert i T)
    (hw : rationalWeight (Finsupp.weight w d) ∈ weightSpan w T) :
    d.support ⊆ T := by
  have hnot : i ∉ d.support := by
    intro him
    rw [rationalWeight_weight, ← Finset.add_sum_erase _ _ him] at hw
    have hs : (∑ j ∈ d.support.erase i, (d j : ℚ) • rationalWeight (w j)) ∈
        weightSpan w T := by
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hj
      exact Submodule.subset_span
        ⟨j, (Finset.mem_insert.mp (hd hm)).resolve_left hne, rfl⟩
    have hn : (d i : ℚ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.mp him
    exact hi (((weightSpan w T).smul_mem_iff hn).mp
      (by simpa using (weightSpan w T).sub_mem hw hs))
  intro j hj
  exact (Finset.mem_insert.mp (hd hj)).resolve_left (by rintro rfl; exact hnot hj)

/-- Every relation on the enlarged set is divisible by the new coordinate.
A monomial omitting it would give a homogeneous component supported on the old set. -/
private lemma dvd_of_relation [DecidableEq σ] {i : σ} (hI : IsHomogeneousIdeal w I)
    (hT : Independent I T) (hi : rationalWeight (w i) ∉ weightSpan w T)
    {f : MvPolynomial σ ℂ} (hf : f ∈ I) (hs : f ∈ supported ℂ (↑(insert i T) : Set σ)) :
    X i ∣ f := by
  classical
  have hsub : ∀ d ∈ f.support, d.support ⊆ insert i T :=
    fun d hd j hj => mem_supported.mp hs ((mem_vars_iff_mem_support j).mpr ⟨d, hd, hj⟩)
  rw [f.as_sum]
  refine Finset.dvd_sum fun d hd => X_dvd_monomial.mpr (Or.inr ?_)
  intro hz
  have hdeg : rationalWeight (Finsupp.weight w d) ∈ weightSpan w T := by
    refine weight_mem fun j hj => Submodule.subset_span ⟨j, ?_, rfl⟩
    exact (Finset.mem_insert.mp (hsub d hd hj)).resolve_left
      (by rintro rfl; exact Finsupp.mem_support_iff.mp hj hz)
  let g := weightedHomogeneousComponent w (Finsupp.weight w d) f
  have hg : g ∈ supported ℂ (T : Set σ) := by
    refine mem_supported.mpr fun j hj => ?_
    obtain ⟨e, he, hje⟩ := (mem_vars_iff_mem_support j).mp hj
    unfold g at he
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at he
    split_ifs at he with heq
    · exact mem_of_weight_mem hi (hsub e (mem_support_iff.mpr he)) (by rwa [heq]) hje
    · exact False.elim (he rfl)
  have hg0 : g = 0 := hT g (hI f hf _) hg
  have hc := congrArg (coeff d) hg0
  simp [g, coeff_weightedHomogeneousComponent] at hc
  exact mem_support_iff.mp hd hc

/-- Adjoining a coordinate which does not vanish identically and whose weight is
outside the old span preserves independence on a prime cone. -/
theorem Independent.insert_of_weight_notMem [DecidableEq σ] (hT : Independent I T)
    (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime) {i : σ} (hx : X i ∉ I)
    (hi : rationalWeight (w i) ∉ weightSpan w T) :
    Independent I (insert i T) := by
  intro f hf hs
  induction h : degreeOf i f using Nat.strong_induction_on generalizing f with
  | h n ih =>
    obtain ⟨q, hq⟩ := dvd_of_relation hI hT hi hf hs
    rw [mul_comm] at hq
    subst f
    by_cases h0 : q = 0
    · simp [h0]
    have hmem := (hp.mem_or_mem hf).resolve_right hx
    have hsq : q ∈ supported ℂ (↑(insert i T) : Set σ) := by
      refine mem_supported.mpr fun j hj => ?_
      by_cases he : j = i
      · exact Finset.mem_insert.mpr (.inl he)
      · apply mem_supported.mp hs
        rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_X_of_ne q he]
        exact mem_vars_iff_degreeOf_ne_zero.mp hj
    rw [(degreeOf_mul_X_eq_degreeOf_add_one_iff i q).mpr h0] at h
    exact (h0 (ih (degreeOf i q) (by omega) q hmem hsq rfl)).elim

variable [Fintype σ]

/-- A bound on the span of the weights of all coordinates nonzero modulo the
ideal bounds the rank of every orbit, including those on smaller strata. -/
theorem maxOrbitRank_le_of_span [Finite G]
    (hall : ∀ i, X i ∉ I → rationalWeight (w i) ∈ weightSpan w T) :
    maxOrbitRank w I ≤ weightRank w T := by
  classical
  refine Finset.sup_le fun U hU => Submodule.finrank_mono ?_
  obtain ⟨x, hx, h⟩ := (Finset.mem_filter.mp hU).2
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  apply hall
  intro hmem
  exact h i hi (by simpa using hx (X i) hmem)

/-- Each missing rank requires an additional independent coordinate. Consequently
the size of an independent set plus the maximum orbit rank is bounded by the
dimension of the cone plus the weight rank of the set. -/
theorem Independent.card_add_maxOrbitRank_le [DecidableEq σ] [Finite G]
    (hT : Independent I T) (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    {m : ℕ} (hm : krullDim I = m) :
    T.card + maxOrbitRank w I ≤ m + weightRank w T := by
  classical
  induction hn : m - T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    have hcard : T.card ≤ m := by
      have h := KrullAux.card_le_krullDim_of_indep I T hT
      rw [hm] at h
      exact_mod_cast h
    by_cases hall : ∀ i, X i ∉ I → rationalWeight (w i) ∈ weightSpan w T
    · exact Nat.add_le_add hcard (maxOrbitRank_le_of_span hall)
    push Not at hall
    obtain ⟨i, hx, hi⟩ := hall
    have hit : i ∉ T := fun h => hi (Submodule.subset_span ⟨i, h, rfl⟩)
    have hnew := hT.insert_of_weight_notMem hI hp hx hi
    have hcard' : (insert i T).card ≤ m := by
      have h := KrullAux.card_le_krullDim_of_indep I _ hnew
      rw [hm] at h
      exact_mod_cast h
    have hr : weightRank w (insert i T) = weightRank w T + 1 := by
      unfold weightRank weightSpan
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
      exact Submodule.finrank_sup_span_singleton hi
    have hc := Finset.card_insert_of_notMem hit
    have h := ih (m - (insert i T).card) (by omega) hnew rfl
    omega

variable {τ : Type*} [DecidableEq τ] [DecidableEq σ]

omit [Fintype σ] in
/-- A coordinate retraction maps each independent set on the section to an
independent set of the same size on the ambient cone. -/
private lemma independent_image (e : τ ↪ σ)
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ) (he : ∀ i, φ (X (e i)) = X i)
    {U : Finset τ} (hU : Independent (I.map φ) U) :
    Independent I (U.image e) := by
  classical
  intro f hf hs
  rw [Finset.coe_image, supported_eq_range_rename] at hs
  obtain ⟨g, rfl⟩ := hs
  let lift : (e '' (U : Set τ)) → τ := fun j => (j.property.choose)
  have hl : ∀ j, e (lift j) = j.val := fun j => j.property.choose_spec.2
  have heq : φ.comp (rename (Subtype.val : (e '' (U : Set τ)) → σ)) = rename lift := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, rename_X, ← hl j, he]
  have hφ : rename lift g ∈ I.map φ := by
    rw [← heq]
    exact Ideal.mem_map_of_mem φ hf
  have hg : rename lift g = 0 := by
    refine hU _ hφ (mem_supported.mpr ?_)
    intro j hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (vars_rename lift g hj)
    exact k.property.choose_spec.1
  have hl' : (e : τ → σ) ∘ lift = Subtype.val := funext hl
  change rename Subtype.val g = 0
  simpa only [rename_rename, hl', map_zero] using congrArg (rename (e : τ → σ)) hg

end OrbitRank

/-- **Dimension of a coordinate slice from orbit ranks.** If a torus-stable prime
cone of dimension `m` has maximum orbit rank `r` and the coordinate slice of
dimension `d` has maximum orbit rank `s`, then `d + r ≤ m + s`. The retraction
`φ` fixes the selected coordinates. Its other values can be arbitrary. -/
theorem slice_dim_add_maxOrbitRank_le [Fintype σ] [DecidableEq σ] [Finite G]
    {τ : Type*} [Fintype τ] [DecidableEq τ] (w : σ → G →₀ ℤ)
    {I : Ideal (MvPolynomial σ ℂ)} (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (e : τ ↪ σ) (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (he : ∀ i, φ (X (e i)) = X i) {m d : ℕ} (hm : krullDim I = m)
    (hd : krullDim (I.map φ) = d) :
    d + maxOrbitRank w I ≤ m + maxOrbitRank (w ∘ e) (I.map φ) := by
  obtain ⟨U, hcard, hU⟩ := KrullAux.exists_indep_of_le_krullDim _ d hd.ge
  have h := (OrbitRank.independent_image e φ he hU).card_add_maxOrbitRank_le hI hp hm
  have hr : weightRank w (U.image e) = weightRank (w ∘ e) U := by
    have hspan : weightSpan w (U.image e) = weightSpan (w ∘ e) U := by
      unfold weightSpan
      rw [Finset.coe_image, ← Set.image_comp]
      rfl
    unfold weightRank
    rw [hspan]
  rw [hr, Finset.card_image_of_injective _ e.injective] at h
  exact (Nat.add_le_add_right hcard _).trans
    (h.trans (Nat.add_le_add_left (OrbitRank.Independent.weightRank_le hU _) _))

variable [Fintype σ] [DecidableEq σ]

open Classical in
omit [DecidableEq σ] in
/-- On an irreducible reduced cone the maximum orbit rank equals the rank of
all characters of coordinates not vanishing identically. Thus the ambient rank
in the criterion is the rank of the effective diagonal action. -/
theorem maxOrbitRank_eq_weightRank_of_isPrime [Finite G] (w : σ → G →₀ ℤ)
    {I : Ideal (MvPolynomial σ ℂ)} (hp : I.IsPrime) :
    maxOrbitRank w I = weightRank w (Finset.univ.filter fun i => X i ∉ I) := by
  apply le_antisymm
  · refine OrbitRank.maxOrbitRank_le_of_span fun i hi => Submodule.subset_span ?_
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  · apply OrbitRank.weightRank_le_of_prod_notMem
    rintro ⟨n, hn⟩
    obtain ⟨i, hi, hxi⟩ := Ideal.IsPrime.prod_mem_iff.mp (hp.mem_of_pow_mem n hn)
    exact (Finset.mem_filter.mp hi).2 hxi

/-- The rank inequality of §1 of the note, written without subtraction in ℕ.
The three ranks are computed on the cone and on its two sign slices. -/
def OrbitRankCriterion (u : σ → G →₀ ℤ) (pos : σ → Bool)
    (I : Ideal (MvPolynomial σ ℂ)) (m : ℕ) : Prop :=
  m + maxOrbitRank (fun i : PlusC pos => u i) (idealPlus pos I) +
    maxOrbitRank (fun i : MinusC pos => u i) (idealMinus pos I) ≤ 2 * maxOrbitRank u I

variable {H : Type*} [Finite G] {I : Ideal (MvPolynomial σ ℂ)}
    {w : σ → H →₀ ℤ} {u : σ → G →₀ ℤ} {pos : σ → Bool}
    {χ : (H →₀ ℤ) →+ ℤ} {m : ℕ}

/-- Equality is forced throughout the rank estimate. In particular strict
inequality in the sufficient test is impossible. Each slice dimension is the
ambient rank minus the maximum rank of the opposite slice. -/
theorem slice_dimensions_of_orbitRank (hw : IsPositiveGrading w)
    (hχ : IsChamber w pos χ) (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m) :
    ∃ dp dm : ℕ, krullDim (idealPlus pos I) = dp ∧ krullDim (idealMinus pos I) = dm ∧
      dp + dm = m ∧
      dp + maxOrbitRank (fun i : MinusC pos => u i) (idealMinus pos I) = maxOrbitRank u I ∧
      dm + maxOrbitRank (fun i : PlusC pos => u i) (idealPlus pos I) = maxOrbitRank u I := by
  have hle := krullDim_le_add w hw pos χ hχ I hI hp.ne_top
  obtain ⟨dp, hdp⟩ := KrullAux.krullDim_eq_nat _
    (Degeneration.idealPlus_ne_top w hw pos hI hp.ne_top)
  obtain ⟨dm, hdm⟩ := KrullAux.krullDim_eq_nat _
    (Degeneration.idealMinus_ne_top w hw pos hI hp.ne_top)
  have bp : dp + maxOrbitRank u I ≤
      m + maxOrbitRank (fun i : PlusC pos => u i) (idealPlus pos I) :=
    slice_dim_add_maxOrbitRank_le u hu hp
      (⟨Subtype.val, Subtype.val_injective⟩ : PlusC pos ↪ σ) (restrictPlus pos)
      (fun i => by simp [restrictPlus, i.property]) hm hdp
  have bm : dm + maxOrbitRank u I ≤
      m + maxOrbitRank (fun i : MinusC pos => u i) (idealMinus pos I) :=
    slice_dim_add_maxOrbitRank_le u hu hp
      (⟨Subtype.val, Subtype.val_injective⟩ : MinusC pos ↪ σ) (restrictMinus pos)
      (fun i => by simp [restrictMinus, i.property]) hm hdm
  rw [hdp, hdm, hm] at hle
  have hlower : m ≤ dp + dm := by exact_mod_cast hle
  unfold OrbitRankCriterion at hr
  exact ⟨dp, dm, hdp, hdm, by omega, by omega, by omega⟩

/-- **Sufficient rank criterion.** For a prime cone of dimension `m`, the two
slice dimensions sum to `m` if `m + r₊ + r₋ ≤ 2r`. The torus used to bound ranks
may differ from the positive grading defining the chamber. Both must preserve
the ideal. No irreducibility of the slices is required. -/
theorem krullDim_add_eq_of_orbitRank (hw : IsPositiveGrading w)
    (hχ : IsChamber w pos χ) (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m) :
    krullDim (idealPlus pos I) + krullDim (idealMinus pos I) = krullDim I := by
  obtain ⟨dp, dm, hdp, hdm, heq, _⟩ := slice_dimensions_of_orbitRank hw hχ hI hp hu hm hr
  rw [hdp, hdm, hm, ← Nat.cast_add, heq]

/-- Under the rank criterion, the signed multidegree is a nonnegative integral
sum of products of positive weights and negated negative weights. The exponents
and cardinalities are those of `Geo.degeneration_nonneg`. -/
theorem degeneration_nonneg_of_orbitRank (hw : IsPositiveGrading w)
    (hχ : IsChamber w pos χ) (hI : IsHomogeneousIdeal w I) (hp : I.IsPrime)
    (hu : IsHomogeneousIdeal u I) (hm : krullDim I = m)
    (hr : OrbitRankCriterion u pos I m) :
    ∃ dp dm : ℕ, krullDim (idealPlus pos I) = dp ∧ krullDim (idealMinus pos I) = dm ∧
      dp + dm = m ∧ ∃ c : Finset σ × Finset σ → ℕ,
      (∀ p, c p ≠ 0 → (∀ i ∈ p.1, pos i = true) ∧ (∀ i ∈ p.2, pos i = false) ∧
        p.1.card + dp = (Finset.univ.filter fun i => pos i = true).card ∧
        p.2.card + dm = (Finset.univ.filter fun i => pos i = false).card) ∧
      ((-1 : ℚ) ^ ((Finset.univ.filter fun i => pos i = false).card - dm)) • mdeg w I =
        ∑ p : Finset σ × Finset σ,
          (c p : ℚ) • ((∏ i ∈ p.1, lin (w i)) * ∏ i ∈ p.2, lin (-w i)) := by
  obtain ⟨dp, dm, hdp, hdm, hsum, _⟩ := slice_dimensions_of_orbitRank hw hχ hI hp hu hm hr
  exact ⟨dp, dm, hdp, hdm, hsum,
    degeneration_nonneg w hw pos χ hχ I hI hp dp dm (by rw [hsum, hm]) hdp.le hdm.le⟩

end
end Geo
