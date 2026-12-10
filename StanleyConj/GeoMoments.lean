import StanleyConj.GeoTwo
import StanleyConj.GeoJackPoly

/-!
# Moments of finitely supported functions on a lattice

General lemmas for the passage from the walls of the `K`-polynomial (`GeoKWallsLattice.lean`,
`GeoKWallsPivot.lean`, `GeoKWallsReverse.lean`) to the walls of the multidegree, which is the part
of lowest degree of the `K`-polynomial.

For `f : G →₀ ℤ → ℤ` the `k`-th moment is `mom f k = ∑_γ f(γ) γ^k ∈ ℚ[G]`, where `γ^k` is the
`k`-th power of the linear form `lin γ`. The moments of `kPoly w I` are the `kMoment`s of
`GeoMultidegree.lean`, and `mdeg w I` is `(-1)^c / c! · mom (kPoly w I) c` for the least `c` with a
nonzero moment.

* `linMap ρ`: the algebra map `ℚ[G] → ℚ[G']` induced by a homomorphism `ρ`, with
  `linMap ρ (lin γ) = lin (ρ γ)` (`linMap_lin`).
* `mom_push`: the moments of the image `δ ↦ Σ_{ρ γ = δ} f(γ)` are the images of the moments.
* `mom_dOp`, `mom_altSum`: multiplication by `1 - e^{v}` raises the index of the least nonzero
  moment by one and multiplies that moment by `-(a+1) · v`.
* `mom_delta`: the moments of `δ_0`.
* `mdeg_eq_of_moments`: `mdeg` from the least nonzero moment.
* `mom_isHomogeneous`: `mom f k` is homogeneous of degree `k`.
* `eq_zero_of_mem_span_of_lt`: a homogeneous polynomial of degree `d` that lies in the ideals of
  more than `d` pairwise non-proportional linear forms is `0`.
* `finsum_expW_injective`: `e^γ ↦ expW γ` is injective on finitely supported combinations.

**Sources.** `positivity_notes.md` §17, Remark 17.5 (final, 6 December 2026), which is ours and
unpublished. The lemmas are elementary and proved here from the definitions.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {G G' : Type*}

/-- The `k`-th moment `∑_γ f(γ) γ^k` of `f`. -/
def mom (f : (G →₀ ℤ) → ℤ) (k : ℕ) : MvPolynomial G ℚ :=
  ∑ᶠ γ, (f γ : ℚ) • lin γ ^ k

/-- The `k`-th moment `kMoment w I k` of `GeoMultidegree.lean` is the `k`-th moment `mom` of the
`K`-polynomial `kPoly w I`. -/
theorem kMoment_eq_mom {σ : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (k : ℕ) : kMoment w I k = mom (kPoly w I) k := rfl

/-- The algebra map `ℚ[G] → ℚ[G']` induced by `ρ`: `X b ↦ lin (ρ e_b)`. -/
def linMap (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) : MvPolynomial G ℚ →ₐ[ℚ] MvPolynomial G' ℚ :=
  aeval fun b => lin (ρ (Finsupp.single b 1))

namespace Moments

/-- The linear form `lin 0` of the zero weight is `0`. -/
theorem lin_zero : lin (0 : G →₀ ℤ) = 0 := by simp [lin]

/-- `lin` as an additive map. -/
def linHom : (G →₀ ℤ) →+ MvPolynomial G ℚ where
  toFun := lin
  map_zero' := lin_zero
  map_add' := JackPoly.lin_add

/-- The moment as a sum over a finite set containing the support of `f`. -/
theorem mom_eq_sum (f : (G →₀ ℤ) → ℤ) (S : Finset (G →₀ ℤ)) (hS : Function.support f ⊆ S)
    (k : ℕ) : mom f k = ∑ γ ∈ S, (f γ : ℚ) • lin γ ^ k :=
  finsum_eq_sum_of_support_subset _ fun γ hγ => hS fun h => hγ (by simp [h])

/-- If `f` has finite support, then so has its difference `D_v f`, `γ ↦ f(γ) - f(γ - v)`. -/
theorem support_dOp_finite (v : G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    (Function.support (dOp v f)).Finite := by
  have hs : (Function.support fun γ => f (γ - v)).Finite :=
    (hf.image (· + v)).subset fun γ hγ => ⟨γ - v, hγ, by simp⟩
  refine (hf.union hs).subset fun γ hγ => ?_
  by_contra h
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
  exact hγ (by simp [dOp, h.1, h.2])

/-- For `f` with finite support and the difference operator `(D_v f)(γ) = f(γ) - f(γ - v)`
(`dOp`), `mom (D_v f) k = mom f k - ∑_{m ≤ k} C(k, m) v^m mom f (k - m)`, where `v^m` is the
`m`-th power of the linear form `lin v`. -/
theorem mom_dOp_eq (v : G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) (k : ℕ) :
    mom (dOp v f) k = mom f k -
      ∑ m ∈ Finset.range (k + 1), (k.choose m : ℚ) • (lin v ^ m * mom f (k - m)) := by
  have hs : (Function.support fun γ => f (γ - v)).Finite :=
    (hf.image (· + v)).subset fun γ hγ => ⟨γ - v, hγ, by simp⟩
  have h1 : (Function.support fun γ => (f γ : ℚ) • lin γ ^ k).Finite :=
    hf.subset fun γ hγ h => hγ (by simp [h])
  have h2 : (Function.support fun γ => (f (γ - v) : ℚ) • lin γ ^ k).Finite :=
    hs.subset fun γ hγ h => hγ (by simp [h])
  have hshift : ∑ᶠ γ, (f (γ - v) : ℚ) • lin γ ^ k = ∑ᶠ γ, (f γ : ℚ) • lin (γ + v) ^ k := by
    rw [← finsum_comp_equiv (Equiv.addRight v)]
    simp
  have e1 : mom (dOp v f) k = mom f k - ∑ᶠ γ, (f (γ - v) : ℚ) • lin γ ^ k := by
    simp only [mom, dOp, Int.cast_sub, sub_smul]
    exact finsum_sub_distrib h1 h2
  rw [e1, hshift]
  congr 1
  set S := hf.toFinset
  have hS : Function.support f ⊆ S := by simp [S]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun γ hγ => hS fun h => hγ (by simp [h])]
  simp_rw [mom_eq_sum f S hS]
  simp_rw [JackPoly.lin_add, add_comm (lin _) (lin v), add_pow, Finset.smul_sum, Finset.mul_sum,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun γ _ => ?_
  simp only [smul_eq_C_mul, ← map_natCast (C : ℚ →+* MvPolynomial G ℚ)]
  ring

/-- For `γ ≥ 0`, `expW γ` is the image of the monomial with exponent `γ`. -/
theorem expW_of_nonneg {n : ℕ} (γ : Wt n) (hγ : ∀ b, 0 ≤ γ b) :
    expW γ = algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n)
      (monomial (Finsupp.mapRange Int.toNat Int.toNat_zero γ) 1) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_mapRange_index (fun _ => pow_zero _),
    map_finsuppProd, expW]
  refine Finsupp.prod_congr fun b _ => ?_
  rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (hγ b)]

end Moments

/-- The algebra map `linMap ρ : ℚ[G] → ℚ[G']` sends the linear form `lin γ` to `lin (ρ γ)`. -/
theorem linMap_lin (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (γ : G →₀ ℤ) :
    linMap ρ (lin γ) = lin (ρ γ) := by
  have := DFunLike.congr_fun (Finsupp.addHom_ext' (f := (linMap ρ).toLinearMap.toAddMonoidHom.comp
    Moments.linHom) (g := Moments.linHom.comp ρ) fun b => AddMonoidHom.ext_int ?_) γ
  · exact this
  · simp [Moments.linHom, JackPoly.lin_single_one, linMap]

/-- The moments of the image of `f` under `ρ` are the images of the moments of `f`. -/
theorem mom_push (ρ : (G →₀ ℤ) →+ (G' →₀ ℤ)) (f : (G →₀ ℤ) → ℤ)
    (hf : (Function.support f).Finite) (k : ℕ) :
    mom (fun δ => ∑ᶠ (γ : G →₀ ℤ) (_ : ρ γ = δ), f γ) k = linMap ρ (mom f k) := by
  classical
  set S := hf.toFinset
  have hS : Function.support f ⊆ S := by simp [S]
  have hfib : ∀ δ, ∑ᶠ (γ : G →₀ ℤ) (_ : ρ γ = δ), f γ =
      ∑ γ ∈ S.filter (fun γ => ρ γ = δ), f γ := by
    intro δ
    apply finsum_cond_eq_sum_of_cond_iff
    intro γ hγ
    simp [S, Finset.mem_filter, hγ]
  have hsupp : Function.support (fun δ => ∑ᶠ (γ : G →₀ ℤ) (_ : ρ γ = δ), f γ) ⊆ S.image ρ := by
    intro δ hδ
    rw [Function.mem_support, hfib] at hδ
    obtain ⟨γ, hγ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδ
    rw [Finset.mem_filter] at hγ
    exact Finset.mem_image.mpr ⟨γ, hγ.1, hγ.2⟩
  rw [Moments.mom_eq_sum _ _ hsupp, Moments.mom_eq_sum f S hS, map_sum]
  simp_rw [hfib, Int.cast_sum, Finset.sum_smul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image ρ) (g := ρ)
    (fun γ hγ => Finset.mem_image_of_mem ρ hγ)]
  refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ hγ => ?_
  rw [map_smul, map_pow, linMap_lin, (Finset.mem_filter.mp hγ).2]

/-- The moments of the indicator function `δ_0` of `0`: `mom δ_0 0 = 1` and `mom δ_0 k = 0` for
`k ≥ 1`. -/
theorem mom_delta [DecidableEq G] (k : ℕ) :
    mom (fun γ : G →₀ ℤ => if γ = 0 then (1 : ℤ) else 0) k = if k = 0 then 1 else 0 := by
  unfold mom
  rw [finsum_eq_single _ 0 (fun γ hγ => by simp [hγ])]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [Moments.lin_zero, zero_pow hk.ne', hk.ne']

/-- Multiplication by `1 - e^{v}` (`dOp v f`, written `D_v f`): if the moments of `f` of index less
than `a` vanish, those of `D_v f` of index less than `a + 1` vanish, and
`mom (D_v f) (a + 1) = -(a + 1) · v · mom f a`. -/
theorem mom_dOp (v : G →₀ ℤ) (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) (a : ℕ)
    (h : ∀ i < a, mom f i = 0) :
    (∀ i < a + 1, mom (dOp v f) i = 0) ∧
      mom (dOp v f) (a + 1) = (-((a + 1 : ℕ) : ℚ)) • (lin v * mom f a) := by
  have key : ∀ k, mom (dOp v f) k = -∑ m ∈ Finset.range k,
      ((k.choose (m + 1) : ℚ)) • (lin v ^ (m + 1) * mom f (k - (m + 1))) := by
    intro k
    rw [Moments.mom_dOp_eq v f hf k, Finset.sum_range_succ']
    simp
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [key, neg_eq_zero]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [h _ (by omega), mul_zero, smul_zero]
  · rw [key, Finset.sum_eq_single 0]
    · simp only [zero_add, Nat.choose_one_right, pow_one, Nat.add_sub_cancel, neg_smul]
    · intro m hm hm0
      rw [Finset.mem_range] at hm
      rw [h _ (by omega), mul_zero, smul_zero]
    · simp

/-- Multiplication by `∏_{m ∈ s} (1 - e^{w m})` (`altSum w s f`): if `f` has finite support and its
moments of index less than `a` vanish, then the moments of `altSum w s f` of index less than
`a + |s|` vanish, and its moment of index `a + |s|` is
`(-1)^{|s|} · (a + |s|).descFactorial |s| · ∏_{m ∈ s} lin (w m) · mom f a`, where
`(a + |s|).descFactorial |s| = (a + |s|)!/a!`. -/
theorem mom_altSum {σ : Type*} [DecidableEq σ] (w : σ → G →₀ ℤ) (s : Finset σ)
    (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) (a : ℕ) (h : ∀ i < a, mom f i = 0) :
    (∀ i < a + s.card, mom (altSum w s f) i = 0) ∧
      mom (altSum w s f) (a + s.card) =
        ((-1 : ℚ) ^ s.card * ((a + s.card).descFactorial s.card : ℚ)) •
          ((∏ m ∈ s, lin (w m)) * mom f a) := by
  induction s using Finset.induction_on generalizing f a with
  | empty => simpa [altSum_empty] using h
  | @insert b s hb ih =>
    rw [altSum_insert w hb]
    obtain ⟨hd1, hd2⟩ := mom_dOp (w b) f hf a h
    obtain ⟨h1, h2⟩ := ih (dOp (w b) f) (Moments.support_dOp_finite _ f hf) (a + 1) hd1
    rw [Finset.card_insert_of_notMem hb]
    refine ⟨fun i hi => h1 i (by omega), ?_⟩
    rw [show a + (s.card + 1) = a + 1 + s.card by omega, h2, hd2, Finset.prod_insert hb,
      Nat.descFactorial_succ, show a + 1 + s.card - s.card = a + 1 by omega]
    rw [mul_smul_comm, smul_smul]
    congr 1
    · push_cast
      ring
    · ring

/-- `mom f k` is homogeneous of degree `k`. -/
theorem mom_isHomogeneous (f : (G →₀ ℤ) → ℤ) (k : ℕ) : (mom f k).IsHomogeneous k := by
  unfold mom
  by_cases hfin : (Function.support fun γ => (f γ : ℚ) • lin γ ^ k).Finite
  · rw [finsum_eq_sum _ hfin]
    refine IsHomogeneous.sum _ _ _ fun γ _ => ?_
    have := (JackPoly.lin_isHomogeneous γ).pow k
    rw [one_mul] at this
    rw [smul_eq_C_mul]
    exact this.C_mul _
  · rw [finsum_of_infinite_support hfin]
    exact isHomogeneous_zero _ _ _

/-- If the moments `kMoment w I k` vanish for `k < c` and `kMoment w I c ≠ 0`, then
`mdeg w I = (-1)^c / c! · kMoment w I c`. -/
theorem mdeg_eq_of_moments {σ : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (c : ℕ) (h : ∀ k < c, kMoment w I k = 0)
    (hc : kMoment w I c ≠ 0) :
    mdeg w I = ((-1 : ℚ) ^ c / c.factorial) • kMoment w I c := by
  classical
  have h' : ∃ k, kMoment w I k ≠ 0 := ⟨c, hc⟩
  rw [mdeg, dif_pos h']
  rw [(Nat.find_eq_iff (m := c) h').mpr ⟨hc, fun n hn => not_not.mpr (h n hn)⟩]

/-- A homogeneous polynomial of degree `d < |s|` that lies in each ideal `(ℓ_k)`, `k ∈ s`, of
pairwise non-proportional nonzero linear forms, is `0`. -/
theorem eq_zero_of_mem_span_of_lt {σ ι : Type*} (s : Finset ι) (ℓ : ι → MvPolynomial σ ℚ)
    (hlin : ∀ k ∈ s, (ℓ k).IsHomogeneous 1) (hne : ∀ k ∈ s, ℓ k ≠ 0)
    (hprop : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ c : ℚ, ℓ k ≠ C c * ℓ k')
    (q : MvPolynomial σ ℚ) (d : ℕ) (hq : q.IsHomogeneous d) (hd : d < s.card)
    (hmem : ∀ k ∈ s, q ∈ Ideal.span {ℓ k}) : q = 0 := by
  by_contra hq0
  obtain ⟨u, hu⟩ := JackPoly.prod_dvd_of_prime s ℓ
    (fun k hk => JackPoly.prime_of_isHomogeneous_one (hlin k hk) (hne k hk))
    (fun k hk k' hk' hkk' => JackPoly.not_dvd_of_forall_ne_C_mul (hlin k hk) (hlin k' hk')
      (hne k hk) (hne k' hk') (hprop k' hk' k hk (Ne.symm hkk')))
    q (fun k hk => Ideal.mem_span_singleton.mp (hmem k hk))
  have hP : (∏ k ∈ s, ℓ k).IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s ℓ (fun _ => 1) hlin
  have hP0 : ∏ k ∈ s, ℓ k ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hq0 (by simpa using hu)
  have := JackPoly.totalDegree_add_of_isHomogeneous_mul hP0 hu0 (hu ▸ hq)
  rw [hP.totalDegree hP0] at this
  omega

/-- `e^γ ↦ expW γ` is injective on finitely supported combinations with integer coefficients. -/
theorem finsum_expW_injective {n : ℕ} {f g : Wt n → ℤ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite)
    (h : ∑ᶠ γ, (f γ : SymFrac n) * expW γ = ∑ᶠ γ, (g γ : SymFrac n) * expW γ) : f = g := by
  classical
  set S := hf.toFinset ∪ hg.toFinset
  have hfS : ∀ γ ∉ S, f γ = 0 := fun γ hγ => by
    by_contra h'
    exact hγ (Finset.mem_union_left _ (hf.mem_toFinset.mpr h'))
  have hgS : ∀ γ ∉ S, g γ = 0 := fun γ hγ => by
    by_contra h'
    exact hγ (Finset.mem_union_right _ (hg.mem_toFinset.mpr h'))
  have hsum : ∑ γ ∈ S, ((f γ - g γ : ℤ) : SymFrac n) * expW γ = 0 := by
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun γ hγ => by_contra fun h' => hγ (by
        simp [hfS γ h']),
      finsum_eq_sum_of_support_subset _ (s := S) fun γ hγ => by_contra fun h' => hγ (by
        simp [hgS γ h'])] at h
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  -- a shift `N` with `N + γ ≥ 0` for every `γ ∈ S`
  let N : Wt n := Finsupp.equivFunOnFinite.symm fun b => ∑ γ ∈ S, |γ b|
  have hN : ∀ γ ∈ S, ∀ b, 0 ≤ (N + γ) b := by
    intro γ hγ b
    have h1 : |γ b| ≤ ∑ γ' ∈ S, |γ' b| :=
      Finset.single_le_sum (f := fun γ' => |γ' b|) (fun _ _ => abs_nonneg _) hγ
    have h2 := neg_abs_le (γ b)
    have h3 : (N + γ) b = (∑ γ' ∈ S, |γ' b|) + γ b := by simp [N]
    rw [h3]
    linarith
  let d : Wt n → (GBasis n →₀ ℕ) := fun γ => Finsupp.mapRange Int.toNat Int.toNat_zero (N + γ)
  have hd : ∀ γ ∈ S, ∀ γ' ∈ S, d γ = d γ' → γ = γ' := by
    intro γ hγ γ' hγ' e
    have : N + γ = N + γ' := by
      ext b
      have := congrArg (fun x => ((x b : ℕ) : ℤ)) e
      simp only [d, Finsupp.mapRange_apply] at this
      rwa [Int.toNat_of_nonneg (hN γ hγ b), Int.toNat_of_nonneg (hN γ' hγ' b)] at this
    exact add_left_cancel this
  set P : MvPolynomial (GBasis n) ℚ := ∑ γ ∈ S, monomial (d γ) ((f γ - g γ : ℤ) : ℚ)
  have hP : algebraMap _ (SymFrac n) P =
      expW N * ∑ γ ∈ S, ((f γ - g γ : ℤ) : SymFrac n) * expW γ := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [show monomial (d γ) (((f γ - g γ : ℤ)) : ℚ) =
        C (((f γ - g γ : ℤ)) : ℚ) * monomial (d γ) 1 by rw [C_mul_monomial, mul_one],
      map_mul, ← Moments.expW_of_nonneg _ (hN γ hγ), expW_add,
      show C ((f γ - g γ : ℤ) : ℚ) = ((f γ - g γ : ℤ) : MvPolynomial (GBasis n) ℚ) from
        map_intCast _ _, map_intCast]
    ring
  rw [hsum, mul_zero, ← map_zero (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n)),
    (IsFractionRing.injective (MvPolynomial (GBasis n) ℚ) (SymFrac n)).eq_iff] at hP
  funext γ
  by_cases hγ : γ ∈ S
  · have := congrArg (coeff (d γ)) hP
    rw [coeff_zero, coeff_sum, Finset.sum_eq_single γ] at this
    · rw [coeff_monomial, if_pos rfl] at this
      exact sub_eq_zero.mp (Int.cast_eq_zero.mp this)
    · intro γ' hγ' hne
      rw [coeff_monomial, if_neg fun e => hne (hd γ' hγ' γ hγ e)]
    · exact fun h' => absurd hγ h'
  · rw [hfS γ hγ, hgS γ hγ]

end

end Geo
