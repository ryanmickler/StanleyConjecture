import StanleyConj.GenTangentConeDefs

/-!
# Products `∏ (1 - e^v)`, multidegrees of functions, and the evaluation `kEval`

This file proves the algebra of the `K`-polynomials and multidegrees used for the union
correspondence: the products `∏ (1 - e^v)`, the multidegree of a function on the lattice of weights,
the evaluation `kEval`, and the degree of the multidegree of a homogeneous ideal.

**Sources.** A. Knutson and E. Miller, *Gröbner geometry of Schubert polynomials*, Ann. of Math.
161 (2005), Theorems I.7.1 and D, through `knutson_miller2005_thm_i_7_1_additivity_multidegree` and
`knutson_miller2005_thm_d_positivity_multidegree_prime` (`GeoExternal.lean`), for the last item
below. The other statements are elementary.

* `altSumM M f` is `∏_{v ∈ M} (1 - e^v)` applied to `f`. It agrees with `KTheory.altSum`
  (`altSum_eq_altSumM`), is additive in `M` (`altSumM_add`) and keeps finite support.
* `mdegF_altSumM`: `mdegF (∏_{v ∈ M} (1 - e^v) f) = ∏_{v ∈ M} v · mdegF f` for nonzero `v` and
  finitely supported `f`. This is `mom_altSum` with the normalization of `mdeg`.
* `kEval_altSumM`: `kEval` of `∏ (1 - e^v) f` is `∏ (1 - u^{v₁} v^{v₂}) · kEval f`.
* `finsum_push`: a sum over the image of a homomorphism.
* `D_v = Geo.dOp v` is the difference operator `(D_v f)(γ) = f(γ) - f(γ - v)`, the operator
  `1 - e^v`, `mom f k = Σ_γ f(γ) γ^k` is the `k`-th moment, and `delta0` is the function `e^0`.
* From the cited additivity and positivity of multidegrees (`GeoExternal.lean`): for a positive
  grading and a homogeneous proper ideal of dimension `|σ| - c`, the multidegree is homogeneous of
  degree `c` (`mdeg_isHomogeneous_of_codim`), a nonzero multidegree homogeneous of degree `c`
  gives that dimension (`codim_of_mdeg`), and `mdeg w I = (-1)^c/c! · mom (kPoly w I) c`
  (`mdeg_eq_of_codim`).
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace StairTC

variable {G G' : Type*}

/-! ## `altSumM` -/

/-- The product over the empty multiset is the identity: `altSumM 0 f = f`. -/
theorem altSumM_zero (f : (G →₀ ℤ) → ℤ) : altSumM 0 f = f := by
  funext γ
  simp [altSumM]

/-- Adding a weight `v` to the multiset applies the operator `1 - e^v` once more:
`altSumM (v ::ₘ M) f = D_v (altSumM M f)`, with `(D_v g)(γ) = g(γ) - g(γ - v)`. -/
theorem altSumM_cons (v : G →₀ ℤ) (M : Multiset (G →₀ ℤ)) (f : (G →₀ ℤ) → ℤ) :
    altSumM (v ::ₘ M) f = Geo.dOp v (altSumM M f) := by
  funext γ
  simp only [altSumM, Geo.dOp, Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.card_cons, Multiset.sum_cons]
  have h : ∀ T : Multiset (G →₀ ℤ), (-1 : ℤ) ^ (Multiset.card T + 1) * f (γ - (v + T.sum)) =
      (-1) * ((-1) ^ Multiset.card T * f (γ - v - T.sum)) := by
    intro T
    rw [show γ - (v + T.sum) = γ - v - T.sum by abel, pow_succ]
    ring
  simp_rw [h, Multiset.sum_map_mul_left]
  ring

/-- `altSumM` of a sum of multisets is the composite: `∏_{v ∈ M + N} (1 - e^v) f` is
`∏_{v ∈ M} (1 - e^v)` applied to `∏_{v ∈ N} (1 - e^v) f`. -/
theorem altSumM_add (M N : Multiset (G →₀ ℤ)) (f : (G →₀ ℤ) → ℤ) :
    altSumM (M + N) f = altSumM M (altSumM N f) := by
  induction M using Multiset.induction_on with
  | empty => rw [zero_add, altSumM_zero]
  | cons a M ih => rw [Multiset.cons_add, altSumM_cons, altSumM_cons, ih]

/-- If `f` has finite support, so has `∏_{v ∈ M} (1 - e^v) f`. -/
theorem altSumM_support_finite (M : Multiset (G →₀ ℤ)) (f : (G →₀ ℤ) → ℤ)
    (hf : (Function.support f).Finite) : (Function.support (altSumM M f)).Finite := by
  induction M using Multiset.induction_on with
  | empty => rwa [altSumM_zero]
  | cons a M ih =>
    rw [altSumM_cons]
    exact Moments.support_dOp_finite a _ ih

/-- `Geo.altSum w s f = altSumM (s.val.map w) f`: for a finite set `s` of indices, `Geo.altSum`
(`GeoTwo.lean`, used by `mom_altSum`) is `altSumM` of the multiset of the weights `w t`, `t ∈ s`.
`Geo.KTheory.altSum` has the same definition. -/
theorem altSum_eq_altSumM {τ : Type*} [DecidableEq τ] (w : τ → G →₀ ℤ) (s : Finset τ)
    (f : (G →₀ ℤ) → ℤ) : Geo.altSum w s f = altSumM (s.val.map w) f := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [Geo.altSum_empty, Finset.empty_val, Multiset.map_zero, altSumM_zero]
  | @insert a s ha ih =>
    rw [Geo.altSum_insert w ha, ih, Finset.insert_val_of_notMem ha, Multiset.map_cons,
      ← Multiset.singleton_add, add_comm, altSumM_add, ← Multiset.cons_zero, altSumM_cons,
      altSumM_zero]

/-! ## Multidegrees of functions -/

/-- `mdegF f` is `(-1)^c / c! · mom f c` for the least index `c` with a nonzero moment. -/
theorem mdegF_eq_of_least (f : (G →₀ ℤ) → ℤ) (c : ℕ) (h : ∀ k < c, mom f k = 0)
    (hc : mom f c ≠ 0) : mdegF f = ((-1 : ℚ) ^ c / c.factorial) • mom f c := by
  classical
  have h' : ∃ k, mom f k ≠ 0 := ⟨c, hc⟩
  rw [mdegF, dif_pos h']
  rw [(Nat.find_eq_iff (m := c) h').mpr ⟨hc, fun n hn => not_not.mpr (h n hn)⟩]

/-- `mdegF f = 0` when every moment of `f` vanishes. -/
theorem mdegF_eq_zero (f : (G →₀ ℤ) → ℤ) (h : ∀ k, mom f k = 0) : mdegF f = 0 := by
  rw [mdegF, dif_neg (by push_neg; exact h)]

/-- `mdegF (D_v f) = v · mdegF f` for a nonzero `v` and a finitely supported `f`. -/
theorem mdegF_dOp [DecidableEq G] (v : G →₀ ℤ) (hv : v ≠ 0) (f : (G →₀ ℤ) → ℤ)
    (hf : (Function.support f).Finite) : mdegF (Geo.dOp v f) = lin v * mdegF f := by
  classical
  by_cases hex : ∃ k, mom f k ≠ 0
  · set a := Nat.find hex
    have hlt : ∀ i < a, mom f i = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
    have ha : mom f a ≠ 0 := Nat.find_spec hex
    obtain ⟨h1, h2⟩ := mom_dOp v f hf a hlt
    have hne : mom (Geo.dOp v f) (a + 1) ≠ 0 := by
      rw [h2]
      refine smul_ne_zero ?_ (mul_ne_zero (Identification.lin_ne_zero hv) ha)
      rw [neg_ne_zero]
      exact_mod_cast Nat.succ_ne_zero a
    rw [mdegF_eq_of_least _ (a + 1) h1 hne, mdegF_eq_of_least f a hlt ha, h2, smul_smul,
      mul_smul_comm]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    field_simp
    ring
  · push_neg at hex
    have h0 : ∀ k, mom (Geo.dOp v f) k = 0 := fun k =>
      (mom_dOp v f hf k fun i _ => hex i).1 k (Nat.lt_succ_self k)
    rw [mdegF_eq_zero _ h0, mdegF_eq_zero _ hex, mul_zero]

/-- For a multiset `M` of nonzero weights and a finitely supported `f`,
`mdegF (∏_{v ∈ M} (1 - e^v) f) = ∏_{v ∈ M} v · mdegF f`, each `v` read as a linear form. -/
theorem mdegF_altSumM [DecidableEq G] (M : Multiset (G →₀ ℤ)) (hM : ∀ v ∈ M, v ≠ 0)
    (f : (G →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    mdegF (altSumM M f) = (M.map lin).prod * mdegF f := by
  induction M using Multiset.induction_on with
  | empty => rw [altSumM_zero, Multiset.map_zero, Multiset.prod_zero, one_mul]
  | cons a M ih =>
    rw [altSumM_cons, mdegF_dOp a (hM a (Multiset.mem_cons_self a M)) _
        (altSumM_support_finite M f hf),
      ih fun v hv => hM v (Multiset.mem_cons_of_mem hv), Multiset.map_cons, Multiset.prod_cons,
      mul_assoc]

/-- The multidegree of the function `e^0` (`delta0`) is `1`. -/
theorem mdegF_delta0 [DecidableEq G] : mdegF (delta0 : (G →₀ ℤ) → ℤ) = 1 := by
  have hm : ∀ k, mom (delta0 : (G →₀ ℤ) → ℤ) k = if k = 0 then 1 else 0 := mom_delta
  rw [mdegF_eq_of_least _ 0 (fun k hk => absurd hk (Nat.not_lt_zero k)) (by simp [hm]), hm]
  simp

/-- The function `e^0` (`delta0`) has finite support. -/
theorem delta0_support_finite [DecidableEq G] :
    (Function.support (delta0 : (G →₀ ℤ) → ℤ)).Finite := by
  refine (Set.finite_singleton (0 : G →₀ ℤ)).subset fun γ hγ => ?_
  by_contra h
  exact hγ (by simp [delta0, Set.mem_singleton_iff.not.mp h])

/-! ## The evaluation `kEval` -/

/-- `kEval` of `D_γ f` is `(1 - u^{γ₁} v^{γ₂}) · kEval f` for a finitely supported `f`. -/
theorem kEval_dOp {F : Type*} [Field F] (u v : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (γ : TBasis →₀ ℤ) (f : (TBasis →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    kEval u v (Geo.dOp γ f) = (1 - u ^ γ TBasis.e1 * v ^ γ TBasis.e2) * kEval u v f := by
  have hs : (Function.support fun δ => f (δ - γ)).Finite :=
    (hf.image (· + γ)).subset fun δ hδ => ⟨δ - γ, hδ, by simp⟩
  have h1 : (Function.support fun δ : TBasis →₀ ℤ =>
      (f δ : F) * u ^ δ TBasis.e1 * v ^ δ TBasis.e2).Finite :=
    hf.subset fun δ hδ h => hδ (by simp [h])
  have h2 : (Function.support fun δ : TBasis →₀ ℤ =>
      (f (δ - γ) : F) * u ^ δ TBasis.e1 * v ^ δ TBasis.e2).Finite :=
    hs.subset fun δ hδ h => hδ (by simp [h])
  have hshift : ∑ᶠ δ : TBasis →₀ ℤ, (f (δ - γ) : F) * u ^ δ TBasis.e1 * v ^ δ TBasis.e2 =
      ∑ᶠ δ : TBasis →₀ ℤ, u ^ γ TBasis.e1 * v ^ γ TBasis.e2 *
        ((f δ : F) * u ^ δ TBasis.e1 * v ^ δ TBasis.e2) := by
    rw [← finsum_comp_equiv (Equiv.addRight γ)]
    refine finsum_congr fun δ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, Finsupp.coe_add, Pi.add_apply,
      zpow_add₀ hu, zpow_add₀ hv]
    ring
  unfold kEval
  simp only [Geo.dOp, Int.cast_sub, sub_mul]
  rw [finsum_sub_distrib h1 h2, hshift, ← mul_finsum' _ _ h1]
  ring

/-- For nonzero `u`, `v` in a field and a finitely supported `f`,
`kEval u v (∏_{γ ∈ M} (1 - e^γ) f) = ∏_{γ ∈ M} (1 - u^{γ₁} v^{γ₂}) · kEval u v f`. -/
theorem kEval_altSumM {F : Type*} [Field F] (u v : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (M : Multiset (TBasis →₀ ℤ)) (f : (TBasis →₀ ℤ) → ℤ) (hf : (Function.support f).Finite) :
    kEval u v (altSumM M f) =
      (M.map fun γ => 1 - u ^ γ TBasis.e1 * v ^ γ TBasis.e2).prod * kEval u v f := by
  induction M using Multiset.induction_on with
  | empty => rw [altSumM_zero, Multiset.map_zero, Multiset.prod_zero, one_mul]
  | cons a M ih =>
    rw [altSumM_cons, kEval_dOp u v hu hv a _ (altSumM_support_finite M f hf), ih,
      Multiset.map_cons, Multiset.prod_cons, mul_assoc]

/-- `kEval u v` of the function `e^0` (`delta0`) is `1`. -/
theorem kEval_delta0 {F : Type*} [Field F] (u v : F) : kEval u v delta0 = 1 := by
  unfold kEval
  rw [finsum_eq_single _ 0 (fun γ hγ => by simp [delta0, hγ])]
  simp [delta0]

/-- A sum over the target of a homomorphism `π` of the fibre sums of `f`. -/
theorem finsum_push {F : Type*} [Field F] (π : (G →₀ ℤ) →+ (G' →₀ ℤ)) (f : (G →₀ ℤ) → ℤ)
    (hf : (Function.support f).Finite) (g : (G' →₀ ℤ) → F) :
    ∑ᶠ δ, ((∑ᶠ (γ : G →₀ ℤ) (_ : π γ = δ), f γ : ℤ) : F) * g δ = ∑ᶠ γ, (f γ : F) * g (π γ) := by
  classical
  set S := hf.toFinset
  have hS : Function.support f ⊆ S := by simp [S]
  have hfib : ∀ δ, ∑ᶠ (γ : G →₀ ℤ) (_ : π γ = δ), f γ =
      ∑ γ ∈ S.filter (fun γ => π γ = δ), f γ := by
    intro δ
    apply finsum_cond_eq_sum_of_cond_iff
    intro γ hγ
    simp [S, Finset.mem_filter, hγ]
  have hsupp : Function.support (fun δ =>
      ((∑ᶠ (γ : G →₀ ℤ) (_ : π γ = δ), f γ : ℤ) : F) * g δ) ⊆ S.image π := by
    intro δ hδ
    rw [Function.mem_support, hfib] at hδ
    have : ∑ γ ∈ S.filter (fun γ => π γ = δ), f γ ≠ 0 := fun h => hδ (by rw [h]; simp)
    obtain ⟨γ, hγ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    rw [Finset.mem_filter] at hγ
    exact Finset.mem_image.mpr ⟨γ, hγ.1, hγ.2⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset (s := S) _ (fun γ hγ => hS fun h => hγ (by simp [h]))]
  simp_rw [hfib, Int.cast_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image π) (g := π)
    (fun γ hγ => Finset.mem_image_of_mem π hγ)]
  refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ hγ => ?_
  rw [(Finset.mem_filter.mp hγ).2]

/-! ## Codimension and the degree of the multidegree (from the cited `GeoExternal` results) -/

/-- In `WithBot ℕ∞`, `d + c = N` and `d + c' = N` for natural numbers `c`, `c'`, `N` give
`c = c'`. -/
theorem nat_eq_of_add_eq {d : WithBot ℕ∞} {c c' N : ℕ} (h : d + (c : WithBot ℕ∞) = N)
    (h' : d + (c' : WithBot ℕ∞) = N) : c = c' := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have h1 : (⊤ : ℕ∞) + c = N := by exact_mod_cast h
      simp at h1
    | coe n =>
      have h1 : n + c = N := by exact_mod_cast h
      have h2 : n + c' = N := by exact_mod_cast h'
      omega

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- For a positive grading `w` and a homogeneous proper ideal `I` with `dim I + c = |σ|`, the
multidegree `mdeg w I` is homogeneous of degree `c`. -/
theorem mdeg_isHomogeneous_of_codim (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) (c : ℕ)
    (hc : Geo.krullDim I + (c : WithBot ℕ∞) = (Fintype.card σ : WithBot ℕ∞)) :
    (mdeg w I).IsHomogeneous c := by
  obtain ⟨s, m, hs, heq⟩ := knutson_miller2005_thm_i_7_1_additivity_multidegree w hw I hI hne
  rw [heq]
  refine IsHomogeneous.sum _ _ _ fun P hP => ?_
  obtain ⟨hmin, hPh, hdim⟩ := hs P hP
  obtain ⟨cT, hcT, hP'⟩ := knutson_miller2005_thm_d_positivity_multidegree_prime w hw P hmin.1.1 hPh
  rw [hP', Finset.smul_sum]
  refine IsHomogeneous.sum _ _ _ fun T _ => ?_
  by_cases h0 : cT T = 0
  · rw [h0, Nat.cast_zero, zero_smul, smul_zero]
    exact isHomogeneous_zero _ _ _
  · have hcard : T.card = c := by
      have := hcT T h0
      rw [hdim, add_comm] at this
      exact (nat_eq_of_add_eq hc this).symm
    have hprod : (∏ i ∈ T, lin (w i)).IsHomogeneous c := by
      have := IsHomogeneous.prod T (fun i => lin (w i)) (fun _ => 1)
        (fun i _ => JackPoly.lin_isHomogeneous (w i))
      rwa [Finset.sum_const, smul_eq_mul, mul_one, hcard] at this
    rw [smul_smul, smul_eq_C_mul]
    exact hprod.C_mul _

/-- For a positive grading `w` and a homogeneous proper ideal `I` whose multidegree is nonzero and
homogeneous of degree `c`, `dim I + c = |σ|`. -/
theorem codim_of_mdeg (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) (c : ℕ)
    (h0 : mdeg w I ≠ 0) (hh : (mdeg w I).IsHomogeneous c) :
    Geo.krullDim I + (c : WithBot ℕ∞) = (Fintype.card σ : WithBot ℕ∞) := by
  obtain ⟨s, m, hs, heq⟩ := knutson_miller2005_thm_i_7_1_additivity_multidegree w hw I hI hne
  have hex : ∃ d : ℕ, Geo.krullDim I + (d : WithBot ℕ∞) = Fintype.card σ := by
    by_contra hnone
    push_neg at hnone
    apply h0
    rw [heq]
    refine Finset.sum_eq_zero fun P hP => ?_
    obtain ⟨hmin, hPh, hdim⟩ := hs P hP
    obtain ⟨cT, hcT, hP'⟩ := knutson_miller2005_thm_d_positivity_multidegree_prime w hw P hmin.1.1 hPh
    rw [hP', Finset.sum_eq_zero fun T _ => ?_, smul_zero]
    by_cases hT : cT T = 0
    · rw [hT, Nat.cast_zero, zero_smul]
    · exfalso
      apply hnone T.card
      rw [add_comm, ← hdim]
      exact hcT T hT
  obtain ⟨d, hd⟩ := hex
  have hdh := mdeg_isHomogeneous_of_codim w hw I hI hne d hd
  rw [hh.inj_right hdh h0]
  exact hd

/-- For a positive grading `w` and a homogeneous proper ideal `I` with `dim I + c = |σ|`,
`mdeg w I = (-1)^c / c! · mom (kPoly w I) c`, the `c`-th moment of the `K`-polynomial. -/
theorem mdeg_eq_of_codim (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) (c : ℕ)
    (hc : Geo.krullDim I + (c : WithBot ℕ∞) = (Fintype.card σ : WithBot ℕ∞)) :
    mdeg w I = ((-1 : ℚ) ^ c / c.factorial) • mom (kPoly w I) c := by
  classical
  have hhom : (mdeg w I).IsHomogeneous c := mdeg_isHomogeneous_of_codim w hw I hI hne c hc
  rw [mdeg_eq_mdegF] at hhom ⊢
  by_cases hex : ∃ k, mom (kPoly w I) k ≠ 0
  · set c' := Nat.find hex
    have hlt : ∀ i < c', mom (kPoly w I) i = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
    have hne' : mom (kPoly w I) c' ≠ 0 := Nat.find_spec hex
    have hm := mdegF_eq_of_least _ c' hlt hne'
    have hnz : mdegF (kPoly w I) ≠ 0 := by
      rw [hm]
      refine smul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) ?_) hne'
      exact_mod_cast Nat.factorial_ne_zero c'
    have hhom' : (mdegF (kPoly w I)).IsHomogeneous c' := by
      rw [hm, smul_eq_C_mul]
      exact (mom_isHomogeneous _ _).C_mul _
    have hcc : c' = c := hhom'.inj_right hhom hnz
    rw [hm, hcc]
  · push_neg at hex
    rw [mdegF_eq_zero _ hex, hex c, smul_zero]

end StairTC

end

end UnionCorr
