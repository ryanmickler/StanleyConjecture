import StanleyConj.UnionTCFiltration
import StanleyConj.UnionTCEquiv
import StanleyConj.UnionKPolyAlg
import StanleyConj.UnionKPolyRegrade
import StanleyConj.UnionKPolyFree
import StanleyConj.UnionYnFacts
import StanleyConj.UnionStairWeights
import StanleyConj.GenTangentCone
import StanleyConj.TangentSpaceProof

/-!
# The tangent cone of `𝔏` at the staircase triples

This file computes the class and the `K`-polynomial of the tangent cone `TC_T` of the union
correspondence `𝔏` at the staircase triples `T_n = (δ_{n-1}, (2, 1^{n-2}); δ_n)`, `n ≥ 3`, in
terms of the variety `𝒫`, and the Jack coefficient `g_{T_n}` that the Jack equality `unionJack`
gives (`stair_jack`). The computation is in the chart space `A_{T_n}` with the grading by `𝕋`
and the total degree (`UnionChart.lean`). Notation (`δ_m`, `Y_n`, `stairHom n`) as in the module
docstring of `UnionStairDefs.lean`. `𝒫` is the variety of `UnionGerm.lean` (`Pideal n`), the
closure of the set of `(A, B, b)` with `rank B = n - 1`, `b ≠ 0` and `A = adj(B)/b`.

**Sources.**
* `union_correspondence_note.tex` (version of 7 December 2026, "the note" below), Theorem 6.1,
  Proposition 3.1 and Corollary 6.3 (iii) (ours, unpublished).
* J. Fogarty, *Algebraic families on an algebraic surface*, Amer. J. Math. 90 (1968), Theorem 2.4
  (p. 517): the Hilbert scheme `H_k` of a nonsingular surface is nonsingular of dimension `2k`.
* H. Nakajima, *Lectures on Hilbert schemes of points on surfaces*, AMS University Lecture
  Series 18 (1999), Proposition 5.8 (p. 67): the character of the tangent space of `H_k` at a
  fixed point. The weights below are Nakajima's, written in the conventions of the note (§1).

**Hypotheses.** `GermStaircase` (the staircase theorem, Theorem 6.1 of the note, stated in
`UnionGerm.lean`) and `YnClassEq n` (Proposition 3.1 of the note: `𝒦(Y_n) = 𝒦(𝒫)`,
`[Y_n] = [𝒫]`).

**Input.** `TangentSpaceKPoly` (stated in `GenTangentConeDefs.lean`, proved as
`tangentSpaceKPoly` in `TangentSpaceProof.lean`): the `K`-polynomial of the tangent space `V_T`
of the chart in the chart space `A_T`. Since `H_k` is smooth of dimension `2k` (Fogarty), the
tangent cone of the chart `U_λ` at `I_λ` (`chart_monomialBasis`, `chart_of_monomialBasis`) is
the linear space `V_λ`, cut out by linear forms. Its weights are the tangent weights
`(arm + 1) ε₁ - leg ε₂`, `-arm ε₁ + (leg + 1) ε₂` of the boxes (Nakajima, Proposition 5.8). So
`𝒦(V_T) · ∏_{V_T} (1 - e^v) = ∏_{A_T} (1 - e^v)`. `TangentSpaceKPoly` implies
`tangentSpaceNonzero` (`tangentSpaceNonzero_of_kPoly`). The general lemmas used here are in
`GenTangentConeDefs.lean` and `GenTangentCone.lean`.

**Results.**
* `stair_classTC_refined`: `[TC_T] = ε₁ ∏_{k=1}^{n-2} k ε₂ · [V_T] · [TC_0 Y_n]` in the grading
  with the total degree, with `𝕋` acting on `Y_n` through `stairHom n`.
* `stair_classTC` (Cor. 6.3 (iii), classes): restricted to `𝕋`,
  `[TC_T] = [V_T] · [𝒫] · ε₁ ∏_{k=1}^{n-2} k ε₂`, with `[𝒫] = classP n` specialized by `stairHom n`.
* `stair_kTC` (Cor. 6.3 (iii), `K`-polynomials): `𝒦(TC_T) = 𝒦(V_T) · 𝒦(𝒫) · (1 - u) ∏ (1 - v^k)`
  at `e^{ε₁} = u`, `e^{ε₂} = v`.
* `stair_jack`: `g_T = (-1)^N · α ∏_{k=1}^{n-2} (-k) · [𝒫]` at `ε₁ = α`, `ε₂ = -1`, from
  `stair_classTC` and the Jack equality `unionJack`.
* `staircaseMac_of_unionMac`: Conjecture 2 (`UnionMac`) at `T_n` gives the formula (E3)
  (`StaircaseMac`, `UnionGerm.lean`) for `n ≥ 3`, from `stair_kTC`. Also `onUnion_stair`:
  `I_{T_n} ∈ 𝔏`.
* `tangentSpaceNonzero_of_kPoly`: `TangentSpaceKPoly` implies `TangentSpaceNonzero`.

**Proof.** The isomorphism of the staircase theorem preserves `dim (ℂ[z]/(I + 𝔪^k))_γ`
(`UnionTCEquiv.lean`), and these numbers give the Hilbert function of the tangent cone
(`UnionTCFiltration.lean`). So the tangent cones of `𝔏 ∩ U` at `I_T` and of `Y_n × ℂ^{n-1}` at
`0` have the same Hilbert function, in the chart space `A_T` and in `V'_n ⊕ ℂ ⊕ ℂ^{n-1}`. The
tangent cone of `Y_n × ℂ^{n-1}` is `TC_0 Y_n × ℂ^{n-1}` (`UnionKPolyFree.lean`). With the
`K`-polynomial of `V_T` (`TangentSpaceKPoly`) and the weights of `V_T` (`UnionStairWeights.lean`),
this gives the refined identities. For the restriction to `𝕋`, the torus of rank `2n` acts on
`V'_n ⊕ ℂ` with positive weights for `n ≥ 3` (`UnionYnFacts.lean`), so `TC_0 Y_n` has the
`K`-polynomial of `Y_n` for that torus (`UnionKPolyRegrade.lean`), and its multidegree for the
grading with the total degree has the degree `n² + 1` of `[𝒫]` (`UnionKPolyAlg.lean`, from the
cited additivity and positivity of multidegrees in `GeoExternal.lean`).
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

noncomputable section

namespace StairTC

/-! ## Small lemmas -/

theorem cornerHom_deg {n : ℕ} (α β : Fin n → ℤ) (γ : Wt n) : cornerHom α β γ TBasis.deg = 0 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b k =>
    rcases b with i | j | _ <;>
      simp [cornerHom, wt2, Finsupp.linearCombination_single]

theorem stairHom_deg (n : ℕ) (γ : Wt n) : stairHom n γ TBasis.deg = 0 := cornerHom_deg _ _ γ

/-! ## The staircase germ -/

theorem stairHomY_homogeneous (n : ℕ) :
    IsHomogeneousIdeal (fun m => stairHom n (wY m)) (Yideal n) :=
  isHomogeneousIdeal_comp wY (stairHom n) (Yideal n) (Yideal_homogeneous n)

theorem YLideal_homogeneous (n : ℕ) : IsHomogeneousIdeal (wW n) (YLideal n (n - 1)) :=
  isHomogeneousIdeal_map_rename_inl _ (stairL n) (Yideal n) (stairHomY_homogeneous n)

/-- The ideal of `𝔏` in the chart at `I_{T_n}` is homogeneous, by the staircase theorem. -/
theorem unionIdeal_stair_homogeneous (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) :
    IsHomogeneousIdeal (wT (stair (n - 1)) (hook21 (n - 2)) (stair n))
      (unionIdeal (stair (n - 1)) (hook21 (n - 2)) (stair n)) := by
  obtain ⟨e, he⟩ := hG n (by omega)
  exact (exists_maps_of_equiv _ (wW n) (wT_ne_zero _ _ _) (wW_ne_zero n (by omega)) _ _
    (YLideal_homogeneous n) e he).1

theorem wYT_deg (n : ℕ) (m : YCoord n) : wYT n m TBasis.deg = 1 :=
  refineW_deg _ (fun m => stairHom_deg n _) m

theorem TCY_homogeneous_wYT (n : ℕ) :
    IsHomogeneousIdeal (wYT n) (tangentConeIdeal (Yideal n)) :=
  isHomogeneousIdeal_tangentConeIdeal TBasis.deg _ (fun m => stairHom_deg n _) _
    (stairHomY_homogeneous n)

/-- The tangent cones of `𝔏` at `I_{T_n}` and of `Y_n × ℂ^{n-1}` at `0`: with `M_A`, `M_W` the
refined weights of the chart space and of `V'_n ⊕ ℂ ⊕ ℂ^{n-1}`,
`∏_{M_W} (1 - e^v) 𝒦(TC_T) = ∏_{M_A} (1 - e^v) 𝒦(TC_0 Y_n)`. -/
theorem stair_altSum (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) :
    altSumM ((Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map (fun v => addDeg (wW n v)))
        (kTC (stair (n - 1)) (hook21 (n - 2)) (stair n)) =
      altSumM ((Finset.univ : Finset (TVar (stair (n - 1)) (hook21 (n - 2)) (stair n))).val.map
          (wT' (stair (n - 1)) (hook21 (n - 2)) (stair n)))
        (kPoly (wYT n) (tangentConeIdeal (Yideal n))) := by
  obtain ⟨e, he⟩ := hG n (by omega)
  have hH := hilb_tangentCone_eq_of_equiv _ (wW n) (wT_ne_zero _ _ _) (wW_ne_zero n (by omega))
    (wT_deg _ _ _) (wW_deg n) _ _ (YLideal_homogeneous n) e he
  have hW : refineW TBasis.deg (wW n) = Sum.elim (wYT n) (refineW TBasis.deg (stairL n)) := by
    funext v; rcases v with m | i <;> rfl
  have hKW : kPoly (refineW TBasis.deg (wW n)) (tangentConeIdeal (YLideal n (n - 1))) =
      kPoly (wYT n) (tangentConeIdeal (Yideal n)) := by
    rw [hW, YLideal, tangentConeIdeal_map_rename_inl]
    refine kPoly_map_rename_inl _ _ (isPositive_of_deg _ ?_) _ (TCY_homogeneous_wYT n)
    rintro (m | i)
    · exact wYT_deg n m
    · simp [refineW, stairL, wt2]
      split_ifs <;> simp
  rw [← hKW, kTC, kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM,
    ← altSumM_add, ← altSumM_add, add_comm]
  change altSumM _ (fun γ => (hilb (refineW TBasis.deg (wT _ _ _)) _ γ : ℤ)) = _
  rw [hH]
  rfl

/-! ## The torus of rank `2n` with the total degree -/

theorem someHom_none (n : ℕ) (ζ : Wt n) : someHom n ζ none = 0 :=
  Finsupp.mapDomain_notin_range _ _ (by simp)

/-- Forgetting the total degree sends `k` times the basis vector `b` of `Wt n` to `k b`. -/
theorem forgetHom_single_some (n : ℕ) (b : GBasis n) (k : ℤ) :
    forgetHom n (Finsupp.single (some b) k) = Finsupp.single b k := by
  simp [forgetHom, Finsupp.linearCombination_single]

/-- Forgetting the total degree sends every multiple of the total-degree coordinate to `0`. -/
theorem forgetHom_single_none (n : ℕ) (k : ℤ) : forgetHom n (Finsupp.single none k) = 0 := by
  simp [forgetHom, Finsupp.linearCombination_single]

theorem rhoHom_single_some (n : ℕ) (b : GBasis n) (k : ℤ) :
    rhoHom n (Finsupp.single (some b) k) = stairHom n (Finsupp.single b k) := by
  simp [rhoHom, Finsupp.linearCombination_single, ← map_zsmul]

theorem rhoHom_single_none (n : ℕ) (k : ℤ) :
    rhoHom n (Finsupp.single none k) = Finsupp.single TBasis.deg k := by
  simp [rhoHom, Finsupp.linearCombination_single]

/-- The inclusion `someHom n` sends `k` times the basis vector `b` of `Wt n` to `k` times the
coordinate `some b`. -/
theorem someHom_single (n : ℕ) (b : GBasis n) (k : ℤ) :
    someHom n (Finsupp.single b k) = Finsupp.single (some b) k := by
  simp [someHom]

theorem forgetHom_someHom (n : ℕ) (ζ : Wt n) : forgetHom n (someHom n ζ) = ζ := by
  induction ζ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b k => rw [someHom_single, forgetHom_single_some]

theorem rhoHom_someHom (n : ℕ) (ζ : Wt n) : rhoHom n (someHom n ζ) = stairHom n ζ := by
  induction ζ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b k => rw [someHom_single, rhoHom_single_some]

/-- `ρ x = stairHom (forget x) + (x none) · deg`. -/
theorem rhoHom_eq (n : ℕ) (x : Option (GBasis n) →₀ ℤ) :
    rhoHom n x = stairHom n (forgetHom n x) + x none • Finsupp.single TBasis.deg 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, Finsupp.add_apply, add_smul]; abel
  | single o k =>
    rcases o with _ | b
    · simp [rhoHom_single_none, forgetHom_single_none]
    · simp [rhoHom_single_some, forgetHom_single_some]

theorem rhoHom_wYR (n : ℕ) : (fun m => rhoHom n (wYR n m)) = wYT n := by
  funext m
  simp [wYR, wYT, refineW, rhoHom_someHom, rhoHom_single_none]

theorem forgetHom_wYR (n : ℕ) : (fun m => forgetHom n (wYR n m)) = wY := by
  funext m
  simp [wYR, refineW, forgetHom_someHom, forgetHom_single_none]

/-- For `n ≥ 3`, the weights `wYR n` of `V'_n ⊕ ℂ` for the torus of rank `2n` and the total
degree form a positive grading. -/
theorem wYR_positive (n : ℕ) (hn : 3 ≤ n) : IsPositiveGrading (wYR n) := by
  obtain ⟨χ, hχ⟩ := wY_positive n hn
  refine ⟨χ.comp (forgetHom n) + Finsupp.applyAddHom none, fun m => ?_⟩
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.applyAddHom_apply]
  have h1 := congrFun (forgetHom_wYR n) m
  rw [h1]
  simp [wYR, refineW, someHom_none]
  linarith [hχ m]

theorem wYT_positive (n : ℕ) : IsPositiveGrading (wYT n) := isPositive_of_deg _ (wYT_deg n)

/-- The tangent cone ideal of `Y_n` at `0` is homogeneous for the weights `wYR n` (the torus of
rank `2n` and the total degree). -/
theorem TCY_homogeneous_wYR (n : ℕ) :
    IsHomogeneousIdeal (wYR n) (tangentConeIdeal (Yideal n)) :=
  isHomogeneousIdeal_tangentConeIdeal none _ (fun m => someHom_none n _) _
    (isHomogeneousIdeal_comp wY (someHom n) (Yideal n) (Yideal_homogeneous n))

/-- The tangent cone ideal of `Y_n` at `0` is homogeneous for the weights `wY` of the torus of
rank `2n`. -/
theorem TCY_homogeneous_wY (n : ℕ) :
    IsHomogeneousIdeal (wY (n := n)) (tangentConeIdeal (Yideal n)) :=
  isHomogeneousIdeal_tangentConeIdeal_self wY (Yideal n) (Yideal_homogeneous n)

/-- `𝒦(TC_0 Y_n) = 𝒦(𝒫)` for the torus of rank `2n`. -/
theorem kPoly_TCY (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n) :
    kPoly wY (tangentConeIdeal (Yideal n)) = kPoly wP (Pideal n) := by
  rw [← hY.1]
  unfold kPoly
  rw [hilb_tangentConeIdeal wY (wY_positive n hn) (Yideal n) (Yideal_homogeneous n)]

/-- The `K`-polynomial of `TC_0 Y_n` for `𝕋` and the total degree is the image of the one for the
torus of rank `2n` and the total degree. -/
theorem kPoly_wYT (n : ℕ) (hn : 3 ≤ n) :
    kPoly (wYT n) (tangentConeIdeal (Yideal n)) =
      kPush (rhoHom n) (wYR n) (tangentConeIdeal (Yideal n)) := by
  rw [← kPoly_comp (wYR n) (rhoHom n) (wYR_positive n hn) (by rw [rhoHom_wYR]; exact wYT_positive n)
    _ (TCY_homogeneous_wYR n), rhoHom_wYR]

/-- For `n ≥ 3`, the `K`-polynomial of the tangent cone of `Y_n` at `0` for the torus of rank `2n`
is the image, under forgetting the total degree, of its `K`-polynomial for the torus of rank `2n`
and the total degree. -/
theorem kPoly_wY_push (n : ℕ) (hn : 3 ≤ n) :
    kPoly wY (tangentConeIdeal (Yideal n)) =
      kPush (forgetHom n) (wYR n) (tangentConeIdeal (Yideal n)) := by
  rw [← kPoly_comp (wYR n) (forgetHom n) (wYR_positive n hn)
    (by rw [forgetHom_wYR]; exact wY_positive n hn) _ (TCY_homogeneous_wYR n), forgetHom_wYR]

/-- For a positive grading, the elements of a homogeneous proper ideal vanish at the origin. -/
theorem constantCoeff_eq_zero_of_mem {σ G : Type*} [Fintype σ] [DecidableEq σ]
    (w : σ → G →₀ ℤ) (hw : IsPositiveGrading w) (I : Ideal (MvPolynomial σ ℂ))
    (hI : IsHomogeneousIdeal w I) (hne : I ≠ ⊤) (f : MvPolynomial σ ℂ) (hf : f ∈ I) :
    constantCoeff f = 0 := by
  classical
  obtain ⟨χ, hχ⟩ := hw
  have h0 : weightedHomogeneousComponent w 0 f = C (constantCoeff f) := by
    ext d
    rw [coeff_weightedHomogeneousComponent, coeff_C, constantCoeff_eq]
    by_cases hd : d = 0
    · subst hd; simp
    · rw [if_neg (Ne.symm hd), if_neg]
      intro hwd
      apply hd
      have hsum := chi_weight w χ d
      rw [hwd, map_zero] at hsum
      have hnn : ∀ m ∈ Finset.univ, 0 ≤ (d m : ℤ) * χ (w m) := fun m _ =>
        mul_nonneg (Nat.cast_nonneg _) (hχ m).le
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum.symm
      ext m
      have := hz m (Finset.mem_univ _)
      rcases mul_eq_zero.mp this with h | h
      · exact_mod_cast h
      · exact absurd h (hχ m).ne'
  by_contra hc
  apply hne
  rw [Ideal.eq_top_iff_one]
  have hmem := hI f hf 0
  rw [h0] at hmem
  have : (1 : MvPolynomial σ ℂ) = C (constantCoeff f)⁻¹ * C (constantCoeff f) := by
    rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  rw [this]
  exact I.mul_mem_left _ hmem

/-- The tangent cone ideal at the origin of an ideal whose elements vanish at the origin is
proper. -/
theorem tangentConeIdeal_ne_top {σ : Type*} (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ f ∈ I, constantCoeff f = 0) : tangentConeIdeal I ≠ ⊤ := by
  classical
  have hle : tangentConeIdeal I ≤ RingHom.ker (constantCoeff : MvPolynomial σ ℂ →+* ℂ) := by
    rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, lowForm, constantCoeff_eq, coeff_homogeneousComponent]
    split_ifs
    · rw [← constantCoeff_eq]; exact hI f hf
    · rfl
  intro htop
  rw [htop, top_le_iff] at hle
  have h1 : (1 : MvPolynomial σ ℂ) ∈ RingHom.ker (constantCoeff : MvPolynomial σ ℂ →+* ℂ) := by
    rw [hle]; trivial
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

/-- For `n ≥ 3`, the tangent cone ideal of `Y_n` at `0` is a proper ideal. -/
theorem TCY_ne_top (n : ℕ) (hn : 3 ≤ n) : tangentConeIdeal (Yideal n) ≠ ⊤ :=
  tangentConeIdeal_ne_top _ (constantCoeff_eq_zero_of_mem wY (wY_positive n hn) _
    (Yideal_homogeneous n) (Yideal_ne_top n))

/-- `linMap` through `rhoHom n`, restricted to `𝕋`, is `linMap` through `stairHom n` after
forgetting the total degree. -/
theorem projT_linMap_rhoHom (n : ℕ) (p : MvPolynomial (Option (GBasis n)) ℚ) :
    projT (linMap (rhoHom n) p) = projT (linMap (stairHom n) (linMap (forgetHom n) p)) := by
  have h : projT.comp (linMap (rhoHom n)) =
      projT.comp ((linMap (stairHom n)).comp (linMap (forgetHom n))) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | b)
    · simp [linMap, rhoHom_single_none, forgetHom_single_none, JackPoly.lin_single_one,
        Moments.lin_zero, projT]
    · simp [linMap, rhoHom_single_some, forgetHom_single_some, JackPoly.lin_single_one]
  exact congrArg (fun φ => φ p) h

/-- **The class of `TC_0 Y_n`.** Restricted to `𝕋`, the class of the tangent cone of `Y_n` at `0`
in the grading with the total degree is `[𝒫]` through `stairHom n`. -/
theorem projT_mdeg_TCY (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n) :
    projT (mdeg (wYT n) (tangentConeIdeal (Yideal n))) =
      projT (linMap (stairHom n) (classP n)) := by
  set c := n ^ 2 + 1 with hc
  obtain ⟨hP1, hP2⟩ := kMoment_P n (by omega)
  have hclassP : classP n = ((-1 : ℚ) ^ c / c.factorial) • kMoment wP (Pideal n) c :=
    mdeg_eq_of_moments _ _ _ hP1 hP2
  have hs : ((-1 : ℚ) ^ c / c.factorial) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast c.factorial_ne_zero)
  have hP0 : classP n ≠ 0 := by rw [hclassP]; exact smul_ne_zero hs hP2
  have hm : mdeg wY (tangentConeIdeal (Yideal n)) = classP n := by
    rw [mdeg_eq_mdegF, kPoly_TCY n hn hY]; rfl
  have hne := TCY_ne_top n hn
  have hD := codim_of_mdeg wY (wY_positive n hn) _ (TCY_homogeneous_wY n) hne c (hm ▸ hP0)
    (hm ▸ classP_isHomogeneous n (by omega))
  have hfin := kPoly_support_finite (wYR n) (wYR_positive n hn) _ (TCY_homogeneous_wYR n)
  rw [mdeg_eq_of_codim (wYT n) (wYT_positive n) _ (TCY_homogeneous_wYT n) hne c hD,
    kPoly_wYT n hn]
  have hpush := mom_push (rhoHom n) _ hfin c
  have hpush' := mom_push (forgetHom n) _ hfin c
  change mom (kPush (rhoHom n) (wYR n) _) c = _ at hpush
  change mom (kPush (forgetHom n) (wYR n) _) c = _ at hpush'
  rw [map_smul, hpush, projT_linMap_rhoHom, ← hpush', ← kPoly_wY_push n hn, kPoly_TCY n hn hY,
    hclassP, map_smul, map_smul]
  rfl

/-- **The `K`-polynomial of `TC_0 Y_n`.** At `e^{ε₁} = u`, `e^{ε₂} = v`, the `K`-polynomial of the
tangent cone of `Y_n` at `0` in the grading with the total degree is `𝒦(𝒫)` through `stairHom n`. -/
theorem kEval_TCY (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n) {F : Type*} [Field F] (u v : F) :
    kEval u v (kPoly (wYT n) (tangentConeIdeal (Yideal n))) =
      ∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : F) * u ^ (stairHom n γ TBasis.e1) *
        v ^ (stairHom n γ TBasis.e2) := by
  have hfin := kPoly_support_finite (wYR n) (wYR_positive n hn) _ (TCY_homogeneous_wYR n)
  rw [kPoly_wYT n hn, ← kPoly_TCY n hn hY, kPoly_wY_push n hn]
  unfold kEval kPush
  simp_rw [mul_assoc]
  rw [finsum_push (rhoHom n) _ hfin (fun δ => u ^ δ TBasis.e1 * v ^ δ TBasis.e2),
    finsum_push (forgetHom n) _ hfin
      (fun ζ => u ^ (stairHom n ζ TBasis.e1) * v ^ (stairHom n ζ TBasis.e2))]
  refine finsum_congr fun x => ?_
  rw [rhoHom_eq]
  simp

/-! ## Corollary 6.3 (iii) -/

/-- The refined weights of `V'_n ⊕ ℂ ⊕ ℂ^{n-1}`, of the chart space, and of the equations of the
Zariski tangent space. -/
theorem vtWts_stair_addDeg (n : ℕ) (hn : 3 ≤ n) :
    (vtWts (stair (n - 1)) (hook21 (n - 2)) (stair n)).map addDeg =
      (Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map (fun v => addDeg (wW n v)) +
        (stairEq n).map addDeg := by
  rw [vtWts_stair n hn, Multiset.map_add, Multiset.map_map]
  rfl

theorem stairEq_deg (n : ℕ) : ∀ γ ∈ stairEq n, γ TBasis.deg = 0 := by
  intro γ hγ
  rcases Multiset.mem_cons.mp hγ with rfl | h
  · simp [wt2]
  · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp h
    simp [wt2]

theorem kTC_stair_finite (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) :
    (Function.support (kTC (stair (n - 1)) (hook21 (n - 2)) (stair n))).Finite :=
  kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ (wT_deg _ _ _))) _
    (isHomogeneousIdeal_tangentConeIdeal _ _ (wT_deg _ _ _) _
      (unionIdeal_stair_homogeneous hG n hn))

theorem kTCY_finite (n : ℕ) : (Function.support (kPoly (wYT n) (tangentConeIdeal (Yideal n)))).Finite :=
  kPoly_support_finite _ (wYT_positive n) _ (TCY_homogeneous_wYT n)

theorem wW_addDeg_ne_zero (n : ℕ) :
    ∀ v ∈ (Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map (fun v => addDeg (wW n v)),
      v ≠ 0 := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
  exact addDeg_ne_zero _ (wW_deg n x)

theorem stairEq_addDeg_ne_zero (n : ℕ) : ∀ v ∈ (stairEq n).map addDeg, v ≠ 0 := by
  intro v hv
  obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hv
  exact addDeg_ne_zero _ (stairEq_deg n γ hγ)

/-- **Corollary 6.3 (iii)**, classes, in the grading by `𝕋` and the total degree:
`[TC_T] = ∏_{v ∈ stairEq n} (v + deg) · [V_T] · [TC_0 Y_n]`. -/
theorem stair_classTC_refined (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) :
    classTC (stair (n - 1)) (hook21 (n - 2)) (stair n) =
      (((stairEq n).map addDeg).map lin).prod * classTS (stair (n - 1)) (hook21 (n - 2)) (stair n) *
        mdeg (wYT n) (tangentConeIdeal (Yideal n)) := by
  have h1 := congrArg mdegF (stair_altSum hG n hn)
  have h2 := tangentSpaceKPoly (stair (n - 1)) (hook21 (n - 2)) (stair n)
  rw [vtWts_stair_addDeg n hn, altSumM_add] at h2
  have h2' := congrArg mdegF h2
  rw [mdegF_altSumM _ (wW_addDeg_ne_zero n) _ (kTC_stair_finite hG n hn),
    mdegF_altSumM _ (wT'_ne_zero _ _ _) _ (kTCY_finite n)] at h1
  rw [mdegF_altSumM _ (wW_addDeg_ne_zero n) _ (altSumM_support_finite _ _ (kTS_finite _ _ _)),
    mdegF_altSumM _ (stairEq_addDeg_ne_zero n) _ (kTS_finite _ _ _),
    mdegF_altSumM _ (wT'_ne_zero _ _ _) _ delta0_support_finite, mdegF_delta0, mul_one] at h2'
  have hW : (((Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map
      (fun v => addDeg (wW n v))).map lin).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨v, hv, h0⟩ := Multiset.mem_map.mp h
    exact Identification.lin_ne_zero (wW_addDeg_ne_zero n v hv) h0
  apply mul_left_cancel₀ hW
  change _ * mdegF (kTC _ _ _) = _
  rw [h1, ← h2', classTS, mdeg_eq_mdegF, mdeg_eq_mdegF]
  unfold kTS
  ring

theorem projT_lin (γ : TBasis →₀ ℤ) :
    projT (lin γ) = C (γ TBasis.e1 : ℚ) * X 0 + C (γ TBasis.e2 : ℚ) * X 1 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp [Moments.lin_zero]
  | add f g hf hg =>
    rw [JackPoly.lin_add, map_add, hf, hg, Finsupp.add_apply, Finsupp.add_apply]
    push_cast; simp only [C_add]; ring
  | single b k =>
    have : lin (Finsupp.single b k) = C (k : ℚ) * X b := by
      simp [lin, Finsupp.sum_single_index]
    rw [this]
    rcases b <;> simp [projT]

theorem projT_stairEq (n : ℕ) :
    projT (((stairEq n).map addDeg).map lin).prod =
      X 0 * ∏ k ∈ Finset.Icc 1 (n - 2), C (k : ℚ) * X 1 := by
  rw [stairEq, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
    Multiset.map_map, map_mul, map_multiset_prod, Multiset.map_map, Finset.prod_map_val]
  simp [projT_lin, addDeg, wt2]

theorem evalJack_stairEq (n : ℕ) :
    evalJack (((stairEq n).map addDeg).map lin).prod =
      jackAlpha * ∏ k ∈ Finset.Icc 1 (n - 2), (-(k : RatFunc ℚ)) := by
  rw [stairEq, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
    Multiset.map_map, map_mul, map_multiset_prod, Multiset.map_map, Finset.prod_map_val]
  simp [evalJack_lin, addDeg, wt2]

/-- `evalJack` is the restriction to `𝕋` followed by `ε₁ = α`, `ε₂ = -1`. -/
theorem evalJack_eq_projT (p : MvPolynomial TBasis ℚ) :
    evalJack p = aeval (fun i : Fin 2 => if i = 0 then jackAlpha else -1) (projT p) := by
  have h : evalJack = (aeval (fun i : Fin 2 => if i = 0 then jackAlpha else -1)).comp projT := by
    apply MvPolynomial.algHom_ext
    intro b
    rcases b <;> simp [evalJack, projT]
  exact congrArg (fun φ => φ p) h

/-- **Corollary 6.3 (iii)**, classes (`union_correspondence_note.tex`): for `n ≥ 3`, restricted
to `𝕋`,
`[TC_T] = [V_T] · [𝒫] · ε₁ ∏_{k=1}^{n-2} k ε₂` in the chart space, with `[𝒫] = classP n`
specialized by `stairHom n`. Hypotheses: the staircase theorem and Prop. 3.1. -/
theorem stair_classTC (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n) :
    projT (classTC (stair (n - 1)) (hook21 (n - 2)) (stair n)) =
      projT (classTS (stair (n - 1)) (hook21 (n - 2)) (stair n)) *
        projT (linMap (stairHom n) (classP n)) *
        (X 0 * ∏ k ∈ Finset.Icc 1 (n - 2), C (k : ℚ) * X 1) := by
  rw [stair_classTC_refined hG n hn, map_mul, map_mul, projT_stairEq, projT_mdeg_TCY n hn hY]
  ring

theorem kEval_stairEq {F : Type*} [Field F] (u v : F) (n : ℕ) :
    (((stairEq n).map addDeg).map fun γ => 1 - u ^ γ TBasis.e1 * v ^ γ TBasis.e2).prod =
      (1 - u) * ∏ k ∈ Finset.Icc 1 (n - 2), (1 - v ^ k) := by
  rw [stairEq, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
    Multiset.map_map, Finset.prod_map_val]
  simp [addDeg, wt2]

/-- **Corollary 6.3 (iii)**, `K`-polynomials (`union_correspondence_note.tex`): for `n ≥ 3` and
`u`, `v` nonzero elements of a field with `u^a v^b ≠ 1` whenever `(a, b) ≠ (0, 0)`, at
`e^{ε₁} = u`, `e^{ε₂} = v`, `𝒦(TC_T) = 𝒦(V_T) · 𝒦(𝒫) · (1 - u) ∏_{k=1}^{n-2} (1 - v^k)` in the
chart space, with `𝒦(𝒫)` specialized by `stairHom n`. The hypothesis on `u`, `v` holds for
`u = q`, `v = 1/t`. Hypotheses: the staircase theorem and Prop. 3.1. -/
theorem stair_kTC (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n)
    {F : Type*} [Field F] (u v : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → u ^ a * v ^ b ≠ 1) :
    kEval u v (kTC (stair (n - 1)) (hook21 (n - 2)) (stair n)) =
      kEval u v (kTS (stair (n - 1)) (hook21 (n - 2)) (stair n)) *
        (∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : F) * u ^ (stairHom n γ TBasis.e1) *
          v ^ (stairHom n γ TBasis.e2)) *
        ((1 - u) * ∏ k ∈ Finset.Icc 1 (n - 2), (1 - v ^ k)) := by
  have h1 := congrArg (kEval u v) (stair_altSum hG n hn)
  have h2 := tangentSpaceKPoly (stair (n - 1)) (hook21 (n - 2)) (stair n)
  rw [vtWts_stair_addDeg n hn, altSumM_add] at h2
  have h2' := congrArg (kEval u v) h2
  rw [kEval_altSumM u v hu hv _ _ (kTC_stair_finite hG n hn),
    kEval_altSumM u v hu hv _ _ (kTCY_finite n)] at h1
  rw [kEval_altSumM u v hu hv _ _ (altSumM_support_finite _ _ (kTS_finite _ _ _)),
    kEval_altSumM u v hu hv _ _ (kTS_finite _ _ _),
    kEval_altSumM u v hu hv _ _ delta0_support_finite, kEval_delta0, mul_one] at h2'
  have hW : (((Finset.univ : Finset (YCoord n ⊕ Fin (n - 1))).val.map
      (fun v => addDeg (wW n v))).map fun γ => 1 - u ^ γ TBasis.e1 * v ^ γ TBasis.e2).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨γ, hγ, h0⟩ := Multiset.mem_map.mp h
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hγ
    have hx := wW_ne_zero n (by omega) x
    have hd := wW_deg n x
    apply huv (wW n x TBasis.e1) (wW n x TBasis.e2)
    · by_contra hc
      push_neg at hc
      apply hx
      ext b
      rcases b
      · exact hc.1
      · exact hc.2
      · exact hd
    · have h0' : 1 - u ^ (wW n x TBasis.e1) * v ^ (wW n x TBasis.e2) = 0 := by
        simpa [addDeg] using h0
      exact (sub_eq_zero.mp h0').symm
  apply mul_left_cancel₀ hW
  rw [h1, ← h2', kEval_TCY n hn hY, kEval_stairEq]
  ring

/-! ## `TangentSpaceKPoly` implies `TangentSpaceNonzero` -/

/-- `a α - b ≠ 0` in `ℚ(α)` for integers `a`, `b`, not both `0`. -/
theorem intCast_mul_X_sub_ne_zero (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (a : RatFunc ℚ) * jackAlpha - (b : RatFunc ℚ) ≠ 0 := by
  have e : (a : RatFunc ℚ) * jackAlpha - (b : RatFunc ℚ) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) ((a : Polynomial ℚ) * Polynomial.X - (b : Polynomial ℚ)) := by
    simp [RatFunc.algebraMap_X, jackAlpha]
  rw [e]
  intro h0
  have h1 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  have c0 := congrArg (Polynomial.coeff · 0) h1
  have c1 := congrArg (Polynomial.coeff · 1) h1
  simp at c0 c1
  subst c0
  simp at c1
  omega

/-- For a nonzero weight `γ` of `𝕋` with total-degree coefficient `0`, the linear form of `γ`
refined by the total degree `1` is nonzero at `ε₁ = α`, `ε₂ = -1`. -/
theorem evalJack_lin_addDeg_ne_zero (γ : TBasis →₀ ℤ) (h0 : γ TBasis.deg = 0) (hne : γ ≠ 0) :
    evalJack (lin (addDeg γ)) ≠ 0 := by
  rw [evalJack_lin]
  simp only [addDeg, Finsupp.add_apply, Finsupp.single_apply]
  simp only [reduceCtorEq, if_false, add_zero]
  apply intCast_mul_X_sub_ne_zero
  by_contra hc
  push_neg at hc
  apply hne
  ext b
  rcases b
  · exact hc.1
  · exact hc.2
  · exact h0

/-- The `K`-polynomial of `V_T` (`TangentSpaceKPoly`) implies `[V_T] ≠ 0` at `ε₁ = α`, `ε₂ = -1`
(`TangentSpaceNonzero`). `tangentSpaceNonzero` (`TangentSpaceProof.lean`) is proved by the same
argument. -/
theorem tangentSpaceNonzero_of_kPoly (h : TangentSpaceKPoly) : TangentSpaceNonzero := by
  intro μ ν lam _
  have hVT : ∀ v ∈ (vtWts μ ν lam).map addDeg, v ≠ 0 := by
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hv
    exact addDeg_ne_zero _ (vtWts_mem μ ν lam γ hγ).1
  have h2 := congrArg mdegF (h μ ν lam)
  rw [mdegF_altSumM _ hVT _ (kTS_finite _ _ _),
    mdegF_altSumM _ (wT'_ne_zero _ _ _) _ delta0_support_finite, mdegF_delta0, mul_one] at h2
  have h3 := congrArg evalJack h2
  rw [map_mul] at h3
  intro h0
  change evalJack (mdegF (kTS μ ν lam)) = 0 at h0
  rw [h0, mul_zero, map_multiset_prod, Multiset.map_map, eq_comm] at h3
  refine Multiset.prod_ne_zero (fun hz => ?_) h3
  obtain ⟨v, hv, hv0⟩ := Multiset.mem_map.mp hz
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
  exact evalJack_lin_addDeg_ne_zero _ (wT_deg _ _ _ x) (wT_ne_zero _ _ _ x) hv0

/-! ## Sizes -/

theorem stair_size (n : ℕ) : (stair n).size = ∑ i ∈ Finset.range n, (n - i) := by
  unfold YoungDiagram.size stair
  simp only
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.card_filter]
  have : (Finset.range n).filter (fun j => i + j < n) = Finset.range (n - i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

/-- The partition `(2, 1^k)` has size `k + 2`. -/
theorem hook21_size (k : ℕ) : (hook21 k).size = k + 2 := by
  unfold YoungDiagram.size hook21
  simp only
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_range_succ']
  simp [Finset.sum_range_succ]

/-- `|δ_{m+1}| = |δ_m| + m + 1`. -/
theorem stair_size_succ (m : ℕ) : (stair (m + 1)).size = (stair m).size + (m + 1) := by
  rw [stair_size, stair_size, Finset.sum_range_succ']
  simp

theorem stair_size_eq (n : ℕ) (hn : 2 ≤ n) :
    (stair n).size = (stair (n - 1)).size + (hook21 (n - 2)).size := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [stair_size_succ, hook21_size, Nat.add_sub_cancel]
  congr 1
  omega

/-! ## Conjecture 2 at the staircase triples gives (E3) -/

/-- `I_{T_n} ∈ 𝔏`, by the staircase theorem. -/
theorem onUnion_stair (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) :
    OnUnion (stair (n - 1)) (hook21 (n - 2)) (stair n) := by
  obtain ⟨e, he⟩ := hG n (by omega)
  obtain ⟨-, Φ, -, -, -, hΦ0, -, hΦI, -⟩ := exists_maps_of_equiv _ (wW n) (wT_ne_zero _ _ _)
    (wW_ne_zero n (by omega)) _ _ (YLideal_homogeneous n) e he
  have hc : (constantCoeff : MvPolynomial (YCoord n ⊕ Fin (n - 1)) ℂ →+* ℂ).comp Φ.toRingHom =
      constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro v; simpa using hΦ0 v
  intro f hf
  have h1 := constantCoeff_map_rename_inl (β := Fin (n - 1)) (Yideal n)
    (constantCoeff_eq_zero_of_mem wY (wY_positive n hn) _ (Yideal_homogeneous n)
      (Yideal_ne_top n)) (Φ f) (hΦI f hf)
  rw [← RingHom.congr_fun hc f]
  exact h1

/-- **Conjecture 2 at `T_n` gives (E3)** for `n ≥ 3`: with the staircase theorem and Prop. 3.1,
`UnionMac` at the staircase triples is the formula `StaircaseMac` of `UnionGerm.lean`. -/
theorem staircaseMac_of_unionMac (hG : GermStaircase) (hY : ∀ n, 3 ≤ n → YnClassEq n)
    (hM : UnionMac) (Q : YoungDiagram → SymFun QQt) (hQ : IsMacdonaldP macQ macT Q) (n : ℕ)
    (hn : 3 ≤ n) :
    macPair macQ macT Q (stair (n - 1)) (hook21 (n - 2)) (stair n) =
      (-1) ^ (stair n).size * macMono macQ macT (stair (n - 1)) (hook21 (n - 2)) (stair n) *
        (∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : QQt) * macQ ^ (stairHom n γ .e1) *
          macT⁻¹ ^ (stairHom n γ .e2)) *
        (1 - macQ) * ∏ k ∈ Finset.Icc 1 (n - 2), (1 - macT⁻¹ ^ k) := by
  set φ := algebraMap (MvPolynomial (Fin 2) ℚ) QQt
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hq : macQ ≠ 0 := by
    rw [macQ, ne_eq, map_eq_zero_iff _ hinj]; exact X_ne_zero 0
  have ht : macT⁻¹ ≠ 0 := by
    rw [macT, ne_eq, inv_eq_zero, map_eq_zero_iff _ hinj]; exact X_ne_zero 1
  have hK := stair_kTC hG n hn (hY n hn) macQ macT⁻¹ hq ht macQ_zpow_mul_ne_one
  have hU := hM Q hQ _ _ _ (stair_size_eq n (by omega)) (onUnion_stair hG n hn)
  -- `𝒦(V_T) ≠ 0` at `u = q`, `v = 1/t`
  have hS : kEval macQ macT⁻¹ (kTS (stair (n - 1)) (hook21 (n - 2)) (stair n)) ≠ 0 := by
    have h2 := congrArg (kEval macQ macT⁻¹)
      (tangentSpaceKPoly (stair (n - 1)) (hook21 (n - 2)) (stair n))
    rw [kEval_altSumM _ _ hq ht _ _ (kTS_finite _ _ _),
      kEval_altSumM _ _ hq ht _ _ delta0_support_finite, kEval_delta0, mul_one] at h2
    intro h0
    rw [h0, mul_zero, eq_comm] at h2
    refine Multiset.prod_ne_zero (fun hz => ?_) h2
    obtain ⟨v, hv, hv0⟩ := Multiset.mem_map.mp hz
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
    apply macQ_zpow_mul_ne_one (wT _ _ _ x TBasis.e1) (wT _ _ _ x TBasis.e2)
    · by_contra hc
      push_neg at hc
      apply wT_ne_zero _ _ _ x
      ext b
      rcases b
      · exact hc.1
      · exact hc.2
      · exact wT_deg _ _ _ x
    · have h0' : 1 - macQ ^ (wT _ _ _ x TBasis.e1) * macT⁻¹ ^ (wT _ _ _ x TBasis.e2) = 0 := by
        simpa [wT'] using hv0
      exact (sub_eq_zero.mp h0').symm
  rw [hK] at hU
  apply mul_right_cancel₀ hS
  rw [hU]
  ring

/-! ## The Jack coefficient at the staircase triples -/

/-- **The Jack coefficient at the staircase triples**, from Corollary 6.3 (iii) of
`union_correspondence_note.tex` and the Jack equality: for `n ≥ 3`,
`g_{T_n} = (-1)^N · α ∏_{k=1}^{n-2} (-k) · [𝒫]` at `ε₁ = α`, `ε₂ = -1`, with `[𝒫] = classP n`
specialized by `stairHom n` and `N = n(n+1)/2`. Hypotheses: the staircase theorem and
Proposition 3.1. It uses `unionJack` and `tangentSpaceNonzero` (`TangentSpaceProof.lean`). Its
`sorry`s are those of `unionJack`:
`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds` and
`nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds`. -/
theorem stair_jack (hG : GermStaircase) (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n)
    (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P) :
    jackPair jackAlpha P (stair (n - 1)) (hook21 (n - 2)) (stair n) =
      (-1) ^ (stair n).size * evalJack (linMap (stairHom n) (classP n)) *
        (jackAlpha * ∏ k ∈ Finset.Icc 1 (n - 2), (-(k : RatFunc ℚ))) := by
  have hsize := stair_size_eq n (by omega)
  have hU := unionJack P hP _ _ _ hsize
  have hT := tangentSpaceNonzero _ _ _ hsize
  have hC : evalJack (classTC (stair (n - 1)) (hook21 (n - 2)) (stair n)) =
      evalJack (classTS (stair (n - 1)) (hook21 (n - 2)) (stair n)) *
        evalJack (linMap (stairHom n) (classP n)) *
        (jackAlpha * ∏ k ∈ Finset.Icc 1 (n - 2), (-(k : RatFunc ℚ))) := by
    rw [evalJack_eq_projT, stair_classTC hG n hn hY, ← evalJack_stairEq, map_mul, map_mul,
      evalJack_eq_projT (classTS _ _ _), evalJack_eq_projT (linMap _ _),
      evalJack_eq_projT (((stairEq n).map addDeg).map lin).prod, projT_stairEq]
  rw [hU] at hC
  have hsq : ((-1 : RatFunc ℚ) ^ (stair n).size) * (-1) ^ (stair n).size = 1 := by
    rw [← mul_pow]; norm_num
  have hg : (-1) ^ (stair n).size * jackPair jackAlpha P (stair (n - 1)) (hook21 (n - 2)) (stair n) =
      evalJack (linMap (stairHom n) (classP n)) *
        (jackAlpha * ∏ k ∈ Finset.Icc 1 (n - 2), (-(k : RatFunc ℚ))) := by
    apply mul_right_cancel₀ hT
    rw [hC]
    ring
  calc jackPair jackAlpha P (stair (n - 1)) (hook21 (n - 2)) (stair n)
      = (-1) ^ (stair n).size * ((-1) ^ (stair n).size *
          jackPair jackAlpha P (stair (n - 1)) (hook21 (n - 2)) (stair n)) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = _ := by rw [hg]; ring

end StairTC

end

end UnionCorr
