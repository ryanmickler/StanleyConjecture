import StanleyConj.WindowRows
import StanleyConj.WindowVertex
import StanleyConj.WindowDerivative
import StanleyConj.WindowAideal
import StanleyConj.WindowTools
import StanleyConj.GenTangentCone

/-!
# Removing empty rows: the corollaries of Theorem 1.3

Corollaries 1.4, 1.5 and 1.6 of `window_germ_note.tex`, derived from its Theorem 1.3
(`WindowGermTC`, a hypothesis here), in the form of `K`-polynomials and classes. They compare the
tangent cone `TC_T` of the union correspondence `𝔏` at `I_T` with the tangent cone of the variety
`𝒜_n` of `WindowDefs.lean` at `a_T`, and the cones before and after empty rows are removed. The
spaces `Vert` do not appear: the statements are about the cones in the chart spaces.

**Sources.**
* `stanley/hidden_structure_2/window_germ_note.tex` (ours, note of 8 December 2026). Numbers
  without a file name refer to it. Its status is in the module docstring of `WindowDefs.lean`.
* `stanley/hidden_structure_2/union_correspondence_note.tex` (ours, note of 6 and 7 December 2026,
  Appendix F of 9 December 2026): the same derivation for its Corollary 6.3 is in
  `UnionStaircaseTC.lean`.

The results:

* `window_altSum` (Cor. 1.4): with `M_A`, `M_T` the weights of `𝒜_n × ℂ^{2m+n}` and of
  `𝔏 × GL_n` in their chart spaces (with the total degree), for some weights `L` of `ℂ^{2m+n}`
  with no total-degree part, where `m = |μ|` and `n = |ν|`,
  `∏_{M_A} (1 - e^v) 𝒦(TC_T) = ∏_{M_T} (1 - e^v) 𝒦(TC_{a_T} 𝒜_n)`.
* `window_class` and `window_class_VT` (Cor. 1.4, Cor. 1.6 first formula): the same for classes,
  and given the `K`-polynomial of `V_T` (`TangentSpaceKPoly`, a hypothesis here, proved in
  `TangentSpaceProof.lean`).
* `window_rows_kA` (Cor. 1.5 (ii), (iv)): if `T'` is `T` with the empty rows `i, …, i + k - 1`
  removed, the cone of `𝒜_n` at `a_T` is the cone at `a_{T'}`, and its `K`-polynomial for `𝕋`
  through `φ_T` is the one for `𝕋 × ℂ^×` through `φ_{T'}` and `ρ`, restricted by `θ ↦ k ε₂`.
* `window_rows_class` (Cor. 1.6): one polynomial `P` in `ε₁, ε₂, θ` (and the total degree) gives
  the class of the cone for every `k` at `θ = k ε₂`. `window_rows_classTC` combines it with
  `window_class`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

namespace Window

open StairTC

/-! ## Small lemmas -/

/-- The weights `wA` of the coordinates near `a_T` have no total-degree part. -/
theorem wA_deg (μ ν lam : YoungDiagram) (v : ACoord μ ν lam) : wA μ ν lam v TBasis.deg = 0 := by
  rcases v with ⟨d, p, q⟩ | c
  · cases d <;> simp [wA, dirWt, cellWt]
  · exact chartWt_deg ν c

/-- The weights `glWt` of the coordinates of `GL_n` near `1` have no total-degree part. -/
theorem glWt_deg (μ lam : YoungDiagram) (p : Skew μ lam × Skew μ lam) :
    glWt μ lam p TBasis.deg = 0 := by
  simp [glWt, cellWt]

/-- If the weights `w` have no total-degree part, then every refined weight
`w m + e_deg` (`refineW`) is nonzero. -/
theorem refineW_ne_zero {σ : Type*} (w : σ → TBasis →₀ ℤ) (h : ∀ m, w m TBasis.deg = 0)
    (m : σ) : refineW TBasis.deg w m ≠ 0 := by
  intro h0
  have := congrArg (fun x => x TBasis.deg) h0
  simp [refineW, h m] at this

theorem specTh_embT (a x : TBasis →₀ ℤ) : specTh a (embT x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single b k => simp [specTh, embT, Finsupp.linearCombination_single]

theorem specTh_theta (a : TBasis →₀ ℤ) : specTh a thetaVec = a := by
  simp [specTh, thetaVec, Finsupp.linearCombination_single]

theorem specTh_some (a : TBasis →₀ ℤ) (b : TBasis) :
    specTh a (Finsupp.single (some b) 1) = Finsupp.single b 1 := by
  simp [specTh, Finsupp.linearCombination_single]

theorem embT_apply_some (x : TBasis →₀ ℤ) (b : TBasis) : embT x (some b) = x b := by
  simp [embT, Finsupp.mapDomain_apply (Option.some_injective _)]

theorem embT_apply_none (x : TBasis →₀ ℤ) : embT x none = 0 := by
  simp [embT, Finsupp.mapDomain_notin_range]

theorem wAg_deg (μ ν lam : YoungDiagram) (g : Skew μ lam → ℤ) (v : ACoord μ ν lam) :
    wAg μ ν lam g v (some TBasis.deg) = 0 := by
  rcases v with ⟨d, p, q⟩ | c
  · simp only [wAg, Finsupp.add_apply, Finsupp.smul_apply, embT_apply_some, thetaVec,
      Finsupp.single_apply, reduceCtorEq, if_false, smul_zero, add_zero]
    cases d <;> simp [dirWt, cellWt]
  · simp only [wAg, embT_apply_some]
    exact chartWt_deg ν c

theorem wAg_positive (μ ν lam : YoungDiagram) (g : Skew μ lam → ℤ) :
    IsPositiveGrading (refineW (some TBasis.deg) (wAg μ ν lam g)) :=
  ⟨Finsupp.applyAddHom (some TBasis.deg), fun m => by simp [refineW, wAg_deg]⟩

/-- `𝒜_n` near `a_T` is homogeneous for `𝕋` through `φ_T`. -/
theorem Aideal_homogeneous_wA (μ ν lam : YoungDiagram) :
    IsHomogeneousIdeal (wA μ ν lam) (Aideal μ ν lam) := by
  have h := isHomogeneousIdeal_comp (wAg μ ν lam 0) (specTh 0) (Aideal μ ν lam)
    (aidealHomogeneous μ ν lam 0 (fun _ _ _ _ => rfl))
  have hw : (fun m => specTh 0 (wAg μ ν lam 0 m)) = wA μ ν lam := by
    funext v
    rcases v with ⟨d, p, q⟩ | c
    · simp [wAg, specTh_embT, wA]
    · simp [wAg, specTh_embT, wA]
  rwa [hw] at h

/-- The tangent cone of `𝒜_n` at `a_T` is homogeneous for `𝕋` through `φ_T` and the total
degree (the weights `wA` refined by the total degree). -/
theorem TCA_homogeneous (μ ν lam : YoungDiagram) :
    IsHomogeneousIdeal (refineW TBasis.deg (wA μ ν lam)) (tangentConeIdeal (Aideal μ ν lam)) :=
  isHomogeneousIdeal_tangentConeIdeal _ _ (wA_deg μ ν lam) _ (Aideal_homogeneous_wA μ ν lam)

theorem kA_finite (μ ν lam : YoungDiagram) : (Function.support (kA μ ν lam)).Finite :=
  kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ (wA_deg μ ν lam))) _
    (TCA_homogeneous μ ν lam)

/-! ## Corollary 1.4 -/

/-- From Theorem 1.3: there are weights `L` of `ℂ^{2m+n}` (`m = |μ|`, `n = |ν|`) with no
total-degree part such that the tangent cone of `𝔏` at `I_T` is homogeneous for `𝕋` and the total
degree, and the Hilbert functions of `TC_T × gl_n` and of `TC_{a_T} 𝒜_n × ℂ^{2m+n}` agree. -/
theorem window_core (hW : WindowGermTC) (μ ν lam : YoungDiagram) (hle : μ ≤ lam)
    (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) ∧
      hilb (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)))
          (tangentConeIdeal ((unionIdeal μ ν lam).map (rename Sum.inl))) =
        hilb (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))
          (tangentConeIdeal ((Aideal μ ν lam).map (rename Sum.inl))) := by
  obtain ⟨L, e, hL, he⟩ := hW μ ν lam hle hs
  have hσ0 : ∀ v, Sum.elim (wT μ ν lam) (glWt μ lam) v TBasis.deg = 0 := by
    rintro (v | p)
    · exact wT_deg _ _ _ v
    · exact glWt_deg μ lam p
  have hτ0 : ∀ v, Sum.elim (wA μ ν lam) L v TBasis.deg = 0 := by
    rintro (v | j)
    · exact wA_deg μ ν lam v
    · exact hL j
  have hτ : refineW TBasis.deg (Sum.elim (wA μ ν lam) L) =
      Sum.elim (refineW TBasis.deg (wA μ ν lam)) (refineW TBasis.deg L) := by
    funext v; rcases v with v | j <;> rfl
  have hJ : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))
      (tangentConeIdeal ((Aideal μ ν lam).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hτ]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ (TCA_homogeneous μ ν lam)
  have hI := (exists_maps_of_equiv _ _ (refineW_ne_zero _ hσ0) (refineW_ne_zero _ hτ0) _ _ hJ e
    he).1
  refine ⟨L, hL, ?_, hilb_eq_of_isEquivariant _ _ (refineW_ne_zero _ hσ0)
    (refineW_ne_zero _ hτ0) _ _ hJ e he⟩
  rw [tangentConeIdeal_map_rename_inl] at hI
  have h2 := KPolyFinite.isHomogeneousIdeal_comap_rename Sum.inl _ _ hI
  rw [comap_map_rename_inl] at h2
  exact h2

/-- The grading of the chart space of `𝔏 × GL_n` by `𝕋` and the total degree (weights `wT'`
and `glWt` refined by the total degree) is positive. -/
theorem wT'_glWt_positive (μ ν lam : YoungDiagram) :
    IsPositiveGrading (Sum.elim (wT' μ ν lam) (refineW TBasis.deg (glWt μ lam))) :=
  isPositive_of_deg _ (by
    rintro (v | p)
    · simp [wT', wT_deg]
    · simp [refineW, glWt_deg])

/-- **Corollary 1.4** (`K`-polynomials). Assume `WindowGermTC`, `μ ≤ λ` and `|λ| = |μ| + |ν|`.
For some weights `L` of `ℂ^{2m+n}` (`m = |μ|`, `n = |ν|`) with no total-degree part, with the
weights `M_A` of `𝒜_n × ℂ^{2m+n}` and `M_T` of `𝔏 × GL_n` in their chart spaces,
`∏_{M_A} (1 - e^v) 𝒦(TC_T) = ∏_{M_T} (1 - e^v) 𝒦(TC_{a_T} 𝒜_n)`. -/
theorem window_altSum (hW : WindowGermTC) (μ ν lam : YoungDiagram) (hle : μ ≤ lam)
    (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      altSumM ((Finset.univ : Finset (ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size))).val.map
          (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))) (kTC μ ν lam) =
        altSumM ((Finset.univ : Finset (TVar μ ν lam ⊕ (Skew μ lam × Skew μ lam))).val.map
          (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)))) (kA μ ν lam) := by
  obtain ⟨L, hL, hU, hH⟩ := window_core hW μ ν lam hle hs
  refine ⟨L, hL, ?_⟩
  have hσ : refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)) =
      Sum.elim (wT' μ ν lam) (refineW TBasis.deg (glWt μ lam)) := by
    funext v; rcases v with v | p <;> rfl
  have hτ : refineW TBasis.deg (Sum.elim (wA μ ν lam) L) =
      Sum.elim (refineW TBasis.deg (wA μ ν lam)) (refineW TBasis.deg L) := by
    funext v; rcases v with v | j <;> rfl
  have hT : kTC μ ν lam = kPoly (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)))
      (tangentConeIdeal ((unionIdeal μ ν lam).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hσ,
      kPoly_map_rename_inl _ _ (wT'_glWt_positive μ ν lam) _ hU]
    rfl
  have hA : kA μ ν lam = kPoly (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))
      (tangentConeIdeal ((Aideal μ ν lam).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hτ, kPoly_map_rename_inl _ _ (isPositive_of_deg _ (by
      rintro (v | j)
      · exact refineW_deg _ (wA_deg μ ν lam) v
      · exact refineW_deg _ hL j)) _ (TCA_homogeneous μ ν lam)]
    rfl
  rw [hT, hA, kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM,
    ← altSumM_add, ← altSumM_add, add_comm, hH]

/-- If the tangent cone of `𝔏` at `I_T` is homogeneous for the weights `wT'`, then its
`K`-polynomial `𝒦(TC_T)` has finite support. -/
theorem kTC_finite_of_homogeneous (μ ν lam : YoungDiagram)
    (hU : IsHomogeneousIdeal (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam))) :
    (Function.support (kTC μ ν lam)).Finite :=
  kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ (wT_deg _ _ _))) _ hU

/-- If the weights `w` have no total-degree part, then every weight in the multiset of the
refined weights `refineW TBasis.deg w m`, over all `m`, is nonzero. -/
theorem multiset_refine_ne_zero {σ : Type*} [Fintype σ] (w : σ → TBasis →₀ ℤ)
    (h : ∀ m, w m TBasis.deg = 0) :
    ∀ v ∈ (Finset.univ : Finset σ).val.map (refineW TBasis.deg w), v ≠ 0 := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
  exact refineW_ne_zero w h x

theorem prod_lin_ne_zero (M : Multiset (TBasis →₀ ℤ)) (hM : ∀ v ∈ M, v ≠ 0) :
    (M.map lin).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨v, hv, h0⟩ := Multiset.mem_map.mp h
  exact Identification.lin_ne_zero (hM v hv) h0

/-- **Corollary 1.4** (classes). Assume `WindowGermTC`, `μ ≤ λ` and `|λ| = |μ| + |ν|`. For some
weights `L` of `ℂ^{2m+n}` with no total-degree part,
`∏_{M_A} v · [TC_T] = ∏_{M_T} v · [TC_{a_T} 𝒜_n]` in the grading by `𝕋` and the total degree,
`𝕋` acting on `𝒜_n` through `φ_T`. -/
theorem window_class (hW : WindowGermTC) (μ ν lam : YoungDiagram) (hle : μ ≤ lam)
    (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      (((Finset.univ : Finset (ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size))).val.map
          (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))).map lin).prod * classTC μ ν lam =
        (((Finset.univ : Finset (TVar μ ν lam ⊕ (Skew μ lam × Skew μ lam))).val.map
          (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)))).map lin).prod *
          mdeg (refineW TBasis.deg (wA μ ν lam)) (tangentConeIdeal (Aideal μ ν lam)) := by
  obtain ⟨-, -, hU, -⟩ := window_core hW μ ν lam hle hs
  obtain ⟨L, hL, h⟩ := window_altSum hW μ ν lam hle hs
  refine ⟨L, hL, ?_⟩
  have hτ0 : ∀ v, Sum.elim (wA μ ν lam) L v TBasis.deg = 0 := by
    rintro (v | j)
    · exact wA_deg μ ν lam v
    · exact hL j
  have hσ0 : ∀ v, Sum.elim (wT μ ν lam) (glWt μ lam) v TBasis.deg = 0 := by
    rintro (v | p)
    · exact wT_deg _ _ _ v
    · exact glWt_deg μ lam p
  have e1 := congrArg mdegF h
  rw [mdegF_altSumM _ (multiset_refine_ne_zero _ hτ0) _ (kTC_finite_of_homogeneous μ ν lam hU),
    mdegF_altSumM _ (multiset_refine_ne_zero _ hσ0) _ (kA_finite μ ν lam)] at e1
  exact e1

/-! ## Corollaries 1.5 and 1.6: empty rows -/

/-- After removing at least one empty row, the one-parameter group `ρ` (`s` on the boxes in the
rows `≥ i`, `1` on the others) commutes with `X_{T'}` and `Y_{T'}`. -/
theorem isZChar_of_rows (μ lam : YoungDiagram) (i k : ℕ) (h : EmptyRows μ lam i k) (hk : 1 ≤ k) :
    IsZChar (removeRows μ i k) (removeRows lam i k) (fun b => lowerI i b.1) := by
  obtain ⟨-, -, -, -, -, hside⟩ := rowsMatch μ lam i k h
  exact fun d p q hpq => hside hk d p q hpq

theorem specTh_refine (a : TBasis →₀ ℤ) (x : TBasis →₀ ℤ) (c : ℤ) :
    specTh a (embT x + c • thetaVec + Finsupp.single (some TBasis.deg) 1) =
      x + c • a + Finsupp.single TBasis.deg 1 := by
  rw [map_add, map_add, map_zsmul, specTh_embT, specTh_theta, specTh_some]

theorem wt2_zero_deg (k : ℤ) : wt2 0 k TBasis.deg = 0 := by simp [wt2]

/-- **Corollary 1.5 (ii), (iv)** (`K`-polynomials). Let `T'` be `T` with the empty rows
`i, …, i + k - 1` removed, and `ρ` the one-parameter group of the diagonal matrices with `s` at
the boxes of `T'` in the rows `≥ i` (`IsZChar`). The cone of `𝒜_n` at `a_T` is the cone at
`a_{T'}`, and its `K`-polynomial for `𝕋` through `φ_T` is the one for `𝕋 × ℂ^×` through `φ_{T'}`
and `ρ`, restricted by `θ ↦ k ε₂`. -/
theorem window_rows_kA (μ' ν lam' : YoungDiagram) (i : ℕ)
    (hz : IsZChar μ' lam' (fun b => lowerI i b.1)) (μ lam : YoungDiagram) (k : ℕ)
    (h : EmptyRows μ lam i k) (hμ : removeRows μ i k = μ') (hl : removeRows lam i k = lam') :
    kA μ ν lam = kPush (specTh (wt2 0 k))
      (refineW (some TBasis.deg) (wAg μ' ν lam' (fun b => lowerI i b.1)))
      (tangentConeIdeal (Aideal μ' ν lam')) := by
  subst hμ hl
  obtain ⟨e, -, hmat, hcell, hlow, -⟩ := rowsMatch μ lam i k h
  set eA := acoordEquiv (ν := ν) e with heA
  set W := fun y => specTh (wt2 0 k) (refineW (some TBasis.deg)
    (wAg (removeRows μ i k) ν (removeRows lam i k) (fun b => lowerI i b.1)) y) with hWdef
  have hw : refineW TBasis.deg (wA μ ν lam) = fun x => W (eA x) := by
    funext x
    rcases x with ⟨d, p, q⟩ | c
    · simp only [hWdef, heA, acoordEquiv, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
        Prod.map, Equiv.refl_apply, refineW, wAg, wA, Sum.elim_inl]
      rw [specTh_refine, hcell p, hcell q, hlow p, hlow q, sub_smul]
      abel
    · simp only [hWdef, heA, acoordEquiv, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        refineW, wAg, wA, Sum.elim_inr]
      rw [show embT (chartWt ν c) = embT (chartWt ν c) + (0 : ℤ) • thetaVec by simp, specTh_refine]
      simp
  have hA := aidealReindex μ ν lam _ _ e hmat
  have hhom : IsHomogeneousIdeal (refineW (some TBasis.deg)
      (wAg (removeRows μ i k) ν (removeRows lam i k) (fun b => lowerI i b.1)))
      (tangentConeIdeal (Aideal (removeRows μ i k) ν (removeRows lam i k))) :=
    isHomogeneousIdeal_tangentConeIdeal _ _ (wAg_deg _ ν _ _) _
      (aidealHomogeneous _ ν _ _ hz)
  have hpos : IsPositiveGrading W := isPositive_of_deg _ (by
    intro y
    rcases y with ⟨d, p, q⟩ | c
    · simp only [hWdef, refineW, wAg]
      rw [specTh_refine]
      simp [wt2_zero_deg]
      cases d <;> simp [dirWt, cellWt]
    · simp only [hWdef, refineW, wAg]
      rw [show embT (chartWt ν c) = embT (chartWt ν c) + (0 : ℤ) • thetaVec by simp, specTh_refine]
      simp [chartWt_deg])
  unfold kA
  rw [hA, tangentConeIdeal_comap_renameEquiv, hw, kPoly_comap_renameEquiv]
  exact kPoly_comp _ _ (wAg_positive _ ν _ _) hpos _ hhom

/-- The `K`-polynomial of the unit ideal is zero, for every grading. -/
theorem kPoly_top {σ G : Type*} [Fintype σ] [DecidableEq σ] (w : σ → G →₀ ℤ) :
    kPoly w (⊤ : Ideal (MvPolynomial σ ℂ)) = 0 := by
  funext γ
  unfold kPoly
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [KTheory.hilb_eq_zero_of_le w ⊤ _ (fun p _ => Submodule.mem_top), Nat.cast_zero, mul_zero]

/-- **Corollary 1.6** (the class). With `P` the class of the cone of `𝒜_n` at `a_{T'}` for
`𝕋 × ℂ^×` acting through `φ_{T'}` and `ρ` (with the total degree), the class of the cone at `a_T`
for `𝕋` through `φ_T` is `P` at `θ = k ε₂`, for every `T` obtained from `T'` by inserting `k` empty
rows at row `i`. -/
theorem window_rows_class (μ' ν lam' : YoungDiagram) (i : ℕ)
    (hz : IsZChar μ' lam' (fun b => lowerI i b.1)) (μ lam : YoungDiagram) (k : ℕ)
    (h : EmptyRows μ lam i k) (hμ : removeRows μ i k = μ') (hl : removeRows lam i k = lam') :
    mdeg (refineW TBasis.deg (wA μ ν lam)) (tangentConeIdeal (Aideal μ ν lam)) =
      linMap (specTh (wt2 0 k)) (mdeg (refineW (some TBasis.deg)
        (wAg μ' ν lam' (fun b => lowerI i b.1))) (tangentConeIdeal (Aideal μ' ν lam'))) := by
  set W := refineW (some TBasis.deg) (wAg μ' ν lam' (fun b => lowerI i b.1))
  set I' := tangentConeIdeal (Aideal μ' ν lam')
  set ρ := specTh (wt2 0 k)
  have hhom : IsHomogeneousIdeal W I' :=
    isHomogeneousIdeal_tangentConeIdeal _ _ (wAg_deg _ ν _ _) _ (aidealHomogeneous _ ν _ _ hz)
  have hfin := kPoly_support_finite W (wAg_positive _ ν _ _) I' hhom
  have hkA := window_rows_kA μ' ν lam' i hz μ lam k h hμ hl
  have hpush : ∀ c, mom (kA μ ν lam) c = linMap ρ (mom (kPoly W I') c) := by
    intro c
    rw [hkA]
    exact mom_push ρ _ hfin c
  have hpos : IsPositiveGrading (fun m => ρ (W m)) := by
    have h1 := kPoly_comp W ρ (wAg_positive _ ν _ _) ?_ I' hhom
    · exact isPositive_of_deg _ (fun m => by
        rcases m with ⟨d, p, q⟩ | c
        · simp only [W, ρ, refineW, wAg]
          rw [specTh_refine]
          simp [wt2_zero_deg]
          cases d <;> simp [dirWt, cellWt]
        · simp only [W, ρ, refineW, wAg]
          rw [show embT (chartWt ν c) = embT (chartWt ν c) + (0 : ℤ) • thetaVec by simp,
            specTh_refine]
          simp [chartWt_deg])
    · exact isPositive_of_deg _ (fun m => by
        rcases m with ⟨d, p, q⟩ | c
        · simp only [W, ρ, refineW, wAg]
          rw [specTh_refine]
          simp [wt2_zero_deg]
          cases d <;> simp [dirWt, cellWt]
        · simp only [W, ρ, refineW, wAg]
          rw [show embT (chartWt ν c) = embT (chartWt ν c) + (0 : ℤ) • thetaVec by simp,
            specTh_refine]
          simp [chartWt_deg])
  have hkA' : kA μ ν lam = kPoly (fun m => ρ (W m)) I' := by
    rw [hkA, kPoly_comp W ρ (wAg_positive _ ν _ _) hpos I' hhom]
  change mdegF (kA μ ν lam) = linMap ρ (mdegF (kPoly W I'))
  by_cases hK : ∃ c, mom (kPoly W I') c ≠ 0
  · classical
    set c := Nat.find hK with hc
    have hlt : ∀ j < c, mom (kPoly W I') j = 0 := fun j hj => not_not.mp (Nat.find_min hK hj)
    have hc0 : mom (kPoly W I') c ≠ 0 := Nat.find_spec hK
    have hmd : mdeg W I' = ((-1 : ℚ) ^ c / c.factorial) • mom (kPoly W I') c :=
      mdeg_eq_of_moments W I' c hlt hc0
    have hs : ((-1 : ℚ) ^ c / c.factorial) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast c.factorial_ne_zero)
    have hne : I' ≠ ⊤ := by
      intro htop
      apply hc0
      rw [htop, kPoly_top]
      simp [mom]
    have hD := codim_of_mdeg W (wAg_positive _ ν _ _) I' hhom hne c
      (by rw [hmd]; exact smul_ne_zero hs hc0)
      (by rw [hmd, smul_eq_C_mul]; exact (mom_isHomogeneous _ _).C_mul _)
    have h2 := mdeg_eq_of_codim (fun m => ρ (W m)) hpos I'
      (isHomogeneousIdeal_comp W ρ I' hhom) hne c hD
    rw [hkA', ← mdeg_eq_mdegF, h2, ← hkA', hpush, ← mdeg_eq_mdegF W I', hmd, map_smul]
  · push_neg at hK
    have h0 : mdegF (kPoly W I') = 0 := by
      unfold mdegF
      rw [dif_neg (by push_neg; exact hK)]
    have h1 : mdegF (kA μ ν lam) = 0 := by
      unfold mdegF
      rw [dif_neg (by push_neg; intro c; rw [hpush, hK, map_zero])]
    rw [h0, h1, map_zero]

/-- **Corollary 1.6 for `TC_T`**: assume `WindowGermTC` and `|λ| = |μ| + |ν|`, let `T` be obtained
from `T'` by inserting `k` empty rows at row `i`, and let `ρ` (`s` on the boxes of `T'` in the
rows `≥ i`) commute with `X_{T'}` and `Y_{T'}` (`IsZChar`). For some weights `L` of `ℂ^{2m+n}` with
no total-degree part, `∏_{M_A} v · [TC_T] = ∏_{M_T} v · P(θ = k ε₂)`, where `M_A`, `M_T` are the
weights of Corollary 1.4 and `P` is the class of the cone of `𝒜_n` at `a_{T'}` of
`window_rows_class`. -/
theorem window_rows_classTC (hW : WindowGermTC) (μ' ν lam' : YoungDiagram) (i : ℕ)
    (hz : IsZChar μ' lam' (fun b => lowerI i b.1)) (μ lam : YoungDiagram) (k : ℕ)
    (h : EmptyRows μ lam i k) (hμ : removeRows μ i k = μ') (hl : removeRows lam i k = lam')
    (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      (((Finset.univ : Finset (ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size))).val.map
          (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))).map lin).prod * classTC μ ν lam =
        (((Finset.univ : Finset (TVar μ ν lam ⊕ (Skew μ lam × Skew μ lam))).val.map
          (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam)))).map lin).prod *
          linMap (specTh (wt2 0 k)) (mdeg (refineW (some TBasis.deg)
            (wAg μ' ν lam' (fun b => lowerI i b.1))) (tangentConeIdeal (Aideal μ' ν lam'))) := by
  obtain ⟨L, hL, hc⟩ := window_class hW μ ν lam h.le hs
  exact ⟨L, hL, by rw [hc, window_rows_class μ' ν lam' i hz μ lam k h hμ hl]⟩

/-- **Corollary 1.4 with `V_T`** (Cor. 1.6, first formula, in the chart spaces): given the
`K`-polynomial of `V_T` (`TangentSpaceKPoly`, a hypothesis here, proved as `tangentSpaceKPoly`
in `TangentSpaceProof.lean`), `WindowGermTC`, `μ ≤ λ` and `|λ| = |μ| + |ν|`: for some weights `L`
of `ℂ^{2m+n}` with no total-degree part,
`∏_{M_A} v · [TC_T] = ∏_{V_T} v · [V_T] · ∏_{gl_n} v · [TC_{a_T} 𝒜_n]`. -/
theorem window_class_VT (hTS : TangentSpaceKPoly) (hW : WindowGermTC) (μ ν lam : YoungDiagram)
    (hle : μ ≤ lam)
    (hs : lam.size = μ.size + ν.size) :
    ∃ L : Fin (2 * μ.size + ν.size) → TBasis →₀ ℤ, (∀ j, L j TBasis.deg = 0) ∧
      (((Finset.univ : Finset (ACoord μ ν lam ⊕ Fin (2 * μ.size + ν.size))).val.map
          (refineW TBasis.deg (Sum.elim (wA μ ν lam) L))).map lin).prod * classTC μ ν lam =
        (((vtWts μ ν lam).map addDeg).map lin).prod * classTS μ ν lam *
          (((Finset.univ : Finset (Skew μ lam × Skew μ lam)).val.map
            (refineW TBasis.deg (glWt μ lam))).map lin).prod *
          mdeg (refineW TBasis.deg (wA μ ν lam)) (tangentConeIdeal (Aideal μ ν lam)) := by
  obtain ⟨L, hL, h⟩ := window_class hW μ ν lam hle hs
  refine ⟨L, hL, ?_⟩
  rw [h]
  have hsplit : (Finset.univ : Finset (TVar μ ν lam ⊕ (Skew μ lam × Skew μ lam))).val.map
      (refineW TBasis.deg (Sum.elim (wT μ ν lam) (glWt μ lam))) =
      (Finset.univ : Finset (TVar μ ν lam)).val.map (wT' μ ν lam) +
        (Finset.univ : Finset (Skew μ lam × Skew μ lam)).val.map (refineW TBasis.deg (glWt μ lam)) := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
      Multiset.map_map, Multiset.map_map]
    rfl
  have hVT : ∀ v ∈ (vtWts μ ν lam).map addDeg, v ≠ 0 := by
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hv
    exact addDeg_ne_zero _ (vtWts_mem μ ν lam γ hγ).1
  have hV := congrArg mdegF (hTS μ ν lam)
  rw [mdegF_altSumM _ hVT _ (kTS_finite _ _ _),
    mdegF_altSumM _ (wT'_ne_zero _ _ _) _ delta0_support_finite, mdegF_delta0, mul_one] at hV
  rw [hsplit, Multiset.map_add, Multiset.prod_add, ← hV]
  change _ = _ * mdegF (kTS μ ν lam) * _ * _
  ring

end Window

end

end UnionCorr
