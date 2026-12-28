import StanleyConj.GenKTTNormalization
import StanleyConj.GenKTTProductIso
import StanleyConj.SmoothHornInduction
import StanleyConj.SmoothHornSupport

/-!
# Support and smooth cones under row splittings of the union correspondence

We prove Proposition 1.3 (i), last sentence, and Statement 1.2 (a) of
*The factorization of King, Tollu and Toumazet and the tangent cones of the
union correspondence* (note for R. Mickler, 8 December 2026, pp. 1–3). We use
the zero-based definitions in `GenKTT` and the support argument of
`notes/geometric_ktt/horn_separation.md` §1.
The row-union inequality for Littlewood–Richardson coefficients follows by
conjugation from the injection of Berenstein–Zelevinsky patterns. It also
extends the numerical factorization to parents of multiplicity zero.

When the parent has multiplicity one we also prove Statement 1.2 (b). The
smoothness theorem of `notes/stanley_8_5/smoothness_and_8_5.md` §4
identifies all three cones with affine spaces. This gives a linear
isomorphism of the parent cone with the product of the two others. The torus
equivariance in Statement 1.2 (c) is not addressed here.
-/

namespace UnionCorr.KTT

open StanleySmooth

variable {μ ν lam : YoungDiagram} {I J K : Finset ℕ}

/-- For a size-matched parent, the equality defining a splitting also
gives size matching for the complementary triple, with arbitrary padding. -/
theorem complement_size (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) :
    (subRowsCompl lam K).size = (subRowsCompl μ I).size + (subRowsCompl ν J).size := by
  unfold IsSplitting at hspl
  rw [← size_subRows_add lam K, ← size_subRows_add μ I, ← size_subRows_add ν J] at hs
  omega

/-- A nonzero Schur coefficient is positive since it counts LR tableaux. -/
private theorem positive_of_nonzero (hc : lrCoeff μ ν lam ≠ 0) :
    0 < lrCoeff μ ν lam := by
  refine lt_of_le_of_ne ?_ hc.symm
  rw [SchurFacts.lrCoeff_eq_card_tableaux]
  exact Nat.cast_nonneg _

/-- Nonzero coefficients of both row factors force a positive parent
coefficient. Column heights add even when a selected row has length zero. -/
private theorem positive_of_row_factors
    (h₁ : lrCoeff (subRows μ I) (subRows ν J) (subRows lam K) ≠ 0)
    (h₂ : lrCoeff (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K) ≠ 0) :
    0 < lrCoeff μ ν lam :=
  (positive_of_nonzero h₁).trans_le (Horn.gutschwager2011_lem_3_1_row_union h₁ h₂
    (fun j => (colLen_subRows_add μ I j).symm)
    (fun j => (colLen_subRows_add ν J j).symm)
    (fun j => (colLen_subRows_add lam K j).symm))

/-- Proposition 1.3 (i) of the KTT tangent cones note. If both monomial
points of a splitting lie on their union correspondences, so does the
parent point. The LR row-union inequality needs no Horn condition. -/
theorem splittingOnUnion : SplittingOnUnion := by
  intro μ ν lam I J K hs hspl h₁ h₂
  have hA := Horn.positive_of_onUnion hspl h₁
  have hB := Horn.positive_of_onUnion (complement_size hs hspl) h₂
  exact onUnion_of_lrCoeff hs (positive_of_row_factors hA.ne' hB.ne').ne'

/-- For a positive parent coefficient this is the formula of King, Tollu
and Toumazet, *Factorisation of Littlewood–Richardson coefficients*, JCTA
116 (2009), [Theorem 1.4, p. 315](https://doi.org/10.1016/j.jcta.2008.06.005),
as cited in `GenKTT`. If the parent coefficient is zero, the row-union
inequality forces a zero factor. Thus the product identity holds for
every essential Horn splitting. -/
theorem lrCoeff_factorization_of_isEssentialHorn (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K) :
    lrCoeff μ ν lam = lrCoeff (subRows μ I) (subRows ν J) (subRows lam K) *
      lrCoeff (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K) := by
  by_cases hz : lrCoeff μ ν lam = 0
  · rw [hz]
    symm
    by_contra h
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
    exact (positive_of_row_factors h₁ h₂).ne' hz
  exact king_tollu_toumazet2009_thm_1_4_lr_factorization_essential_horn
    μ ν lam I J K hs (positive_of_nonzero hz) hspl hH

/-- Statement 1.2 (a) of the KTT tangent cones note. At any essential
Horn splitting the parent point lies on the union correspondence exactly
when both factor points do. This includes empty selections, zero padding
and unsupported triples. -/
theorem onUnion_iff_of_isEssentialHorn (hs : lam.size = μ.size + ν.size)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K) :
    OnUnion μ ν lam ↔ (fac1 μ ν lam I J K).OnU ∧ (fac2 μ ν lam I J K).OnU := by
  refine ⟨fun hon => ?_, fun h => splittingOnUnion μ ν lam I J K hs hspl h.1 h.2⟩
  have hp := Horn.positive_of_onUnion hs hon
  rw [lrCoeff_factorization_of_isEssentialHorn hs hspl hH] at hp
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hp.ne'
  exact ⟨onUnion_of_lrCoeff hspl h₁, onUnion_of_lrCoeff (complement_size hs hspl) h₂⟩

/-- At an essential Horn splitting of a multiplicity-one parent, both
factors have multiplicity one. Their coefficients count tableaux, so
their product is an equality of natural numbers. -/
theorem lrCoeff_factors_eq_one (hc : lrCoeff μ ν lam = 1)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K) :
    lrCoeff (subRows μ I) (subRows ν J) (subRows lam K) = 1 ∧
    lrCoeff (subRowsCompl μ I) (subRowsCompl ν J) (subRowsCompl lam K) = 1 := by
  have h := (lrCoeff_factorization_of_isEssentialHorn (lrCoeff_eq_one_size hc).symm
    hspl hH).symm.trans hc
  simp only [SchurFacts.lrCoeff_eq_card_tableaux] at h ⊢
  norm_cast at h ⊢
  exact ⟨Nat.eq_one_of_mul_eq_one_right h, Nat.eq_one_of_mul_eq_one_left h⟩

/-- For a multiplicity-one parent and an essential Horn splitting, the
three tangent cones are linear spaces. The parent dimension is expressed
as the sum of the factor dimensions for use in the cone product. -/
theorem smoothAtDim_of_isEssentialHorn_of_lrCoeff_eq_one (hc : lrCoeff μ ν lam = 1)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K) :
    SmoothAtDim (μ, ν, lam) (2 * (subRows lam K).size + 2 * (subRowsCompl lam K).size) ∧
    SmoothAtDim (fac1 μ ν lam I J K) (2 * (subRows lam K).size) ∧
    SmoothAtDim (fac2 μ ν lam I J K) (2 * (subRowsCompl lam K).size) := by
  obtain ⟨h₁, h₂⟩ := lrCoeff_factors_eq_one hc hspl hH
  rw [← Nat.mul_add, size_subRows_add]
  exact ⟨Horn.smoothAtDim_of_one hc, Horn.smoothAtDim_of_one h₁, Horn.smoothAtDim_of_one h₂⟩

section SmoothCones

open MvPolynomial StairTC

/-- Linearity of a map of cone rings is equivariance for ordinary
dilation. The grading used here has no physical torus component. -/
private theorem linear_iff_dilation {σ τ : Type}
    {P : Ideal (MvPolynomial σ ℂ)} {Q : Ideal (MvPolynomial τ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ P) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ Q)) :
    IsLinearIso e ↔ IsEquivariant (Function.const σ (addDeg 0)) (Function.const τ (addDeg 0)) e := by
  have h (f : MvPolynomial τ ℂ) :
      f.IsHomogeneous 1 ↔ IsWeightedHomogeneous (Function.const τ (addDeg 0)) f (addDeg 0) := by
    have hw (d : τ →₀ ℕ) :
        Finsupp.weight (Function.const τ (addDeg 0)) d = addDeg 0 ↔ d.degree = 1 := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply]
      simp only [Function.const_apply, ← Finset.sum_smul]
      rw [addDeg, zero_add, Finsupp.smul_single, nsmul_eq_mul, mul_one,
        (Finsupp.single_injective _).eq_iff, Nat.cast_eq_one]
    exact ⟨fun hf _ hd => (hw _).mpr (degree_eq_of_isHomogeneous hf hd),
      fun hf d hd => (weight_one_eq_degree d).trans ((hw d).mp (hf hd))⟩
  simp only [IsLinearIso, IsEquivariant, h, Function.const_apply]

/-- Three smooth cones of dimensions `a + b`, `a` and `b` satisfy the
linear product conclusion of Statement 1.2 (b). Combine the two affine
presentations on disjoint variables and identify the variables by the
dimension equality. This argument uses only ordinary dilation. -/
theorem coneProdIso_of_smoothAtDim {T A B : Triple} {a b : ℕ}
    (hT : SmoothAtDim T (a + b)) (hA : SmoothAtDim A a) (hB : SmoothAtDim B b) :
    ConeProdIso T A B := by
  obtain ⟨t, ht⟩ := hT
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  have hprod := equivariant_prod ((linear_iff_dilation x).mp hx) ((linear_iff_dilation y).mp hy)
  have hzero : prodIdeal (⊥ : Ideal (MvPolynomial (Fin a) ℂ))
      (⊥ : Ideal (MvPolynomial (Fin b) ℂ)) = ⊥ := by simp [prodIdeal]
  rw [hzero, Sum.elim_const_const, Sum.elim_const_const] at hprod
  obtain ⟨p, hp⟩ := hprod
  let r : Fin (a + b) ≃ Fin a ⊕ Fin b := finSumFinEquiv.symm
  let f := Ideal.quotientEquivAlg ⊥ ⊥ (renameEquiv ℂ r) Ideal.map_bot.symm
  have hf : IsEquivariant (Function.const _ (addDeg 0)) (Function.const _ (addDeg 0)) f := by
    intro i
    refine ⟨X (r i), isWeightedHomogeneous_X ℂ (Function.const _ (addDeg 0)) (r i), ?_⟩
    simp only [f, Ideal.quotientEquivAlg_mk, renameEquiv_apply, rename_X]
  refine ⟨(t.trans f).trans p.symm, (linear_iff_dilation _).mpr ?_⟩
  exact isEquivariant_trans (isEquivariant_trans ((linear_iff_dilation t).mp ht) hf)
    (equivariant_symm hp (by intro f hf γ; rw [Ideal.mem_bot.mp hf, map_zero]; exact zero_mem _))

/-- Statement 1.2 (b) for any essential Horn splitting with parent
multiplicity one. The parent scheme tangent cone is linearly isomorphic
to the product of the two factor cones, including zero-dimensional factors. -/
theorem coneProdIso_of_lrCoeff_eq_one (hc : lrCoeff μ ν lam = 1)
    (hspl : IsSplitting μ ν lam I J K) (hH : IsEssentialHorn I J K) :
    ConeProdIso (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K) := by
  obtain ⟨hT, hA, hB⟩ := smoothAtDim_of_isEssentialHorn_of_lrCoeff_eq_one hc hspl hH
  exact coneProdIso_of_smoothAtDim hT hA hB

end SmoothCones

end UnionCorr.KTT
