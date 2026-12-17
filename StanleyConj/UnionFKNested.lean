import StanleyConj.UnionFibreIncidence
import StanleyConj.TangentSpaceProof
import StanleyConj.MacExtraVanishing
import StanleyConj.MacdonaldExists
import StanleyConj.UnionPsiProofs

/-!
# Reduction of Statement F_K to nested diagrams

For a triple of matching sizes with an input diagram outside the output, the
geometric coefficient vanishes by the incidence equations. The Macdonald
coefficient vanishes by extra vanishing for interpolation polynomials and
passage to their leading homogeneous terms. These independent vanishings
remove all such triples from the fixed-point identity of Appendix C.
-/

open MvPolynomial SymFun MacCongruence

namespace UnionCorr

noncomputable section

/-- For polynomials of weights bounded above by `a` and `b`, the part of
their product of weight `a + b` is the product of their top parts. -/
private theorem top_component_mul {f g : SymFun QQt} {a b : ℕ} (hf : DegLE f a) (hg : DegLE g b) :
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) (a + b) (f * g) =
      weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) a f *
      weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) b g := by
  classical
  ext m
  let w := fun k : ℕ+ => (k : ℕ)
  have hs {p q : PowType} (hpq : p + q = m) : p.size + q.size = PowType.size m := by
    simpa only [w, map_add, weight_eq_size] using congrArg (Finsupp.weight w) hpq
  rw [coeff_weightedHomogeneousComponent, weight_eq_size, coeff_mul, coeff_mul]
  by_cases hm : PowType.size m = a + b
  · rw [if_pos hm]
    refine Finset.sum_congr rfl fun pq hpq => ?_
    have he := hs (Finset.HasAntidiagonal.mem_antidiagonal.mp hpq)
    simp only [coeff_weightedHomogeneousComponent, weight_eq_size]
    by_cases h₁ : coeff pq.1 f = 0
    · simp [h₁]
    by_cases h₂ : coeff pq.2 g = 0
    · simp [h₂]
    have := hf _ h₁
    have := hg _ h₂
    rw [if_pos (show PowType.size pq.1 = a by omega), if_pos (show PowType.size pq.2 = b by omega)]
  · rw [if_neg hm]
    symm
    refine Finset.sum_eq_zero fun pq hpq => ?_
    have he := hs (Finset.HasAntidiagonal.mem_antidiagonal.mp hpq)
    simp only [coeff_weightedHomogeneousComponent, weight_eq_size]
    by_cases hp : PowType.size pq.1 = a
    · rw [if_pos hp, if_neg (show PowType.size pq.2 ≠ b by omega), mul_zero]
    · rw [if_neg hp, zero_mul]

/-- In total degree `|μ| + |ν|`, the shifted product expansion specializes
to the ordinary integral Macdonald product. This is the top-part theorem
of Ben Dali–D'Adderio (arXiv:2404.03904v2, Theorem 4.1) applied to each
factor and each term of the interpolation expansion. -/
theorem macJ_mul_eq_sum_shiftedLR_top {P Js : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν : YoungDiagram) :
    macJ macQ macT P μ * macJ macQ macT P ν =
      ∑ κ ∈ sizeEq (μ.size + ν.size), d μ ν κ • macJ macQ macT P κ := by
  classical
  let n := μ.size + ν.size
  let T := weightedHomogeneousComponent (R := QQt) (fun k : ℕ+ => (k : ℕ)) n
  have ht := KnopTopPart.shiftedMacJ_top_holds hP hJs
  have he := congrArg T (hd.expand μ ν (sizeLE n) fun _ => mem_sizeLE)
  change T (Js μ * Js ν) = T (∑ κ ∈ sizeLE n, d μ ν κ • Js κ) at he
  rw [map_sum] at he
  change weightedHomogeneousComponent _ (μ.size + ν.size) _ = _ at he
  rw [top_component_mul (hJs.deg μ) (hJs.deg ν), ht, ht] at he
  rw [he, sizeEq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ hκ => ?_
  rw [map_smul]
  by_cases h : κ.size = n
  · rw [if_pos h]
    change _ • weightedHomogeneousComponent _ n (Js κ) = _
    rw [← h, ht]
  · rw [if_neg h]
    have hlt : κ.size < n := lt_of_le_of_ne (mem_sizeLE.mp hκ) h
    change _ • weightedHomogeneousComponent _ n (Js κ) = _
    rw [weightedHomogeneousComponent_eq_zero_of_degLE (hJs.deg κ) hlt, smul_zero]

/-- On matching-size triples the ordinary Macdonald coefficient is the shifted
coefficient times the squared norm of the output integral form. This
identifies the scalar to be compared with the localized geometric class. -/
theorem macPair_eq_shiftedLR_mul_norm {P Js : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size) :
    macPair macQ macT P μ ν lam = d μ ν lam * macNorm macQ macT lam := by
  classical
  rw [macPair, macJ_mul_eq_sum_shiftedLR_top hP hJs hd, macForm_sum_smul_left', Finset.sum_eq_single lam]
  · rw [macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula
      macdonald1995_vi_eq_6_19_norm_formula_holds hP]
  · intro κ _ hκ
    rw [macJ_orthogonal hP hκ, mul_zero]
  · exact fun h => absurd (mem_sizeEq.mpr hs) h

/-- The Macdonald coefficient in Appendix C vanishes when either input diagram
is outside the output. Okounkov's extra
vanishing (arXiv:q-alg/9605013v2, Proposition 4.6) kills the shifted coefficient in
that position. Orthogonality then isolates that coefficient in the ordinary product. -/
theorem macPair_eq_zero_of_not_diagrams_le {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {μ ν lam : YoungDiagram}
    (hn : ¬ (μ ≤ lam ∧ ν ≤ lam)) : macPair macQ macT P μ ν lam = 0 := by
  classical
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  rw [macPair, macJ_mul_eq_sum_shiftedLR_top hP hJs hd, macForm_sum_smul_left']
  apply Finset.sum_eq_zero
  intro κ _hκ
  by_cases h : κ = lam
  · subst κ
    have hd0 : d μ ν lam = 0 := by
      by_cases hμ : μ ≤ lam
      · rw [shiftedLR_symm hJs hd μ ν lam]
        exact shiftedLR_eq_zero_of_not_le hJs hd (fun hν => hn ⟨hμ, hν⟩)
      · exact shiftedLR_eq_zero_of_not_le hJs hd hμ
    rw [hd0, zero_mul]
  · rw [macJ_orthogonal hP h, mul_zero]

/-- Statement F_K is equivalent to the fixed-point identity restricted to
triples with both input Young diagrams inside the output diagram. All other
matching-size triples satisfy the identity unconditionally, since the
geometric and Macdonald sides each vanish there. -/
theorem union_correspondence_k_product_iff_nested :
    union_correspondence_k_product_eq_macdonald_j_product ↔
    ∀ (P : YoungDiagram → SymFun QQt), IsMacdonaldP macQ macT P →
      ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → μ ≤ lam → ν ≤ lam →
        macPair macQ macT P μ ν lam * kEval macQ macT⁻¹ (kTS μ ν lam) =
          (-1) ^ lam.size * macMono macQ macT μ ν lam * kEval macQ macT⁻¹ (kTC μ ν lam) := by
  rw [union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds
    (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly) MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds]
  constructor
  · intro h P hP μ ν lam hs _ _
    exact h P hP μ ν lam hs
  · intro h P hP μ ν lam hs
    by_cases hn : μ ≤ lam ∧ ν ≤ lam
    · exact h P hP μ ν lam hs hn.1 hn.2
    · have hoff : ¬ OnUnion μ ν lam := fun hon => hn (Isospectral.diagrams_le_of_onUnion hs hon)
      rw [macPair_eq_zero_of_not_diagrams_le hP hn, FKProofs.kEval_kTC_of_not_onUnion hoff,
        zero_mul, mul_zero]

/-- The degree-zero fixed-point coefficient is one. The triple chart has no
coordinates and its sole point is on the disjoint graph, so the union and
chart tangent cones agree. Their common Euler factor cancels in `corrRestrK`. -/
theorem coefK_empty_triple : FKProofs.coefK ⊥ ⊥ ⊥ = 1 := by
  classical
  let z : TVar ⊥ ⊥ ⊥ → ℂ := 0
  have hz : z ∈ unionSet ⊥ ⊥ ⊥ := by
    have hI : pointIdeal ⊥ (0 : ChartVar ⊥ → ℂ) = ⊤ := by
      apply Ideal.eq_top_of_isUnit_mem _ _ isUnit_one
      exact Ideal.subset_span (show evalPair _ _ 1 = 0 from Subsingleton.elim _ _)
    have hp : IsChartPoint ⊥ (0 : ChartVar ⊥ → ℂ) := Matrix.ext fun i _ => isEmptyElim i
    refine ⟨hp, hp, hp, ?_, ?_⟩
    · change pointIdeal ⊥ (0 : ChartVar ⊥ → ℂ) ⊔ pointIdeal ⊥ 0 = ⊤
      rw [sup_idem, hI]
    · change pointIdeal ⊥ (0 : ChartVar ⊥ → ℂ) = pointIdeal ⊥ 0 ⊓ pointIdeal ⊥ 0
      rw [inf_idem]
  have hU : unionIdeal ⊥ ⊥ ⊥ = ⊥ := by
    let : IsEmpty (TVar ⊥ ⊥ ⊥) := inferInstanceAs (IsEmpty (ChartVar ⊥ ⊕ ChartVar ⊥ ⊕ ChartVar ⊥))
    rw [eq_bot_iff]
    intro f hf
    have he := mem_vanishingIdeal_iff.mp hf z hz
    rw [eq_C_of_isEmpty f, aeval_eq_eval, eval_C] at he
    rw [Ideal.mem_bot, eq_C_of_isEmpty f, he, map_zero]
  have hC : chartIdealT ⊥ ⊥ ⊥ = ⊥ := by simp [chartIdealT, PsiProofs.chartIdeal_bot]
  have ht : kTC ⊥ ⊥ ⊥ = kTS ⊥ ⊥ ⊥ := by rw [kTC, kTS, hU, hC]
  have hs : (⊥ : YoungDiagram).size = 0 := by simp [YoungDiagram.size]
  have hd : (⊥ : YoungDiagram).size = (⊥ : YoungDiagram).size + (⊥ : YoungDiagram).size := by rw [hs, zero_add]
  have hn := tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly ⊥ ⊥ ⊥ hd
  rw [FKProofs.coefK, corrRestrK, if_pos hd, ht, div_self hn, hs]
  simp [armSum, eulerK]

/-- A scalar form of the fixed-point identity in Appendix C. For any integral
shifted Macdonald family, Statement F_K is equivalent to equality between
its top-degree product coefficient and the normalized tangent-cone
coefficient on matching-size nested triples. -/
theorem union_correspondence_k_product_iff_nested_shiftedLR {Js : YoungDiagram → SymFun QQt}
    (hJs : IsShiftedMacJ Js) {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt}
    (hd : IsShiftedLR Js d) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ μ ν lam : YoungDiagram, lam.size = μ.size + ν.size → μ ≤ lam → ν ≤ lam →
        FKProofs.coefK μ ν lam = d μ ν lam := by
  rw [union_correspondence_k_product_iff_nested]
  have hTS := tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly
  constructor
  · intro h μ ν lam hs hμ hν
    obtain ⟨P, hP⟩ := macdonald1995_vi_eq_4_7_existence
    have he := h P hP μ ν lam hs hμ hν
    rw [macPair_eq_shiftedLR_mul_norm hP hJs hd hs, ← FKProofs.coefK_mul hs (hTS μ ν lam hs)] at he
    exact mul_right_cancel₀ (macNorm_ne_zero lam) (mul_right_cancel₀ (hTS μ ν lam hs) he.symm)
  · intro h P hP μ ν lam hs hμ hν
    rw [macPair_eq_shiftedLR_mul_norm hP hJs hd hs, ← h μ ν lam hs hμ hν]
    exact FKProofs.coefK_mul hs (hTS μ ν lam hs)

end
end UnionCorr
