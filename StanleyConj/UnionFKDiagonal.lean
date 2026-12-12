import StanleyConj.UnionFKNested
import StanleyConj.GenTCMaps
import StanleyConj.WGALowTensor
import StanleyConj.GenLinearCone

/-!
# Empty inputs in the union correspondence

Appendices C and F of `union_correspondence_note.tex` identify the correspondence with the
diagonal when an input has length zero. In chart coordinates, restriction to the diagonal sends
the input and output copies of each variable to the same variable. The total-degree tangent cone
commutes with this substitution. Haiman, *Combinatorics, symmetric functions, and Hilbert schemes*,
Lemma 5.4.5, gives the fixed-point weights used in the diagonal Euler class.
-/

open MvPolynomial SymFun Geo
open scoped Classical

namespace UnionCorr

noncomputable section

/-- Restriction of triple-chart variables to the diagonal with empty first input. -/
def diagonalLeftFold (ρ : YoungDiagram) : TVar ⊥ ρ ρ → ChartVar ρ :=
  Sum.elim isEmptyElim (Sum.elim id id)

/-- Restriction of triple-chart variables to the diagonal with empty second input. -/
def diagonalRightFold (ρ : YoungDiagram) : TVar ρ ⊥ ρ → ChartVar ρ :=
  Sum.elim id (Sum.elim isEmptyElim id)

/-- Two points of the same monomial-basis chart with the same plane ideal have the same
coordinates, by uniqueness of the chart representation of a family. -/
private theorem chart_eq_of_pointIdeal_eq {ρ : YoungDiagram} {z w : ChartVar ρ → ℂ}
    (hz : IsChartPoint ρ z) (hw : IsChartPoint ρ w) (he : pointIdeal ρ z = pointIdeal ρ w) :
    z = w :=
  (chart_of_monomialBasis ρ _ (chart_monomialBasis ρ w hw).1).unique ⟨hz, he⟩ ⟨hw, rfl⟩

/-- With empty first input, the disjoint-union graph consists of all diagonal chart points. -/
theorem unionSet_empty_left (ρ : YoungDiagram) :
    unionSet ⊥ ρ ρ = (fun w => w ∘ diagonalLeftFold ρ) '' {w | IsChartPoint ρ w} := by
  ext z
  constructor
  · rintro ⟨_, hi, ho, _, he⟩
    rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), top_inf_eq] at he
    have h := chart_eq_of_pointIdeal_eq ho hi he
    refine ⟨comp3 z, ho, funext fun v => ?_⟩
    rcases v with v | v | v
    · exact isEmptyElim v
    · exact congrFun h v
    · rfl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Matrix.ext fun i _ => isEmptyElim i, hw, hw, ?_, ?_⟩
    · rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), top_sup_eq]
    · rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), top_inf_eq]
      rfl

/-- With empty second input, the disjoint-union graph consists of all diagonal chart points. -/
theorem unionSet_empty_right (ρ : YoungDiagram) :
    unionSet ρ ⊥ ρ = (fun w => w ∘ diagonalRightFold ρ) '' {w | IsChartPoint ρ w} := by
  ext z
  constructor
  · rintro ⟨hi, _, ho, _, he⟩
    rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), inf_top_eq] at he
    have h := chart_eq_of_pointIdeal_eq ho hi he
    refine ⟨comp3 z, ho, funext fun v => ?_⟩
    rcases v with v | v | v
    · exact congrFun h v
    · exact isEmptyElim v
    · rfl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨hw, Matrix.ext fun i _ => isEmptyElim i, hw, ?_, ?_⟩
    · rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), sup_top_eq]
    · rw [pointIdeal_eq_top_of_isEmpty (μ := ⊥), inf_top_eq]
      rfl

/-- The ideal of a diagonal image of the chart is obtained by pulling the reduced chart ideal
back along the coordinate substitution. The radical appears because the graph uses complex points. -/
private theorem diagonal_vanishingIdeal {σ : Type} (ρ : YoungDiagram) (π : σ → ChartVar ρ) :
    vanishingIdeal ℂ ((fun w => w ∘ π) '' {w : ChartVar ρ → ℂ | IsChartPoint ρ w}) =
      (chartIdeal ρ).radical.comap (rename π) := by
  have hz : {w | IsChartPoint ρ w} = zeroLocus ℂ (chartIdeal ρ) := by
    ext w
    exact (chartIdeal_le_ker_aeval w).symm
  rw [hz, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  ext f
  simp only [Ideal.mem_comap, mem_vanishingIdeal_iff, Set.forall_mem_image, aeval_eq_eval,
    eval_rename]

/-- Taking the tangent cone commutes with identifying coordinate variables whenever the
identification admits a section. The equations identifying the two copies are already linear. -/
theorem tangentConeIdeal_comap_rename_of_section {σ τ : Type} (π : σ → τ) (s : τ → σ)
    (hs : Function.RightInverse s π) (I : Ideal (MvPolynomial τ ℂ)) :
    tangentConeIdeal (I.comap (rename π)) = (tangentConeIdeal I).comap (rename π) := by
  let J := I.comap (rename π)
  have hcomp (f : MvPolynomial τ ℂ) : rename π (rename s f) = f := by
    rw [rename_rename, show π ∘ s = id from funext hs, rename_id_apply]
  have hmap {α β : Type} (r : α → β) {A : Ideal (MvPolynomial α ℂ)} {B : Ideal (MvPolynomial β ℂ)}
      (hr : ∀ f ∈ A, rename r f ∈ B) : tangentConeIdeal A ≤ (tangentConeIdeal B).comap (rename r) := by
    rw [tangentConeIdeal, Ideal.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact WGA.Low.rename_lowForm_mem B r f (hr f hf)
  apply (eq_comap_of_maps (tangentConeIdeal J) (tangentConeIdeal I) (rename π) (rename s)
    (fun _ hf => hmap π (fun _ h => h) hf)
    (fun _ hf => hmap s (fun g hg => show rename π (rename s g) ∈ I by rwa [hcomp]) hf)
    (fun v => hcomp (X v)) ?_).1
  intro v
  simp only [rename_X]
  let f : MvPolynomial σ ℂ := X v - X (s (π v))
  have hf : f ∈ J := by
    change rename π (X v - X (s (π v))) ∈ I
    simp [hs _]
  have hh : f.IsHomogeneous 1 := (isHomogeneous_X ℂ _).sub (isHomogeneous_X ℂ _)
  have hc := StairTC.FreeAux.homogeneousComponent_mem_tangentConeIdeal J hf
    (StairTC.mem_degGe_of_isHomogeneous hh)
  simpa [homogeneousComponent_of_mem hh, f] using hc

/-- If the tangent cone of an ideal is reduced, taking the radical before forming the tangent
cone preserves its defining ideal. Multiplicativity of the lowest form detects nilpotent classes. -/
theorem tangentConeIdeal_radical_of_isRadical {σ : Type} (I : Ideal (MvPolynomial σ ℂ))
    (hI : (tangentConeIdeal I).IsRadical) : tangentConeIdeal I.radical = tangentConeIdeal I := by
  refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono Ideal.le_radical))
  rw [tangentConeIdeal, Ideal.span_le]
  rintro _ ⟨f, ⟨n, hn⟩, rfl⟩
  have hp (k : ℕ) : lowForm (f ^ k) = lowForm f ^ k := by
    simp only [← StairTC.initForm_one_eq_lowForm]
    induction k with
    | zero => simp [Geo.initForm, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_one]
    | succ k ih => rw [pow_succ, Geo.initForm_mul, ih, pow_succ]
  apply hI
  exact ⟨n, hp n ▸ Ideal.subset_span (Set.mem_image_of_mem lowForm hn)⟩

/-- The tangent cone of the reduced Hilbert chart is the chart tangent space. Its polynomial
presentation makes the tangent cone reduced, so passing to the complex vanishing ideal is harmless. -/
theorem tangentConeIdeal_chartIdeal_radical (ρ : YoungDiagram) :
    tangentConeIdeal (chartIdeal ρ).radical = tangentConeIdeal (chartIdeal ρ) := by
  obtain ⟨_, _, _, _, h, _⟩ := TSProof.exists_isPres_chart ρ
  obtain ⟨e, _⟩ := TSProof.exists_equiv_of_isPres h
  apply tangentConeIdeal_radical_of_isRadical
  rw [Ideal.isRadical_iff_quotient_reduced]
  let a := e.trans (AlgEquiv.quotientBot ℂ _)
  exact isReduced_of_injective a a.injective

/-- On either empty-input diagonal the tangent cone has exactly the equations of the chart
tangent space after identifying the two nonempty copies of its coordinates. -/
private theorem diagonal_tangentConeIdeal {μ ν ρ : YoungDiagram} (π : TVar μ ν ρ → ChartVar ρ)
    (hs : ∀ v, π (.inr (.inr v)) = v)
    (hg : unionSet μ ν ρ = (fun w => w ∘ π) '' {w | IsChartPoint ρ w}) :
    tangentConeIdeal (unionIdeal μ ν ρ) = (tangentConeIdeal (chartIdeal ρ)).comap (rename π) := by
  rw [unionIdeal, hg, diagonal_vanishingIdeal, tangentConeIdeal_comap_rename_of_section π
    (fun v => .inr (.inr v)) hs, tangentConeIdeal_chartIdeal_radical]

/-- The K-polynomial of the diagonal has one copy of the chart tangent weights in its Hilbert
denominator. The ambient numerator uses all triple-chart coordinates, including both copies. -/
private theorem diagonal_altSum {μ ν ρ : YoungDiagram} (π : TVar μ ν ρ → ChartVar ρ)
    (hs : ∀ v, π (.inr (.inr v)) = v)
    (hw : ∀ v, wT' μ ν ρ v = refineW TBasis.deg (chartWt ρ) (π v))
    (hg : unionSet μ ν ρ = (fun w => w ∘ π) '' {w | IsChartPoint ρ w}) :
    altSumM ((tangentWts ρ).map addDeg) (kTC μ ν ρ) =
      altSumM (Finset.univ.val.map (wT' μ ν ρ)) delta0 := by
  obtain ⟨N, L, Φ, Ψ, hP, hL⟩ := TSProof.exists_isPres_chart ρ
  let s : ChartVar ρ → TVar μ ν ρ := fun v => .inr (.inr v)
  have hcomp (f : MvPolynomial (ChartVar ρ) ℂ) : rename π (rename s f) = f := by
    rw [rename_rename, show π ∘ s = id from funext hs, rename_id_apply]
  let w := refineW TBasis.deg L
  have hdiag : TSProof.IsPres (wT' μ ν ρ) w (tangentConeIdeal (unionIdeal μ ν ρ))
      (Φ.comp (rename π)) ((rename s).comp Ψ) := by
    rw [diagonal_tangentConeIdeal π hs hg]
    obtain ⟨hhom, hker, hr, hl⟩ := hP
    refine ⟨fun v => ?_, fun f hf => hker _ hf, fun k => ?_, fun v => ?_⟩
    · simpa only [hw, AlgHom.comp_apply, rename_X] using hhom (π v)
    · simp only [AlgHom.comp_apply, hcomp, hr]
    · rw [Ideal.mem_comap, map_sub, AlgHom.comp_apply, hcomp, AlgHom.comp_apply, rename_X]
      exact hl _
  have hdeg (k : Fin N) : w k TBasis.deg = 1 := refineW_deg L (fun i =>
    tangentWts_deg ρ _ (hL ▸ Multiset.mem_map_of_mem L (Finset.mem_univ i))) k
  have hne {α : Type} (a : α → TBasis →₀ ℤ) (h : ∀ i, a i TBasis.deg = 1) (i : α) :
      a i ≠ 0 := fun hz => by simpa [hz] using h i
  have hhilb := TSProof.hilb_eq_of_isPres
    (hne _ (fun i => by simp [wT', wT_deg])) (hne w hdeg) hdiag
  have hbot : altSumM ((Finset.univ : Finset (Fin N)).val.map w) (fun γ => (hilb w ⊥ γ : ℤ)) =
      delta0 := by
    rw [← StairTC.altSum_eq_altSumM, ← kPoly_eq_altSum]
    funext γ
    rw [StairTC.FreeAux.kPoly_bot w (isPositive_of_deg w hdeg) γ]
    simp only [delta0]
    congr
  rw [kTC, kPoly_eq_altSum, StairTC.altSum_eq_altSumM, hhilb, ← StairTC.altSumM_add,
    add_comm, StairTC.altSumM_add, ← hL, Multiset.map_map]
  exact congrArg (altSumM _) hbot

/-- Evaluating the fixed-point weights of one Hilbert scheme in the project's variables gives
`(q/t)^|ρ| E_ρ`. Each box contributes a factor of `q/t` when both cotangent characters are
inverted. See Haiman, *Combinatorics, symmetric functions, and Hilbert schemes*, Lemma 5.4.5,
and the empty-input calculation after (C.4) of the union correspondence note. -/
theorem diagonal_tangentEuler (ρ : YoungDiagram) :
    (((tangentWts ρ).map addDeg).map
      fun γ => 1 - macQ ^ γ TBasis.e1 * macT⁻¹ ^ γ TBasis.e2).prod =
        (macQ / macT) ^ ρ.size * eulerK ρ := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  rw [Multiset.map_map, tangentWts, Multiset.map_bind, Multiset.prod_bind, eulerK,
    YoungDiagram.size, ← Finset.prod_const, ← Finset.prod_mul_distrib, Finset.prod_eq_multiset_prod]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro c _
  simp [addDeg, wt2_e1, wt2_e2, zpow_add₀ hq, zpow_add₀ ht,
    macLower, pow_succ]
  field_simp
  ring

/-- For a diagonal in two identical Hilbert charts the ambient tangent Euler product has two
copies of the chart weights. Dividing the diagonal K-polynomial by the ambient K-polynomial
leaves the Euler product of one copy. -/
private theorem diagonal_corrRestrK {μ ν ρ : YoungDiagram} (π : TVar μ ν ρ → ChartVar ρ)
    (hs : ∀ v, π (.inr (.inr v)) = v)
    (hw : ∀ v, wT' μ ν ρ v = refineW TBasis.deg (chartWt ρ) (π v))
    (hg : unionSet μ ν ρ = (fun w => w ∘ π) '' {w | IsChartPoint ρ w})
    (hd : ρ.size = μ.size + ν.size) (hv : vtWts μ ν ρ = tangentWts ρ + tangentWts ρ) :
    corrRestrK μ ν ρ = (macQ / macT) ^ ρ.size * eulerK ρ := by
  have he := (diagonal_altSum π hs hw hg).trans (tangentSpaceKPoly μ ν ρ).symm
  rw [hv, Multiset.map_add, StairTC.altSumM_add] at he
  have h := congrArg (kEval macQ macT⁻¹) he
  have hq := macQ_ne_zero
  have ht := inv_ne_zero macT_ne_zero
  rw [StairTC.kEval_altSumM _ _ hq ht _ _
      (Window.kTC_finite_of_homogeneous _ _ _ (LinCone.tc_homogeneous _ _ _)),
    StairTC.kEval_altSumM _ _ hq ht _ _ (StairTC.altSumM_support_finite _ _ (kTS_finite _ _ _)),
    StairTC.kEval_altSumM _ _ hq ht _ _ (kTS_finite _ _ _), diagonal_tangentEuler] at h
  have hE := mul_ne_zero (pow_ne_zero ρ.size (div_ne_zero hq macT_ne_zero)) (FKProofs.eulerK_ne_zero ρ)
  rw [corrRestrK, if_pos hd, div_eq_iff (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly _ _ _ hd)]
  exact mul_left_cancel₀ hE h

/-- With the empty diagram on the left, the union correspondence has diagonal restriction
`(q/t)^|ρ| E_ρ` at the matching input and output fixed point (Appendix C). -/
theorem corrRestrK_empty_left (ρ : YoungDiagram) :
    corrRestrK ⊥ ρ ρ = (macQ / macT) ^ ρ.size * eulerK ρ := by
  apply diagonal_corrRestrK (diagonalLeftFold ρ) (fun _ => rfl) _ (unionSet_empty_left ρ)
  · simp [YoungDiagram.size]
  · simp [vtWts, tangentWts]
  · rintro (v | v | v)
    · exact isEmptyElim v
    · rfl
    · rfl

/-- With the empty diagram on the right, the diagonal restriction is the same fixed-point
Euler product as for the left unit. -/
theorem corrRestrK_empty_right (ρ : YoungDiagram) :
    corrRestrK ρ ⊥ ρ = (macQ / macT) ^ ρ.size * eulerK ρ := by
  apply diagonal_corrRestrK (diagonalRightFold ρ) (fun _ => rfl) _ (unionSet_empty_right ρ)
  · simp [YoungDiagram.size]
  · simp [vtWts, tangentWts]
  · rintro (v | v | v)
    · rfl
    · exact isEmptyElim v
    · rfl

/-- If the sizes disagree or an input lies outside the output, the normalized coefficient
vanishes. The two cases use the grading and the geometric incidence inclusion, respectively. -/
private theorem coefK_zero_of_size_or_containment {μ ν ρ : YoungDiagram}
    (h : ρ.size ≠ μ.size + ν.size ∨ ¬ (μ ≤ ρ ∧ ν ≤ ρ)) : FKProofs.coefK μ ν ρ = 0 := by
  have hz : corrRestrK μ ν ρ = 0 := h.elim FKProofs.corrRestrK_of_ne
    Isospectral.corrRestrK_eq_zero_of_not_diagrams_le
  simp [FKProofs.coefK, hz]

/-- Two diagrams of the same size coincide if one contains the other. -/
private theorem eq_of_nested_eq_size {ρ κ : YoungDiagram} (hle : ρ ≤ κ) (hs : κ.size = ρ.size) :
    κ = ρ :=
  (YoungDiagram.ext (Finset.eq_of_subset_of_card_le (s := ρ.cells) (t := κ.cells)
    (fun _ hb => hle hb) hs.le)).symm

/-- After the normalization of Appendix C, convolving on the left with the empty fixed point
has Kronecker-delta coefficients in every output degree. -/
theorem coefK_empty_left (ρ κ : YoungDiagram) :
    FKProofs.coefK ⊥ ρ κ = if κ = ρ then 1 else 0 := by
  classical
  split_ifs with he
  · subst κ
    rw [FKProofs.coefK, corrRestrK_empty_left]
    simp only [armSum, YoungDiagram.cells_bot, Finset.sum_empty, zero_add]
    field_simp [macQ_ne_zero, macT_ne_zero, FKProofs.eulerK_ne_zero]
    rw [← mul_pow, show macT / macQ * (macQ / macT) = 1 by field_simp [macQ_ne_zero, macT_ne_zero],
      one_pow]
  · apply coefK_zero_of_size_or_containment
    by_cases hs : κ.size = (⊥ : YoungDiagram).size + ρ.size
    · exact Or.inr fun hn => he (eq_of_nested_eq_size hn.2 (by simpa [YoungDiagram.size] using hs))
    · exact Or.inl hs

/-- After the normalization of Appendix C, convolving on the right with the empty fixed point
has Kronecker-delta coefficients in every output degree. -/
theorem coefK_empty_right (ρ κ : YoungDiagram) :
    FKProofs.coefK ρ ⊥ κ = if κ = ρ then 1 else 0 := by
  classical
  split_ifs with he
  · subst κ
    rw [FKProofs.coefK, corrRestrK_empty_right]
    simp only [armSum, YoungDiagram.cells_bot, Finset.sum_empty, add_zero]
    field_simp [macQ_ne_zero, macT_ne_zero, FKProofs.eulerK_ne_zero]
    rw [← mul_pow, show macT / macQ * (macQ / macT) = 1 by field_simp [macQ_ne_zero, macT_ne_zero],
      one_pow]
  · apply coefK_zero_of_size_or_containment
    by_cases hs : κ.size = ρ.size + (⊥ : YoungDiagram).size
    · exact Or.inr fun hn => he (eq_of_nested_eq_size hn.1 (by simpa [YoungDiagram.size] using hs))
    · exact Or.inl hs

/-- A normalized structure coefficient vanishes exactly when its unnormalized restriction
vanishes. The difference is a nonzero monomial and the invertible fixed-point Euler class. -/
theorem coefK_eq_zero_iff {μ ν ρ : YoungDiagram} :
    FKProofs.coefK μ ν ρ = 0 ↔ corrRestrK μ ν ρ = 0 := by
  simp [FKProofs.coefK, macQ_ne_zero, macT_ne_zero, FKProofs.eulerK_ne_zero]

/-- At a matching diagonal point the twist in the convolution cancels the inversion of the
Euler class, leaving precisely the Euler class in its original variables. -/
private theorem diagonal_twist_cancel (ρ : YoungDiagram) :
    (macT / macQ) ^ ρ.size * ((macQ / macT) ^ ρ.size * eulerK ρ) = eulerK ρ := by
  rw [← mul_assoc, ← mul_pow, show macT / macQ * (macQ / macT) = 1 by
    field_simp [macQ_ne_zero, macT_ne_zero], one_pow, one_mul]

/-- The empty fixed-point class is a left unit for K-theoretic union convolution. For each
output only its own diagonal summand contributes, so no support assumption on the other
factor is needed. This is the length-zero case of the product in Appendix C, equation (C.4). -/
theorem corrProdK_empty_left (a : YoungDiagram → QQt) : corrProdK (fixedClassK ⊥) a = a := by
  funext ρ
  rw [corrProdK, finsum_eq_single _ ⊥]
  · rw [finsum_eq_single _ ρ]
    · rw [corrRestrK_empty_left, diagonal_twist_cancel]
      simp only [fixedClassK, Pi.single_eq_same]
      field_simp [FKProofs.eulerK_ne_zero]
    · intro κ hk
      have hz := coefK_eq_zero_iff.mp ((coefK_empty_left κ ρ).trans (if_neg hk.symm))
      simp [hz]
  · intro μ hμ
    simp [fixedClassK, Pi.single_eq_of_ne hμ]

/-- The empty fixed-point class is also a right unit for K-theoretic union convolution.
The diagonal formula removes all off-diagonal summands in the iterated fixed-point sum. -/
theorem corrProdK_empty_right (a : YoungDiagram → QQt) : corrProdK a (fixedClassK ⊥) = a := by
  funext ρ
  rw [corrProdK, finsum_eq_single _ ρ]
  · rw [finsum_eq_single _ ⊥]
    · rw [corrRestrK_empty_right, diagonal_twist_cancel]
      simp only [fixedClassK, Pi.single_eq_same]
      field_simp [FKProofs.eulerK_ne_zero]
    · intro ν hν
      simp [fixedClassK, Pi.single_eq_of_ne hν]
  · intro μ hμ
    rw [finsum_eq_single _ ⊥]
    · have hz := coefK_eq_zero_iff.mp ((coefK_empty_right μ ρ).trans (if_neg hμ.symm))
      simp [hz]
    · intro ν hν
      simp [fixedClassK, Pi.single_eq_of_ne hν]

/-- Haiman's fixed-class normalization sends the empty fixed-point class to the symmetric-function
unit. The shifted integral form at the empty partition is one and already has degree zero. -/
theorem toSymK_fixedClassK_empty {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    toSymK P (fixedClassK ⊥) = 1 := by
  obtain ⟨Js, hJs⟩ := MacCongruence.exists_isShiftedMacJ
  rw [FKProofs.toSymK_fixedClassK, ← KnopTopPart.shiftedMacJ_top_holds hP hJs,
    MacCongruence.shiftedMacJ_bot hJs]
  simp [normK, armSum, YoungDiagram.size,
    weightedHomogeneousComponent_zero _ (fun i : ℕ+ => PNat.ne_zero i)]

/-- Statement F_K reduces to nested triples with two nonempty inputs and matching size. In
either zero-input degree the geometric diagonal coefficient and the shifted unit coefficient
are both Kronecker deltas, for every choice of shifted Macdonald family. -/
theorem union_correspondence_k_product_iff_positive_nested_shiftedLR
    {Js : YoungDiagram → SymFun QQt} (hJs : MacCongruence.IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : MacCongruence.IsShiftedLR Js d) :
    union_correspondence_k_product_eq_macdonald_j_product ↔
      ∀ μ ν ρ : YoungDiagram, μ ≠ ⊥ → ν ≠ ⊥ → ρ.size = μ.size + ν.size → μ ≤ ρ → ν ≤ ρ →
        FKProofs.coefK μ ν ρ = d μ ν ρ := by
  rw [union_correspondence_k_product_iff_nested_shiftedLR hJs hd]
  constructor
  · exact fun h μ ν ρ _ _ => h μ ν ρ
  · intro h μ ν ρ hs hμ hν
    by_cases he : μ = ⊥
    · subst μ
      rw [coefK_empty_left, MacCongruence.shiftedLR_bot hJs hd]
    by_cases he' : ν = ⊥
    · subst ν
      rw [coefK_empty_right, MacCongruence.shiftedLR_symm hJs hd, MacCongruence.shiftedLR_bot hJs hd]
    exact h μ ν ρ he he' hs hμ hν

end
end UnionCorr
