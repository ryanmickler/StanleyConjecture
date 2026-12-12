import StanleyConj.UnionCycleStratumCharts

/-!
# Families on the parameter charts of the cycle-addition strata

Translate the punctual ideals by their specified support sections and
multiply them. Products commute with base change. When the support sections
have distinct residues, the translated ideals are comaximal and their
product is the disjoint union in Haiman's Lemma 3.3.1.
-/

open MvPolynomial
open scoped TensorProduct

namespace UnionCorr.Isospectral
noncomputable section

set_option maxSynthPendingDepth 5

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Translate punctual ideals from the origin to a list of sections and
multiply them. This construction makes sense on the entire parameter chart.
When the sections have distinct residues its value is the ideal of the
disjoint union of the translated families. -/
def movingPunctualProduct {k : ℕ} (P : Fin k → Fin 2 → R) (I : Fin k → Ideal (MvPolynomial (Fin 2) R)) :
    Ideal (MvPolynomial (Fin 2) R) :=
  ∏ i, (I i).map (planeTranslation (P i)).symm.toRingEquiv.toRingHom

/-- Translation by a section commutes with extension of coefficients. The
coordinate substitution in the inverse translation is `Xⱼ ↦ Xⱼ - Pⱼ`. -/
private theorem map_planeTranslation_symm (f : R →+* S) (P : Fin 2 → R) :
    (MvPolynomial.map f).comp (planeTranslation P).symm.toRingEquiv.toRingHom =
      (planeTranslation (f ∘ P)).symm.toRingEquiv.toRingHom.comp (MvPolynomial.map f) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.map f ((aeval (fun i => X i + C (-P i))) (C r)) =
      aeval (fun i => X i + C (-f (P i))) (MvPolynomial.map f (C r))
    simp
  · intro i
    change MvPolynomial.map f ((aeval (fun j => X j + C (-P j))) (X i)) =
      aeval (fun j => X j + C (-f (P j))) (MvPolynomial.map f (X i))
    simp

/-- The ideal product used to construct a grouped family specializes under
every coefficient ring map. The product formula gives this naturality even
before restricting to pairwise disjoint sections. -/
theorem map_movingPunctualProduct {k : ℕ} (f : R →+* S) (P : Fin k → Fin 2 → R)
    (I : Fin k → Ideal (MvPolynomial (Fin 2) R)) :
    (movingPunctualProduct P I).map (MvPolynomial.map f) =
      movingPunctualProduct (fun i => f ∘ P i) (fun i => (I i).map (MvPolynomial.map f)) := by
  unfold movingPunctualProduct
  change (Ideal.mapHom (MvPolynomial.map f)) _ = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change ((I i).map _).map _ = ((I i).map _).map _
  rw [Ideal.map_map, Ideal.map_map, map_planeTranslation_symm]

/-- Over a local complex algebra, translate the origin factors back to
distinct sections and multiply their ideals. The result is exactly the
family reconstructed by disjoint splitting. This makes the inverse to the
stratum decomposition an operation over the parameter ring. -/
theorem movingPunctualProduct_eq_grouped {k : ℕ} [IsLocalRing R] [Algebra ℂ R]
    (P : Fin k → Fin 2 → R) (m : Fin k → ℕ)
    (hP : Function.Injective (fun i => IsLocalRing.residue R ∘ P i))
    (J : (i : Fin k) → punctualSpectrumFamilies (0 : Fin 2 → R) (m i)) :
    movingPunctualProduct P (fun i => (J i).val) =
      ((groupedSpectrumEquivPunctual P m hP).symm
        (fun i => (punctualSpectrumOriginEquiv (P i) (m i)).symm (J i))).val := by
  let V (i : Fin k) := (punctualSpectrumOriginEquiv (P i) (m i)).symm (J i)
  have hV (i) : (J i).val.map (planeTranslation (P i)).symm.toRingEquiv.toRingHom = (V i).val :=
    Ideal.map_symm _
  have hc (i j : Fin k) (hne : i ≠ j) : IsCoprime (V i).val (V j).val := by
    let A := fun _ : Fin (m i) => P i
    let B := fun _ : Fin (m j) => P j
    obtain ⟨a, ha⟩ := exists_separating_linear ℂ A B (fun _ _ h => hne (hP h))
    let g : MvPolynomial (Fin 2) R := X 0 + C (algebraMap ℂ R a) * X 1
    exact isCoprime_of_mem (isCoprime_blockEquation g A B ha)
      ((V i).property.blockEquation_mem g) ((V j).property.blockEquation_mem g)
  rw [groupedSpectrumEquivPunctual_symm_ideal]
  simp only [movingPunctualProduct, hV]
  simpa only [Finset.mem_univ, ciInf_pos] using
    (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := fun i => (V i).val)
      (fun i _ j _ h => hc i j h))

/-- Translating and multiplying the three tuples obtained from an additive
triple recovers its two input ideals and its output ideal, including
nonreduced punctual factors. -/
theorem cycleStratumFamiliesEquiv_recovers_ideals {k : ℕ} [IsLocalRing R] [Algebra ℂ R]
    (a b : Fin k → ℕ) (P : distinctSupportSections R k)
    (I₁ : groupedSpectrumFamilies P.val a) (I₂ : groupedSpectrumFamilies P.val b)
    (I : groupedSpectrumFamilies P.val (fun i => a i + b i)) :
    let data := cycleStratumFamiliesEquiv a b ⟨P, I₁, I₂, I⟩
    movingPunctualProduct P.val (fun i => (data.2.1 i).val) = I₁.val ∧
    movingPunctualProduct P.val (fun i => (data.2.2.1 i).val) = I₂.val ∧
    movingPunctualProduct P.val (fun i => (data.2.2.2 i).val) = I.val := by
  have recover (m : Fin k → ℕ) (V : groupedSpectrumFamilies P.val m) :
      movingPunctualProduct P.val (fun i => (punctualSpectrumOriginEquiv (P.val i) (m i)
        (groupedSpectrumEquivPunctual P.val m P.property V i)).val) = V.val := by
    rw [movingPunctualProduct_eq_grouped P.val m P.property
      (fun i => punctualSpectrumOriginEquiv (P.val i) (m i) (groupedSpectrumEquivPunctual P.val m P.property V i))]
    simp only [Equiv.symm_apply_apply]
  exact ⟨recover a I₁, recover b I₂, recover _ I⟩

variable [Algebra ℂ R] [Algebra ℂ S]

/-- Specializing a point of a product of punctual charts extends each
factor ideal by the coefficient map. This records the naturality of the
tuple-valued parametrization used for the universal families. -/
theorem punctualProductChartPoints_comp {k : ℕ} (ρ : Fin k → YoungDiagram)
    (p : punctualProductChart ρ →ₐ[ℂ] R) (f : R →ₐ[ℂ] S) (i : Fin k) :
    (punctualProductChartPoints ρ (f.comp p) i).val.val =
      (punctualProductChartPoints ρ p i).val.val.map (MvPolynomial.map f.toRingHom) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    let T := punctualProductChart (fun i : Fin k => ρ i.succ)
    let q : (PunctualChartRing (ρ 0) ⊗[ℂ] T) →ₐ[ℂ] R := p
    cases i using Fin.cases with
    | zero =>
      exact punctualChartFamilyEquiv_comp (ρ 0) (q.comp Algebra.TensorProduct.includeLeft) f
    | succ j =>
      exact ih (fun i => ρ i.succ) (q.comp Algebra.TensorProduct.includeRight) j

/-- The plane ideals of the two inputs followed by the output at a parameter-chart
point. On the open of distinct supports and matching
multiplicities these give the additive triple. -/
def cycleStratumFamilyIdeals {k : ℕ} (μ ν ρ : Fin k → YoungDiagram)
    (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] R) :=
  let params := cycleStratumChartPoints μ ν ρ p
  (movingPunctualProduct params.1 (fun i => (params.2.1 i).val.val),
   movingPunctualProduct params.1 (fun i => (params.2.2.1 i).val.val),
   movingPunctualProduct params.1 (fun i => (params.2.2.2 i).val.val))

/-- All three ideals on a stratum parameter chart commute with extension
along any complex algebra map. Evaluating this equality at the identity
point gives the universal ideal families whose specializations cover the
cycle-addition locus. -/
theorem cycleStratumFamilyIdeals_comp {k : ℕ} (μ ν ρ : Fin k → YoungDiagram)
    (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] R) (f : R →ₐ[ℂ] S) :
    let I := cycleStratumFamilyIdeals μ ν ρ p
    cycleStratumFamilyIdeals μ ν ρ (f.comp p) =
      (I.1.map (MvPolynomial.map f.toRingHom), I.2.1.map (MvPolynomial.map f.toRingHom),
        I.2.2.map (MvPolynomial.map f.toRingHom)) := by
  let t := cycleStratumChartPoints μ ν ρ p
  let u := cycleStratumChartPoints μ ν ρ (f.comp p)
  let A := punctualProductChart μ
  let B := punctualProductChart ν
  let C := punctualProductChart ρ
  let tail : (A ⊗[ℂ] (B ⊗[ℂ] C)) →ₐ[ℂ] R := p.comp Algebra.TensorProduct.includeRight
  let tail' : (B ⊗[ℂ] C) →ₐ[ℂ] R := tail.comp Algebra.TensorProduct.includeRight
  have hP : u.1 = fun i => f.toRingHom ∘ t.1 i := rfl
  have h₁ (i) : (u.2.1 i).val.val = (t.2.1 i).val.val.map (MvPolynomial.map f.toRingHom) :=
    punctualProductChartPoints_comp μ (tail.comp Algebra.TensorProduct.includeLeft) f i
  have h₂ (i) : (u.2.2.1 i).val.val = (t.2.2.1 i).val.val.map (MvPolynomial.map f.toRingHom) :=
    punctualProductChartPoints_comp ν (tail'.comp Algebra.TensorProduct.includeLeft) f i
  have h₃ (i) : (u.2.2.2 i).val.val = (t.2.2.2 i).val.val.map (MvPolynomial.map f.toRingHom) :=
    punctualProductChartPoints_comp ρ (tail'.comp Algebra.TensorProduct.includeRight) f i
  simp only [cycleStratumFamilyIdeals, show cycleStratumChartPoints μ ν ρ p = t from rfl,
    show cycleStratumChartPoints μ ν ρ (f.comp p) = u from rfl, map_movingPunctualProduct, hP, h₁, h₂, h₃]

/-- Every additive triple over a complex extension field with prescribed
distinct support sections is obtained by evaluating the three ideal
families on a single finite-type parameter chart. The chart shapes have
exactly the three prescribed length profiles. -/
theorem exists_cycleStratumFamilyIdeals {F : Type*} [Field F] [Algebra ℂ F] {k : ℕ}
    (a b : Fin k → ℕ) (P : distinctSupportSections F k)
    (I₁ : groupedSpectrumFamilies P.val a) (I₂ : groupedSpectrumFamilies P.val b)
    (I : groupedSpectrumFamilies P.val (fun i => a i + b i)) :
    ∃ (μ ν ρ : Fin k → YoungDiagram) (p : CycleStratumChartRing μ ν ρ →ₐ[ℂ] F),
      (cycleStratumChartPoints μ ν ρ p).1 = P.val ∧
      (∀ i, (μ i).size = a i ∧ (ν i).size = b i ∧ (ρ i).size = a i + b i) ∧
        cycleStratumFamilyIdeals μ ν ρ p = (I₁.val, I₂.val, I.val) := by
  obtain ⟨μ, ν, ρ, p, hP, h⟩ := exists_cycleStratumChartPoint a b P I₁ I₂ I
  obtain ⟨h₁, h₂, h₃⟩ := cycleStratumFamiliesEquiv_recovers_ideals a b P I₁ I₂ I
  refine ⟨μ, ν, ρ, p, hP, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1⟩, ?_⟩
  simp only [cycleStratumFamilyIdeals, hP, fun i => (h i).2.2.2.1, fun i => (h i).2.2.2.2.1,
    fun i => (h i).2.2.2.2.2, h₁, h₂, h₃]

/-- Every triple of Hilbert-chart points over an algebraically closed complex extension field on the cycle-addition
locus is a specialization of the three universal plane ideals on an
affine stratum parameter chart. Its support coordinates are distinct,
the input lengths sum to the prescribed diagram sizes, and the output
length at each support point is their positive sum. -/
theorem exists_cycleAddition_parameterChart {F : Type*} [Field F] [IsAlgClosed F] [Algebra ℂ F] [CharZero F]
    {α β γ : YoungDiagram}
    (p₁ : ChartRing α →ₐ[ℂ] F) (p₂ : ChartRing β →ₐ[ℂ] F) (p : ChartRing γ →ₐ[ℂ] F)
    (hc : chartSupportCycle p = chartSupportCycle p₁ + chartSupportCycle p₂) :
    ∃ (k : ℕ) (μ ν ρ : Fin k → YoungDiagram) (q : CycleStratumChartRing μ ν ρ →ₐ[ℂ] F),
      Function.Injective (cycleStratumChartPoints μ ν ρ q).1 ∧
      (∑ i, (μ i).size) = α.size ∧ (∑ i, (ν i).size) = β.size ∧
      (∀ i, (ρ i).size = (μ i).size + (ν i).size ∧ 0 < (ρ i).size) ∧
      cycleStratumFamilyIdeals μ ν ρ q = ((chartFamilyEquiv α p₁).val,
        (chartFamilyEquiv β p₂).val, (chartFamilyEquiv γ p).val) := by
  obtain ⟨k, P, a, b, hP, hpos, h₁, h₂⟩ := exists_grouped_input_spectra p₁ p₂
  have h₃ := (cycle_add_iff_grouped_output p p₁ p₂ P a b h₁ h₂).mp hc
  let Q : distinctSupportSections F k := ⟨P, fun i j he =>
    hP (funext fun d => (IsLocalRing.residue F).injective (congrFun he d))⟩
  obtain ⟨μ, ν, ρ, q, hq, hm, h⟩ := exists_cycleStratumFamilyIdeals a b Q
    ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨_, h₃⟩
  refine ⟨k, μ, ν, ρ, q, (by rw [hq]; exact hP), ?_, ?_, ?_, h⟩
  · simpa only [fun i => (hm i).1] using (show (∑ i, a i) = α.size from sum_grouped_multiplicities p₁ P a h₁)
  · simpa only [fun i => (hm i).2.1] using (show (∑ i, b i) = β.size from sum_grouped_multiplicities p₂ P b h₂)
  · intro i
    rw [(hm i).1, (hm i).2.1, (hm i).2.2]
    exact ⟨rfl, hpos i⟩

end
end UnionCorr.Isospectral
