import StanleyConj.UnionFamilyRecovery

/-!
# Union equations on disjoint containment families

The determinant open for a disjoint pair represents the graph of its union.
Over the reduced pair chart the union equations vanish identically. Every
family induced from that chart therefore satisfies the same equations over
its coefficient ring, including over nilpotent thickenings.
-/

open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6
variable {μ ν lam : YoungDiagram} {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Any map from the disjoint-union chart that kills the nilradicals of
both input charts also kills the nilradical of the determinant open itself.
Reduction of the product over the algebraically closed ground field commutes
with tensoring the two factors and with localization. -/
private theorem nilradical_disjointChart_le_ker (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (f : DisjointUnionChart e →ₐ[ℂ] R) :
    let u := IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) (DisjointUnionChart e)
    (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker (f.comp (u.comp includeLeft)).toRingHom →
    (⊥ : Ideal (ChartRing ν)).radical ≤ RingHom.ker (f.comp (u.comp includeRight)).toRingHom →
    (⊥ : Ideal (DisjointUnionChart e)).radical ≤ RingHom.ker f.toRingHom := by
  intro u h₁ h₂
  have hpair : (⊥ : Ideal (PairChartRing μ ν)).radical ≤ RingHom.ker (f.comp u).toRingHom := by
    have h := productIdeal_radical (K := ℂ) (⊥ : Ideal (ChartRing μ)) (⊥ : Ideal (ChartRing ν))
    rw [show productIdeal (K := ℂ) (⊥ : Ideal (ChartRing μ)) (⊥ : Ideal (ChartRing ν)) = ⊥ by
      simp [productIdeal]] at h
    rw [h, productIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    exact ⟨h₁,h₂⟩
  have hloc := IsLocalization.map_radical (Submonoid.powers (pairChartDet e))
    (DisjointUnionChart e) (⊥ : Ideal (PairChartRing μ ν))
  rw [Ideal.map_bot] at hloc
  rw [← hloc, Ideal.map_le_iff_le_comap]
  exact hpair

/-- A disjoint union of families arising from the two reduced input charts
satisfies every equation of the reduced union correspondence, with equality
in the full test ring. On the universal determinant open the equations
vanish at every complex point by the disjoint incidence criterion. -/
theorem unionIdeal_le_ker_of_disjoint_family (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    (hp₁ : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p₁.toRingHom)
    (hp₂ : (⊥ : Ideal (ChartRing ν)).radical ≤ RingHom.ker p₂.toRingHom)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (he : (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1) :
    unionIdeal μ ν lam ≤ RingHom.ker (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom := by
  obtain ⟨f,hp,hfac⟩ := exists_disjointUnionChart_of_eq_inf e p₁ p₂ p hc he
  let D := DisjointUnionChart e
  let u := IsScalarTower.toAlgHom ℂ (PairChartRing μ ν) D
  let a : ChartRing μ →ₐ[ℂ] D := u.comp includeLeft
  let b : ChartRing ν →ₐ[ℂ] D := u.comp includeRight
  let c := disjointUnionChartHom e
  have ha : f.comp a = p₁ := (chartFamilyEquiv μ).injective (Subtype.ext (congrArg Prod.fst hfac))
  have hb : f.comp b = p₂ := (chartFamilyEquiv ν).injective (Subtype.ext (congrArg Prod.snd hfac))
  have hred := nilradical_disjointChart_le_ker e f (ha ▸ hp₁) (hb ▸ hp₂)
  let w := aeval (R := ℂ) (tripleFamilyCoordinates c a b)
  have hw : f.comp w = aeval (tripleFamilyCoordinates p p₁ p₂) := by
    rw [← hp, ← ha, ← hb]
    apply MvPolynomial.algHom_ext
    rintro (v | v | v) <;> simp only [AlgHom.comp_apply, w, aeval_X] <;> rfl
  let := disjointUnionChart_finiteType e
  intro g hg
  change (aeval (tripleFamilyCoordinates p p₁ p₂)) g = 0
  rw [← hw, AlgHom.comp_apply]
  apply hred
  apply (mem_radical_iff_forall_complex_points _ _).mpr
  intro z _
  have hcop := isCoprime_disjointUnionFactors e z
  have hgraph := chartFamilyEquiv_comp_disjointUnionChartHom e z
  have hcon := (orderedSpectrumFibreIdeal_le_product_iff_eq_inf (ι := Cell μ) (κ := Cell ν)
    (z.comp c) (z.comp a) (z.comp b) hcop rfl rfl).mpr hgraph
  exact (map_unionIdeal_le_ker_iff_containment_of_disjoint c a b e z hcop).mpr hcon
    (Ideal.mem_map_of_mem w.toRingHom hg)

/-- Ordered containment over disjoint inputs from the reduced charts
forces every union equation to vanish in the test ring. Both inputs have
a label, and the output length is their sum. The ring may have nilpotents. -/
theorem unionIdeal_le_ker_of_disjoint_orderedContainment (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    (i : Cell μ) (j : Cell ν)
    (hp₁ : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p₁.toRingHom)
    (hp₂ : (⊥ : Ideal (ChartRing ν)).radical ≤ RingHom.ker p₂.toRingHom)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (hcon : orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) p ≤
        orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂) :
    unionIdeal μ ν lam ≤ RingHom.ker (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom :=
  unionIdeal_le_ker_of_disjoint_family e p p₁ p₂ hp₁ hp₂ hc
    (chartFamilyIdeal_eq_inf_of_le p₁ p₂ p e hc
      (chartFamilyIdeal_le_inf_of_orderedFamily_containment p₁ p₂ p i j hp₁ hp₂ hcon))

/-- Constants from the nilradical of a Hilbert chart vanish in every
ordered family algebra. This uses reduction of the universal isospectral
chart before specialization, as in Haiman's Definition 3.2.4. -/
private theorem constant_mem_orderedSpectrumFibreIdeal_of_nilpotent {ι : Type*} [Fintype ι]
    (p : ChartRing μ →ₐ[ℂ] R) {a : ChartRing μ} (ha : a ∈ (⊥ : Ideal (ChartRing μ)).radical) :
    C (p a) ∈ orderedSpectrumFibreIdeal μ ι p := by
  obtain ⟨n,hn⟩ := ha
  have hh : C a ∈ (orderedChartSpectrumIdeal μ ι).radical := by
    refine ⟨n, ?_⟩
    rw [← map_pow, show a ^ n = 0 from hn, map_zero]
    exact Ideal.zero_mem _
  simpa only [mapAlgHom_apply, map_C] using! Ideal.mem_map_of_mem (mapAlgHom p) hh

/-- A free ordered product with the prescribed label counts forces both
input maps to factor through their reduced Hilbert charts. Its positive
rank makes scalar multiplication faithful, while the universal ordered
equations already kill every nilpotent chart constant. -/
theorem input_nilradicals_le_ker_of_orderedProduct_free [Algebra.FiniteType ℂ R]
    (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
    [Module.Free R (MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) R ⧸
      orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂)] :
    (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p₁.toRingHom ∧
      (⊥ : Ideal (ChartRing ν)).radical ≤ RingHom.ker p₂.toRingHom := by
  cases subsingleton_or_nontrivial R with
  | inl h => exact ⟨fun _ _ => Subsingleton.elim _ _,fun _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    let K := orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂
    let T := MvPolynomial ((Cell μ ⊕ Cell ν) × Fin 2) R ⧸ K
    let : Module.Finite R T := orderedSpectrumFibreProduct_finite p₁ p₂
    let : Nontrivial T := (Module.finrank_pos_iff_of_free R T).mp
      (orderedSpectrumFibreProduct_finrank_pos (ι := Cell μ) (κ := Cell ν) p₁ p₂ rfl rfl)
    have cancel (v : R) (hv : C v ∈ K) : v = 0 :=
      (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R T)).mp (Ideal.Quotient.eq_zero_iff_mem.mpr hv)
    constructor
    · intro a ha
      change p₁ a = 0
      apply cancel
      apply Ideal.mem_sup_left
      simpa only [rename_C] using Ideal.mem_map_of_mem
        (rename (R := R) (fun v : Cell μ × Fin 2 => (Sum.inl (β := Cell ν) v.1,v.2)))
        (constant_mem_orderedSpectrumFibreIdeal_of_nilpotent (ι := Cell μ) p₁ ha)
    · intro a ha
      change p₂ a = 0
      apply cancel
      apply Ideal.mem_sup_right
      simpa only [rename_C] using Ideal.mem_map_of_mem
        (rename (R := R) (fun v : Cell ν × Fin 2 => (Sum.inr (α := Cell μ) v.1,v.2)))
        (constant_mem_orderedSpectrumFibreIdeal_of_nilpotent (ι := Cell ν) p₂ ha)

end
end UnionCorr.Isospectral
