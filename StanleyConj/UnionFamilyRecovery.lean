import StanleyConj.UnionKernelBoundary

/-!
# Scheme-theoretic recovery from ordered labels in families

Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
[Proposition 3.7.2, equations (38)–(39)](https://arxiv.org/pdf/math/0010246v2#page=17),
uses the top exterior power of the tautological algebra to describe the
isospectral ideal. In a monomial basis its alternating coefficient recovers
the individual plane ideal. The argument below works after arbitrary base
change from the reduced Hilbert chart, including over nonreduced test rings.
-/

open MvPolynomial
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section
set_option maxSynthPendingDepth 6

/-- A base-linear functional on a polynomial algebra kills an extended
ideal if it kills every polynomial from the original ideal. Multiplication
by a target monomial reduces to multiplication by a source monomial and
scaling by its target coefficient. -/
private theorem zero_on_mapped_polynomialIdeal {A R σ : Type*} [CommRing A] [CommRing R]
    (g : A →+* R) (K : Ideal (MvPolynomial σ A)) (L : MvPolynomial σ R →ₗ[R] R)
    (h : ∀ f ∈ K, L (MvPolynomial.map g f) = 0) :
    ∀ f ∈ K.map (MvPolynomial.map g), L f = 0 := by
  have gen (f : MvPolynomial σ A) (hf : f ∈ K) (b : MvPolynomial σ R) :
      L (b * MvPolynomial.map g f) = 0 := by
    induction b using MvPolynomial.induction_on' with
    | monomial d r =>
      have he : monomial d r * MvPolynomial.map g f =
          r • MvPolynomial.map g (monomial d 1 * f) := by
        rw [map_mul, map_monomial, map_one, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
      rw [he, map_smul, h _ (K.mul_mem_left _ hf), smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  intro f hf
  have hm : ∀ b, L (b * f) = 0 := by
    change f ∈ Ideal.span _ at hf
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨y,hy,rfl⟩ := hx; exact gen y hy
    | zero => intro b; rw [mul_zero, map_zero]
    | add x y hx hy ih jh => intro b; rw [mul_add, map_add, ih, jh, add_zero]
    | smul a x hx ih => intro b; simpa only [smul_eq_mul, mul_assoc] using ih (b*a)
  simpa only [one_mul] using hm 1

variable {R : Type*} [CommRing R] [Algebra ℂ R] {μ ν lam : YoungDiagram}

/-- The alternating coefficient annihilates the whole ordered family ideal
if the chart map factors through the reduced Hilbert chart. The base ring
itself may have nilpotents. Vanishing over the reduced chart follows from
closed-point density and Haiman's alternating determinant calculation. -/
theorem orderedAlternatingCoefficient_vanishes_on_family (p : ChartRing μ →ₐ[ℂ] R)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom)
    (h0 : (0, 0) ∈ μ.cells) (f : MvPolynomial (Cell μ × Fin 2) R)
    (hf : f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p) :
    orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0 f = 0 := by
  apply zero_on_mapped_polynomialIdeal p.toRingHom (orderedChartSpectrumIdeal μ (Cell μ)).radical _ _ f hf
  intro b hb
  rw [← map_universal_orderedAlternatingCoefficient]
  apply hp
  apply (mem_radical_iff_forall_complex_points _ _).mpr
  intro z _
  rw [map_universal_orderedAlternatingCoefficient]
  exact orderedAlternatingCoefficient_vanishes_on_fibre (chartDistinctPointsDense μ) z h0 _
    (Ideal.mem_map_of_mem (mapAlgHom z) hb)

/-- Contracting the ordered family ideal to the two plane coordinates of a single
label recovers the plane ideal over every algebra of the
reduced chart. This includes infinitesimal specializations of the family. -/
theorem comap_orderedSpectrumFibreIdeal_eq_on_family (p : ChartRing μ →ₐ[ℂ] R)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom) (i : Cell μ) :
    (orderedSpectrumFibreIdeal μ (Cell μ) p).comap (rename (Prod.mk i)) = (chartFamilyEquiv μ p).1 := by
  have h0 := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
  exact comap_orderedSpectrumFibreIdeal_eq_of_alternatingCoefficient p i h0
    (orderedAlternatingCoefficient_vanishes_on_family p hp h0)

/-- Multiplying by the ordered product of the chart basis monomials and
taking the alternating coefficient gives a linear functional on the ordered
family algebra with value one on its unit. Hence adjoining this block of
labels is split injective on any other tensor factor. -/
theorem exists_orderedFamily_unitFunctional (p : ChartRing μ →ₐ[ℂ] R)
    (hp : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p.toRingHom) (i : Cell μ) :
    ∃ ℓ : Module.Dual R (MvPolynomial (Cell μ × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ (Cell μ) p),
      ℓ 1 = 1 := by
  classical
  let h0 := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) i.2
  let w : MvPolynomial (Cell μ × Fin 2) R := ∏ k : Cell μ, rename (Prod.mk k) (cellMono k.1)
  let alt := orderedAlternatingCoefficient (chartHomEquiv μ p).2 h0
  let L := alt.comp (LinearMap.mulLeft R w)
  let K := orderedSpectrumFibreIdeal μ (Cell μ) p
  have h : K.restrictScalars R ≤ L.ker := fun f hf =>
    orderedAlternatingCoefficient_vanishes_on_family p hp h0 _ (K.mul_mem_left w hf)
  refine ⟨(K.restrictScalars R).liftQ L h, ?_⟩
  change alt (w * 1) = 1
  rw [mul_one, show alt w = _ from orderedAlternatingCoefficient_prod _ h0 (fun k => cellMono k.1)]
  convert Matrix.det_one (n := Cell μ) (R := R) using 2
  ext k j
  simp only [Matrix.of_apply, ChartBasis.phi_apply]
  rw [ChartBasis.ev_cellMono_mulVec]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

section InputPair
variable (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "M" => (MvPolynomial (Cell μ × Fin 2) R ⧸ orderedSpectrumFibreIdeal μ (Cell μ) p₁)
local notation "N" => (MvPolynomial (Cell ν × Fin 2) R ⧸ orderedSpectrumFibreIdeal ν (Cell ν) p₂)
local notation "K" => orderedSpectrumFibreProductIdeal (Cell μ) (Cell ν) p₁ p₂

/-- On a family from the reduced input charts, an output relation lying in
the ordered product also lies in both plane ideals when read in the output
plane. Each ordered block recovers the plane ideal at a chosen label. The
unit functional for the other block makes tensoring that label with one
injective even over a nonreduced base. -/
theorem chartFamilyIdeal_le_inf_of_orderedFamily_containment
    (p : ChartRing lam →ₐ[ℂ] R) (i : Cell μ) (j : Cell ν)
    (hp₁ : (⊥ : Ideal (ChartRing μ)).radical ≤ RingHom.ker p₁.toRingHom)
    (hp₂ : (⊥ : Ideal (ChartRing ν)).radical ≤ RingHom.ker p₂.toRingHom)
    (hcon : orderedSpectrumFibreIdeal lam (Cell μ ⊕ Cell ν) p ≤ K) :
    (chartFamilyEquiv lam p).1 ≤ (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 := by
  let E := orderedSpectrumFibreProductQuotientEquiv (ι := Cell μ) (κ := Cell ν) p₁ p₂
  let ev (k : Cell μ ⊕ Cell ν) := E.toAlgHom.comp ((Ideal.Quotient.mkₐ R K).comp (rename (Prod.mk k)))
  have hL : ev (.inl i) = Algebra.TensorProduct.includeLeft.comp
      ((Ideal.Quotient.mkₐ R (orderedSpectrumFibreIdeal μ (Cell μ) p₁)).comp (rename (Prod.mk i))) := by
    apply MvPolynomial.algHom_ext
    intro d
    simp only [ev, E, AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    exact orderedSpectrumFibreProductQuotientEquiv_inl p₁ p₂ i d
  have hR : ev (.inr j) = Algebra.TensorProduct.includeRight.comp
      ((Ideal.Quotient.mkₐ R (orderedSpectrumFibreIdeal ν (Cell ν) p₂)).comp (rename (Prod.mk j))) := by
    apply MvPolynomial.algHom_ext
    intro d
    simp only [ev, E, AlgHom.comp_apply, rename_X, Ideal.Quotient.mkₐ_eq_mk]
    exact orderedSpectrumFibreProductQuotientEquiv_inr p₁ p₂ j d
  intro f hf
  have hz (k : Cell μ ⊕ Cell ν) : ev k f = 0 := by
    change E (Ideal.Quotient.mk K (rename (Prod.mk k) f)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hcon (chartFamilyIdeal_le_comap_orderedSpectrumFibreIdeal p k hf)), map_zero]
  constructor
  · rw [← comap_orderedSpectrumFibreIdeal_eq_on_family p₁ hp₁ i]
    change rename (Prod.mk i) f ∈ orderedSpectrumFibreIdeal μ (Cell μ) p₁
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    obtain ⟨ℓ,hℓ⟩ := exists_orderedFamily_unitFunctional p₂ hp₂ j
    have h := hz (.inl i)
    rw [hL] at h
    change (Ideal.Quotient.mk _ (rename (Prod.mk i) f) : M) ⊗ₜ[R] (1 : N) = 0 at h
    have h' := congrArg ((TensorProduct.rid R M).toLinearMap.comp (ℓ.lTensor M)) h
    simpa only [map_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, hℓ, one_smul] using h'
  · rw [← comap_orderedSpectrumFibreIdeal_eq_on_family p₂ hp₂ j]
    change rename (Prod.mk j) f ∈ orderedSpectrumFibreIdeal ν (Cell ν) p₂
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    obtain ⟨ℓ,hℓ⟩ := exists_orderedFamily_unitFunctional p₁ hp₁ i
    have h := hz (.inr j)
    rw [hR] at h
    change (1 : M) ⊗ₜ[R] (Ideal.Quotient.mk _ (rename (Prod.mk j) f) : N) = 0 at h
    have h' := congrArg ((TensorProduct.lid R N).toLinearMap.comp (ℓ.rTensor N)) h
    simpa only [map_zero, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, hℓ, one_smul] using h'

/-- For disjoint inputs of the prescribed total length over any complex
algebra, plane incidence already forces the output ideal to be their
intersection. The quotient map is surjective between finite free modules
of the same rank by the Chinese remainder theorem. -/
theorem chartFamilyIdeal_eq_inf_of_le (p : ChartRing lam →ₐ[ℂ] R)
    (e : Cell lam ≃ Cell μ ⊕ Cell ν)
    (hc : IsCoprime (chartFamilyEquiv μ p₁).1 (chartFamilyEquiv ν p₂).1)
    (h : (chartFamilyEquiv lam p).1 ≤ (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1) :
    (chartFamilyEquiv lam p).1 = (chartFamilyEquiv μ p₁).1 ⊓ (chartFamilyEquiv ν p₂).1 := by
  let b₁ := Module.Basis.mk (chartFamilyEquiv μ p₁).2.1 (chartFamilyEquiv μ p₁).2.2.ge
  let b₂ := Module.Basis.mk (chartFamilyEquiv ν p₂).2.1 (chartFamilyEquiv ν p₂).2.2.ge
  let b := Module.Basis.mk (chartFamilyEquiv lam p).2.1 (chartFamilyEquiv lam p).2.2.ge
  let crt := quotientInfAlgEquiv R _ _ hc
  let c := (b₁.prod b₂).map crt.symm.toLinearEquiv
  let t := Ideal.Quotient.factorₐ R h
  let := Module.Finite.of_basis c
  have hi := OrzechProperty.injective_of_surjective_of_injective (b.equiv c e).toLinearMap t.toLinearMap
    (b.equiv c e).injective (Ideal.Quotient.factor_surjective h)
  refine le_antisymm h fun f hf => Ideal.Quotient.eq_zero_iff_mem.mp (hi ?_)
  change t (Ideal.Quotient.mk _ f) = t 0
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hf

end InputPair
end
end UnionCorr.Isospectral
