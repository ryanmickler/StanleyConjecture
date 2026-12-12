import StanleyConj.UnionKernelSupport
import StanleyConj.UnionCycleLocus
import StanleyConj.UnionKernelContainment

/-!
# Cycle-addition equations on the affine kernel

A trace defect is a sum of ordered output and input relations. Thus the ordered
intersection lies over the cycle-addition scheme, including nilpotent test
families. When the input algebra is free of positive rank, these same equations
belong to the coefficient ideal defining containment. The geometric meaning of the traces is described by
[Haiman, Proposition 3.2.3](https://arxiv.org/pdf/math/0010246v2#page=9).
-/

open MvPolynomial

namespace UnionCorr.Isospectral
noncomputable section
variable {R : Type*} [CommRing R] [Algebra ℂ R] {μ ν lam : YoungDiagram}
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable (p : ChartRing lam →ₐ[ℂ] R) (p₁ : ChartRing μ →ₐ[ℂ] R) (p₂ : ChartRing ν →ₐ[ℂ] R)
local notation "A" => MvPolynomial ((ι ⊕ κ) × Fin 2) R
local notation "I" => orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
local notation "J" => orderedSpectrumFibreProductIdeal ι κ p₁ p₂
/-- The multiplication trace of a monic plane monomial on a chart family. -/
private abbrev monoTrace {ρ : YoungDiagram} (q : ChartRing ρ →ₐ[ℂ] R) (d : Fin 2 →₀ ℕ) :=
  (ChartBasis.ev (chartHomEquiv _ q).2 (monomial d (1 : R))).trace

omit [Algebra ℂ R] in
/-- A multisymmetric power sum of the combined labels is the sum of the two
block power sums, each included through its own set of variables. -/
private theorem powerSum_blocks (d : Fin 2 →₀ ℕ) :
    (multisymmetricPowerSum (ι := ι ⊕ κ) R d).val =
      rename (fun v : ι × Fin 2 => (Sum.inl v.1, v.2)) (multisymmetricPowerSum (ι := ι) R d).val +
      rename (fun v : κ × Fin 2 => (Sum.inr v.1, v.2)) (multisymmetricPowerSum (ι := κ) R d).val := by
  simp only [multisymmetricPowerSum, Fintype.sum_sum_type, labelledMonomial, map_sum, rename_rename]
  rfl

/-- Over every affine complex base, the difference between the output monomial
trace and the sum of the input traces lies in the sum of the two ordered
ideals, as a constant polynomial. It therefore vanishes scheme-theoretically
on the intersection even for nonreduced test families. -/
theorem trace_sub_add_mem_orderedFibre_sup (d : Fin 2 →₀ ℕ) :
    C (monoTrace p d - (monoTrace p₁ d + monoTrace p₂ d)) ∈ I ⊔ J := by
  let P₁ := (multisymmetricPowerSum (ι := ι) R d).val
  let P₂ := (multisymmetricPowerSum (ι := κ) R d).val
  let P := (multisymmetricPowerSum (ι := ι ⊕ κ) R d).val
  let l : MvPolynomial (ι × Fin 2) R →ₐ[R] A := rename (fun v => (Sum.inl v.1, v.2))
  let r : MvPolynomial (κ × Fin 2) R →ₐ[R] A := rename (fun v => (Sum.inr v.1, v.2))
  have hL : l (P₁ - C (monoTrace p₁ d)) ∈ J :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem l (Ideal.Quotient.eq.mp (orderedSpectrumFibre_powerSum_eq_trace p₁ d)))
  have hR : r (P₂ - C (monoTrace p₂ d)) ∈ J :=
    Ideal.mem_sup_right (Ideal.mem_map_of_mem r (Ideal.Quotient.eq.mp (orderedSpectrumFibre_powerSum_eq_trace p₂ d)))
  have hO : P - C (monoTrace p d) ∈ I := Ideal.Quotient.eq.mp (orderedSpectrumFibre_powerSum_eq_trace p d)
  have h := (I ⊔ J).sub_mem (Ideal.mem_sup_right ((J).add_mem hL hR)) (Ideal.mem_sup_left hO)
  rw [map_sub, map_sub, show P = l (P₁) + r (P₂) from powerSum_blocks d] at h
  simp only [l, r, rename_C] at h
  convert h using 1
  rw [map_sub, map_add]
  ring

/-- The triple-chart equations for Hilbert–Chow cycle addition vanish in the
scheme-theoretic intersection of the ordered output and input product. This
ideal inclusion tracks all traces of plane polynomials, with multiplicity. -/
theorem map_cycleAdditionIdeal_le_orderedFibre_sup :
    (cycleAdditionIdeal μ ν lam).map ((C : R →+* A).comp (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom) ≤ I ⊔ J := by
  rw [Ideal.map_le_iff_le_comap, cycleAdditionIdeal, Ideal.span_le]
  rintro _ ⟨f, rfl⟩
  let tr (ρ : YoungDiagram) (q : ChartRing ρ →ₐ[ℂ] R) (f : Plane) :=
    aeval (R := ℂ) (chartHomEquiv ρ q).1 (chartTracePolynomial ρ f)
  change C (aeval (R := ℂ) (tripleFamilyCoordinates p p₁ p₂) _) ∈ I ⊔ J
  simp only [map_sub, map_add, aeval_rename]
  rw [← map_add (C : R →+* A), ← map_sub (C : R →+* A)]
  change C (tr lam p f - (tr μ p₁ f + tr ν p₂ f)) ∈ I ⊔ J
  have hm (ρ : YoungDiagram) (q : ChartRing ρ →ₐ[ℂ] R) (d : Fin 2 →₀ ℕ) (a : ℂ) :
      tr ρ q (monomial d a) = algebraMap ℂ R a * monoTrace q d := by
    exact aeval_chartTracePolynomial_monomial ρ q d a
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [hm, hm, hm, ← mul_add, ← mul_sub, map_mul]
    exact (I ⊔ J).mul_mem_left _ (trace_sub_add_mem_orderedFibre_sup p p₁ p₂ d)
  | add f g hf hg =>
    have ha (ρ : YoungDiagram) (q : ChartRing ρ →ₐ[ℂ] R) : tr ρ q (f+g) = tr ρ q f + tr ρ q g := by
      simp only [tr, chartTracePolynomial, map_add, ChartBasis.evalPair_add, Matrix.trace_add]
    rw [ha, ha, ha, show ∀ a b c d e f : R, (a+b)-((c+d)+(e+f)) = (a-(c+e))+(b-(d+f)) by intros; ring, map_add]
    exact (I ⊔ J).add_mem hf hg

/-- After pulling back to the base ring of a triple, the cycle-addition ideal
lies in the contraction of the sum of the two ordered ideals. This is the form
used to construct a null-homotopy for each equation. -/
theorem map_cycleAdditionIdeal_le_comap_orderedFibre_sup :
    (cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom ≤
      (I ⊔ J).comap (C : R →+* A) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  exact map_cycleAdditionIdeal_le_orderedFibre_sup p p₁ p₂

/-- If the ordered input product is free of positive rank, its containment
scheme maps to the cycle-addition locus, including along collisions. Applying
normalized trace to the scalar equations puts them in the coefficient ideal. -/
theorem map_cycleAdditionIdeal_le_orderedContainmentIdeal [Nontrivial R] [Module.Free R (A ⧸ J)]
    (hd : 0 < Module.finrank R (A ⧸ J)) :
    (cycleAdditionIdeal μ ν lam).map (aeval (tripleFamilyCoordinates p p₁ p₂)).toRingHom ≤
      orderedContainmentIdeal (ι := ι) (κ := κ) p p₁ p₂ :=
  (map_cycleAdditionIdeal_le_comap_orderedFibre_sup p p₁ p₂).trans
    (comap_orderedFibre_sup_le_containmentIdeal p p₁ p₂ hd)

end
end UnionCorr.Isospectral
