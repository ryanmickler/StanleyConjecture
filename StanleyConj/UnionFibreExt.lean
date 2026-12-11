import StanleyConj.UnionIsospectralFibre
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Support of Ext between the two ordered fibres

In Appendix F, Theorem F.1, Step 2, the two ordered fibres can meet only
over the locus where the Hilbert–Chow cycles add. Haiman, Proposition 3.2.3
and Definition 3.2.4 (arXiv:math/0010246v2, p. 9), identifies their closed
points by enumerating the support cycle with local lengths. We prove both
directions of the intersection criterion and deduce vanishing of the ambient
module Ext groups in all degrees outside this locus.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

variable {μ ν lam : YoungDiagram} {ι κ : Type*} [Fintype ι] [Fintype κ]

section GeometricCycle
variable {F : Type*} [Field F] [IsAlgClosed F] [Algebra ℂ F]

/-- The support cycle of a chart over an algebraically closed complex extension
field, with the local multiplicities of the plane quotient.
Its sums of evaluations are characterized by the multiplication traces. -/
def chartSupportCycle (p : ChartRing μ →ₐ[ℂ] F) : Multiset (Fin 2 → F) :=
  Finset.univ.val.map (exists_orderedTrace (chartHomEquiv μ p).2).choose

/-- Summing a plane polynomial over the support cycle, with multiplicities, computes its
multiplication trace in the chart quotient. These sums determine the cycle uniquely. -/
theorem sum_eval_chartSupportCycle (p : ChartRing μ →ₐ[ℂ] F) (f : MvPolynomial (Fin 2) F) :
    ((chartSupportCycle p).map fun P => eval P f).sum =
      (ChartBasis.ev (chartHomEquiv μ p).2 f).trace := by
  rw [(exists_orderedTrace (chartHomEquiv μ p).2).choose_spec f, Finset.sum_eq_multiset_sum]
  simp [chartSupportCycle]

end GeometricCycle

/-- A tuple lies on the output fibre exactly when summing over its labels gives every
multiplication trace. -/
private theorem le_ker_iff_trace (p : ChartRing μ →ₐ[ℂ] ℂ) (P : ι → Fin 2 → ℂ) :
    orderedSpectrumFibreIdeal μ ι p ≤ RingHom.ker (aeval fun v : ι × Fin 2 => P v.1 v.2).toRingHom ↔
      ∀ f, (ChartBasis.ev (chartHomEquiv μ p).2 f).trace = ∑ i, eval (P i) f :=
  (orderedSpectrumFibreIdeal_le_ker_iff p P).trans
    ((hasOrderedSpectrum_pointIdeal_iff (chartHomEquiv μ p).2 P).trans
      (charpoly_eq_iff_trace_eq _ P))

/-- An ordered tuple lies on the product fibre precisely when each block satisfies the trace
equations of its own input quotient. -/
private theorem product_le_ker_iff_trace (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (P : (ι ⊕ κ) → Fin 2 → ℂ) :
    orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ≤
        RingHom.ker (aeval fun v : (ι ⊕ κ) × Fin 2 => P v.1 v.2).toRingHom ↔
      (∀ f, (ChartBasis.ev (chartHomEquiv μ p₁).2 f).trace = ∑ i, eval (P (.inl i)) f) ∧
      (∀ f, (ChartBasis.ev (chartHomEquiv ν p₂).2 f).trace = ∑ j, eval (P (.inr j)) f) := by
  let t := aeval (R := ℂ) (fun v : (ι ⊕ κ) × Fin 2 => P v.1 v.2)
  rw [orderedSpectrumFibreProductIdeal, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
  change (orderedSpectrumFibreIdeal μ ι p₁ ≤ RingHom.ker (t.comp (rename (fun v => (Sum.inl v.1, v.2)))).toRingHom ∧
          orderedSpectrumFibreIdeal ν κ p₂ ≤ RingHom.ker (t.comp (rename (fun v => (Sum.inr v.1, v.2)))).toRingHom) ↔ _
  simp only [t, aeval_comp_rename]
  exact and_congr (le_ker_iff_trace p₁ (P ∘ Sum.inl)) (le_ker_iff_trace p₂ (P ∘ Sum.inr))

/-- The scheme-theoretic intersection of the two fibres is nonempty exactly
when the output cycle is the sum of the input cycles, with multiplicities. -/
theorem orderedFibre_sup_ne_top_iff_cycle_add (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν)) :
    orderedSpectrumFibreIdeal lam (ι ⊕ κ) p ⊔ orderedSpectrumFibreProductIdeal ι κ p₁ p₂ ≠ ⊤ ↔
      chartSupportCycle p = chartSupportCycle p₁ + chartSupportCycle p₂ := by
  let I := orderedSpectrumFibreIdeal lam (ι ⊕ κ) p
  let J := orderedSpectrumFibreProductIdeal ι κ p₁ p₂
  change I ⊔ J ≠ ⊤ ↔ _
  constructor
  · intro h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (I ⊔ J) h
    obtain ⟨z, rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
    let P (i : ι ⊕ κ) (d : Fin 2) := z (i, d)
    have hz : I ⊔ J ≤ RingHom.ker (aeval z).toRingHom :=
      fun f hf => (mem_vanishingIdeal_singleton_iff z f).mp (hle hf)
    have hP := (le_ker_iff_trace p P).mp (le_sup_left.trans hz)
    obtain ⟨hL, hR⟩ := (product_le_ker_iff_trace p₁ p₂ P).mp (le_sup_right.trans hz)
    apply cycle_eq_of_sum_eval_eq
    intro f
    rw [Multiset.map_add, Multiset.sum_add, sum_eval_chartSupportCycle, sum_eval_chartSupportCycle,
      sum_eval_chartSupportCycle, hP, hL, hR, Fintype.sum_sum_type]
  · intro h
    obtain ⟨P, hP⟩ := exists_orderedTrace_of_card p₁ hι
    obtain ⟨Q, hQ⟩ := exists_orderedTrace_of_card p₂ hκ
    let T := Sum.elim P Q
    let t := aeval (R := ℂ) (fun v : (ι ⊕ κ) × Fin 2 => T v.1 v.2)
    apply ne_top_of_le_ne_top (RingHom.ker_isPrime t.toRingHom).ne_top
    apply sup_le
    · apply (le_ker_iff_trace p T).mpr
      intro f
      rw [← sum_eval_chartSupportCycle, h, Multiset.map_add, Multiset.sum_add,
        sum_eval_chartSupportCycle, sum_eval_chartSupportCycle, hP, hQ, Fintype.sum_sum_type]
      rfl
    · exact (product_le_ker_iff_trace p₁ p₂ T).mpr ⟨hP, hQ⟩

open CategoryTheory CategoryTheory.Abelian

/-- For comaximal ideals all Ext groups of the quotient modules vanish.
Multiplication by an element of either ideal acts by zero, using the action on
the source or the target respectively. -/
theorem subsingleton_ext_quotients_of_sup_eq_top {R : Type*} [CommRing R] (I J : Ideal R)
    (h : I ⊔ J = ⊤) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ I)) (ModuleCat.of R (R ⧸ J)) n) := by
  let M := ModuleCat.of R (R ⧸ I)
  let N := ModuleCat.of R (R ⧸ J)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  have hz (K : Ideal R) (r : R) (hr : r ∈ K) : r • 𝟙 (ModuleCat.of R (R ⧸ K)) = 0 := by
    rw [← ModuleCat.lsmul_eq_smul_id]
    apply ConcreteCategory.hom_ext
    intro x
    change r • x = 0
    have hann : r ∈ Module.annihilator R (R ⧸ K) := by rwa [Ideal.annihilator_quotient]
    exact Module.mem_annihilator.mp hann x
  apply subsingleton_of_forall_eq 0
  intro x
  have hax : a • x = (Ext.mk₀ (a • 𝟙 M)).comp x (zero_add n) := by simp [Ext.mk₀_smul]
  have hbx := Ext.smul_eq_comp_mk₀ x b
  change b • x = x.comp (Ext.mk₀ (b • 𝟙 N)) _ at hbx
  calc
    x = (a + b) • x := by rw [hab, one_smul]
    _ = 0 := by rw [add_smul, hax, hbx, hz I a ha, hz J b hb]; simp

/-- If the output cycle differs from the sum of the two input cycles, all ambient Ext
groups from the output fibre ring to the product fibre ring vanish. With one label
per input box the two fibre ideals are then comaximal. This is the support implication
in Appendix F.1, Step 2. -/
theorem subsingleton_orderedFibreExt_of_cycle_ne (p : ChartRing lam →ₐ[ℂ] ℂ)
    (p₁ : ChartRing μ →ₐ[ℂ] ℂ) (p₂ : ChartRing ν →ₐ[ℂ] ℂ)
    (hι : Fintype.card ι = Fintype.card (Cell μ)) (hκ : Fintype.card κ = Fintype.card (Cell ν))
    (h : chartSupportCycle p ≠ chartSupportCycle p₁ + chartSupportCycle p₂) (n : ℕ) :
    let A := MvPolynomial ((ι ⊕ κ) × Fin 2) ℂ
    Subsingleton (Ext (ModuleCat.of A (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p))
      (ModuleCat.of A (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)) n) :=
  subsingleton_ext_quotients_of_sup_eq_top _ _
    (not_ne_iff.mp (fun hne => h ((orderedFibre_sup_ne_top_iff_cycle_add p p₁ p₂ hι hκ).mp hne))) n

end
end UnionCorr.Isospectral
