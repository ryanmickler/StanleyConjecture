import StanleyConj.HookRibbonNodalEtaleCriterion
import StanleyConj.HookRibbonNodalChart

/-!
# From a split chart differential to formal étaleness

For §2 of Codex, `bdd_hook_germ.md` at `52e4bc7`, the chosen linear
inverse gives a list of chart functions. Their differentials generate
after local base change because each chart coordinate agrees with a
polynomial in the list up to second order. On the parameter side the
resulting differentials agree with the coordinate basis modulo the
maximal ideal.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open MvPolynomial UnionCorr UnionCorr.WGA UnionCorr.StairTC
open IsLocalRing KaehlerDifferential TensorProduct

namespace LinearChart

variable {σ τ : Type} {J : Ideal (Pol σ)} (E : LinearChart J τ)
variable [Fintype σ] [DecidableEq σ]

/-- The opposite composite is the identity modulo the chart equations
and terms of order at least two, on every polynomial. -/
theorem section_error (f : Pol σ) : f - E.G (E.L f) ∈ J ⊔ degGe 2 := by
  apply sub_algHom_mem _ (E.G.comp E.L) _ f
  intro i
  exact (mem_sup_degGe_succ_iff J ((isHomogeneous_X ℂ i).sub
    (homogeneous _ E.section_linear (E.linear i)))).mpr (E.defect i)

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra A B] [IsLocalRing B]

/-- The inverse linear forms generate the pulled-back cotangent fibre
for any local base change taking the closed point to the origin. -/
theorem generators (q : Pol σ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (hJ : ∀ g ∈ J, q g = 0)
    (h₀ : ∀ f ∈ ptIdeal (0 : σ → ℂ), algebraMap A B (q f) ∈ maximalIdeal B) (x : A) :
    Local.dBase A B x ∈ Submodule.span B
      (Set.range (Local.dBase A B ∘ fun j => q (E.G (X j)))) ⊔
        Local.higher B (B ⊗[A] Ω[A⁄ℂ]) := by
  obtain ⟨f,rfl⟩ := hq x
  obtain ⟨g,hg,t,ht,he⟩ := Submodule.mem_sup.mp (E.section_error f)
  have hf : q f = q (E.G (E.L f)) + q t := by
    apply sub_eq_iff_eq_add'.mp
    rw [← map_sub, ← he, map_add, hJ g hg, zero_add]
  rw [hf, Local.dBase_add]
  refine Submodule.mem_sup.mpr ⟨_,?_,_,?_,rfl⟩
  · have heq : q.comp E.G = aeval (fun j => q (E.G (X j))) :=
      MvPolynomial.aeval_unique (q.comp E.G)
    rw [← AlgHom.comp_apply, heq]
    exact Local.dBase_aeval _ _
  · exact Local.dBase_square q.toRingHom _ h₀ (Cor44Init.degGe_le_ptIdeal_pow 2 ht)

variable [Algebra ℂ B] [IsScalarTower ℂ A B] [Algebra.FiniteType ℂ A]
    [IsNoetherianRing B] [Algebra.FormallySmooth ℂ B] [Fintype τ]

/-- Local criterion for a parametrization. The target is a local
formally smooth algebra with the indicated differential basis. It
suffices to check agreement of the coordinates modulo the square
of the maximal ideal. -/
theorem formallyEtale (q : Pol σ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (hJ : ∀ g ∈ J, q g = 0) (l : Pol τ →ₐ[ℂ] B)
    (hl : ∀ f ∈ ptIdeal (0 : τ → ℂ), l f ∈ maximalIdeal B)
    (b : Module.Basis τ B Ω[B⁄ℂ]) (hb : ∀ j, b j = D ℂ B (l (X j)))
    (hF : ∀ i, algebraMap A B (q (X i)) - l (E.L (X i)) ∈ maximalIdeal B ^ 2) :
    Algebra.FormallyEtale A B := by
  let π := Ideal.Quotient.mkₐ ℂ (maximalIdeal B ^ 2)
  have heq : π.comp ((IsScalarTower.toAlgHom ℂ A B).comp q) = π.comp (l.comp E.L) := by
    apply MvPolynomial.algHom_ext
    intro i
    exact Ideal.Quotient.eq.mpr (hF i)
  have he (f : Pol σ) : algebraMap A B (q f) - l (E.L f) ∈ maximalIdeal B ^ 2 :=
    Ideal.Quotient.eq.mp (DFunLike.congr_fun heq f)
  have h₀ : ∀ f ∈ ptIdeal (0 : σ → ℂ), algebraMap A B (q f) ∈ maximalIdeal B := by
    intro f hf
    rw [mem_ptIdeal, eval_zero] at hf
    have hf' := algHom_mem_degGe E.L (fun i => constantCoeff_of_mem_degGe_one
      (mem_degGe_of_isHomogeneous (E.linear i))) (mem_degGe_one hf)
    have hm := hl _ (by rw [mem_ptIdeal, eval_zero]; exact constantCoeff_of_mem_degGe_one hf')
    have hh := Ideal.pow_le_self (by decide : 2 ≠ 0) (he f)
    simpa using add_mem hh hm
  apply Local.formallyEtale_of_generators b (fun j => q (E.G (X j))) (E.generators q hq hJ h₀)
  intro j
  have hj := he (E.G (X j))
  rw [E.split] at hj
  rw [hb, ← map_sub]
  exact Local.deriv_square hj

end LinearChart
end SymFun.HookRibbon.Nodal
