import StanleyConj.HookRibbonInitialCount
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite Hilbert comparisons without homogeneity

Codex, `bdd_circular_heights.md` §3 (last paragraph) at 52e4bc7, uses
equality of ordinary Hilbert functions to rule out additional leading
terms. We use the filtration through degree `n` and prove the count for
an arbitrary relation space and a degree-compatible order. In
particular, no homogeneous generation theorem for the contracted scheme
fibre is needed.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial
open scoped MonomialOrder

variable {E K : Type} [Field K]

/-- Ordinary degree is the first comparison of the order. -/
def DegreeFirst (m : MonomialOrder.{0,0} E) : Prop :=
  ∀ d e, d ≼[m] e → d.degree ≤ e.degree

/-- Cumulative Hilbert function of a space of polynomial relations.
Take the dimension of the image of all polynomials through degree `n`. -/
def filteredHilbert (V : Submodule K (MvPolynomial E K)) (n : ℕ) :=
  Module.finrank K ((restrictTotalDegree E K n).map V.mkQ)

/-- Every term of a relation is bounded in ordinary degree by the
degree of the leading exponent. -/
theorem DegreeFirst.term_le {m : MonomialOrder.{0,0} E} (h : DegreeFirst m)
    {f : MvPolynomial E K} {d : E →₀ ℕ} (hd : d ∈ f.support) :
    d.degree ≤ (m.degree f).degree :=
  h _ _ (m.le_degree hd)

variable [Finite E]

open Classical in
/-- Standard exponents of ordinary degree at most `n`. -/
def standardBall (m : MonomialOrder.{0,0} E) (V : Submodule K (MvPolynomial E K)) (n : ℕ) :=
  (degreeBall E n).filter fun d => ¬ ∃ f ∈ V, f ≠ 0 ∧ m.degree f = d

/-- The defining degree and leading-term tests for standard exponents. -/
theorem mem_standardBall {m : MonomialOrder.{0,0} E} {V : Submodule K (MvPolynomial E K)}
    {n : ℕ} {d : E →₀ ℕ} :
    d ∈ standardBall m V n ↔ d.degree ≤ n ∧ ¬ ∃ f ∈ V, f ≠ 0 ∧ m.degree f = d := by
  classical
  rw [standardBall, mem_filter, mem_degreeBall]

/-- Standard monomials are linearly independent in the quotient by
the relation space. A nonzero dependence would lead at a standard term. -/
theorem standardBall_linearIndependent (m : MonomialOrder.{0,0} E)
    (V : Submodule K (MvPolynomial E K)) (n : ℕ) :
    LinearIndependent K (fun d : standardBall m V n => V.mkQ (monomial d.1 1)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  let f := ∑ i : standardBall m V n, c i • monomial i.1 (1 : K)
  have hf : f ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simpa only [f, map_sum, map_smul] using hc
  have hz : f = 0 := by
    by_contra hn
    apply m.coeff_degree_ne_zero_iff.mpr hn
    change coeff (m.degree f) (∑ i : standardBall m V n, c i • monomial i.1 (1 : K)) = 0
    rw [coeff_sum]
    refine sum_eq_zero fun i _ => ?_
    have hi : i.1 ≠ m.degree f := fun e =>
      (mem_standardBall.mp i.2).2 ⟨f,hf,hn,e.symm⟩
    simp only [coeff_smul, coeff_monomial, ite_eq_right hi, smul_zero]
  have he := congrArg (coeff a.1) hz
  unfold f at he
  rw [coeff_sum] at he
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero, coeff_zero] at he
  rw [sum_eq_single a (fun b _ hb => ite_eq_right fun e => hb (Subtype.ext e))
    (fun hn => absurd (mem_univ a) hn), ite_eq_left rfl] at he
  exact he

/-- Division within the degree filtration. Standard monomials span
the filtered quotient even for a relation space that is not an ideal. -/
theorem DegreeFirst.span_standardBall {m : MonomialOrder.{0,0} E} (h : DegreeFirst m)
    (V : Submodule K (MvPolynomial E K)) (n : ℕ) :
    (restrictTotalDegree E K n).map V.mkQ =
      Submodule.span K (Set.range (fun d : standardBall m V n => V.mkQ (monomial d.1 1))) := by
  classical
  let W := Submodule.span K (Set.range
    (fun d : standardBall m V n => V.mkQ (monomial d.1 1)))
  have hexpand (f : MvPolynomial E K) :
      V.mkQ f = ∑ d ∈ f.support, coeff d f • V.mkQ (monomial d 1) := by
    conv_lhs => rw [← support_sum_monomial_coeff f]
    rw [map_sum]
    exact sum_congr rfl fun d _ => by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have hspan : ∀ c : m.syn, ∀ d, m.toSyn d = c → d.degree ≤ n → V.mkQ (monomial d 1) ∈ W := by
    intro c
    induction c using WellFoundedLT.induction with | ind c ih
    intro d he hd
    by_cases hs : d ∈ standardBall m V n
    · exact Submodule.subset_span ⟨⟨d,hs⟩,rfl⟩
    obtain ⟨f,hf,hn,rfl⟩ := not_not.mp (fun hg => hs (mem_standardBall.mpr ⟨hd,hg⟩))
    have hsum := hexpand f
    have hz : V.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hf
    rw [hz, ← add_sum_erase _ _ (m.degree_mem_support hn)] at hsum
    have hr : (∑ d ∈ f.support.erase (m.degree f), coeff d f • V.mkQ (monomial d 1)) ∈ W := by
      refine W.sum_mem fun d hh => W.smul_mem _ ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp hh
      apply ih _ _ d rfl ((h.term_le hm).trans hd)
      rw [← he]
      exact lt_of_le_of_ne (m.le_degree hm) (fun e => hne (m.toSyn.injective e))
    have hc := m.coeff_degree_ne_zero_iff.mpr hn
    have hneg := eq_neg_of_add_eq_zero_left hsum.symm
    have hb := W.smul_mem (coeff (m.degree f) f)⁻¹ (hneg.symm ▸ W.neg_mem hr :
      coeff (m.degree f) f • V.mkQ (monomial (m.degree f) 1) ∈ W)
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hb
  apply le_antisymm
  · rintro _ ⟨f,hf,rfl⟩
    rw [hexpand]
    exact W.sum_mem fun d hd => W.smul_mem _ (hspan _ d rfl (hf hd))
  · apply Submodule.span_le.mpr
    rintro _ ⟨d,rfl⟩
    refine ⟨monomial d.1 1, ?_, rfl⟩
    change monomial d.1 (1 : K) ∈ restrictTotalDegree E K n
    rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
    exact (mem_standardBall.mp d.2).1

/-- The cumulative Hilbert function counts the standard exponents for
every degree-compatible order. -/
theorem DegreeFirst.filteredHilbert_eq {m : MonomialOrder.{0,0} E} (h : DegreeFirst m)
    (V : Submodule K (MvPolynomial E K)) (n : ℕ) :
    filteredHilbert V n = (standardBall m V n).card := by
  rw [filteredHilbert, h.span_standardBall, finrank_span_eq_card
    (standardBall_linearIndependent m V n), Fintype.card_coe]

end SymFun.HookRibbon.Circular
