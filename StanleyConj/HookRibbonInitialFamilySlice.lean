import StanleyConj.HookRibbonInitialWeightFamily

/-!
# The equations at the zero parameter are least-weight forms

Codex, `bdd_circular_loops.md` §3 (3) at 52e4bc7 (unpublished). Each
weight n component after setting the parameter to zero comes from the
grade n relation at parameter one. The argument applies to the full
vanishing ideal of the punctured family.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset MvPolynomial

variable {E : Type} [Fintype E] {Y : Set (E → ℂ)} {w : E → ℕ}
  {f : MvPolynomial (Option E) ℂ}

/-- At the zero parameter precisely the terms with no parameter
factor remain. -/
theorem atParameterZero_monomial (e : Option E →₀ ℕ) (r : ℂ) :
    atParameterZero E (monomial e r) = if e none = 0 then monomial e.some r else 0 := by
  apply MvPolynomial.funext
  intro x
  rw [← aeval_eq_eval,eval_atParameterZero,aeval_eq_eval,eval_monomial,
    Finsupp.prod_pow,Fintype.prod_option]
  by_cases he : e none = 0
  · rw [ite_eq_left he,he,pow_zero,one_mul,aeval_eq_eval,eval_monomial,Finsupp.prod_pow]
    rfl
  · rw [ite_eq_right he,map_zero,show overZero x none = 0 from rfl,zero_pow he,zero_mul,mul_zero]

omit [Fintype E] in
/-- The grade n polynomial has no terms of weight below n. -/
theorem familyGrade_min (w : E → ℕ) (n : ℕ) (f : MvPolynomial (Option E) ℂ)
    (d) (hd : d ∈ (familyGrade w n f).support) : n ≤ Finsupp.weight w d := by
  classical
  by_contra! h
  apply mem_support_iff.mp hd
  rw [familyGrade,coeff_sum]
  apply sum_eq_zero
  intro e he
  have hne : e.some ≠ d := by
    intro hh
    have hb := (mem_filter.mp he).2
    rw [hh] at hb
    omega
  simp [coeff_monomial,hne]

/-- At weight n, specialization of the entire polynomial coincides
with the lowest possible part of its grade n relation. -/
theorem weightPiece_atParameterZero (w : E → ℕ) (n : ℕ) (f : MvPolynomial (Option E) ℂ) :
    weightPiece w n (atParameterZero E f) = weightPiece w n (familyGrade w n f) := by
  classical
  ext d
  rw [coeff_weightPiece,coeff_weightPiece]
  by_cases hd : Finsupp.weight w d = n
  · rw [ite_eq_left hd,ite_eq_left hd]
    conv => lhs; rw [f.as_sum]
    rw [map_sum,coeff_sum,familyGrade,coeff_sum,sum_filter]
    apply sum_congr rfl
    intro e _
    rw [atParameterZero_monomial]
    by_cases he : e.some = d
    · rw [he,hd]
      by_cases h : e none = 0 <;> simp [h]
    · split_ifs <;> simp [coeff_monomial,he]
  · rw [ite_eq_right hd,ite_eq_right hd]

omit [Fintype E] in
/-- If each weight layer belongs to the ideal then the polynomial
does. Only weights attained in its finite support are needed. -/
theorem mem_of_weightPieces {I : Ideal (MvPolynomial E ℂ)} {g : MvPolynomial E ℂ}
    (h : ∀ n, weightPiece w n g ∈ I) : g ∈ I := by
  classical
  have he : g = ∑ n ∈ g.support.image (Finsupp.weight w), weightPiece w n g := by
    ext d
    rw [coeff_sum,sum_eq_single (Finsupp.weight w d)]
    · simp [coeff_weightPiece]
    · intro n _ hn
      simp [coeff_weightPiece,Ne.symm hn]
    · intro hn
      have hh : d ∉ g.support := fun hd => hn (mem_image_of_mem _ hd)
      simp [coeff_weightPiece,notMem_support_iff.mp hh]
  rw [he]
  exact I.sum_mem fun n _ => h n

/-- The specialization belongs to the least-weight ideal itself.
In particular the conclusion holds before taking a radical. -/
theorem atParameterZero_mem_leastWeightIdeal
    (hf : f ∈ vanishingIdeal ℂ (puncturedFamily w Y)) :
    atParameterZero E f ∈ leastWeightIdeal w (vanishingIdeal ℂ Y) := by
  apply mem_of_weightPieces (w := w)
  intro n
  rw [weightPiece_atParameterZero]
  exact weightPiece_mem_leastWeightIdeal (familyGrade_mem hf n) (familyGrade_min w n f)

/-- Every point of the weight limit lies over zero on the closure
of the punctured family. -/
theorem overZero_mem_familyClosure {x : E → ℂ} (hx : x ∈ weightLimit w Y) :
    overZero x ∈ zeroLocus ℂ (vanishingIdeal ℂ (puncturedFamily w Y)) := by
  rw [← zeroLocus_leastWeightIdeal] at hx
  apply mem_zeroLocus_iff.mpr
  intro g hg
  rw [← eval_atParameterZero]
  exact mem_zeroLocus_iff.mp hx _ (atParameterZero_mem_leastWeightIdeal hg)

end SymFun.HookRibbon.Circular
