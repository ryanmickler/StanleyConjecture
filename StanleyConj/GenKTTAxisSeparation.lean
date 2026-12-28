import StanleyConj.GenKTTTheorem
import StanleyConj.GenConeCoords

/-!
# Separating the two factors by a change of vertical grading

A weight vector among the linear forms on a product may involve the variables of both factors, if
some of their weights coincide. This file removes the coincidences. Add an integer multiple `d` of
the dilation degree to the vertical weights of the second factor. The ideals of the two cones
remain homogeneous. Choose `d` so that no vertical weight of the second factor equals one of the
first. Then every linear weight vector involves the variables of one factor only
(`linearWeight_pure`), and subtracting `d` recovers its original weight. `GenKTTPureForms` applies
conjugacy with this auxiliary grading.
-/

noncomputable section
namespace UnionCorr.KTT
open MvPolynomial Geo

/-- The weight `(r, s, 1)`: horizontal weight `r`, vertical weight `s` and dilation degree one. -/
def linearWeight (r s : ℤ) : PlaneDegree := wt2 r s + Finsupp.single .deg 1

/-- The map on weights that adds `d` times the dilation degree to the vertical weight. -/
def verticalShift (d : ℤ) : PlaneDegree →+ PlaneDegree where
  toFun v := v + Finsupp.single .e2 (d * v .deg)
  map_zero' := by simp
  map_add' x y := by simp [mul_add,Finsupp.single_add]; abel

variable {σ τ : Type} [Fintype σ] [Fintype τ]
  {v : σ → PlaneDegree} {w : τ → PlaneDegree}

/-- There is an integer `d` such that, after adding `d` to the vertical weights of the second
set of variables, none of them equals a vertical weight of the first set. Finitely many values
of `d` are excluded. -/
theorem exists_separating_shift (v : σ → PlaneDegree) (w : τ → PlaneDegree)
    (hw : ∀ j, w j .deg = 1) :
    ∃ d : ℤ, ∀ i j, v i .e2 ≠ verticalShift d (w j) .e2 := by
  obtain ⟨d,hd⟩ := (Set.finite_range (fun p : σ × τ => v p.1 .e2 - w p.2 .e2)).exists_notMem
  refine ⟨d,fun i j h => hd ⟨(i,j),?_⟩⟩
  simp [verticalShift,hw] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

variable [DecidableEq σ] [DecidableEq τ]

omit [Fintype σ] [DecidableEq σ] in
/-- A coefficient at a single variable is zero unless the weights agree. -/
private theorem coeff_vanish {f : MvPolynomial σ ℂ} {u : PlaneDegree}
    (hf : f.IsWeightedHomogeneous v u) (i : σ) (h : v i ≠ u) :
    coeff (Finsupp.single i 1) f = 0 := by
  by_contra hn
  exact h (by simpa [Finsupp.weight_apply] using hf hn)

omit [DecidableEq σ] in
/-- A linear combination supported in a single weight has that weight. -/
private theorem sum_weight {u : PlaneDegree} (c : σ → ℂ)
    (h : ∀ i, c i ≠ 0 → v i = u) :
    (∑ i, C (c i) * X i).IsWeightedHomogeneous v u := by
  apply IsWeightedHomogeneous.sum
  intro i _
  rw [C_mul']
  by_cases he : c i = 0
  · rw [he,zero_smul]
    exact (weightedHomogeneousSubmodule ℂ v u).zero_mem
  rw [← h i he]
  exact (weightedHomogeneousSubmodule ℂ v (v i)).smul_mem _ (isWeightedHomogeneous_X ℂ v i)

/-- Let every variable have dilation degree one, and let `d` separate the vertical weights as
in `exists_separating_shift`. Let `f` be a polynomial in both sets of variables, homogeneous of
weight `(r, t, 1)` for the grading with the vertical weights of the second set shifted by `d`.
Then `f` involves only one set of variables. In the first set it has weight `(r, t, 1)`. In the
second set it has weight `(r, t - d, 1)` for the original grading. -/
theorem linearWeight_pure (hv : ∀ i, v i .deg = 1) (hw : ∀ j, w j .deg = 1)
    {d : ℤ} (hd : ∀ i j, v i .e2 ≠ verticalShift d (w j) .e2)
    {r t : ℤ} {f : MvPolynomial (σ ⊕ τ) ℂ}
    (hf : f.IsWeightedHomogeneous (Sum.elim v (fun j => verticalShift d (w j)))
      (linearWeight r t)) :
    (∃ p : MvPolynomial σ ℂ, p.IsWeightedHomogeneous v (linearWeight r t) ∧
      f = rename Sum.inl p) ∨
    (∃ q : MvPolynomial τ ℂ, q.IsWeightedHomogeneous w (linearWeight r (t-d)) ∧
      f = rename Sum.inr q) := by
  have h₁ : f.IsHomogeneous 1 := ConeCoords.isHomogeneous_one_of_isWeightedHomogeneous
    (by rintro (i|j); exact hv i; simp [verticalShift,hw]) hf (by simp [wt2,linearWeight])
  by_cases h : ∃ i, v i = linearWeight r t
  · obtain ⟨i,hi⟩ := h
    have hz (j : τ) : coeff (Finsupp.single (.inr j) 1) f = 0 :=
      coeff_vanish hf _ fun he => hd i j (congrArg (fun z : PlaneDegree => z .e2)
        (hi.trans he.symm))
    exact Or.inl ⟨_, sum_weight _ (fun i hn => by
      simpa [Finsupp.weight_apply] using hf hn), ConeCoords.eq_rename_inl_of_coeff_inr h₁ hz⟩
  · push Not at h
    have hz (i : σ) : coeff (Finsupp.single (.inl i) 1) f = 0 := coeff_vanish hf _ (h i)
    refine Or.inr ⟨∑ j, C (coeff (Finsupp.single (.inr j) 1) f) * X j, sum_weight _ ?_,?_⟩
    · intro j hn
      have he : verticalShift d (w j) = linearWeight r t := by
        simpa [Finsupp.weight_apply] using hf hn
      have e := congrArg (fun z : PlaneDegree => z .e1) he
      have e' := congrArg (fun z : PlaneDegree => z .e2) he
      simp [wt2,linearWeight,verticalShift,hw] at e e'
      ext b
      cases b <;> simp [wt2,linearWeight,e,hw]
      omega
    · conv_lhs => rw [LinCone.eq_sum_of_isHomogeneous_one h₁]
      rw [Fintype.sum_sum_type,map_sum]
      simp [hz]

end UnionCorr.KTT
