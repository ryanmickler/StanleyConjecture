import StanleyConj.HookRibbonNodalGraphTest
import StanleyConj.HookRibbonNodalEquivariant
import StanleyConj.WGAChartTC

/-!
# The two parametrizations at the skew point

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §3, (9). We index both sets of
conjugates by the same unit matrix on hook cells. The matrix coordinates
are translated by the skew point before taking any linear parts.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.Window UnionCorr.WGA MvPolynomial

variable {a b : ℕ} {ν lam : YoungDiagram}

/-- The origin for the matrix calculation, with both pivots and
both triangular changes zero. -/
def center (ι : Skew ν lam ≃ Fin (a+b+1)) : ModelIdx a b → ℂ :=
  Sum.elim (yPoint ι) 0

/-- A conjugation on cells followed by the chosen ordering of cells. -/
def ordered (h : Cell (hookShape a b) ≃ Fin (a+b+1)) (P M : HookMat a b) :=
  (P * M * P⁻¹).submatrix h.symm h.symm

/-- A point of the matrix parametrization in the chosen ordering. -/
def orderedPoint (h : Cell (hookShape a b) ≃ Fin (a+b+1)) (P : HookMat a b)
    (r : Param a b → ℂ) : ModelIdx a b → ℂ :=
  Sum.elim (pointOf (ordered h P (dataOf r).matX) (ordered h P (dataOf r).matY)
    (dataOf r).U (dataOf r).V) (changesOf r)

/-- Reindexing the target basis of a rectangular change of basis
identifies its point with a conjugate by an invertible square matrix. -/
theorem orderedPoint_eq (h : Cell (hookShape a b) ≃ Fin (a+b+1)) (P : HookMat a b)
    (r : Param a b → ℂ) :
    orderedPoint h P r =
      modelPoint (P.submatrix h.symm id) ((P⁻¹).submatrix id h.symm)
        (dataOf r) (changesOf r) := by
  have he (M : HookMat a b) :
      P.submatrix h.symm id * M * (P⁻¹).submatrix id h.symm = ordered h P M := by
    rw [ordered, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id]
    rfl
  rw [orderedPoint, modelPoint, he, he]

/-- The conjugation test in square basis coordinates. -/
theorem modelIdeal_iff_ordered (h : Cell (hookShape a b) ≃ Fin (a+b+1))
    (f : Pol (ModelIdx a b)) :
    f ∈ modelIdeal a b ↔
      ∀ P : HookMat a b, IsUnit P → ∀ r, eval (orderedPoint h P r) f = 0 := by
  rw [mem_modelIdeal_iff]
  constructor
  · intro hf P hP r
    rw [orderedPoint_eq]
    apply hf
    · rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
      ext i j
      simp [Matrix.one_apply]
    · rw [Matrix.submatrix_mul_equiv,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP)]
      rfl
  · intro hf T S hTS hST D w
    let P := T.submatrix h id
    let Q := S.submatrix id h
    have hPQ : P * Q = 1 := by
      rw [show P * Q = (T * S).submatrix h h from
        (Matrix.submatrix_mul T S h id h Function.bijective_id).symm, hTS]
      ext i j
      simp [Matrix.one_apply]
    have hP : IsUnit P := isUnit_iff_exists_inv.mpr ⟨Q,hPQ⟩
    have hinv : P⁻¹ = Q := by
      rw [← Matrix.one_mul Q, ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP),
        Matrix.mul_assoc, hPQ, Matrix.mul_one]
    have he := hf P hP (params D w)
    rw [orderedPoint_eq, hinv, dataOf_params, changesOf_params,
      show P.submatrix h.symm id = T by ext; simp [P],
      show Q.submatrix id h.symm = S by ext; simp [Q]] at he
    exact he

variable (e : Cell (hookShape a b) ≃ Skew ν lam) (ι : Skew ν lam ≃ Fin (a+b+1))

/-- The parametrized matrix coordinates used for the cone at the
skew point, with the point subtracted. -/
def modelAt (P : HookMat a b) (r : Param a b → ℂ) : ModelIdx a b → ℂ :=
  orderedPoint (e.trans ι) P r - center ι

/-- Polynomial membership before taking the tangent cone of the
translated model is exactly vanishing on the translated parametrization. -/
theorem modelAt_iff (f : Pol (ModelIdx a b)) :
    f ∈ (modelIdeal a b).map (transl (center ι)) ↔
      ∀ P : HookMat a b, IsUnit P → ∀ r, eval (modelAt e ι P r) f = 0 := by
  rw [ChartNum.mem_map_transl_iff, modelIdeal_iff_ordered (e.trans ι)]
  simp only [ChartNum.eval_transl, modelAt, sub_eq_add_neg]
  rfl

/-- Evaluation of the cleared fraction when the denominator is one.
The degree bound is the one required by the tangent-cone comparison. -/
theorem eval_polyFrac {σ τ : Type} (N : τ → Pol σ) (k : ℕ)
    (f : Pol τ) (hk : f.totalDegree ≤ k) (y : σ → ℂ) :
    eval y (homFrac N 1 k f) = eval (eval y ∘ N) f := by
  rw [eval_homFrac _ _ _ _ hk y (by simp)]
  simp [Function.comp_def]

/-- To compare the two tangent cones it suffices to give origin-preserving
polynomial substitutions in both directions matching the parametrized
points, and verify the plane grading on the map to graph coordinates. -/
theorem matrixComparison_of_paired
    (N : ModelIdx a b → Pol (GraphIdx ν lam a b))
    (L : GraphIdx ν lam a b → Pol (ModelIdx a b))
    (hN : ∀ i, constantCoeff (N i) = 0) (hL : ∀ i, constantCoeff (L i) = 0)
    (hn : ∀ P : HookMat a b, IsUnit P → ∀ r, eval (graphAt e P r) ∘ N = modelAt e ι P r)
    (hl : ∀ P : HookMat a b, IsUnit P → ∀ r, eval (modelAt e ι P r) ∘ L = graphAt e P r)
    (hg : ∀ i, IsWeightedHomogeneous (chartWeights ι) (L i) (graphWt a b ν lam i)) :
    MatrixComparison a b ν lam ι := by
  let I := graphIdeal ν lam a b
  let J := (modelIdeal a b).map (transl (center ι))
  have hfor (g : Pol (ModelIdx a b)) (h : g ∈ J) :
      ∃ u, constantCoeff u ≠ 0 ∧ u * homFrac N 1 g.totalDegree g ∈ I := by
    apply graphIdeal_of_graphAt e
    intro P hP r
    rw [eval_polyFrac _ _ _ le_rfl, hn P hP]
    exact (modelAt_iff e ι g).mp h P hP r
  have hback (f : Pol (GraphIdx ν lam a b)) (h : f ∈ I) :
      ∃ u, constantCoeff u ≠ 0 ∧ u * homFrac L 1 f.totalDegree f ∈ J := by
    refine ⟨1, by simp, ?_⟩
    rw [one_mul]
    apply (modelAt_iff e ι _).mpr
    intro P hP r
    rw [eval_polyFrac _ _ _ le_rfl, hl P hP]
    exact eval_graphAt e P hP f h r
  suffices ∃ φ : (Pol _ ⧸ tangentConeIdeal I) ≃ₐ[ℂ] (Pol _ ⧸ tangentConeIdeal J),
      ∀ i, φ (Ideal.Quotient.mk _ (X i)) =
        Ideal.Quotient.mk _ (homogeneousComponent 1 (L i)) by
    obtain ⟨φ,hφ⟩ := this
    exact ⟨φ, fun i => ⟨_, ChartNum.homogeneousComponent_one_refine _ (hg i), hφ i⟩⟩
  apply tcEquiv_of_fracMaps I J N 1 L 1 (by simp) (by simp) hN hL hfor hback
  · intro i
    refine ⟨(L i).totalDegree,le_rfl,by simp,?_⟩
    apply graphIdeal_of_graphAt e
    intro P hP r
    rw [map_sub, _root_.map_mul, eval_X, eval_polyFrac _ _ _ le_rfl,
      eval_polyFrac _ _ _ (by simp), hn P hP, map_one, mul_one]
    exact sub_eq_zero.mpr (congrFun (hl P hP r) i)
  · intro i
    refine ⟨(N i).totalDegree,le_rfl,by simp,1,by simp,?_⟩
    rw [one_mul]
    apply (modelAt_iff e ι _).mpr
    intro P hP r
    rw [map_sub, _root_.map_mul, eval_X, eval_polyFrac _ _ _ le_rfl,
      eval_polyFrac _ _ _ (by simp), hl P hP, map_one, mul_one]
    exact sub_eq_zero.mpr (congrFun (hn P hP r) i)

end SymFun.HookRibbon.Nodal
