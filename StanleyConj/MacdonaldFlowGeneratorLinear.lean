import StanleyConj.MacdonaldFlowGeneratorBorder
import StanleyConj.WGAIdeal

/-!
# Linear equations on the annihilator graph

In the direction with fixed annihilator and fixed y matrix,
the variation a of x commutes with the skew y matrix B. The
second-column equation then gives a B^s = 0. These are the
linear equations used in §3 of
`879bab1:notes/macdonald_flow_tangent_cone.md`.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι]

omit [Fintype σ] [DecidableEq ι] in
/-- Product rule for the linear part of a matrix product at zero. -/
theorem linear_product (x : σ → ℂ) (M N : Matrix ι ι (MvPolynomial σ ℂ)) :
    (M*N).map (lin1 x) =
      M.map constantCoeff * N.map (lin1 x) + M.map (lin1 x) * N.map constantCoeff := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,lin1_sum,lin1_mul,sum_add_distrib,Matrix.add_apply]

omit [Fintype σ] in
/-- Every power of a matrix with zero variation has zero variation. -/
theorem linear_power_zero (x : σ → ℂ) {M : Matrix ι ι (MvPolynomial σ ℂ)}
    (hm : M.map (lin1 x) = 0) (k : ℕ) : (M^k).map (lin1 x) = 0 := by
  induction k with
  | zero =>
    ext i j
    rw [pow_zero,Matrix.map_apply,Matrix.one_apply]
    split
    · exact lin1_C x 1
    · exact lin1_zero x
  | succ k ih => rw [pow_succ,linear_product,ih,hm,Matrix.mul_zero,Matrix.zero_mul,add_zero]

variable {ν μ lam : YoungDiagram} {x : ACoord ν μ lam → ℂ}

/-- Matrix part of a direction on the framed chart. -/
def variation (x : ACoord ν μ lam → ℂ) (d : Dir) : Matrix (Skew ν lam) (Skew ν lam) ℂ :=
  fun i j => x (.inl (d,i,j))

/-- At zero the matrix is the monomial shift. -/
theorem constant_generic (ν μ lam : YoungDiagram) (d : Dir) :
    (generic ν μ lam d).map constantCoeff = skewMat ν lam d := by
  ext i j
  simp [generic]

/-- The linear part of the universal matrix is its variation. -/
theorem linear_generic (x : ACoord ν μ lam → ℂ) (d : Dir) :
    (generic ν μ lam d).map (lin1 x) = variation x d := by
  ext i j
  simp [generic,lin1_add,lin1_C,lin1_X,variation]

/-- A direction tangent to the graph induces a tangent vector of
the annihilator chart. -/
theorem chart_tangent (h : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0) :
    x ∘ Sum.inr ∈ tanSpace μ := by
  apply (tangentLinearParts μ _).mpr
  intro f hf
  have he : rename Sum.inr f ∈ Aideal ν μ lam := by
    intro z hz
    rw [aeval_eq_eval,eval_rename]
    exact eval_chartIdeal hz.2.2.1 f hf
  simpa only [lin1,← rename_homogeneousComponent,eval_rename] using h _ he

/-- Varying x with y fixed gives an endomorphism of the y-module.
The relation is obtained by differentiating commutation. -/
theorem variation_commutes (h : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0)
    (hy : variation x .y = 0) :
    variation x .x * skewMat ν lam .y = skewMat ν lam .y * variation x .x := by
  let A := generic ν μ lam .x
  let B := generic ν μ lam .y
  have he : (A*B).map (lin1 x) = (B*A).map (lin1 x) := by
    ext i j
    have hf : (A*B) i j - (B*A) i j ∈ Aideal ν μ lam := by
      intro z hz
      rw [aeval_eq_eval,map_sub,sub_eq_zero]
      change ((A*B).map (eval z)) i j = ((B*A).map (eval z)) i j
      rw [Matrix.map_mul,Matrix.map_mul]
      simp only [A,B,eval_generic,hz.1]
    exact sub_eq_zero.mp ((lin1_sub x _ _).symm.trans (h _ hf))
  simpa only [A,B,linear_product,constant_generic,linear_generic,hy,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero] using he

/-- With y and the annihilator fixed, multiplying the x variation
by the s-th power of y gives zero. The first input is nonempty,
and s may be zero. -/
theorem variation_cutoff (h0 : (0,0) ∈ μ.cells)
    (h : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0) (hy : variation x .y = 0)
    (hz : x ∘ Sum.inr = 0) :
    variation x .x * skewMat ν lam .y ^ μ.colLen 1 = 0 := by
  obtain ⟨r,hr⟩ := second_equation h0 ν lam
  have hxr (b : Cell μ) : x (.inr (r b)) = 0 := congrFun hz (r b)
  have hb := linear_power_zero x ((linear_generic x .y).trans hy) (μ.colLen 1)
  have he : (generic ν μ lam .x * generic ν μ lam .y ^ μ.colLen 1).map (lin1 x) = 0 := by
    ext i j
    have hh := h _ (hr i j)
    simp only [lin1_sub,lin1_sum,lin1_mul,constantCoeff_X,lin1_X,hxr,
      zero_mul,zero_add,sum_const_zero,sub_zero] at hh
    exact hh
  rwa [linear_product,hb,Matrix.mul_zero,zero_add,linear_generic,Matrix.map_pow,
    constant_generic] at he

end MacdonaldFlow.Cone.Generators
