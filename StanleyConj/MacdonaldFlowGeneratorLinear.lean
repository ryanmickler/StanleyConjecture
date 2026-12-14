import StanleyConj.MacdonaldFlowGeneratorBorder
import StanleyConj.WGAIdeal

/-!
# Linear equations for tangent vectors of the window chart

The window chart has as coordinates (`UnionCorr.Window.ACoord ν μ lam`)
the entries of two matrices X and Y on the skew module
W := I_ν/I_λ, centred at the matrices of multiplication by x and by y, and
the coordinates of Haiman's chart of the Hilbert scheme at I_μ. Let x be a
tangent vector at its origin, that is, a vector at which the linear part
of every element of the ideal of the window chart
(`UnionCorr.Window.Aideal ν μ lam`) vanishes. Write a and b for its
components in the entries of X and of Y
(`MacdonaldFlow.Cone.Generators.variation`), and B for the matrix of
multiplication by y on W in the basis of the cells of λ/ν. Assume that
b = 0. This module proves:

* aB = Ba, by differentiating XY = YX
  (`MacdonaldFlow.Cone.Generators.variation_commutes`);
* if moreover the components of x in the chart of μ vanish and μ is
  nonempty, then aB^s = 0 with s := μ′₂, by differentiating the equation
  of x y^s (`second_equation`)
  (`MacdonaldFlow.Cone.Generators.variation_cutoff`).

It also proves that the components of x in the chart of μ form a tangent
vector of Haiman's chart of μ (`chart_tangent`). These are the linear
equations of item 3 of the section "Constructing the presentation" of
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`; they are used
in `detect` to show that the selected entries of a determine a.

## Sources

`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 3;
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §2.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA Window

variable {σ ι : Type} [Fintype σ] [Fintype ι] [DecidableEq ι]

omit [Fintype σ] [DecidableEq ι] in
/-- The product rule for the linear part at the origin, in the direction x, of
a product of two matrices of polynomials: the linear part of MN is
M(0) · lin(N) + lin(M) · N(0). -/
theorem linear_product (x : σ → ℂ) (M N : Matrix ι ι (MvPolynomial σ ℂ)) :
    (M*N).map (lin1 x) =
      M.map constantCoeff * N.map (lin1 x) + M.map (lin1 x) * N.map constantCoeff := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,lin1_sum,lin1_mul,sum_add_distrib,Matrix.add_apply]

omit [Fintype σ] in
/-- If the linear part of a matrix of polynomials in the direction x is zero,
so is the linear part of each of its powers. -/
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

/-- The component of a vector x of the window chart in the entries of the
matrix X (for d = x) or Y (for d = y), as a matrix on the cells of λ/ν. -/
def variation (x : ACoord ν μ lam → ℂ) (d : Dir) : Matrix (Skew ν lam) (Skew ν lam) ℂ :=
  fun i j => x (.inl (d,i,j))

/-- The constant term of the generic matrix X (or Y) (`generic`) is the matrix
of multiplication by x (or y) on W in the basis of the cells of λ/ν. -/
theorem constant_generic (ν μ lam : YoungDiagram) (d : Dir) :
    (generic ν μ lam d).map constantCoeff = skewMat ν lam d := by
  ext i j
  simp [generic]

/-- The linear part of the generic matrix X (or Y) in the direction x is the
component of x in the entries of X (or Y) (`variation`). -/
theorem linear_generic (x : ACoord ν μ lam → ℂ) (d : Dir) :
    (generic ν μ lam d).map (lin1 x) = variation x d := by
  ext i j
  simp [generic,lin1_add,lin1_C,lin1_X,variation]

/-- If the linear part of every element of the ideal of the window chart
vanishes at x, then the components of x in the chart of μ lie in the
tangent space of Haiman's chart of μ at the origin
(`UnionCorr.WGA.tanSpace`). -/
theorem chart_tangent (h : ∀ f ∈ Aideal ν μ lam, lin1 x f = 0) :
    x ∘ Sum.inr ∈ tanSpace μ := by
  apply (tangentLinearParts μ _).mpr
  intro f hf
  have he : rename Sum.inr f ∈ Aideal ν μ lam := by
    intro z hz
    rw [aeval_eq_eval,eval_rename]
    exact eval_chartIdeal hz.2.2.1 f hf
  simpa only [lin1,← rename_homogeneousComponent,eval_rename] using h _ he

/-- Let B be the matrix of multiplication by y on W. If the linear part of every
element of the ideal of the window chart vanishes at x and the y-component
of x is zero, then the x-component a of x satisfies aB = Ba. The proof
differentiates the entries of XY − YX, which lie in that ideal. -/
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

/-- Let μ be nonempty and s := μ′₂. If the linear part of every element of the
ideal of the window chart vanishes at x, and the y-component of x and its
components in the chart of μ are zero, then the x-component a of x
satisfies aB^s = 0, where B is the matrix of multiplication by y on W. The
proof differentiates the equation of x y^s (`second_equation`): the
coefficients of the remainder are chart coordinates of μ, which vanish at
the origin and on which x has zero component, so the remainder does not
contribute. For s = 0 the conclusion is a = 0. -/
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
