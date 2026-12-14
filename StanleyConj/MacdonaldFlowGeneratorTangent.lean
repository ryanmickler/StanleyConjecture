import StanleyConj.MacdonaldFlowGeneratorSpace
import StanleyConj.WGAStage2

/-!
# Bounding the degree-one multiplicities by tangent vectors

Let I be an ideal of ℂ[x_i : i ∈ σ] that is homogeneous for the plane
weights w, and consider the tangent cone ring ℂ[x]/in(I), where in(I) is the
ideal of lowest forms. This module proves
`MacdonaldFlow.Cone.Generators.weightMultiplicity_le_of_detect`: if a linear map L on
ℂ^σ is injective on the tangent vectors of weight d, that is, on the
vectors supported on the coordinates of weight d that annihilate the
linear part of every element of I, then the degree-one multiplicity of d
in ℂ[x]/in(I) is at most the dimension of the target of L.

The proof sends a linear functional on the span of the coordinate classes
of weight d to the vector of its values on these classes
(`MacdonaldFlow.Cone.Generators.direction`). This vector is a tangent
vector of weight d (`direction_tangent`) and determines the functional
(`direction_injective`). It is item 1 of the section "Constructing the
presentation" of `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`.
`graph_bound` applies it to the window chart.

## Sources

`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section
"Constructing the presentation", item 1.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA StairTC

variable {σ : Type} [Fintype σ] {I : Ideal (MvPolynomial σ ℂ)} {w : σ → Weight}
    {d : Weight}

omit [Fintype σ] in
/-- For every f in I, the homogeneous component of degree one of f lies in the
ideal of lowest forms of I. If f has nonzero constant term, the ideal of
lowest forms is the whole ring. -/
theorem first_mem {f : MvPolynomial σ ℂ} (hf : f ∈ I) :
    homogeneousComponent 1 f ∈ tangentConeIdeal I := by
  by_cases h : constantCoeff f = 0
  · apply FreeAux.homogeneousComponent_mem_tangentConeIdeal I hf
    intro a ha
    by_contra! hn
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by omega)
    rw [ha0,mem_support_iff,← constantCoeff_eq] at ha
    exact ha h
  have he : lowForm f ∈ tangentConeIdeal I := Ideal.subset_span ⟨f,hf,rfl⟩
  rw [LinCone.lowForm_of_constantCoeff_ne_zero h] at he
  have hu := (tangentConeIdeal I).mul_mem_left (C (constantCoeff f)⁻¹) he
  rw [← C_mul,inv_mul_cancel₀ h,C_1] at hu
  rw [Ideal.eq_top_of_isUnit_mem _ hu isUnit_one]
  trivial

/-- The linear map from the dual of the span of the coordinate classes of
weight d to ℂ^σ that sends a functional l to the vector with entry
l(class of x_i) at each coordinate i of weight d and entry 0 at the other
coordinates. -/
def direction (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) :
    Module.Dual ℂ (weightSpan w I d) →ₗ[ℂ] (σ → ℂ) :=
  LinearMap.pi fun i => if hi : w i = d then
    (Module.Dual.eval ℂ (weightSpan w I d)) ⟨coord I i, by rw [← hi]; exact coord_mem w I i⟩
  else 0

omit [Fintype σ] in
/-- The vector assigned to a functional l (`direction`) is supported on the
coordinates of weight d. -/
theorem direction_mem (l : Module.Dual ℂ (weightSpan w I d)) :
    direction w I d l ∈ wtPiece w d := by
  intro i hi
  simp [direction,hi]

omit [Fintype σ] in
/-- The map from functionals to vectors (`direction`) is injective, since the
coordinate classes of weight d span the space on which the functionals are
defined. -/
theorem direction_injective (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) :
    Function.Injective (direction w I d) := by
  apply (LinearMap.ker_eq_bot.mp _)
  rw [LinearMap.ker_eq_bot']
  intro l hl
  ext ⟨x,hx⟩
  change l ⟨x,hx⟩ = 0
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have he := congrFun hl i.val
    simpa [direction,i.property] using he
  | zero => exact map_zero l
  | add x y h1 h2 hx hy =>
    exact (map_add l ⟨x,h1⟩ ⟨y,h2⟩).trans (by rw [hx,hy,add_zero])
  | smul a x h1 hx => exact (map_smul l a ⟨x,h1⟩).trans (by rw [hx,smul_zero])

/-- Let I be homogeneous for the plane weights w. For every functional l on the
span of the coordinate classes of weight d in ℂ[x]/in(I) and every f in I,
the linear part of f vanishes at the vector of values of l on the
coordinate classes (`direction`). The proof applies `first_mem` to the
weight-d component of f, which lies in I. -/
theorem direction_tangent (hI : IsHomogeneousIdeal w I)
    (l : Module.Dual ℂ (weightSpan w (tangentConeIdeal I) d)) {f : MvPolynomial σ ℂ} (hf : f ∈ I) :
    lin1 (direction w (tangentConeIdeal I) d l) f = 0 := by
  let M := weightSpan w (tangentConeIdeal I) d
  obtain ⟨π,hπ⟩ := LinearMap.exists_leftInverse_of_injective M.subtype
    (LinearMap.ker_eq_bot.mpr M.subtype_injective)
  let L := l.comp (π.comp (Ideal.Quotient.mkₐ ℂ (tangentConeIdeal I)).toLinearMap)
  have hh (i : σ) (hi : w i = d) :
      L (X i) = direction w (tangentConeIdeal I) d l i := by
    let a : M := ⟨coord (tangentConeIdeal I) i,by unfold M; rw [← hi]; exact coord_mem _ _ _⟩
    change l (π (M.subtype a)) = _
    rw [show π (M.subtype a) = a from LinearMap.congr_fun hπ a]
    simp [direction,hi,a]
  have hz : L (homogeneousComponent 1 (weightedHomogeneousComponent w d f)) = 0 := by
    change l (π (Ideal.Quotient.mk (tangentConeIdeal I) _)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (first_mem (hI f hf d)),map_zero,map_zero]
  rw [← hz,lin1,LinCone.eq_sum_of_isHomogeneous_one (homogeneousComponent_isHomogeneous 1 f),
    LinCone.eq_sum_of_isHomogeneous_one
      (homogeneousComponent_isHomogeneous 1 (weightedHomogeneousComponent w d f)),map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,eval_C,eval_X,C_mul',map_smul,smul_eq_mul,
    coeff_homogeneousComponent,coeff_homogeneousComponent,coeff_weightedHomogeneousComponent,
    Finsupp.weight_single,one_smul]
  by_cases hi : w i = d
  · simp [hi,hh i hi]
  · simp [hi,direction]

/-- Let I be homogeneous for the plane weights w and let L : ℂ^σ → E be a linear
map to a finite-dimensional space. Assume that every vector x supported on
the coordinates of weight d, at which the linear part of every element of I
vanishes and with L x = 0, is zero. Then the degree-one multiplicity of d
in ℂ[x]/in(I) is at most dim E. The proof shows that L, applied to the
vector of values of a functional on the coordinate classes of weight d
(`direction`), is injective on the dual of their span. No description of
the tangent space is needed. -/
theorem weightMultiplicity_le_of_detect {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (hI : IsHomogeneousIdeal w I) (d : Weight) (L : (σ → ℂ) →ₗ[ℂ] E)
    (h : ∀ x ∈ wtPiece w d, (∀ f ∈ I, lin1 x f = 0) → L x = 0 → x = 0) :
    weightMultiplicity w (tangentConeIdeal I) d ≤ Module.finrank ℂ E := by
  have hi : Function.Injective (L.comp (direction w (tangentConeIdeal I) d)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro l hl
    apply direction_injective w (tangentConeIdeal I) d
    rw [map_zero]
    exact h _ (direction_mem l) (fun _ hf => direction_tangent hI l hf) hl
  simpa only [Subspace.dual_finrank_eq,weightMultiplicity] using LinearMap.finrank_le_finrank_of_injective hi

end MacdonaldFlow.Cone.Generators
