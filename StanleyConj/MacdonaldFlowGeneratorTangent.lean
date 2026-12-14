import StanleyConj.MacdonaldFlowGeneratorSpace
import StanleyConj.WGAStage2

/-!
# The tangent-space test for multiplicities

A linear functional on the degree-one piece of a tangent cone
gives a tangent vector supported on the corresponding weight.
For an upper bound it suffices to inject these vectors into
a finite-dimensional space of parameters.
-/

noncomputable section

open Finset MvPolynomial Geo UnionCorr

namespace MacdonaldFlow.Cone.Generators

open Classical


open WGA StairTC

variable {σ : Type} [Fintype σ] {I : Ideal (MvPolynomial σ ℂ)} {w : σ → Weight}
    {d : Weight}

omit [Fintype σ] in
/-- The linear part of every equation belongs to the tangent-cone
ideal. If an equation has a nonzero constant term the cone is empty. -/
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

/-- Turn a functional on the degree-one span of weight d into a coordinate
vector by evaluating it on the coordinate classes of that weight and
using zero elsewhere. The coordinate classes span the space by definition,
so `direction_injective` recovers the functional from its values. -/
def direction (w : σ → Weight) (I : Ideal (MvPolynomial σ ℂ)) (d : Weight) :
    Module.Dual ℂ (piece w I d) →ₗ[ℂ] (σ → ℂ) :=
  LinearMap.pi fun i => if hi : w i = d then
    (Module.Dual.eval ℂ (piece w I d)) ⟨coord I i, by rw [← hi]; exact coord_mem w I i⟩
  else 0

omit [Fintype σ] in
/-- The vector has zero entries away from d. -/
theorem direction_mem (l : Module.Dual ℂ (piece w I d)) :
    direction w I d l ∈ wtPiece w d := by
  intro i hi
  simp [direction,hi]

omit [Fintype σ] in
/-- The vector determines the functional, since the coordinate
classes span the entire piece. -/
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

/-- For a plane-homogeneous ideal I, a functional on the weight-d span in
the cone ring yields a direction annihilating the linear part of every
equation of I. Take the weight-d part of the equation first, then use
`first_mem` in the lowest-form ideal. This compares the quotient
generators with the tangent equations of the original scheme. -/
theorem direction_tangent (hI : IsHomogeneousIdeal w I)
    (l : Module.Dual ℂ (piece w (tangentConeIdeal I) d)) {f : MvPolynomial σ ℂ} (hf : f ∈ I) :
    lin1 (direction w (tangentConeIdeal I) d l) f = 0 := by
  let M := piece w (tangentConeIdeal I) d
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

/-- Suppose a linear map L detects all tangent directions supported in
weight d, meaning that a direction killed by L and every linearized
equation is zero. Then the degree-one multiplicity of d in the cone
ring is at most the dimension of the target of L. Compose L with
`direction` on the dual of the degree-one span. Injectivity gives
the inequality without requiring a parametrization of the tangent space. -/
theorem number_le_of_detect {E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E]
    (hI : IsHomogeneousIdeal w I) (d : Weight) (L : (σ → ℂ) →ₗ[ℂ] E)
    (h : ∀ x ∈ wtPiece w d, (∀ f ∈ I, lin1 x f = 0) → L x = 0 → x = 0) :
    number w (tangentConeIdeal I) d ≤ Module.finrank ℂ E := by
  have hi : Function.Injective (L.comp (direction w (tangentConeIdeal I) d)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro l hl
    apply direction_injective w (tangentConeIdeal I) d
    rw [map_zero]
    exact h _ (direction_mem l) (fun _ hf => direction_tangent hI l hf) hl
  simpa only [Subspace.dual_finrank_eq,number] using LinearMap.finrank_le_finrank_of_injective hi

end MacdonaldFlow.Cone.Generators
