import StanleyConj.HookRibbonNodalDifferential

/-!
# Chart differentials of a polynomial pair in a moving basis

At the monomial matrix pair, infinitesimal conjugation takes an
infinitesimal commuting pair to the chart tangent space. We use
`WGA.Tangent.exists_tan_of_dAll` and the centralizer calculation of
`WGATangent` to prove existence, linearity and uniqueness for a polynomial
family. This applies to the matrices of the triangular hook chart.
-/

noncomputable section
namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA UnionCorr.WGA.Tangent

variable {μ : YoungDiagram} {σ : Type} [Fintype σ]
local notation "Mat" => Matrix (Cell μ) (Cell μ) ℂ

/-- A chart tangent and an infinitesimal basis change give an
infinitesimal pair in the original basis. -/
def withFrame (μ : YoungDiagram) :
    (tanSpace μ × Matrix (Cell μ) (Cell μ) ℂ) →ₗ[ℂ]
    Matrix (Cell μ) (Cell μ) ℂ × Matrix (Cell μ) (Cell μ) ℂ where
  toFun p := (tanMat μ .x p.1.val + (mat0 μ .x * p.2 - p.2 * mat0 μ .x),
    tanMat μ .y p.1.val + (mat0 μ .y * p.2 - p.2 * mat0 μ .y))
  map_add' p q := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
      Matrix.mul_add, Matrix.add_mul] <;> abel
  map_smul' c p := by
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, RingHom.id_apply]

/-- The derivative of a commuting family through the monomial pair has
a representative in the chart tangent space. -/
theorem velocity_mem_range (A B : Family σ (Cell μ))
    (hA : atZero A = mat0 μ .x) (hB : atZero B = mat0 μ .y) (hc : A * B = B * A)
    (v : σ → ℂ) : (velocity A v, velocity B v) ∈ LinearMap.range (withFrame μ) := by
  have h := congrArg (fun M => velocity M v) hc
  have hd : dAll μ (velocity A v, velocity B v) = 0 := by
    simp only [velocity_mul, hA, hB] at h
    rw [dAll_apply, ← mat0_x, ← mat0_y]
    calc
      _ = (velocity A v * mat0 μ .y + mat0 μ .x * velocity B v) -
          (velocity B v * mat0 μ .x + mat0 μ .y * velocity A v) := by abel
      _ = 0 := sub_eq_zero.mpr h
  obtain ⟨z, S, hx, hy, hz⟩ := exists_tan_of_dAll pathLift (velocity A v) (velocity B v)
    (fun _ _ _ => by rw [hd]; rfl)
  rw [← mat0_x] at hx
  rw [← mat0_y] at hy
  refine ⟨(⟨z, hz.trans hd⟩, S), ?_⟩
  apply Prod.ext
  · change tanMat μ .x z + (mat0 μ .x * S - S * mat0 μ .x) = velocity A v
    rw [hx, sub_add_cancel]
  · change tanMat μ .y z + (mat0 μ .y * S - S * mat0 μ .y) = velocity B v
    rw [hy, sub_add_cancel]

/-- The chart component of a pair in the kernel of `withFrame` vanishes.
Indeed its change of basis commutes on the interior columns, so it lies
in the centralizer of both shifts. -/
theorem chart_zero_of_withFrame_eq_zero (h0 : (0,0) ∈ μ.cells)
    (p : tanSpace μ × Mat) (hp : withFrame μ p = 0) : p.1 = 0 := by
  have hx : tanMat μ .x p.1.val + (mat0 μ .x * p.2 - p.2 * mat0 μ .x) = 0 :=
    congrArg Prod.fst hp
  have hy : tanMat μ .y p.1.val + (mat0 μ .y * p.2 - p.2 * mat0 μ .y) = 0 :=
    congrArg Prod.snd hp
  rw [mat0_x] at hx
  rw [mat0_y] at hy
  have he := eq_sum_sh_of_comm h0 p.2 (fun k c h => by
    have q := congrArg (fun M => M k c) hx
    rw [Matrix.add_apply, tanMat_of_mem _ _ _ _ (by rwa [step_x]), zero_add,
      Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at q
    exact q.symm) (fun k c h => by
    have q := congrArg (fun M => M k c) hy
    rw [Matrix.add_apply, tanMat_of_mem _ _ _ _ (by rwa [step_y]), zero_add,
      Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at q
    exact q.symm)
  apply Subtype.ext
  apply tan_inj
  · rw [he, sum_sh_comm, sub_self, add_zero] at hx
    exact hx
  · rw [he, sum_sh_comm, sub_self, add_zero] at hy
    exact hy

/-- A chart velocity has a representative by a derivative corrected for
the moving basis. Only the representative matrix `S` can be nonunique. -/
def Represents (A B : Family σ (Cell μ)) (v : σ → ℂ) (z : tanSpace μ) : Prop :=
  ∃ S : Mat, tanMat μ .x z.val = variation v S A ∧ tanMat μ .y z.val = variation v S B

/-- Representation amounts to lifting the two velocities along the
linear map `withFrame`. -/
theorem represents_iff {A B : Family σ (Cell μ)}
    (hA : atZero A = mat0 μ .x) (hB : atZero B = mat0 μ .y)
    (v : σ → ℂ) (z : tanSpace μ) :
    Represents A B v z ↔ ∃ S, withFrame μ (z,S) = (velocity A v, velocity B v) := by
  simp only [Represents, variation_apply, hA, hB, eq_sub_iff_add_eq, withFrame,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]

/-- Two infinitesimal changes of basis give the same chart tangent vector. -/
theorem Represents.unique {A B : Family σ (Cell μ)}
    (h0 : (0,0) ∈ μ.cells) (hA : atZero A = mat0 μ .x) (hB : atZero B = mat0 μ .y)
    {v : σ → ℂ} {z w : tanSpace μ} (hz : Represents A B v z) (hw : Represents A B v w) :
    z = w := by
  obtain ⟨S,hS⟩ := (represents_iff hA hB _ _).mp hz
  obtain ⟨T,hT⟩ := (represents_iff hA hB _ _).mp hw
  exact sub_eq_zero.mp (chart_zero_of_withFrame_eq_zero h0 ((z,S)-(w,T))
    (by rw [map_sub, hS, hT, sub_self]))

/-- A commuting polynomial family through the monomial pair has a
linear chart differential, obtained by a linear lift to framed pairs. -/
theorem exists_chart_derivative (A B : Family σ (Cell μ))
    (hA : atZero A = mat0 μ .x) (hB : atZero B = mat0 μ .y) (hc : A * B = B * A) :
    ∃ L : (σ → ℂ) →ₗ[ℂ] tanSpace μ, ∀ v, Represents A B v (L v) := by
  let F := withFrame μ
  let K := ((velocity A).prod (velocity B)).codRestrict (LinearMap.range F)
    (velocity_mem_range A B hA hB hc)
  obtain ⟨G,hG⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  refine ⟨(LinearMap.fst ℂ _ _).comp (G.comp K), fun v =>
    (represents_iff hA hB _ _).mpr ⟨(G (K v)).2, ?_⟩⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hG (K v))

end SymFun.HookRibbon.Nodal
