import StanleyConj.UnionChartCover
import StanleyConj.UnionCycleStrata
import StanleyConj.UnionCycleLocus
import StanleyConj.GenLinearCone
import StanleyConj.SmoothHornTranslation
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Binary splitting of a fixed point of the union correspondence

We use the grouped spectrum and the eigenspaces of abscissa scaling to
split off one ordinate as in §3, Lemma 5 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026).
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn
open MvPolynomial Module Isospectral Window.AidealAux

variable {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}

/-- A triple is fixed under scaling the abscissa exactly when every
coordinate of nonzero abscissa weight vanishes. This condition is on
the point alone. The tangent vectors in `IsotropicAt` are unrestricted. -/
def XFixedTriple {μ ν lam : YoungDiagram} (z : TVar μ ν lam → ℂ) : Prop :=
  ∀ i, wT μ ν lam i .e1 ≠ 0 → z i = 0

/-- A split of the three chart points into two disjoint groups of support
points. Both factors stay fixed under scaling the abscissa. The output
lengths of the schemes are positive in both groups and the column counts
add separately on each side of the triple. -/
structure FixedSplit (z : TVar μ ν lam → ℂ) (x : TVar μ₁ ν₁ lam₁ → ℂ)
    (y : TVar μ₂ ν₂ lam₂ → ℂ) : Prop where
  -- The three global sizes split, and each block satisfies size matching.
  hm : μ.size = μ₁.size + μ₂.size
  hn : ν.size = ν₁.size + ν₂.size
  hl : lam.size = lam₁.size + lam₂.size
  hs₁ : lam₁.size = μ₁.size + ν₁.size
  hs₂ : lam₂.size = μ₂.size + ν₂.size
  -- Only the two outputs have to be nonempty for the induction to decrease.
  hp₁ : 0 < lam₁.size
  hp₂ : 0 < lam₂.size
  hf₁ : XFixedTriple x
  hf₂ : XFixedTriple y
  -- Column additivity is the row-union hypothesis for the two coefficients.
  cm : ∀ j, μ.colLen j = μ₁.colLen j + μ₂.colLen j
  cn : ∀ j, ν.colLen j = ν₁.colLen j + ν₂.colLen j
  cl : ∀ j, lam.colLen j = lam₁.colLen j + lam₂.colLen j
  -- Each of the three global ideals is the disjoint union of its two parts.
  h₁ : Sum.elim (comp1 x) (Sum.elim (comp1 y) (comp1 z)) ∈ unionSet μ₁ μ₂ μ
  h₂ : Sum.elim (comp2 x) (Sum.elim (comp2 y) (comp2 z)) ∈ unionSet ν₁ ν₂ ν
  h₃ : Sum.elim (comp3 x) (Sum.elim (comp3 y) (comp3 z)) ∈ unionSet lam₁ lam₂ lam
  -- Each output block is disjoint from both inputs of the opposite block.
  h₄ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal μ₂ (comp1 y))
  h₅ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal ν₂ (comp2 y))
  h₆ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal μ₁ (comp1 x))
  h₇ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal ν₁ (comp2 x))

variable {ρ : YoungDiagram} {I J : Ideal Plane}

/-- An eigenbasis indexed by a diagram, with eigenvalue `2^j` in column
`j`, identifies the dimension of that eigenspace with the column length.
Distinct powers of two separate the column weights. -/
theorem eig_col (h : MonomialBasisOf ρ I) (s : Module.End ℂ (Plane ⧸ I))
    (hs : ∀ c : Cell ρ, s (h.basis c) = (2:ℂ)^c.val.2 • h.basis c) (j : ℕ) :
    finrank ℂ (s.eigenspace (2^j)) = ρ.colLen j := by
  let b := h.basis
  let t : ↥(ρ.col j) → Cell ρ :=
    fun a => ⟨a.val, (YoungDiagram.mem_col_iff.mp a.property).1⟩
  have ht : Function.Injective t := fun _ _ e => Subtype.ext (congrArg (fun a : Cell ρ => a.val) e)
  have he : s.eigenspace (2^j) = Submodule.span ℂ (Set.range (b ∘ t)) := by
    apply le_antisymm
    · intro x hx
      have hx' := Module.End.mem_eigenspace_iff.mp hx
      have eq : ∑ i, (b.repr x i * ((2 : ℂ)^i.val.2 - 2^j)) • b i = 0 := by
        have ha : s (∑ i, b.repr x i • b i) - (2 : ℂ)^j • (∑ i, b.repr x i • b i) = 0 := by
          rw [b.sum_repr, hx', sub_self]
        simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, b, hs] at ha
        rw [← ha]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [b, mul_sub, sub_smul, mul_smul, smul_comm ((2 : ℂ)^j)]
      rw [← b.sum_repr x]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : i.val.2 = j
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨⟨i.val, (YoungDiagram.mem_col_iff.mpr ⟨i.property,hi⟩)⟩, rfl⟩)
      have hc := Fintype.linearIndependent_iff.mp b.linearIndependent _ eq i
      have hn : (2:ℂ)^i.val.2 ≠ 2^j := fun e => hi
        (Nat.pow_right_injective (a := 2) le_rfl (by exact_mod_cast e))
      rw [(mul_eq_zero.mp hc).resolve_right (sub_ne_zero.mpr hn), zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      rw [Function.comp_apply, hs, show (t i).val.2 = j from (YoungDiagram.mem_col_iff.mp i.property).2]
  rw [he, finrank_span_eq_card (b.linearIndependent.comp t ht), Fintype.card_coe,
    YoungDiagram.colLen_eq_card]

/-- Scaling by two suffices to detect every nonzero integral weight.
The corresponding complex scalar is a positive real number. -/
def two : ℂˣ := Units.mk0 2 (by norm_num)

/-- A coordinate is moved by doubling exactly when its first weight
is nonzero. -/
theorem two_ne_one (n : ℤ) : two ^ n ≠ 1 ↔ n ≠ 0 := by
  refine not_congr ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have he : (2 : ℂ) ^ n = 1 := by
    simpa only [Units.val_zpow_eq_zpow_val, two, Units.val_mk0, Units.val_one] using
      congrArg Units.val h
  have hr : (2 : ℝ) ^ n = 1 := by
    apply Complex.ofReal_injective
    simpa using he
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mp hr

/-- The torus element which acts on ideals by doubling the abscissa
variable. The action on points has the reciprocal character. -/
def halfX : TBasis → ℂˣ := Pi.mulSingle .e1 (Units.mk0 (2 : ℂ) (by norm_num))⁻¹

/-- A fixed chart point has coordinates only of abscissa weight zero. -/
def XFixed (ρ : YoungDiagram) (z : ChartVar ρ → ℂ) : Prop :=
  ∀ i, chartWt ρ i .e1 ≠ 0 → z i = 0

/-- The fixed point condition on a triple restricts to each of its three
charts. The projections follow the order of the two inputs and the output. -/
theorem XFixedTriple.components {z : TVar μ ν lam → ℂ} (hf : XFixedTriple z) :
    XFixed μ (comp1 z) ∧ XFixed ν (comp2 z) ∧ XFixed lam (comp3 z) :=
  ⟨fun i => hf (.inl i), fun i => hf (.inr (.inl i)), fun i => hf (.inr (.inr i))⟩

/-- The chosen torus element detects all nonzero abscissa weights. -/
theorem halfX_fixed_iff (ρ : YoungDiagram) (z : ChartVar ρ → ℂ) :
    torusAct (chartWt ρ) halfX z = z ↔ XFixed ρ z := by
  constructor
  · intro h i hi
    have he := congrFun h i
    simp only [torusAct, halfX, chiU_mulSingle, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, inv_zpow] at he
    have hn : (2 : ℂ) ^ (chartWt ρ i .e1) ≠ 1 := by
      intro heq
      apply (two_ne_one _).mpr hi
      exact Units.ext (by simpa only [Units.val_zpow_eq_zpow_val, two, Units.val_mk0,
        Units.val_one] using heq)
    have hz : (((2:ℂ) ^ chartWt ρ i .e1)⁻¹ - 1) * z i = 0 := by
      rw [sub_mul, one_mul, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by simpa using hn))
  · intro h
    funext i
    by_cases hi : chartWt ρ i .e1 = 0
    · simp [torusAct,halfX,chiU_mulSingle,hi]
    · simp [torusAct, h i hi]

/-- The abscissa scaling automorphism in the plane coordinate ring. -/
def doubleX : Plane ≃ₐ[ℂ] Plane :=
  AlgEquiv.ofAlgHom (scaleP ![2,1]) (scaleP ![(2:ℂ)⁻¹,1])
    (AlgHom.ext fun f => scaleP_scaleP ![2,1] ![(2:ℂ)⁻¹,1] (by intro i; fin_cases i <;> norm_num) f)
    (AlgHom.ext fun f => scaleP_scaleP ![(2:ℂ)⁻¹,1] ![2,1] (by intro i; fin_cases i <;> norm_num) f)

/-- The ideal of a fixed chart point is invariant under abscissa doubling,
and conversely. The converse uses uniqueness of chart coordinates. -/
theorem fixed_iff_doubling {z : ChartVar ρ → ℂ} (hz : IsChartPoint ρ z) :
    XFixed ρ z ↔ (pointIdeal ρ z).map doubleX.toRingEquiv.toRingHom = pointIdeal ρ z := by
  have he : pointIdeal ρ (torusAct (chartWt ρ) halfX z) =
      (pointIdeal ρ z).map doubleX.toRingEquiv.toRingHom := by
    rw [LinCone.pointIdeal_torusAct]
    have hx : (LinCone.tT halfX .x : ℂ)⁻¹ = 2 := by
      simp [LinCone.tT, dirWt, halfX, chiU_mulSingle]
    have hy : (LinCone.tT halfX .y : ℂ)⁻¹ = 1 := by
      simp [LinCone.tT, dirWt, halfX, chiU_mulSingle]
    rw [hx,hy]
    rfl
  rw [← halfX_fixed_iff, ← he]
  refine ⟨fun h => congrArg _ h, fun h => ?_⟩
  exact (chart_of_monomialBasis ρ _ (chart_monomialBasis ρ z hz).1).unique
    ⟨LinCone.isChartPoint_torusAct ρ halfX hz, h⟩ ⟨hz,rfl⟩

/-- The linear map on a fixed quotient induced by abscissa doubling. -/
def doubling (h : I.map doubleX.toRingEquiv.toRingHom = I) : Module.End ℂ (Plane ⧸ I) :=
  (Ideal.quotientEquivAlg I I doubleX h.symm).toLinearEquiv.toLinearMap

/-- The scaling map is diagonal on monomials, including monomials outside
the chosen diagram. -/
theorem doubling_monomial (h : I.map doubleX.toRingEquiv.toRingHom = I) (c : ℕ × ℕ) :
    doubling h (Ideal.Quotient.mk I (cellMono c)) =
      (2:ℂ)^c.2 • Ideal.Quotient.mk I (cellMono c) := by
  change (Ideal.Quotient.mkₐ ℂ I) (scaleP ![2,1] (cellMono c)) =
    (2:ℂ)^c.2 • (Ideal.Quotient.mkₐ ℂ I) (cellMono c)
  rw [← map_smul]
  congr 1
  simp [scaleP,cellMono,mul_pow, Algebra.smul_def, mul_assoc]

/-- Column sizes in a fixed diagram chart are the dimensions of the
scaling eigenspaces of its quotient. -/
theorem doubling_finrank (h : I.map doubleX.toRingEquiv.toRingHom = I)
    (b : MonomialBasisOf ρ I) (j : ℕ) :
    finrank ℂ ((doubling h).eigenspace (2^j)) = ρ.colLen j := by
  apply eig_col b
  intro c
  rw [MonomialBasisOf.basis,Basis.mk_apply]
  exact doubling_monomial h _

/-- On two comaximal fixed quotient factors, the disjoint union adds
column lengths. The Chinese remainder equivalence intertwines abscissa
doubling, so it identifies each eigenspace with the product of the two
eigenspaces of the same eigenvalue. -/
theorem colLen_inf {ρ₁ ρ₂ : YoungDiagram} (hc : IsCoprime I J)
    (hi : I.map doubleX.toRingEquiv.toRingHom = I) (hj : J.map doubleX.toRingEquiv.toRingHom = J)
    (hk : (I ⊓ J : Ideal Plane).map doubleX.toRingEquiv.toRingHom = I ⊓ J)
    (bi : MonomialBasisOf ρ₁ I) (bj : MonomialBasisOf ρ₂ J) (bk : MonomialBasisOf ρ (I ⊓ J))
    (j : ℕ) : ρ.colLen j = ρ₁.colLen j + ρ₂.colLen j := by
  let := Module.Finite.of_basis bi.basis
  let := Module.Finite.of_basis bj.basis
  let e := Ideal.quotientInfEquivQuotientProd I J hc
  let l := (Ideal.Quotient.factorₐ ℂ (inf_le_left (a := I) (b := J))).toLinearMap
  let r := (Ideal.Quotient.factorₐ ℂ (inf_le_right (a := I) (b := J))).toLinearMap
  have he (x : Plane ⧸ I ⊓ J) : e x = (l x,r x) := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hiff (x : Plane ⧸ I ⊓ J) :
      x ∈ (doubling hk).eigenspace (2^j) ↔
      l x ∈ (doubling hi).eigenspace (2^j) ∧ r x ∈ (doubling hj).eigenspace (2^j) := by
    have hl : l (doubling hk x) = doubling hi (l x) := by
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    have hr : r (doubling hk x) = doubling hj (r x) := by
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    rw [End.mem_eigenspace_iff, e.injective.eq_iff.symm, he, he, Prod.mk.injEq, hl, hr,
      map_smul, map_smul, End.mem_eigenspace_iff, End.mem_eigenspace_iff]
  let F : (doubling hk).eigenspace (2^j) →ₗ[ℂ]
      (doubling hi).eigenspace (2^j) × (doubling hj).eigenspace (2^j) :=
    { toFun := fun x => (⟨l x, ((hiff _).mp x.property).1⟩, ⟨r x, ((hiff _).mp x.property).2⟩)
      map_add' := fun x y => Prod.ext (Subtype.ext (map_add l x.val y.val))
        (Subtype.ext (map_add r x.val y.val))
      map_smul' := fun c x => Prod.ext (Subtype.ext (map_smul l c x.val))
        (Subtype.ext (map_smul r c x.val)) }
  have hf : Function.Bijective F := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply e.injective
      rw [he,he]
      exact Prod.ext (congrArg (fun z => z.1.val) hxy) (congrArg (fun z => z.2.val) hxy)
    · rintro ⟨x,y⟩
      obtain ⟨z,hz⟩ := e.surjective (x.val,y.val)
      rw [he, Prod.mk.injEq] at hz
      have hmem := (hiff z).mpr (by rw [hz.1,hz.2]; exact ⟨x.property,y.property⟩)
      exact ⟨⟨z,hmem⟩,Prod.ext (Subtype.ext hz.1) (Subtype.ext hz.2)⟩
  rw [← doubling_finrank hk bk, (LinearEquiv.ofBijective F hf).finrank_eq, Module.finrank_prod,
    doubling_finrank hi bi, doubling_finrank hj bj]

end UnionCorr.StanleySmooth.Horn
