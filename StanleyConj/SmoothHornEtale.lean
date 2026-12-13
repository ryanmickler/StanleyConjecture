import StanleyConj.SmoothHornEtaleJet
import StanleyConj.SmoothHornEtaleOpen
import StanleyConj.SmoothLagUnion

/-!
# The union correspondence on two separated support blocks

For §3, Lemma 5 of `notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026),
apply the disjoint étale chart to all three Hilbert schemes. A tangent
vector then gives two local tangent vectors after restriction to the
cross-disjoint open. The trace pairing is additive by isotropy of each
disjoint graph.
-/

open MvPolynomial
namespace UnionCorr.StanleySmooth.Horn
open WGA
noncomputable section

variable {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}
variable {z : TVar μ ν lam → ℂ} {x : TVar μ₁ ν₁ lam₁ → ℂ} {y : TVar μ₂ ν₂ lam₂ → ℂ}
namespace Etale

/-- The triple whose three chart components have the prescribed values.
The coefficient ring need not be a field. -/
def triple {B : Type} (l : ChartVar μ → B) (r : ChartVar ν → B) (o : ChartVar lam → B) :
    TVar μ ν lam → B := Sum.elim l (Sum.elim r o)

/-- A triple is determined by its three projections. -/
theorem triple_ext {B : Type} {l r : TVar μ ν lam → B} (h₁ : first l = first r)
    (h₂ : second l = second r) (h₃ : third l = third r) : l = r := by
  funext i
  rcases i with a | b | c
  · exact congrFun h₁ a
  · exact congrFun h₂ b
  · exact congrFun h₃ c

/-- Componentwise evaluation of a triple commutes with assembling it
from three chart lists. -/
theorem project_triple {B C D : Type} (p : C → D) (g : B → C)
    (l : ChartVar μ → B) (r : ChartVar ν → B) (u : ChartVar lam → B) :
    p ∘ g ∘ triple l r u = triple (p ∘ g ∘ l) (p ∘ g ∘ r) (p ∘ g ∘ u) := by
  funext i
  rcases i with a | b | c <;> rfl

/-- Simultaneously split the three components of the given dual number
point after successive étale extensions. The determinant of the global
disjoint graph stays regular on the common base. -/
theorem split_base
    (hs : lam.size = μ.size + ν.size)
    (hm : μ.size = μ₁.size + μ₂.size) (hn : ν.size = ν₁.size + ν₂.size)
    (hl : lam.size = lam₁.size + lam₂.size) (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (h₁ : Sum.elim (comp1 x) (Sum.elim (comp1 y) (comp1 z)) ∈ unionSet μ₁ μ₂ μ)
    (h₂ : Sum.elim (comp2 x) (Sum.elim (comp2 y) (comp2 z)) ∈ unionSet ν₁ ν₂ ν)
    (h₃ : Sum.elim (comp3 x) (Sum.elim (comp3 y) (comp3 z)) ∈ unionSet lam₁ lam₂ lam)
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) z) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (_ : IsReduced B) (a : B) (g : B →ₐ[ℂ] DualNumber ℂ)
      (u : TVar μ ν lam → B) (l : TVar μ₁ ν₁ lam₁ → B) (r : TVar μ₂ ν₂ lam₂ → B),
      IsSMulRegular B a ∧ residue ∘ g ∘ u = z ∧ TrivSqZeroExt.snd ∘ g ∘ u = v ∧
      residue ∘ g ∘ l = x ∧ residue ∘ g ∘ r = y ∧
      IsChartPoint μ₁ (first l) ∧ IsChartPoint ν₁ (second l) ∧ IsChartPoint lam₁ (third l) ∧
      IsChartPoint μ₂ (first r) ∧ IsChartPoint ν₂ (second r) ∧ IsChartPoint lam₂ (third r) ∧
      (∀ p : B →ₐ[ℂ] ℂ, p a ≠ 0 → p ∘ u ∈ unionSet μ ν lam) ∧
      (∀ p : B →ₐ[ℂ] ℂ, p ∘ triple (first l) (first r) (first u) ∈ unionSet μ₁ μ₂ μ) ∧
      (∀ p : B →ₐ[ℂ] ℂ, p ∘ triple (second l) (second r) (second u) ∈ unionSet ν₁ ν₂ ν) ∧
      (∀ p : B →ₐ[ℂ] ℂ, p ∘ triple (third l) (third r) (third u) ∈ unionSet lam₁ lam₂ lam) := by
  obtain ⟨A, _, _, _, _, a, g, u, ha, hu₁, hu₂, hu₃, hz', hv', hg⟩ := union_base hs hz hv
  obtain ⟨A₁, _, _, _, _, j₁, g₁, l₁, r₁, ha₁, hg₁, hl₁, hr₁, hx₁, hy₁, hp₁⟩ :=
    split_chart hm ha g (first u) hu₁ (comp1 x) (comp1 y) (by rw [← hz'] at h₁; exact h₁)
  obtain ⟨A₂, _, _, _, _, j₂, g₂, l₂, r₂, ha₂, hg₂, hl₂, hr₂, hx₂, hy₂, hp₂⟩ :=
    split_chart hn ha₁ g₁ (j₁ ∘ second u) (hu₂.map j₁.toRingHom) (comp2 x) (comp2 y) (by
      rw [← hz', ← hg₁] at h₂
      exact h₂)
  let j₂₁ := j₂.comp j₁
  obtain ⟨A₃, _, _, _, _, j₃, g₃, l₃, r₃, ha₃, hg₃, hl₃, hr₃, hx₃, hy₃, hp₃⟩ :=
    split_chart hl ha₂ g₂ (j₂₁ ∘ third u) (hu₃.map j₂₁.toRingHom) (comp3 x) (comp3 y) (by
      rw [← hz', ← hg₁, ← hg₂] at h₃
      exact h₃)
  let j₃₂ := j₃.comp j₂
  let j := j₃.comp j₂₁
  let l := triple (j₃₂ ∘ l₁) (j₃ ∘ l₂) l₃
  let r := triple (j₃₂ ∘ r₁) (j₃ ∘ r₂) r₃
  rw [← hg₁, ← hg₂, ← hg₃] at hz' hv'
  rw [← hg₂, ← hg₃] at hx₁ hy₁
  rw [← hg₃] at hx₂ hy₂
  exact ⟨A₃, inferInstance, inferInstance, inferInstance, inferInstance, j a, g₃, j ∘ u, l, r, ha₃,
    hz', hv', triple_ext hx₁ hx₂ hx₃, triple_ext hy₁ hy₂ hy₃, hl₁.map j₃₂.toRingHom,
    hl₂.map j₃.toRingHom, hl₃, hr₁.map j₃₂.toRingHom, hr₂.map j₃.toRingHom, hr₃,
    fun p => hg (p.comp j), fun p => hp₁ (p.comp j₃₂), fun p => hp₂ (p.comp j₃), hp₃⟩

/-- A dual number point of the reduced global union restricts to dual
number points of the two smaller reduced unions. It also defines a
tangent vector to each of the three disjoint graphs. -/
theorem split_velocity
    (hs : lam.size = μ.size + ν.size)
    (hm : μ.size = μ₁.size + μ₂.size) (hn : ν.size = ν₁.size + ν₂.size)
    (hl : lam.size = lam₁.size + lam₂.size) (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (h₁ : Sum.elim (comp1 x) (Sum.elim (comp1 y) (comp1 z)) ∈ unionSet μ₁ μ₂ μ)
    (h₂ : Sum.elim (comp2 x) (Sum.elim (comp2 y) (comp2 z)) ∈ unionSet ν₁ ν₂ ν)
    (h₃ : Sum.elim (comp3 x) (Sum.elim (comp3 y) (comp3 z)) ∈ unionSet lam₁ lam₂ lam)
    (h₄ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal μ₂ (comp1 y)))
    (h₅ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal ν₂ (comp2 y)))
    (h₆ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal μ₁ (comp1 x)))
    (h₇ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal ν₁ (comp2 x)))
    {v : TVar μ ν lam → ℂ} (hv : v ∈ tanAt (unionIdeal μ ν lam) z) :
    x ∈ zeroLocus ℂ (unionIdeal μ₁ ν₁ lam₁) ∧ y ∈ zeroLocus ℂ (unionIdeal μ₂ ν₂ lam₂) ∧
    ∃ (v₁ : TVar μ₁ ν₁ lam₁ → ℂ) (v₂ : TVar μ₂ ν₂ lam₂ → ℂ),
      v₁ ∈ tanAt (unionIdeal μ₁ ν₁ lam₁) x ∧ v₂ ∈ tanAt (unionIdeal μ₂ ν₂ lam₂) y ∧
      triple (comp1 v₁) (comp1 v₂) (comp1 v) ∈ tanAt (unionIdeal μ₁ μ₂ μ)
        (triple (comp1 x) (comp1 y) (comp1 z)) ∧
      triple (comp2 v₁) (comp2 v₂) (comp2 v) ∈ tanAt (unionIdeal ν₁ ν₂ ν)
        (triple (comp2 x) (comp2 y) (comp2 z)) ∧
      triple (comp3 v₁) (comp3 v₂) (comp3 v) ∈ tanAt (unionIdeal lam₁ lam₂ lam)
        (triple (comp3 x) (comp3 y) (comp3 z)) := by
  obtain ⟨B, _, _, _, _, a, g, u, l, r, ha, hu, hv', hx, hy, hl₁, hl₂, hl₃,
    hr₁, hr₂, hr₃, hg, hp₁, hp₂, hp₃⟩ :=
    split_base hs hm hn hl hz h₁ h₂ h₃ hv
  let o := residue.comp g
  rw [← hx, ← hy] at h₄ h₅ h₆ h₇
  obtain ⟨t₁, ht₁, hc₁⟩ := cross_open o hl₃ hr₁ h₄
  obtain ⟨t₂, ht₂, hc₂⟩ := cross_open o hl₃ hr₂ h₅
  obtain ⟨t₃, ht₃, hc₃⟩ := cross_open o hr₃ hl₁ h₆
  obtain ⟨t₄, ht₄, hc₄⟩ := cross_open o hr₃ hl₂ h₇
  -- All four disjointness conditions hold on this one principal open.
  let t := (t₁ * t₂) * (t₃ * t₄)
  have ht : residue (g t) ≠ 0 := by
    change o t ≠ 0
    simp only [t, map_mul, mul_ne_zero_iff]
    exact ⟨⟨ht₁, ht₂⟩, ht₃, ht₄⟩
  have hxy (p : B →ₐ[ℂ] ℂ) (hd : p a ≠ 0) (hn' : p t ≠ 0) :
      p ∘ l ∈ unionSet μ₁ ν₁ lam₁ ∧ p ∘ r ∈ unionSet μ₂ ν₂ lam₂ := by
    simp only [t, map_mul, mul_ne_zero_iff] at hn'
    exact graph_parts (hg p hd) (hp₁ p) (hp₂ p) (hp₃ p) (hc₁ p hn'.1.1)
      (hc₂ p hn'.1.2) (hc₃ p hn'.2.1) (hc₄ p hn'.2.2)
  -- Specialize the two union equations and the three graph equations
  -- at the same dual-number point. Only t must be a unit at that point.
  obtain ⟨hx', hv₁⟩ := specialize ha g ht l fun p hd hn' => (hxy p hd hn').1
  obtain ⟨hy', hv₂⟩ := specialize ha g ht r fun p hd hn' => (hxy p hd hn').2
  rw [← hx, ← hy, ← hu, ← hv']
  refine ⟨hx', hy', _, _, hv₁, hv₂, ?_, ?_, ?_⟩
  · simpa only [project_triple] using!
      (specialize ha g ht (triple (first l) (first r) (first u)) fun p _ _ => hp₁ p).2
  · simpa only [project_triple] using!
      (specialize ha g ht (triple (second l) (second r) (second u)) fun p _ _ => hp₂ p).2
  · simpa only [project_triple] using!
      (specialize ha g ht (triple (third l) (third r) (third u)) fun p _ _ => hp₃ p).2

end Etale

/-- Splitting all three ideals into two blocks with disjoint supports
restricts a point of the reduced union to both smaller reduced unions.
If the two smaller tangent spaces are isotropic, so is the original one.
The argument applies at any such chart point, including one with empty
factors, and uses the actual tangent spaces of the reduced closures. -/
theorem etale_split
    (hs : lam.size = μ.size + ν.size)
    (hm : μ.size = μ₁.size + μ₂.size) (hn : ν.size = ν₁.size + ν₂.size)
    (hl : lam.size = lam₁.size + lam₂.size) (hz : z ∈ zeroLocus ℂ (unionIdeal μ ν lam))
    (h₁ : Sum.elim (comp1 x) (Sum.elim (comp1 y) (comp1 z)) ∈ unionSet μ₁ μ₂ μ)
    (h₂ : Sum.elim (comp2 x) (Sum.elim (comp2 y) (comp2 z)) ∈ unionSet ν₁ ν₂ ν)
    (h₃ : Sum.elim (comp3 x) (Sum.elim (comp3 y) (comp3 z)) ∈ unionSet lam₁ lam₂ lam)
    (h₄ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal μ₂ (comp1 y)))
    (h₅ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal ν₂ (comp2 y)))
    (h₆ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal μ₁ (comp1 x)))
    (h₇ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal ν₁ (comp2 x))) :
    x ∈ zeroLocus ℂ (unionIdeal μ₁ ν₁ lam₁) ∧ y ∈ zeroLocus ℂ (unionIdeal μ₂ ν₂ lam₂) ∧
      (IsotropicAt μ₁ ν₁ lam₁ x → IsotropicAt μ₂ ν₂ lam₂ y → IsotropicAt μ ν lam z) := by
  have h (v : TVar μ ν lam → ℂ) (hv : v ∈ tanAt (unionIdeal μ ν lam) z) :=
    Etale.split_velocity hs hm hn hl hz h₁ h₂ h₃ h₄ h₅ h₆ h₇ hv
  obtain ⟨hx, hy, -⟩ := h 0 (Submodule.zero_mem _)
  refine ⟨hx, hy, ?_⟩
  intro hxl hyl v hv w hw
  obtain ⟨-, -, v₁, v₂, hv₁, hv₂, hv₃, hv₄, hv₅⟩ := h v hv
  obtain ⟨-, -, w₁, w₂, hw₁, hw₂, hw₃, hw₄, hw₅⟩ := h w hw
  -- Each component pairing is the sum of its restrictions to the two blocks.
  have e₁ := SmoothLag.sympT_eq_zero_of_mem_unionSet hm h₁ hv₃ hw₃
  have e₂ := SmoothLag.sympT_eq_zero_of_mem_unionSet hn h₂ hv₄ hw₄
  have e₃ := SmoothLag.sympT_eq_zero_of_mem_unionSet hl h₃ hv₅ hw₅
  have e₄ := hxl v₁ hv₁ w₁ hw₁
  have e₅ := hyl v₂ hv₂ w₂ hw₂
  simp only [sympT, Etale.triple, comp1, comp2, comp3, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr] at e₁ e₂ e₃ e₄ e₅ ⊢
  -- The output pairing occurs with a minus sign in the product trace form.
  linear_combination -e₁ - e₂ + e₃ + e₄ + e₅

end
end UnionCorr.StanleySmooth.Horn
