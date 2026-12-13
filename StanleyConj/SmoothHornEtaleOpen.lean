import StanleyConj.SmoothHornEtaleBase
import StanleyConj.UnionCycleCollision

/-!
# Separation of the two support blocks

This implements the disjoint-support condition in §3, Lemma 5 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026). At a split point we may
shrink to a principal open where each output factor stays disjoint from
the two opposite input factors. On that open each disjoint global union
restricts to a disjoint union in each block.
-/

open MvPolynomial
namespace UnionCorr.StanleySmooth.Horn.Etale
open Isospectral
noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}

/-- A disjoint pair over a complex point of an affine base remains disjoint
on a principal open containing that point. The two families have prescribed
monomial bases over the entire base. -/
theorem cross_open (g : A →ₐ[ℂ] ℂ) {l : ChartVar μ → A} {r : ChartVar ν → A}
    (hl : IsChartPoint μ l) (hr : IsChartPoint ν r)
    (hc : IsCoprime (pointIdeal μ (g ∘ l)) (pointIdeal ν (g ∘ r))) :
    ∃ t : A, g t ≠ 0 ∧ ∀ p : A →ₐ[ℂ] ℂ, p t ≠ 0 →
      IsCoprime (pointIdeal μ (p ∘ l)) (pointIdeal ν (p ∘ r)) := by
  let f₁ := (chartHomEquiv μ).symm ⟨l, hl⟩
  let f₂ := (chartHomEquiv ν).symm ⟨r, hr⟩
  have h₁ (p : A →ₐ[ℂ] ℂ) : (chartFamilyEquiv μ (p.comp f₁)).val = pointIdeal μ (p ∘ l) := by
    change pointIdeal μ (p ∘ (chartHomEquiv μ f₁).val) = _
    rw [show (chartHomEquiv μ f₁).val = l from
      congrArg Subtype.val ((chartHomEquiv μ).apply_symm_apply _)]
  have h₂ (p : A →ₐ[ℂ] ℂ) : (chartFamilyEquiv ν (p.comp f₂)).val = pointIdeal ν (p ∘ r) := by
    change pointIdeal ν (p ∘ (chartHomEquiv ν f₂).val) = _
    rw [show (chartHomEquiv ν f₂).val = r from
      congrArg Subtype.val ((chartHomEquiv ν).apply_symm_apply _)]
  have hn : ¬ inputCollisionIdeal f₁ f₂ ≤ RingHom.ker g.toRingHom := by
    intro hh
    obtain ⟨F, _, _, _, _, p, hp, hbad⟩ := exists_geometricPoint_of_inputCollisionIdeal_le
      f₁ f₂ ⟨RingHom.ker g.toRingHom, RingHom.ker_isPrime _⟩ hh
    have he : p = (Algebra.ofId ℂ F).comp g := by
      apply AlgHom.ext
      intro b
      have hb : b - algebraMap ℂ A (g b) ∈ RingHom.ker g.toRingHom :=
        RingHom.mem_ker.mpr (by change g _ = 0; rw [map_sub, AlgHom.commutes]; simp)
      change RingHom.ker p.toRingHom = RingHom.ker g.toRingHom at hp
      rw [← hp, RingHom.mem_ker] at hb
      change p (b - algebraMap ℂ A (g b)) = 0 at hb
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at hb
      exact hb
    apply hbad
    rw [he, AlgHom.comp_assoc, AlgHom.comp_assoc, chartFamilyEquiv_comp (Algebra.ofId ℂ F),
      chartFamilyEquiv_comp (Algebra.ofId ℂ F),
      h₁, h₂, Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
      Ideal.isCoprime_iff_sup_eq.mp hc, Ideal.map_top]
  obtain ⟨t, ht, htg⟩ := Set.not_subset.mp hn
  refine ⟨t, htg, fun p hp => ?_⟩
  rw [← h₁, ← h₂]
  exact isCoprime_of_inputCollisionIdeal_not_le_ker f₁ f₂ p (fun hh => hp (hh ht))

/-- An ideal inclusion follows from its restriction away from a comaximal
factor. This is the ideal calculation used to separate the two outputs. -/
theorem inf_cancel {I J K : Ideal Plane}
    (hc : IsCoprime K J) (h : I ⊓ J ≤ K) : I ≤ K :=
  calc I = I * (K ⊔ J) := by rw [Ideal.isCoprime_iff_sup_eq.mp hc, Ideal.mul_top]
       _ ≤ K := by rw [Ideal.mul_sup]; exact sup_le Ideal.mul_le_right (Ideal.mul_le_inf.trans h)

/-- Coprimality with the two members of an intersection implies
coprimality with the intersection. -/
theorem coprime_inf {I J K : Ideal Plane} (h₁ : IsCoprime I J) (h₂ : IsCoprime I K) :
    IsCoprime I (J ⊓ K) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  exact top_unique ((Ideal.isCoprime_iff_sup_eq.mp (h₁.mul_right h₂)).symm.le.trans
    (sup_le_sup_left Ideal.mul_le_inf _))

/-- Four cross-disjointness conditions and the global union identity
identify the outputs of the first block. -/
theorem first_inf {I₁ I₂ J₁ J₂ K₁ K₂ : Ideal Plane}
    (h : K₁ ⊓ K₂ = (I₁ ⊓ I₂) ⊓ (J₁ ⊓ J₂))
    (h₁ : IsCoprime K₁ I₂) (h₂ : IsCoprime K₁ J₂)
    (h₃ : IsCoprime K₂ I₁) (h₄ : IsCoprime K₂ J₁) :
    K₁ = I₁ ⊓ J₁ := by
  rw [inf_inf_inf_comm] at h
  exact le_antisymm (inf_cancel (coprime_inf h₃ h₄).symm (h.le.trans inf_le_left))
    (inf_cancel (coprime_inf h₁ h₂) (h.ge.trans inf_le_left))

/-- Disjointness of the two full inputs implies disjointness of two
selected input factors. -/
theorem disjoint_of_inf {I₁ I₂ J₁ J₂ : Ideal Plane}
    (h : (I₁ ⊓ I₂) ⊔ (J₁ ⊓ J₂) = ⊤) : I₁ ⊔ J₁ = ⊤ :=
  top_unique (h.ge.trans (sup_le_sup inf_le_left inf_le_left))

/-- Restrict the disjoint global union to the two disjoint blocks.
The inputs of each block must be disjoint from the other output. -/
theorem graph_parts {z : TVar μ ν lam → ℂ} {x : TVar μ₁ ν₁ lam₁ → ℂ}
    {y : TVar μ₂ ν₂ lam₂ → ℂ} (hz : z ∈ unionSet μ ν lam)
    (h₁ : Sum.elim (comp1 x) (Sum.elim (comp1 y) (comp1 z)) ∈ unionSet μ₁ μ₂ μ)
    (h₂ : Sum.elim (comp2 x) (Sum.elim (comp2 y) (comp2 z)) ∈ unionSet ν₁ ν₂ ν)
    (h₃ : Sum.elim (comp3 x) (Sum.elim (comp3 y) (comp3 z)) ∈ unionSet lam₁ lam₂ lam)
    (h₄ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal μ₂ (comp1 y)))
    (h₅ : IsCoprime (pointIdeal lam₁ (comp3 x)) (pointIdeal ν₂ (comp2 y)))
    (h₆ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal μ₁ (comp1 x)))
    (h₇ : IsCoprime (pointIdeal lam₂ (comp3 y)) (pointIdeal ν₁ (comp2 x))) :
    x ∈ unionSet μ₁ ν₁ lam₁ ∧ y ∈ unionSet μ₂ ν₂ lam₂ := by
  have hm : pointIdeal μ (comp1 z) = pointIdeal μ₁ (comp1 x) ⊓ pointIdeal μ₂ (comp1 y) :=
    h₁.2.2.2.2
  have hn : pointIdeal ν (comp2 z) = pointIdeal ν₁ (comp2 x) ⊓ pointIdeal ν₂ (comp2 y) :=
    h₂.2.2.2.2
  have hl : pointIdeal lam (comp3 z) =
      pointIdeal lam₁ (comp3 x) ⊓ pointIdeal lam₂ (comp3 y) := h₃.2.2.2.2
  obtain ⟨hc, he⟩ := hz.2.2.2
  rw [hm, hn] at hc he
  rw [hl] at he
  refine ⟨⟨h₁.1, h₂.1, h₃.1, disjoint_of_inf hc, first_inf he h₄ h₅ h₆ h₇⟩,
    ⟨h₁.2.1, h₂.2.1, h₃.2.1, ?_, ?_⟩⟩
  · rw [inf_comm (pointIdeal μ₁ _), inf_comm (pointIdeal ν₁ _)] at hc
    exact disjoint_of_inf hc
  · rw [inf_comm (pointIdeal μ₁ _), inf_comm (pointIdeal ν₁ _),
      inf_comm (pointIdeal lam₁ _)] at he
    exact first_inf he h₆ h₇ h₄ h₅

end
end UnionCorr.StanleySmooth.Horn.Etale
