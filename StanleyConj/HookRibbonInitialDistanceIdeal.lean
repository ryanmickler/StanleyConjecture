import StanleyConj.HookRibbonInitialLeastWeight
import StanleyConj.HookRibbonInitialLineDilation
import StanleyConj.HookRibbonInitialTraceSum

/-!
# The distance ideal and the chain order

Codex, `prefix_count.md` §4 at 6ea539c (unpublished). The leading
exponents of J and I coincide for the chain order. The proof lifts a
single distance layer and uses scalar homogeneity only for the original
vanishing ideal.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {a b p : ℕ} {f : MvPolynomial (NCoord (a+b+1)) ℂ}

/-- J in §4, with the original unscaled distance on physical positions. -/
def distanceIdeal (a b : ℕ) := leastWeightIdeal arrowLength (Zideal a b)

/-- Set-theoretic interpretation of the special fibre. -/
theorem zeroLocus_distanceIdeal (a b : ℕ) :
    zeroLocus ℂ (distanceIdeal a b) = weightLimit arrowLength (Zset a b) :=
  zeroLocus_leastWeightIdeal _ _

/-- Scalar dilation of Z allows us to keep only the required
ordinary degree before or after lifting a distance layer. -/
theorem degreePiece_mem_Zideal (hf : f ∈ Zideal a b) (n : ℕ) :
    weightPiece (fun _ => 1) n f ∈ Zideal a b :=
  weightPiece_mem (fun _ hx _ hz => by simpa using Zset_scale hx hz) hf n

/-- A support restriction keeping the leading term keeps the degree. -/
theorem degree_of_support_between {E : Type} {m : MonomialOrder.{0,0} E}
    {f g : MvPolynomial E ℂ} (hd : m.degree f ∈ g.support)
    (h : ∀ e ∈ g.support, e ≼[m] m.degree f) :
    g ≠ 0 ∧ m.degree g = m.degree f := by
  exact ⟨fun hz => by simp [hz] at hd,
    m.toSyn.injective (le_antisymm (m.degree_le_iff.mpr h) (m.le_degree hd))⟩

/-- The leading exponent of a nonzero member of J already leads
a relation in I. Longer terms in the lifted layer are smaller in
the chain order after extracting the ordinary degree. -/
theorem distanceIdeal_lift_lead (hf : f ∈ distanceIdeal a b) (hn : f ≠ 0) :
    ∃ g ∈ Zideal a b, g ≠ 0 ∧ (chainOrder _).degree g = (chainOrder _).degree f := by
  let m := chainOrder (a+b+1)
  let d := m.degree f
  obtain ⟨g,hg,hc⟩ := liftsLayers_of_mem hf (totalLength d)
  change ∀ e, totalLength e ≤ totalLength d →
    coeff e g = if totalLength e = totalLength d then coeff e f else 0 at hc
  refine ⟨_,degreePiece_mem_Zideal hg d.degree,degree_of_support_between ?_ ?_⟩
  · rw [mem_support_weightPiece,weight_const_one,mem_support_iff,hc d le_rfl,ite_eq_left rfl]
    exact ⟨m.coeff_degree_ne_zero_iff.mpr hn,rfl⟩
  intro e he
  rw [mem_support_weightPiece,weight_const_one,mem_support_iff] at he
  rcases lt_or_ge (totalLength d) (totalLength e) with h|h
  · exact le_of_lt ((chainOrderWith_lt_iff _ _ _).mpr (.inr ⟨he.2,.inl h⟩))
  apply m.le_degree
  rw [mem_support_iff]
  exact fun hz => he.1 (by rw [hc e h,hz]; simp)

/-- The degree and distance pieces containing a leading term of I
give a member of J with the same leading exponent. -/
theorem Zideal_distance_lead (hf : f ∈ Zideal a b) (hn : f ≠ 0) :
    ∃ g ∈ distanceIdeal a b, g ≠ 0 ∧ (chainOrder _).degree g = (chainOrder _).degree f := by
  let m := chainOrder (a+b+1)
  let d := m.degree f
  have h := degreePiece_mem_Zideal hf d.degree
  have hm : ∀ e ∈ (weightPiece (fun _ => 1) d.degree f).support,
      totalLength d ≤ totalLength e := by
    intro e he
    rw [mem_support_weightPiece,weight_const_one] at he
    exact chainOrder_minLength he.1 he.2
  refine ⟨_,weightPiece_mem_leastWeightIdeal (w := arrowLength) h hm,
    degree_of_support_between ?_ ?_⟩
  · rw [mem_support_weightPiece,mem_support_weightPiece,weight_const_one]
    exact ⟨⟨m.degree_mem_support hn,rfl⟩,rfl⟩
  intro e he
  rw [mem_support_weightPiece,mem_support_weightPiece] at he
  exact m.le_degree he.1.1

/-- The same coordinate planes have exclusively standard monomials
for I and J. This includes every power and all mixed multiplicities. -/
theorem avoidsPlane_distanceIdeal_iff (a b : ℕ) (F : Finset (NCoord (a+b+1))) :
    AvoidsPlane (chainOrder _) F (distanceIdeal a b) ↔
    AvoidsPlane (chainOrder _) F (Zideal a b) := by
  constructor
  · intro h _ hf hn hs
    obtain ⟨g,hg,hg',he⟩ := Zideal_distance_lead hf hn
    exact h g hg hg' (by rwa [he])
  · intro h _ hf hn hs
    obtain ⟨g,hg,hg',he⟩ := distanceIdeal_lift_lead hf hn
    exact h g hg hg' (by rwa [he])

end SymFun.HookRibbon.Circular
