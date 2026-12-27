import StanleyConj.HookRibbonPrefixSignatureTransfer
import StanleyConj.HookRibbonInitialPrefixCount
import StanleyConj.HookRibbonInitialForce
import StanleyConj.HookRibbonInitialRectangleDiagonal

/-!
# Counting the full standard planes

We compare the leading counts in §§3–5 of `prefix_count.md` at
`6ea539c`. The support bound and the estimate on missing planes give an
exact count of full standard planes. Only the comparison with circular
facets needs the conclusion of §5.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset

/-- A fixed error in dimension `r` cannot make up for even one
additional contribution in dimension `r+1`. -/
theorem le_of_choose_error {k f r C : ℕ}
    (h : ∀ n ≥ 2*r, k * n.choose (r+1) ≤ f * n.choose (r+1) + C * n.choose r) :
    k ≤ f := by
  by_contra! hfk
  let n := 2*r + C*(r+1) + 1
  have hu := (Nat.mul_le_mul_right _ (show f+1 ≤ k from hfk)).trans (h n (by unfold n; omega))
  rw [Nat.succ_mul] at hu
  have hlt := choose_dominates (n := n) (r := r) (c := C) (by unfold n; omega)
  omega

variable {E K : Type} [Fintype E] [DecidableEq E] [Field K]
  {m : MonomialOrder.{0,0} E} {I : Ideal (MvPolynomial E K)}

/-- At cutoff zero the only possible standard monomial is the unit.
It is standard precisely when the empty plane is standard. -/
theorem DegreeFirst.planes_zero (hm : DegreeFirst m) (I : Ideal (MvPolynomial E K)) :
    filteredHilbert (I.restrictScalars K) 0 = (standardPlanes m I 0).card := by
  apply le_antisymm
  · rw [hm.filteredHilbert_eq]
    have hz : ∀ e ∈ standardBall m (I.restrictScalars K) 0, e = 0 :=
      fun e he => (Finsupp.degree_eq_zero_iff _).mp
        (Nat.eq_zero_of_le_zero (mem_standardBall.mp he).1)
    refine card_le_card_of_injOn (fun _ => ∅) ?_ ?_
    · intro e he
      refine mem_standardPlanes.mpr ⟨card_empty, ?_⟩
      intro f hf hn hs
      exact (mem_standardBall.mp he).2 ⟨f,hf,hn,
        (Finsupp.support_eq_empty.mp (subset_empty.mp hs)).trans (hz e he).symm⟩
    · intro x hx y hy _
      exact (hz x hx).trans (hz y hy).symm
  · simpa only [Nat.choose_zero_right, mul_one] using hm.planes_lower I 0 0

/-- If the Hilbert function counts monomials on a family of supports
of size at most `d`, then any degree-first order with the same support
bound has exactly as many full standard planes as size-`d` supports.
No purity or radicality assumption on the initial ideal is needed. -/
theorem DegreeFirst.card_standardPlanes_of_faceSum (hm : DegreeFirst m)
    {d : ℕ} {Δ : Finset (Finset E)} (hs : SupportBound m I d)
    (hd : ∀ S ∈ Δ, S.card ≤ d)
    (hh : ∀ n : ℕ, filteredHilbert (I.restrictScalars K) n = ∑ S ∈ Δ, n.choose S.card) :
    (standardPlanes m I d).card = (Δ.filter (fun S => S.card = d)).card := by
  cases d with
  | zero =>
    have he := fun S hS => Nat.eq_zero_of_le_zero (hd S hS)
    rw [← hm.planes_zero, hh, filter_true_of_mem he]
    calc
      _ = ∑ _S ∈ Δ, (1 : ℕ) :=
        sum_congr rfl fun S hS => by rw [he S hS, Nat.choose_zero_right]
      _ = _ := by simp
  | succ r =>
    apply le_antisymm
    · apply le_of_choose_error (r := r) (C := Δ.card)
      intro n hn
      exact (hm.planes_lower I _ n).trans ((hh n).le.trans (face_sum_bound Δ hd hn))
    · obtain ⟨C,hC⟩ := hm.planes_upper hs
      apply le_of_choose_error (r := r) (C := C)
      intro n hn
      exact (face_sum_lower Δ _ n).trans ((hh n).ge.trans (hC n hn))

/-- The prefix completion representatives are precisely the
maximum-size supports used in the Hilbert coefficient comparison. -/
theorem prefixFacets_eq_filter (a b : ℕ) :
    prefixFacets a b = (prefixFaces a b).filter (fun S => S.card = (a+b+1)^2-1) := by
  ext S
  rw [mem_prefixFacets_iff_card, mem_filter]

/-- Each prefix facet contributes a full exact-support binomial
at every cutoff in the quotient by the circular vanishing ideal. -/
theorem prefixFacets_choose_le (a b n : ℕ) :
    (prefixFacets a b).card * n.choose ((a+b+1)^2-1) ≤
      filteredHilbert ((Zideal a b).restrictScalars ℂ) n := by
  rw [filteredHilbert_Zideal, prefixFacets_eq_filter]
  exact face_sum_lower _ _ _

/-- The number of prefix facets equals the number of full standard
planes in the chain order, independently of label compatibility. -/
theorem prefixFacets_card_eq_standardPlanes (a b : ℕ) :
    (prefixFacets a b).card =
      (standardPlanes (chainOrder _) (Zideal a b) ((a+b+1)^2-1)).card := by
  rw [prefixFacets_eq_filter]
  exact ((chainOrder_degreeFirst _).card_standardPlanes_of_faceSum (supportBound_Zideal a b)
    (fun _ hS => prefixFaces_card_le hS) (filteredHilbert_Zideal a b)).symm

/-- The conclusion of §5 for the two largest supports of each
full standard plane. No condition on smaller supports is imposed. -/
def StandardPlanesCompatible (a b : ℕ) : Prop :=
  ∀ S ∈ supports (a+b+1) a b, ∀ T ∈ supports (a+b+1) b a,
    StandardPlane (chainOrder _) (Zideal a b) (pairPlane S T) →
      compatible (a+b+1) (label S) (label T) = true

variable {a b : ℕ}

/-- Compatibility puts every full standard plane in the image of
the circular facets under the physical coordinate identification. -/
theorem StandardPlanesCompatible.subset (h : StandardPlanesCompatible a b) :
    standardPlanes (chainOrder _) (Zideal a b) ((a+b+1)^2-1) ⊆
      (circularFacets a b).image (fun F => F.map siteEquiv.toEmbedding) := by
  intro F hF
  obtain ⟨S,T,rfl⟩ := exists_pairPlane F
  obtain ⟨hc,hs⟩ := mem_standardPlanes.mp hF
  obtain ⟨hu,hv⟩ := supports_of_top_plane hc hs
  refine mem_image.mpr ⟨S.disjSum T,?_,rfl⟩
  exact mem_image.mpr ⟨(S,T),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,h S hu T hv hs⟩,rfl⟩

/-- The prefix-to-circular facet inequality in all ranks assuming
only compatibility of the labels of full standard planes. -/
theorem prefixFacets_card_le (h : StandardPlanesCompatible a b) :
    (prefixFacets a b).card ≤ (circularFacets a b).card := by
  rw [prefixFacets_card_eq_standardPlanes]
  exact (card_le_card h.subset).trans card_image_le

/-- Conversely, the geometric facet exclusion of
`HookRibbonInitialRectangleDiagonal` makes every circular facet a full
standard plane, regardless of the conclusion of §5. -/
theorem circularFacets_subset_standardPlanes (a b : ℕ) :
    (circularFacets a b).image (Finset.map siteEquiv.toEmbedding) ⊆
      standardPlanes (chainOrder _) (Zideal a b) ((a+b+1)^2-1) := by
  intro F hF
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hF
  refine mem_standardPlanes.mpr ⟨(card_map _).trans (card_facet hS),?_⟩
  intro f hf hn hs
  obtain ⟨n,hp,hd⟩ := le_smul_siteExponent hs
  obtain ⟨g,hg,hg₀,he⟩ := exists_degree_of_le (chainOrder _) hf hn hd
  exact excludeFacetPowers_holds a b S hS n hp g hg hg₀ he

/-- The circular facet count is unconditionally bounded by the
prefix facet count. -/
theorem circularFacets_card_le_prefixFacets (a b : ℕ) :
    (circularFacets a b).card ≤ (prefixFacets a b).card := by
  rw [prefixFacets_card_eq_standardPlanes]
  have h := card_le_card (circularFacets_subset_standardPlanes a b)
  rwa [card_image_of_injective _ (map_injective _)] at h

/-- Compatibility of all full standard planes therefore gives
equality of the two leading counts in every rank. -/
theorem StandardPlanesCompatible.card_eq (h : StandardPlanesCompatible a b) :
    (prefixFacets a b).card = (circularFacets a b).card :=
  le_antisymm (prefixFacets_card_le h) (circularFacets_card_le_prefixFacets a b)

end SymFun.HookRibbon.Circular
