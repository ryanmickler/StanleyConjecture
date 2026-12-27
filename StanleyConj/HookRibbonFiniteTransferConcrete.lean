import StanleyConj.HookRibbonFiniteTransferPrefixBasis
import StanleyConj.HookRibbonRidgeMoment

/-!
# Parameter tests and disjoint intervals for the two concrete orders

The prefix side is unconditional by the shelling of
`bdd_circular_heights.md` at `52e4bc7` §4 and the scheme straightening.
We apply the finite Hall comparison in
`StanleyConj/HookRibbonParameterIntervals.lean` to the common scheme
quotient. The circular side uses face coefficients in matrix
coordinates, with the lower sets initially specified on the two lines.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.FiniteTransfer

open Geo Finset MvPolynomial

variable {a b m n : ℕ} {D F : Fin m → Finset (Site (a+b+1))}

/-- The concrete parameter cutoff of the Hall comparison. The matrix
on the circular side uses this cutoff plus the facet size. -/
def prefixCutoff (a b : ℕ) : ℕ :=
  matchingCutoff (prefixFacets a b).card (facetSize a b) (facetSize a b)

/-- **The two tests in the scheme quotient.** The prefix generators
and their sizes are the actual prefix bottoms. Only the circular
standardness, circular product basis and size of the circular lower
ends enter as inputs. The parameter cutoff is arbitrary. -/
theorem concrete_parameterTests
    (hh : ∀ f ∈ Pivot.fibreIdeal a b, f ≠ 0 →
      ((chainOrder (a+b+1)).degree f).support ∉ matrixFaces a b)
    (hb : ProductBasis ℂ (matrixFaces a b) (facetSize a b) (n + facetSize a b)
      (fun i => siteExponent (D i)) (fun i => (D i).card))
    (hs : ∀ i, (D i).card ≤ facetSize a b) :
    ∃ A : Matrix (Fin (facetSize a b)) (NCoord (a+b+1)) ℂ,
      ParameterTests (a := a) (b := b) (prefixFacets a b)
        (fun S => (prefixBottom a b S).card) D n
        (action (Ideal.Quotient.mkₐ ℂ (Pivot.fibreIdeal a b)) A)
        (fun i => Ideal.Quotient.mk (Pivot.fibreIdeal a b) (monomial (siteExponent (D i)) 1))
        (fun S => Ideal.Quotient.mk (Pivot.fibreIdeal a b)
          (monomial (Shelling.squarefreeExponent (prefixBottom a b S)) 1)) := by
  refine parameterTests_of_bases (P := prefixFacets a b)
    (r := fun S => (prefixBottom a b S).card) (D := D) (n := n)
    (u := fun i => siteExponent (D i))
    (v := fun S => Shelling.squarefreeExponent (prefixBottom a b S))
    (Pivot.fibreIdeal a b) (prefix_degreeFirst _) (chainOrder_degreeFirst _)
    ?_ ?_ hs (prefix_leading a b) hh (fun _ => prefix_productBasis ℂ a b _) hb
  · intro i
    exact ((Shelling.degree_squarefreeExponent ((D i).map siteEquiv.toEmbedding)).trans
      (card_map _)).le
  · exact fun S _ => (Shelling.degree_squarefreeExponent _).le

/-- The independent truncated products and the degree-bounded spans
already imply the reverse count, before any comparison of first moments.
Use every generator as an allowed label in the finite Hall test. -/
theorem card_le_of_parameterTests {X K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {P : Finset X} {r : X → ℕ}
    {L : (Fin (facetSize a b) →₀ ℕ) → M →ₗ[K] M} {c : Fin m → M} {g : X → M}
    (h : ParameterTests (a := a) (b := b) P r D n L c g)
    (hs : ∀ i, (D i).card ≤ facetSize a b)
    (hcut : matchingCutoff P.card (facetSize a b) (facetSize a b) ≤ n) :
    m ≤ P.card := by
  classical
  let G := fun z : ↥P × ↥(fullPowers (facetSize a b) (n + facetSize a b)) =>
    L z.2.val (g z.1.val)
  have hspan (z : Fin m × ↥(fullPowers (facetSize a b) n)) :
      L z.2.val (c z.1) ∈ Submodule.span K
        (G '' ((univ ×ˢ univ : Finset (↥P × ↥(fullPowers (facetSize a b)
          (n + facetSize a b)))) : Set _)) := by
    rw [← Submodule.mem_comap]
    refine (Submodule.span_le.mpr ?_) (h.2.2 z.1)
    rintro _ ⟨j,β,hβ,rfl⟩
    have he : β.degree ≤ facetSize a b :=
      (Nat.le_add_left _ _).trans (hβ.trans (hs z.1))
    apply Submodule.mem_comap.mpr
    rw [h.1]
    exact Submodule.subset_span ⟨(j,⟨_,fullPowers_add z.2.property he⟩),
      mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩
  obtain ⟨e,_⟩ := match_of_truncated_products (fun _ => univ) _ G h.2.1 hspan
    (by simpa using hcut)
  simpa using Fintype.card_le_of_injective e e.injective

/-- **Disjoint circular intervals for all prefix facets.** Given a
Boolean partition of the circular complex with its basis at the one
required cutoff and standardness in the chain order, only a facet count
inequality and a first moment bound on the prefix side remain. The
circular first moment estimate is `circular_first_moment`. -/
theorem concrete_intervals
    (hf : univ.image F = circularFacets a b) (hp : Shelling.BooleanIntervals D F)
    (hh : ∀ f ∈ Pivot.fibreIdeal a b, f ≠ 0 →
      ((chainOrder (a+b+1)).degree f).support ∉ matrixFaces a b)
    (hb : ProductBasis ℂ (matrixFaces a b) (facetSize a b) (prefixCutoff a b + facetSize a b)
      (fun i => siteExponent (D i)) (fun i => (D i).card))
    (hn : (prefixFacets a b).card ≤ (circularFacets a b).card)
    (hd : (2*a*b+a+b) * (prefixFacets a b).card ≤
      2 * ∑ S ∈ prefixFacets a b, (prefixBottom a b S).card) :
    ∃ R H : Finset (NCoord (a+b+1)) → Finset (Site (a+b+1)),
      (∀ S ∈ prefixFacets a b, H S ∈ circularFacets a b) ∧
      (∀ S ∈ prefixFacets a b, R S ⊆ H S) ∧
      (∀ S ∈ prefixFacets a b, (R S).card = (prefixBottom a b S).card) ∧
      (∀ S ∈ prefixFacets a b, ∀ T ∈ prefixFacets a b, S ≠ T →
        ¬ (R S ⊆ H T ∧ R T ⊆ H S)) := by
  have hs (i : Fin m) : (D i).card ≤ facetSize a b := by
    have hi : F i ∈ circularFacets a b := hf ▸ mem_image_of_mem _ (mem_univ i)
    exact (card_le_card (hp.1 i)).trans_eq (card_facet hi)
  obtain ⟨A,h⟩ := concrete_parameterTests hh hb hs
  have hrev := card_le_of_parameterTests h hs le_rfl
  have hsum := (circular_first_moment hf hp).trans ((Nat.mul_le_mul_left _ hrev).trans hd)
  exact h.intervals hf hp (hn.trans_eq (circularFacets_card_of_intervals hf hp))
    (by omega) le_rfl

/-- The concrete disjoint intervals give the prefix comparison in
every degree, with the same hypotheses as `concrete_intervals`. -/
theorem concrete_prefixCountBound
    (hf : univ.image F = circularFacets a b) (hp : Shelling.BooleanIntervals D F)
    (hh : ∀ f ∈ Pivot.fibreIdeal a b, f ≠ 0 →
      ((chainOrder (a+b+1)).degree f).support ∉ matrixFaces a b)
    (hb : ProductBasis ℂ (matrixFaces a b) (facetSize a b) (prefixCutoff a b + facetSize a b)
      (fun i => siteExponent (D i)) (fun i => (D i).card))
    (hn : (prefixFacets a b).card ≤ (circularFacets a b).card)
    (hd : (2*a*b+a+b) * (prefixFacets a b).card ≤
      2 * ∑ S ∈ prefixFacets a b, (prefixBottom a b S).card) :
    PrefixCountBound a b := by
  obtain ⟨R,H,hH,hR,hc,he⟩ := concrete_intervals hf hp hh hb hn hd
  exact prefixCountBound_of_intervals R H hH hR (fun i hi => (hc i hi).le) he

end SymFun.HookRibbon.Circular.FiniteTransfer
