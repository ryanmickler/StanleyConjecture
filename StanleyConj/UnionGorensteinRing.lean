import StanleyConj.UnionGorenstein
import StanleyConj.UnionTypeOne
import StacksFrontier.RingTheory.Dualizing.FlatLocalGorenstein

/-!
# The union correspondence is Gorenstein

For positive input sizes summing to the output size,
`UnionCorr.Isospectral.union_isGorensteinRing` applies the last Betti
number calculation to the coordinate ring of the reduced closure of the
graph of disjoint union. Localization is at an arbitrary prime. The
conclusion uses the dualizing-complex definition in Axiom Math Stacks.
The two external inputs are Haiman's flatness and perfect pairing for
the isospectral cover. See `UnionProcesiFreeOpen` and `UnionGorensteinHaiman`.

The argument follows §3 of the unpublished working note *The canonical
bundle of the union correspondence* (16 December 2026). See
`notes/grojnowski_union/gorenstein.md` for the outline and the sources. The
equivariant line of the pairing is forgotten in this proof.
-/

namespace UnionCorr.Isospectral
open CategoryTheory MvPolynomial IsLocalRing
open scoped TensorProduct
set_option maxSynthPendingDepth 6
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- For positive input sizes summing to the output size, at each prime
of the triple chart containing the image of `unionIdeal`, the extended
ideal in the localization satisfies `GorensteinQuotientInCodimension`
in codimension twice the size of `lam`. -/
theorem unionChart_type_one (μ ν lam : YoungDiagram)
    (hμ : 0 < μ.size) (hν : 0 < ν.size) (hs : μ.size + ν.size = lam.size)
    (q : Ideal (TripleChartRing μ ν lam)) [q.IsPrime]
    (hq : (unionIdeal μ ν lam).map (tripleChartCoordinateMap μ ν lam).toRingHom ≤ q) :
    GorensteinQuotientInCodimension
      (((unionIdeal μ ν lam).map (tripleChartCoordinateMap μ ν lam).toRingHom).map
        (algebraMap (TripleChartRing μ ν lam) (Localization.AtPrime q))) (2 * lam.size) := by
  have h (ρ : YoungDiagram) : Fintype.card (Cell ρ) = ρ.size := by
    simp [Cell, YoungDiagram.size]
  let e : Cell lam ≃ Cell μ ⊕ Cell ν :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, h, h, h, hs])
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((h μ).symm ▸ hμ : 0 < Fintype.card (Cell μ))
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp ((h ν).symm ▸ hν : 0 < Fintype.card (Cell ν))
  rw [Ideal.map_map]
  exact unionAtPrime_gorenstein q e i j hq

/-- When the sizes add, the quotient by the vanishing ideal in border
coordinates is isomorphic to the quotient by its image in the product
chart ring. -/
def unionChartQuotientEquiv (μ ν lam : YoungDiagram) (hs : μ.size + ν.size = lam.size) :
    (MvPolynomial (TVar μ ν lam) ℂ ⧸ unionIdeal μ ν lam) ≃+*
      (TripleChartRing μ ν lam ⧸
        (unionIdeal μ ν lam).map (tripleChartCoordinateMap μ ν lam).toRingHom) := by
  let f := (tripleChartCoordinateMap μ ν lam).toRingHom
  let I := unionIdeal μ ν lam
  let g := (Ideal.Quotient.mk (I.map f)).comp f
  have h (ρ : YoungDiagram) : Fintype.card (Cell ρ) = ρ.size := by
    simp [Cell, YoungDiagram.size]
  let e : Cell lam ≃ Cell μ ⊕ Cell ν :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, h, h, h, hs])
  have hf : Function.Surjective f := tripleChartCoordinateMap_surjective μ ν lam
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hf
  have he : RingHom.ker g = I := by
    rw [show RingHom.ker g = Ideal.comap f (I.map f) from by
      ext x
      exact Ideal.Quotient.eq_zero_iff_mem, Ideal.comap_map_of_surjective _ hf]
    exact sup_eq_left.mpr (ker_tripleChartCoordinateMap_le_unionIdeal e)
  exact (Ideal.quotEquivOfEq he.symm).trans (RingHom.quotientKerEquivOfSurjective hg)

/-- To check a quotient on all primes one may work in an isomorphic
presentation and localize the ambient ring before taking the quotient.
The last Betti criterion is required at every prime containing the ideal. -/
theorem isGorensteinRing_of_local_criterion {S B : Type} [CommRing S] [CommRing B]
    [IsNoetherianRing B] (I : Ideal S) (e : B ≃+* S ⧸ I) (c : ℕ) (hc : 0 < c)
    (h : ∀ (q : Ideal S) [q.IsPrime], I ≤ q →
      GorensteinQuotientInCodimension (I.map (algebraMap S (Localization.AtPrime q))) c) :
    Dualizing.IsGorensteinRing B := by
  intro Q hQ
  let P : Ideal (S ⧸ I) := Q.comap e.symm.toRingHom
  let q : Ideal S := P.comap (Ideal.Quotient.mk I)
  have hq : I ≤ q := fun x hx => show Ideal.Quotient.mk I x ∈ P by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact P.zero_mem
  obtain ⟨hreg,⟨hloc,hcm⟩,hd,⟨F,hfin,hb⟩,ht⟩ := h q hq
  let t := (UnionCorr.TypeOne.quotientLocalEquiv I P).trans
    (Localization.localRingEquiv P Q e.symm rfl)
  have hG := UnionCorr.TypeOne.gorenstein_of_last_betti_one
    (I.map (algebraMap S (Localization.AtPrime q))) c hc hcm hd F hfin hb ht
  exact Dualizing.isGorensteinLocalRing_of_ringEquiv t.symm hG

/-- The union correspondence is Gorenstein on every product of Hilbert
charts for two positive input sizes summing to the output size. The ring
uses the original vanishing ideal of the disjoint union graph. The proof
applies to every prime, without any assumption on the monomial point,
its Littlewood–Richardson coefficient or its tangent cone. -/
theorem union_isGorensteinRing (μ ν lam : YoungDiagram)
    (hμ : 0 < μ.size) (hν : 0 < ν.size) (hs : μ.size + ν.size = lam.size) :
    Dualizing.IsGorensteinRing (MvPolynomial (TVar μ ν lam) ℂ ⧸ unionIdeal μ ν lam) := by
  have hpos : 0 < 2 * lam.size := by omega
  exact isGorensteinRing_of_local_criterion (S := TripleChartRing μ ν lam)
    (B := MvPolynomial (TVar μ ν lam) ℂ ⧸ unionIdeal μ ν lam)
    ((unionIdeal μ ν lam).map (tripleChartCoordinateMap μ ν lam).toRingHom)
    (unionChartQuotientEquiv μ ν lam hs) (2 * lam.size) hpos
    (fun q _ hq => unionChart_type_one μ ν lam hμ hν hs q hq)

end
end UnionCorr.Isospectral
