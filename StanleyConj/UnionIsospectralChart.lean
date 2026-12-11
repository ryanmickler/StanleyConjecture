import StanleyConj.UnionChartFamily
import StanleyConj.UnionIsospectralProduct

/-!
# The ordered-spectrum equations on a monomial-basis chart

This ring represents the characteristic-polynomial conditions before reduction. It is not
identified here with a chart of Haiman's reduced Hilbert--Chow fibre product.
-/

open MvPolynomial

namespace UnionCorr.Isospectral

noncomputable section

variable {R : Type*} [CommRing R]
variable {μ : YoungDiagram} {z : ChartVar μ → R}
variable {ι : Type*} [Fintype ι]

/-- The ambient ring of a monomial-basis chart with ordered plane coordinates. -/
abbrev OrderedChartRing (μ : YoungDiagram) (ι : Type*) :=
  MvPolynomial (ι × Fin 2) (ChartRing μ)

/-- The two matrices on the universal family with ordered coordinates adjoined. -/
def orderedChartCoordinates (μ : YoungDiagram) (ι : Type*) :
    {z : ChartVar μ → OrderedChartRing μ ι // IsChartPoint μ z} :=
  chartHomEquiv μ (IsScalarTower.toAlgHom ℂ (ChartRing μ) (OrderedChartRing μ ι))

/-- The ordered points in the ambient ring of the chart. -/
def orderedChartPoints (μ : YoungDiagram) (ι : Type*) :
    ι → Fin 2 → OrderedChartRing μ ι :=
  fun i d => X (i, d)

/-- Equations obtained by comparing characteristic polynomials for the indicated family of
test polynomials. To test the ordered spectrum, one can use all plane polynomials. -/
def spectrumIdeal (z : ChartVar μ → R) (hz : IsChartPoint μ z)
    (P : ι → Fin 2 → R) :
    Ideal R :=
  Ideal.span (Set.range fun (fn : MvPolynomial (Fin 2) R × ℕ) =>
    ((ChartBasis.ev hz fn.1).charpoly - orderedPolynomial P fn.1).coeff fn.2)

/-- The spectrum equations vanish in the base ring exactly when every multiplication characteristic
polynomial factors according to the prescribed tuple. -/
theorem spectrumIdeal_eq_bot_iff (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) :
    spectrumIdeal z hz P = ⊥ ↔
      ∀ f, (ChartBasis.ev hz f).charpoly = orderedPolynomial P f := by
  rw [eq_bot_iff, spectrumIdeal, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, Ideal.mem_bot, Polynomial.coeff_sub, sub_eq_zero]
  exact ⟨fun h f => Polynomial.ext fun n => h (f, n), fun h ⟨f, n⟩ => congrArg
    (fun p : Polynomial R => p.coeff n) (h f)⟩

/-- Extending coefficients in the characteristic polynomial attached to a tuple specializes both
its points and the polynomial evaluated on them. -/
theorem map_orderedPolynomial {S : Type*} [CommRing S] (f : R →+* S)
    (P : ι → Fin 2 → R) (g : MvPolynomial (Fin 2) R) :
    (orderedPolynomial P g).map f =
      orderedPolynomial (fun i => f ∘ P i) (MvPolynomial.map f g) := by
  simp only [orderedPolynomial, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_eval f (P i) g]

/-- Each coefficient of the characteristic-polynomial spectrum equation commutes with base change. -/
private theorem map_spectrumCoeff {S : Type*} [CommRing S] (f : R →+* S)
    (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) (g : MvPolynomial (Fin 2) R) (n : ℕ) :
    f (((ChartBasis.ev hz g).charpoly - orderedPolynomial P g).coeff n) =
      ((ChartBasis.ev (hz.map f) (MvPolynomial.map f g)).charpoly -
      orderedPolynomial (fun i => f ∘ P i) (MvPolynomial.map f g)).coeff n := by
  rw [← Polynomial.coeff_map, Polynomial.map_sub, ← ChartBasis.charpoly_map_ev hz f,
    map_orderedPolynomial]

/-- The ordered-spectrum equations specialize exactly along a surjective coefficient map. -/
theorem map_spectrumIdeal_of_surjective {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) :
    Ideal.map f (spectrumIdeal z hz P) =
      spectrumIdeal (f ∘ z) (hz.map f) (fun i => f ∘ P i) := by
  rw [spectrumIdeal, Ideal.map_span, spectrumIdeal]
  congr 1
  ext b
  constructor
  · rintro ⟨_, ⟨⟨g, n⟩, rfl⟩, rfl⟩
    exact ⟨(MvPolynomial.map f g, n), (map_spectrumCoeff f hz P g n).symm⟩
  · rintro ⟨⟨g, n⟩, rfl⟩
    obtain ⟨g', rfl⟩ := MvPolynomial.map_surjective (σ := Fin 2) f hf g
    exact ⟨_, ⟨(g', n), rfl⟩, map_spectrumCoeff f hz P g' n⟩

/-- The ordered-spectrum chart ring, before taking its reduction. -/
abbrev OrderedSpectrumChart (μ : YoungDiagram) (ι : Type*) [Fintype ι] :=
  OrderedChartRing μ ι ⧸ spectrumIdeal (orderedChartCoordinates μ ι).1
    (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι)

/-- The canonical quotient of the ambient chart has the ordered spectrum of its universal
ordered coordinates. -/
theorem orderedSpectrumChart_universal (μ : YoungDiagram) (ι : Type*) [Fintype ι] :
    let J := spectrumIdeal (orderedChartCoordinates μ ι).1
      (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι)
    let q := Ideal.Quotient.mk J
    ∀ f, (ChartBasis.ev ((orderedChartCoordinates μ ι).2.map q) f).charpoly =
      orderedPolynomial (fun i => q ∘ orderedChartPoints μ ι i) f := by
  dsimp only
  apply (spectrumIdeal_eq_bot_iff _ _).mp
  rw [← map_spectrumIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    (orderedChartCoordinates μ ι).2 (orderedChartPoints μ ι), Ideal.map_quotient_self]

/-- A map from the ambient chart factors through the spectrum quotient if the specified
family over the target has the ordered spectrum. If the map is surjective the converse holds. -/
theorem spectrumIdeal_le_ker_of_charpoly {S : Type*} [CommRing S] (f : R →+* S)
    (hz : IsChartPoint μ z) (P : ι → Fin 2 → R)
    (h : ∀ g, (ChartBasis.ev (hz.map f) g).charpoly =
      orderedPolynomial (fun i => f ∘ P i) g) :
    spectrumIdeal z hz P ≤ RingHom.ker f := by
  rw [spectrumIdeal, Ideal.span_le, Set.range_subset_iff]
  rintro ⟨g, n⟩
  apply RingHom.mem_ker.mpr
  rw [map_spectrumCoeff f hz P g n, h, sub_self, Polynomial.coeff_zero]

/-- One can read the ordered spectrum from the two matrices of the chart family. -/
theorem hasOrderedSpectrum_pointIdeal_iff
    (hz : IsChartPoint μ z) (P : ι → Fin 2 → R) :
    HasOrderedSpectrum (pointIdeal μ z) P ↔
      ∀ f, (ChartBasis.ev hz f).charpoly = orderedPolynomial P f := by
  constructor
  · intro hP f
    exact (ChartBasis.charpoly_ev_eq_lmul hz f).trans (hP.charpoly_eq f)
  · intro hP
    let hI := (chart_monomialBasis μ z hz).1
    let b : Module.Basis (Cell μ) R (MvPolynomial (Fin 2) R ⧸ pointIdeal μ z) :=
      Module.Basis.mk hI.1 hI.2.ge
    refine ⟨Module.Finite.of_basis b, Module.Free.of_basis b, fun f => ?_⟩
    exact (ChartBasis.charpoly_ev_eq_lmul hz f).symm.trans (hP f)

/-- In the reduced spectrum chart, evaluation at every ordered point annihilates
the chart family ideal. This gives the closed immersion into the product of
copies of the tautological family used in Haiman, §3.7 before equation (37). -/
theorem eval_mem_spectrumIdeal_radical_of_mem_pointIdeal
    (hz : IsChartPoint μ z) (P : ι → Fin 2 → R)
    {a : MvPolynomial (Fin 2) R} (ha : a ∈ pointIdeal μ z) (i : ι) :
    eval (P i) a ∈ (spectrumIdeal z hz P).radical := by
  let J := spectrumIdeal z hz P
  let T := R ⧸ J.radical
  let q := Ideal.Quotient.mk J.radical
  have hmap : spectrumIdeal (q ∘ z) (hz.map q) (fun i => q ∘ P i) = ⊥ := by
    rw [← map_spectrumIdeal_of_surjective q Ideal.Quotient.mk_surjective hz P]
    exact Ideal.map_mk_eq_bot_of_le Ideal.le_radical
  have hs := (hasOrderedSpectrum_pointIdeal_iff (hz.map q) _).mpr
    ((spectrumIdeal_eq_bot_iff _ _).mp hmap)
  have ha' : MvPolynomial.map q a ∈ pointIdeal μ (q ∘ z) := by
    rw [← map_pointIdeal q hz]
    exact Ideal.mem_map_of_mem _ ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (eval (P i) a) = 0
  rw [map_eval]
  rcases subsingleton_or_nontrivial T with hT | hT
  · exact Subsingleton.elim _ _
  · let : IsReduced T := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical J)
    exact (hs.isNilpotent_eval_of_mem ha' i).eq_zero

end

end UnionCorr.Isospectral
