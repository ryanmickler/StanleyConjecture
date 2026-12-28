import StanleyConj.HoneycombJoin
import StanleyConj.SmoothHornEtale

/-!
# First-order disjoint unions in Geometric KTT

Suppose that two families over the dual numbers have comaximal ideals and that a third family has
the intersection as its ideal. `joined_jet_tangent` shows that the three velocities form one
tangent vector of the reduced union correspondence at the triple of residue points.
`GenKTTDisjointLift.lean` applies this in each of the three diagrams to relate tangent vectors of
the two children to a tangent vector of the parent. This is the disjoint-support step after (2)
in §2 of `notes/geometric_ktt/horn_separation.md`.
-/

namespace UnionCorr.KTT

open Isospectral MvPolynomial StanleySmooth StanleySmooth.Horn WGA
open scoped TensorProduct

/-- A commutative ring is reduced if its localizations at all maximal ideals are regular local
rings. Reducedness can be tested at maximal ideals, and each regular local ring is a domain. -/
private theorem reduced_of_regular_maximal {R : Type} [CommRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal], _root_.IsRegularLocalRing (Localization.AtPrime m)) :
    IsReduced R := by
  apply isReduced_ofLocalizationMaximal
  intro m hm
  have := h m
  have := _root_.IsRegularLocalRing.isDomain (Localization.AtPrime m)
  infer_instance

set_option maxSynthPendingDepth 6 in
/-- The Hilbert chart ring is reduced. It embeds into its third tensor power
by the output inclusion, split by evaluation on the diagonal.
All maximal localizations of the triple chart are regular local domains. -/
private theorem isReduced_chartRing (ρ : YoungDiagram) : IsReduced (ChartRing ρ) := by
  have : IsReduced (TripleChartRing ρ ρ ρ) :=
    reduced_of_regular_maximal regular_tripleChart_atMaximal
  let p := AlgHom.id ℂ (ChartRing ρ)
  have h : Function.LeftInverse (tripleChartEvaluation p p p) (tripleChartOutput ρ ρ ρ) :=
    fun a => AlgHom.congr_fun (tripleChartEvaluation_factors p p p).2.2 a
  exact isReduced_of_injective _ h.injective

/-- Let `|τ| = |ρ| + |σ|`. If a family `z` over `R` is the disjoint union of `x` and `y`, the
triple `(x, y, z)` satisfies every equation of the reduced union correspondence, as an identity
in `R`. The proof uses that the chart rings of the two inputs are reduced. `R` may have nilpotent
elements. -/
private theorem joined_equations {ρ σ τ : YoungDiagram} (hs : τ.size = ρ.size + σ.size)
    {R : Type} [CommRing R] [Algebra ℂ R]
    {x : ChartVar ρ → R} {y : ChartVar σ → R} {z : ChartVar τ → R}
    (h : Honeycomb.Joined x y z) :
    unionIdeal ρ σ τ ≤ RingHom.ker (aeval (Etale.triple x y z)).toRingHom := by
  obtain ⟨l, hl⟩ := (chartHomEquiv ρ).surjective ⟨x, h.left⟩
  obtain ⟨r, hr⟩ := (chartHomEquiv σ).surjective ⟨y, h.right⟩
  obtain ⟨o, ho⟩ := (chartHomEquiv τ).surjective ⟨z, h.output⟩
  have : IsReduced (ChartRing ρ) := isReduced_chartRing ρ
  have : IsReduced (ChartRing σ) := isReduced_chartRing σ
  have hx : (chartHomEquiv ρ l).1 = x := congrArg Subtype.val hl
  have hy : (chartHomEquiv σ r).1 = y := congrArg Subtype.val hr
  have hz : (chartHomEquiv τ o).1 = z := congrArg Subtype.val ho
  rw [← hx, ← hy, ← hz] at h ⊢
  exact unionIdeal_le_ker_of_disjoint_family (Etale.cellEquiv hs) o l r
    (by rw [Ideal.radical_bot_of_isReduced]; exact bot_le)
    (by rw [Ideal.radical_bot_of_isReduced]; exact bot_le) h.disjoint h.ideal

/-- Let `|τ| = |ρ| + |σ|`. Suppose that the families `x + εv` and `y + εw` over the dual numbers
have comaximal ideals and that the ideal of `z + εu` is their intersection. Then `(v, w, u)` is
tangent at `(x, y, z)` to the reduced union correspondence of `(ρ, σ; τ)`. -/
theorem joined_jet_tangent {ρ σ τ : YoungDiagram} (hs : τ.size = ρ.size + σ.size)
    {x v : ChartVar ρ → ℂ} {y w : ChartVar σ → ℂ} {z u : ChartVar τ → ℂ}
    (h : Honeycomb.Joined (Honeycomb.infinitesimal x v) (Honeycomb.infinitesimal y w)
      (Honeycomb.infinitesimal z u)) :
    Etale.triple v w u ∈ tanAt (unionIdeal ρ σ τ) (Etale.triple x y z) := by
  have hj : aeval (R := ℂ) (Etale.triple (Honeycomb.infinitesimal x v)
      (Honeycomb.infinitesimal y w) (Honeycomb.infinitesimal z u)) =
      Etale.jet (Etale.triple x y z) (Etale.triple v w u) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, Etale.jet_X]
    rcases i with a | b | c <;> rfl
  have hk := joined_equations hs h
  rw [hj] at hk
  rw [mem_tanAt]
  intro f hf
  have he := RingHom.mem_ker.mp (hk hf)
  simpa [Etale.jet] using congrArg TrivSqZeroExt.snd he

end UnionCorr.KTT
