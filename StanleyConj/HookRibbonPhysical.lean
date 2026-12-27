import StanleyConj.HookRibbonNonnegativity
import StanleyConj.HookRibbonPhysicalEndpoints
import StanleyConj.HookRibbonPhysicalNormalization
import StanleyConj.MacdonaldSchubertGrouping
import StanleyConj.MacdonaldSchubertHook

/-!
# Integral mixed differences and Ben Dali–D'Adderio nonnegativity for every hook input

We prove that the Macdonald coefficient of a triple with a hook input has a mixed
difference expansion with coefficients in `ℕ[q,t]`. The form of the expansion is due to
GPT Astra 6.3, building on the work of this collaboration. On Schur support, order the
residual matrix coordinates by the components of the skew diagram. The circular initial
ideal and its Boolean interval partition then give a positive normalization in the two
physical characters.
Claim K identifies the restricted coefficient. Polynomiality and the value at the
origin remove the common Laurent monomial and its sign. Off support we sum the
vanishing Schubert contributions.

The argument uses the plane restriction of the union cone for all ranks, including
zero. It requires no separate multiplicity-one argument. The proof is written out in
`notes/hook_family/refined_equivariant.md`.
-/

noncomputable section

namespace SymFun.HookRibbon

open Geo UnionCorr UnionCorr.StairTC MacdonaldFlow ColumnSplit Circular Characters

variable {μ ν lam : YoungDiagram} {P : YoungDiagram → SymFun QQt} {r l : ℕ}

/-- Keeping the two plane axes in their given order acts identically on the
rational function field. -/
theorem Characters.planeMap_refl :
    Characters.planeMap (Function.Embedding.refl (Fin 2)) = RingHom.id QQt := by
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin 2) ℚ)
  intro p
  rw [Characters.planeMap, IsFractionRing.lift_algebraMap]
  change algebraMap _ QQt (MvPolynomial.rename id p) = algebraMap _ QQt p
  rw [MvPolynomial.rename_id_apply]

/-- The plane restriction of the graded cone coefficient uses the character
`q^a t^(-b)` on a weight with plane coordinates `(a,b)`. Forgetting the degree and
applying Claim K therefore gives the physical Macdonald coefficient for every triple. -/
theorem torusCoefficient_macAxes {A : TangentCoordinates μ ν lam} {L : Type}
    (D : ConeGrading A L) (hP : IsMacdonaldP macQ macT P) :
    torusCoefficient D (Characters.planeMap (Function.Embedding.refl _))
      (Nodal.macAxes.comp D.physical) = macPair macQ macT P μ ν lam := by
  rw [← evalEquivariantMacPair_physical D hP, torusCoefficient, Characters.planeMap_refl,
    evalEquivariantMacPair]
  apply finsum_congr
  intro γ
  rw [laurent, Fin.prod_univ_two]
  change _ * (macQ ^ (D.physical γ .e1) * macT ^ (-(D.physical γ .e2))) = _
  rw [zpow_neg, inv_zpow]
  rfl

/-- On Schur support the physical Macdonald coefficient of a hook triple has a
positive normalization. The ranks are obtained by subtracting the horizontal and
vertical edge counts. The argument applies to every rank and multiplicity. -/
theorem positiveNormalization_macPair_hook (hP : IsMacdonaldP macQ macT P)
    (hc : SchurSupported μ (hookShape r l) lam) :
    PositiveNormalization (σ := Fin 2) lam.size (macPair macQ macT P μ (hookShape r l) lam) := by
  obtain ⟨hle, hd, hsq, hH, hV⟩ := schurSupported_hook_iff.mp hc
  have hs : lam.size = μ.size + (hookShape r l).size := by rw [size_hookShape]; omega
  have hh := (Nat.sub_add_cancel hH).symm
  have hv := (Nat.sub_add_cancel hV).symm
  obtain ⟨src, tgt, hdiag, hgap⟩ := Nodal.physical_endpoint_orders hle hs hh hv hsq
  obtain ⟨A⟩ := TangentCoordinates.nonempty μ (hookShape r l) lam
  rw [← torusCoefficient_macAxes A.planeGrading hP]
  exact Nodal.torusCoefficient_positive_plane A.planeGrading (WGA.windowGermTCw _ _ _ hle hs)
    hle hs hh hv hsq src tgt hdiag hgap (pivotSquarefreeInitial_holds _ _)
    (circularIntervals_holds _ _)

/-- For a hook as second input, the expansion has order twice the size of the
output. Off Schur support every individual Schubert coefficient is zero. On support
the positive Littlewood–Richardson coefficient fixes the sign at the origin. -/
theorem mixedDifference_macPair_hook_second (hP : IsMacdonaldP macQ macT P)
    (μ lam : YoungDiagram) (r l : ℕ) :
    HasMixedDifferenceExpansion ℕ (2 * lam.size) (macPair macQ macT P μ (hookShape r l) lam) := by
  by_cases hc : SchurSupported μ (hookShape r l) lam
  · exact (positiveNormalization_macPair_hook hP hc).physical (macPair_is_polynomial hP _ _ _)
      (MacZero.hasRes_macPair hP _ _ _) hc
  · rw [← sum_schubertCoefficient hP, Finset.sum_eq_zero fun S _ =>
        schubertCoefficient_zero_of_not_supported hP hc S]
    exact .zero ℕ _

/-- **Integral mixed differences for every hook input.** For the hook `(r+1,1^l)`
and arbitrary second input and output `λ`, the Macdonald coefficient is a sum of
`(q-1)^i (t-1)^(2|λ|-i) H_i(q,t)` with `H_i ∈ ℕ[q,t]`. -/
theorem hook_mixedDifference_holds : HookMixedDifference := by
  intro P hP r l μ lam
  have he : macPair macQ macT P (hookShape r l) μ lam =
      macPair macQ macT P μ (hookShape r l) lam :=
    congrArg (fun f => macForm macQ macT f (macJ macQ macT P lam)) (mul_comm _ _)
  rw [he]
  exact mixedDifference_macPair_hook_second hP μ lam r l

/-- **Ben Dali and D'Adderio, Conjecture 3 for all hook inputs.**
In the normalization of *Macdonald characters from a new formula for Macdonald
polynomials*, [arXiv:2404.03904v2](https://arxiv.org/pdf/2404.03904v2#page=19),
§5.1, display before (36) and (36), p. 18, and Conjecture 3, p. 19, the coefficient belongs to
`ℕ[α,γ]`. Substitute `q = 1 + αγ` and `t = 1 + γ` in the integral expansion and
cancel the common power of `γ` in matching size. Other sizes give zero. -/
theorem bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds :
    bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs :=
  bdd_hook_inputs_of_mixedDifference hook_mixedDifference_holds

/-- **Stanley's Conjecture 8.3 for hook inputs.** For every monic Jack family, every
hook `μ = (r+1,1^l)` and arbitrary `ν, λ`, the integral Jack pairing
`⟨J_μ J_ν, J_λ⟩_α` belongs to `ℕ[α]`. This restricts Stanley, *Some Combinatorial
Properties of Jack Symmetric Functions*, Adv. Math. 77 (1989),
[Conjecture 8.3, p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35),
to a hook in the first input, as in the Macdonald statement above. -/
def stanley1989_conj_8_3_nonnegativity_for_hook_inputs : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (r l : ℕ) (ν lam : YoungDiagram),
      ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f =
        jackPair jackAlpha P (hookShape r l) ν lam

/-- **Stanley's Conjecture 8.3 holds for every hook input.** In matching size,
the constant term in `γ` of the normalized Macdonald coefficient is the integral
Jack pairing by `jack_nonneg_of_bdd`. Its coefficients in `α` are nonnegative
integers by the hook case of Ben Dali and D'Adderio's Conjecture 3.
In other sizes homogeneity makes the Jack pairing zero. -/
theorem stanley1989_conj_8_3_nonnegativity_for_hook_inputs_holds :
    stanley1989_conj_8_3_nonnegativity_for_hook_inputs := by
  intro P hP r l ν lam
  by_cases hs : (hookShape r l).size + ν.size = lam.size
  · obtain ⟨Q, hQ, _⟩ := macdonald1995_vi_eq_4_7_exists_unique
    exact jack_nonneg_of_bdd hQ hP hs
      (bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_hook_inputs_holds Q hQ r l ν lam)
  · have hJ (ρ : YoungDiagram) : IsHomogeneous (jackJ jackAlpha P ρ) ρ.size :=
      isHomogeneous_smul (IsOrthoTriangular.homogeneous hP ρ) _
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (diagForm_eq_zero_of_isHomogeneous _
      (MvPolynomial.IsWeightedHomogeneous.mul (hJ (hookShape r l)) (hJ ν))
      (hJ lam) hs).symm

end SymFun.HookRibbon
