import StanleyConj.MacdonaldFlowClearing
import StanleyConj.MacdonaldFlowCone
import StanleyConj.GenLinearCone
import StanleyConj.MacAtZero

/-!
# The three equalities for the integral Macdonald pairing

This module states three equalities. They relate the integral Macdonald pairing
of a triple, a signed sum over the integer points of the flow polytope of the
triple, and the K-polynomial of the tangent cone of the union correspondence.
The module proves the first equality for every triple. It also proves the
change of ambient space between the two K-polynomials and reduces the other two
equalities to one scalar identity. The proofs of the other two equalities are
in the modules named under "What Lean proves". The equation numbers are those
of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1.

## Notation

* A triple T = (μ, ν; λ) consists of three Young diagrams in French notation,
  written `μ ν lam` in Lean. Put k := |μ| and N := |λ|. Write μ′₁ and μ′₂ for
  the lengths of the first and second columns of μ, and put s := μ′₂. Lean
  numbers columns from zero, so s is `μ.colLen 1`.
* For a Young diagram ρ, a(ρ) is the sum of the arm lengths of its cells and
  b(ρ) is the sum of their leg lengths plus |ρ|.
* P is a family of Macdonald polynomials P_ρ(q, t) over ℚ(q, t)
  (`SymFun.IsMacdonaldP macQ macT P`), and J_ρ is the integral form. The
  integral Macdonald pairing is G_T := ⟨J_μ J_ν, J_λ⟩_{q,t}
  (`SymFun.macPair macQ macT P μ ν lam`).
* The triple has Schur support if the Littlewood–Richardson coefficient of s_λ
  in s_μ s_ν is positive (`MacdonaldFlow.SchurSupported`). Any positive value is
  allowed. Schur support implies |μ| + |ν| = |λ|, μ ⊆ λ and ν ⊆ λ.
* The union correspondence 𝔏 ⊂ H_k × H_{|ν|} × H_N is the closure of the graph
  of the union of subschemes with disjoint supports, where H_m is the Hilbert
  scheme of m points in ℂ². The monomial ideals of μ, ν and λ give a
  torus-fixed point I_T of the product. V_T is the tangent space of the product
  at I_T, and TC_T ⊆ V_T is the scheme-theoretic tangent cone of 𝔏 at I_T.
  K_{V_T}(TC_T) is the K-polynomial of TC_T relative to V_T, evaluated at the
  plane characters (q, t⁻¹) (`UnionCorr.corrRestrK`). It is defined to be zero
  when |μ| + |ν| ≠ |λ|.
* D_T := (−1)^N q^{a(μ)+a(ν)} t^{b(λ)} is the signed monomial of Claim K
  (`UnionCorr.macClaimKFactor`).
* n is the number of columns of λ that meet λ/ν, and R := k − μ′₁ is the number
  of cells of μ outside its first column. The flow polytope 𝒫_{n,R,s} is
  defined in `MacdonaldFlowPolytope`. The cleared numerator 𝒩_s(T)
  (`MacdonaldFlow.clearedNumerator`) is the sum, over the integer points of
  𝒫_{n,R,s}, of the signed edge and block weight times the monomial Z^r X^c in
  the margins (r, c), evaluated at the physical nodes Z and X.
* E_s := (B/A) C_{h,s} is the endpoint factor (`MacdonaldFlow.endpointFactor`).
  Here B is a product of reversed hooks of ν and λ, A is the interaction
  between pairs of columns of λ/ν, and C_{h,s} is a correction that depends on
  the heights h of the columns of λ/ν.
* m_μ := q^{a(μ)} t^{k(k+1)/2} (`MacdonaldFlow.coneMonomial`).
* Write β := q/t, D_s for the multiset of weights of the direct slots, D for
  the multiset of weights wt(a)/wt(b) of the endomorphisms of the skew module
  I_ν/I_λ, over ordered pairs (a, b) of cells of λ/ν, qD and βD for its twists
  by q and β, and M for the mixed hook weights. Weights w of the coordinates
  of 𝒱_s satisfy the weight balance (`MacdonaldFlow.Cone.HasAmbientWeights`,
  the character equation of the note) if w + M + qD = V_T + D_s + βD as
  multisets, where V_T also denotes the multiset of tangent weights.
* A graded presentation A (`MacdonaldFlow.Cone.Presentation`) consists of a
  second ambient representation 𝒱_s with torus weights that satisfy the weight
  balance, a homogeneous ideal in its coordinate ring and a graded isomorphism
  of the quotient with the coordinate ring of TC_T in Haiman's chart.
  K_{𝒱_s}(TC_T) is the K-polynomial of this quotient, evaluated at (q, t⁻¹)
  (`MacdonaldFlow.Cone.Presentation.coneK`).
* The triple has excess overlap at level s if two adjacent columns of λ/ν
  share more than s rows (`MacdonaldFlow.ExcessOverlap`).

## The three equalities

* (1) G_T = D_T · K_{V_T}(TC_T), comparing the pairing and the cone.
* (3) G_T = E_s · 𝒩_s(T), comparing the pairing and the polytope.
* (4) 𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T), comparing the polytope and the cone.

Equation (2) of the note is the definition of 𝒩_s(T). The structure
`MacdonaldFlow.Cone.ThreeEqualities A P` has the three equalities as its fields.

## What Lean proves

* Equality (1) holds for every triple and every Macdonald family P. Both sides
  are zero when |μ| + |ν| ≠ |λ|. This is
  `MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK` in this module, and it
  uses Claim K (`UnionCorr.unionMacAll`).
* Equality (3) holds whenever μ is nonempty, |μ| + |ν| = |λ| and ν ⊆ λ, for
  every value of the Littlewood–Richardson coefficient, including zero
  (`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum` in
  `MacdonaldFlowLatticeFormula`). `MacdonaldFlow.macPair_eq_flowPairing`
  covers every triple. It gives orthogonality when μ is empty and zero when
  the size or containment condition fails. This module contains the
  conditional version `MacdonaldFlow.macPair_eq_endpointFactor_mul_clearedNumerator`.
  Its hypothesis `MacdonaldFlow.FittingWordComparisons` holds for every triple
  by `MacdonaldFlow.fittingClearedWords` and
  `MacdonaldFlow.fittingWordComparisons_iff`.
* For a given presentation A, all three equalities hold when μ is nonempty and
  the triple has Schur support
  (`MacdonaldFlow.Cone.Presentation.threeEqualities_holds`). They also hold when μ is
  nonempty, |μ| + |ν| = |λ|, ν ⊆ λ and there is no excess overlap at level s,
  with no condition on the Littlewood–Richardson coefficient
  (`MacdonaldFlow.Cone.Presentation.threeEqualities_of_not_excessOverlap`). Both
  results are in `MacdonaldFlowLatticeFormula`.
* When μ and ν are nonempty and the triple has Schur support, there is a
  presentation A for which the three equalities hold for every Macdonald family
  (`MacdonaldFlow.Cone.threeEqualities_exists` in `MacdonaldFlowAmbient`). Equality
  (4) in this form is `MacdonaldFlow.Cone.ambientSpaceTheorem_holds`.
  `MacdonaldFlow.Cone.threeEqualities_exists_of_onUnion` replaces Schur support by the
  conditions ν ⊆ λ, |μ| + |ν| = |λ|, I_T ∈ 𝔏 and no excess overlap at level s.

Equality (1), the three equalities for a presentation and the existence of a
presentation from Schur support use Claim K. Their only admitted inputs are two
cited theorems of Haiman, *Hilbert schemes, polygraphs and the Macdonald
positivity conjecture*, J. Amer. Math. Soc. 14 (2001), 941–1006, Theorems 1
and 2, stated as `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`
and `UnionCorr.haiman2001_theorem_2_monomial_fibre`. Equality (3), the
construction of a presentation from a point of 𝔏, the change of ambient space
and the endpoint identity have no admitted dependencies.

## Contents of this module

Unless stated otherwise, P is a Macdonald family.

* Equality (1) and its form for the sum of signed Pieri weights over the
  polytope, for every triple:
  `MacdonaldFlow.macPair_eq_claimKFactor_mul_corrRestrK` and
  `MacdonaldFlow.pieri_latticeSum_eq_claimKFactor_mul_corrRestrK`.
* Consequences of Schur support: G_T ≠ 0
  (`MacdonaldFlow.SchurSupported.macPair_ne_zero`), μ ⊆ λ and ν ⊆ λ
  (`MacdonaldFlow.SchurSupported.diagrams_le`), and, for nonempty μ, no excess
  overlap at level s (`MacdonaldFlow.SchurSupported.not_excessOverlap`) and
  E_s ≠ 0 (`MacdonaldFlow.SchurSupported.endpointFactor_ne_zero`). For every
  level s, E_s = 0 exactly when there is excess overlap at level s
  (`MacdonaldFlow.endpointFactor_eq_zero_iff`).
* Forms of equality (3) that assume `MacdonaldFlow.FittingWordComparisons`:
  `MacdonaldFlow.macPair_eq_endpointFactor_mul_clearedNumerator` (μ nonempty,
  |μ| + |ν| = |λ| and ν ⊆ λ) and `MacdonaldFlow.SchurSupported.clearedNumerator_eq`
  (Schur support and μ nonempty), which gives
  𝒩_s(T) = D_T · K_{V_T}(TC_T) / E_s. On Schur support with μ nonempty,
  `MacdonaldFlow.SchurSupported.eq_claimKFactor_mul_corrRestrK_div_iff` shows,
  without that hypothesis, that G_T = E_s · x exactly when
  x = D_T · K_{V_T}(TC_T) / E_s.
* The weights of 𝒱_s and the K-polynomial of a presentation.
  `MacdonaldFlow.Cone.ambientWeights` is the multiset V_T + D_s + βD − qD − M,
  and `MacdonaldFlow.Cone.HasAmbientWeights.weights_eq` shows that weights
  satisfying the weight balance form this multiset.
  `MacdonaldFlow.Cone.Presentation.kPoly_eq` computes the K-polynomial of a
  presentation from the Hilbert function of TC_T. Hence any two presentations
  have the same K-polynomial
  (`MacdonaldFlow.Cone.Presentation.kPoly_eq_of_presentation`,
  `MacdonaldFlow.Cone.Presentation.coneK_eq`), and equality (4) for one
  presentation gives it for every presentation
  (`MacdonaldFlow.Cone.AmbientIdentity.of_presentation`).
* The change of ambient space. For a multiset M of torus weights, e(M) is the
  product of 1 − w over the weights w in M, evaluated at (q, t⁻¹)
  (`MacdonaldFlow.Cone.planeEuler`; it ignores ordinary degree by
  `MacdonaldFlow.Cone.planeEuler_addDeg`), and e(V_T) ≠ 0
  (`MacdonaldFlow.Cone.tangentEuler_ne_zero`).
  `MacdonaldFlow.Cone.Presentation.changeAmbient_refined` compares the two
  K-polynomials before evaluation. When |μ| + |ν| = |λ|,
  `MacdonaldFlow.Cone.Presentation.changeAmbient` proves
  e(𝒱_s) K_{V_T}(TC_T) = e(V_T) K_{𝒱_s}(TC_T).
* The endpoint identity (8), D_T e(V_T) = E_s m_μ e(𝒱_s)
  (`MacdonaldFlow.Cone.EndpointIdentity`). It implies E_s ≠ 0
  (`MacdonaldFlow.Cone.EndpointIdentity.endpointFactor_ne_zero`) and, when
  |μ| + |ν| = |λ|, G_T = E_s · m_μ · K_{𝒱_s}(TC_T) for every presentation
  (`MacdonaldFlow.Cone.EndpointIdentity.macPair_eq`). Conversely, on Schur
  support this equality for one presentation gives (8)
  (`MacdonaldFlow.Cone.endpointIdentity_of_macPair_eq`). Given (8) and matching
  sizes, equalities (3) and (4) are equivalent
  (`MacdonaldFlow.Cone.EndpointIdentity.ambientIdentity_iff`). The proof of (8)
  from the weights of a presentation is
  `MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity` in
  `MacdonaldFlowEndpointIdentity`.
* The structure `MacdonaldFlow.Cone.ThreeEqualities`. On Schur support the three
  equalities hold for A and P exactly when (3) and (8) hold
  (`MacdonaldFlow.Cone.threeEqualities_iff`).
  `MacdonaldFlow.Cone.threeEqualities_of_fittingWords` derives them on Schur
  support with μ nonempty from `MacdonaldFlow.FittingWordComparisons` and (8).
  Under that hypothesis for all such triples,
  `MacdonaldFlow.Cone.ambientSpaceTheorem_iff_of_fittingWords` shows that
  `MacdonaldFlow.Cone.AmbientSpaceTheorem` holds exactly when every triple with
  nonempty inputs and Schur support has a presentation and satisfies (8).

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, equations
(1)–(4), §3, equations (6)–(7), for the ambient space 𝒱_s, and §4,
equation (8), for the endpoint identity.
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, sections "The
three equalities" and "Scope and proof dependencies". Claim K is derived in
`notes/grojnowski_union/k_theoretic_union_theorem.md`, section "From the
theorem to Claim K".
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Equality (1) of `notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`,
§1, for every triple T = (μ, ν; λ) and every Macdonald family P: the integral
Macdonald pairing G_T = ⟨J_μ J_ν, J_λ⟩_{q,t} equals D_T · K_{V_T}(TC_T). Here
D_T is the signed monomial of Claim K (`UnionCorr.macClaimKFactor`) and
K_{V_T}(TC_T) is `UnionCorr.corrRestrK`. When |μ| + |ν| = |λ|, the latter is the
K-polynomial of the tangent cone of the union correspondence divided by that of
the ambient tangent space, both in Haiman's chart and evaluated at (q, t⁻¹).
When |μ| + |ν| ≠ |λ|, both sides are zero. The proof uses Claim K
(`UnionCorr.unionMacAll`). It needs neither Schur support nor a second ambient
space. -/
theorem macPair_eq_claimKFactor_mul_corrRestrK (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    macPair macQ macT P μ ν lam = macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  by_cases hs : μ.size + ν.size = lam.size
  · rw [← normalizedMacPair_eq_corrRestrK unionMacAll hP hs.symm, normalizedMacPair,
      mul_div_cancel₀ _ (macClaimKFactor_ne_zero _ _ _)]
  · rw [macPair_eq_zero_of_size_ne hP hs, corrRestrK, ite_eq_right (Ne.symm hs), mul_zero]

/-- For every triple and every Macdonald family P, the sum of the signed Pieri
weight (`MacdonaldFlow.signedPieriWeight`) over the integer points of the flow
polytope equals D_T · K_{V_T}(TC_T). The proof combines the Pieri evaluation
`MacdonaldFlow.macPair_eq_pieri_latticeSum` with equality (1). It does not use
the word comparisons. -/
theorem pieri_latticeSum_eq_claimKFactor_mul_corrRestrK (hP : IsMacdonaldP macQ macT P)
    (μ ν lam : YoungDiagram) :
    latticeSum (signedPieriWeight P μ ν lam) =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam := by
  rw [← macPair_eq_pieri_latticeSum hP, macPair_eq_claimKFactor_mul_corrRestrK hP]

/-- If the triple has Schur support, then for every Macdonald family P the
integral Macdonald pairing G_T is nonzero in ℚ(q, t). The proof uses that the
value of G_T at q = t = 0 is the Littlewood–Richardson coefficient
(`MacZero.hasRes_macPair`). This nonvanishing excludes excess overlap
(`MacdonaldFlow.SchurSupported.not_excessOverlap`). -/
theorem SchurSupported.macPair_ne_zero (h : SchurSupported μ ν lam) (hP : IsMacdonaldP macQ macT P) :
    macPair macQ macT P μ ν lam ≠ 0 :=
  fun hz => ne_of_gt h (MacZero.hasRes_zero_iff (MacZero.hasRes_macPair hP μ ν lam) hz)

/-- If the triple has Schur support, then μ ⊆ λ and ν ⊆ λ. -/
theorem SchurSupported.diagrams_le (h : SchurSupported μ ν lam) : μ ≤ lam ∧ ν ≤ lam := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  exact of_not_not fun hn => h.macPair_ne_zero hQ (macPair_eq_zero_of_not_diagrams_le hQ hn)

/-- A Young diagram of positive size has at least one row. -/
private theorem length_pos {ρ : YoungDiagram} (h : 0 < ρ.size) : 0 < ρ.length := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h
  exact YoungDiagram.mem_iff_lt_colLen.mp (ρ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc)

/-- If the triple has Schur support and μ is nonempty, then there is no excess
overlap at level s = μ′₂: no two adjacent columns of λ/ν share more than s rows.
At excess overlap the Pieri calculation `MacdonaldFlow.macPair_overlap` gives
G_T = 0, which contradicts `MacdonaldFlow.SchurSupported.macPair_ne_zero`. With
`MacdonaldFlow.endpointFactor_eq_zero_iff` this shows that the endpoint factor E_s
is nonzero on Schur support. -/
theorem SchurSupported.not_excessOverlap (h : SchurSupported μ ν lam) (hm : 0 < μ.size) :
    ¬ ExcessOverlap ν lam (μ.colLen 1) := by
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  exact fun ho => h.macPair_ne_zero hQ (macPair_overlap hQ (length_pos hm) ho)

/-- The ratio B/A of the reversed-hook product and the interaction is nonzero
in ℚ(q, t). -/
private theorem endpoint_ratio_ne_zero (ν lam : YoungDiagram) :
    endpointB ν lam / endpointA ν lam ≠ 0 := by
  have hn (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) : 1 - macQ ^ a * macT ^ b ≠ 0 := by
    apply sub_ne_zero.mpr
    apply Ne.symm
    simpa using (MacPieri.qt_zpow_ne_one (A := a) (B := b) (by exact_mod_cast h))
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  have hf (b d : ℕ) : endpointF b d ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun p _ => div_ne_zero (div_ne_zero ?_ (hn b (p+1) (by omega))) hb
    rw [show beta * (macQ ^ b * macT ^ (p + 1)) = macQ ^ (b + 1) * macT ^ p by
      unfold beta
      have := macT_ne_zero
      rw [pow_succ, pow_succ]
      field_simp]
    exact hn _ _ (by omega)
  refine div_ne_zero ?_ (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hb) (hf _ _)) (hf _ _))
  unfold endpointB
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun c _ => ?_) (prod_ne_zero_iff.mpr fun c _ => ?_)
  all_goals split <;> apply neg_ne_zero.mpr <;> apply hn <;> omega

/-- For every level s, the endpoint factor E_s = (B/A) C_{h,s} of ν and λ is zero
if and only if there is excess overlap at level s, that is, two adjacent columns
of λ/ν share more than s rows. In the proof, B/A and the denominators of the
correction are nonzero in ℚ(q, t). A factor of a numerator of the correction
vanishes only for consecutive physical columns at a level that reaches the
excess overlap. The statement does not involve μ. -/
theorem endpointFactor_eq_zero_iff {s : ℕ} :
    endpointFactor ν lam s = 0 ↔ ExcessOverlap ν lam s := by
  refine ⟨fun hz => Classical.byContradiction fun ho => ?_, endpointFactor_overlap⟩
  refine mul_ne_zero (endpoint_ratio_ne_zero ν lam)
    (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j _ => ?_) hz
  refine div_ne_zero (prod_ne_zero_iff.mpr fun p hp => ?_)
    (mul_ne_zero (prod_ne_zero_iff.mpr fun p hp => normalized_ne ν lam i j p (mem_range.mp hp))
      (prod_ne_zero_iff.mpr fun p hp => linear_ne ν lam i j p (mem_Ico.mp hp).1))
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_mul_cancel₀ (u ^ p * _) hb, normalized_node]
  unfold beta
  rw [div_eq_mul_inv, mul_mul_mul_comm, ← zpow_add_one₀ macQ_ne_zero,
    ← zpow_sub_one₀ macT_ne_zero]
  apply sub_ne_zero.mpr
  apply Ne.symm
  apply MacPieri.qt_zpow_ne_one
  by_cases he : column ν lam j = column ν lam i + 1
  · have hh := not_lt.mp (fun h => ho ⟨column ν lam i, h⟩)
    have hs := (mem_Ico.mp hp).1
    rw [he]
    right
    omega
  left
  omega

/-- If the triple has Schur support and μ is nonempty, then the endpoint factor
E_s with s = μ′₂ is nonzero. The proof uses neither the word comparisons nor the
endpoint identity. -/
theorem SchurSupported.endpointFactor_ne_zero (h : SchurSupported μ ν lam) (hm : 0 < μ.size) :
    endpointFactor ν lam (μ.colLen 1) ≠ 0 :=
  mt endpointFactor_eq_zero_iff.mp (h.not_excessOverlap hm)

/-- Equality (3) under the explicit hypothesis
`MacdonaldFlow.FittingWordComparisons P μ ν lam`. If P is a Macdonald family, μ
is nonempty, |μ| + |ν| = |λ| and ν ⊆ λ, then G_T = E_s · 𝒩_s(T) with s = μ′₂.
The hypothesis holds for every triple by `MacdonaldFlow.fittingClearedWords`
and `MacdonaldFlow.fittingWordComparisons_iff`.
`MacdonaldFlow.macPair_eq_endpointFactor_mul_latticeSum` in
`MacdonaldFlowLatticeFormula` states equality (3) without it. -/
theorem macPair_eq_endpointFactor_mul_clearedNumerator (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hs : μ.size + ν.size = lam.size) (hn : ν ≤ lam)
    (hc : FittingWordComparisons P μ ν lam) :
    macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  classical
  have hlen := length_pos hm
  rw [macPair_eq_flowPairing_of_fittingWords hP hc, flowPairing, ite_eq_right hlen.ne',
    ite_eq_left ⟨hs, hn⟩, endpointSum_eq_endpointFactor_mul]

/-- Assume the triple has Schur support, P is a Macdonald family and μ is
nonempty. For every x in ℚ(q, t), x = D_T · K_{V_T}(TC_T) / E_s if and only if
G_T = E_s · x, where s = μ′₂. The proof uses equality (1) and E_s ≠ 0. It needs
no presentation and no word comparisons. -/
theorem SchurSupported.eq_claimKFactor_mul_corrRestrK_div_iff (h : SchurSupported μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (hm : 0 < μ.size) (x : QQt) :
    x = macClaimKFactor μ ν lam * corrRestrK μ ν lam / endpointFactor ν lam (μ.colLen 1) ↔
      macPair macQ macT P μ ν lam = endpointFactor ν lam (μ.colLen 1) * x := by
  rw [← macPair_eq_claimKFactor_mul_corrRestrK hP, eq_div_iff (h.endpointFactor_ne_zero hm),
    mul_comm x, eq_comm]

/-- Assume the triple has Schur support, P is a Macdonald family, μ is nonempty
and `MacdonaldFlow.FittingWordComparisons P μ ν lam` holds. Then
𝒩_s(T) = D_T · K_{V_T}(TC_T) / E_s with s = μ′₂. Schur support excludes excess
overlap, so E_s ≠ 0. The hypothesis holds for every triple by
`MacdonaldFlow.fittingClearedWords` and
`MacdonaldFlow.fittingWordComparisons_iff`.
`MacdonaldFlow.clearedNumerator_eq_corrRestrK_ratio` states the identity without
it, under the weaker conditions ν ⊆ λ, matching sizes and no excess overlap. -/
theorem SchurSupported.clearedNumerator_eq (h : SchurSupported μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (hc : FittingWordComparisons P μ ν lam) :
    clearedNumerator P μ ν lam =
      macClaimKFactor μ ν lam * corrRestrK μ ν lam / endpointFactor ν lam (μ.colLen 1) :=
  (h.eq_claimKFactor_mul_corrRestrK_div_iff hP hm _).mpr
    (macPair_eq_endpointFactor_mul_clearedNumerator hP hm h.size h.diagrams_le.2 hc)

namespace Cone

open StairTC

/-- The multiset of torus weights proposed for the second ambient space 𝒱_s:
V_T + D_s + βD − qD − M, in the notation of the weight balance
(`MacdonaldFlow.Cone.HasAmbientWeights`). Here V_T is the multiset of tangent
weights of the product of Hilbert schemes, D_s the weights of the direct slots,
βD and qD the weights of the endomorphisms of the skew module twisted by
β = q/t and by q, and M the mixed hook weights. Multiset
subtraction truncates multiplicities at zero, so the subtraction need not be
exact. `MacdonaldFlow.Cone.HasAmbientWeights.weights_eq` shows that the weights
of every presentation form this multiset, and
`MacdonaldFlow.Cone.Generators.ambient_bound` proves that the subtraction is
exact. -/
def ambientWeights (μ ν lam : YoungDiagram) : Multiset Weight :=
  vtWts μ ν lam + directWeights ν lam (μ.colLen 1) + endWeights ν lam (wt2 1 1) -
    endWeights ν lam (wt2 1 0) - mixedWeights ν lam

/-- If the coordinate weights w satisfy the weight balance
w + M + qD = V_T + D_s + βD (`MacdonaldFlow.Cone.HasAmbientWeights`), then the
multiset of the weights w is V_T + D_s + βD − qD − M
(`MacdonaldFlow.Cone.ambientWeights`). -/
theorem HasAmbientWeights.weights_eq {w : Fin (ambientDim μ ν lam) → Weight}
    (ha : HasAmbientWeights μ ν lam w) : univ.val.map w = ambientWeights μ ν lam := by
  unfold HasAmbientWeights at ha
  rw [ambientWeights, ← ha, Multiset.add_sub_cancel_right, Multiset.add_sub_cancel_right]

/-- For a presentation A, the K-polynomial of its ideal in the grading by the
torus weights and ordinary degree equals the operator ∏_w (1 − e^w), over the
weights w of 𝒱_s (`MacdonaldFlow.Cone.ambientWeights`) with ordinary degree one
added,
applied to the Hilbert function of the coordinate ring of TC_T in Haiman's
chart. The graded isomorphism of A identifies the two Hilbert functions,
including ordinary degree. -/
theorem Presentation.kPoly_eq (A : Presentation μ ν lam) :
    kPoly (addDeg ∘ A.weight) A.ideal =
      altSumM ((ambientWeights μ ν lam).map addDeg)
        (fun γ => (hilb (wT' μ ν lam) (tangentConeIdeal (unionIdeal μ ν lam)) γ : ℤ)) := by
  have hh := Window.hilb_eq_of_isEquivariant (wT' μ ν lam) (addDeg ∘ A.weight)
    (Window.refineW_ne_zero _ (wT_deg μ ν lam)) (fun i => addDeg_ne_zero _ (A.plane i))
    _ _ A.homogeneous A.equiv A.forward
  rw [kPoly_eq_altSum, altSum_eq_altSumM, ← A.ambient.weights_eq, Multiset.map_map, hh]

/-- Two presentations A and B of the same triple have equal K-polynomials in the
grading by the torus weights and ordinary degree, before evaluation at
(q, t⁻¹). Both equal the expression of
`MacdonaldFlow.Cone.Presentation.kPoly_eq`. -/
theorem Presentation.kPoly_eq_of_presentation (A B : Presentation μ ν lam) :
    kPoly (addDeg ∘ A.weight) A.ideal = kPoly (addDeg ∘ B.weight) B.ideal :=
  A.kPoly_eq.trans B.kPoly_eq.symm

/-- Two presentations of the same triple give the same value K_{𝒱_s}(TC_T)
at (q, t⁻¹). -/
theorem Presentation.coneK_eq (A B : Presentation μ ν lam) : A.coneK = B.coneK :=
  congrArg (kEval macQ macT⁻¹) (A.kPoly_eq_of_presentation B)

/-- If equality (4) holds for one presentation A and a Macdonald family P, then
it holds for every presentation B of the same triple and the same P. -/
theorem AmbientIdentity.of_presentation {A : Presentation μ ν lam} (h : AmbientIdentity A P)
    (B : Presentation μ ν lam) : AmbientIdentity B P := by
  unfold AmbientIdentity
  rw [B.coneK_eq A]
  exact h

/-- The Euler product e(M) := ∏ (1 − q^a u^b) of a multiset M of weights, where
(a, b) are the two plane exponents of a weight and u = t⁻¹. Repeated weights
contribute repeated factors, and the ordinary degree is ignored. A weight with
a = b = 0 gives a zero factor. For this reason the change of ambient space
(`MacdonaldFlow.Cone.Presentation.changeAmbient`) is stated without dividing by
e(𝒱_s). -/
def planeEuler (M : Multiset Weight) : QQt :=
  (M.map fun γ => 1 - macQ ^ γ .e1 * macT⁻¹ ^ γ .e2).prod

/-- Adding ordinary degree one to every weight of M does not change e(M). -/
theorem planeEuler_addDeg (M : Multiset Weight) :
    planeEuler (M.map addDeg) = planeEuler M := by
  simp [planeEuler, Multiset.map_map, addDeg]

/-- The Euler product e(V_T) of the tangent weights of the product of Hilbert
schemes at I_T is nonzero, since no tangent weight has both plane exponents
zero. `MacdonaldFlow.Cone.EndpointIdentity.macPair_eq` cancels this product, and
`MacdonaldFlow.Cone.EndpointIdentity.endpointFactor_ne_zero` uses it to show
E_s ≠ 0. -/
theorem tangentEuler_ne_zero (μ ν lam : YoungDiagram) : planeEuler (vtWts μ ν lam) ≠ 0 := by
  refine Multiset.prod_ne_zero fun hz => ?_
  obtain ⟨γ, hγ, he⟩ := Multiset.mem_map.mp hz
  obtain ⟨hd, hn⟩ := vtWts_mem μ ν lam γ hγ
  refine macQ_zpow_mul_ne_one (γ .e1) (γ .e2) ?_ (sub_eq_zero.mp he).symm
  by_contra! h
  apply hn
  ext b
  cases b
  · exact h.1
  · exact h.2
  · exact hd

/-- The change of ambient space before evaluation at (q, t⁻¹). Applying the
operator of the weights of 𝒱_s to the K-polynomial of TC_T in Haiman's chart
(`UnionCorr.kTC`) gives the same result as applying the operator of the chart
weights to the K-polynomial of TC_T in the presentation A. Both sides are the
two operators applied to the Hilbert function of the coordinate ring of
TC_T. -/
theorem Presentation.changeAmbient_refined (A : Presentation μ ν lam) :
    altSumM ((ambientWeights μ ν lam).map addDeg) (kTC μ ν lam) =
      altSumM (univ.val.map (wT' μ ν lam)) (kPoly (addDeg ∘ A.weight) A.ideal) := by
  rw [A.kPoly_eq, kTC, kPoly_eq_altSum, altSum_eq_altSumM,
    ← altSumM_add, ← altSumM_add, add_comm]

/-- The change of ambient space. If |μ| + |ν| = |λ|, then for every presentation
A, e(𝒱_s) · K_{V_T}(TC_T) = e(V_T) · K_{𝒱_s}(TC_T), where e is the Euler product
(`MacdonaldFlow.Cone.planeEuler`) and the weights of 𝒱_s are
V_T + D_s + βD − qD − M (`MacdonaldFlow.Cone.ambientWeights`). The note
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §3, derives the
same comparison from its equations (7). The Lean proof evaluates
`MacdonaldFlow.Cone.Presentation.changeAmbient_refined` at (q, t⁻¹) and cancels
the nonzero K-polynomial of the tangent space in Haiman's chart. It does not
divide by e(𝒱_s). -/
theorem Presentation.changeAmbient (A : Presentation μ ν lam)
    (hs : μ.size + ν.size = lam.size) :
    planeEuler (ambientWeights μ ν lam) * corrRestrK μ ν lam =
      planeEuler (vtWts μ ν lam) * A.coneK := by
  have ht := inv_ne_zero macT_ne_zero
  have hc : (Function.support (kTC μ ν lam)).Finite :=
    kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ (wT_deg μ ν lam))) _
      (LinCone.tc_homogeneous μ ν lam)
  have h := congrArg (kEval macQ macT⁻¹) A.changeAmbient_refined
  have hv := congrArg (kEval macQ macT⁻¹) (tangentSpaceKPoly μ ν lam)
  rw [kEval_altSumM _ _ macQ_ne_zero ht _ _ hc,
    kEval_altSumM _ _ macQ_ne_zero ht _ _ (kPoly_support_finite _ A.positive _ A.homogeneous)] at h
  rw [kEval_altSumM _ _ macQ_ne_zero ht _ _ (kTS_finite _ _ _),
    kEval_altSumM _ _ macQ_ne_zero ht _ _ delta0_support_finite, kEval_delta0, mul_one] at hv
  change planeEuler _ * _ = planeEuler _ * A.coneK at h
  change planeEuler _ * _ = planeEuler _ at hv
  rw [planeEuler_addDeg] at hv
  rw [planeEuler_addDeg, ← hv] at h
  rw [corrRestrK, ite_eq_left hs.symm, ← mul_div_assoc,
    div_eq_iff (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly μ ν lam hs.symm), h,
    mul_right_comm]

/-- The endpoint identity, equation (8) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, in the form
D_T · e(V_T) = E_s · m_μ · e(𝒱_s). Here D_T is the signed monomial of Claim K,
E_s the endpoint factor with s = μ′₂, m_μ = q^{a(μ)} t^{k(k+1)/2}
(`MacdonaldFlow.coneMonomial`), and e the Euler product
(`MacdonaldFlow.Cone.planeEuler`) of the tangent weights V_T and of the weights
V_T + D_s + βD − qD − M of 𝒱_s (`MacdonaldFlow.Cone.ambientWeights`). It
relates the multipliers D_T and E_s m_μ of the two K-polynomials. It is a
statement about the three diagrams only.
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity` proves it from weights
that satisfy the weight balance, such as the weights of a presentation, when
the triple has Schur support and μ is nonempty.
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity_of_not_excessOverlap`
replaces Schur support by ν ⊆ λ, |μ| + |ν| = |λ| and no excess overlap at
level s. -/
def EndpointIdentity (μ ν lam : YoungDiagram) : Prop :=
  macClaimKFactor μ ν lam * planeEuler (vtWts μ ν lam) =
    endpointFactor ν lam (μ.colLen 1) * coneMonomial μ * planeEuler (ambientWeights μ ν lam)

/-- If the endpoint identity holds, then E_s ≠ 0 with s = μ′₂, since its left
side D_T · e(V_T) is nonzero. -/
theorem EndpointIdentity.endpointFactor_ne_zero (he : EndpointIdentity μ ν lam) :
    endpointFactor ν lam (μ.colLen 1) ≠ 0 := by
  have hn := mul_ne_zero (macClaimKFactor_ne_zero μ ν lam) (tangentEuler_ne_zero μ ν lam)
  rw [show _ = _ from he] at hn
  exact left_ne_zero_of_mul (left_ne_zero_of_mul hn)

/-- Assume the endpoint identity (8) and |μ| + |ν| = |λ|. Then for every
presentation A and every Macdonald family P,
G_T = E_s · (m_μ · K_{𝒱_s}(TC_T)). The proof combines equality (1) with the
change of ambient space. It needs no word comparisons and no Schur support. -/
theorem EndpointIdentity.macPair_eq (he : EndpointIdentity μ ν lam)
    (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hs : μ.size + ν.size = lam.size) :
    macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK) := by
  apply mul_right_cancel₀ (tangentEuler_ne_zero μ ν lam)
  rw [macPair_eq_claimKFactor_mul_corrRestrK hP, mul_right_comm,
    show _ = _ from he, mul_assoc, A.changeAmbient hs]
  ring

/-- Conversely, assume the triple has Schur support and P is a Macdonald family.
If G_T = E_s · (m_μ · K_{𝒱_s}(TC_T)) for some presentation A, then the endpoint
identity (8) holds. The proof cancels K_{V_T}(TC_T), which is nonzero because
G_T ≠ 0 on Schur support. -/
theorem endpointIdentity_of_macPair_eq (A : Presentation μ ν lam)
    (hP : IsMacdonaldP macQ macT P) (h : SchurSupported μ ν lam)
    (hp : macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * (coneMonomial μ * A.coneK)) :
    EndpointIdentity μ ν lam := by
  have hk := macPair_eq_claimKFactor_mul_corrRestrK hP μ ν lam
  have hn := h.macPair_ne_zero hP
  rw [hk] at hn
  unfold EndpointIdentity
  apply mul_right_cancel₀ (right_ne_zero_of_mul hn)
  rw [mul_right_comm, ← hk, hp, mul_assoc (_ * _) (planeEuler _) (corrRestrK _ _ _),
    A.changeAmbient h.size]
  ring

/-- The three equalities (1), (3) and (4) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §1, for a
presentation A and a Macdonald family P. They compare the integral Macdonald
pairing G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}, the cleared numerator 𝒩_s(T) and the
K-polynomial of the tangent cone TC_T of the union correspondence. The two
K-polynomials are those of the same cone in two ambient spaces, V_T and 𝒱_s,
and they have different multipliers.

`MacdonaldFlow.Cone.threeEqualities_exists` proves that, when μ and ν are nonempty and
the triple has Schur support, one presentation A satisfies the three equalities
for every P. For a given A, `MacdonaldFlow.Cone.Presentation.threeEqualities_holds`
proves them when μ is nonempty and the triple has Schur support. -/
structure ThreeEqualities (A : Presentation μ ν lam) (P : YoungDiagram → SymFun QQt) : Prop where
  /-- Equality (1): G_T = D_T · K_{V_T}(TC_T), where D_T is the signed monomial
  of Claim K. -/
  pairing_cone : macPair macQ macT P μ ν lam = macClaimKFactor μ ν lam * corrRestrK μ ν lam
  /-- Equality (3): G_T = E_s · 𝒩_s(T), where E_s = (B/A) C_{h,s} is the
  endpoint factor with s = μ′₂ and 𝒩_s(T) is the cleared numerator. -/
  pairing_flow : macPair macQ macT P μ ν lam =
    endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam
  /-- Equality (4): 𝒩_s(T) = m_μ · K_{𝒱_s}(TC_T), where K_{𝒱_s}(TC_T) is the
  K-polynomial of the cone in the presentation A. -/
  flow_cone : AmbientIdentity A P

/-- Assume the endpoint identity (8) and |μ| + |ν| = |λ|. Then for every
presentation A and every Macdonald family P, equality (4) for A and P holds if
and only if equality (3) holds. -/
theorem EndpointIdentity.ambientIdentity_iff (he : EndpointIdentity μ ν lam)
    (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hs : μ.size + ν.size = lam.size) :
    AmbientIdentity A P ↔ macPair macQ macT P μ ν lam =
      endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam := by
  rw [he.macPair_eq A hP hs, mul_right_inj' he.endpointFactor_ne_zero, eq_comm]
  rfl

/-- Assume the triple has Schur support and P is a Macdonald family. For every
presentation A, the three equalities hold for A and P if and only if equality
(3) and the endpoint identity (8) hold. Neither condition on the right depends
on A. -/
theorem threeEqualities_iff (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (h : SchurSupported μ ν lam) :
    ThreeEqualities A P ↔
      macPair macQ macT P μ ν lam = endpointFactor ν lam (μ.colLen 1) * clearedNumerator P μ ν lam ∧
      EndpointIdentity μ ν lam := by
  constructor
  · intro t
    refine ⟨t.pairing_flow, endpointIdentity_of_macPair_eq A hP h ?_⟩
    rw [t.pairing_flow, show _ = _ from t.flow_cone]
  · rintro ⟨hp, he⟩
    exact ⟨macPair_eq_claimKFactor_mul_corrRestrK hP μ ν lam, hp,
      (he.ambientIdentity_iff A hP h.size).mpr hp⟩

/-- Assume the triple has Schur support, μ is nonempty, P is a Macdonald family,
`MacdonaldFlow.FittingWordComparisons P μ ν lam` holds and the endpoint identity
(8) holds. Then the three equalities hold for every presentation A and P.
`MacdonaldFlow.Cone.Presentation.threeEqualities_holds` proves the same conclusion
without the last two hypotheses. -/
theorem threeEqualities_of_fittingWords (A : Presentation μ ν lam) (hP : IsMacdonaldP macQ macT P)
    (hm : 0 < μ.size) (h : SchurSupported μ ν lam) (hc : FittingWordComparisons P μ ν lam)
    (he : EndpointIdentity μ ν lam) : ThreeEqualities A P :=
  (threeEqualities_iff A hP h).mpr
    ⟨macPair_eq_endpointFactor_mul_clearedNumerator hP hm h.size h.diagrams_le.2 hc, he⟩

/-- Assume `MacdonaldFlow.FittingWordComparisons` for every triple with nonempty
inputs and Schur support and every Macdonald family. Then
`MacdonaldFlow.Cone.AmbientSpaceTheorem` holds if and only if every such triple
has a presentation and satisfies the endpoint identity (8). Neither condition
involves a Macdonald family. The hypothesis holds by
`MacdonaldFlow.fittingClearedWords` and
`MacdonaldFlow.fittingWordComparisons_iff`, and
`MacdonaldFlow.Cone.ambientSpaceTheorem_holds` proves the ambient space
theorem. -/
theorem ambientSpaceTheorem_iff_of_fittingWords
    (hc : ∀ μ ν lam : YoungDiagram, 0 < μ.size → 0 < ν.size → SchurSupported μ ν lam →
      ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
        FittingWordComparisons P μ ν lam) :
    AmbientSpaceTheorem ↔ ∀ μ ν lam : YoungDiagram,
      0 < μ.size → 0 < ν.size → SchurSupported μ ν lam →
      Nonempty (Presentation μ ν lam) ∧ EndpointIdentity μ ν lam := by
  constructor
  · intro ha μ ν lam hm hn h
    obtain ⟨A, hA⟩ := ha μ ν lam hm hn h
    obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
    refine ⟨⟨A⟩, endpointIdentity_of_macPair_eq A hQ h ?_⟩
    rw [macPair_eq_endpointFactor_mul_clearedNumerator hQ hm h.size h.diagrams_le.2
      (hc μ ν lam hm hn h Q hQ), show _ = _ from hA Q hQ]
  · intro ha μ ν lam hm hn h
    obtain ⟨⟨A⟩, he⟩ := ha μ ν lam hm hn h
    refine ⟨A, fun P hP => ?_⟩
    exact (threeEqualities_of_fittingWords A hP hm h (hc μ ν lam hm hn h P hP) he).flow_cone

end Cone
end MacdonaldFlow
