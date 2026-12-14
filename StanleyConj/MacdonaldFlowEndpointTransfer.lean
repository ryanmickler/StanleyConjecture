import StanleyConj.MacdonaldFlowThreeEqualities

/-!
# Transfer of the endpoint identity between first inputs

Let `μ` and `κ` be first inputs of equal size with the same diagrams ν and λ. This module proves
that the endpoint identity, equation (8) of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, holds for `(μ, ν; λ)` if and only
if it holds for `(κ, ν; λ)`, provided both triples have coordinate weights that satisfy the weight
balance of §3. The capacities `μ′₂` and `κ′₂` may differ. The reversed hooks `B` and the
interaction `A` depend only on ν and λ. Raising the capacity from `s` to `s + 1` adds one level of
direct slots and removes the same Euler factors from the endpoint correction. The proof adds one
level at a time and never divides by a product over direct slots, which can vanish.

## Main results

* `MacdonaldFlow.Cone.endpointFactor_succ`: `E_s = E_{s+1} · e(U_s)`, where `U_s` is the multiset of
  weights of level `s` of the direct slots.
* `MacdonaldFlow.Cone.endpointFactor_mul_planeEuler_of_le`: for `s ≤ s′` and multisets `Γ`, `Γ′` of
  weights, if `Γ + D_{s′} = Γ′ + D_s`, then `E_s · e(Γ) = E_{s′} · e(Γ′)`.
* `MacdonaldFlow.Cone.endpointIdentity_iff_of_same_skew`: for `|μ| = |κ|` and weights satisfying the
  weight balance for both triples, the endpoint identity for μ is equivalent to that for κ.
* `MacdonaldFlow.Cone.ThreeEqualities.of_same_skew`: the three equalities for one first input give those
  for another first input with the same ν and λ, given the fitting-word comparisons for the second.

## Notation

Write `u := t⁻¹` and `β := q/t`. The growing columns of `λ/ν` are the columns that are taller in λ
than in ν, numbered `0, …, n-1` from left to right. For a growing column `j`, `h_j` is the number of
cells of `λ/ν` in it, and `X_j`, `Z_i` are the source and sink nodes (`MacdonaldFlow.Xnode`,
`MacdonaldFlow.Znode`). The endpoint factor `E_s := (B/A) ∏_{i,j} C(h_j, s, Z_i X_j)` is
`MacdonaldFlow.endpointFactor`, with the correction `C` of `MacdonaldFlow.correction`.

A weight has two plane exponents `(a, b)`, standing for `q^a u^b`, and an ordinary degree. For a
multiset `Γ` of weights, `e(Γ) := ∏_{(a,b) ∈ Γ} (1 - q^a u^b)` (`MacdonaldFlow.Cone.planeEuler`);
the ordinary degree is ignored. The direct slots with capacity `s` are the triples `(j, i, p)` of a
source `j`, a sink `i` and a level `0 ≤ p < s`. The slot `(j, i, p)` has a weight whose evaluation
`q^a u^b` is `u^p Z_i X_j`, and `D_s` is the multiset of these weights
(`MacdonaldFlow.Cone.directWeights`). `U_s` is the multiset of the weights of the slots of level `s`
(`MacdonaldFlow.Cone.levelWeights`), so that `D_{s+1} = D_s + U_s`. `V_T`, `M`, `qD`, `βD`, `m_μ`,
`D_T`, the weight balance and the endpoint identity are as in
`StanleyConj.MacdonaldFlowEndpointIdentity`.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §§3–4, for the ambient characters and
equation (8). `notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "Transfer across
first inputs".

## Proof status

The results of this module that do not mention `MacdonaldFlow.Cone.ThreeEqualities` use only the
definitions of the endpoint factor and of the weights. `MacdonaldFlow.Cone.ThreeEqualities.of_same_skew`
uses `MacdonaldFlow.Cone.threeEqualities_iff` and `MacdonaldFlow.Cone.threeEqualities_of_fittingWords`, which use
Claim K.
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow.Cone

variable {μ κ ν lam : YoungDiagram}

/-- The weights of level `s` of the direct slots: for each ordered pair `(j, i)` of growing columns,
in source and sink order, the weight of the slot `(j, i, s)`. Raising the capacity from `s` to
`s + 1` adds these `n²` weights (`MacdonaldFlow.Cone.directWeights_succ`). -/
def levelWeights (ν lam : YoungDiagram) (s : ℕ) : Multiset Weight :=
  univ.val.map fun e : Fin (growingColumns ν lam) × Fin (growingColumns ν lam) =>
    directWeight ν lam (e.1, e.2, Fin.last s)

/-- The image of the finite set of all indices under `f`, as a multiset, is the sum of the
singletons `{f i}`. -/
private theorem map_univ_eq_sum {ι : Type} [Fintype ι] (f : ι → Weight) :
    univ.val.map f = ∑ i, ({f i} : Multiset Weight) := by
  rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (univ.val.map f), Multiset.map_map]
  rfl

/-- `D_{s+1} = D_s + U_s` as multisets, where `U_s` is the multiset of the weights of level `s`.
Multiplicities are kept, so equal weights at different slots are counted separately. -/
theorem directWeights_succ (ν lam : YoungDiagram) (s : ℕ) :
    directWeights ν lam (s + 1) = directWeights ν lam s + levelWeights ν lam s := by
  unfold directWeights levelWeights
  simp only [map_univ_eq_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_castSucc (n := s), sum_add_distrib]
  rfl

/-- The weight of the direct slot with source `j`, sink `i` and level `p` evaluates to
`u^p Z_i X_j`, the node product at level `p` used in the endpoint correction. -/
theorem directWeight_eval (ν lam : YoungDiagram)
    (i j : Fin (growingColumns ν lam)) {s : ℕ} (p : Fin s) :
    let γ := directWeight ν lam (j, i, p)
    macQ ^ γ .e1 * macT⁻¹ ^ γ .e2 = u ^ p.val * (Znode ν lam i * Xnode ν lam j) := by
  have hb : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  rw [← div_mul_cancel₀ (u ^ p.val * _) hb, normalized_node]
  unfold beta
  rw [div_eq_mul_inv, mul_mul_mul_comm, ← zpow_add_one₀ macQ_ne_zero,
    ← zpow_sub_one₀ macT_ne_zero]
  simp only [directWeight, wt2, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show TBasis.e1 ≠ .e2 by decide),
    Finsupp.single_eq_of_ne (show TBasis.e2 ≠ .e1 by decide), add_zero, zero_add,
    inv_zpow, ← zpow_neg]
  congr 2 <;> omega

/-- `e(U_s) = ∏_{i,j} (1 - u^s Z_i X_j)`: the Euler product of level `s` of the direct slots is the
product of the linear factors at level `s` over all lattice boxes. -/
theorem planeEuler_levelWeights (ν lam : YoungDiagram) (s : ℕ) :
    planeEuler (levelWeights ν lam s) =
      ∏ i, ∏ j, (1 - u ^ s * (Znode ν lam i * Xnode ν lam j)) := by
  rw [planeEuler, levelWeights, Multiset.map_map, ← prod_eq_multiset_prod,
    Fintype.prod_prod_type, prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
    congrArg (fun x : QQt => 1 - x) (directWeight_eval ν lam i j (Fin.last s))

/-- For growing columns `i` and `j` and `v := Z_i X_j`,
`C(h_j, s, v) = C(h_j, s + 1, v) · (1 - u^s v)`. If `s < h_j`, the factor `1 - u^s v` is removed
from the numerator of `C(h_j, s, v)`. If `s ≥ h_j`, it is added to the denominator, where it is
nonzero by `MacdonaldFlow.linear_ne`. -/
theorem correction_succ (ν lam : YoungDiagram) (i j : Fin (growingColumns ν lam)) (s : ℕ) :
    let v := Znode ν lam i * Xnode ν lam j
    correction (height ν lam j) s v =
      correction (height ν lam j) (s + 1) v * (1 - u ^ s * v) := by
  let v := Znode ν lam i * Xnode ν lam j
  let L (p : ℕ) := 1 - u ^ p * v
  dsimp only [correction]
  rcases lt_or_ge s (height ν lam j) with hs | hs
  · rw [Ico_eq_empty_of_le hs.le, Ico_eq_empty_of_le (show s + 1 ≤ height ν lam j from hs),
      prod_empty, mul_one,
      ← prod_Ico_consecutive L (Nat.le_succ s) hs, Nat.Ico_succ_singleton, prod_singleton,
      div_mul_eq_mul_div, mul_comm (L s)]
  · have hn := linear_ne ν lam i j s hs
    rw [Ico_eq_empty_of_le hs, Ico_eq_empty_of_le (hs.trans (Nat.le_succ _)),
      prod_empty, prod_Ico_succ_top hs, ← mul_assoc, ← div_div _ _ (L s),
      div_mul_cancel₀ _ hn]

/-- `E_s = E_{s+1} · e(U_s)`, where `U_s` is level `s` of the direct slots. This holds also when
`e(U_s) = 0`. -/
theorem endpointFactor_succ (ν lam : YoungDiagram) (s : ℕ) :
    endpointFactor ν lam s = endpointFactor ν lam (s + 1) * planeEuler (levelWeights ν lam s) := by
  rw [planeEuler_levelWeights, endpointFactor, endpointFactor, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => correction_succ ν lam i j s

/-- `e(Γ + Γ′) = e(Γ) · e(Γ′)` for multisets `Γ` and `Γ′` of weights. -/
theorem planeEuler_add (M N : Multiset Weight) :
    planeEuler (M + N) = planeEuler M * planeEuler N := by
  rw [planeEuler, Multiset.map_add, Multiset.prod_add]
  rfl

/-- Let `s ≤ s′` and let `Γ`, `Γ′` be multisets of weights with `Γ + D_{s′} = Γ′ + D_s`. Then
`E_s · e(Γ) = E_{s′} · e(Γ′)`. The proof adds one level of direct slots at a time with
`MacdonaldFlow.Cone.endpointFactor_succ`, so it never divides by an Euler product, and it applies when
some level contains a weight equal to 1. -/
theorem endpointFactor_mul_planeEuler_of_le {s t : ℕ} (hst : s ≤ t) {M N : Multiset Weight}
    (he : M + directWeights ν lam t = N + directWeights ν lam s) :
    endpointFactor ν lam s * planeEuler M = endpointFactor ν lam t * planeEuler N := by
  induction hst using Nat.decreasingInduction generalizing M with
  | self => rw [add_right_cancel he]
  | of_succ k _ ih =>
    have hnext : (M + levelWeights ν lam k) + directWeights ν lam t =
        N + directWeights ν lam (k + 1) := by
      rw [add_right_comm, he, directWeights_succ, add_assoc]
    rw [← ih hnext, planeEuler_add, endpointFactor_succ ν lam k]
    ring

/-- Let `w` and `v` be coordinate weights that satisfy the weight balance for `(μ, ν; λ)` and for
`(κ, ν; λ)`. Then `E_{μ′₂} · e(W_μ) · e(V_{(κ,ν;λ)}) = E_{κ′₂} · e(W_κ) · e(V_{(μ,ν;λ)})`, where
`W_μ` and `W_κ` are the multiset differences `(V_T + D_s + βD) - qD - M` of the two triples
(`MacdonaldFlow.Cone.ambientWeights`) and `V` denotes the tangent weights. The weight balances give
a multiset identity to which `MacdonaldFlow.Cone.endpointFactor_mul_planeEuler_of_le` applies. No
sizes are compared. -/
theorem endpointFactor_mul_planeEuler_eq
    {w : Fin (ambientDim μ ν lam) → Weight} {v : Fin (ambientDim κ ν lam) → Weight}
    (ha : HasAmbientWeights μ ν lam w) (hb : HasAmbientWeights κ ν lam v) :
    endpointFactor ν lam (μ.colLen 1) *
      (planeEuler (ambientWeights μ ν lam) * planeEuler (vtWts κ ν lam)) =
    endpointFactor ν lam (κ.colLen 1) *
      (planeEuler (ambientWeights κ ν lam) * planeEuler (vtWts μ ν lam)) := by
  have h : ambientWeights μ ν lam + vtWts κ ν lam + directWeights ν lam (κ.colLen 1) =
      ambientWeights κ ν lam + vtWts μ ν lam + directWeights ν lam (μ.colLen 1) := by
    have hw := ha.weights_eq
    have hv := hb.weights_eq
    unfold HasAmbientWeights at ha hb
    rw [hw] at ha
    rw [hv] at hb
    apply add_right_cancel (b := mixedWeights ν lam + endWeights ν lam (wt2 1 0))
    calc
      _ = (ambientWeights μ ν lam + mixedWeights ν lam + endWeights ν lam (wt2 1 0)) +
          vtWts κ ν lam + directWeights ν lam (κ.colLen 1) := by ac_rfl
      _ = (ambientWeights κ ν lam + mixedWeights ν lam + endWeights ν lam (wt2 1 0)) +
          vtWts μ ν lam + directWeights ν lam (μ.colLen 1) := by rw [ha, hb]; ac_rfl
      _ = _ := by ac_rfl
  rw [← planeEuler_add, ← planeEuler_add]
  rcases le_total (μ.colLen 1) (κ.colLen 1) with hl | hl
  · exact endpointFactor_mul_planeEuler_of_le hl h
  · exact (endpointFactor_mul_planeEuler_of_le hl h.symm).symm

/-- If `|μ| = |κ|`, then `D_{(μ,ν;λ)} · m_κ = D_{(κ,ν;λ)} · m_μ`. The arm sum `a(μ)` occurs in both
`D_{(μ,ν;λ)}` and `m_μ`, and the remaining factors depend on μ only through `|μ|`. -/
theorem claimKFactor_mul_coneMonomial (ν lam : YoungDiagram) (hs : μ.size = κ.size) :
    macClaimKFactor μ ν lam * coneMonomial κ = macClaimKFactor κ ν lam * coneMonomial μ := by
  simp only [macClaimKFactor, macMono_eq, coneMonomial, pow_add, hs]
  ring

/-- Let `|μ| = |κ|`, and let `w` and `v` be coordinate weights that satisfy the weight balance for
`(μ, ν; λ)` and for `(κ, ν; λ)`. Then the endpoint identity holds for `(μ, ν; λ)` if and only if it
holds for `(κ, ν; λ)`. The capacities `μ′₂` and `κ′₂` may differ. The proof multiplies both
identities by nonzero factors and applies `MacdonaldFlow.Cone.endpointFactor_mul_planeEuler_eq` and
`MacdonaldFlow.Cone.claimKFactor_mul_coneMonomial`. The theorem assumes the weights and does not
construct them. -/
theorem endpointIdentity_iff_of_same_skew
    {w : Fin (ambientDim μ ν lam) → Weight} {v : Fin (ambientDim κ ν lam) → Weight}
    (ha : HasAmbientWeights μ ν lam w) (hb : HasAmbientWeights κ ν lam v)
    (hs : μ.size = κ.size) :
    EndpointIdentity μ ν lam ↔ EndpointIdentity κ ν lam := by
  have hm (ρ : YoungDiagram) : coneMonomial ρ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)
  have hn (ρ : YoungDiagram) :=
    mul_ne_zero (hm ρ) (tangentEuler_ne_zero ρ ν lam)
  unfold EndpointIdentity
  rw [← mul_left_inj' (hn κ), ← mul_left_inj' (hn μ) (a := macClaimKFactor κ ν lam * _)]
  apply iff_of_eq
  congr 1
  · rw [mul_mul_mul_comm, claimKFactor_mul_coneMonomial ν lam hs]
    ring
  · calc
      _ = endpointFactor ν lam (μ.colLen 1) *
          (planeEuler (ambientWeights μ ν lam) * planeEuler (vtWts κ ν lam)) *
          (coneMonomial μ * coneMonomial κ) := by ac_rfl
      _ = _ := by rw [endpointFactor_mul_planeEuler_eq ha hb]; ac_rfl

/-- Let `A` be a presentation for `(μ, ν; λ)` and `P` a Macdonald family such that the three
equalities (`MacdonaldFlow.Cone.ThreeEqualities`) hold for `A` and `P`, and let `(μ, ν; λ)` have
Schur support. Let `B` be a presentation for `(κ, ν; λ)` with `κ` nonempty, let `(κ, ν; λ)` have
Schur support and let `Q` be a Macdonald family for which the fitting-word comparisons
(`MacdonaldFlow.FittingWordComparisons`) hold for `(κ, ν; λ)`. Then the three equalities hold for
`B` and `Q`. Schur support of both triples gives `|μ| = |κ|`, and
`MacdonaldFlow.Cone.endpointIdentity_iff_of_same_skew` transfers the endpoint identity from μ to κ.

The presentation `B` and the word comparisons are hypotheses.
`MacdonaldFlow.Cone.Presentation.threeEqualities_holds` proves the conclusion for any presentation without
the word hypothesis. For a triple with Schur support and nonempty μ and ν,
`MacdonaldFlow.Cone.threeEqualities_exists` constructs a presentation for which the three equalities
hold. -/
theorem ThreeEqualities.of_same_skew {A : Presentation μ ν lam} {P : YoungDiagram → SymFun QQt}
    (ht : ThreeEqualities A P) (hP : IsMacdonaldP macQ macT P) (h : SchurSupported μ ν lam)
    (B : Presentation κ ν lam) {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    (hk : 0 < κ.size) (h' : SchurSupported κ ν lam) (hc : FittingWordComparisons Q κ ν lam) :
    ThreeEqualities B Q := by
  have hs := Nat.add_right_cancel (h.size.trans h'.size.symm)
  have he := ((threeEqualities_iff A hP h).mp ht).2
  exact threeEqualities_of_fittingWords B hQ hk h' hc
    ((endpointIdentity_iff_of_same_skew A.ambient B.ambient hs).mp he)

end MacdonaldFlow.Cone
