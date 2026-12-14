import StanleyConj.MacdonaldFlowTriangle

/-!
# The endpoint identity for a fixed skew diagram

Equation (8) of `879bab1:notes/macdonald_flow_tangent_cone.md`, §4,
has the same truth value for any two first inputs of equal size with
the ambient characters prescribed in §3. The common skew diagram fixes both the
reversed hooks and the interaction. A change of capacity adds the same
Euler factors to the direct slots as it removes from the endpoint
correction. We prove this without dividing by a direct-slot product.
-/

noncomputable section

open MvPolynomial Geo UnionCorr UnionCorr.Windowing SymFun Finset

namespace MacdonaldFlow.Cone

variable {μ κ ν lam : YoungDiagram}

/-- Increasing capacity from s to s + 1 adds one slot for every ordered
pair of growing columns. The pair is in source, sink order. -/
def levelWeights (ν lam : YoungDiagram) (s : ℕ) : Multiset Weight :=
  univ.val.map fun e : Fin (growingColumns ν lam) × Fin (growingColumns ν lam) =>
    directWeight ν lam (e.1, e.2, Fin.last s)

/-- Writing a mapped multiset as a sum of singletons permits splitting
the indexing type without losing multiplicities. -/
private theorem map_univ_eq_sum {ι : Type} [Fintype ι] (f : ι → Weight) :
    univ.val.map f = ∑ i, ({f i} : Multiset Weight) := by
  rw [sum_eq_multiset_sum, ← Multiset.sum_map_singleton (univ.val.map f), Multiset.map_map]
  rfl

/-- The new level is added with multiplicities, including any coincident
weights after specialization to the physical nodes. -/
theorem directWeights_succ (ν lam : YoungDiagram) (s : ℕ) :
    directWeights ν lam (s + 1) = directWeights ν lam s + levelWeights ν lam s := by
  unfold directWeights levelWeights
  simp only [map_univ_eq_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_castSucc (n := s), sum_add_distrib]
  rfl

/-- A direct slot of the ambient representation has exactly the monomial
used in the endpoint correction. -/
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

/-- The Euler product of the new level is the product of the physical
linear factors over all lattice boxes. -/
theorem planeEuler_levelWeights (ν lam : YoungDiagram) (s : ℕ) :
    planeEuler (levelWeights ν lam s) =
      ∏ i, ∏ j, (1 - u ^ s * (Znode ν lam i * Xnode ν lam j)) := by
  rw [planeEuler, levelWeights, Multiset.map_map, ← prod_eq_multiset_prod,
    Fintype.prod_prod_type, prod_comm]
  exact prod_congr rfl fun i _ => prod_congr rfl fun j _ =>
    congrArg (fun x : QQt => 1 - x) (directWeight_eval ν lam i j (Fin.last s))

/-- Below the column height, the new level comes out of the numerator.
From the height onwards it enters the denominator and is nonzero. -/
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

/-- The full prefactor for capacity s is the next prefactor times the
Euler product at level s, even when that product vanishes. -/
theorem prefactor_succ (ν lam : YoungDiagram) (s : ℕ) :
    prefactor ν lam s = prefactor ν lam (s + 1) * planeEuler (levelWeights ν lam s) := by
  rw [planeEuler_levelWeights, prefactor, prefactor, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => correction_succ ν lam i j s

/-- Euler products multiply on direct sums of torus representations. -/
theorem planeEuler_add (M N : Multiset Weight) :
    planeEuler (M + N) = planeEuler M * planeEuler N := by
  rw [planeEuler, Multiset.map_add, Multiset.prod_add]
  rfl

/-- When the change of weights is the change of direct slots, the endpoint
correction compensates for every added level, including levels with a
trivial character. The proof adds one level at a time before evaluating. -/
theorem prefactor_mul_planeEuler_of_le {s t : ℕ} (hst : s ≤ t) {M N : Multiset Weight}
    (he : M + directWeights ν lam t = N + directWeights ν lam s) :
    prefactor ν lam s * planeEuler M = prefactor ν lam t * planeEuler N := by
  induction hst using Nat.decreasingInduction generalizing M with
  | self => rw [add_right_cancel he]
  | of_succ k _ ih =>
    have hnext : (M + levelWeights ν lam k) + directWeights ν lam t =
        N + directWeights ν lam (k + 1) := by
      rw [add_right_comm, he, directWeights_succ, add_assoc]
    rw [← ih hnext, planeEuler_add, prefactor_succ ν lam k]
    ring

/-- At fixed skew diagram the product of the endpoint factor and the
ambient change of Euler products does not depend on the first input.
The comparison is cross multiplied in the two original tangent spaces. -/
theorem prefactor_mul_planeEuler_eq
    {w : Fin (ambientDim μ ν lam) → Weight} {v : Fin (ambientDim κ ν lam) → Weight}
    (ha : HasAmbientWeights μ ν lam w) (hb : HasAmbientWeights κ ν lam v) :
    prefactor ν lam (μ.colLen 1) *
      (planeEuler (ambientWeights μ ν lam) * planeEuler (vtWts κ ν lam)) =
    prefactor ν lam (κ.colLen 1) *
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
  · exact prefactor_mul_planeEuler_of_le hl h
  · exact (prefactor_mul_planeEuler_of_le hl h.symm).symm

/-- The ratio of the Claim K multiplier to the flow monomial depends
on the size of the first input. Its arm sum cancels. -/
theorem claimKFactor_mul_coneMonomial (ν lam : YoungDiagram) (hs : μ.size = κ.size) :
    macClaimKFactor μ ν lam * coneMonomial κ = macClaimKFactor κ ν lam * coneMonomial μ := by
  simp only [macClaimKFactor, macMono_eq, coneMonomial, pow_add, hs]
  ring

/-- With the prescribed weights over a fixed skew shape and equal input sizes,
checking the scalar identity (8) for either input suffices for both. Their
capacities may differ. This does not assert existence of either embedding. -/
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
      _ = prefactor ν lam (μ.colLen 1) *
          (planeEuler (ambientWeights μ ν lam) * planeEuler (vtWts κ ν lam)) *
          (coneMonomial μ * coneMonomial κ) := by ac_rfl
      _ = _ := by rw [prefactor_mul_planeEuler_eq ha hb]; ac_rfl

/-- Transfer the endpoint calculation from μ to a nonempty input κ
with the same ν and λ. Schur support at both triples implies |μ| = |κ|.
Their second column lengths can differ. The change in direct slots
compensates for the change in the endpoint factor.

The target presentation B and the fitting word comparisons for Q are
separate inputs to this argument. `Presentation.triangle_holds` proves
the comparison for a given presentation without a word hypothesis.
For two nonempty inputs `triangle_exists` also constructs the presentation. -/
theorem Triangle.of_same_skew {A : Presentation μ ν lam} {P : YoungDiagram → SymFun QQt}
    (ht : Triangle A P) (hP : IsMacdonaldP macQ macT P) (h : Supported μ ν lam)
    (B : Presentation κ ν lam) {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    (hk : 0 < κ.size) (h' : Supported κ ν lam) (hc : FittingWordComparisons Q κ ν lam) :
    Triangle B Q := by
  have hs := Nat.add_right_cancel (h.size.trans h'.size.symm)
  have he := ((triangle_iff A hP h).mp ht).2
  exact triangle_of_fittingWords B hQ hk h' hc
    ((endpointIdentity_iff_of_same_skew A.ambient B.ambient hs).mp he)

end MacdonaldFlow.Cone
