import StanleyConj.S6MacStanleySums
import StanleyConj.S6HiddenStructure
import StanleyConj.S6StanleySumsObs
import StanleyConj.Hook21TwoCol
import StanleyConj.Hook21MacPieri
import StanleyConj.UnionStairWeights

/-!
# The 26- and 27-term Jack and Macdonald sums at `C = 2`

Mickler's 26-term Petersen sum (`arxiv/final.tex`, equation `eq:721sum`) and the
27-term direct sum (`wall_factorization_2.tex`, Example `ex:C2`) both evaluate to the
integral Jack pairing at `((2,1), (2,1); (3,2,1))`. With Laurent coefficients and the
diagram-weight factor, both diagram lists also give the integral Macdonald pairing.
The evaluation proofs use double Pieri and exact polynomial identities checked by Lean.
They require neither chamber certificates nor Claim K.

The unsigned tables match the stored no-edge and one-edge representatives, respectively,
after explicit permutations. The chamber realization theorems separately assume genericity
and a Stanley expansion of the representative's initial ideal. For the direct sum this
assumption is `OneEdgeExpansion`. The base-triple evaluations do not establish the general
seven-parameter window conjecture stated in `S6MicklerWindows.lean`.
-/

namespace UnionCorr.FrameSums.C2

open MvPolynomial Geo Geo.PLem S6 HiddenStructure MacStanleySums.C2

/-- The transversal of a lattice diagram: the selected boxes use `B_ji`, the other
boxes use `A_ij`, and the pivot uses `a_p` for `U` and `b_p` for `L`. -/
def directTransversal (S : List (ℕ × ℕ)) (p : HookState) : List (YCoord 3) :=
  (if p = .U then .ap else .c .Bp) ::
    (List.finRange 3).flatMap fun i => (List.finRange 3).map fun j =>
      if (i.val, j.val) ∈ S then .c (.B j i) else .c (.A i j)

/-- The coefficients of the direct Jack sum, before removing signs. -/
def directCoefficient : ℕ → ℤ
  | 0 => 6
  | 1 => -2
  | 2 => 1
  | _ => 0

/-- The absolute values of the specialized Jack coefficients. -/
def directMultiplicity (k : ℕ) : ℤ := |directCoefficient k|

def directCycleList : List (List (YCoord 3) × ℤ) :=
  c2PaperTermList.map fun t => (directTransversal t.1 t.2.1, directMultiplicity t.2.2)

/-- The base diagram of the direct sum. -/
def directBase : Finset (YCoord 3) :=
  (directTransversal [(0, 0), (1, 1), (2, 2)] .L).toFinset

/-- The Jack sign of each coefficient is the parity of the number of boxes
in which its diagram differs from the base diagram. -/
theorem directCycle_signs :
    c2PaperTermList.all (fun t =>
      decide (directCoefficient t.2.2 =
        (-1) ^ ((directTransversal t.1 t.2.1).toFinset \ directBase).card *
          directMultiplicity t.2.2)) = true := by
  decide

/-- Read a transversal in the order of the ten physical boxes. -/
def directFrameWord (S : List (ℕ × ℕ)) (p : HookState) : List HookState :=
  c2UpperList.map fun m => if m ∈ directTransversal S p then .U else .L

/-- The hook-state dictionary agrees with the paper on all 27 rows. -/
theorem directFrameWord_diagrams :
    (c2PaperTermList.map fun t => frameDiag (directFrameWord t.1 t.2.1)) =
      c2PaperTermList.map fun t => fullDiag t.1 t.2.1 := by
  decide

/-- The unsigned direct sum in the Plücker frame. -/
noncomputable def directCycle : Finset (YCoord 3) →₀ ℤ := finsuppOfList directCycleList

/-- The permutation with list of images `[0, 4, 1, 3, 2, 5]`. -/
def directPermutation : Equiv.Perm (Fin 6) := Equiv.swap 1 4 * Equiv.swap 2 4

private def directPermFun (m : YCoord 3) : YCoord 3 :=
  (c2CoordList.find? fun m' => plSet m' = (plSet m).map directPermutation.toEmbedding).getD m

private theorem plSet_directPermFun :
    ∀ m, plSet (directPermFun m) = (plSet m).map directPermutation.toEmbedding := by
  decide

private theorem permE_directPermutation : ⇑(permE directPermutation) = directPermFun :=
  funext fun m => plSet_injective (by rw [plSet_permE, plSet_directPermFun])

/-- All 27 transversals and their multiplicities agree with the permuted one-edge
table. No geometric existence or Gröbner-basis claim is used in this comparison. -/
theorem directCycle_eq_oneEdge :
    directCycle = act (permE directPermutation) (c2Rep 1) := by
  rw [directCycle, c2Rep, act_finsuppOfList, permE_directPermutation]
  exact finsuppOfList_perm (by decide)

/-- The one-edge representative weight (orbit 3 in the data), shifted by 87. -/
def oneEdgeWeight (m : YCoord 3) : ℕ :=
  ([24, 141, 97, 86, 53, 174, 97, 33, 121, 44,
     130, 53, 141, 77, 0, 121, 88, 77, 33, 150] : List ℕ).getD (c2Idx m) 0

/-- The weight in the coordinates of the direct sum. -/
noncomputable def directWeight : YCoord 3 → ℕ :=
  oneEdgeWeight ∘ (permE directPermutation).symm

/-- The two coordinates of each box have the same pair-sum for the one-edge weight. -/
theorem oneEdgeWeight_frame : IsFrameWeight frame2 oneEdgeWeight :=
  ⟨174, by decide⟩

private theorem xc_oneEdgeWeight :
    ∀ i, xc oneEdgeWeight i = ![276, -252, -780, -12, 384, 384] i := by
  decide

private theorem oneEdgeWeight_max : ∀ j, j ≠ 2 → |xc oneEdgeWeight j| < |xc oneEdgeWeight 2| := by
  intro j
  rw [xc_oneEdgeWeight, xc_oneEdgeWeight]
  revert j
  decide

/-- The one-edge witness satisfies the numerical genericity criterion. -/
theorem oneEdgeWeight_crit : GenericCrit oneEdgeWeight := by
  refine ⟨fun a b => ?_, 2, oneEdgeWeight_max⟩
  rw [xc_oneEdgeWeight, xc_oneEdgeWeight]
  revert a b
  decide

/-- The numerical type of the witness is the stored one-edge type. -/
theorem oneEdgeWeight_type : chamberType oneEdgeWeight = c2RepType 1 := by
  have hex := oneEdgeWeight_crit.2
  unfold chamberType
  rw [dif_pos hex, choose_eq_of_max hex 2 oneEdgeWeight_max, funext xc_oneEdgeWeight]
  decide

/-- The assertion left to certify about the one-edge initial ideal. -/
def OneEdgeExpansion : Prop :=
  IsGeneric frame2 (Yideal 3) oneEdgeWeight ∧
    IsStanleyExpansion frame2 (limit oneEdgeWeight (Yideal 3)) (c2Rep 1)

private theorem directPermutation_mem :
    permE directPermutation ∈ frameSymm frame2 (Yideal 3) := by
  rw [show frameSymm frame2 (Yideal 3) = geomWeylGroup from frameSymmC2]
  exact Subgroup.subset_closure (Or.inl ⟨directPermutation, rfl⟩)

/-- Once the one-edge representative is certified, the direct sum is the expansion
of the explicit transformed weight. -/
theorem directCycle_at_weight (h : OneEdgeExpansion) :
    IsGeneric frame2 (Yideal 3) directWeight ∧
      IsStanleyExpansion frame2 (limit directWeight (Yideal 3)) directCycle := by
  let e : frameSymm frame2 (Yideal 3) := ⟨permE directPermutation, directPermutation_mem⟩
  let ω : GenericWeight frame2 (Yideal 3) := ⟨oneEdgeWeight, h.1⟩
  have hs := (Chamber.ofWeight ω).expansion_smul e h.2
  rw [← directCycle_eq_oneEdge] at hs
  exact ⟨(Chamber.transform e ω).property, hs⟩

/-- The direct table has a unique attracting diagram of multiplicity six. -/
theorem directCycle_attracting : IsAttracting frame2 directCycle directBase ∧
    directCycle directBase = 6 := by
  let X := designX (c2RepType 1).1 (c2RepType 1).2.1
  let e := permE directPermutation
  have hX : X.map e.toEmbedding = directBase := by
    have he : (e.toEmbedding : YCoord 3 → YCoord 3) = directPermFun := permE_directPermutation
    rw [Finset.map_eq_image, he]
    decide
  rw [← hX]
  constructor
  · rw [directCycle_eq_oneEdge]
    exact isAttracting_act frame2 e (comm_of_mem_frameSymm directPermutation_mem)
      (c2Rep_attracting 1).1
  · rw [directCycle_eq_oneEdge]
    change act e (c2Rep 1) (X.map e.toEmbedding) = 6
    rw [act_apply_map]
    exact (c2Rep_attracting 1).2.trans (by decide)

/-- The direct sum and its attracting diagram in the chamber of `directWeight`,
conditional on certification of the representative's initial ideal. -/
theorem directCycle_in_chamber (h : OneEdgeExpansion) :
    ∃ τ : Chamber frame2 (Yideal 3),
      IsStanleyExpansion frame2 τ.ideal directCycle ∧
        IsAttracting frame2 directCycle directBase ∧ directCycle directBase = 6 :=
  ⟨Chamber.ofWeight ⟨directWeight, (directCycle_at_weight h).1⟩,
    (directCycle_at_weight h).2, directCycle_attracting⟩

/-- In the Plücker coordinates of `hsSum`, the unsigned Petersen table is the
expansion of a chamber without an edge, conditional on certification of its
representative's initial ideal. -/
theorem petersenCycle_in_chamber
    (h : IsGeneric frame2 (Yideal 3) c2Weight0 ∧
      IsStanleyExpansion frame2 (limit c2Weight0 (Yideal 3)) (c2Rep 0)) :
    ∃ τ : Chamber frame2 (Yideal 3), IsStanleyExpansion frame2 τ.ideal hsSum := by
  let ω : GenericWeight frame2 (Yideal 3) := ⟨c2Weight0, h.1⟩
  have he : permE (Equiv.swap 3 4) ∈ frameSymm frame2 (Yideal 3) := by
    rw [show frameSymm frame2 (Yideal 3) = geomWeylGroup from frameSymmC2]
    exact Subgroup.subset_closure (Or.inl ⟨Equiv.swap 3 4, rfl⟩)
  let e : frameSymm frame2 (Yideal 3) := ⟨permE (Equiv.swap 3 4), he⟩
  refine ⟨e • (Chamber.ofWeight ω), ?_⟩
  rw [c2PaperSumInOrbit]
  exact (Chamber.ofWeight ω).expansion_smul e h.2

private noncomputable def coneTotal : Wt 3 →+ (Unit →₀ ℤ) :=
  (Finsupp.singleAddHom ()).comp (chiOf fun
    | .row _ => 1
    | .col _ => 0
    | .beta => 2)

private theorem coneTotal_wY (m : YCoord 3) : coneTotal (wY m) = totDeg _ m := by
  rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _)
  all_goals
    apply Finsupp.ext
    rintro ⟨⟩
    simp [coneTotal, totDeg, wY, wP, chiOf_tt, chiOf_hookLp, chiOf_bet]

private theorem limit_eq_initIdeal_wY (ω : YCoord 3 → ℕ) :
    limit ω (Yideal 3) = initIdeal wY ω (Yideal 3) := by
  let I := Yideal 3
  have hw : ∀ m : YCoord 3, coneTotal (wY m) = totDeg _ m := coneTotal_wY
  unfold limit
  rw [ActionAux.initIdeal_eq_span, ActionAux.initIdeal_eq_span]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hfI, _, _, rfl⟩
    rw [← ActionAux.initIdeal_eq_span]
    apply KTheory.mem_of_components wY ((initIdeal wY ω I).restrictScalars ℂ)
    intro γ
    let k := (omegaLift ω f).natTrailingDegree
    let g := weightedHomogeneousComponent wY γ f
    have hc (j : ℕ) : weightedHomogeneousComponent wY γ (weightedHomogeneousComponent ω j f) =
        weightedHomogeneousComponent ω j g := by
      ext d
      simp only [coeff_weightedHomogeneousComponent, g]
      split_ifs <;> rfl
    rw [initForm_eq_component, hc k]
    by_cases h0 : weightedHomogeneousComponent ω k g = 0
    · rw [h0]; exact zero_mem _
    · rw [← initForm_eq_of ω g k h0]
      exact Submodule.subset_span
        ⟨g, StairTC.Yideal_homogeneous 3 f hfI γ, γ, weightedHomogeneousComponent_mem wY f γ, rfl⟩
      intro j hj
      rw [← hc, ← coeff_omegaLift, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]
  · apply Ideal.span_le.mpr
    rintro _ ⟨f, hf, γ, hh, rfl⟩
    exact Ideal.subset_span ⟨f, hf, coneTotal γ, by
      rw [← funext hw]
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr
        (fun d hd => by rw [StairTC.weight_comp,
          (mem_weightedHomogeneousSubmodule _ _ _ _).mp hh hd]), rfl⟩

private noncomputable def framePositiveChar : (Option (YCoord 3) →₀ ℤ) →+ ℤ :=
  (Finsupp.linearCombination ℤ fun x : Option (YCoord 3) => if x = none then (2 : ℤ) else 1).toAddMonoidHom

private theorem framePositive : IsPositiveGrading (frameWt frame2) := by
  refine ⟨framePositiveChar, fun m => ?_⟩
  by_cases hm : m ∈ frame2.upper
  · rw [ActionAux.frameWt_of_mem hm]
    simp [framePositiveChar]
  · rw [ActionAux.frameWt_of_not_mem hm, map_sub]
    simp [framePositiveChar]

private theorem coneCodim :
    krullDim (Yideal 3) + (10 : WithBot ℕ∞) = (Fintype.card (YCoord 3) : WithBot ℕ∞) := by
  have hc : mdeg wY (Yideal 3) = classP 3 := ynClassEq3.2
  have hm : classP 3 ≠ 0 := by
    have hm := kMoment_P 3 (by decide)
    rw [classP, mdeg_eq_of_moments _ _ _ hm.1 hm.2]
    exact smul_ne_zero (by norm_num) hm.2
  exact StairTC.codim_of_mdeg wY (StairTC.wY_positive 3 le_rfl) _
    (StairTC.Yideal_homogeneous 3) (StairTC.Yideal_ne_top 3) 10 (hc ▸ hm)
    (hc ▸ classP_isHomogeneous 3 (by decide))

/-- For the Plücker cone, specialization from the frame grading gives its class
in the cone weights. The initial ideal and the cone have the same Hilbert function
in the latter grading. -/
theorem classP_eq_directCycle (h : OneEdgeExpansion) :
    Geo.classP 3 = stanleyPoly wY directCycle := by
  let J := limit directWeight (Yideal 3)
  let v := frameWt frame2
  have hs : IsStanleyExpansion frame2 J directCycle := (directCycle_at_weight h).2
  have hJ : IsHomogeneousIdeal v J := (directCycle_at_weight h).1.2
  have hw : (fun m => frameToWt (v m)) = wY := (funext wY_eq_frameToWt).symm
  have hv := StairTC.wY_positive 3 le_rfl
  have hJ' : IsHomogeneousIdeal wY J := by
    rw [← hw]; exact StairTC.isHomogeneousIdeal_comp v frameToWt J hJ
  have hh : hilb wY J = hilb wY (Yideal 3) := by
    unfold J
    rw [limit_eq_initIdeal_wY]
    exact StairTC.hilb_initIdeal wY hv _ _
  have hk : kPoly wY J = kPoly wY (Yideal 3) := by
    funext γ
    simp only [kPoly, hh]
  have hdim : krullDim J = krullDim (Yideal 3) :=
    krullDim_eq_of_hilb_eq wY hv _ _ hJ' (StairTC.Yideal_homogeneous 3) hh
  have hne : J ≠ ⊤ := by
    intro hj
    have hc := coneCodim
    rw [← hdim, hj, krullDim, ringKrullDim_eq_bot_of_subsingleton] at hc
    simp at hc
  have hc := hdim ▸ coneCodim
  have hk' := StairTC.kPoly_comp v frameToWt framePositive (hw ▸ hv) J hJ
  rw [hw] at hk'
  have hm := mom_push frameToWt (kPoly v J) (kPoly_support_finite v framePositive J hJ) 10
  change mom (kPush frameToWt v J) 10 = _ at hm
  calc
    classP 3 = mdeg wY (Yideal 3) := ynClassEq3.2.symm
    _ = mdeg wY J := by rw [mdeg_eq_mdegF, mdeg_eq_mdegF, hk]
    _ = linMap frameToWt (mdeg v J) := by
      rw [StairTC.mdeg_eq_of_codim wY hv J hJ' hne 10 hc,
        StairTC.mdeg_eq_of_codim v framePositive J hJ hne 10 hc, map_smul, hk', hm]
    _ = stanleyPoly wY directCycle := by
      have hs' : mdeg v J = stanleyPoly v directCycle := hs.2
      rw [hs', linMap_stanleyPoly, hw]

/-- The direct sum in the zeta characters computes the Jack pairing for the L-shaped
hook triples with `C = 2`, with the exterior, observer and sign factors. This uses
the one-edge certificate and the library's `jackLink`. -/
theorem jackPair_eq_directCycle (h : OneEdgeExpansion)
    (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : SymFun.IsJackP jackAlpha P)
    (μ lam : YoungDiagram) (k : ℕ) (hn : (KTT.stripCols μ lam).card = 3) (hL : Zeta.LShaped μ lam k) :
    SymFun.jackPair jackAlpha P μ (hook21 k) lam =
      Zeta.extProdJ μ lam hn k * Zeta.obsJ μ lam hn k * (Geo.eps 3 : RatFunc ℚ) *
        evalJack (stanleyPoly (fun m => Zeta.zetaHom μ lam hn (wY m)) directCycle) := by
  rw [Zeta.jackLink P hP μ lam k 3 hn hL, Zeta.PCat, classP_eq_directCycle h, linMap_stanleyPoly]
  ring

end UnionCorr.FrameSums.C2

namespace MacStanleySums.C2

open UnionCorr SymFun StanleyDiagram YoungDiagram
open UnionCorr.FrameSums.C2 (directCoefficient)

noncomputable section

/-- The signed Jack sum from Example `ex:C2`, evaluated on the physical hooks of
`((2,1),(2,1);(3,2,1))`. The specialization of the coefficient table is at `s = 1`. -/
def directJackValue : RatFunc ℚ :=
  (c2PaperTermList.map fun t =>
    (at1 (lpCode t.2.2) : RatFunc ℚ) * value (jackHook jackAlpha) (fullDiag t.1 t.2.1)).sum

private abbrev mu := stair 2
private abbrev lam := stair 3

private theorem mu_eq_hook : mu = hook21 1 := YoungDiagram.ext (by decide)
private theorem mu_cells : mu.cells = {(0, 0), (0, 1), (1, 0)} := by decide
private theorem lam_cells : lam.cells = {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} := by
  decide

private def rho0 := Hook21.TwoColAux.eraseCell lam (0, 2) (by decide) (by decide)
private def rho1 := Hook21.TwoColAux.eraseCell lam (1, 1) (by decide) (by decide)
private def rho2 := Hook21.TwoColAux.eraseCell lam (2, 0) (by decide) (by decide)

attribute [local instance] Classical.propDecidable

private theorem vstrip_lam_mu : lam ∈ vStrips mu 3 := by
  refine Finset.mem_filter.mpr ⟨PairForm.mem_partitionsOf.mpr (by decide), ?_, ?_⟩
  · exact (show mu.cells ⊆ lam.cells by decide)
  intro i
  simp only [StairTC.WeightsAux.rowLen_stair]
  omega

/-- The three intermediate partitions with nonzero contributions to the double
Pieri sum are obtained by removing a corner of `(3,2,1)`. -/
private theorem intermediate :
    ((vStrips mu 2).filter fun ρ => lam ∈ vStrips ρ 1) = {rho0, rho1, rho2} := by
  classical
  ext ρ
  simp only [Finset.mem_filter, vStrips, PairForm.mem_partitionsOf]
  constructor
  · rintro ⟨⟨hs, _, _⟩, _, hle, _⟩
    have hc := Finset.card_sdiff_of_subset (show ρ.cells ⊆ lam.cells from hle)
    have hcard : (lam.cells \ ρ.cells).card = 1 := by
      rw [hc]
      change lam.size - ρ.size = 1
      rw [hs]
      decide
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
    have hm : c ∈ lam.cells \ ρ.cells := by rw [hc]; simp
    have hcρ : ρ.cells = lam.cells.erase c := by
      ext b
      simp only [Finset.mem_erase]
      constructor
      · exact fun hb => ⟨fun h => (Finset.mem_sdiff.mp hm).2 (h ▸ hb), hle hb⟩
      · rintro ⟨hbc, hb⟩
        by_contra hnot
        have h : b ∈ lam.cells \ ρ.cells := Finset.mem_sdiff.mpr ⟨hb, hnot⟩
        rw [hc] at h
        exact hbc (Finset.mem_singleton.mp h)
    have hcorner (b : ℕ × ℕ) (hb : b ∈ lam.cells) (hbc : b ≠ c) (hle : c ≤ b) : False := by
      have hbρ : b ∈ ρ.cells := hcρ ▸ Finset.mem_erase.mpr ⟨hbc, hb⟩
      exact (Finset.mem_sdiff.mp hm).2 (ρ.isLowerSet hle hbρ)
    have hc' := (Finset.mem_sdiff.mp hm).1
    rw [lam_cells] at hc'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc' ⊢
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hcorner (0, 1) (by decide) (by decide) (by decide)).elim
    · exact (hcorner (0, 2) (by decide) (by decide) (by decide)).elim
    · exact Or.inl (YoungDiagram.ext hcρ)
    · exact (hcorner (1, 1) (by decide) (by decide) (by decide)).elim
    · exact Or.inr (Or.inl (YoungDiagram.ext hcρ))
    · exact Or.inr (Or.inr (YoungDiagram.ext hcρ))
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    all_goals
      refine ⟨⟨by decide, ?_, ?_⟩, by decide, ?_, ?_⟩
      · change mu.cells ⊆ _
        decide
      · intro i
        rcases i with _ | _ | _ | i
        · simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]; decide
        · simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]; decide
        · simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]; decide
        · refine (YoungDiagram.rowLen_anti _ 3 (i + 1 + 1 + 1) (by omega)).trans ?_
          exact le_trans (b := 0) (by
            simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
            decide) (Nat.zero_le _)
      · change _ ⊆ lam.cells
        decide
      · intro i
        rcases i with _ | _ | _ | i
        · simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]; decide
        · simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]; decide
        · simp only [YoungDiagram.rowLen_eq_card, YoungDiagram.row]; decide
        · simp [StairTC.WeightsAux.rowLen_stair]

private theorem rho01 : rho0 ≠ rho1 := fun h => by
  have hc : (0, 2) ∈ rho1.cells := by decide
  exact (by decide : (0, 2) ∉ rho0.cells) (h ▸ hc)

private theorem rho02 : rho0 ≠ rho2 := fun h => by
  have hc : (0, 2) ∈ rho2.cells := by decide
  exact (by decide : (0, 2) ∉ rho0.cells) (h ▸ hc)

private theorem rho12 : rho1 ≠ rho2 := fun h => by
  have hc : (1, 1) ∈ rho2.cells := by decide
  exact (by decide : (1, 1) ∉ rho1.cells) (h ▸ hc)

private theorem gP_eq_three_terms :
    Hook21.gP 1 mu lam =
      jackVPieriCoeff jackAlpha mu rho0 * jackVPieriCoeff jackAlpha rho0 lam +
      (jackVPieriCoeff jackAlpha mu rho1 * jackVPieriCoeff jackAlpha rho1 lam +
        jackVPieriCoeff jackAlpha mu rho2 * jackVPieriCoeff jackAlpha rho2 lam) -
      Hook21.cK 1 * jackVPieriCoeff jackAlpha mu lam := by
  unfold Hook21.gP
  rw [if_pos vstrip_lam_mu, ← Finset.sum_filter, intermediate,
    Finset.sum_insert (by simp [rho01, rho02]), Finset.sum_pair rho12]

private theorem jackPieri_cells (a b : YoungDiagram) (l : List (ℕ × ℕ)) (hl : l.Nodup)
    (hc : colNotRow a b = l.toFinset) :
    jackVPieriCoeff jackAlpha a b =
      (l.map fun c => jackBox jackAlpha b c / jackBox jackAlpha a c).prod := by
  rw [jackVPieriCoeff, hc, List.prod_toFinset _ hl]

private theorem colNotRow_list (a b : YoungDiagram) :
    colNotRow a b =
      b.cells.filter (fun s => ((b.cells \ a.cells).filter (·.2 = s.2)).Nonempty ∧
        ¬ ((b.cells \ a.cells).filter (·.1 = s.1)).Nonempty) := by
  ext s
  simp only [colNotRow, Finset.mem_filter, Finset.Nonempty, Finset.mem_sdiff, and_assoc]

private theorem vPieri_mu_rho0 :
    jackVPieriCoeff jackAlpha mu rho0 =
      (jackBox jackAlpha rho0 (0, 0) / jackBox jackAlpha mu (0, 0)) *
        (jackBox jackAlpha rho0 (0, 1) / jackBox jackAlpha mu (0, 1)) := by
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
    jackPieri_cells mu rho0 [(0, 0), (0, 1)] (by decide) (by rw [colNotRow_list]; decide)

private theorem vPieri_mu_rho1 :
    jackVPieriCoeff jackAlpha mu rho1 =
      jackBox jackAlpha rho1 (1, 0) / jackBox jackAlpha mu (1, 0) :=
  by simpa using jackPieri_cells mu rho1 [(1, 0)] (by decide) (by rw [colNotRow_list]; decide)

private theorem vPieri_mu_rho2 :
    jackVPieriCoeff jackAlpha mu rho2 = 1 :=
  jackPieri_cells mu rho2 [] (by decide) (by rw [colNotRow_list]; decide)

private theorem vPieri_rho0_lam :
    jackVPieriCoeff jackAlpha rho0 lam = 1 :=
  jackPieri_cells rho0 lam [] (by decide) (by rw [colNotRow_list]; decide)

private theorem vPieri_rho1_lam :
    jackVPieriCoeff jackAlpha rho1 lam =
      jackBox jackAlpha lam (0, 1) / jackBox jackAlpha rho1 (0, 1) :=
  by simpa using jackPieri_cells rho1 lam [(0, 1)] (by decide) (by rw [colNotRow_list]; decide)

private theorem vPieri_rho2_lam :
    jackVPieriCoeff jackAlpha rho2 lam =
      (jackBox jackAlpha lam (0, 0) / jackBox jackAlpha rho2 (0, 0)) *
        (jackBox jackAlpha lam (1, 0) / jackBox jackAlpha rho2 (1, 0)) := by
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
    jackPieri_cells rho2 lam [(0, 0), (1, 0)] (by decide) (by rw [colNotRow_list]; decide)

private theorem vPieri_mu_lam :
    jackVPieriCoeff jackAlpha mu lam = 1 :=
  jackPieri_cells mu lam [] (by decide) (by rw [colNotRow_list]; decide)

private theorem at1_add (f g : SLaurent) : at1 (f + g) = at1 f + at1 g :=
  Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)

private theorem at1_neg (f : SLaurent) : at1 (-f) = -at1 f := by
  have h := at1_add (-f) f
  simp [at1] at h ⊢
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem at1_single (i : ℤ) (c : ℚ) : at1 (Finsupp.single i c) = c :=
  Finsupp.sum_single_index (by rfl)

private theorem at1_code0 : at1 (lpCode 0) = 6 := by
  norm_num [lpCode, lpPaper0, at1_add, at1_single]

private theorem at1_code1 : at1 (lpCode 1) = -2 := by
  norm_num [lpCode, lpMinusTwo, at1_neg, at1_add, at1_single]

private theorem at1_code2 : at1 (lpCode 2) = 1 := by
  rw [lpCode, lpOne, at1_single]

private theorem value_diagOf (f : Fin 3 → ℕ × ℕ → HookState) :
    value (jackHook jackAlpha) (diagOf f) =
      (∏ c ∈ mu.cells, jackHook jackAlpha (f 0 c) mu c) *
      (∏ c ∈ mu.cells, jackHook jackAlpha (f 1 c) mu c) *
      ∏ c ∈ lam.cells, jackHook jackAlpha (f 2 c).flip lam c := by
  unfold diagOf value
  dsimp only
  rw [← Finset.prod_coe_sort mu.cells (fun c => jackHook jackAlpha (f 0 c) mu c),
    ← Finset.prod_coe_sort mu.cells (fun c => jackHook jackAlpha (f 1 c) mu c),
    ← Finset.prod_coe_sort lam.cells (fun c => jackHook jackAlpha (f 2 c).flip lam c)]

private theorem mu_prod {R : Type*} [CommMonoid R] (f : ℕ × ℕ → R) :
    (∏ c ∈ mu.cells, f c) = f (0, 0) * (f (0, 1) * f (1, 0)) := by
  rw [show mu.cells = ([(0, 0), (0, 1), (1, 0)] : List (ℕ × ℕ)).toFinset by decide,
    List.prod_toFinset _ (by decide)]
  simp

private theorem lam_prod {R : Type*} [CommMonoid R] (f : ℕ × ℕ → R) :
    (∏ c ∈ lam.cells, f c) =
      f (0, 0) * (f (0, 1) * (f (0, 2) * (f (1, 0) * (f (1, 1) * f (2, 0))))) := by
  rw [show lam.cells =
    ([(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)] : List (ℕ × ℕ)).toFinset by decide,
    List.prod_toFinset _ (by decide)]
  simp

private theorem hook_arm (a : YoungDiagram) (c : ℕ × ℕ) :
    a.arm c = (a.row c.1).card - c.2 - 1 := by
  rw [YoungDiagram.arm, YoungDiagram.rowLen_eq_card]

private theorem hook_leg (a : YoungDiagram) (c : ℕ × ℕ) :
    a.leg c = (a.col c.2).card - c.1 - 1 := by
  rw [YoungDiagram.leg, YoungDiagram.colLen_eq_card]

private theorem alpha_linear_ne_zero (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    (a : RatFunc ℚ) + b * jackAlpha ≠ 0 :=
  natCast_add_natCast_mul_alpha_ne_zero a b h

private def hookPair (a : YoungDiagram) (c : ℕ × ℕ) (s : HookState) : ℕ × ℕ :=
  let l := (a.col c.2).card - c.1 - 1
  let r := (a.row c.1).card - c.2 - 1
  match s with
  | .U => (l, r + 1)
  | .L => (l + 1, r)

private def linHook (p : ℕ × ℕ) : RatFunc ℚ := p.1 + p.2 * jackAlpha

private theorem jackHook_eq_linHook (a : YoungDiagram) (c : ℕ × ℕ) (s : HookState) :
    jackHook jackAlpha s a c = linHook (hookPair a c s) := by
  cases s <;> simp [jackHook, jackUpper, jackLower, hook_arm, hook_leg, hookPair, linHook]

private theorem upper_eq (a : YoungDiagram) (c l : ℕ × ℕ) (h : hookPair a c .U = l) :
    jackUpper jackAlpha a c = linHook l := (jackHook_eq_linHook a c .U).trans (congrArg _ h)

private theorem lower_eq (a : YoungDiagram) (c l : ℕ × ℕ) (h : hookPair a c .L = l) :
    jackLower jackAlpha a c = linHook l := (jackHook_eq_linHook a c .L).trans (congrArg _ h)

private theorem box_eq (a : YoungDiagram) (c : ℕ × ℕ) (l u : ℕ × ℕ) (h : c ∈ a.cells)
    (hl : hookPair a c .L = l) (hu : hookPair a c .U = u) :
    jackBox jackAlpha a c = linHook l / linHook u := by
  rw [jackBox, if_pos h, ← hl, ← hu, ← jackHook_eq_linHook, ← jackHook_eq_linHook]
  rfl

set_option maxHeartbeats 600000 in
private theorem pieri_eq_direct :
    jackC jackAlpha mu * jackC jackAlpha mu * jackCU jackAlpha lam * Hook21.gP 1 mu lam =
      6 * (1 + 2 * jackAlpha) * (2 + jackAlpha) * jackAlpha ^ 4 *
        (2 * jackAlpha ^ 2 + 11 * jackAlpha + 2) := by
  rw [gP_eq_three_terms, vPieri_mu_rho0, vPieri_mu_rho1, vPieri_mu_rho2, vPieri_rho0_lam,
    vPieri_rho1_lam, vPieri_rho2_lam, vPieri_mu_lam, Hook21.cK_eq]
  simp only [
    box_eq rho0 (0, 0) (3, 1) (2, 2) (by decide) rfl rfl,
    box_eq rho0 (0, 1) (2, 0) (1, 1) (by decide) rfl rfl,
    box_eq mu (0, 0) (2, 1) (1, 2) (by decide) rfl rfl,
    box_eq mu (0, 1) (1, 0) (0, 1) (by decide) rfl rfl,
    box_eq rho1 (1, 0) (2, 0) (1, 1) (by decide) rfl rfl,
    box_eq mu (1, 0) (1, 0) (0, 1) (by decide) rfl rfl,
    box_eq lam (0, 1) (2, 1) (1, 2) (by decide) rfl rfl,
    box_eq rho1 (0, 1) (1, 1) (0, 2) (by decide) rfl rfl,
    box_eq lam (0, 0) (3, 2) (2, 3) (by decide) rfl rfl,
    box_eq rho2 (0, 0) (2, 2) (1, 3) (by decide) rfl rfl,
    box_eq lam (1, 0) (2, 1) (1, 2) (by decide) rfl rfl,
    box_eq rho2 (1, 0) (1, 1) (0, 2) (by decide) rfl rfl, jackC, jackCU, mu_prod, lam_prod,
    lower_eq mu (0, 0) (2, 1) rfl, lower_eq mu (0, 1) (1, 0) rfl,
    lower_eq mu (1, 0) (1, 0) rfl, upper_eq lam (0, 0) (2, 3) rfl,
    upper_eq lam (0, 1) (1, 2) rfl, upper_eq lam (0, 2) (0, 1) rfl,
    upper_eq lam (1, 0) (1, 2) rfl, upper_eq lam (1, 1) (0, 1) rfl,
    upper_eq lam (2, 0) (0, 1) rfl]
  norm_num [linHook]
  have hx0 : jackAlpha ≠ 0 := by simpa using alpha_linear_ne_zero 0 1 (by decide)
  have h (a b : ℕ) (hab : a ≠ 0 ∨ b ≠ 0) : (a : RatFunc ℚ) + b * jackAlpha ≠ 0 :=
    alpha_linear_ne_zero a b hab
  have hx1 : 1 + 2 * jackAlpha ≠ 0 := by simpa using h 1 2 (by decide)
  have hx2 : 2 + 3 * jackAlpha ≠ 0 := by simpa using h 2 3 (by decide)
  have hx3 : 2 + jackAlpha ≠ 0 := by simpa using h 2 1 (by decide)
  have hx4 : 3 + 2 * jackAlpha ≠ 0 := by simpa using h 3 2 (by decide)
  have hx5 : 1 + jackAlpha ≠ 0 := by simpa using h 1 1 (by decide)
  have hx6 : 1 + 3 * jackAlpha ≠ 0 := by simpa using h 1 3 (by decide)
  have hx7 : 2 + 2 * jackAlpha ≠ 0 := by simpa using h 2 2 (by decide)
  have hx2' : 2 + jackAlpha * 3 ≠ 0 := by rwa [mul_comm jackAlpha]
  field_simp [hx0, hx1, hx2, hx2', hx3, hx4, hx5, hx6, hx7]
  ring

private def physicalHooks (f : Fin 3 → ℕ × ℕ → HookState) : List (ℕ × ℕ) :=
  let m := [(0, 0), (0, 1), (1, 0)]
  let l := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]
  (m.map fun c => hookPair mu c (f 0 c)) ++
    (m.map fun c => hookPair mu c (f 1 c)) ++
      l.map fun c => hookPair lam c (f 2 c).flip

private theorem physicalHooks_value (f : Fin 3 → ℕ × ℕ → HookState) :
    value (jackHook jackAlpha) (diagOf f) = ((physicalHooks f).map linHook).prod := by
  simp only [value_diagOf, mu_prod, lam_prod, jackHook_eq_linHook, physicalHooks, List.map_append,
    List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

/-- The signed coefficients are the exact `s = 1` specialization of the paper's Laurent codes. -/
theorem at1_lpCode (k : ℕ) : at1 (lpCode k) = directCoefficient k := by
  rcases k with _ | _ | _ | k
  · exact at1_code0
  · exact at1_code1
  · exact at1_code2
  · simp [lpCode, directCoefficient, at1]

private def directHookData : List (ℤ × List (ℕ × ℕ)) :=
  c2PaperTermList.map fun t => (directCoefficient t.2.2, physicalHooks (fullState t.1 t.2.1))

private theorem directJackValue_eq_data :
    directJackValue = (directHookData.map fun (c, hooks) =>
      (c : RatFunc ℚ) * (hooks.map linHook).prod).sum := by
  simp only [directJackValue, directHookData, fullDiag, List.map_map, Function.comp_def,
    physicalHooks_value, at1_lpCode, Rat.cast_intCast]

private def evalCoeffs : List ℤ → RatFunc ℚ
  | [] => 0
  | c :: cs => c + jackAlpha * evalCoeffs cs

private def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private theorem evalCoeffs_add (a b : List ℤ) :
    evalCoeffs (addCoeffs a b) = evalCoeffs a + evalCoeffs b := by
  induction a generalizing b with
  | nil => simp [addCoeffs, evalCoeffs]
  | cons a as ih =>
    cases b with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons b bs => simp only [addCoeffs, evalCoeffs, ih, Int.cast_add]; ring

private theorem evalCoeffs_scale (c : ℤ) (cs : List ℤ) :
    evalCoeffs (cs.map (c * ·)) = (c : RatFunc ℚ) * evalCoeffs cs := by
  induction cs with
  | nil => simp [evalCoeffs]
  | cons a as ih => simp only [List.map_cons, evalCoeffs, ih, Int.cast_mul]; ring

private def hookCoeffs : List (ℕ × ℕ) → List ℤ
  | [] => [1]
  | (a, b) :: ps =>
    let cs := hookCoeffs ps
    addCoeffs (cs.map ((a : ℤ) * ·)) (0 :: cs.map ((b : ℤ) * ·))

private theorem eval_hookCoeffs (ps : List (ℕ × ℕ)) :
    evalCoeffs (hookCoeffs ps) = (ps.map linHook).prod := by
  induction ps with
  | nil => simp [hookCoeffs, evalCoeffs]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    simp only [hookCoeffs, evalCoeffs_add, evalCoeffs_scale, evalCoeffs, Int.cast_zero,
      Int.cast_natCast, ih, List.map_cons, List.prod_cons, linHook]
    ring

private def sumCoeffs : List (ℤ × List (ℕ × ℕ)) → List ℤ
  | [] => []
  | (c, ps) :: rows => addCoeffs ((hookCoeffs ps).map (c * ·)) (sumCoeffs rows)

private theorem eval_sumCoeffs (rows : List (ℤ × List (ℕ × ℕ))) :
    evalCoeffs (sumCoeffs rows) = (rows.map fun (c, ps) =>
      (c : RatFunc ℚ) * (ps.map linHook).prod).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨c, ps⟩
    simp only [sumCoeffs, evalCoeffs_add, evalCoeffs_scale, eval_hookCoeffs, ih,
      List.map_cons, List.sum_cons]

set_option maxHeartbeats 600000 in
private theorem directJackValue_eq :
    directJackValue = 6 * (1 + 2 * jackAlpha) * (2 + jackAlpha) * jackAlpha ^ 4 *
      (2 * jackAlpha ^ 2 + 11 * jackAlpha + 2) := by
  rw [directJackValue_eq_data, ← eval_sumCoeffs]
  rw [show sumCoeffs directHookData = [0, 0, 0, 0, 24, 192, 378, 192, 24, 0, 0, 0, 0] by decide]
  norm_num [evalCoeffs]
  ring

/-- At the base triple the direct 27-diagram Jack sum is the integral-form Jack pairing.
The proof uses double Pieri and does not assume the chamber expansion. -/
theorem jackPair_eq_directJackValue {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) :
    jackPair jackAlpha P (stair 2) (stair 2) (stair 3) = directJackValue := by
  calc
    _ = jackC jackAlpha mu * jackC jackAlpha mu * jackCU jackAlpha lam *
          Hook21.gP 1 mu lam := by
      simpa only [← mu_eq_hook] using Hook21.jackPair_hook21 hP mu lam 1
    _ = _ := pieri_eq_direct.trans directJackValue_eq.symm

/-! ## Mickler's 26-term Petersen sum -/

open UnionCorr.FrameSums.C2 (hsThetaList)

/-- Flip sets and coefficients of `eq:721sum`, in the box order
`a1, a2, a3, b1, b2, b3~, c2, c3, c4, c5` of `hsPaperBoxNames`. -/
def petersenTerms : List (List ℕ × ℤ) :=
  [([], 7)] ++ (List.range 10).map (fun b => ([b], -2)) ++
    hsThetaList.map (fun e => ([e.1, e.2], 1))

/-- The ten effective box indices and states of reference diagram `eq:Xdef`. The same index
is used for `b3`, `c1` and `c6`, with opposite reference state at `c6` (`eq:tildeb3def`).
The cells in each partition are listed in English row order. -/
def petersenBoxStates : Fin 3 → List (ℕ × HookState) :=
  ![[(1, .U), (2, .U), (0, .U)], [(4, .U), (5, .U), (3, .U)],
    [(8, .U), (9, .U), (5, .L), (6, .U), (7, .L), (5, .U)]]

private def rootCells : Fin 3 → List (ℕ × ℕ) :=
  ![[(0, 0), (0, 1), (1, 0)], [(0, 0), (0, 1), (1, 0)],
    [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)]]

/-- The paper's physical hook state after flipping the specified effective boxes. -/
def petersenState (F : List ℕ) (k : Fin 3) (c : ℕ × ℕ) : HookState :=
  let (b, s) := ((rootCells k).zip (petersenBoxStates k)).lookup c |>.getD (10, .U)
  if b ∈ F then s.flip else s

/-- The 26 physical diagrams of the paper are distinct. -/
theorem petersenDiagrams_nodup :
    (petersenTerms.map fun t => diagOf (petersenState t.1)).Nodup := by
  decide

/-- Mickler's 26-term sum, evaluated in the integral pairing convention. -/
def petersenJackValue : RatFunc ℚ :=
  (petersenTerms.map fun t =>
    (t.2 : RatFunc ℚ) * value (jackHook jackAlpha) (diagOf (petersenState t.1))).sum

/-- At the base triple the Petersen and direct sums have the same hook evaluation. -/
theorem petersenJackValue_eq_direct :
    petersenJackValue = directJackValue := by
  simp only [petersenJackValue, physicalHooks_value]
  rw [directJackValue_eq_data]
  let rows := petersenTerms.map fun t => (t.2, physicalHooks (petersenState t.1))
  change (rows.map fun (c, hs) => (c : RatFunc ℚ) * (hs.map linHook).prod).sum = _
  rw [← eval_sumCoeffs, ← eval_sumCoeffs, show sumCoeffs rows = sumCoeffs directHookData by decide]

/-- The exact 26-term Petersen sum of Mickler's paper computes the Jack pairing at the root. -/
theorem jackPair_eq_petersenJackValue {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) :
    jackPair jackAlpha P (stair 2) (stair 2) (stair 3) = petersenJackValue :=
  (jackPair_eq_directJackValue hP).trans petersenJackValue_eq_direct.symm

/-! ## Macdonald evaluations at the base triple -/

private def H {F : Type*} [Field F] (q t : F) (a l : ℕ) : F := 1 - q ^ a * t ^ l

private def B (a l : ℕ) : QQt := H macQ macT a (l + 1) / H macQ macT (a + 1) l

private theorem H_ne_zero (a l : ℕ) (h : a ≠ 0 ∨ l ≠ 0) : H macQ macT a l ≠ 0 := by
  rw [H, sub_ne_zero]
  symm
  simpa [zpow_natCast, zpow_neg] using
    UnionCorr.macQ_zpow_mul_ne_one a (-(l : ℤ)) (by simpa using h)

private theorem vPieri_cells {a b : YoungDiagram} {r : ℕ} (hv : b ∈ vStrips a r)
    (l : List (ℕ × ℕ)) (hl : l.Nodup) (hc : colNotRow a b = l.toFinset) :
    vPieriCoeff a b = (l.map fun c => macBox b c / macBox a c).prod := by
  have h := (SchurFacts.mem_vStrips_iff a b r).mp hv
  rw [Hook21Mac.macdonald1995_vi_eq_6_23_psi_prime_cell_form h.2.1 h.2.2, Hook21Mac.psiBox,
    hc, List.prod_toFinset _ hl]

private theorem macBox_eq (a : YoungDiagram) (c : ℕ × ℕ) (p : ℕ × ℕ) (hc : c ∈ a.cells)
    (ha : (a.row c.1).card - c.2 - 1 = p.1) (hl : (a.col c.2).card - c.1 - 1 = p.2) :
    macBox a c = B p.1 p.2 := by
  rw [macBox, if_pos hc, macB, hook_arm, hook_leg, ha, hl, B, H, H]
  norm_cast

private theorem gPM_eq_three_terms :
    Hook21Mac.gPM 1 mu lam =
      B 1 2 / B 1 1 * (B 0 1 / B 0 0) +
      (B 0 1 / B 0 0 * (B 1 1 / B 1 0) +
        B 2 2 / B 2 1 * (B 1 1 / B 1 0)) -
      H macQ macT 1 0 * H macQ macT 0 3 / (H macQ macT 0 1 * H macQ macT 1 2) := by
  have hρ (ρ : YoungDiagram) (hr : ρ ∈ ({rho0, rho1, rho2} : Finset YoungDiagram)) :
      ρ ∈ vStrips mu 2 ∧ lam ∈ vStrips ρ 1 := by
    rw [← intermediate, Finset.mem_filter] at hr
    exact hr
  have he (a b : YoungDiagram) (r : ℕ) (hv : b ∈ vStrips a r)
      (l : List (ℕ × ℕ)) (hl : l.Nodup)
      (hc : b.cells.filter (fun s => ((b.cells \ a.cells).filter (·.2 = s.2)).Nonempty ∧
        ¬ ((b.cells \ a.cells).filter (·.1 = s.1)).Nonempty) = l.toFinset) :=
    vPieri_cells hv l hl ((colNotRow_list a b).trans hc)
  unfold Hook21Mac.gPM
  rw [if_pos vstrip_lam_mu, ← Finset.sum_filter, intermediate,
    Finset.sum_insert (by simp [rho01, rho02]), Finset.sum_pair rho12,
    he _ _ _ (hρ rho0 (by simp)).1 [(0, 0), (0, 1)] (by decide) (by decide),
    he _ _ _ (hρ rho0 (by simp)).2 [] (by decide) (by decide),
    he _ _ _ (hρ rho1 (by simp)).1 [(1, 0)] (by decide) (by decide),
    he _ _ _ (hρ rho1 (by simp)).2 [(0, 1)] (by decide) (by decide),
    he _ _ _ (hρ rho2 (by simp)).1 [] (by decide) (by decide),
    he _ _ _ (hρ rho2 (by simp)).2 [(0, 0), (1, 0)] (by decide) (by decide),
    he _ _ _ vstrip_lam_mu [] (by decide) (by decide), Hook21Mac.cKM_eq]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, one_mul, mul_one,
    macBox_eq rho0 (0, 0) (1, 2) (by decide) rfl rfl,
    macBox_eq rho0 (0, 1) (0, 1) (by decide) rfl rfl,
    macBox_eq mu (0, 0) (1, 1) (by decide) rfl rfl,
    macBox_eq mu (0, 1) (0, 0) (by decide) rfl rfl,
    macBox_eq rho1 (1, 0) (0, 1) (by decide) rfl rfl,
    macBox_eq mu (1, 0) (0, 0) (by decide) rfl rfl,
    macBox_eq lam (0, 1) (1, 1) (by decide) rfl rfl,
    macBox_eq rho1 (0, 1) (1, 0) (by decide) rfl rfl,
    macBox_eq lam (0, 0) (2, 2) (by decide) rfl rfl,
    macBox_eq rho2 (0, 0) (2, 1) (by decide) rfl rfl,
    macBox_eq lam (1, 0) (1, 1) (by decide) rfl rfl,
    macBox_eq rho2 (1, 0) (1, 0) (by decide) rfl rfl]
  simp [H]

/-- The compact polynomial in the base pairing after removing the common hook factors.
An entry `(a,l,c)` is the coefficient `c` of `q^a t^l`. -/
private def baseNumerator : List (ℕ × ℕ × ℤ) :=
  [(5,5,2), (5,4,1), (5,3,-1), (4,5,1), (4,4,4), (4,3,-1), (4,2,-3), (4,1,-1),
    (3,5,-1), (3,4,-1), (3,3,4), (3,2,-1), (3,1,-3),
    (2,4,-3), (2,3,-1), (2,2,4), (2,1,-1), (2,0,-1),
    (1,4,-1), (1,3,-3), (1,2,-1), (1,1,4), (1,0,1), (0,2,-1), (0,1,1), (0,0,2)]

private def baseValue {F : Type*} [Field F] (q t : F) : F :=
  H q t 1 0 ^ 4 * H q t 0 1 ^ 4 * H q t 1 2 * H q t 2 1 *
    (baseNumerator.map fun (a, l, c) => (c : F) * q ^ a * t ^ l).sum

private theorem hook_eq_H {F : Type*} [Field F] (q t : F)
    (a : YoungDiagram) (c : ℕ × ℕ) (st : HookState) :
    macHook q t st a c = H q t (hookPair a c st).2 (hookPair a c st).1 := by
  cases st <;> simp [macHook, macUpper, macLower, hook_arm, hook_leg, hookPair, H]

set_option maxHeartbeats 1800000 in
private theorem macPair_eq_baseValue {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) :
    macPair macQ macT P mu mu lam = baseValue macQ macT := by
  rw [show macPair macQ macT P mu mu lam = _ from by
    simpa only [← mu_eq_hook] using Hook21Mac.macPair_hook21 hP mu lam 1, gPM_eq_three_terms]
  simp only [macC, Hook21Mac.macCU, mu_prod, lam_prod,
    ← show ∀ a c, macHook macQ macT .L a c = macLower macQ macT a c from fun _ _ => rfl,
    ← show ∀ a c, macHook macQ macT .U a c = macUpper macQ macT a c from fun _ _ => rfl, hook_eq_H]
  change (H macQ macT 1 2 * (H macQ macT 0 1 * H macQ macT 0 1)) *
    (H macQ macT 1 2 * (H macQ macT 0 1 * H macQ macT 0 1)) *
    (H macQ macT 3 2 * (H macQ macT 2 1 *
      (H macQ macT 1 0 * (H macQ macT 2 1 * (H macQ macT 1 0 * H macQ macT 1 0))))) * _ = _
  have hn (a l : ℕ) (h : a ≠ 0 ∨ l ≠ 0) : H macQ macT a l ≠ 0 := H_ne_zero a l h
  simp only [B, baseValue, baseNumerator, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  field_simp [hn 0 1 (by decide), hn 0 2 (by decide), hn 1 0 (by decide),
    hn 1 1 (by decide), hn 1 2 (by decide), hn 2 0 (by decide), hn 2 1 (by decide),
    hn 2 2 (by decide), hn 2 3 (by decide), hn 3 1 (by decide), hn 3 2 (by decide)]
  simp only [H]
  ring

private def lpEvalAdd {F : Type*} [Field F] (ι : QQt →+* F) (s : F) : SLaurent →+ F where
  toFun f := lpEval ι f s
  map_zero' := by simp [lpEval]
  map_add' f g := by
    unfold lpEval
    apply Finsupp.sum_add_index'
    · simp
    · simp [Rat.cast_add, add_mul]

private theorem eval_laurent_single {F : Type*} [Field F] (ι : QQt →+* F) (s : F) (k : ℤ) (c : ℚ) :
    lpEvalAdd ι s (Finsupp.single k c) = ι (c : QQt) * s ^ k := by
  change lpEval ι (Finsupp.single k c) s = _
  rw [lpEval, Finsupp.sum_single_index (by simp)]

private def termCoeff (extra : ℚ) (k : ℕ) : SLaurent :=
  if k = 0 then lpPaper0 + Finsupp.single 0 extra else lpCode k

private theorem termCoeff_zero_extra (k : ℕ) : termCoeff 0 k = lpCode k := by
  cases k <;> simp [termCoeff, lpCode]

private def petersenDiagrams : List (DiagC2 × ℕ) :=
  petersenTerms.map fun t => (diagOf (petersenState t.1), if t.2 = 7 then 0 else if t.2 = -2 then 1 else 2)

/-- Macdonald coefficients on exactly the 26 physical diagrams of Mickler's Jack formula.
The base has coefficient `s² + 5 + s⁻²`, the single flips `-(s + s⁻¹)` and the double flips `1`. -/
def phiPetersen (D : DiagC2) : SLaurent :=
  (petersenDiagrams.map fun t => if D = t.1 then termCoeff 1 t.2 else 0).sum

private theorem integralInv_list (xs : List SLaurent)
    (h : ∀ f ∈ xs, IsInvInvariant f ∧ HasIntCoeffs f) :
    IsInvInvariant xs.sum ∧ HasIntCoeffs xs.sum := by
  induction xs with
  | nil => exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
  | cons f xs ih =>
    have hf := h f List.mem_cons_self
    have hs := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    simp only [List.sum_cons]
    constructor
    · intro k
      simp only [Finsupp.add_apply, hf.1 k, hs.1 k]
    · intro k
      obtain ⟨a, ha⟩ := hf.2 k
      obtain ⟨b, hb⟩ := hs.2 k
      exact ⟨a + b, by simp [Finsupp.add_apply, ha, hb]⟩

private theorem integralInv_termCoeff (extra : ℤ) (k : ℕ) :
    IsInvInvariant (termCoeff extra k) ∧ HasIntCoeffs (termCoeff extra k) := by
  constructor
  · intro j
    rcases k with _ | _ | _ | k <;> by_cases hj : j = 0 <;>
      simp [termCoeff, lpCode, lpPaper0, lpMinusTwo, lpOne,
        Finsupp.single_apply, neg_eq_iff_eq_neg, add_comm, add_left_comm, hj, Ne.symm]
  · intro j
    have hadd {f g : SLaurent} (hf : HasIntCoeffs f) (hg : HasIntCoeffs g) :
        HasIntCoeffs (f + g) := by
      intro i
      obtain ⟨a, ha⟩ := hf i
      obtain ⟨b, hb⟩ := hg i
      exact ⟨a + b, by simp [Finsupp.add_apply, ha, hb]⟩
    have hsingle (i a : ℤ) : HasIntCoeffs (Finsupp.single i (a : ℚ)) := by
      intro k
      by_cases hk : i = k
      · exact ⟨a, by simp [hk]⟩
      · exact ⟨0, by simp [hk]⟩
    rcases k with _ | _ | _ | k
    · rw [termCoeff, if_pos rfl, lpPaper0]
      simpa only [Int.cast_one, Int.cast_ofNat] using
        hadd (hadd (hadd (hsingle 2 1) (hsingle 0 4)) (hsingle (-2) 1)) (hsingle 0 extra) j
    · obtain ⟨z, hz⟩ := hadd (hsingle 1 1) (hsingle (-1) 1) j
      exact ⟨-z, by simpa [termCoeff, lpCode, lpMinusTwo] using congrArg Neg.neg hz⟩
    · simpa [termCoeff, lpCode, lpOne] using hsingle 0 1 j
    · exact ⟨0, by simp [termCoeff, lpCode]⟩

private theorem integralInv_rows (extra : ℤ) (xs : List (DiagC2 × ℕ)) (D : DiagC2) :
    let f := (xs.map fun t => if D = t.1 then termCoeff extra t.2 else 0).sum
    IsInvInvariant f ∧ HasIntCoeffs f := by
  apply integralInv_list
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
  split_ifs
  · exact integralInv_termCoeff extra t.2
  · exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩

/-- The Petersen coefficients are integral and inversion-symmetric. -/
theorem phiPetersen_integralInv (D : DiagC2) :
    IsInvInvariant (phiPetersen D) ∧ HasIntCoeffs (phiPetersen D) :=
  integralInv_rows 1 petersenDiagrams D

/-- The coefficients of the 27-term sum are integral and inversion-symmetric. -/
theorem phiPaper_integralInv (D : DiagC2) :
    IsInvInvariant (phiPaper D) ∧ HasIntCoeffs (phiPaper D) := by
  simpa only [phiPaper, List.map_map, Function.comp_def, Int.cast_zero, termCoeff_zero_extra] using
    integralInv_rows 0 (c2PaperTermList.map fun t => (fullDiag t.1 t.2.1, t.2.2)) D

private theorem macStanleyValue_list {F : Type*} [Field F] (ι : QQt →+* F) (s : F)
    (xs : List (DiagC2 × ℕ)) (c : ℕ → SLaurent) :
    macStanleyValue ι s (fun D => (xs.map fun t => if D = t.1 then c t.2 else 0).sum) =
      (xs.map fun t => lpEval ι (c t.2) s * s ^ (-(weight t.1)) *
        value (macHook (ι macQ) (ι macT)) t.1).sum := by
  induction xs with
  | nil => simp [macStanleyValue, lpEval]
  | cons x xs ih =>
    simp only [macStanleyValue, List.map_cons, List.sum_cons] at ih ⊢
    change (∑ D, lpEvalAdd ι s (_ + _) * _ * _) = _
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [apply_ite (lpEvalAdd ι s), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rfl

private theorem macHooks_value {F : Type*} [Field F] (q t : F)
    (f : Fin 3 → ℕ × ℕ → HookState) :
    value (macHook q t) (diagOf f) =
      ((physicalHooks f).map fun p => H q t p.2 p.1).prod := by
  unfold diagOf value
  dsimp only
  rw [Finset.prod_coe_sort mu.cells (fun c => macHook q t (f 0 c) mu c),
    Finset.prod_coe_sort mu.cells (fun c => macHook q t (f 1 c) mu c),
    Finset.prod_coe_sort lam.cells (fun c => macHook q t (f 2 c).flip lam c)]
  simp only [mu_prod, lam_prod, hook_eq_H, physicalHooks, List.map_append, List.map_cons,
    List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

-- Sparse integer polynomials certify the identities after multiplying by s^8.
private abbrev PolyTerms := List (ℕ × ℕ × ℤ)

private def evalTerms {F : Type*} [Field F] (q s : F) (a : PolyTerms) : F :=
  (a.map fun (i, j, c) => (c : F) * q ^ i * s ^ j).sum

private def insertTerm (i j : ℕ) (c : ℤ) : PolyTerms → PolyTerms
  | [] => if c = 0 then [] else [(i, j, c)]
  | (a, b, d) :: ts =>
    if (i, j) = (a, b) then
      if c + d = 0 then ts else (a, b, c + d) :: ts
    else if i < a || (i == a && j < b) then
      if c = 0 then (a, b, d) :: ts else (i, j, c) :: (a, b, d) :: ts
    else (a, b, d) :: insertTerm i j c ts

private theorem eval_insertTerm {F : Type*} [Field F] (q s : F) (i j : ℕ) (c : ℤ) (a : PolyTerms) :
    evalTerms q s (insertTerm i j c a) = (c : F) * q ^ i * s ^ j + evalTerms q s a := by
  induction a with
  | nil => by_cases hc : c = 0 <;> simp [insertTerm, evalTerms, hc]
  | cons x a ih =>
    obtain ⟨u, v, d⟩ := x
    unfold insertTerm
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      split
      · rename_i h
        have h' : (c : F) + (d : F) = 0 := by rw [← Int.cast_add, h, Int.cast_zero]
        simp only [evalTerms, List.map_cons, List.sum_cons]
        linear_combination -q ^ i * s ^ j * h'
      · simp only [evalTerms, List.map_cons, List.sum_cons, Int.cast_add]
        ring
    · split
      · by_cases hc : c = 0 <;> simp [evalTerms, hc]
      · simp only [evalTerms, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        ring

private def addTerms : PolyTerms → PolyTerms → PolyTerms
  | [], b => b
  | (i, j, c) :: a, b => insertTerm i j c (addTerms a b)

private theorem eval_addTerms {F : Type*} [Field F] (q s : F) (a b : PolyTerms) :
    evalTerms q s (addTerms a b) = evalTerms q s a + evalTerms q s b := by
  induction a with
  | nil => simp [addTerms, evalTerms]
  | cons t a ih =>
    obtain ⟨i,j,c⟩ := t
    change evalTerms q s (insertTerm i j c (addTerms a b)) = _
    rw [eval_insertTerm, ih, ← add_assoc]
    rfl

private def mergeTerms : PolyTerms → PolyTerms → PolyTerms
  | [], bs => bs
  | (i,j,c) :: as, bs =>
    let rec go : PolyTerms → PolyTerms
      | [] => (i,j,c) :: as
      | (u,v,d) :: bs =>
        if (i,j) = (u,v) then
          if c + d = 0 then mergeTerms as bs else (i,j,c+d) :: mergeTerms as bs
        else if i < u || (i == u && j < v) then
          (i,j,c) :: mergeTerms as ((u,v,d) :: bs)
        else (u,v,d) :: go bs
    go bs

private theorem eval_mergeTerms {F : Type*} [Field F] (q s : F) (a b : PolyTerms) :
    evalTerms q s (mergeTerms a b) = evalTerms q s a + evalTerms q s b := by
  induction a generalizing b with
  | nil => simp [mergeTerms, evalTerms]
  | cons t as ih =>
    obtain ⟨i,j,c⟩ := t
    induction b with
    | nil => simp [mergeTerms, mergeTerms.go, evalTerms]
    | cons t bs ih' =>
      obtain ⟨u,v,d⟩ := t
      rw [mergeTerms, mergeTerms.go]
      split
      · rename_i he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        split
        · rename_i h
          rw [ih]
          have h' : (c : F) + (d : F) = 0 := by rw [← Int.cast_add, h, Int.cast_zero]
          simp only [evalTerms, List.map_cons, List.sum_cons]
          linear_combination -q ^ i * s ^ j * h'
        · simp only [evalTerms, List.map_cons, List.sum_cons, Int.cast_add]
          change ((c : F) + d) * q ^ i * s ^ j + evalTerms q s (mergeTerms as bs) = _
          rw [ih]
          simp only [evalTerms]
          ring
      · split
        · change (c : F) * q ^ i * s ^ j + evalTerms q s (mergeTerms as ((u,v,d) :: bs)) = _
          rw [ih]
          simp only [evalTerms, List.map_cons, List.sum_cons, add_assoc]
        · change (d : F) * q ^ u * s ^ v + evalTerms q s (mergeTerms.go i j c as bs) = _
          rw [← mergeTerms.eq_2]
          rw [ih']
          simp only [evalTerms, List.map_cons, List.sum_cons]
          ring

private def shiftTerms (i j : ℕ) (a : PolyTerms) : PolyTerms :=
  a.map fun (u, v, c) => (i + u, j + v, -c)

private theorem eval_shiftTerms {F : Type*} [Field F] (q s : F) (i j : ℕ) (a : PolyTerms) :
    evalTerms q s (shiftTerms i j a) = -(q ^ i * s ^ j) * evalTerms q s a := by
  induction a with
  | nil => simp [shiftTerms, evalTerms]
  | cons t a ih =>
    obtain ⟨u,v,c⟩ := t
    simp only [shiftTerms, List.map_cons, evalTerms, List.sum_cons, pow_add, Int.cast_neg] at ih ⊢
    rw [ih]
    ring

private def mulHooks : List (ℕ × ℕ) → PolyTerms → PolyTerms
  | [], a => a
  | (l, i) :: hs, a =>
    let b := mulHooks hs a
    mergeTerms (shiftTerms (i + l) (2 * l) b) b

private theorem eval_mulHooks {F : Type*} [Field F] (q s : F) (hs : List (ℕ × ℕ)) (a : PolyTerms) :
    evalTerms q s (mulHooks hs a) =
      ((hs.map fun (l,i) => H q (s ^ 2 * q) i l).prod) * evalTerms q s a := by
  induction hs with
  | nil => simp [mulHooks]
  | cons t hs ih =>
    obtain ⟨l,i⟩ := t
    simp only [mulHooks, eval_mergeTerms, eval_shiftTerms, ih, List.map_cons, List.prod_cons,
      H, mul_pow, ← pow_mul, pow_add]
    ring

private def initialTerms (extra : ℤ) (code : ℕ) (w : ℤ) : PolyTerms :=
  let n := (8 - w).toNat
  match code with
  | 0 => [(0, n - 2, 1), (0, n, 4 + extra), (0, n + 2, 1)]
  | 1 => [(0, n - 1, -1), (0, n + 1, -1)]
  | 2 => [(0, n, 1)]
  | _ => []

private def hookTable (rows : List ((Fin 3 → ℕ × ℕ → HookState) × ℕ)) :
    List ((List (ℕ × ℕ)) × ℕ × ℤ) :=
  rows.map fun (f, c) => (physicalHooks f, c, weight (diagOf f))

private def directRows := c2PaperTermList.map fun t => (fullState t.1 t.2.1, t.2.2)
private def petersenRows := petersenTerms.map fun t =>
  (petersenState t.1, if t.2 = 7 then 0 else if t.2 = -2 then 1 else 2)

private def sumRows (extra : ℤ) : List (List (ℕ × ℕ) × ℕ × ℤ) → PolyTerms
  | [] => []
  | (hs, c, w) :: rows => mergeTerms (mulHooks hs (initialTerms extra c w)) (sumRows extra rows)

private def referenceTerms : PolyTerms := mulHooks
  (List.replicate 4 (0,1) ++ List.replicate 4 (1,0) ++ [(2,1), (1,2)])
  (addTerms (baseNumerator.map fun (i,j,c) => (i+j, 2*j+8, c)) [])

private theorem eval_referenceTerms {F : Type*} [Field F] (q s : F) :
    evalTerms q s referenceTerms = s ^ 8 * baseValue q (s ^ 2 * q) := by
  rw [referenceTerms, eval_mulHooks, eval_addTerms]
  simp only [evalTerms, List.map_nil, List.sum_nil, add_zero]
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, List.prod_append,
    List.prod_replicate, List.prod_cons, List.prod_nil, mul_one, baseValue]
  have e : evalTerms q s (baseNumerator.map fun (i,j,c) => (i+j, 2*j+8, c)) =
      s ^ 8 * (baseNumerator.map fun (i,j,c) => (c : F) * q ^ i * (s ^ 2 * q) ^ j).sum := by
    generalize baseNumerator = l
    induction l with
    | nil => simp [evalTerms]
    | cons t l ih =>
      obtain ⟨i,j,c⟩ := t
      simp only [evalTerms, List.map_cons, List.sum_cons, mul_add, List.map_map,
        Function.comp_def, mul_pow, pow_add, pow_mul] at ih ⊢
      rw [ih]
      ring
  change _ * evalTerms q s (baseNumerator.map fun (i,j,c) => (i+j, 2*j+8, c)) = _
  rw [e]
  ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 3000000 in
private theorem direct_certificate :
    sumRows 0 (hookTable directRows) = referenceTerms := by cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
set_option cbv.maxSteps 3000000 in
private theorem petersen_certificate :
    sumRows 1 (hookTable petersenRows) = referenceTerms := by cbv

private theorem eval_initialTerms {F : Type*} [Field F] (ι : QQt →+* F) (q s : F)
    (hs : s ≠ 0) (extra : ℤ) (code : ℕ) (w : ℤ) (hw : w ≤ 6) :
    evalTerms q s (initialTerms extra code w) =
      s ^ 8 * (lpEval ι (termCoeff extra code) s * s ^ (-w)) := by
  let n := (8 - w).toNat
  have hn : (n : ℤ) = 8 - w := Int.toNat_of_nonneg (by omega)
  have hs₀ : s ^ n = s ^ (8 : ℕ) * s ^ (-w) := by
    rw [← zpow_natCast, ← zpow_natCast (n := 8), ← zpow_add₀ hs, hn, sub_eq_add_neg]
    rfl
  have hs_sub (k : ℕ) (hk : k ≤ n) : s ^ (n - k) = s ^ (8 : ℕ) * s ^ (-w) * s ^ (-(k : ℤ)) := by
    rw [← zpow_natCast, Int.natCast_sub hk, sub_eq_add_neg, zpow_add₀ hs, zpow_natCast, hs₀]
  change evalTerms q s (initialTerms extra code w) = s ^ 8 * (lpEvalAdd ι s _ * s ^ (-w))
  rcases code with _ | _ | _ | code
  · rw [termCoeff, if_pos rfl]
    simp only [initialTerms, lpPaper0, map_add, eval_laurent_single, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_intCast, map_one, map_ofNat, map_intCast, zpow_ofNat, evalTerms,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one, one_mul, Int.cast_one,
      Int.cast_add, Int.cast_ofNat]
    change s ^ (n - 2) + (((4 : F) + extra) * s ^ n + (s ^ (n + 2) + 0)) = _
    have hm : s ^ (n - 2) = s ^ (8 : ℕ) * s ^ (-w) * s ^ (-2 : ℤ) := hs_sub 2 (by omega)
    rw [pow_add, hm, hs₀]
    ring
  · simp only [initialTerms, termCoeff, Nat.reduceEqDiff, if_false, lpCode, lpMinusTwo, map_neg,
      map_add, eval_laurent_single, Rat.cast_one, map_one, zpow_one, evalTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, pow_zero, mul_one]
    change ((-1 : ℤ) : F) * s ^ (n - 1) + (((-1 : ℤ) : F) * s ^ (n + 1) + 0) = _
    rw [show ((-1 : ℤ) : F) = -1 by norm_num]
    have hm : s ^ (n - 1) = s ^ (8 : ℕ) * s ^ (-w) * s ^ (-1 : ℤ) := hs_sub 1 (by omega)
    rw [pow_add, hm, hs₀]
    ring
  · simp only [initialTerms, termCoeff, Nat.reduceEqDiff, if_false, lpCode, lpOne,
      eval_laurent_single, Rat.cast_one, map_one, zpow_zero, evalTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, pow_zero, Int.cast_one, one_mul, add_zero]
    exact hs₀
  · simp [initialTerms, evalTerms, termCoeff, lpCode]

private theorem eval_sumRows {F : Type*} [Field F] (ι : QQt →+* F) (s : F) (hs : s ≠ 0)
    (ht : IsSqrtTonq ι s) (extra : ℤ) (rows : List ((Fin 3 → ℕ × ℕ → HookState) × ℕ))
    (hw : ∀ r ∈ rows, weight (diagOf r.1) ≤ 6) :
    evalTerms (ι macQ) s (sumRows extra (hookTable rows)) =
      s ^ 8 * ((rows.map fun (f,c) => lpEval ι (termCoeff extra c) s *
        s ^ (-(weight (diagOf f))) * value (macHook (ι macQ) (ι macT)) (diagOf f)).sum) := by
  induction rows with
  | nil => simp [sumRows, hookTable, evalTerms]
  | cons r rows ih =>
    obtain ⟨f,c⟩ := r
    simp only [hookTable, List.map_cons, sumRows, eval_mergeTerms, eval_mulHooks]
    rw [eval_initialTerms ι _ _ hs _ _ _ (hw _ List.mem_cons_self)]
    change _ + evalTerms (ι macQ) s (sumRows extra (hookTable rows)) = _
    rw [ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))]
    rw [show s ^ 2 * ι macQ = ι macT from ht, ← macHooks_value]
    simp only [List.sum_cons]
    ring

private theorem baseValue_map {F : Type*} [Field F] (ι : QQt →+* F) :
    ι (baseValue macQ macT) = baseValue (ι macQ) (ι macT) := by
  simp only [baseValue, H, map_sub, map_one, map_mul, map_pow,
    Function.comp_def, ← List.sum_map_hom, map_intCast]

private theorem of_row_certificate {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (extra : ℤ) (rows : List ((Fin 3 → ℕ × ℕ → HookState) × ℕ))
    (hw : ∀ r ∈ rows, weight (diagOf r.1) ≤ 6)
    (hc : sumRows extra (hookTable rows) = referenceTerms) :
    MacRepresents P (fun D => (rows.map fun (f,c) =>
      if D = diagOf f then termCoeff extra c else 0).sum) := by
  intro F _ ι s ht
  have hs : s ≠ 0 := by
    intro hz
    exact ((map_ne_zero ι).mpr macT_ne_zero) (by simpa [hz] using ht.symm)
  have hv := congrArg (evalTerms (ι macQ) s) hc
  rw [eval_sumRows ι s hs ht extra rows hw, eval_referenceTerms] at hv
  have ht' : s ^ 2 * ι macQ = ι macT := ht
  rw [ht'] at hv
  rw [macPair_eq_baseValue hP, baseValue_map]
  have hlist := macStanleyValue_list ι s (rows.map fun (f,c) => (diagOf f,c)) (termCoeff extra)
  simp only [List.map_map, Function.comp_def] at hlist
  rw [hlist]
  exact mul_left_cancel₀ (pow_ne_zero 8 hs) hv

/-- The 27-term sum `phiPaper` of `wall_factorization_2.tex`, Example `ex:C2`, evaluates to
the integral Macdonald pairing at `((2,1), (2,1); (3,2,1))` in the sense of `MacRepresents`.
The proof uses double Pieri and a polynomial identity after `t = s² q`, without
assuming `OneEdgeExpansion`. -/
theorem c2PaperSum_holds : C2PaperSum := by
  intro P hP
  have h := of_row_certificate hP 0 directRows (by
    intro r hr
    exact (List.all_eq_true.mp (show directRows.all
      (fun r => decide (weight (diagOf r.1) ≤ 6)) = true by decide) r hr |> of_decide_eq_true))
    direct_certificate
  convert h using 1
  funext D
  simp only [directRows, List.map_map, Function.comp_def, fullDiag, Int.cast_zero,
    termCoeff_zero_extra, phiPaper]
  rfl

/-- The Laurent coefficients `phiPetersen` on Mickler's 26 Petersen diagrams give the
integral Macdonald pairing at `((2,1), (2,1); (3,2,1))`, with the diagram-weight factor
of `MacRepresents`. No realization as an initial-ideal expansion is assumed. -/
theorem phiPetersen_represents {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P) :
    MacRepresents P phiPetersen := by
  have h := of_row_certificate hP 1 petersenRows (by
    intro r hr
    exact (List.all_eq_true.mp (show petersenRows.all
      (fun r => decide (weight (diagOf r.1) ≤ 6)) = true by decide) r hr |> of_decide_eq_true))
    petersen_certificate
  convert h using 1
  funext D
  simp only [petersenRows, List.map_map, Function.comp_def, phiPetersen, petersenDiagrams,
    Int.cast_one]

end

end MacStanleySums.C2
