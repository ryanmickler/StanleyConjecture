import StanleyConj.HookRibbonNodalMaps

/-!
# Equivariant comparison with the hook matrix model

Codex, *The union germ and both limit dimensions for an arbitrary hook*,
`bdd_hook_germ.md` at `52e4bc7`, §§2–3, (8)–(9). Each characteristic
coefficient used in recovering the chart is a sum of principal minors of
one size. The basis characters cancel within each minor, leaving a
positive multiple of a plane weight. This proves both the grading and the
vanishing of these coefficients at the skew point. The two polynomial maps
then identify the tangent cones equivariantly in all ranks.
-/

noncomputable section

namespace SymFun.HookRibbon.Nodal

open UnionCorr UnionCorr.WGA UnionCorr.Window MvPolynomial

local notation "dx" => dirWt Dir.x
local notation "dy" => dirWt Dir.y

variable {σ κ : Type} [Fintype κ] [DecidableEq κ]
  {w : σ → TBasis →₀ ℤ} {v : κ → TBasis →₀ ℤ} {u : TBasis →₀ ℤ}

/-- For an endomorphism of weight `u`, the determinant has weight
the dimension times `u`. The basis weights cancel. -/
theorem det_weight {M : Family σ κ} (hm : GrMat w v v u M) :
    IsWeightedHomogeneous w M.det (Fintype.card κ • u) := by
  apply isWeightedHomogeneous_of_eq
    (isWeightedHomogeneous_det (r := v) (c := fun i => u + v i) hm)
  rw [Finset.sum_add_distrib, add_sub_cancel_right, Finset.sum_const, Finset.card_univ]

/-- A characteristic coefficient at distance `k` from the leading
term has weight `k • u`, by the principal minor formula. -/
theorem charpoly_weight {M : Family σ κ} (hm : GrMat w v v u M)
    (k : ℕ) (hk : k ≤ Fintype.card κ) :
    IsWeightedHomogeneous w (M.charpoly.coeff (Fintype.card κ - k)) (k • u) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors M k hk]
  have hs : IsWeightedHomogeneous w ((-1 : Pol σ)^k) 0 := by
    simpa using isWeightedHomogeneous_C w ((-1 : ℂ)^k)
  refine isWeightedHomogeneous_of_eq (hs.mul (n := k • u) ?_) (zero_add _)
  apply IsWeightedHomogeneous.sum
  intro s hs
  have hc : Fintype.card s = k :=
    (Fintype.card_coe s).trans (Finset.mem_powersetCard.mp hs).2
  exact isWeightedHomogeneous_of_eq
    (det_weight (hm.submatrix (Subtype.val : s → κ) (Subtype.val : s → κ))) (by rw [hc])

/-- The high coefficients transform as the corresponding lower
coefficients of the monic polynomial in (6). -/
theorem top_weight {M : Family σ κ} (hm : GrMat w v v u M)
    {i j : ℕ} (hc : Fintype.card κ = i+j+1) (k : Fin i) :
    IsWeightedHomogeneous w (topCoeffs i j M k) (i • u - k.val • u) := by
  have h := charpoly_weight hm (i-k.val) (by omega)
  rw [show Fintype.card κ - (i-k.val) = j+k.val+1 by omega] at h
  exact isWeightedHomogeneous_of_eq h (by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel k.isLt.le])

/-- A polynomial of nonzero character has no constant term. -/
theorem constant_zero_of_weight {f : Pol σ} (hf : IsWeightedHomogeneous w f u)
    (hu : u ≠ 0) : constantCoeff f = 0 := by
  by_contra hn
  have he := hf (d := 0) (by simpa only [constantCoeff_eq] using hn)
  exact hu (he.symm.trans (map_zero _))

variable {a b : ℕ} {ν lam : YoungDiagram} (ι : Skew ν lam ≃ Fin (a+b+1))

/-- Weights on the skew basis in model order. -/
def skewWt (i : Fin (a+b+1)) := cellWt (ι.symm i).val

/-- Translation by a fixed coordinate preserves its character. -/
theorem actual_graded (m : YCoord (a+b+1)) :
    IsWeightedHomogeneous (chartWeights ι) (actual ι m) (skewHom ι (wY a b m)) := by
  apply isWeightedHomogeneous_add (isWeightedHomogeneous_X ℂ (chartWeights ι) (.inl m))
  change IsWeightedHomogeneous _ (C (yPoint ι m)) (skewHom ι (wY a b m))
  by_cases h : yPoint ι m = 0
  · rw [h, map_zero]
    exact isWeightedHomogeneous_zero _ _ _
  rw [yPoint_fixed ι m h]
  exact isWeightedHomogeneous_C _ _

/-- The translated first matrix is graded of horizontal weight. -/
theorem sourceA_graded : GrMat (chartWeights ι) (skewWt ι) (skewWt ι) dx (sourceA ι) := by
  intro i j
  exact isWeightedHomogeneous_of_eq (actual_graded ι (.A i j))
    (matrixHom_weights (skewWt ι) (skewWt ι) i j).1

/-- The translated second matrix is graded of vertical weight. -/
theorem sourceB_graded : GrMat (chartWeights ι) (skewWt ι) (skewWt ι) dy (sourceB ι) := by
  intro i j
  exact isWeightedHomogeneous_of_eq (actual_graded ι (.B i j))
    (matrixHom_weights (skewWt ι) (skewWt ι) j i).2

/-- Both physical matrices have their original plane weights. -/
theorem source_graded (d : Dir) :
    GrMat (chartWeights ι) (skewWt ι) (skewWt ι) (dirWt d) (source ι d) := by
  have hy : GrMat (chartWeights ι) (skewWt ι) (skewWt ι) dy (sourceY ι) := by
    refine (sourceB_graded ι).add (terms_graded (sourceA_graded ι)
      (fun i : Fin a => X (.inr (.inr i))) (fun i => ?_))
    apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ (chartWeights ι) (.inr (.inr i)))
    simp [chartWeights, chartChanges, dirWt, wt2, Finsupp.smul_single, sub_eq_add_neg, add_comm]
  cases d with
  | y => exact hy
  | x =>
    refine (sourceA_graded ι).add (terms_graded hy
      (fun j : Fin b => X (.inr (.inl j))) (fun j => ?_))
    apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ (chartWeights ι) (.inr (.inl j)))
    simp [chartWeights, chartChanges, dirWt, wt2, Finsupp.smul_single, sub_eq_add_neg]

/-- Every recovered coordinate, including the two pivots, has the
character of its corresponding graph variable. -/
theorem toGraph_graded (i : GraphIdx ν lam a b) :
    IsWeightedHomogeneous (chartWeights ι) (toGraph ι i) (graphWt a b ν lam i) := by
  rcases i with ⟨d,i,j⟩|(((i|j)|(u|v))|k)
  · apply isWeightedHomogeneous_sub
    · exact isWeightedHomogeneous_of_eq (source_graded ι d (ι i) (ι j))
        (by simp [graphWt, skewWt])
    · change IsWeightedHomogeneous _ (C (skewMat ν lam d i j))
        (dirWt d + cellWt j.val - cellWt i.val)
      unfold skewMat
      split
      next h =>
        rw [h, Onto.cellWt_step]
        exact isWeightedHomogeneous_of_eq (isWeightedHomogeneous_C _ _) (by abel)
      next => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  · exact top_weight (sourceA_graded ι) (Fintype.card_fin (a+b+1)) i
  · exact top_weight (sourceB_graded ι) (j := a) (by rw [Fintype.card_fin]; omega) j
  · apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ (chartWeights ι) (.inl .U))
    change skewHom ι (wY a b .U) = dx + a • dx - b • dy
    rw [(skewHom_pivots ι).1]
    simp [wt2, dirWt, Finsupp.smul_single, sub_eq_add_neg, add_comm, add_left_comm]
  · apply isWeightedHomogeneous_of_eq (isWeightedHomogeneous_X ℂ (chartWeights ι) (.inl .V))
    change skewHom ι (wY a b .V) = dy + b • dy - a • dx
    rw [(skewHom_pivots ι).2]
    simp [wt2, dirWt, Finsupp.smul_single, sub_eq_add_neg, add_comm, add_left_comm]
  · exact isWeightedHomogeneous_X ℂ (chartWeights ι) (.inr k)

/-- The matrix origin maps to the graph origin. For the monic
coefficients this follows from the nonzero character, including at
skew pairs which do not satisfy the pivot rank bounds. -/
theorem toGraph_zero (i : GraphIdx ν lam a b) : constantCoeff (toGraph ι i) = 0 := by
  rcases i with ⟨d,i,j⟩|(((i|j)|(u|v))|k)
  · have ht {n : ℕ} (c : Fin n → ModelIdx a b) (M : Family (ModelIdx a b) (Fin (a+b+1))) :
        (eval 0).mapMatrix (terms (fun l => (X (c l) : Pol (ModelIdx a b))) M) = 0 := by
      rw [eval_terms]
      simp [terms]
    rw [← eval_zero, toGraph, map_sub, eval_C, sub_eq_zero]
    change (eval 0).mapMatrix (source ι d) (ι i) (ι j) = _
    cases d <;> simp only [source, sourceX, sourceY, map_add, ht, add_zero] <;>
      simp [sourceA, sourceB, actual, yPoint, skewPair]
  · apply constant_zero_of_weight (toGraph_graded ι _)
    intro h
    have he := congrArg (fun z : TBasis →₀ ℤ => z .e1) h
    simp [graphWt, paramWt, dirWt, Finsupp.smul_single] at he
    omega
  · apply constant_zero_of_weight (toGraph_graded ι _)
    intro h
    have he := congrArg (fun z : TBasis →₀ ℤ => z .e2) h
    simp [graphWt, paramWt, dirWt, Finsupp.smul_single] at he
    omega
  all_goals simp [toGraph]

/-- The pullback of the annihilator graph and the matrix model have
equivariantly isomorphic tangent cones for every ordering of the skew
boxes. No pivot, spectral or rank assumption is required. -/
theorem matrixComparison_holds : MatrixComparison a b ν lam ι := by
  let e := (Fintype.equivOfCardEq ((Data.card_cells a b).trans
    (Fintype.card_fin (a+b+1)).symm)).trans ι.symm
  exact matrixComparison_of_paired e ι (toModel ι) (toGraph ι)
    (toModel_zero ι) (toGraph_zero ι) (fun P hP r => eval_toModel ι e P r hP)
    (fun P hP r => eval_toGraph ι e P r hP) (toGraph_graded ι)

/-- The general hook model of (9) on equivariant tangent cones, including
total degree. The only input is the prescribed ordering of the skew boxes. -/
theorem hookModelGen_holds : HookModelGen ι :=
  hookModelGen_of_matrixComparison a b ν lam ι (matrixComparison_holds ι)

end SymFun.HookRibbon.Nodal
