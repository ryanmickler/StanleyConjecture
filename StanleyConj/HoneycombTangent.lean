import StanleyConj.SmoothArmLeg

/-!
# Tangent multiplicities and the effective lower hooks

The row annihilator proof in `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`, §Proof
(commit 6d4d077), uses the exact multiplicity of the tangent weight (a+1,−ℓ).
We retain that multiplicity in the one-hook argument and compare it with the
canonical count from the Gram system. The incidence spaces are treated separately.
-/

open Module SymFun StanleyDiagram

namespace UnionCorr.StanleySmooth.Honeycomb

open StanleySum StanleySum.Aux WGA KTT

noncomputable section

variable {μ ν lam : YoungDiagram}

/-- The tangent cone piece giving effective lower hooks of type (a,ℓ).
At multiplicity one the cone is linear, so taking its span has no effect. -/
def lowerPiece (μ ν lam : YoungDiagram) (p : ℕ × ℕ) :
    Submodule ℂ (TVar μ ν lam → ℂ) :=
  Submodule.span ℂ (tcZero μ ν lam) ⊓ wtPiece (wT μ ν lam) (wt2 (p.1 + 1) (-(p.2 : ℤ)))

/-- An upper hook weight identifies the arm and leg of its box. -/
private theorem upper_weight_iff (p : ℕ × ℕ) (b : Box μ ν lam) :
    wt2 (p.1 + 1) (-(p.2 : ℤ)) = boxU b ↔ boxAL b = p := by
  unfold boxU
  constructor
  · intro h
    have hx := congrArg (fun w : TBasis →₀ ℤ => w .e1) h
    have hy := congrArg (fun w : TBasis →₀ ℤ => w .e2) h
    simp only [wt2_e1, wt2_e2] at hx hy
    exact Prod.ext (by omega) (by omega)
  · intro h
    rw [h]

/-- The other tangent weights have nonpositive first coordinate. -/
private theorem neg_lower_ne (p : ℕ × ℕ) (b : Box μ ν lam) :
    wt2 (p.1 + 1) (-(p.2 : ℤ)) ≠ -boxL b := by
  intro he
  have h := congrArg (fun w : TBasis →₀ ℤ => w .e1) he
  simp only [boxL, wt2_neg, wt2_e1] at h
  omega

/-- In the tangent multiset for the normal choice A, a positive first
coordinate comes from the complement of A, including the output flip. -/
theorem count_tangent_boxes (A : Finset (Box μ ν lam)) (p : ℕ × ℕ) :
    ((Aᶜ).val.map boxU + A.val.map (fun b => -boxL b)).count
      (wt2 (p.1 + 1) (-(p.2 : ℤ))) = armLegCount (diagOf A) p .L := by
  classical
  rw [Multiset.count_add, Multiset.count_map, Multiset.count_map]
  have hz : (A.val.filter fun b => wt2 (p.1 + 1) (-(p.2 : ℤ)) = -boxL b) = 0 := by
    simp [neg_lower_ne]
  rw [hz, Multiset.card_zero, add_zero]
  change ((Aᶜ).filter fun b => wt2 (p.1 + 1) (-(p.2 : ℤ)) = boxU b).card = _
  unfold armLegCount
  congr 1
  ext b
  by_cases h : b ∈ A <;> simp [boxState_diagOf, upper_weight_iff, h]

/-- At Schur coefficient one the canonical lower multiplicity equals the
dimension of the tangent space of weight (a+1,−ℓ). The comparison uses the
one-hook choice with its multiplicities and the Macdonald product. -/
theorem lower_count_eq_finrank (hc : lrCoeff μ ν lam = 1) (p : ℕ × ℕ) :
    countFromTriple μ ν lam p .L = finrank ℂ (lowerPiece μ ν lam p) := by
  have hs := (lrCoeff_eq_one_size hc).symm
  obtain ⟨d, hd⟩ := statementS_holds μ ν lam hc
  obtain ⟨A, hA, hcount⟩ := ktcLinear_with_tangent_counts hs hd
  obtain ⟨Q, hQ⟩ := macdonald1995_vi_eq_4_7_existence
  have hK := claimKWeakAt_of_unionMac unionMac Q hQ μ ν lam hs
    (LinCone.onUnion_of_smoothAtDim hd)
  have hv := (macPair_eq_value_and_weight_zero_of_ktcLinear macAtZero Q hQ μ ν lam A hc hA hK).2
  rw [← armLegCount_eq_of_macPair_eq_value hQ (diagOf A) hv, ← count_tangent_boxes]
  exact hcount _

/-- It suffices to compare the lower counts with the positive-first-coordinate
tangent dimensions. This gives both hook products and the weight condition. -/
theorem common_of_lower_count (hc : lrCoeff μ ν lam = 1)
    (D : StanleyDiagram μ ν lam)
    (h : ∀ p, armLegCount D p .L = finrank ℂ (lowerPiece μ ν lam p)) :
    weight D = 0 ∧
      (∀ P, IsJackP jackAlpha P → jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) D) ∧
      (∀ Q, IsMacdonaldP macQ macT Q →
        macPair macQ macT Q μ ν lam = value (macHook macQ macT) D) := by
  obtain ⟨⟨D₀, h₀⟩, hall⟩ := canonical_arm_leg_counts hc
  refine (hall D).mp ?_
  rw [← h₀]
  funext p s
  have hl : armLegCount D p .L = armLegCount D₀ p .L := by
    rw [h, h₀, lower_count_eq_finrank hc]
  have hu := (armLegCount_add D p).trans (armLegCount_add D₀ p).symm
  cases s <;> omega

end
end UnionCorr.StanleySmooth.Honeycomb
