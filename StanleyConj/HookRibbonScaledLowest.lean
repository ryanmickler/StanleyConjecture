import StanleyConj.HookRibbonScaledExpansion
import StanleyConj.HookRibbonScaledCount
import StanleyConj.HookRibbonScaledStaircase

/-!
# Lowest dilation power of the saturated matrix presentation

We use the plane normalization at the staircase core to recover the
difference of the intercepts of every minimizing interval, following
(8)–(9) of `notes/hook_family/scaled_dilation.md` at `da87d9f`. Adding
the number of lower normal equations gives the exact exponent of `u`.
-/

noncomputable section
namespace SymFun.HookRibbon.Scaled

open Finset Geo UnionCorr UnionCorr.StairTC Characters Circular

variable {a b p : ℕ}

/-- Contribution of a normal to the Laurent shift. -/
def contribution (j : Dir p) (w : Weight) : ℤ := if low w then linear w j else 0

/-- The lower-normal shift may be computed directly on the multiset of
unrefined plane weights. -/
theorem Diagram.outside_multiset (T : Diagram a b) (j : Dir p) :
    outside T.normals T.C T.B j = unitDegree T.C T.B j +
      ((hookNormalWts T.arm T.leg T.μ T.lam).map (contribution j)).sum := by
  have he (w : Weight) : contribution j (addDeg w) = contribution j w := by
    unfold contribution
    apply if_congr
    · simp [low, addDeg]
    · cases j <;> simp [linear, addDeg]
    · rfl
  unfold outside
  rw [sum_filter]
  exact congrArg (_ + ·) ((T.sum_normal (contribution j)).trans (by simp only [he]))

/-- The only lower equations outside the matrix germ on the core are
the second hook's leg weights. -/
theorem core_shift (a b : ℕ) (j : Dir p) :
    outside (base a b).normals (base a b).C (base a b).B j =
      unitDegree (base a b).C (base a b).B j +
      ∑ i ∈ range b, linear (wt2 0 ((i : ℤ)+1)) j := by
  rw [Diagram.outside_multiset]
  congr 1
  have hm : (base a b).μ = staircase (a+b) := stairs_inner _
  have hl : (base a b).lam = staircase (a+b+1) := stairs_outer _
  simp only [Diagram.arm, Diagram.leg, hm, hl, skewHEdges_staircase, skewVEdges_staircase,
    hookNormalWts, ribbon_stairs, add_zero, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Function.comp_def]
  change (∑ i ∈ range a, contribution j (wt2 ((i : ℤ)+1) 0)) +
    (∑ i ∈ range b, contribution j (wt2 0 ((i : ℤ)+1))) = _
  have hr (i : ℕ) : contribution j (wt2 ((i : ℤ)+1) 0) = 0 :=
    ite_eq_right (show ¬low _ by simp [low, wt2_e2])
  have hv (i : ℕ) : contribution j (wt2 0 ((i : ℤ)+1)) = linear (wt2 0 ((i : ℤ)+1)) j :=
    ite_eq_left (show low _ by simp [low, wt2_e2])
  simp only [hr, hv, sum_const_zero, zero_add]

/-- Difference of the two external exponents on the core. The older
staircase arm sum cancels from the calculation. -/
theorem core_difference (a b : ℕ) :
    outside (base a b).normals (base a b).C (base a b).B (.s : Dir (a+b+1)) -
    outside (base a b).normals (base a b).C (base a b).B (.q : Dir (a+b+1)) =
      (negativeCount a b : ℤ) + (a+1) * b := by
  have hm : (base a b).μ = staircase (a+b) := stairs_inner _
  have hl : (base a b).lam = staircase (a+b+1) := stairs_outer _
  rw [core_shift, core_shift]
  simp only [linear, unitDegree, wt2_e1, wt2_e2, sum_neg_distrib, triangular,
    sum_const_zero, add_zero, Diagram.C, Diagram.B, Diagram.hook, Diagram.arm, Diagram.leg,
    hm, hl, skewHEdges_staircase, skewVEdges_staircase, stair_difference,
    arm_hook, stair_size, Nat.cast_add]
  have h (i : ℕ) : 2 * ((i+1).choose 2 : ℤ) = (i : ℤ) * (i+1) := by
    have he := two_mul_choose_two_add (i+1)
    have he' := congrArg (Nat.cast : ℕ → ℤ) he
    push_cast at he'
    linarith
  have he : ((a+b+1).choose 2 : ℤ) + b + negativeCount a b = (a+b+1 : ℤ)^2 := by
    have ht := two_mul_choose_two_add (a+b+1)
    unfold negativeCount
    have bound : (a+b+1).choose 2 + b ≤ (a+b+1)*(a+b+1) := by omega
    rw [Nat.cast_sub bound]
    push_cast
    ring
  have h₁ := h (a+b)
  have h₂ := h (a+b+1)
  push_cast at h₁ h₂
  linarith [h a,h b]

namespace Partition

variable (P : Partition a b) (T : Diagram a b)

/-- All origin intervals have the same difference between their matrix
intercepts. The staircase has zero span and gap lengths, so the difference
is forced by its exterior factors alone. -/
theorem least_difference {k : Fin P.n} (hk : P.Least k) :
    P.unit k .q - P.unit k .t = (negativeCount a b : ℤ) + (a+1)*b := by
  have he := (P.mem_origin (base a b) k).mp (P.least_origin (base a b) hk)
  have hq : P.power (base a b) k .q = 0 := congrFun he 0
  have ht : P.power (base a b) k .s = 0 := congrFun he 1
  have hx : (base a b).x = 0 := rfl
  have hy : (base a b).y = 0 := rfl
  simp [power, matrixDegree, valAt, hx, hy] at hq ht
  rw [← core_difference]
  omega

/-- Equation (9) at a minimizing interval. Scaling the second variable by
`u` gives the common dilation power `N + (a+1)b` for the matrix section. -/
theorem minimum_dilation {k : Fin P.n} (hk : P.Least k) :
    P.minimum T k .u = ((T.lam.size + (a+1)*b : ℕ) : ℤ) := by
  have he := P.least_difference hk
  have hc := T.lower_eq
  simp only [minimum, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  omega

end Partition

/-- An exponent concentrated on the third axis gives an ordinary power
of the dilation indeterminate. -/
theorem scaled_unit (m : ℕ) (f : Dir p → ℤ) (hq : f .q = 0)
    (hs : f .s = 0) (hu : f .u = m) :
    laurent (f ∘ (scaled p).dir) = (indet (2 : Fin 3)) ^ m := by
  unfold laurent
  rw [Fin.prod_univ_succ, Fin.prod_univ_two]
  change indet (0 : Fin 3) ^ f .q * (indet 1 ^ f .s * indet 2 ^ f .u) = _
  rw [hq, hs, hu, zpow_zero, zpow_zero, one_mul, one_mul, zpow_natCast]

/-- Equation (1) and the origin identity for the two regular sections of
a supported hook. For positive residual ranks this is the saturated
coefficient. At multiplicity one the uncut linear cone is used separately. -/
theorem Diagram.scaled_strong (T : Diagram a b) :
    Strong (scaled (a+b+1)) T.lam.size ((a+b).choose b)
      (T.sectionCoefficient (scaled _) / indet (2 : Fin 3) ^ (T.lam.size + (a+1)*b)) := by
  obtain ⟨P⟩ := Partition.exists_partition a b
  obtain ⟨k,hk⟩ := P.least_exists
  rw [← scaled_unit _ (P.minimum T k) rfl rfl (P.minimum_dilation T hk)]
  exact P.strong T _ hk

end SymFun.HookRibbon.Scaled
