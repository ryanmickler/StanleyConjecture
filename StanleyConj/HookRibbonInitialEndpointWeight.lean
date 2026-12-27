import StanleyConj.HookRibbonInitialWeightPiece

/-!
# Endpoint weights and the index product

Codex, `bdd_circular_facets.md` §§1, 4–5 at 52e4bc7 (unpublished). In a
fixed degree a single geometric progression separates the endpoint
comparisons. The complement of the one-based product implements the
diagonal comparison by taking minimum weights again.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Geo Finset MvPolynomial
open scoped MonomialOrder

variable {p : ℕ}

/-- Degree-dependent weights for the diagonal matrices T in §4. -/
def endpointScale (D : ℕ) (k : Fin p) := (p * (2 * D) + 2) ^ k.val

/-- The endpoint weights are positive even in degree zero. -/
theorem endpointScale_pos (D : ℕ) (k : Fin p) : 0 < endpointScale D k := by
  unfold endpointScale
  positivity

/-- The deformation weights strictly increase with the index. -/
theorem endpointScale_strictMono (D : ℕ) : StrictMono (endpointScale (p := p) D) := by
  intro i j hij
  exact pow_lt_pow_right₀ (by omega : 1 < p * (2 * D) + 2) (Fin.lt_def.mp hij)

/-- The two-sided action T W T gives one contribution per endpoint. -/
def endpointWeight (w : Fin p → ℕ) (c : NCoord p) :=
  w (lineArrow c).src + w (lineArrow c).tgt

/-- The weight of a monomial uses the combined counts at each index. -/
theorem endpointWeight_eq (w : Fin p → ℕ) (d : NCoord p →₀ ℕ) :
    Finsupp.weight (endpointWeight w) d = ∑ k, w k * endpointCount k d := by
  simp only [endpointCount,Finsupp.weight_eq_sum,nsmul_eq_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin p)))]
  refine sum_congr rfl fun c _ => ?_
  simp [endpointMultiplicity,endpointWeight,mul_add,sum_add_distrib,mul_ite]
  ring

/-- Contributions strictly below k cannot reach the weight at k. -/
theorem endpointScale_tail (d : NCoord p →₀ ℕ) (k : Fin p) :
    ∑ j : Fin p, (if j < k then endpointScale d.degree j * endpointCount j d else 0) <
      endpointScale d.degree k := by
  let B := p * (2 * d.degree) + 2
  by_cases hk : k.val = 0
  · have h (j : Fin p) : ¬j < k := by omega
    simp [h,endpointScale_pos]
  calc
    _ ≤ ∑ _j : Fin p, B ^ (k.val - 1) * (2 * d.degree) := by
      apply sum_le_sum
      intro j _
      split
      next hj =>
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ k.val - 1))
          (by have := endpointCredit_add d j; omega)
      next => exact Nat.zero_le _
    _ = B ^ (k.val - 1) * (p * (2 * d.degree)) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      ring
    _ < B ^ (k.val - 1) * B := Nat.mul_lt_mul_of_pos_left (by unfold B; omega)
      (pow_pos (by unfold B; omega) _)
    _ = endpointScale d.degree k := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]; rfl

/-- The first unequal endpoint digit, read from p down to 1, decides
the sign of the numerical weight difference. -/
theorem endpointPrecedes.weight_lt {e d : NCoord p →₀ ℕ} (h : endpointPrecedes e d) :
    Finsupp.weight (endpointWeight (endpointScale d.degree)) d <
      Finsupp.weight (endpointWeight (endpointScale d.degree)) e := by
  obtain ⟨k,hk,hl⟩ := h
  let w : Fin p → ℕ := endpointScale d.degree
  rw [endpointWeight_eq,endpointWeight_eq]
  have heq (x : NCoord p →₀ ℕ) :
      (∑ j, w j * endpointCount j x) =
        (∑ j, if j < k then w j * endpointCount j x else 0) +
        (w k * endpointCount k x + ∑ j, if k < j then w j * endpointCount j x else 0) := by
    rw [show w k * endpointCount k x =
      ∑ j, if k = j then w j * endpointCount j x else 0 by simp,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j k with hj|rfl|hj
    · simp [hj,hj.not_gt,hj.ne']
    · simp
    · simp [hj,hj.not_gt,hj.ne]
  have he : (∑ j, if k < j then w j * endpointCount j e else 0) =
      ∑ j, if k < j then w j * endpointCount j d else 0 := by
    refine sum_congr rfl fun j _ => ?_
    split
    next hj => rw [hk j hj]
    next => rfl
  have ht : (∑ j, if j < k then w j * endpointCount j d else 0) < w k :=
    endpointScale_tail d k
  have hu := Nat.mul_le_mul_left (w k) hl
  change w k * (endpointCount k d + 1) ≤ _ at hu
  rw [mul_add,mul_one] at hu
  rw [heq d,heq e,he]
  omega

/-- Complementary diagonal cost per coordinate. -/
def diagonalCost (c : NCoord p) := p*p - indexProduct c

/-- Minimizing diagonal cost maximizes the product score in fixed degree. -/
theorem diagonalCost_add (d : NCoord p →₀ ℕ) :
    Finsupp.weight diagonalCost d + productScore d = p*p * d.degree := by
  rw [productScore,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,
    ← sum_add_distrib,Finsupp.degree_eq_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have h : indexProduct c ≤ p*p :=
    Nat.mul_le_mul (lineArrow c).src.isLt (lineArrow c).tgt.isLt
  rw [← smul_add,diagonalCost,Nat.sub_add_cancel h,smul_eq_mul,mul_comm]

/-- Within one degree and distance the remaining two weights refine
the chain order down to ties of the product score. -/
theorem chainOrder_endpoint_diagonal {e d : NCoord p →₀ ℕ}
    (hle : e ≼[chainOrder p] d) (hd : e.degree = d.degree)
    (hl : totalLength e = totalLength d) :
    let w := Finsupp.weight (endpointWeight (p := p) (endpointScale d.degree))
    w d < w e ∨ w d = w e ∧ Finsupp.weight diagonalCost d ≤ Finsupp.weight diagonalCost e := by
  dsimp only
  rcases hle.eq_or_lt with h|h
  · rw [(chainOrder p).toSyn.injective h]
    exact Or.inr ⟨rfl,le_rfl⟩
  obtain h'|⟨_,h'|⟨_,h'|⟨h',hs⟩⟩⟩ := (chainOrderWith_lt_iff _ _ _).mp h
  · exact (h'.ne hd).elim
  · exact (h'.ne hl.symm).elim
  · exact Or.inl h'.weight_lt
  right
  refine ⟨by simp only [endpointWeight_eq,h'],?_⟩
  have h₁ := diagonalCost_add d
  have h₂ := diagonalCost_add e
  rw [hd] at h₂
  have he : productScore e ≤ productScore d := hs.elim (·.le) (·.1.le)
  omega

end SymFun.HookRibbon.Circular
