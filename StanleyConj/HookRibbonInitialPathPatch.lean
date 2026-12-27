import StanleyConj.HookRibbonInitialResidualPivot

/-!
# A single-entry correction for the lowest costs

For the construction in `bdd_circular_loops.md` §5 (6)–(8), commit
52e4bc7, we use associativity in place of a count of immersed lunes. One
new entry can contribute at the current cost through two matching
pivots. If both occur, commutation forces the two errors to have equal
coefficients.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PathDiagram

open Finset Matrix

variable {I : Type} [Fintype I] {G : PathDiagram I} {D : Matrix I I ℂ}
  {i j u v : I} {s : Bool} {n : ℤ} {z : ℂ}

/-- A correction at (u,v) of cost n in orientation s. Both possible
products with matching edges must cancel their errors. -/
structure Patch (G : PathDiagram I) (D : Matrix I I ℂ) (s : Bool) (n : ℤ)
    (u v : I) (z : ℂ) : Prop where
  /-- The new arrow goes forward in this order. -/
  forward : G.loc s v < G.loc s u
  /-- The arrow has the designated cost. -/
  level : G.cost s u v = n
  /-- The correction is odd. -/
  odd : G.col u ≠ G.col v
  /-- The correction stays within the cut. -/
  closed : G.part u ↔ G.part v
  /-- Cancellation when a matching edge follows the new entry. -/
  left : ∀ i, G.arc s i u → (D*D) i v + D i u * z = 0
  /-- Cancellation when a matching edge precedes the new entry. -/
  right : ∀ j, G.arc s v j → (D*D) u j + z * D v j = 0

/-- If both matching edges contribute, their two coefficients in
the square coincide, even when both errors are zero. -/
theorem Bounded.equal_errors (b : G.Bounded D n) (h : G.Allowed D)
    (hc : G.cost s u v = n) (hi : G.arc s i u) (hj : G.arc s v j) :
    (D*D) u j = (D*D) i v := by
  have he : G.cost s i j = n := by
    rw [G.cost_add s i u j,G.cost_add s u v j,G.cost_arc hi,G.cost_arc hj,hc,zero_add,add_zero]
  have ha := (b.left_sum h he hi).symm.trans
    ((congrArg (fun M : Matrix I I ℂ => M i j) (Matrix.mul_assoc D D D).symm).trans
      (b.right_sum h he hj))
  rw [h.fixed hj,← h.fixed hi,mul_comm _ (D i u)] at ha
  exact mul_left_cancel₀ (h.pivot hi) ha

/-- An actual first error admits a patch affecting its position. -/
theorem Bounded.patch (b : G.Bounded D n) (h : G.Allowed D)
    (hc : G.cost s i j = n) (he : (D*D) i j ≠ 0) (hn : 0 < n) :
    ∃ u v z, G.Patch D s n u v z ∧ ((v = j ∧ G.arc s i u) ∨ (u = i ∧ G.arc s v j)) := by
  obtain ⟨hcol,hpart,_⟩ := h.square he
  obtain ⟨k,hk,hlt⟩ | ⟨k,hk,hlt⟩ := b.pivot h hc he hn
  · have lev : G.cost s k j = n := by
      rwa [G.cost_add s i k j,G.cost_arc hk,zero_add] at hc
    refine ⟨k,j,-((D*D) i j / D i k),⟨hlt,lev,?_,(G.closed hk).symm.trans hpart,?_,?_⟩,
      .inl ⟨rfl,hk⟩⟩
    · rw [← hcol]
      exact (G.odd hk).symm
    · intro l hl
      rw [G.target hl hk,mul_comm (D i k),neg_mul,div_mul_cancel₀ _ (h.pivot hk),add_neg_cancel]
    · intro l hl
      rw [b.equal_errors h lev hk hl,h.fixed hl,← h.fixed hk,neg_mul,
        div_mul_cancel₀ _ (h.pivot hk),add_neg_cancel]
  · have lev : G.cost s i k = n := by
      rwa [G.cost_add s i k j,G.cost_arc hk,add_zero] at hc
    refine ⟨i,k,-((D*D) i j / D k j),⟨hlt,lev,?_,hpart.trans (G.closed hk).symm,?_,?_⟩,
      .inr ⟨rfl,hk⟩⟩
    · rw [hcol]
      exact (G.odd hk).symm
    · intro l hl
      rw [← b.equal_errors h lev hl hk,h.fixed hl,← h.fixed hk,mul_comm (D k j),
        neg_mul,div_mul_cancel₀ _ (h.pivot hk),add_neg_cancel]
    · intro l hl
      rw [G.source hl hk,neg_mul,div_mul_cancel₀ _ (h.pivot hk),add_neg_cancel]

/-- Both signed costs of a patch are at least n. Only the designated
orientation can have equality. -/
theorem Patch.cost_bound (a : G.Patch D s n u v z) (t : Bool) :
    n ≤ G.cost t u v ∧ (G.cost t u v = n → t = s) := by
  by_cases ht : t = s
  · subst t
    exact ⟨a.level.ge,fun _ => rfl⟩
  have he : t = (!s) := by cases t <;> cases s <;> simp at ht ⊢
  have hh := G.cost_lt a.forward
  rw [he,← a.level]
  exact ⟨hh.le,fun h => (hh.ne h.symm).elim⟩

variable [DecidableEq I]

/-- Positive-cost patches preserve all prescribed entries and
structural constraints on D. -/
theorem Patch.allowed (a : G.Patch D s n u v z) (hn : 0 < n) (h : G.Allowed D) :
    G.Allowed (D + Matrix.single u v z) := by
  have hp (t : Bool) : 0 < G.cost t u v := hn.trans_le (a.cost_bound t).1
  have aux {i j} (he : (D + Matrix.single u v z) i j ≠ 0) :
      D i j ≠ 0 ∨ i = u ∧ j = v := by
    by_cases hh : i = u ∧ j = v
    · exact Or.inr hh
    · left
      simpa only [Matrix.add_apply,Matrix.single_apply,ite_eq_right
        (show ¬(u = i ∧ v = j) from fun e => hh ⟨e.1.symm,e.2.symm⟩),add_zero] using he
  constructor
  · intro t i j ha
    have hh : ¬ (i = u ∧ j = v) := by
      rintro ⟨rfl,rfl⟩
      exact (hp t).ne' (G.cost_arc ha)
    simp only [Matrix.add_apply,Matrix.single_apply,ite_eq_right
        (show ¬(u = i ∧ v = j) from fun e => hh ⟨e.1.symm,e.2.symm⟩),add_zero,h.fixed ha]
  · intro i j he
    obtain hh|⟨rfl,rfl⟩ := aux he
    · exact h.odd hh
    · exact a.odd
  · intro i j he
    obtain hh|⟨rfl,rfl⟩ := aux he
    · exact h.closed hh
    · exact a.closed
  · intro i j he t ht
    obtain hh|⟨rfl,rfl⟩ := aux he
    · exact h.positive hh t ht
    · exact hp t

end SymFun.HookRibbon.Circular.PathDiagram
