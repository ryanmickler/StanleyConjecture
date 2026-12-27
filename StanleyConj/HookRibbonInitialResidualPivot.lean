import StanleyConj.HookRibbonInitialFilteredPath

/-!
# Locating a pivot for a leading error in the square

Algebraic construction for Codex, `bdd_circular_loops.md` §5 (6)–(8), at
52e4bc7 (unpublished). At the first cost where the square is nonzero,
associativity reduces to commutation with one matching. Noncrossing
forces a pivot that preserves the strict order required for the new
entry.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PathDiagram

open Finset Matrix

variable {I : Type} [Fintype I] {G : PathDiagram I} {D : Matrix I I ℂ}
  {i j k l : I} {s : Bool} {n : ℤ}

/-- Each contribution from the left factor D to D D² at the minimum
cost of the square must use a matching edge in that orientation. -/
theorem Bounded.left (b : G.Bounded D n) (h : G.Allowed D) (hc : G.cost s i j = n)
    (he : D i k * (D*D) k j ≠ 0) : G.arc s i k ∧ G.cost s k j = n := by
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp he
  have := b hj s
  rw [G.cost_add s i k j] at hc
  have ha : G.arc s i k := by
    by_contra hn
    have := h.positive hi s hn
    omega
  exact ⟨ha,by rw [G.cost_arc ha,zero_add] at hc; exact hc⟩

/-- The same restriction for the right factor D in D² D. -/
theorem Bounded.right (b : G.Bounded D n) (h : G.Allowed D) (hc : G.cost s i j = n)
    (he : (D*D) i k * D k j ≠ 0) : G.arc s k j ∧ G.cost s i k = n := by
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp he
  have := b hi s
  rw [G.cost_add s i k j] at hc
  have ha : G.arc s k j := by
    by_contra hn
    have := h.positive hj s hn
    omega
  exact ⟨ha,by rw [G.cost_arc ha,add_zero] at hc; exact hc⟩

/-- A known incoming pivot is the only possible left contribution. -/
theorem Bounded.left_sum (b : G.Bounded D n) (h : G.Allowed D) (hc : G.cost s i j = n)
    (ha : G.arc s i k) : (D*(D*D)) i j = D i k * (D*D) k j := by
  rw [Matrix.mul_apply,sum_eq_single k]
  · intro l _ hl
    exact of_not_not fun he => hl (G.source (b.left h hc he).1 ha)
  · simp

/-- A known outgoing pivot is the only possible right contribution. -/
theorem Bounded.right_sum (b : G.Bounded D n) (h : G.Allowed D) (hc : G.cost s i j = n)
    (ha : G.arc s k j) : ((D*D)*D) i j = (D*D) i k * D k j := by
  rw [Matrix.mul_apply,sum_eq_single k]
  · intro l _ hl
    exact of_not_not fun he => hl (G.target (b.right h hc he).1 ha)
  · simp

/-- An arrow in the first error has its endpoints in strictly
increasing order on any side attaining the minimum. -/
theorem Bounded.forward (b : G.Bounded D n) (h : G.Allowed D) (hc : G.cost s i j = n)
    (he : (D*D) i j ≠ 0) : G.loc s j < G.loc s i := by
  rcases lt_trichotomy (G.loc s j) (G.loc s i) with h'|h'|h'
  · exact h'
  · exact ((h.square he).2.2 (G.inj s h'.symm)).elim
  · have hr := G.reflect s i j
    have he' := b he (!s)
    unfold cost at hc he'
    omega

/-- If the source of the error is a target of the matching, extend
backwards by that edge. Commutation forces a matching pivot into the
other endpoint, starting strictly after the source of the error. -/
theorem Bounded.from_target (b : G.Bounded D n) (h : G.Allowed D)
    (hc : G.cost s i j = n) (he : (D*D) i j ≠ 0) (ha : G.arc s j k) :
    ∃ u, G.arc s i u ∧ G.loc s j < G.loc s u := by
  have hk : G.cost s i k = n := by rw [G.cost_add s i j k,hc,G.cost_arc ha,add_zero]
  have hh : (D*(D*D)) i k ≠ 0 := by
    rw [← Matrix.mul_assoc,b.right_sum h hk ha]
    exact mul_ne_zero he (h.pivot ha)
  rw [Matrix.mul_apply] at hh
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨ha',hu'⟩ := b.left h hk hu
  have hku := b.forward h hu' (right_ne_zero_of_mul hu)
  refine ⟨u,ha',?_⟩
  rcases lt_trichotomy (G.loc s j) (G.loc s u) with hj|hj|hj
  · exact hj
  · exact (G.separate ha' (G.inj s hj ▸ ha)).elim
  · exact ((b.forward h hc he).not_gt (G.planar ha ha' hku hj)).elim

/-- Dually, a matching edge leaving the target of the error forces
a matching pivot out of its source strictly before that target. -/
theorem Bounded.into_source (b : G.Bounded D n) (h : G.Allowed D)
    (hc : G.cost s i j = n) (he : (D*D) i j ≠ 0) (ha : G.arc s k i) :
    ∃ v, G.arc s v j ∧ G.loc s v < G.loc s i := by
  have hk : G.cost s k j = n := by rw [G.cost_add s k i j,hc,G.cost_arc ha,zero_add]
  have hh : ((D*D)*D) k j ≠ 0 := by
    rw [Matrix.mul_assoc,b.left_sum h hk ha]
    exact mul_ne_zero (h.pivot ha) he
  rw [Matrix.mul_apply] at hh
  obtain ⟨v,_,hv⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨ha',hv'⟩ := b.right h hk hv
  have hvk := b.forward h hv' (left_ne_zero_of_mul hv)
  refine ⟨v,ha',?_⟩
  rcases lt_trichotomy (G.loc s v) (G.loc s i) with hi|hi|hi
  · exact hi
  · exact (G.separate ha (G.inj s hi ▸ ha')).elim
  · exact (hvk.not_gt (G.planar ha' ha (b.forward h hc he) hi)).elim

/-- **Existence of a correcting pivot.** A first error can be
cancelled using either an incoming edge strictly to its right
or an outgoing edge strictly to its left. -/
theorem Bounded.pivot (b : G.Bounded D n) (h : G.Allowed D)
    (hc : G.cost s i j = n) (he : (D*D) i j ≠ 0) (hn : 0 < n) :
    (∃ u, G.arc s i u ∧ G.loc s j < G.loc s u) ∨
      (∃ v, G.arc s v j ∧ G.loc s v < G.loc s i) := by
  have hji := b.forward h hc he
  have h₁ (u) (ha : G.arc s i u) (hl : G.loc s u < G.loc s j) :
      ∃ v, G.arc s v j ∧ G.loc s v < G.loc s i := by
    obtain ⟨v,hv|hv⟩ := G.inside ha hl hji
    · obtain ⟨x,hx,hjx⟩ := b.from_target h hc he hv
      rw [G.source hx ha] at hjx
      exact (hl.not_gt hjx).elim
    · exact ⟨v,hv,G.planar ha hv hl hji⟩
  have h₂ (v) (ha : G.arc s v j) (hl : G.loc s i < G.loc s v) :
      ∃ u, G.arc s i u ∧ G.loc s j < G.loc s u := by
    obtain ⟨u,hu|hu⟩ := G.inside ha hji hl
    · refine ⟨u,hu,?_⟩
      rcases lt_trichotomy (G.loc s j) (G.loc s u) with h'|h'|h'
      · exact h'
      · have := G.target ha (G.inj s h'.symm ▸ hu)
        subst v
        exact (lt_irrefl _ hl).elim
      · exact (hl.not_gt (G.planar hu ha h' hji)).elim
    · obtain ⟨x,hx,hxi⟩ := b.into_source h hc he hu
      rw [G.target hx ha] at hxi
      exact (hl.not_gt hxi).elim
  have hne : ¬G.arc s i j := fun ha => hn.ne (by rw [← hc,G.cost_arc ha])
  obtain ⟨l,hl|hl|hl|hl⟩ := G.covered s i j (h.square he).2.2 (h.square he).1
  · rcases lt_or_gt_of_ne (show G.loc s l ≠ G.loc s j from
        fun hh => hne (G.inj s hh ▸ hl)) with ht|ht
    · exact .inr (h₁ l hl ht)
    · exact .inl ⟨_,hl,ht⟩
  · exact .inr (b.into_source h hc he hl)
  · exact .inl (b.from_target h hc he hl)
  · rcases lt_or_gt_of_ne (show G.loc s l ≠ G.loc s i from
        fun hh => hne (G.inj s hh ▸ hl)) with ht|ht
    · exact .inr ⟨_,hl,ht⟩
    · exact .inl (h₂ l hl ht)

end SymFun.HookRibbon.Circular.PathDiagram
