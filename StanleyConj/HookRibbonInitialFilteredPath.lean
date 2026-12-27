import StanleyConj.HookRibbonInitialPathRank

/-!
# A filtered square-zero completion problem on an ordered set

We give an algebraic approach to (6)–(8) in Codex,
`bdd_circular_loops.md` §5 at 52e4bc7 (unpublished). The two costs of an
arrow are its potential increase minus the signed displacement in each
ordering. Both costs are additive along paths. At cost zero in one
ordering we prescribe a planar matching. The first possible error in the
square commutes with that matching. Matrices are indexed by target
first, then source.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular

open Finset Matrix

/-- Two increasing matchings in opposite orders on the same coloured
vertices. A part is a subset preserved by the edges. The uniqueness
condition on exposed vertices is only required within each colour. -/
structure PathDiagram (I : Type) where
  /-- Position of a vertex in each of the two orders. -/
  loc : Bool → I → ℕ
  /-- Each order separates the vertices. -/
  inj : ∀ s, Function.Injective (loc s)
  /-- The two positions are reflections. -/
  reflect : ∀ s i j, loc s i + loc (!s) i = loc s j + loc (!s) j
  /-- Vertex colour. -/
  col : I → Bool
  /-- A fixed cut, to be preserved throughout the construction. -/
  part : I → Prop
  /-- Vertex potential, with displacement as in (7). -/
  height : I → ℤ
  /-- The directed edge from j to i on side s. -/
  arc : Bool → I → I → Prop
  /-- Edges go forward in their own ordering. -/
  forward : ∀ {s i j}, arc s i j → loc s j < loc s i
  /-- Each edge changes colour. -/
  odd : ∀ {s i j}, arc s i j → col i ≠ col j
  /-- No edge crosses the cut. -/
  closed : ∀ {s i j}, arc s i j → (part i ↔ part j)
  /-- Edge lengths determine the potential differences. -/
  step : ∀ {s i j}, arc s i j → height i - height j = (loc s i : ℤ) - loc s j
  /-- At most one source for a target. -/
  source : ∀ {s i j k}, arc s i j → arc s i k → j = k
  /-- At most one target for a source. -/
  target : ∀ {s i j k}, arc s i j → arc s k j → i = k
  /-- A target cannot be a source on the same side. -/
  separate : ∀ {s i j k}, arc s i j → arc s j k → False
  /-- Noncrossing of arcs. -/
  planar : ∀ {s i j k l}, arc s i j → arc s k l → loc s j < loc s l →
    loc s l < loc s i → loc s k < loc s i
  /-- No exposed position lies strictly inside an arc. -/
  inside : ∀ {s i j k}, arc s i j → loc s j < loc s k → loc s k < loc s i →
    ∃ l, arc s k l ∨ arc s l k
  /-- Two distinct vertices of the same colour cannot both be exposed. -/
  covered : ∀ s i j, i ≠ j → col i = col j →
    ∃ l, arc s i l ∨ arc s l i ∨ arc s j l ∨ arc s l j

namespace PathDiagram

variable {I : Type} (G : PathDiagram I) {i j k : I} {s : Bool}

/-- The signed cost of j → i. The minimum over the sides is the
excess over the absolute length. -/
def cost (s : Bool) (i j : I) : ℤ :=
  G.height i - G.height j - ((G.loc s i : ℤ) - G.loc s j)

/-- Signed costs telescope, even along a path that changes direction. -/
theorem cost_add (s : Bool) (i j k : I) :
    G.cost s i k = G.cost s i j + G.cost s j k := by unfold cost; omega

/-- A forward arrow has strictly smaller cost in its own orientation. -/
theorem cost_lt (h : G.loc s j < G.loc s i) : G.cost s i j < G.cost (!s) i j := by
  have := G.reflect s i j
  unfold cost
  omega

/-- Each matching edge has cost zero in its own orientation. -/
theorem cost_arc (h : G.arc s i j) : G.cost s i j = 0 := by
  rw [cost,G.step h,sub_self]

/-- The coefficient on the first side is one, on the second minus one. -/
def sign (s : Bool) : ℂ := if s then 1 else -1

/-- The entries already prescribed in (6)–(8), with strict cost
inequalities on the other nonzero entries. -/
structure Allowed (D : Matrix I I ℂ) : Prop where
  /-- The two matchings are fixed. -/
  fixed : ∀ {s i j}, G.arc s i j → D i j = sign s
  /-- The matrix switches colours. -/
  odd : ∀ {i j}, D i j ≠ 0 → G.col i ≠ G.col j
  /-- The cut is preserved. -/
  closed : ∀ {i j}, D i j ≠ 0 → (G.part i ↔ G.part j)
  /-- Nonmatching entries have positive cost on each side. -/
  positive : ∀ {i j}, D i j ≠ 0 → ∀ s, ¬G.arc s i j → 0 < G.cost s i j

variable {G} {D : Matrix I I ℂ}

/-- Every nonzero entry has nonnegative cost on both sides. -/
theorem Allowed.nonneg (h : G.Allowed D) (he : D i j ≠ 0) (s : Bool) :
    0 ≤ G.cost s i j := by
  by_cases ha : G.arc s i j
  · exact (G.cost_arc ha).ge
  · exact (h.positive he s ha).le

/-- A matching pivot is nonzero throughout the construction. -/
theorem Allowed.pivot (h : G.Allowed D) (ha : G.arc s i j) : D i j ≠ 0 := by
  rw [h.fixed ha]
  cases s <;> simp [sign]

variable [Fintype I]

/-- The square has the same colour at both ends and respects the cut. -/
theorem Allowed.square (h : G.Allowed D) (he : (D*D) i j ≠ 0) :
    G.col i = G.col j ∧ (G.part i ↔ G.part j) ∧ i ≠ j := by
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hk
  have hi' := h.odd hi
  have hj' := h.odd hj
  have hcol : G.col i = G.col j := by
    cases he : G.col k <;> simp [he] at hi' hj' <;> simp [hi',hj']
  refine ⟨hcol,(h.closed hi).trans (h.closed hj),?_⟩
  intro hij
  subst j
  have heq (s : Bool) : G.cost s i k = 0 := by
    have := h.nonneg hi s
    have := h.nonneg hj s
    unfold cost at *
    omega
  have ha (s : Bool) : G.arc s i k := by
    by_contra hn
    exact (h.positive hi s hn).ne' (heq s)
  exact (G.cost_lt (G.forward (ha true))).ne ((heq true).trans (heq false).symm)

/-- Lower bound on every signed cost in the residual square. -/
def Bounded (G : PathDiagram I) (D : Matrix I I ℂ) (n : ℤ) : Prop :=
  ∀ ⦃i j⦄, (D*D) i j ≠ 0 → ∀ s, n ≤ G.cost s i j

/-- Cost zero cancels because the two edges would be consecutive
edges of a single matching. -/
theorem Allowed.initial (h : G.Allowed D) : G.Bounded D 1 := by
  intro i j he s
  rw [Matrix.mul_apply] at he
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hk
  rw [G.cost_add s i k j]
  have := h.nonneg hi s
  have := h.nonneg hj s
  by_cases ha : G.arc s i k
  · have := h.positive hj s (G.separate ha)
    omega
  · have := h.positive hi s ha
    omega

end PathDiagram

end SymFun.HookRibbon.Circular
