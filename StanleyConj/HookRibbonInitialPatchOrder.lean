import StanleyConj.HookRibbonInitialPathPatch

/-!
# Strict progress of the square-zero correction

For (6)–(8) in Codex, `bdd_circular_loops.md` §5 at 52e4bc7
(unpublished), filter errors by both signed costs. The square of one
correction is zero. At cost at most n the mixed products either cancel
an old error or do not contribute.
-/

noncomputable section

namespace SymFun.HookRibbon.Circular.PathDiagram

open Finset Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {G : PathDiagram I} {D : Matrix I I ℂ}
  {i j u v : I} {s t : Bool} {n : ℤ} {z : ℂ}

/-- A single correction is off diagonal, so the change in the
square has only a row term and a column term. -/
theorem Patch.expand (a : G.Patch D s n u v z) (i j : I) :
    let M := D + Matrix.single u v z
    (M*M) i j = (D*D) i j + (if j = v then D i u * z else 0)
      + (if i = u then z * D v j else 0) := by
  have h : v ≠ u := fun he => a.forward.ne (congrArg (G.loc s) he)
  dsimp only
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.single_mul_single_of_ne _ _ _ _ h,
    add_zero,Matrix.add_apply,Matrix.add_apply]
  by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]

/-- The selected error vanishes exactly, before going to higher cost. -/
theorem Patch.kills (a : G.Patch D s n u v z)
    (he : (v = j ∧ G.arc s i u) ∨ (u = i ∧ G.arc s v j)) :
    let M := D + Matrix.single u v z
    (M*M) i j = 0 := by
  dsimp only
  rw [a.expand]
  obtain ⟨rfl,ha⟩|⟨rfl,ha⟩ := he
  · have hi : i ≠ u := fun he => (G.odd ha) (congrArg G.col he)
    simp [hi,a.left _ ha]
  · have hj : j ≠ v := fun he => (G.odd ha) (congrArg G.col he.symm)
    simp [hj,a.right _ ha]

/-- Any nonzero residual of cost at most n was already present.
For example, in the changed column the factor D i u must have
zero cost, hence be a pivot, if it has any effect at this level. -/
theorem Patch.old_error (a : G.Patch D s n u v z) (h : G.Allowed D)
    (hc : G.cost t i j ≤ n) :
    let M := D + Matrix.single u v z
    (M*M) i j ≠ 0 → (D*D) i j ≠ 0 := by
  dsimp only
  rw [a.expand]
  intro he hz
  have l : (if j = v then D i u * z else 0) = 0 := by
    split
    next hj =>
      subst j
      by_cases h0 : D i u = 0
      · rw [h0,zero_mul]
      rw [G.cost_add t i u v] at hc
      have h1 := h.nonneg h0 t
      have h2 := (a.cost_bound t).1
      have ht := (a.cost_bound t).2 (by omega)
      subst t
      have hi : G.arc s i u := by
        by_contra hn
        have := h.positive h0 s hn
        omega
      simpa only [hz,zero_add] using a.left i hi
    next => rfl
  have r : (if i = u then z * D v j else 0) = 0 := by
    split
    next hi =>
      subst i
      by_cases h0 : D v j = 0
      · rw [h0,mul_zero]
      rw [G.cost_add t u v j] at hc
      have h1 := h.nonneg h0 t
      have h2 := (a.cost_bound t).1
      have ht := (a.cost_bound t).2 (by omega)
      subst t
      have hj : G.arc s v j := by
        by_contra hn
        have := h.positive h0 s hn
        omega
      simpa only [hz,zero_add] using a.right j hj
    next => rfl
  exact he (by rw [hz,l,r,zero_add,zero_add])

/-- The patch does not introduce an error at a lower cost. -/
theorem Patch.bounded (a : G.Patch D s n u v z) (h : G.Allowed D) (b : G.Bounded D n) :
    G.Bounded (D + Matrix.single u v z) n := by
  intro i j he t
  by_contra! hl
  exact hl.not_ge (b (a.old_error h hl.le he) t)

/-- Positions of all errors at level n, with their orientation. -/
def errors (G : PathDiagram I) (D : Matrix I I ℂ) (n : ℤ) : Finset (Bool × I × I) :=
  univ.filter fun e => G.cost e.1 e.2.1 e.2.2 = n ∧ (D*D) e.2.1 e.2.2 ≠ 0

/-- Eliminate a whole level by strict induction on its error set. -/
theorem Bounded.improve {D : Matrix I I ℂ} (b : G.Bounded D n) (h : G.Allowed D) (hn : 0 < n) :
    ∃ M, G.Allowed M ∧ G.Bounded M (n+1) := by
  by_cases ht : (G.errors D n).Nonempty
  · obtain ⟨⟨s,i,j⟩,he⟩ := ht
    obtain ⟨hc,hr⟩ := (mem_filter.mp he).2
    change G.cost s i j = n at hc
    change (D*D) i j ≠ 0 at hr
    obtain ⟨u,v,z,a,ha⟩ := b.patch h hc hr hn
    have hsub : G.errors (D + Matrix.single u v z) n ⊂ G.errors D n := by
      constructor
      · intro e hh
        obtain ⟨hc',hr'⟩ := (mem_filter.mp hh).2
        exact mem_filter.mpr ⟨mem_univ _,hc',a.old_error h hc'.le hr'⟩
      · exact fun hh => (mem_filter.mp (hh he)).2.2 (a.kills ha)
    exact (a.bounded h b).improve (a.allowed hn h) hn
  · refine ⟨D,h,?_⟩
    intro i j he s
    have hne : G.cost s i j ≠ n :=
      fun hh => ht ⟨(s,i,j),mem_filter.mpr ⟨mem_univ _,hh,he⟩⟩
    have := b he s
    omega
termination_by (G.errors D n).card
decreasing_by exact card_lt_card hsub

end SymFun.HookRibbon.Circular.PathDiagram
