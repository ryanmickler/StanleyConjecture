import StanleyConj.HookRibbonToursCycles

/-!
# Switching three paths at a ridge

Lemma 3 of `residual_tour.md` at `3424741`, §3, compares three repairs
that switch the three pairs of a triangle. We use the permutation
before any repair. Undoing a transposition in one full circuit gives
two orbits. Of the remaining two transpositions, exactly one joins
those orbits. This argument does not require the paths to be physical.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Equiv Equiv.Perm Finset

variable {α : Type} [Fintype α] [DecidableEq α] {σ : Perm α} {x y z : α}

/-- Changing two successors in one orbit cannot connect different
orbits of the original permutation. -/
theorem sameCycle_of_internal_swap (h : σ.SameCycle x y) {a b : α}
    (h' : (σ * swap x y).SameCycle a b) : σ.SameCycle a b := by
  obtain ⟨n,rfl⟩ := h'.exists_nat_pow_eq
  clear h'
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, mul_apply, sameCycle_apply_right]
    by_cases ex : ((σ * swap x y)^n) a = x
    · rw [ex] at ih ⊢
      rw [swap_apply_left]
      exact ih.trans h
    by_cases ey : ((σ * swap x y)^n) a = y
    · rw [ey] at ih ⊢
      rw [swap_apply_right]
      exact ih.trans h.symm
    rw [swap_apply_of_ne_of_ne ex ey]
    exact ih

/-- Switching successors of two different orbits connects the two
marked points. Follow the old orbit of `y` from its new predecessor
`x` until returning to `y`. -/
theorem sameCycle_swap_of_separate (h : ¬ σ.SameCycle x y) :
    (σ * swap x y).SameCycle x y := by
  have step : (σ * swap x y).SameCycle x (σ y) := by
    simpa using (SameCycle.refl (σ * swap x y) x).apply_right
  have all (n : ℕ) : (σ * swap x y).SameCycle x ((σ^(n+1)) y) := by
    induction n with
    | zero => simpa using step
    | succ n ih =>
      rw [pow_succ' σ (n+1), mul_apply]
      by_cases ey : (σ^(n+1)) y = y
      · rw [ey]
        exact step
      have ex : (σ^(n+1)) y ≠ x := fun e => h (by
        rw [← e, sameCycle_pow_left])
      have := ih.apply_right
      rw [mul_apply,swap_apply_of_ne_of_ne ex ey] at this
      exact this
  have ret := all (orderOf σ - 1)
  rwa [Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one, one_apply] at ret

/-- All permutations with one orbit on a finite nonempty set have
the same sign, even if the orbit is a singleton. -/
theorem full_sign (h : σ.IsCycleOn (univ : Finset α)) (x : α) :
    sign σ = -(-1) ^ Fintype.card α := by
  classical
  have hc (y : α) : σ.SameCycle x y := h.2 (mem_univ _) (mem_univ _)
  have he : σ.cycleOf x = σ := by
    ext y
    rw [cycleOf_apply, ite_eq_left (hc _)]
  have eq := sign_orbit σ x
  rwa [he, filter_true_of_mem (fun y _ => hc y), card_univ] at eq

/-- A single transposition completing the circuit joins different
orbits of the unrepaired permutation. -/
theorem separate_of_repaired (hne : x ≠ y)
    (h : (σ * swap x y).IsCycleOn (univ : Finset α)) : ¬ σ.SameCycle x y := by
  intro hxy
  have cy : σ.IsCycleOn (univ : Finset α) := by
    refine ⟨?_, fun _ ha _ hb => sameCycle_of_internal_swap hxy (h.2 ha hb)⟩
    rw [coe_univ]
    exact σ.bijective.bijOn_univ
  have eq := (full_sign h x).trans (full_sign cy x).symm
  rw [map_mul, sign_swap hne, mul_neg, mul_one] at eq
  have hn := congrArg (fun u : ℤˣ => (u : ℤ)) eq
  simp only [Units.val_neg] at hn
  exact (sign σ).ne_zero (by omega)

/-- When a transposition gives a full circuit, its two endpoints
meet every orbit of the original permutation. -/
theorem orbits_of_repaired (h : (σ * swap x y).IsCycleOn (univ : Finset α))
    (z : α) : σ.SameCycle x z ∨ σ.SameCycle y z := by
  obtain ⟨n,rfl⟩ := (h.2 (mem_univ x) (mem_univ z)).exists_nat_pow_eq
  induction n with
  | zero => exact Or.inl .rfl
  | succ n ih =>
    rw [pow_succ',mul_apply,mul_apply,sameCycle_apply_right,sameCycle_apply_right]
    by_cases ex : ((σ * swap x y)^n) x = x
    · rw [ex,swap_apply_left]
      exact Or.inr .rfl
    by_cases ey : ((σ * swap x y)^n) x = y
    · rw [ey,swap_apply_right]
      exact Or.inl .rfl
    rw [swap_apply_of_ne_of_ne ex ey]
    exact ih
/-- The unrepaired permutation has at most two orbits represented
by `x` and `y`. A switch between the orbits therefore gives a full
circuit. -/
theorem full_of_separate (h : ¬ σ.SameCycle x y)
    (cov : ∀ a, σ.SameCycle x a ∨ σ.SameCycle y a) :
    (σ * swap x y).IsCycleOn (univ : Finset α) := by
  have xy := sameCycle_swap_of_separate h
  have inc {u v : α} (e : σ.SameCycle u v) : (σ * swap x y).SameCycle u v := by
    apply sameCycle_of_internal_swap xy
    simpa [mul_assoc] using e
  have all (a : α) : (σ * swap x y).SameCycle x a :=
    (cov a).elim inc (fun h => xy.trans (inc h))
  refine ⟨?_,fun i _ j _ => (all i).symm.trans (all j)⟩
  rw [coe_univ]
  exact (σ * swap x y).bijective.bijOn_univ

/-- **Triangle of repairs.** If the first switch gives a full circuit,
exactly one of the other two switches does. The third input belongs
to exactly one of the two orbits before repair. -/
theorem triangle_cycle_iff (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : (σ * swap x y).IsCycleOn (univ : Finset α)) :
    (σ * swap x z).IsCycleOn (univ : Finset α) ↔
      ¬ (σ * swap y z).IsCycleOn (univ : Finset α) := by
  have sep := separate_of_repaired hxy h
  have cov := orbits_of_repaired h
  constructor
  · intro h₁ h₂
    exact (cov z).elim (separate_of_repaired hxz h₁) (separate_of_repaired hyz h₂)
  · intro neg
    rcases cov z with h₁ | h₂
    · exfalso
      apply neg
      apply full_of_separate (fun he => sep (h₁.trans he.symm))
      exact fun a => (cov a).elim (fun ha => Or.inr (h₁.symm.trans ha)) Or.inl
    · apply full_of_separate (fun he => sep (he.trans h₂.symm))
      exact fun a => (cov a).imp_right (fun ha => h₂.symm.trans ha)

end SymFun.HookRibbon.Circular.Tours
