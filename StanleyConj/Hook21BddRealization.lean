import StanleyConj.Hook21BddChoice

/-!
# Integral lifts of rational cone coordinates

We use the simultaneous minima from §4 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026) to implement the integrality argument of §6.
The common total and the projection determine the entire balanced
vector. Any integral linear functional on that vector is consequently
the same rational combination of its values on the full generators.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset Subdivision

variable {m n : ℕ}

/-- The projected coordinates, the two costs and balance record the
full vector `p` and first exponent `t` of an integral lift. -/
structure Realizes (x : Index m → ℚ) (p : Demands (m+1)) (t : ℤ) : Prop where
  /-- The row and column sums agree. -/
  balanced : Balanced p
  /-- The coefficients represent the interior demands. -/
  projection : project m x = rational m (trim m p)
  /-- The edge cost records the exponent of `β`. -/
  first : price cost x = (t : ℚ)
  /-- The total equals the difference of the two costs. -/
  second_eq : price second x = (t : ℚ) - total p

variable {x y : Index m → ℚ} {p q : Demands (m+1)} {t u : ℤ}

/-- An integer multiplicity vector realizes its ordinary sum. -/
theorem realizes_coeffs (k : Index m → ℕ) :
    Realizes (coeffs k) (∑ i, k i • vector i) (∑ i, (k i : ℤ) * cost i) := by
  obtain ⟨ha, hb, hc⟩ := coeffs_spec k rfl rfl
  exact ⟨(feasible_sum k univ).1, ha, hb, by rwa [Int.cast_sub] at hc⟩

/-- A single ray is realized at the original integral label. -/
theorem realizes_atom (i : Index m) : Realizes (atom i) (vector i) (cost i) := by
  exact ⟨(feasible_vector i).1, project_atom i, price_atom _ i, by simp [second]⟩

/-- An integral lift is uniquely determined by its coefficients. -/
theorem Realizes.unique (h : Realizes x p t) (k : Realizes x q u) : p = q ∧ t = u := by
  have he : t = u := by exact_mod_cast h.first.symm.trans k.first
  subst u
  have ht : total p = total q := by
    exact_mod_cast sub_right_inj.mp (h.second_eq.symm.trans k.second_eq)
  exact ⟨balanced_ext h.balanced k.balanced
    (rational_injective _ (h.projection.symm.trans k.projection)) ht, rfl⟩

/-- Adding two lifts adds their integral demands and first exponents. -/
theorem Realizes.add (h : Realizes x p t) (k : Realizes y q u) :
    Realizes (x+y) (p+q) (t+u) := by
  refine ⟨balanced_add h.balanced k.balanced, ?_, ?_, ?_⟩
  · rw [map_add, h.projection, k.projection, map_add, map_add]
  · rw [map_add, h.first, k.first, Int.cast_add]
  · rw [map_add, h.second_eq, k.second_eq, total_add, Int.cast_add, Int.cast_add]
    ring

/-- Subtracting one lift from another subtracts their integral data.
Nonnegative coefficients are needed only for the subsequent cone test. -/
theorem Realizes.sub (h : Realizes x p t) (k : Realizes y q u) :
    Realizes (x-y) (p-q) (t-u) := by
  refine ⟨(balanced_sub p k.balanced).mpr h.balanced, ?_, ?_, ?_⟩
  · rw [map_sub, h.projection, k.projection, map_sub, map_sub]
  · rw [map_sub, h.first, k.first, Int.cast_sub]
  · have he : total (p-q) = total p - total q := by simp [total, sum_sub_distrib]
    rw [map_sub, h.second_eq, k.second_eq, he, Int.cast_sub, Int.cast_sub]
    ring

/-- Clearing denominators scales the entire lift by the same factor. -/
theorem Realizes.scale (h : Realizes x p t) (a : ℕ) :
    Realizes ((a : ℚ) • x) (a • p) (a * t) := by
  have hb : Balanced (a • p) := by
    simp only [Balanced, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ← smul_sum]
    rw [show (∑ i, p.1 i) = ∑ i, p.2 i from h.balanced]
  refine ⟨hb, ?_, ?_, ?_⟩
  · rw [map_smul, h.projection, map_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
  · rw [map_smul, h.first, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  · rw [map_smul, h.second_eq, smul_eq_mul, total_nsmul, mul_sub]
    push_cast
    rfl

/-- Every integral linear functional on the lifted lattice agrees
with the rational combination of its values on the generators. This
applies in particular to both physical monomial exponents. -/
theorem Realizes.evaluate (h : Realizes x p t) (hx : 0 ≤ x) (f : Demands (m+1) →+ ℤ) :
    price (fun i => f (vector i)) x = (f p : ℚ) := by
  obtain ⟨a, ha, k, hk⟩ := clear_nonneg hx
  have hs := h.scale a
  rw [← hk] at hs
  have he := congrArg f (hs.unique (realizes_coeffs k)).1
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  apply mul_left_cancel₀ ha'
  rw [← smul_eq_mul, ← map_smul, ← hk]
  rw [map_nsmul, map_sum] at he
  simp only [map_nsmul] at he
  simp only [nsmul_eq_mul] at he
  rw [price, Fintype.linearCombination_apply]
  simpa only [coeffs, smul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_sum] using
    congrArg (Int.cast : ℤ → ℚ) he.symm

/-- A minimizing representation realizes the graph value, and every
integral lift on a minimizing support is on the graph. -/
theorem realizes_iff {x : Index (m+1) → ℚ} {p : Demands (m+2)}
    (h : Optimal (project (m+1)) (objective m) x) :
    Realizes x p t ↔ Balanced p ∧ project (m+1) x = rational (m+1) (trim (m+1) p) ∧
      total p = target (interior m p) ∧ t = (interior m p).data.T := by
  constructor
  · intro hr
    obtain ⟨q, hq, hb, ht, _⟩ := exists_lift (trim (m+1) p)
    have hp : project (m+1) x = rational (m+1) (trim (m+1) q) := by
      rw [hq, hr.projection]
    obtain ⟨ha, hc⟩ := minimizing_costs hb ht h hp
    have hs : Realizes x q (interior m q).data.T := ⟨hb, hp, ha, hc⟩
    obtain ⟨rfl, rfl⟩ := hr.unique hs
    exact ⟨hb, hp, ht, rfl⟩
  · rintro ⟨hb, hp, ht, rfl⟩
    obtain ⟨ha, hc⟩ := minimizing_costs hb ht h hp
    exact ⟨hb, hp, ha, hc⟩

end UnionCorr.Zeta.HookFan.Lattice
