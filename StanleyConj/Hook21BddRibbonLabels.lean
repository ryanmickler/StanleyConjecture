import StanleyConj.Hook21BddRibbonNodes

/-!
# Balanced cone expansion at every physical ribbon specialization

We realize the signed labels of Codex, `bdd_hook_fan.md` §2, (1)–(3) at
the independent component ratios of `bdd_hook_ribbons.md` §4 (`52e4bc7`,
13 December 2026). The missing corner is replaced by the pivot, whose
ordinary hook is `βD`.

The prefix `Hook21Bdd` places this module in the family layer, because it imports the
`Hook21Bdd*` path modules. Its results hold for every hook input.
-/

noncomputable section

namespace SymFun.HookRibbon.Path

open UnionCorr.Zeta.HookFan UnionCorr.Zeta.HookFan.Lattice Finset

local notation "β" => macQ / macT

variable {m : ℕ} {X Y : Fin (m+1) → QQt}

/-- Ordinary square hook, with the upper triangle reversed. -/
def squareHook (X Y : Fin (m+1) → QQt) (ij : Fin (m+1) × Fin (m+1)) : QQt :=
  if ij.2 ≤ ij.1 then X ij.2 / Y ij.1 else Y ij.1 / X ij.2

/-- Ordinary hook at every path label, with the pivot in the corner. -/
def hook (X Y : Fin (m+1) → QQt) : Index m → QQt
  | .inl ij => if ij = corner m then pivotHook X Y else squareHook X Y ij
  | .inr (.inl i) => evenHook X Y i
  | .inr (.inr i) => oddHook X Y i

/-- The exponents and reversal flags required for the physical path. -/
def Labels (X Y : Fin (m+1) → QQt) (z : Index m → Label) : Prop :=
  ∀ i, (z i).h = hook X Y i ∧ ((z i).negative = true ↔ weight i < 0)

variable (h : PhysicalNodes (m+1) X Y) {z : Index m → Label}

include h in
/-- All ordinary labels give nonconstant monomials with natural exponents. -/
theorem hook_proper (i : Index m) : Proper (hook X Y i) := by
  rcases i with ⟨i,j⟩ | i | i
  · simp only [hook, squareHook]
    split
    · exact pivot_proper h
    · split
      next hij => exact lower h hij
      next hij => exact upper h (lt_of_not_ge hij)
  · exact even_proper h i
  · exact odd_proper h i

include h in
/-- Choose exponents independently for each ordinary hook. Labels are
indexed by rays, so coincident characters need no special treatment. -/
theorem labels_exist : ∃ z, Labels X Y z := by
  choose a b he using fun i => (hook_proper h i).1
  exact ⟨fun i => ⟨a i, b i, decide (weight i < 0)⟩, fun i => ⟨(he i).symm, by simp⟩⟩

/-- The signed character uses the ordinary hook or its inverse according
to the weight of the generator. -/
theorem Labels.character (hz : Labels X Y z) (i : Index m) :
    (z i).character = if weight i < 0 then (hook X Y i)⁻¹ else hook X Y i := by
  simp only [Label.character, (hz i).1, (hz i).2]

include h in
/-- No signed ray character is one. -/
theorem character_ne (hz : Labels X Y z) (i : Index m) : 1 - (z i).character ≠ 0 := by
  rw [hz.character]
  split
  · rw [ne_eq, sub_eq_zero, eq_comm, inv_eq_one, eq_comm, ← sub_eq_zero]
    exact (hook_proper h i).2
  · exact (hook_proper h i).2

include h in
/-- The value of every ray is its signed hook character, including
the pivot of cost `m` and the two kinds of edges of cost one. -/
theorem ray_value (hz : Labels X Y z) (i : Index m) :
    Ribbon.value (row X Y) (col X) (vector i) (cost i) = (z i).character := by
  have hx (i) : row X Y i ≠ 0 := div_ne_zero (h.X_ne_zero _) (h.Y_ne_zero _)
  have hy (i) : col X i ≠ 0 := div_ne_zero (h.X_ne_zero _) (h.X_ne_zero _)
  rw [hz.character, Ribbon.value]
  rcases i with ⟨i,j⟩ | i | j
  · by_cases hc : (i,j) = corner m
    · rw [vector, cost, ite_eq_left hc, ite_eq_left hc, zpow_natCast, mul_comm]
      change pivot β (row X Y) (col X) = _
      rw [pivot_eq h, weight, ite_eq_left hc, ite_eq_left (by omega), hook, ite_eq_left hc]
    · rw [vector, cost, ite_eq_right hc, ite_eq_right hc, zpow_zero, mul_one,
        weight, ite_eq_right hc, hook, ite_eq_right hc, squareHook]
      simp [demandWeight, squareVec, pairVec, unit, Pi.single_apply]
      rw [square h]
      split_ifs <;> first | rfl | omega | rw [inv_div]
  · rw [vector, evenVec, pairVec, weight_add hx hy, weight_unit, weight_unit, cost, zpow_one,
      weight, ite_eq_left (by decide), hook, evenHook]
    change ((row X Y i)⁻¹ * (col X i)⁻¹) * β = _
    rw [← mul_inv, square h, inv_div, inv_div]
    ring
  · rw [vector, oddVec, pairVec, weight_add hx hy, weight_unit, weight_unit, cost, zpow_one,
      weight, ite_eq_right (by decide), hook, oddHook]
    rw [mul_comm (node _ _ _)⁻¹]
    change ((row X Y j.castSucc)⁻¹ * (col X j.succ)⁻¹) * β = _
    rw [← mul_inv, square h, inv_div]
    ring

include h in
/-- The path denominator is the product of the inverted even hook
binomials and the ordinary odd hook binomials. -/
theorem edges :
    edgeProduct β (row X Y) (col X) (full m) =
      (∏ i, (1 - (evenHook X Y i)⁻¹)) * ∏ i, (1 - oddHook X Y i) := by
  have hx (i) : row X Y i ≠ 0 := div_ne_zero (h.X_ne_zero _) (h.Y_ne_zero _)
  have hy (i) : col X i ≠ 0 := div_ne_zero (h.X_ne_zero _) (h.X_ne_zero _)
  rw [edgeProduct_full hx hy]
  simp only [edge, square h, evenHook, oddHook, inv_div, div_div_eq_mul_div]

include h in
/-- No path edge has trivial character. -/
theorem edges_ne : edgeProduct β (row X Y) (col X) (full m) ≠ 0 := by
  rw [edges h]
  refine mul_ne_zero (prod_ne_zero_iff.mpr ?_) (prod_ne_zero_iff.mpr fun i _ => (odd_proper h i).2)
  intro i _
  rw [ne_eq, sub_eq_zero, eq_comm, inv_eq_one, eq_comm, ← sub_eq_zero]
  exact (even_proper h i).2

/-- For two or more components the path series has a balanced finite
expansion for every physical ribbon specialization. -/
theorem windowExpansion {X Y : Fin (m+2) → QQt} (h : PhysicalNodes (m+2) X Y) :
    ∃ z, Labels X Y z ∧ Nonempty (ConeSum (m+1) z (Ribbon.series (row X Y) (col X))) := by
  obtain ⟨z,hz⟩ := labels_exist h
  obtain ⟨hi,hj⟩ := injective_nodes h
  obtain ⟨ha,hb⟩ := laurent_nodes h
  refine ⟨z, hz, Ribbon.cone hi hj
    (fun i => div_ne_zero (h.X_ne_zero _) (h.Y_ne_zero _))
    (fun i => div_ne_zero (h.X_ne_zero _) (h.X_ne_zero _))
    (no_poles h) ?_ (edges_ne h) (ray_value h hz) (character_ne h hz)
    (fun i => (hz i).2) ha hb⟩
  rw [pivot_eq h, ne_eq, sub_eq_zero, eq_comm, inv_eq_one, eq_comm, ← sub_eq_zero]
  exact (pivot_proper h).2

end SymFun.HookRibbon.Path
