import StanleyConj.Hook21BddLift
import StanleyConj.Hook21BddOptimal

/-!
# Rational combinations of the projected hook labels

In §4 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), the projected
columns span all demands by nonnegative combinations. Clearing the
denominators of the coefficients transfers both integer cost bounds to
rational representations of an integer demand.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {I : Type*} [Fintype I] {m n : ℕ}

/-- A finite family of rationals admits a common positive denominator. -/
theorem clear_rational (x : I → ℚ) :
    ∃ a : ℕ, 0 < a ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = a * x i := by
  let a := ∏ i, (x i).den
  have ha : 0 < a := prod_pos (fun i _ => (x i).den_pos)
  have hd (i : I) : (x i).den ∣ a := dvd_prod_of_mem _ (mem_univ i)
  choose k hk using hd
  refine ⟨a, ha, fun i => (k i : ℤ) * (x i).num, fun i => ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, hk i, Nat.cast_mul]
  have he : ((x i).num : ℚ) = (x i).den * x i :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (x i).den_ne_zero)).mp (x i).num_div_den |>.trans
      (mul_comm _ _)
  rw [he]
  ring

/-- Embed the two sides of an integer demand in the rational vertex
space. We use the vertex type for both coordinates of a basis vector. -/
def rational (n : ℕ) : Demands n →+ (Vertex n → ℚ) where
  toFun p i := coord p i
  map_zero' := by ext i; cases i <;> simp [coord]
  map_add' p q := by ext i; simp [coord_add]

/-- The rational embedding remembers every integer coordinate. -/
theorem rational_injective (n : ℕ) : Function.Injective (rational n) := by
  intro p q h
  ext i
  · simpa [rational, coord] using congrFun h (.inl i)
  · simpa [rational, coord] using congrFun h (.inr i)

/-- Every rational demand has a positive integral multiple. -/
theorem integral_multiple (r : Vertex m → ℚ) :
    ∃ a : ℕ, 0 < a ∧ ∃ p, rational m p = (a : ℚ) • r := by
  obtain ⟨a, ha, z, hz⟩ := clear_rational r
  refine ⟨a, ha, (fun i => z (.inl i), fun i => z (.inr i)), ?_⟩
  ext i
  cases i <;> exact hz _

/-- The projected column of a label in rational coordinates. -/
def ray (i : Index m) := rational m (trim m (vector i))

/-- Linear combination of the projected columns. -/
def project (m : ℕ) : (Index m → ℚ) →ₗ[ℚ] (Vertex m → ℚ) :=
  Fintype.linearCombination ℚ ray

/-- The second cost measures the difference between first cost and
common total. It is negative on the pivot. -/
def second (i : Index m) : ℤ := cost i - total (vector i)

/-- Evaluate an integral price function on rational coefficients. -/
def price (f : I → ℤ) : (I → ℚ) →ₗ[ℚ] ℚ :=
  Fintype.linearCombination ℚ (fun i => (f i : ℚ))

/-- Interpret a multiplicity vector as rational coefficients. -/
def coeffs (k : I → ℕ) : I → ℚ := fun i => k i

omit [Fintype I] in
/-- Multiplicities are nonnegative. -/
theorem coeffs_nonneg (k : I → ℕ) : 0 ≤ coeffs k := by intro i; exact Nat.cast_nonneg _

/-- Clearing the denominators in a nonnegative rational representation
gives integer multiplicities. -/
theorem clear_nonneg {x : I → ℚ} (hx : 0 ≤ x) :
    ∃ a : ℕ, 0 < a ∧ ∃ k : I → ℕ, coeffs k = (a : ℚ) • x := by
  obtain ⟨a, ha, z, hz⟩ := clear_rational x
  refine ⟨a, ha, fun i => (z i).toNat, ?_⟩
  ext i
  have hi : 0 ≤ z i := by
    have : (0 : ℚ) ≤ z i := (hz i).symm ▸ mul_nonneg (Nat.cast_nonneg a) (hx i)
    exact_mod_cast this
  change ((z i).toNat : ℚ) = (a : ℚ) * x i
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hi, hz]

/-- The two prices and the projection commute with the passage to
rational coefficients. -/
theorem coeffs_spec (k : Index m → ℕ) {p t}
    (hp : (∑ i, k i • vector i) = p) (ht : (∑ i, (k i : ℤ) * cost i) = t) :
    project m (coeffs k) = rational m (trim m p) ∧
    price cost (coeffs k) = (t : ℚ) ∧
    price second (coeffs k) = ((t - total p : ℤ) : ℚ) := by
  subst p t
  have he : total (∑ i, k i • vector i) = ∑ i, (k i : ℤ) * total (vector i) := by
    let f : Demands (m+1) →+ ℤ := ⟨⟨total, by simp [total]⟩, total_add⟩
    exact (map_sum f _ _).trans (sum_congr rfl fun i _ => total_nsmul _ _)
  rw [he]
  constructor
  · simp only [project, Fintype.linearCombination_apply, coeffs, ray, map_sum, map_nsmul,
      Nat.cast_smul_eq_nsmul]
  · simp [price, Fintype.linearCombination_apply, coeffs, second, mul_sub, sum_sub_distrib]

/-- The projected hook columns generate every rational demand by
nonnegative coefficients, for every nonempty interior path. -/
theorem project_surjective (r : Vertex (m+1) → ℚ) :
    ∃ x, 0 ≤ x ∧ project (m+1) x = r := by
  obtain ⟨a, ha, q, hq⟩ := integral_multiple r
  obtain ⟨p, hp, _, _, k, hk, ht⟩ := exists_lift q
  have he := (coeffs_spec k hk ht).1
  rw [hp, hq] at he
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  refine ⟨(a : ℚ)⁻¹ • coeffs k, fun i =>
    mul_nonneg (inv_nonneg.mpr ha'.le) (coeffs_nonneg k i), ?_⟩
  rw [map_smul, he, inv_smul_smul₀ ha'.ne']

/-- The primary objective combines the two costs with positive weights.
Its value on the pivot is `2m - 1`, positive for a nonempty interior. -/
def primary (m : ℕ) : (Index m → ℚ) →ₗ[ℚ] ℚ := 2 • price cost + price second

/-- The primary objective gives the stated linear combination of the
costs. -/
theorem primary_apply (x : Index m → ℚ) :
    primary m x = 2 * price cost x + price second x := by simp [primary, two_mul]

/-- The simultaneous lower bounds extend to every nonnegative rational
representation of the same integral demand. -/
theorem rational_bounds {p : Demands (m+2)} {x : Index (m+1) → ℚ}
    (hp : total p = target (interior m p)) (hx : 0 ≤ x)
    (h : project (m+1) x = rational (m+1) (trim (m+1) p)) :
    ((interior m p).data.T : ℚ) ≤ price cost x ∧
    ((interior m p).data.T : ℚ) - total p ≤ price second x := by
  obtain ⟨a, ha, k, hk⟩ := clear_nonneg hx
  obtain ⟨he, ht, hs⟩ := coeffs_spec k rfl rfl
  rw [hk, map_smul, h, Nat.cast_smul_eq_nsmul, ← map_nsmul] at he
  have hr := rational_injective _ he.symm
  obtain ⟨hl, hu⟩ := scaled_bounds hp (show Represents _ _ _ from ⟨k, rfl, rfl⟩) hr
  rw [hk, map_smul, smul_eq_mul] at ht hs
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  constructor
  · apply le_of_mul_le_mul_left _ ha'
    rw [ht]
    exact_mod_cast hl
  · apply le_of_mul_le_mul_left _ ha'
    rw [hs]
    exact_mod_cast hu

/-- Minimizing the primary form forces both cost equalities for the
chosen integral lift, irrespective of the tie breaking. -/
theorem optimal_costs {p : Demands (m+2)} {x : Index (m+1) → ℚ}
    (hb : Balanced p) (hp : total p = target (interior m p)) (hx : 0 ≤ x)
    (h : project (m+1) x = rational (m+1) (trim (m+1) p))
    (hm : ∀ y, 0 ≤ y → project (m+1) y = project (m+1) x → primary (m+1) x ≤ primary (m+1) y) :
    price cost x = ((interior m p).data.T : ℚ) ∧
    price second x = ((interior m p).data.T : ℚ) - total p := by
  obtain ⟨k, hk, ht⟩ := attain hb hp
  obtain ⟨he, ht', hs⟩ := coeffs_spec k hk ht
  have hi := hm _ (coeffs_nonneg k) (he.trans h.symm)
  rw [primary_apply, primary_apply, ht', hs, Int.cast_sub] at hi
  obtain ⟨hl, hu⟩ := rational_bounds hp hx h
  constructor <;> linarith

end UnionCorr.Zeta.HookFan.Lattice
