import StanleyConj.Hook21BddGraph
import StanleyConj.Hook21BddGreedy

/-!
# The two lower bounds for integer combinations of hook labels

We prove the lower bounds in §4 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). The full vector includes both endpoints. Its total `δ` is
the common sum of demands on each side. The costs are `t` and `t-δ`.
After removing all pivots at cost `m` each, the remaining full path
has independent maximum at most the remaining first cost. This one
inequality implies both desired bounds by the shift lemmas.
-/

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {m n : ℕ}

/-- Integer combination of the pivot vectors in full coordinates. -/
def uniform (n : ℕ) (a : ℤ) : Demands n := (fun _ => a, fun _ => a)

/-- A uniform displacement has equal side totals. -/
theorem balanced_uniform (n : ℕ) (a : ℤ) : Balanced (uniform n a) := rfl

/-- The uniform displacement with coefficient zero is zero. -/
theorem uniform_zero (n : ℕ) : uniform n 0 = 0 := rfl

/-- Uniform displacements add their coordinate values. -/
theorem uniform_add (n : ℕ) (a b : ℤ) : uniform n (a + b) = uniform n a + uniform n b := rfl

/-- The sum of two balanced vectors is balanced. -/
theorem balanced_add {p q : Demands n} (hp : Balanced p) (hq : Balanced q) : Balanced (p + q) := by
  simp only [Balanced, Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib] at *
  rw [hp, hq]

/-- The negative of a balanced vector is balanced. -/
theorem balanced_neg {p : Demands n} (hp : Balanced p) : Balanced (-p) := by
  simp only [Balanced, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, sum_neg_distrib] at *
  rw [hp]

/-- The row total is additive. -/
theorem total_add (p q : Demands n) : total (p + q) = total p + total q := by
  simp [total, sum_add_distrib]

/-- A displacement by `j` pivots adds `nj` to the common total. -/
theorem total_sub_uniform (p : Demands n) (j : ℤ) :
    total (p - uniform n j) = total p - n * j := by
  simp [total, uniform, sum_sub_distrib]

/-- Full-path independent maximum at the demand vector `p`. -/
def height (p : Demands (m + 1)) : ℤ := Path.optimum (read (full m) p)

/-- The full-path independent maximum is subadditive in the demands. -/
theorem height_add (p q : Demands (m + 1)) : height (p + q) ≤ height p + height q :=
  Path.optimum_map_le_add (full m) (coord p) (coord q) (coord (p + q))
    (fun i _ => le_of_eq (coord_add p q i))

/-- A vector decreasing only demands has first cost zero. -/
theorem height_nonpos {p : Demands (m + 1)} (hp : ∀ i, coord p i ≤ 0) : height p = 0 := by
  apply Path.optimum_nonpositive
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  exact hp i

/-- A feasible representation has equal endpoint totals. After removing
`j` copies of the pivot the remaining cost bounds the independent maximum
of the residual full path. -/
def Feasible (m : ℕ) (p : Demands (m + 1)) (t : ℤ) : Prop :=
  Balanced p ∧ ∃ j : ℕ, height (p - uniform (m + 1) j) ≤ t - m * (j : ℤ)

/-- A representation without any pivot gives a feasible vector. -/
theorem feasible_direct {p : Demands (m + 1)} {t : ℤ}
    (hp : Balanced p) (ht : height p ≤ t) : Feasible m p t :=
  ⟨hp, 0, by simpa only [Nat.cast_zero, uniform_zero, sub_zero, mul_zero]⟩

/-- Pivot counts, costs and demands all add. -/
theorem Feasible.add {p q : Demands (m + 1)} {t u : ℤ}
    (h : Feasible m p t) (k : Feasible m q u) : Feasible m (p + q) (t + u) := by
  obtain ⟨hp, j, hj⟩ := h
  obtain ⟨hq, l, hl⟩ := k
  refine ⟨balanced_add hp hq, j + l, ?_⟩
  rw [Nat.cast_add, uniform_add, add_sub_add_comm, mul_add, add_sub_add_comm]
  exact (height_add _ _).trans (add_le_add hj hl)

/-- At a balanced vector the full maximum is the four-term maximum
from the two endpoint choices, with neither endpoint lowered. -/
theorem height_eq {p : Demands (m + 2)} (hp : Balanced p) :
    height p = (interior m p).data.M (total p) 0 0 := by
  obtain ⟨hr, hl⟩ := endpoints p hp
  rw [height, read_full, hr, hl, total, ← Path.full_optimum, sub_zero, sub_zero]

/-- Omitting both endpoints bounds the interior maximum. Choosing one
endpoint gives the second bound in terms of the excess. -/
theorem height_bounds {p : Demands (m + 2)} (hp : Balanced p) :
    (interior m p).data.T ≤ height p ∧ total p + (interior m p).data.e ≤ height p := by
  rw [height_eq hp, Path.Data.M, Path.Data.e]
  omega

/-- The two cost bounds of §4 hold simultaneously for every feasible
representation. The pivot count can be arbitrary. -/
theorem Feasible.bounds {p : Demands (m + 2)} {t : ℤ} (h : Feasible (m + 1) p t) :
    (interior m p).data.T ≤ t ∧
    (interior m p).data.e - (interior m p).data.g ≤ t - total p := by
  obtain ⟨hp, j, hj⟩ := h
  have hq := (balanced_sub p (balanced_uniform _ (j : ℤ))).mpr hp
  obtain ⟨ha, hb⟩ := height_bounds hq
  have h₁ := Path.pivot_first (interior m p) j
  have h₂ := Path.pivot_lower (interior m p) j
  rw [pairs_interior] at h₁
  rw [total_sub_uniform] at hb
  have he : interior m (p - uniform (m + 2) j) = Path.shift j (interior m p) :=
    interior_shift p j
  rw [he] at ha hb
  rw [show (↑(m + 2 : ℕ) : ℤ) * j = (↑(m + 1 : ℕ) : ℤ) * j + j by
    push_cast; ring] at hb
  have hta := ha.trans hj
  have := hb.trans hj
  omega

end UnionCorr.Zeta.HookFan.Lattice
