import Mathlib.Data.List.Induction
import StanleyConj.Hook21BddPath

/-!
# The second cost of the hook path under a uniform shift

This is a discrete alternative to the dual linear forms in our
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §4. At an integer shift `j`
the endpoint excess `e(r-j)` is discretely convex. It is zero exactly
for `j ≤ hi-lo` by the exact-cover criterion. Thereafter each step
increases it by at least one. This bounds the contribution of any
number of pivots to the second cost.
-/

namespace UnionCorr.Zeta.HookFan.Path

/-- Independent maxima are subadditive. More generally, a pointwise
upper bound by a sum bounds the independent maximum by the sum of the
two separate maxima. -/
theorem optimum_map_le_add {I : Type*} (l : List I) (f g h : I → ℤ)
    (hle : ∀ i ∈ l, h i ≤ f i + g i) :
    optimum (l.map h) ≤ optimum (l.map f) + optimum (l.map g) := by
  induction l using List.twoStepInduction with
  | nil => simp [optimum]
  | singleton x =>
    have := hle x (by simp)
    simp only [List.map_cons, List.map_nil, optimum, List.tail_nil]
    omega
  | cons_cons x y l ih₁ ih₂ =>
    have hx := hle x (by simp)
    have ha := ih₁ fun i hi => hle i (by simp [hi])
    have hb := ih₂ y fun i hi => hle i (by simp [hi])
    simp only [List.map_cons] at *
    rw [optimum.eq_2 (h x), optimum.eq_2 (f x), optimum.eq_2 (g x)]
    simp only [List.tail_cons]
    omega

/-- The independent maximum of a list changes convexly when every
demand is decreased by the same integer. -/
theorem optimum_midpoint (l : List ℤ) (j : ℤ) :
    2 * optimum (l.map fun x => x - j) ≤
      optimum (l.map fun x => x - (j - 1)) + optimum (l.map fun x => x - (j + 1)) := by
  induction l using List.twoStepInduction with
  | nil => simp [optimum]
  | singleton x =>
    simp only [List.map_cons, List.map_nil, optimum, List.tail_nil]
    omega
  | cons_cons x y l ih₁ ih₂ =>
    specialize ih₂ y
    simp only [List.map_cons] at *
    rw [optimum.eq_2 (x - j), optimum.eq_2 (x - (j - 1)), optimum.eq_2 (x - (j + 1))]
    simp only [List.tail_cons]
    omega

/-- All four demand lists commute with uniform shifts. The two endpoint
deletions used for `e` are the tail and `deleteLeft`. -/
theorem shift_vertices (p : Path) (j : ℤ) :
    (shift j p).vertices = p.vertices.map (fun x => x - j) ∧
    (shift j p).deleteLeft = p.deleteLeft.map (fun x => x - j) := by
  induction p with
  | pair x y => exact ⟨rfl, rfl⟩
  | snoc p x y ih =>
    simp only [shift, vertices, deleteLeft, List.map_cons, ih.1, ih.2, and_self]

/-- The two endpoint excesses are the shifted maxima less their
respective alternating sums, which depend linearly on the shift. -/
theorem shifted_excess (p : Path) (j : ℤ) :
    (shift j p).data.e =
      max (optimum (p.deleteLeft.map (fun x => x - j)) - (p.data.V - p.pairs * j))
        (optimum (p.vertices.tail.map (fun x => x - j)) - (p.data.U - p.pairs * j)) := by
  obtain ⟨_, hl, hr, _⟩ := data_optima (shift j p)
  obtain ⟨_, _, hu, hv⟩ := shift_data p j
  rw [Data.e, Data.a, Data.c, hl, hr, hu, hv, (shift_vertices p j).1,
    (shift_vertices p j).2]
  cases p.vertices <;> rfl

/-- Discrete convexity of the maximum of the two endpoint excesses. -/
theorem excess_midpoint (p : Path) (j : ℤ) :
    2 * (shift j p).data.e ≤ (shift (j - 1) p).data.e + (shift (j + 1) p).data.e := by
  have hl := optimum_midpoint p.deleteLeft j
  have hr := optimum_midpoint p.vertices.tail j
  rw [shifted_excess, shifted_excess, shifted_excess]
  simp only [mul_sub, mul_add, mul_one]
  omega

/-- The endpoint excess is always nonnegative. -/
theorem excess_nonneg (p : Path) : 0 ≤ p.data.e := by
  have h := p.identities.1
  unfold Data.e Data.a
  omega

/-- The exact-cover criterion determines the whole zero interval of
the shifted excess, including negative shifts. -/
theorem shifted_excess_zero (p : Path) (j : ℤ) :
    (shift j p).data.e = 0 ↔ j ≤ p.data.hi - p.data.lo := by
  obtain ⟨hl, hr, he, _, _⟩ := (shift j p).identities
  obtain ⟨ha, hb, _⟩ := shift_data p j
  unfold Data.e Data.a Data.c
  omega

/-- Once the exact-cover interval is empty, every new unit of shift
increases the excess by at least one. -/
theorem strict_shift (p : Path) (j : ℤ) (hj : p.data.hi - p.data.lo ≤ j) :
    (shift j p).data.e + 1 ≤ (shift (j + 1) p).data.e := by
  by_cases h : j = p.data.hi - p.data.lo
  · have h₀ := (shifted_excess_zero p j).mpr (by omega)
    have hn := mt (shifted_excess_zero p (j + 1)).mp (by omega)
    have := excess_nonneg (shift (j + 1) p)
    omega
  have ih := strict_shift p (j - 1) (by omega)
  rw [sub_add_cancel] at ih
  have := excess_midpoint p j
  omega
termination_by (j - (p.data.hi - p.data.lo)).toNat
decreasing_by omega

/-- Shifting by zero preserves the path. -/
theorem shift_zero (p : Path) : shift 0 p = p := by
  induction p with
  | pair x y => simp [shift]
  | snoc p x y ih => simp [shift, ih]

/-- The second cost in (4) is `e-g`. Removing `j` pivots forces the
remaining excess to be at least this cost plus `j`. -/
theorem pivot_lower (p : Path) (j : ℕ) :
    p.data.e - p.data.g + j ≤ (shift j p).data.e := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, shift_zero, Data.g]
    omega
  | succ j ih =>
    rw [Nat.cast_succ]
    by_cases hj : p.data.hi - p.data.lo ≤ j
    · have := strict_shift p j hj
      omega
    · have hg : 0 < p.data.g := by unfold Data.g; omega
      have he := excess_eq_zero_of_gap p hg
      have := excess_nonneg (shift (j + 1) p)
      unfold Data.g
      omega

/-- A constant nonnegative demand on a path of `2m` vertices has
independent maximum `mj`, also after deleting one endpoint. -/
theorem optimum_constant_pairs (p : Path) (j : ℕ) :
    optimum (p.vertices.map fun _ => (j : ℤ)) = p.pairs * j ∧
    optimum (p.vertices.tail.map fun _ => (j : ℤ)) = p.pairs * j := by
  induction p with
  | pair x y =>
    simp only [vertices, pairs, List.map_cons, List.map_nil, List.tail_cons, optimum,
      List.tail_nil, Nat.cast_one, one_mul]
    omega
  | snoc p x y ih =>
    obtain ⟨h, h'⟩ := ih
    have ht : (p.vertices.map fun _ => (j : ℤ)).tail =
        p.vertices.tail.map (fun _ => (j : ℤ)) := by cases p.vertices <;> rfl
    simp only [vertices, pairs, List.map_cons, List.tail_cons, optimum, ht, h, h',
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    omega

/-- Restoring `j` pivot copies can increase the independent maximum by at
most their first cost. -/
theorem pivot_first (p : Path) (j : ℕ) :
    p.data.T ≤ (shift j p).data.T + p.pairs * j := by
  have h := optimum_map_le_add p.vertices (fun i => i - j) (fun _ => (j : ℤ))
    id (fun i _ => by simp)
  rw [List.map_id, (optimum_constant_pairs p j).1, ← (shift_vertices p j).1,
    ← (data_optima p).1, ← (data_optima _).1] at h
  exact h

/-- Scaling all demands by the same nonnegative integer. -/
def dilate (a : ℕ) : Path → Path
  | pair x y => pair (a * x) (a * y)
  | snoc p x y => snoc (dilate a p) (a * x) (a * y)

/-- Scale the eight statistics of a path by a nonnegative integer. -/
def Data.dilate (a : ℕ) (d : Data) : Data :=
  ⟨a * d.T, a * d.L, a * d.R, a * d.LR, a * d.U, a * d.V, a * d.lo, a * d.hi⟩

/-- All maxima and interval endpoints are homogeneous. This lets us
clear denominators when comparing a rational combination of labels to
the path costs of an integral demand. -/
theorem data_dilate (p : Path) (a : ℕ) : (dilate a p).data = p.data.dilate a := by
  have ha : (0 : ℤ) ≤ a := by omega
  induction p with
  | pair x y =>
    simp only [dilate, data, initial, Data.dilate, mul_max_of_nonneg _ _ ha,
      mul_sub, mul_zero]
  | snoc p x y ih =>
    simp only [dilate, data, ih, Data.dilate, Data.extend, mul_max_of_nonneg _ _ ha,
      mul_min_of_nonneg _ _ ha, mul_add, mul_sub]

/-- The second cost is homogeneous, including when the pivot term makes
it negative. -/
theorem second_dilate (p : Path) (a : ℕ) :
    (dilate a p).data.e - (dilate a p).data.g = a * (p.data.e - p.data.g) := by
  have ha : (0 : ℤ) ≤ a := by omega
  simp only [data_dilate, Data.dilate, Data.e, Data.a, Data.c, Data.g,
    mul_max_of_nonneg _ _ ha, mul_sub, mul_zero]

end UnionCorr.Zeta.HookFan.Path
