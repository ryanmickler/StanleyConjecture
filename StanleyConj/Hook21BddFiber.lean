import StanleyConj.Hook21BddDegreeTotal
import StanleyConj.Hook21BddProject

/-!
# Equal totals as a projection of the two demand vectors

In the comparison of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3,
the constant term selects equal totals on the two sides. We prove that
the weighted vertex array has finite support on every such fiber and
that summing it over the fiber gives the marked product coefficient.
This links the full list of vertex factors to the rational residue sum
without specializing an infinite power series.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan

open Function Finset PowerSeries

/-- The two lists of demands in order of increasing node index.
The coordinates are the demands at `uᵢ` and `vⱼ`, respectively. -/
abbrev Demands (n : ℕ) := (Fin n → ℤ) × (Fin n → ℤ)

namespace Degree

variable {K : Type*} [Field K] {n : ℕ}

/-- Common degree on a side of the path when each demand `pᵢ` is
replaced by `1-pᵢ`. -/
def index (u : Fin n → ℤ) : ℤ := n - ∑ i, u i

/-- The vertex demands corresponding to a weak composition of the
degree. The composition is stored as a finitely supported function. -/
def demand (d : Fin n →₀ ℕ) (i : Fin n) : ℤ := 1 - d i

/-- A demand vector uniquely determines the original composition. -/
theorem demand_injective : Injective (demand (n := n)) := by
  intro a b h
  ext i
  have hi := congrFun h i
  unfold demand at hi
  omega

/-- The sum of the parts in the composition recovers the degree. -/
theorem index_demand (d : Fin n →₀ ℕ) : index (demand d) = ∑ i, (d i : ℤ) := by
  simp [index, demand, sum_sub_distrib]

/-- Vertex weights on one side, including one minus sign and an extra
power of the node so that the ordinary degree is `1-pᵢ`. -/
def sideTerm (β : K) (x : Fin n → K) (u : Fin n → ℤ) : K :=
  ∏ i, -Path.weightedVertex β (u i) * x i ^ (1 - u i)

/-- At a given common degree all nonzero terms are indexed by a finite
set of weak compositions. -/
theorem side_support (β : K) (x : Fin n → K) (a : ℤ) :
    support (fiberArray index (sideTerm β x) a) ⊆
      ((finsuppAntidiag univ a.toNat).image demand : Finset (Fin n → ℤ)) := by
  intro u hu
  simp only [mem_support, fiberArray, ne_eq, ite_eq_right_iff, not_forall] at hu
  obtain ⟨ha, ht⟩ := hu
  have hb (i : Fin n) : u i ≤ 1 := by
    by_contra h
    apply ht
    exact prod_eq_zero (mem_univ i) (by
      rw [Path.weightedVertex_eq, if_neg (by omega), if_neg (by omega), neg_zero, zero_mul])
  let d := Finsupp.equivFunOnFinite.symm (fun i => (1 - u i).toNat)
  have he : demand d = u := by
    funext i
    change 1 - ((1 - u i).toNat : ℤ) = u i
    have := hb i
    omega
  refine mem_image.mpr ⟨d, mem_finsuppAntidiag.mpr ⟨?_, subset_univ _⟩, he⟩
  have hi := index_demand d
  rw [he, ha, ← Nat.cast_sum] at hi
  rw [hi, Int.toNat_natCast]

/-- All terms vanish at negative degree. -/
private theorem side_negative (β : K) (x : Fin n → K) (a : ℤ) (ha : a < 0) :
    fiberArray index (sideTerm β x) a = 0 := by
  funext u
  by_contra h
  obtain ⟨d, _, rfl⟩ := mem_image.mp (side_support β x a (show u ∈ _ from h))
  have hi : index (demand d) ≠ a := by
    rw [index_demand, ← Nat.cast_sum]
    omega
  exact h (if_neg hi)

/-- The coefficient of a side series is the sum over all original demands
of the given degree. -/
theorem project_side (β : K) (x : Fin n → K) :
    project index (sideTerm β x) = array (side β x) := by
  funext a
  rw [array, project]
  split
  next h => rw [side_negative β x a h]; simp
  next h =>
    rw [finsum_eq_sum_of_support_subset _ (side_support β x a), sum_image demand_injective.injOn,
      side, coeff_prod]
    apply sum_congr rfl
    intro d hd
    have he : index (demand d) = a := by
      rw [index_demand, ← Nat.cast_sum, (mem_finsuppAntidiag.mp hd).1,
        Int.toNat_of_nonneg (by omega)]
    rw [fiberArray, if_pos he, sideTerm]
    apply prod_congr rfl
    intro i _
    rw [factor_coeff, demand, sub_sub_cancel, zpow_natCast]

/-- The two sides contribute independent factors on the fiber where
both degrees equal `a`. -/
def diagonal (β : K) (x y : Fin n → K) (p : Demands n) : K :=
  if index p.1 = index p.2 then sideTerm β x p.1 * sideTerm β y p.2 else 0

/-- Project along the degree of the first side. On the diagonal this
also fixes the degree of the second side. -/
def degree (p : Demands n) : ℤ := index p.1

/-- A fixed-degree fiber of the diagonal array is a product of the two
side fibers. -/
theorem diagonal_fiber (β : K) (x y : Fin n → K) (a : ℤ) (p : Demands n) :
    fiberArray degree (diagonal β x y) a p =
      fiberArray index (sideTerm β x) a p.1 * fiberArray index (sideTerm β y) a p.2 := by
  unfold fiberArray degree diagonal
  split_ifs <;> first | rfl | simp_all

/-- The product of the two finite sets of weak compositions bounds the
support of a degree fiber. -/
theorem diagonal_support (β : K) (x y : Fin n → K) (a : ℤ) :
    let s : Finset (Fin n → ℤ) := (finsuppAntidiag univ a.toNat).image demand
    support (fiberArray degree (diagonal β x y) a) ⊆ ↑(s ×ˢ s) := by
  intro s p hp
  rw [mem_support, diagonal_fiber] at hp
  exact mem_product.mpr ⟨side_support β x a (left_ne_zero_of_mul hp),
    side_support β y a (right_ne_zero_of_mul hp)⟩

/-- Every fiber contributing to the equal-degree series is finite. -/
theorem diagonal_finite (β : K) (x y : Fin n → K) :
    FiniteFibers degree (diagonal β x y) :=
  fun a => (Finset.finite_toSet _).subset (diagonal_support β x y a)

/-- The marked product of power series is the projection of the balanced
array of all vertex factors. -/
theorem project_diagonal (β : K) (x y : Fin n → K) :
    project degree (diagonal β x y) = array (matched β x y) := by
  funext a
  have he : array (matched β x y) a = array (side β x) a * array (side β y) a := by
    simp only [matched, array, coeff_mk]
    split <;> simp
  rw [he, ← project_side, ← project_side, project, project, project,
    finsum_eq_sum_of_support_subset _ (diagonal_support β x y a),
    finsum_eq_sum_of_support_subset _ (side_support β x a),
    finsum_eq_sum_of_support_subset _ (side_support β y a),
    Finset.sum_product, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => diagonal_fiber β x y a (i,j)

/-- A rational total for the diagonal vertex array must equal the
Macdonald residue. The existence of a total on the original lattice
is required here, since the projection alone does not prove existence. -/
theorem diagonal_value {m : ℕ} {β a : K} {x y : Fin (m + 1) → K}
    (hβ : β ≠ 0) (hi : Injective x) (hj : Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0)
    (h : HasTotal (diagonal β x y) a) :
    a = β ^ (m + 1) * (1 - (1 - β) * (β ^ m * gMacF (m + 1) x y β⁻¹)) := by
  have hp (p v : Demands (m + 1)) :
      degree (p - v) = degree p - (-(∑ i, v.1 i)) := by
    simp only [degree, index, Prod.fst_sub, Pi.sub_apply, sum_sub_distrib]
    omega
  have ht := h.project_eq (L := fun v => -(∑ i, v.1 i)) (diagonal_finite β x y) hp
  rw [project_diagonal] at ht
  exact ht.unique (matched_value hβ hi hj hx hy hxy)

end Degree

variable {K : Type*} [Field K] {n : ℕ}

/-- The constant term in the auxiliary variable requires equal total
demands on the two sides. -/
def Balanced (p : Demands n) : Prop := ∑ i, p.1 i = ∑ i, p.2 i

/-- The monomial contributed by the vertex weights when the auxiliary
variable has exponent zero. -/
def demandWeight (x y : Fin n → K) (p : Demands n) : K :=
  (∏ i, x i ^ (-p.1 i)) * ∏ i, y i ^ (-p.2 i)

/-- The array of coefficients of the weighted integrand in (7), already
restricted to equal totals and including the physical monomials. -/
def vertexArray (β : K) (x y : Fin n → K) (p : Demands n) : K := by
  classical
  exact if Balanced p then demandWeight x y p *
    (((∏ i, Path.weightedVertex β (p.1 i)) * ∏ i, Path.weightedVertex β (p.2 i)) / (1 - β))
    else 0

/-- On each side the change to nonnegative exponents reverses one sign
and multiplies by one copy of the node per vertex. -/
private theorem sideTerm_eq (β : K) {x : Fin n → K} (hx : ∀ i, x i ≠ 0) (u : Fin n → ℤ) :
    Degree.sideTerm β x u = (-1 : K) ^ n * (∏ i, x i) *
      (∏ i, x i ^ (-u i)) * ∏ i, Path.weightedVertex β (u i) := by
  rw [Degree.sideTerm, ← Fin.prod_const n (-1 : K), ← prod_mul_distrib,
    ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [sub_eq_add_neg, zpow_add₀ (hx i), zpow_one]
  ring

/-- The two sets of `n` signs cancel. The normalization relating the
weighted array to the marked series is constant across all demands. -/
theorem diagonal_eq_scaled {β : K} {x y : Fin n → K}
    (h1 : β ≠ 1) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) :
    Degree.diagonal β x y =
      fun p => ((1 - β) * ∏ i, x i * y i) * vertexArray β x y p := by
  classical
  funext p
  have hb : Degree.index p.1 = Degree.index p.2 ↔ Balanced p := by
    simp [Degree.index, Balanced]
  rw [Degree.diagonal, vertexArray, if_congr hb rfl rfl]
  split
  · rw [sideTerm_eq β hx, sideTerm_eq β hy, prod_mul_distrib, demandWeight]
    have he : 1 - β ≠ 0 := sub_ne_zero.mpr h1.symm
    have hsgn : (-1 : K) ^ n * (-1) ^ n = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    field_simp
    linear_combination ((∏ i, x i) * (∏ i, y i) * (∏ i, x i ^ (-p.1 i)) *
      (∏ i, y i ^ (-p.2 i)) * (∏ i, Path.weightedVertex β (p.1 i)) *
      (∏ i, Path.weightedVertex β (p.2 i))) * hsgn
  · rw [mul_zero]

/-- Equation (7) for a rational sum of the full weighted vertex array.
The two sides are compared by summing over equal degrees with finite
fibers. The cone argument will supply existence of the rational total. -/
theorem vertexArray_value {m : ℕ} {β a : K} {x y : Fin (m + 1) → K}
    (hβ : β ≠ 0) (h1 : β ≠ 1) (hi : Injective x) (hj : Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0)
    (h : HasTotal (vertexArray β x y) a) :
    a = evenProduct β x y / (1 - β) -
      evenProduct β x y * (β ^ m * gMacF (m + 1) x y β⁻¹) := by
  have ht := h.scale ((1 - β) * ∏ i, x i * y i)
  rw [← diagonal_eq_scaled h1 hx hy] at ht
  have hv := Degree.diagonal_value hβ hi hj hx hy hxy ht
  have hp : (∏ i, x i * y i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (hx i) (hy i)
  have he : 1 - β ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [evenProduct, prod_div_distrib, Fin.prod_const]
  apply mul_left_cancel₀ (mul_ne_zero he hp)
  rw [hv]
  field_simp

end UnionCorr.Zeta.HookFan
