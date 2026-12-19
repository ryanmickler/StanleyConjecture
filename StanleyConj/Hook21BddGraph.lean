import StanleyConj.Hook21BddPivot

/-!
# Identifying the lattice sum of the hook path

We prove the rational identity of §3, (2) and (4), in our
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), whenever the array in (4)
has a rational sum in the finite-difference sense. In §§4–6 a partition
into half-open cones supplies this existence and the sign counts.

Instead of computing the rational sum of the endpoint array first, we
start with the total provided by a decomposition of (4). The final
difference and both exact-cover corrections then give a rational sum
of the endpoint array. The equal-degree calculation determines its
value and hence the original total.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

open Finset

variable {K : Type*} [Field K] {m n : ℕ}

/-- Displacement of the missing corner `A_{m0}`. It decreases the two
endpoint demands by one without changing the interior. -/
def cornerShift (n : ℕ) : Demands (n + 1) := ends n (-1) (-1)

/-- The missing corner preserves the balance constraint. -/
theorem balanced_corner (n : ℕ) : Balanced (cornerShift n) := by
  simp [Balanced, cornerShift, ends, Pi.single_apply]

/-- The monomial of the missing corner is `τ = ξ_m C_0`. -/
theorem weight_corner (x y : Fin (n + 1) → K) :
    demandWeight x y (cornerShift n) = x (Fin.last n) * y 0 := by
  simp only [demandWeight, cornerShift, ends]
  rw [prod_eq_single (Fin.last n), prod_eq_single (0 : Fin (n + 1))]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The shift by `τ` changes the index of the endpoint sequence from
`δ` to `δ+1` in the coefficient of the difference. -/
theorem total_corner (p : Demands (n + 1)) :
    total (p - cornerShift n) = total p + 1 := by
  simp [total, cornerShift, ends, sum_sub_distrib, Pi.single_apply]

/-- For a path of interior demands `r`, the unique total of the full
demand vector in (4) is `T(r) - E(r)`. -/
def target (r : Path) : ℤ := r.data.T - r.data.e + r.data.g

/-- Unweighted coefficient of the single lift in (4), with `β` fixed.
The operator `weighted` imposes balance and includes the node monomial. -/
def graphArray (β : K) (p : Demands (m + 2)) : K :=
  if total p = target (interior m p) then β ^ (interior m p).data.T else 0

/-- The sequence before the final difference, indexed on the lattice of
all demands. -/
def before (β : K) (p : Demands (m + 2)) : K :=
  (interior m p).beforeDifference β (total p)

/-- Multiplication by `1-τ` leaves just the unique lift over every
interior demand vector. -/
theorem graph_difference {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) :
    difference (cornerShift (m + 1)) 1 (before β) = graphArray β := by
  funext p
  rw [difference, one_mul, before, before, total_corner, cornerShift, interior_ends,
    Path.single_coefficient _ hβ h1]
  rfl

/-- The sequence before the final difference is the endpoint product,
minus the even-edge contribution and plus the pivot contribution. -/
theorem weighted_before {β : K} (hβ : β ≠ 0) (x y : Fin (m + 2) → K) :
    weighted x y (before β) = fun p =>
      weighted x y (endpointArray β) p - weighted x y (evenArray β) p +
        weighted x y (pivotArray β) p := by
  funext p
  simp only [weighted]
  split
  next hp =>
    rw [endpointArray_eq hβ p hp, before, Path.beforeDifference, evenArray, pivotArray, total]
    ring
  next => ring

/-- Any rational sum of the single-lift array determines a rational
sum of the endpoint array, by undoing the last difference and the two
corrections. -/
theorem endpoint_of_graph {β a : K} {x y : Fin (m + 2) → K}
    (hβ : β ≠ 0) (h1 : β ≠ 1) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (ht : 1 - x (Fin.last _) * y 0 ≠ 0) (hp : 1 - pivot β x y ≠ 0)
    (hw : edgeProduct β x y (full (m + 1)) ≠ 0)
    (h : HasTotal (weighted x y (graphArray β)) a) :
    HasTotal (weighted x y (endpointArray β))
      (a / (1 - x (Fin.last _) * y 0) +
        evenProduct β x y / (1 - β) * (edgeProduct β x y (full (m + 1)))⁻¹ -
        pivot β x y * (1 - evenProduct β x y) / (1 - pivot β x y) *
          (edgeProduct β x y (full (m + 1)))⁻¹) := by
  have hpre : HasTotal (weighted x y (before β)) (a / (1 - x (Fin.last _) * y 0)) := by
    apply HasTotal.clear (cornerShift (m + 1)) _ ht
    have he := weighted_difference hx hy (balanced_corner (m + 1)) 1 (before β)
    rw [graph_difference hβ h1, weight_corner, one_mul] at he
    rw [← he, mul_div_cancel₀ _ ht]
    exact h
  have hs := (hpre.add (even_total hx hy hβ hw)).sub (pivot_total hx hy hβ hw hp)
  rw [weighted_before hβ] at hs
  convert hs using 1
  funext p
  ring

/-- Equation (4) implies the precise rational expression (2). In other
words, every rational total of the single-lift array is the stated path
series. The proof uses only finite differences and finite sums on fibers.
No analytic specialization is needed. -/
theorem graph_total {β a : K} {x y : Fin (m + 2) → K}
    (hβ : β ≠ 0) (h1 : β ≠ 1) (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0)
    (hp : 1 - pivot β x y ≠ 0) (hw : edgeProduct β x y (full (m + 1)) ≠ 0)
    (h : HasTotal (weighted x y (graphArray β)) a) :
    a = (1 - x (Fin.last _) * y 0) / edgeProduct β x y (full (m + 1)) *
      (-evenProduct β x y * (β ^ (m + 1) * gMacF (m + 2) x y β⁻¹) +
        pivot β x y * (1 - evenProduct β x y) / (1 - pivot β x y)) := by
  have ht := hxy (Fin.last _) 0
  have hj' := endpoint_of_graph hβ h1 hx hy ht hp hw h
  have he := endpoint_total hβ h1 hi hj hx hy hxy hj'
  generalize edgeProduct β x y (full (m + 1)) = W at hw he ⊢
  generalize 1 - x (Fin.last _) * y 0 = t at ht he ⊢
  generalize evenProduct β x y / (1 - β) = b at he
  generalize pivot β x y * (1 - evenProduct β x y) / (1 - pivot β x y) = c at he ⊢
  generalize β ^ (m + 1) * gMacF (m + 2) x y β⁻¹ = g at he ⊢
  field_simp at he ⊢
  linear_combination he

end UnionCorr.Zeta.HookFan.Lattice
