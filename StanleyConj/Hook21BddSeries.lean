import StanleyConj.Hook21BddEndpoint

/-!
# The full-path generating function and the endpoint differences

We prove equation (6) of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3,
coefficientwise after clearing its denominator. The coefficient at demands
`p` is `β ^ optimum p`. At the first vertex we apply the two factors
`1 - 1/w₀` and `1 - β w₀ w₁`. Their product gives zero unless the demand
there is zero. At zero it leaves the shorter path multiplied by `1 - β w₁`.
Iteration produces all the interior factors and the final scalar `1 - β`.

We also extract the constant term in the auxiliary variable at a fixed
interior demand and fixed total on each side. This gives the mixed
difference of (8). Neither operation requires an infinite sum in the
coefficient field. Identifying the constant term with the rational
residue sum of (7) is a separate step.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Path

variable {K : Type*} [Field K]

/-- The coefficient of the full-path series at a list of demands, listed
from the right endpoint to the left endpoint as in `Path.vertices`. -/
def fullSeries (β : K) (r : List ℤ) : K := β ^ optimum r

/-- Multiply a coefficient array by `1 - 1/w₀` and by the adjacent
edge factor `1 - β w₀ w₁` when the edge exists. Fixing the new first
demand `x` gives an array on the shorter path. -/
def firstFactors (β : K) (f : List ℤ → K) (x : ℤ) : List ℤ → K
  | [] => f [x] - f [x + 1]
  | y :: r => f (x :: y :: r) - f ((x + 1) :: y :: r) -
      β * (f ((x - 1) :: (y - 1) :: r) - f (x :: (y - 1) :: r))

/-- Coefficient after multiplying by the denominator of (6). Each vertex
and each adjacent pair is used once. -/
def clearPath (β : K) (f : List ℤ → K) : List ℤ → K
  | [] => f []
  | x :: r => clearPath β (firstFactors β f x) r

/-- The coefficient at demand `x` of the numerator factor `1 - β w`. -/
def linearCoeff (β : K) (x : ℤ) : K := if x = 0 then 1 else if x = 1 then -β else 0

/-- Coefficient of the numerator left after the first endpoint has been
removed. The terminal vertex contributes the constant `1 - β`. -/
def remainingNumerator (β : K) : List ℤ → K
  | [] => 1
  | [x] => if x = 0 then 1 - β else 0
  | x :: y :: r => linearCoeff β x * remainingNumerator β (y :: r)

/-- The shorter path series multiplied by `1 - β w₁`. Only the values on
nonempty lists are used. -/
def reducedSeries (β : K) : List ℤ → K
  | [] => 0
  | y :: r => fullSeries β (y :: r) - β * fullSeries β ((y - 1) :: r)

/-- The first vertex difference vanishes below the threshold at which
the maximum can use this vertex. Above it the exponent increases by one. -/
private theorem vertex_diff {β : K} (hβ : β ≠ 0) (x s t : ℤ) :
    β ^ max s (x + t) - β ^ max s (x + 1 + t) =
      if s ≤ x + t then (1 - β) * β ^ (x + t) else 0 := by
  split
  · rw [max_eq_right (by omega : s ≤ x + t), max_eq_right (by omega : s ≤ x + 1 + t),
      show x + 1 + t = x + t + 1 by omega, zpow_add₀ hβ (x + t) 1, zpow_one]
    ring
  · rw [max_eq_left (by omega : x + t ≤ s), max_eq_left (by omega : x + 1 + t ≤ s),
      sub_self]

/-- The edge factor cancels the vertex difference unless the demand is
zero and the next vertex can be omitted from a maximizing set. -/
theorem firstFactors_full {β : K} (hβ : β ≠ 0) (x y : ℤ) (r : List ℤ) :
    firstFactors β (fullSeries β) x (y :: r) =
      if x = 0 then reducedSeries β (y :: r) else 0 := by
  simp only [firstFactors, reducedSeries, fullSeries, optimum, List.tail_cons]
  rw [vertex_diff hβ, show x + optimum r = x - 1 + 1 + optimum r by omega]
  rw [vertex_diff hβ (x - 1), sub_add_cancel]
  generalize optimum r = t
  generalize optimum r.tail = u
  have hpow : β * ((1 - β) * β ^ (x - 1 + t)) = (1 - β) * β ^ (x + t) := by
    rw [show x + t = 1 + (x - 1 + t) by omega, zpow_add₀ hβ 1, zpow_one]
    ring
  by_cases hy : y + u ≤ t
  · rw [max_eq_left hy, max_eq_left (by omega : y - 1 + u ≤ t)]
    split_ifs <;> first | omega | rw [hpow, sub_self] | (subst x; simp; ring) | ring
  · rw [max_eq_right (by omega : t ≤ y + u), max_eq_right (by omega : t ≤ y - 1 + u)]
    have hp : β ^ (y + u) = β * β ^ (y - 1 + u) := by
      rw [show y + u = 1 + (y - 1 + u) by omega, zpow_add₀ hβ 1, zpow_one]
    rw [hp, sub_self, ite_self]
    split_ifs <;> first | omega | rw [hpow, sub_self] | ring

/-- At a nonterminal vertex the extra numerator factor becomes the
coefficient of `1 - β w₀` after the vertex and edge differences. -/
private theorem firstFactors_reduced {β : K} (hβ : β ≠ 0) (x y : ℤ) (r : List ℤ) :
    firstFactors β (reducedSeries β) x (y :: r) =
      linearCoeff β x * reducedSeries β (y :: r) := by
  have he : firstFactors β (reducedSeries β) x (y :: r) =
      firstFactors β (fullSeries β) x (y :: r) -
        β * firstFactors β (fullSeries β) (x - 1) (y :: r) := by
    simp only [firstFactors, reducedSeries, add_sub_cancel_right, sub_add_cancel]
    ring
  rw [he, firstFactors_full hβ, firstFactors_full hβ, linearCoeff]
  split_ifs <;> first | omega | ring

/-- At the last vertex the two differences give the constant `1 - β`. -/
private theorem terminal {β : K} (hβ : β ≠ 0) (x : ℤ) :
    firstFactors β (reducedSeries β) x [] = if x = 0 then 1 - β else 0 := by
  have he : firstFactors β (reducedSeries β) x [] =
      (β ^ max 0 (x + 0) - β ^ max 0 (x + 1 + 0)) -
        β * (β ^ max 0 (x - 1 + 0) - β ^ max 0 (x - 1 + 1 + 0)) := by
    simp only [firstFactors, reducedSeries, fullSeries, optimum, List.tail_nil,
      add_sub_cancel_right, sub_add_cancel]
    ring
  rw [he, vertex_diff hβ, vertex_diff hβ]
  have hp : β * ((1 - β) * β ^ (x - 1 + 0)) = (1 - β) * β ^ (x + 0) := by
    rw [show x + 0 = 1 + (x - 1 + 0) by omega, zpow_add₀ hβ 1, zpow_one]
    ring
  split_ifs <;> first | omega | rw [hp, sub_self] | (subst x; simp) | ring

/-- A common scalar on the coefficients of a fixed positive length factors
out of the cleared coefficient. Only nonempty lists need to agree. -/
private theorem clearPath_scale (β c : K) (f g : List ℤ → K)
    (h : ∀ y r, f (y :: r) = c * g (y :: r)) (x : ℤ) (r : List ℤ) :
    clearPath β f (x :: r) = c * clearPath β g (x :: r) := by
  induction r generalizing x f g with
  | nil =>
    simp only [clearPath, firstFactors, h]
    ring
  | cons y r ih =>
    rw [clearPath, clearPath]
    refine ih _ _ ?_ _
    intro z s
    simp only [firstFactors, h]
    ring

/-- After clearing the shorter path denominator, the extra factor on its
first vertex contributes exactly one numerator factor per vertex other
than the last. -/
private theorem clearPath_reduced {β : K} (hβ : β ≠ 0) (x : ℤ) (r : List ℤ) :
    clearPath β (reducedSeries β) (x :: r) = remainingNumerator β (x :: r) := by
  induction r generalizing x with
  | nil => rw [clearPath, clearPath, terminal hβ, remainingNumerator]
  | cons y r ih =>
    rw [clearPath, clearPath_scale β (linearCoeff β x) _ _ (firstFactors_reduced hβ x),
      ih, remainingNumerator]

/-- Equation (6) for every full path with at least two vertices. After
multiplication by all vertex and edge denominators, the endpoints have
demand zero, each interior coefficient is taken from `1 - β wᵢ`, and
the scalar is `1 - β`. This equality holds coefficientwise over any field. -/
theorem fullPath_series {β : K} (hβ : β ≠ 0) (x y : ℤ) (r : List ℤ) :
    clearPath β (fullSeries β) (x :: y :: r) =
      if x = 0 then remainingNumerator β (y :: r) else 0 := by
  rw [clearPath]
  have h : ∀ z s, firstFactors β (fullSeries β) x (z :: s) =
      (if x = 0 then 1 else 0 : K) * reducedSeries β (z :: s) := by
    intro z s
    rw [firstFactors_full hβ]
    split <;> simp
  rw [clearPath_scale β _ _ _ h, clearPath_reduced hβ]
  split <;> simp

/-- The sums of demands on the two sides of the path, beginning with the
side of the first entry. For the full path the two sides have weights
`uᵢ z` and `vⱼ/(τ z)`, respectively. -/
def sideSums : List ℤ → ℤ × ℤ
  | [] => (0, 0)
  | x :: s => (x + (sideSums s).2, (sideSums s).1)

/-- The interior contributes `U` and `V` to the two sums, with the right
endpoint on the first side and the left endpoint on the second. -/
theorem full_sides (p : Path) (l r : ℤ) :
    sideSums (r :: (p.vertices ++ [l])) = (r + p.data.U, l + p.data.V) := by
  have h : sideSums (p.vertices ++ [l]) = (l + p.data.V, p.data.U) := by
    induction p with
    | pair x y =>
      simp only [vertices, List.cons_append, List.nil_append, sideSums, data, initial,
        Prod.mk.injEq]
      omega
    | snoc p x y ih =>
      simp only [vertices, List.cons_append, sideSums, ih, data, Data.extend, Prod.mk.injEq]
      omega
  rw [sideSums, h]

/-- Under the substitution of §3, the exponents of the auxiliary variable
`z` and of `τ⁻¹` are the difference of the side sums and the second sum.
The coefficient at `z⁰ τ^(-δ)` therefore fixes both endpoint demands. -/
theorem constant_term_iff (p : Path) (δ l r : ℤ) :
    let s := sideSums (r :: (p.vertices ++ [l]))
    s.1 - s.2 = 0 ∧ s.2 = δ ↔ l = δ - p.data.V ∧ r = δ - p.data.U := by
  rw [full_sides]
  dsimp only
  omega

/-- Coefficient of the product of the full-path series by
`(1-β w₀)(1-β w_last)/(1-β)²`. Selecting the nonconstant term at an
endpoint decreases the demand used in the full series by one. -/
def endpointProduct (p : Path) (β : K) (l r : ℤ) : K :=
  let f := fun (i j : ℤ) => fullSeries β ((r - j) :: (p.vertices ++ [l - i]))
  (f 0 0 - β * f 1 0 - β * f 0 1 + β ^ 2 * f 1 1) / (1 - β) ^ 2

/-- Extract the constant term of the product at a single interior demand
and a single exponent of `τ⁻¹`. The endpoint maximum gives exactly (8).
Here `β` is held fixed before the substitution `β = b τ`. -/
theorem endpointProduct_eq (p : Path) {β : K} (hβ : β ≠ 0) (δ l r : ℤ)
    (hz : (sideSums (r :: (p.vertices ++ [l]))).1 -
      (sideSums (r :: (p.vertices ++ [l]))).2 = 0)
    (ht : (sideSums (r :: (p.vertices ++ [l]))).2 = δ) :
    p.endpointProduct β l r = p.endpoint β δ := by
  obtain ⟨rfl, rfl⟩ := (constant_term_iff p δ l r).mp ⟨hz, ht⟩
  simp only [endpointProduct, fullSeries, full_optimum, endpoint, zpow_add₀ hβ (1 : ℤ),
    zpow_add₀ hβ (2 : ℤ), pow_one, zpow_ofNat]

/-- The corrected constant term, computed directly from the full path
at the unique endpoint demands for `z⁰ τ^(-δ)`. -/
def correctedProduct (p : Path) (β : K) (δ : ℤ) : K :=
  p.endpointProduct β (δ - p.data.V) (δ - p.data.U) - p.evenTerm β δ + p.pivotTerm β δ

/-- The full-path endpoint product with the even-edge subtraction and
pivot correction agrees with the sequence used in the cancellation proof. -/
theorem correctedProduct_eq (p : Path) {β : K} (hβ : β ≠ 0) (δ : ℤ) :
    p.correctedProduct β δ = p.beforeDifference β δ := by
  obtain ⟨hz, ht⟩ := (constant_term_iff p δ _ _).mpr ⟨rfl, rfl⟩
  rw [correctedProduct, endpointProduct_eq p hβ δ _ _ hz ht, beforeDifference]

/-- Starting from the full-path coefficients of (6), the corrected
constant term times `1-τ` gives precisely the single exponent in (4).
The rational residue evaluation of (7) is independent of this calculation. -/
theorem fullPath_single_coefficient (p : Path) {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) (δ : ℤ) :
    p.correctedProduct β δ - p.correctedProduct β (δ + 1) =
      if δ = p.data.T - p.data.e + p.data.g then β ^ p.data.T else 0 := by
  rw [correctedProduct_eq p hβ, correctedProduct_eq p hβ, single_coefficient p hβ h1]

end UnionCorr.Zeta.HookFan.Path
