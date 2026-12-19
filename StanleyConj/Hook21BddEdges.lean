import StanleyConj.Hook21BddSeries

/-!
# The coefficients of the weighted integrand

This is the passage between (6) and (7) of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026),
§3. Multiply the full-path array by the edge factors
`W`, leaving the vertex denominators in their geometric expansions.
The mixed endpoint difference then gives the product of independent
one-variable coefficients. The calculation is finite at every list of
demands. It is valid over an arbitrary field for `β ≠ 0, 1`.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Path

variable {K : Type*} [Field K]

/-- Coefficient of `1/(1-1/w)` in the expansion in nonpositive powers. -/
def vertexTail (K : Type*) [Field K] (x : ℤ) : K := if x ≤ 0 then 1 else 0

/-- Coefficient of `(1-β w)/(1-1/w)` in the same expansion. -/
def weightedVertex (β : K) (x : ℤ) : K := vertexTail K x - β * vertexTail K (x - 1)

/-- The only positive exponent of a weighted vertex is one. Its coefficient
is `-β`, and all nonpositive exponents have coefficient `1-β`. -/
theorem weightedVertex_eq (β : K) (x : ℤ) :
    weightedVertex β x = if x ≤ 0 then 1 - β else if x = 1 then -β else 0 := by
  unfold weightedVertex vertexTail
  split_ifs <;> first | omega | ring

/-- Multiply by `1-β w₀ w₁` and fix the first demand. At the last vertex
there is no remaining edge. -/
def edgeFactor (β : K) (f : List ℤ → K) (x : ℤ) : List ℤ → K
  | [] => f [x]
  | y :: r => f (x :: y :: r) - β * f ((x - 1) :: (y - 1) :: r)

/-- Coefficient after multiplication by the full edge denominator `W`. -/
def clearEdges (β : K) (f : List ℤ → K) : List ℤ → K
  | [] => f []
  | x :: r => clearEdges β (edgeFactor β f x) r

/-- Clearing the first edge leaves the first vertex tail and a factor
`1-β w₁` multiplying the shorter path. -/
theorem edgeFactor_full {β : K} (hβ : β ≠ 0) (x y : ℤ) (r : List ℤ) :
    edgeFactor β (fullSeries β) x (y :: r) =
      vertexTail K x * reducedSeries β (y :: r) := by
  simp only [edgeFactor, reducedSeries, fullSeries, optimum, List.tail_cons, vertexTail]
  generalize optimum r = t
  generalize optimum r.tail = u
  split
  · rw [one_mul, max_eq_left (show x + t ≤ max t (y + u) by omega),
      max_eq_left (show x - 1 + t ≤ max t (y - 1 + u) by omega)]
  · rw [zero_mul, show max (max t (y + u)) (x + t) =
        1 + max (max t (y - 1 + u)) (x - 1 + t) by omega,
      zpow_add₀ hβ 1, zpow_one, sub_self]

/-- A vertex with the numerator factor already present contributes its
weighted geometric coefficient after clearing the edge. -/
private theorem edgeFactor_reduced {β : K} (hβ : β ≠ 0) (x y : ℤ) (r : List ℤ) :
    edgeFactor β (reducedSeries β) x (y :: r) =
      weightedVertex β x * reducedSeries β (y :: r) := by
  have he : edgeFactor β (reducedSeries β) x (y :: r) =
      edgeFactor β (fullSeries β) x (y :: r) -
        β * edgeFactor β (fullSeries β) (x - 1) (y :: r) := by
    simp only [edgeFactor, reducedSeries]
    ring
  rw [he, edgeFactor_full hβ, edgeFactor_full hβ, weightedVertex]
  ring

/-- The last vertex contributes `1-β` times its unweighted tail. -/
private theorem reduced_last {β : K} (hβ : β ≠ 0) (x : ℤ) :
    reducedSeries β [x] = (1 - β) * vertexTail K x := by
  simp only [reducedSeries, fullSeries, optimum, List.tail_nil, add_zero, vertexTail]
  split
  · rw [max_eq_left (show x ≤ 0 by omega), max_eq_left (show x - 1 ≤ 0 by omega),
      zpow_zero, mul_one, mul_one]
  · have hp : β ^ x = β * β ^ (x - 1) := by
      calc
        _ = β ^ (1 + (x - 1)) := by rw [show (1 : ℤ) + (x - 1) = x by omega]
        _ = _ := by rw [zpow_add₀ hβ, zpow_one]
    rw [max_eq_right (show 0 ≤ x by omega), max_eq_right (show 0 ≤ x - 1 by omega),
      hp, sub_self, mul_zero]

/-- A common scalar commutes with all edge differences on nonempty lists. -/
theorem clearEdges_scale (β c : K) (f g : List ℤ → K)
    (h : ∀ y r, f (y :: r) = c * g (y :: r)) (x : ℤ) (r : List ℤ) :
    clearEdges β f (x :: r) = c * clearEdges β g (x :: r) := by
  induction r generalizing x f g with
  | nil => rw [clearEdges, clearEdges, edgeFactor, h]; rfl
  | cons y r ih =>
    rw [clearEdges, clearEdges]
    refine ih _ _ ?_ _
    intro z s
    simp only [edgeFactor, h]
    ring

/-- The shorter path has weighted vertices except at its final endpoint. -/
private theorem clearEdges_reduced {β : K} (hβ : β ≠ 0) (r : List ℤ) (l : ℤ) :
    clearEdges β (reducedSeries β) (r ++ [l]) =
      (r.map (weightedVertex β)).prod * ((1 - β) * vertexTail K l) := by
  induction r with
  | nil => simp [clearEdges, edgeFactor, reduced_last hβ]
  | cons x r ih =>
    have h (y : ℤ) (s : List ℤ) :
        clearEdges β (edgeFactor β (reducedSeries β) x) (y :: s) =
          weightedVertex β x * clearEdges β (reducedSeries β) (y :: s) :=
      clearEdges_scale _ _ _ _ (edgeFactor_reduced hβ x) _ _
    rw [List.cons_append, clearEdges, List.map_cons, List.prod_cons, mul_assoc, ← ih]
    cases r <;> exact h _ _

/-- The full series times `W` has two unweighted endpoint tails and one
weighted vertex factor for each interior demand. -/
theorem fullSeries_mul_edges {β : K} (hβ : β ≠ 0) (l r : ℤ) (s : List ℤ) :
    clearEdges β (fullSeries β) (r :: (s ++ [l])) =
      vertexTail K r * ((s.map (weightedVertex β)).prod * ((1 - β) * vertexTail K l)) := by
  rw [clearEdges, ← clearEdges_reduced hβ]
  cases s <;> exact clearEdges_scale _ _ _ _ (edgeFactor_full hβ r) _ _

/-- The coefficient obtained by multiplying first by the edges and then
by the normalized endpoint factors of (7). -/
def weightedCoefficient (β : K) (l r : ℤ) (s : List ℤ) : K :=
  let f := fun (i j : ℤ) => clearEdges β (fullSeries β) ((r - j) :: (s ++ [l - i]))
  (f 0 0 - β * f 1 0 - β * f 0 1 + β ^ 2 * f 1 1) / (1 - β) ^ 2

/-- Coefficient form of the integrand in (7) after multiplying through
by `W`. Its factors are now independent over the full list of vertices,
so the constant term selects equal totals on the two sides. -/
theorem weightedCoefficient_eq {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) (l r : ℤ) (s : List ℤ) :
    weightedCoefficient β l r s =
      ((r :: (s ++ [l])).map (weightedVertex β)).prod / (1 - β) := by
  simp only [weightedCoefficient, fullSeries_mul_edges hβ, sub_zero, List.map_cons,
    List.map_append, List.map_nil, List.prod_cons, List.prod_append, List.prod_nil, mul_one]
  rw [weightedVertex, weightedVertex]
  have he : 1 - β ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

end UnionCorr.Zeta.HookFan.Path
