import StanleyConj.Hook21BddOrder

/-!
# Rational sum of the two endpoint differences

This proves the value in equation (7) of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026),
§3, for any rational sum of the endpoint array.
The lattice and list descriptions agree vertex by vertex. The product
of all edge differences commutes with the two endpoint shifts. The
resulting independent vertex coefficients have the total proved by
the equal-degree comparison in `Hook21BddFiber`.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Lattice

variable {K : Type*} [Field K] {m n : ℕ}

/-- Translation by specified left and right endpoint demands. -/
def ends (n : ℕ) (i j : ℤ) : Demands (n + 1) :=
  (Pi.single (Fin.last n) j, Pi.single 0 i)

/-- Endpoint translations do not affect any interior demand. -/
theorem interior_ends (p : Demands (m + 2)) (i j : ℤ) :
    interior m (p - ends (m + 1) i j) = interior m p := by
  suffices he : ∀ q : Demands (m + 2),
      (∀ k : Fin (m + 1), q.1 k.castSucc = p.1 k.castSucc) →
      (∀ k : Fin (m + 1), q.2 k.succ = p.2 k.succ) → interior m q = interior m p by
    apply he
    · intro k
      simp [ends]
    · intro k
      simp [ends]
  intro q hu hv
  induction m with
  | zero =>
    rw [interior, interior]
    exact congrArg₂ Path.pair (hu 0) (hv 0)
  | succ m ih =>
    rw [interior, interior, hu]
    congr 1
    · exact ih _ _ (fun k => hu k.castSucc) (fun k => hv k.castSucc)
    · exact hv (Fin.last _)

/-- Reading a translated vector subtracts `i` and `j` only at the two
endpoints of the full list. -/
theorem read_ends (p : Demands (m + 2)) (i j : ℤ) :
    read (full (m + 1)) (p - ends (m + 1) i j) =
      (p.1 (Fin.last _) - j) :: ((interior m p).vertices ++ [p.2 0 - i]) := by
  rw [read_full, interior_ends]
  simp [ends]

/-- The normalized mixed endpoint difference for a general lattice array.
The two shifts lower the demands at the first and last vertices. -/
def mixed (β : K) (f : Demands (n + 1) → K) (p : Demands (n + 1)) : K :=
  (f (p - ends n 0 0) - β * f (p - ends n 1 0) - β * f (p - ends n 0 1) +
    β ^ 2 * f (p - ends n 1 1)) / (1 - β) ^ 2

/-- Express a mixed difference as two linear combinations to commute it
with the product of the edge differences. -/
private theorem mixed_linear (β : K) (f : Demands (n + 1) → K) :
    mixed β f = fun p =>
      (1 / (1 - β) ^ 2) * (1 * f (p - ends n 0 0) + (-β) * f (p - ends n 1 0)) +
      (-β / (1 - β) ^ 2) * (1 * f (p - ends n 0 1) + (-β) * f (p - ends n 1 1)) := by
  funext p
  rw [mixed]
  ring

/-- Including the endpoint numerators and clearing the edge denominator
may be done in either order. -/
theorem reduce_mixed (β : K) (l : List (Vertex (n + 1))) (f : Demands (n + 1) → K)
    (p : Demands (n + 1)) :
    reduce β l (mixed β f) p = mixed β (reduce β l f) p := by
  rw [mixed_linear, mixed_linear]
  simp only [reduce_linear, reduce_translate]

/-- The independent maximum array on the full path. -/
def maximumArray (β : K) (p : Demands (m + 2)) : K :=
  Path.fullSeries β (read (full (m + 1)) p)

/-- The endpoint array `J` before imposing balance and including the
vertex monomial. -/
def endpointArray (β : K) : Demands (m + 2) → K := mixed β (maximumArray β)

/-- The unweighted endpoint array agrees with the mixed difference in
the coefficient formula (8) at every balanced vector. -/
theorem endpointArray_eq {β : K} (hβ : β ≠ 0) (p : Demands (m + 2)) (hp : Balanced p) :
    endpointArray β p = (interior m p).endpoint β (∑ i, p.1 i) := by
  have hs := sums_order (m := m + 1) p id id
  rw [← full, read_full] at hs
  have h := Path.endpointProduct_eq (interior m p) hβ (∑ i, p.1 i) (p.2 0)
    (p.1 (Fin.last _)) (by rw [hs]; exact sub_eq_zero.mpr hp) (by rw [hs]; exact hp.symm)
  rw [← h]
  simp only [endpointArray, mixed, maximumArray, read_ends, Path.endpointProduct]

/-- Multiplication by every edge binomial produces the independent
vertex factors, with the single scalar `1/(1-β)` from (7). -/
theorem reduce_endpoint {β : K} (hβ : β ≠ 0) (h1 : β ≠ 1) (p : Demands (m + 2)) :
    reduce β (full (m + 1)) (endpointArray β) p =
      ((∏ i, Path.weightedVertex β (p.1 i)) * ∏ i, Path.weightedVertex β (p.2 i)) / (1 - β) := by
  have h := Path.weightedCoefficient_eq hβ h1 (p.2 0) (p.1 (Fin.last _)) (interior m p).vertices
  rw [← read_full] at h
  have hc (q : Demands (m + 2)) : reduce β (full (m + 1)) (maximumArray β) q =
      Path.clearEdges β (Path.fullSeries β) (read (full (m + 1)) q) :=
    reduce_read _ _ (full_nodup _) _ _
  simp only [endpointArray, reduce_mixed, mixed, hc, read_ends]
  unfold Path.weightedCoefficient at h
  rw [h, full, read_prod]
  rfl

/-- Equation (7) with the denominator `W` multiplied through. If the
weighted endpoint array has rational sum `a`, its value is forced by
the equal-degree comparison. -/
theorem endpoint_total {β a : K} {x y : Fin (m + 2) → K}
    (hβ : β ≠ 0) (h1 : β ≠ 1) (hi : Function.Injective x) (hj : Function.Injective y)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0) (hxy : ∀ i j, 1 - x i * y j ≠ 0)
    (h : HasTotal (weighted x y (endpointArray β)) a) :
    edgeProduct β x y (full (m + 1)) * a = evenProduct β x y / (1 - β) -
      evenProduct β x y * (β ^ (m + 1) * gMacF (m + 2) x y β⁻¹) := by
  have hr := total_reduce hx hy β (full (m + 1)) (order_alternates _ _) h
  have he : weighted x y (reduce β (full (m + 1)) (endpointArray β)) = vertexArray β x y := by
    funext p
    simp only [weighted, vertexArray, reduce_endpoint hβ h1]
  rw [he] at hr
  exact vertexArray_value hβ h1 hi hj hx hy hxy hr

end UnionCorr.Zeta.HookFan.Lattice
