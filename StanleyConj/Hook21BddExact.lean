import StanleyConj.Hook21BddEndpointTotal

/-!
# Exact covers on the full hook path

In the correction following (8) of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3, the reciprocal of `W` counts exact edge covers.
The demand at the first endpoint forces the first edge multiplicity.
We use this recursion both to identify the cover interval and to
compute the rational sum by binomial differences.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan

variable {K : Type*} [Field K] {m n : ℕ}

namespace Path

/-- Weighted exact covers of a full demand list. The first edge must be
used exactly `x` times, at cost `β^x`. A single remaining vertex must
have demand zero. -/
def exactArray (β : K) : List ℤ → K
  | [] => 1
  | [x] => if x = 0 then 1 else 0
  | x :: y :: s => if 0 ≤ x then β ^ x * exactArray β ((y - x) :: s) else 0
termination_by r => r.length

/-- Clearing the first edge forces its multiplicity to be zero. -/
private theorem edge_exact {β : K} (hβ : β ≠ 0) (x y : ℤ) (r : List ℤ) :
    edgeFactor β (exactArray β) x (y :: r) =
      (if x = 0 then 1 else 0) * exactArray β (y :: r) := by
  simp only [edgeFactor, exactArray,
    show y - 1 - (x - 1) = y - x by omega]
  by_cases hx : x = 0
  · subst x
    simp
  rw [if_neg hx, zero_mul]
  by_cases h : 0 ≤ x
  · have he : β * β ^ (x - 1) = β ^ x := by
      calc
        _ = β ^ (1 + (x - 1)) := by rw [zpow_add₀ hβ, zpow_one]
        _ = _ := by rw [show 1 + (x - 1) = x by omega]
    rw [if_pos h, if_pos (by omega : 0 ≤ x - 1), ← mul_assoc, he, sub_self]
  · rw [if_neg h, if_neg (by omega : ¬0 ≤ x - 1), mul_zero, sub_zero]

/-- Multiplying the exact cover array by all the edge differences gives
the unit mass at the all-zero list. -/
theorem clear_exact {β : K} (hβ : β ≠ 0) (r : List ℤ) :
    clearEdges β (exactArray β) r = if ∀ x ∈ r, x = 0 then 1 else 0 := by
  induction r with
  | nil => simp [clearEdges, exactArray]
  | cons x r ih =>
    cases r with
    | nil => simp [clearEdges, edgeFactor, exactArray]
    | cons y r =>
      rw [clearEdges, clearEdges_scale β _ _ _ (edge_exact hβ x), ih]
      by_cases hx : x = 0 <;> simp [hx]

/-- The full path admits an exact cover precisely when its two endpoints
and the left parameter fit the interval for the interior. In that case
the size of the cover is the sum of all demands on the column side. -/
theorem exact_interior {β : K} (hβ : β ≠ 0) (p : Path) (z w : ℤ) :
    exactArray β (w :: (p.vertices ++ [z])) =
      if p.data.lo ≤ z ∧ z ≤ p.data.hi ∧ w = z - p.data.U + p.data.V then
        β ^ (p.data.V + z) else 0 := by
  induction p generalizing w with
  | pair x y =>
    simp only [vertices, List.cons_append, List.nil_append, data, initial, exactArray]
    simp only [mul_ite, mul_zero, mul_one, ← zpow_add₀ hβ, ← ite_and]
    apply if_ctx_congr
    · omega
    · intro h; congr 1; omega
    · intro; rfl
  | snoc p x y ih =>
    rw [vertices, List.cons_append, List.cons_append, exactArray, exactArray, ih, data]
    simp only [Data.extend]
    simp only [mul_ite, mul_zero, ← zpow_add₀ hβ, ← ite_and]
    apply if_ctx_congr
    · omega
    · intro h; congr 1; omega
    · intro; rfl

end Path

namespace Lattice

/-- The unweighted exact-cover array of the full ordered lattice. -/
def covers (β : K) (p : Demands (n + 1)) : K := Path.exactArray β (read (full n) p)

/-- Every balanced full demand admits at most one exact cover. Its left
parameter is the common total minus the interior column sum. -/
theorem covers_eq {β : K} (hβ : β ≠ 0) (p : Demands (m + 2)) (hp : Balanced p) :
    covers β p =
      if (interior m p).data.lo ≤ p.2 0 ∧ p.2 0 ≤ (interior m p).data.hi then
        β ^ (∑ i, p.1 i) else 0 := by
  rw [covers, read_full, Path.exact_interior hβ]
  obtain ⟨hw, hz⟩ := endpoints p hp
  simp only [and_iff_left (show p.1 (Fin.last _) =
    p.2 0 - (interior m p).data.U + (interior m p).data.V by omega),
    show (interior m p).data.V + p.2 0 = ∑ i, p.1 i by omega]

/-- All demands vanish exactly when the path reading consists of zeros. -/
theorem read_full_zero (p : Demands (n + 1)) :
    (∀ x ∈ read (full n) p, x = 0) ↔ p = 0 := by
  simp only [read, List.forall_mem_map, mem_full, forall_const]
  constructor
  · intro h
    exact Prod.ext (funext fun i => h (.inl i)) (funext fun i => h (.inr i))
  · rintro rfl (i | i) <;> rfl

/-- The product of edge differences on the weighted cover series gives
a point mass at zero, with weight one. -/
theorem covers_reduced {β : K} (hβ : β ≠ 0) (x y : Fin (n+1) → K) :
    HasTotal (weighted x y (reduce β (full n) (covers β))) 1 := by
  have he (p : Demands (n + 1)) :
      reduce β (full n) (covers β) p = if p = 0 then 1 else 0 := by
    rw [show covers β = (fun p : Demands (n+1) => Path.exactArray β (read (full n) p)) from rfl,
      reduce_read _ _ (full_nodup _), Path.clear_exact hβ]
    exact if_congr (read_full_zero p) rfl rfl
  refine HasTotal.single 0 ?_ ?_
  · intro p hp
    simp [weighted, he, hp]
  · simp [weighted, Balanced, demandWeight, he]

/-- When the edge product is nonzero, a rational total after applying
the edge differences determines one for the original array. -/
theorem total_of_reduce {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (β : K) (l : List (Vertex n)) (hl : Alternates l) {f : Demands n → K} {a : K}
    (hw : edgeProduct β x y l ≠ 0)
    (h : HasTotal (weighted x y (reduce β l f)) (edgeProduct β x y l * a)) :
    HasTotal (weighted x y f) a := by
  induction l generalizing a f with
  | nil => simpa [edgeProduct, reduce] using h
  | cons i l ih =>
    cases l with
    | nil => simpa [edgeProduct, reduce] using h
    | cons j l =>
      rw [Alternates] at hl
      rw [edgeProduct] at hw
      rw [reduce, edgeProduct, mul_comm (1 - _), mul_assoc] at h
      apply HasTotal.clear _ _ (left_ne_zero_of_mul hw)
      rw [← weighted_difference hx hy hl.1]
      exact ih hl.2 (right_ne_zero_of_mul hw) h

/-- The weighted exact-cover array has rational total `1/W` whenever
no edge denominator vanishes. -/
theorem covers_total {x y : Fin (n+1) → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    {β : K} (hβ : β ≠ 0) (hw : edgeProduct β x y (full n) ≠ 0) :
    HasTotal (weighted x y (covers β)) (edgeProduct β x y (full n))⁻¹ := by
  apply total_of_reduce hx hy β (full n) (order_alternates _ _) hw
  rw [mul_inv_cancel₀ hw]
  exact covers_reduced hβ x y

end Lattice

end UnionCorr.Zeta.HookFan
