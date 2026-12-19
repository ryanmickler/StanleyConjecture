import StanleyConj.Hook21BddExact

/-!
# The two exact-cover corrections

We compute the two corrections after equation (8) in §3 of our
`notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). In full demand coordinates
`D` and `π` both translate by the all-ones vector. Their powers of
`β` differ by one. The pivot difference therefore reduces to the
difference of the two shifted cover arrays, and each rational sum
follows from the geometric denominator of the exact covers.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan

open Finset

variable {K : Type*} [Field K] {m n : ℕ}

/-- At a fixed total the pivot contributes exactly on the interval
obtained by excluding the least possible starting multiplicity. -/
theorem Path.pivotTerm_interval (p : Path) (β : K) (δ : ℤ) :
    p.pivotTerm β δ = if p.data.lo < δ - p.data.V ∧ δ - p.data.V ≤ p.data.hi then
      β ^ (p.data.V + p.data.lo) else 0 := by
  have ht := p.identities.2.2.2.1
  rw [Path.pivotTerm]
  by_cases hj : 0 < δ - p.data.T
  · simp only [hj, true_and, Path.pivot_cover_iff p _ hj]
    by_cases hlo : p.data.lo ≤ p.data.hi
    · rw [ht hlo] at *
      split_ifs <;> first | omega | rfl
    · rw [if_neg (by omega), if_neg (by omega)]
  · simp only [hj, false_and, if_false]
    rw [if_neg (by
      rintro ⟨h₁, h₂⟩
      have := ht (by omega)
      omega)]

namespace Lattice

/-- The common translation underlying the product `D` and the pivot `π`. -/
def ones (n : ℕ) : Demands n := (fun _ => 1, fun _ => 1)

/-- Translating by all ones preserves the equality of the two side sums. -/
theorem balanced_ones (n : ℕ) : Balanced (ones n) := rfl

/-- The common total is the sum on the row side. -/
def total (p : Demands n) : ℤ := ∑ i, p.1 i

/-- Removing the even edges lowers the total by the number of columns. -/
theorem total_sub_ones (p : Demands n) : total (p - ones n) = total p - n := by
  simp [total, ones, sum_sub_distrib]

/-- The coefficient obtained by requiring every even edge to occur,
divided by the endpoint normalization `1-β`. -/
def evenArray (β : K) (p : Demands (m + 2)) : K :=
  (interior m p).evenTerm β (total p)

/-- The positive powers of the pivot, each with a residual cover of least
starting multiplicity. -/
def pivotArray (β : K) (p : Demands (m + 2)) : K :=
  (interior m p).pivotTerm β (total p)

/-- Both corrections are supported on the same half-open interval. -/
abbrev inInterval (p : Demands (m + 2)) : Prop :=
  (interior m p).data.lo < p.2 0 ∧ p.2 0 ≤ (interior m p).data.hi

/-- Requiring all even edges to occur excludes exactly the lower endpoint
of the interval, without changing the cost of a cover. -/
theorem evenArray_eq (β : K) (p : Demands (m + 2)) (hp : Balanced p) :
    evenArray β p = if inInterval p then β ^ total p / (1 - β) else 0 := by
  have hz := (endpoints p hp).2
  have ht := (interior m p).identities.2.2.2.1
  simp only [evenArray, Path.evenTerm, Path.even_edges_iff, total, Path.Data.g, inInterval]
  by_cases hlo : (interior m p).data.lo ≤ (interior m p).data.hi
  · rw [ht hlo]
    split_ifs <;> first | omega | rfl
  · split_ifs <;> first | omega | rfl

/-- For the pivot correction the exponent is fixed by the least cover
even though the admissible interval may contain several multiplicities. -/
theorem pivotArray_eq (β : K) (p : Demands (m + 2)) (hp : Balanced p) :
    pivotArray β p = if inInterval p then
      β ^ ((interior m p).data.V + (interior m p).data.lo) else 0 := by
  rw [pivotArray, Path.pivotTerm_interval, total, ← (endpoints p hp).2]

/-- Subtracting every even edge once has cost `β^n`. The remaining array
is the unshifted cover series at the translated demand. -/
theorem covers_shift {β : K} (hβ : β ≠ 0) (p : Demands (m + 2)) (hp : Balanced p) :
    β ^ (m + 2) * covers β (p - ones (m + 2)) =
      if inInterval p then β ^ total p else 0 := by
  rw [covers_eq hβ _ ((balanced_sub p (balanced_ones _)).mpr hp)]
  have hd := Path.shift_data (interior m p) 1
  change β ^ (m + 2) * (if _ then β ^ total (p - ones (m + 2)) else 0) = _
  rw [total_sub_ones, mul_ite, mul_zero, ← zpow_natCast β, ← zpow_add₀ hβ, add_sub_cancel]
  simp only [ones, interior_shift, hd.1, hd.2.1, Prod.snd_sub, Pi.sub_apply, inInterval]
  split_ifs <;> first | omega | rfl

/-- The first correction is a single translate of the cover array. -/
theorem evenArray_covers {β : K} (hβ : β ≠ 0) (p : Demands (m + 2)) (hp : Balanced p) :
    evenArray β p = β ^ (m + 2) / (1 - β) * covers β (p - ones (m + 2)) := by
  rw [div_mul_eq_mul_div, covers_shift hβ p hp, evenArray_eq β p hp]
  split <;> simp

/-- Clearing the pivot denominator leaves a shifted copy of the covers
in which at least one even edge is absent. This is the coefficient
version of `(1-π) P = π (1-D)/W`. -/
theorem pivot_difference {β : K} (hβ : β ≠ 0) (p : Demands (m + 2)) (hp : Balanced p) :
    difference (ones (m + 2)) (β ^ (m + 1)) (pivotArray β) p =
      β ^ (m + 1) * difference (ones (m + 2)) (β ^ (m + 2)) (covers β) (p - ones (m + 2)) := by
  classical
  have hs := (balanced_sub p (balanced_ones _)).mpr hp
  have hz := (endpoints p hp).2
  have hd := Path.shift_data (interior m p) 1
  rw [difference, pivotArray_eq β p hp, pivotArray_eq β _ hs, difference,
    covers_shift hβ _ hs, covers_eq hβ _ hs]
  simp only [total, ones, interior_shift, hd.1, hd.2.1, hd.2.2.2, Prod.snd_sub, Pi.sub_apply,
    inInterval, pairs_interior, mul_one]
  rw [show (∑ i, ((p - (fun _ => 1, fun _ => 1) : Demands (m+2)).1 i)) =
    (∑ i, p.1 i) - (m + 2 : ℕ) from total_sub_ones p]
  simp only [mul_ite, mul_zero, ← zpow_natCast β, ← zpow_add₀ hβ]
  have hexp : (↑(m + 1 : ℕ) : ℤ) + ((interior m p).data.V - ↑(m + 1 : ℕ) +
      (interior m p).data.lo) = (interior m p).data.V + (interior m p).data.lo := by omega
  rw [hexp]
  split_ifs <;> first | omega | (simp; done) | skip
  rw [sub_zero, sub_zero, ← zpow_add₀ hβ]
  congr 1
  omega

/-- A shift preserving the auxiliary constant term multiplies a rational
total by the weight of the displacement and the scalar coefficient. -/
theorem total_translate {x y : Fin n → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    {f : Demands n → K} {a : K} (h : HasTotal (weighted x y f) a)
    {v : Demands n} (hv : Balanced v) (c : K) :
    HasTotal (weighted x y (fun p => c * f (p - v))) (c * demandWeight x y v * a) := by
  have hd := h.sub (h.diff v (c * demandWeight x y v))
  rw [← weighted_difference hx hy hv] at hd
  have he : weighted x y (fun p => c * f (p - v)) =
      fun p => weighted x y f p - weighted x y (difference v c f) p := by
    funext p
    simp only [weighted, difference]
    split <;> ring
  rw [he, show c * demandWeight x y v * a = a - (1 - c * demandWeight x y v) * a by ring]
  exact hd

/-- Two arrays that agree on balanced demands give identical weighted arrays. -/
theorem weighted_congr (x y : Fin n → K) {f g : Demands n → K}
    (h : ∀ p, Balanced p → f p = g p) : weighted x y f = weighted x y g := by
  funext p
  simp only [weighted]
  split
  next hp => rw [h p hp]
  next => rfl

/-- Multiplying the weight of all ones by `β^n` gives the product of
the even edges. -/
theorem weight_ones (β : K) (x y : Fin n → K) :
    β ^ n * demandWeight x y (ones n) = evenProduct β x y := by
  simp only [demandWeight, ones, zpow_neg, zpow_one, evenProduct,
    Fin.prod_const, prod_mul_distrib, prod_inv_distrib, div_eq_mul_inv, mul_inv]

/-- Rational sum of the even-edge correction `D/((1-β)W)`. -/
theorem even_total {x y : Fin (m + 2) → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    {β : K} (hβ : β ≠ 0) (hw : edgeProduct β x y (full (m + 1)) ≠ 0) :
    HasTotal (weighted x y (evenArray β))
      (evenProduct β x y / (1 - β) * (edgeProduct β x y (full (m + 1)))⁻¹) := by
  have h := total_translate hx hy (covers_total hx hy hβ hw)
    (balanced_ones _) (β ^ (m + 2) / (1 - β))
  rw [div_mul_eq_mul_div, weight_ones] at h
  rw [weighted_congr x y (evenArray_covers hβ)]
  exact h

/-- The pivot has the same displacement as the product of all even
edges, at cost one less. -/
def pivot (β : K) (x y : Fin (m + 1) → K) : K :=
  β ^ m * demandWeight x y (ones (m + 1))

/-- Rational sum of the pivot correction. Clearing `1-π` leaves the
difference of the exact covers and their even-edge shift. -/
theorem pivot_total {x y : Fin (m + 2) → K} (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    {β : K} (hβ : β ≠ 0) (hw : edgeProduct β x y (full (m + 1)) ≠ 0)
    (hp : 1 - pivot β x y ≠ 0) :
    HasTotal (weighted x y (pivotArray β))
      (pivot β x y * (1 - evenProduct β x y) / (1 - pivot β x y) *
        (edgeProduct β x y (full (m + 1)))⁻¹) := by
  have h₀ := (covers_total hx hy hβ hw).diff (ones (m + 2))
    (β ^ (m + 2) * demandWeight x y (ones (m + 2)))
  rw [← weighted_difference hx hy (balanced_ones _), weight_ones] at h₀
  have h := total_translate hx hy h₀ (balanced_ones _) (β ^ (m + 1))
  apply HasTotal.clear (ones (m + 2)) _ hp
  unfold pivot
  rw [← weighted_difference hx hy (balanced_ones _), weighted_congr x y (pivot_difference hβ)]
  convert h using 1
  unfold pivot at hp
  field_simp

end Lattice

end UnionCorr.Zeta.HookFan
