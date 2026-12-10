import StanleyConj.UnionChart

/-!
# Proposition 10.1, Step 3: the closure of the graphs of a one-parameter subgroup

This file describes the fibre over `ζ = 0` of the closure of the graphs of a one-parameter
subgroup acting on a representation. It is Step 3 of the proof of Proposition 10.1 in
`union_correspondence_note.tex` (version of 7 December 2026, ours and unpublished, "the note"
below). Its results `graphClosure_zero_fibre` and `graphClosure_zero_fibre_snd` are not used in
other files. The file is elementary and uses no external source.

Let `E` be a representation with coordinates `x_i` of weights `w_i` for a one-parameter subgroup
`ξ`, so that `x_i(ξ(ζ) z) = ζ^{w_i} x_i(z)`. Let `S ⊆ E`, and let `Γ^*` be the set of the points
`(ζ, z, ξ(ζ) z)` of `𝔸¹ × E × E` with `ζ ≠ 0` and `z ∈ S`, and `Γ` its closure.

At a point `(0, z, z')` of `Γ`:
* `x_i(z') = 0` for `w_i > 0`;
* `x_i(z) = 0` for `w_i < 0`;
* `x_i(z) = x_i(z')` for `w_i = 0`;
* `z` lies in the closure of `S`, and so does `z'` when `S` is stable under `ξ`.

The functions `x_i(z') - ζ^{w_i} x_i(z)` (`w_i ≥ 0`) and `x_i(z) - ζ^{-w_i} x_i(z')` (`w_i < 0`)
vanish on `Γ^*`, hence on `Γ`, and `ζ = 0` gives the first three statements. In the note, `S` is
`𝔏 ∩ U` in the chart space, and the statements give `Γ_0 ⊆ ⋃_q (𝔏 ∩ W^+_q) × (𝔏 ∩ W^-_q)`.

The coordinates of `𝔸¹ × E × E` are `GVar σ = Option (σ ⊕ σ)`: `none` is `ζ`, `some (inl i)` is
`x_i` of the first point, `some (inr i)` is `x_i` of the second. Closures are zero sets of
vanishing ideals.
-/

open MvPolynomial

namespace UnionCorr

noncomputable section

variable {σ : Type*}

/-- The coordinates `ζ`, `x_i(z)`, `x_i(z')` of `𝔸¹ × E × E`. -/
abbrev GVar (σ : Type*) := Option (σ ⊕ σ)

/-- `Γ^*`: the points `(ζ, z, ξ(ζ) z)` with `ζ ≠ 0` and `z ∈ S`, where `ξ(ζ)` multiplies `x_i` by
`ζ^{w_i}`. -/
def graphStar (wt : σ → ℤ) (S : Set (σ → ℂ)) : Set (GVar σ → ℂ) :=
  {p | p none ≠ 0 ∧ (fun i => p (some (.inl i))) ∈ S ∧
    ∀ i, p (some (.inr i)) = p none ^ wt i * p (some (.inl i))}

namespace Step3

/-- `x_i(z') - ζ^{w_i} x_i(z)`, for `w_i ≥ 0`. -/
def qPos (wt : σ → ℤ) (i : σ) : MvPolynomial (GVar σ) ℂ :=
  X (some (.inr i)) - X none ^ (wt i).toNat * X (some (.inl i))

/-- `x_i(z) - ζ^{-w_i} x_i(z')`, for `w_i < 0`. -/
def qNeg (wt : σ → ℤ) (i : σ) : MvPolynomial (GVar σ) ℂ :=
  X (some (.inl i)) - X none ^ (-wt i).toNat * X (some (.inr i))

theorem qPos_mem (wt : σ → ℤ) (S : Set (σ → ℂ)) (i : σ) (hi : 0 ≤ wt i) :
    qPos wt i ∈ vanishingIdeal ℂ (graphStar wt S) := by
  rintro x ⟨-, -, hx⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hi
  simp [qPos, hx i, hn]

theorem qNeg_mem (wt : σ → ℤ) (S : Set (σ → ℂ)) (i : σ) (hi : wt i < 0) :
    qNeg wt i ∈ vanishingIdeal ℂ (graphStar wt S) := by
  rintro x ⟨hx0, -, hx⟩
  have hn : wt i = -(((-wt i).toNat : ℕ) : ℤ) := by omega
  have hxi := hx i
  rw [hn, zpow_neg, zpow_natCast] at hxi
  simp only [qNeg, map_sub, map_mul, map_pow, aeval_X, hxi]
  field_simp
  ring

end Step3

/-- **Step 3.** At a point of the closure of `Γ^*` with `ζ = 0`: the coordinates of positive weight
of the second point vanish, those of negative weight of the first point vanish, those of weight
`0` agree, and the first point lies in the closure of `S`. -/
theorem graphClosure_zero_fibre (wt : σ → ℤ) (S : Set (σ → ℂ)) (p : GVar σ → ℂ)
    (hp : p ∈ zeroLocus ℂ (vanishingIdeal ℂ (graphStar wt S))) (h0 : p none = 0) :
    (∀ i, 0 < wt i → p (some (.inr i)) = 0) ∧ (∀ i, wt i < 0 → p (some (.inl i)) = 0) ∧
      (∀ i, wt i = 0 → p (some (.inl i)) = p (some (.inr i))) ∧
      (fun i => p (some (.inl i))) ∈ zeroLocus ℂ (vanishingIdeal ℂ S) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h := hp _ (Step3.qPos_mem wt S i hi.le)
    have hn : (wt i).toNat ≠ 0 := by omega
    simpa [Step3.qPos, h0, zero_pow hn] using h
  · have h := hp _ (Step3.qNeg_mem wt S i hi)
    have hn : (-wt i).toNat ≠ 0 := by omega
    simpa [Step3.qNeg, h0, zero_pow hn] using h
  · have h := hp _ (Step3.qPos_mem wt S i hi.ge)
    simp only [Step3.qPos, hi, Int.toNat_zero, pow_zero, one_mul, map_sub, aeval_X] at h
    exact (sub_eq_zero.mp h).symm
  · have h := hp (rename (fun i => some (.inl i)) f) (by
      rintro x ⟨-, hxS, -⟩
      rw [aeval_eq_eval, eval_rename]
      exact hf _ hxS)
    simp only [aeval_eq_eval] at h ⊢
    rwa [eval_rename] at h

/-- **Step 3, the second point.** If `S` is stable under `ξ`, the second point of every point of
the closure of `Γ^*` lies in the closure of `S`. -/
theorem graphClosure_zero_fibre_snd (wt : σ → ℤ) (S : Set (σ → ℂ))
    (hS : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ S, (fun i => t ^ wt i * z i) ∈ S) (p : GVar σ → ℂ)
    (hp : p ∈ zeroLocus ℂ (vanishingIdeal ℂ (graphStar wt S))) :
    (fun i => p (some (.inr i))) ∈ zeroLocus ℂ (vanishingIdeal ℂ S) := by
  intro f hf
  have h := hp (rename (fun i => some (.inr i)) f) (by
    rintro x ⟨hx0, hxS, hx⟩
    rw [aeval_eq_eval, eval_rename]
    have heq : (x ∘ fun i => some (.inr i)) = fun i => x none ^ wt i * x (some (.inl i)) :=
      funext fun i => hx i
    rw [heq]
    exact hf _ (hS _ hx0 _ hxS))
  simp only [aeval_eq_eval] at h ⊢
  rwa [eval_rename] at h

end

end UnionCorr
