import StanleyConj.Hook21BddSeries
import Mathlib.RingTheory.LaurentSeries

/-!
# Uniqueness for the full-path coefficient identity

Equation (6) in our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026), §3, is
an equality after geometric expansion. We use a formal variable `β`
and consider Laurent series over the rationals as coefficients.
At degree `a`, every demand is at most `a` and `a` is nonnegative.
The cleared identity of `Path.fullPath_series` has exactly one solution
with this support. To invert an edge factor we descend in the degree,
and to invert a vertex factor we increase its demand past the degree.
This avoids a convergence assumption on the weights.

The family theorem `bendali_daddario_2404_03904v2_conj_3_nonnegativity_for_nu_eq_2_1k_holds`
does not use this uniqueness, and `Hook21BddTarget` does not import this module.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan.Path

open HahnSeries

/-- The independent formal parameter in the generating function before
any physical substitution. -/
def formalBeta : LaurentSeries ℚ := single 1 1

/-- The formal parameter is a nonzero Laurent monomial. -/
theorem formalBeta_ne_zero : formalBeta ≠ 0 := single_ne_zero one_ne_zero

/-- Coefficients outside the support in equation (6) vanish. For a path
of length `n`, this excludes negative degrees and any demand above the
degree. There is no lower bound on the demands. -/
def Supported (n : ℕ) (f : List ℤ → LaurentSeries ℚ) : Prop :=
  ∀ r : List ℤ, r.length = n → ∀ a : ℤ, a < 0 ∨ (∃ d ∈ r, a < d) → (f r).coeff a = 0

/-- The empty independent set is available on every list. -/
private theorem empty_attains (r : List ℤ) : Attains r 0 := by
  induction r with
  | nil => exact .nil
  | cons x r ih => exact .skip x ih

/-- The singleton at any given vertex is an independent set. -/
private theorem singleton_attains (r : List ℤ) (d : ℤ) (hd : d ∈ r) : Attains r d := by
  induction r with
  | nil => simp at hd
  | cons x r ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · simpa using Attains.take d (r := r) (empty_attains r.tail)
    · exact .skip x (ih h)

/-- Every term of the full-path series has the required support since
its degree is the independent maximum. -/
theorem supported_fullSeries (n : ℕ) : Supported n (fullSeries formalBeta) := by
  intro r _ a h
  have he : a ≠ optimum r := by
    rcases h with h | ⟨d, hd, h⟩
    · exact ne_of_lt (h.trans_le (empty_attains r).le_optimum)
    · exact ne_of_lt (h.trans_le (singleton_attains r d hd).le_optimum)
  rw [fullSeries, formalBeta, ← RatFunc.single_zpow, coeff_single, if_neg he]

variable {n : ℕ} {f g : List ℤ → LaurentSeries ℚ}

/-- The support bound is preserved under subtraction of two arrays. -/
theorem Supported.sub (hf : Supported n f) (hg : Supported n g) :
    Supported n (fun r => f r - g r) := by
  intro r hr a ha
  rw [coeff_sub, hf r hr a ha, hg r hr a ha, sub_zero]

/-- Clearing the first vertex and edge and fixing the first demand leaves
the same support bound on the shorter path. The edge factor decreases
the degree and the adjacent demand together. -/
theorem Supported.first (hf : Supported (n + 1) f) (x : ℤ) :
    Supported n (firstFactors formalBeta f x) := by
  intro r hr a ha
  have hz (v : ℤ) : (f (v :: r)).coeff a = 0 := by
    refine hf _ (by simp [hr]) _ ?_
    rcases ha with h | ⟨d, hd, h⟩
    · exact .inl h
    · exact .inr ⟨d, List.mem_cons_of_mem _ hd, h⟩
  cases r with
  | nil => rw [firstFactors, coeff_sub, hz, hz, sub_zero]
  | cons y r =>
    have hz' (v : ℤ) : (f (v :: (y - 1) :: r)).coeff (a - 1) = 0 := by
      refine hf _ (by simpa using hr) _ ?_
      rcases ha with h | ⟨d, hd, h⟩
      · exact .inl (by omega)
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact .inr ⟨d - 1, by simp, by omega⟩
        · exact .inr ⟨d, by simp [hd], by omega⟩
    simp only [firstFactors, formalBeta, coeff_sub, coeff_single_mul, hz, hz', sub_zero, mul_zero]

/-- If the first two factors annihilate the array, its vertex difference
vanishes. Each use of the edge relation lowers the degree by one. -/
private theorem vertex_difference_zero (hf : Supported (n + 1) f)
    (h : ∀ x r, List.length r = n → firstFactors formalBeta f x r = 0)
    (x : ℤ) (r : List ℤ) (hr : r.length = n) (a : ℤ) :
    (f (x :: r)).coeff a = (f ((x + 1) :: r)).coeff a := by
  by_cases ha : a < 0
  · rw [hf _ (by simp [hr]) _ (.inl ha), hf _ (by simp [hr]) _ (.inl ha)]
  have he := congrArg (fun u : LaurentSeries ℚ => u.coeff a) (h x r hr)
  cases r with
  | nil =>
    simp only [firstFactors, coeff_sub, coeff_zero] at he
    exact sub_eq_zero.mp he
  | cons y r =>
    have ih := vertex_difference_zero hf h (x - 1) ((y - 1) :: r) (by simpa using hr) (a - 1)
    rw [sub_add_cancel] at ih
    simp only [firstFactors, formalBeta, coeff_sub, coeff_single_mul, coeff_zero, ih, sub_self,
      mul_zero, sub_zero] at he
    exact sub_eq_zero.mp he
termination_by (a + 1).toNat
decreasing_by omega

/-- A constant sequence of coefficients in the first demand vanishes
because that demand can be increased past the fixed degree. -/
private theorem first_injective (hf : Supported (n + 1) f)
    (h : ∀ x r, List.length r = n → firstFactors formalBeta f x r = 0)
    (x : ℤ) (r : List ℤ) (hr : r.length = n) (a : ℤ) :
    (f (x :: r)).coeff a = 0 := by
  by_cases ha : a < x
  · exact hf _ (by simp [hr]) _ (.inr ⟨x, by simp, ha⟩)
  rw [vertex_difference_zero hf h x r hr a]
  exact first_injective hf h (x + 1) r hr a
termination_by (a + 1 - x).toNat
decreasing_by omega

/-- The product of all vertex and edge factors has trivial kernel on
arrays satisfying the demand and degree bounds. -/
theorem Supported.eq_zero (hf : Supported n f)
    (h : ∀ r : List ℤ, r.length = n → clearPath formalBeta f r = 0) :
    ∀ r : List ℤ, r.length = n → f r = 0 := by
  induction n generalizing f with
  | zero =>
    intro r hr
    rw [List.length_eq_zero_iff.mp hr]
    exact h [] rfl
  | succ n ih =>
    have hstep : ∀ x r, List.length r = n → firstFactors formalBeta f x r = 0 := by
      intro x
      apply ih (hf.first x)
      intro r hr
      exact h (x :: r) (by simp [hr])
    rintro (_ | ⟨x, r⟩) hr
    · simp at hr
    ext a
    rw [coeff_zero]
    exact first_injective hf hstep x r (by simpa using hr) a

/-- Clearing the path denominator is additive in the coefficient array. -/
private theorem clearPath_sub (f g : List ℤ → LaurentSeries ℚ) (r : List ℤ) :
    clearPath formalBeta (fun r => f r - g r) r =
      clearPath formalBeta f r - clearPath formalBeta g r := by
  induction r generalizing f g with
  | nil => rfl
  | cons x r ih =>
    have h : firstFactors formalBeta (fun r => f r - g r) x =
        fun s => firstFactors formalBeta f x s - firstFactors formalBeta g x s := by
      funext s
      cases s <;> simp only [firstFactors] <;> ring
    rw [clearPath, h, ih, clearPath, clearPath]

/-- On the indicated support a product of geometric denominators may be
cancelled from an equality of arrays of the same length. -/
theorem Supported.ext (hf : Supported n f) (hg : Supported n g)
    (h : ∀ r : List ℤ, r.length = n → clearPath formalBeta f r = clearPath formalBeta g r)
    (r : List ℤ) (hr : r.length = n) : f r = g r := by
  apply sub_eq_zero.mp
  refine (hf.sub hg).eq_zero ?_ r hr
  intro s hs
  rw [clearPath_sub, h s hs, sub_self]

/-- The full-path generating function (6) is the unique expansion on
this support. Any such expansion assigns the single monomial of degree
`optimum` to every demand list of the given length. -/
theorem fullPath_unique (hf : Supported (n + 2) f)
    (h : ∀ (x y : ℤ) (r : List ℤ), r.length = n →
      clearPath formalBeta f (x :: y :: r) =
        if x = 0 then remainingNumerator formalBeta (y :: r) else 0)
    (p : List ℤ) (hp : p.length = n + 2) :
    f p = single (optimum p) 1 := by
  rw [RatFunc.single_zpow]
  refine hf.ext (supported_fullSeries _) ?_ p hp
  rintro (_ | ⟨x, _ | ⟨y, r⟩⟩) hr
  · simp at hr
  · simp at hr
  rw [h x y r (by simpa using hr), fullPath_series formalBeta_ne_zero]

end UnionCorr.Zeta.HookFan.Path
