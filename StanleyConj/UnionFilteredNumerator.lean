import StanleyConj.UnionFilteredTrace
import StanleyConj.GeoKPolyFinite

/-!
# From cumulative Hilbert characters to the evaluated K-polynomial

For a homogeneous quotient with a total-degree coordinate, the character
through degree less than n has a finite sum. Expanding the coordinate
differences gives exactly a truncation of the K-polynomial. This is the
numerator convention of Knutson and Miller, *Gröbner geometry of Schubert
polynomials*, Definition 1.2.2 and the following Hilbert series identity
(https://arxiv.org/pdf/math/0110058#page=9). We prove the finite truncation
formula here, retaining the degree bound through the change of index.
-/

open MvPolynomial Filter Geo
namespace UnionCorr.FilteredTrace
noncomputable section
variable {σ G : Type*} [Fintype σ] {w : σ → G →₀ ℤ}
variable {deg : (G →₀ ℤ) →+ ℤ} {χ : (G →₀ ℤ) → ℂ}
variable {J : Ideal (MvPolynomial σ ℂ)}

/-- The character of a graded quotient through total degrees strictly
below `n`. The factor `χ` evaluates a weight at a fixed torus element. -/
def hilbertPrefix (w : σ → G →₀ ℤ) (J : Ideal (MvPolynomial σ ℂ))
    (deg : (G →₀ ℤ) →+ ℤ) (χ : (G →₀ ℤ) → ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ γ, if deg γ < (n : ℤ) then (hilb w J γ : ℂ) * χ γ else 0

/-- For coordinates of total degree one, the weights of nonzero terms
in every cumulative Hilbert character form a finite set. -/
theorem hilbertPrefix_finite (hw : ∀ i, deg (w i) = 1) (J : Ideal (MvPolynomial σ ℂ))
    (χ : (G →₀ ℤ) → ℂ) (n : ℕ) :
    Function.HasFiniteSupport fun γ =>
      if deg γ < (n : ℤ) then (hilb w J γ : ℂ) * χ γ else 0 := by
  apply (Geo.KTheory.finite_hilb_ne_zero w deg (fun i => by rw [hw]; decide) J n).subset
  intro γ h
  change (if deg γ < (n : ℤ) then (hilb w J γ : ℂ) * χ γ else 0) ≠ 0 at h
  exact ⟨le_of_lt (by by_contra hn; exact h (if_neg hn)), fun he => h (by simp [he])⟩

omit [Fintype σ] in
/-- Translating the grading by the weight of a subset raises total
degree by its cardinality and multiplies the character by the product
of the corresponding coordinate characters. -/
theorem subset_weight (hw : ∀ i, deg (w i) = 1) (hχ : ∀ a b, χ (a+b) = χ a * χ b)
    (s : Finset σ) (γ : G →₀ ℤ) :
    deg (γ + ∑ i ∈ s, w i) = deg γ + (s.card : ℤ) ∧
      χ (γ + ∑ i ∈ s, w i) = χ γ * ∏ i ∈ s, χ (w i) := by
  classical
  constructor
  · simp [map_sum, hw]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, add_comm (w i), ← add_assoc, hχ, ih]
    ring

/-- The product of the forward differences for all coordinates transforms
the cumulative Hilbert character into the K-polynomial truncated below
degree `n + card σ`. The equality holds at every order, including zero. -/
theorem difference_hilbertPrefix (hw : ∀ i, deg (w i) = 1) (hχ : ∀ a b, χ (a+b) = χ a * χ b)
    (J : Ideal (MvPolynomial σ ℂ)) (n : ℕ) :
    difference (fun i => χ (w i)) Finset.univ (hilbertPrefix w J deg χ) n =
      ∑ᶠ γ, if deg γ < (n : ℤ) + Fintype.card σ then (kPoly w J γ : ℂ) * χ γ else 0 := by
  classical
  let d := (n : ℤ) + Fintype.card σ
  let f := fun (γ : G →₀ ℤ) (s : Finset σ) =>
    if deg γ < d then (-1 : ℂ)^s.card * (hilb w J (γ - ∑ i ∈ s, w i) : ℂ) * χ γ else 0
  have hfin (s : Finset σ) (_ : s ∈ (Finset.univ : Finset σ).powerset) :
      Function.HasFiniteSupport (fun γ => f γ s) := by
    apply ((Geo.KTheory.finite_hilb_ne_zero w deg (fun i => by rw [hw]; decide)
      J d).image (fun γ => γ + ∑ i ∈ s, w i)).subset
    intro γ h
    change f γ s ≠ 0 at h
    have hγ : deg γ < d := by by_contra hn; exact h (if_neg hn)
    refine ⟨γ - ∑ i ∈ s, w i, ⟨?_, fun he => h (by simp [f, he])⟩, sub_add_cancel _ _⟩
    rw [map_sub]
    have hd : deg (∑ i ∈ s, w i) = s.card := by simp [map_sum, hw]
    omega
  have expand (γ : G →₀ ℤ) :
      (if deg γ < d then (kPoly w J γ : ℂ) * χ γ else 0) =
        ∑ s ∈ (Finset.univ : Finset σ).powerset, f γ s := by
    by_cases hd : deg γ < d
    · simp only [f, if_pos hd, kPoly, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast, Finset.sum_mul]
    · simp [f, hd]
  change _ = ∑ᶠ γ, if deg γ < d then (kPoly w J γ : ℂ) * χ γ else 0
  rw [finsum_congr expand, finsum_sum_comm _ f hfin, difference]
  apply Finset.sum_congr rfl
  intro s hs
  have hc := Finset.card_le_card (Finset.mem_powerset.mp hs)
  rw [hilbertPrefix, mul_finsum]
  symm
  rw [← finsum_comp_equiv (Equiv.addRight (∑ i ∈ s, w i))]
  apply finsum_congr
  intro γ
  obtain ⟨hdeg,hval⟩ := subset_weight hw hχ s γ
  simp only [f, show (Equiv.addRight (∑ i ∈ s, w i)) γ = γ + ∑ i ∈ s, w i from rfl, hdeg, hval, add_sub_cancel_right, d, Finset.card_univ,
    Nat.cast_add, Nat.cast_sub (by simpa using hc)]
  have hc' : s.card ≤ Fintype.card σ := by simpa using hc
  have ht : deg γ + ↑s.card < (n : ℤ) + Fintype.card σ ↔
      deg γ < (n : ℤ) + ((Fintype.card σ : ℤ) - ↑s.card) := by omega
  simp only [ht]
  split <;> ring

/-- For a homogeneous ideal and a grading with coordinates of total
degree one, the high differences of its cumulative Hilbert characters
are constant and equal the evaluated K-polynomial. No infinite character
series is evaluated at a complex number. -/
theorem difference_hilbertPrefix_eventually [DecidableEq σ] (hw : ∀ i, deg (w i) = 1)
    (hχ : ∀ a b, χ (a+b) = χ a * χ b) (hJ : IsHomogeneousIdeal w J) :
    ∀ᶠ n in atTop, difference (fun i => χ (w i)) Finset.univ (hilbertPrefix w J deg χ) n =
      ∑ᶠ γ, (kPoly w J γ : ℂ) * χ γ := by
  have hfin := kPoly_support_finite w ⟨deg, fun i => by rw [hw]; decide⟩ J hJ
  obtain ⟨b, hb⟩ := (hfin.image deg).exists_le
  filter_upwards [eventually_ge_atTop (b.toNat+1)] with n hn
  rw [difference_hilbertPrefix hw hχ]
  apply finsum_congr
  intro γ
  by_cases he : kPoly w J γ = 0
  · simp [he]
  have h := hb (deg γ) ⟨γ,he,rfl⟩
  exact if_pos (by omega)

end
end UnionCorr.FilteredTrace
