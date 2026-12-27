import StanleyConj.MacdonaldColumnProduct
import StanleyConj.MacEigenAll

/-!
# The finite column operator on a Macdonald eigenvector

We translate the all-r eigenvalue proof in `MacEigenAll` into the alphabet
field of `MacdonaldColumnSplit`. The parameter v in the product rule
corresponds to the generating variable −v for the elementary eigenvalues. The
last variable gives a zero at v = 1 if a row is missing. This is the
vanishing part of the column removal argument in `column_lowering.md`, §2,
(6) and (8), 16 December 2026.
-/

noncomputable section
open Finset MvPolynomial MacPieri YoungDiagram
namespace SymFun.ColumnSplit

variable {n : ℕ}

/-- The shifted Vandermonde divided by the original denominator equals
the crossing times the internal power of t. Negating the letters puts
the matrix determinant in the orientation of `vandermondeProd`. -/
theorem vandermonde_shift (I : Finset (Fin n)) :
    algebraMap (Alphabet n) (Localized n) (shiftOp macT I (vandermondeProd n QQt)) /
      algebraMap (Alphabet n) (Localized n) (vandermondeProd n QQt) =
        scalar n macT ^ (I.card.choose 2) * crossing I Iᶜ := by
  let x := fun i : Fin n => -letter i
  have hx : Function.Injective x := neg_injective.comp letter_injective
  have h := vandermonde_ratio (scalar n macT) x hx I
  have hs : ∀ i, (if i ∈ I then scalar n macT * x i else x i) =
      -algebraMap (Alphabet n) (Localized n) (shiftOp macT I (X i)) := by
    intro i
    by_cases hi : i ∈ I <;> simp [hi,shiftOp_X,x,scalar,letter]
  simp only [Matrix.det_vandermonde,hs] at h
  have hflip : ∀ a b c : Localized n, (c-a)/(c-b) = (a-c)/(b-c) := by
    intro a b c
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  have hf : ∀ i j : Fin n,
      (scalar n macT*x i-x j)/(x i-x j) =
      (scalar n macT*letter i-letter j)/(letter i-letter j) := by
    intro i j
    simp only [x,mul_neg,neg_sub_neg]
    exact hflip _ _ _
  simp only [hf] at h
  simp only [x,neg_sub_neg] at h
  simpa only [vandermondeProd, map_prod, map_sub, map_mul, crossing, scalar,
    letter, RingHom.comp_apply] using h

/-- The complete crossing sum at fixed shift size r is the polynomial
operator `macD` embedded in the fraction field. Symmetry is used only
to identify the Vandermonde quotient with `macD`. -/
theorem crossing_macD (r : ℕ) {f : Alphabet n} (hf : f.IsSymmetric) :
    ∑ I ∈ (univ : Finset (Fin n)).powersetCard r,
        scalar n macT ^ (I.card.choose 2) * crossing I Iᶜ * shifted f I =
      algebraMap (Alphabet n) (Localized n) (macD n r macQ macT f) := by
  let ι := algebraMap (Alphabet n) (Localized n)
  have hv : ι (vandermondeProd n QQt) ≠ 0 := fun he => vandermondeProd_ne_zero
    (IsFractionRing.injective (Alphabet n) (Localized n) (he.trans (map_zero ι).symm))
  have h := congrArg ι (macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd
    (r := r) (q := macQ) (t := macT) hf)
  rw [map_mul,macDNum,map_sum] at h
  apply mul_left_cancel₀ hv
  rw [mul_sum,h]
  refine sum_congr rfl fun I _ => ?_
  rw [← vandermonde_shift, ← mul_assoc, mul_div_cancel₀ _ hv, map_mul]
  rfl

/-- Generating operator expressed in the basis of fixed shift sizes. -/
theorem difference_macD (v : Localized n) {f : Alphabet n} (hf : f.IsSymmetric) :
    difference v univ (shifted f) =
      ∑ r ∈ range (n+1), (-v)^r *
        algebraMap (Alphabet n) (Localized n) (macD n r macQ macT f) := by
  rw [difference, sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun r _ => ?_
  rw [← crossing_macD r hf, mul_sum]
  refine sum_congr rfl fun I hI => ?_
  have hc := (mem_powersetCard.mp hI).2
  rw [hc,compl_eq_univ_sdiff]
  ac_rfl

variable {P : YoungDiagram → SymFun QQt} {μ ν lam : YoungDiagram}

/-- Generating form of Macdonald, *Symmetric Functions and Hall
Polynomials*, 2nd ed. (1995), VI (4.15), p. 324. The proof sums
the library eigenvalue formula over all r and keeps v arbitrary. -/
theorem difference_P (hp : IsMacdonaldP macQ macT P) (v : Localized n)
    (hμ : μ.length ≤ n) :
    difference v univ (shifted (toPoly n (P μ))) =
      (∏ i : Fin n, (1-v*scalar n (macQ ^ μ.rowLen i * macT ^ (n-1-(i : ℕ))))) *
        algebraMap (Alphabet n) (Localized n) (toPoly n (P μ)) := by
  let a := fun i : Fin n => macQ ^ μ.rowLen i * macT ^ (n-1-(i : ℕ))
  have hprod : (∏ i : Fin n, (1-v*scalar n (a i))) =
      ∑ r ∈ range (n+1), (-v)^r * scalar n (eigR n r μ) := by
    simp only [sub_eq_add_neg,← neg_mul]
    rw [prod_one_add, sum_powerset,card_univ,Fintype.card_fin]
    refine sum_congr rfl fun r _ => ?_
    rw [eigR,map_sum,mul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [prod_mul_distrib, prod_const,(mem_powersetCard.mp hI).2,map_prod]
  rw [difference_macD _ (toPoly_isSymmetric _ _),hprod,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [macdonald1995_vi_eq_4_15_dr_eigenvalue hp hμ,smul_eq_C_mul,map_mul,mul_assoc]
  rfl

/-- A missing last row forces the eigenvalue at v = 1 to vanish.
The integral normalization is an alphabet-independent scalar. -/
theorem lower_integral_zero (hp : IsMacdonaldP macQ macT P) (hμ : μ.length < n) :
    lower univ (toPoly n (macJ macQ macT P μ)) = 0 := by
  have he : difference 1 univ (shifted (toPoly n (P μ))) = 0 := by
    rw [difference_P hp _ hμ.le]
    let i : Fin n := ⟨n-1,by omega⟩
    have hz : μ.rowLen i = 0 := by
      by_contra! hn
      have h : (i.val,0) ∈ μ := mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
      have hh : i.val < μ.length := mem_iff_lt_colLen.mp h
      dsimp [i] at hh
      omega
    apply mul_eq_zero_of_left
    exact prod_eq_zero (mem_univ i) (by rw [hz]; simp [i])
  rw [lower_eq_difference,macJ,map_smul,smul_eq_C_mul]
  have hscale : difference 1 univ (shifted (C (macC macQ macT μ) * toPoly n (P μ))) =
      scalar n (macC macQ macT μ) * difference 1 univ (shifted (toPoly n (P μ))) := by
    rw [difference,difference,mul_sum]
    refine sum_congr rfl fun I _ => ?_
    simp only [shifted,shiftOp,map_mul,aeval_C,scalar,RingHom.comp_apply]
    ac_rfl
  rw [hscale,he,mul_zero,zero_div]

/-- When no letter goes to the second input the first is lowered
on the entire alphabet. A missing first-input row kills this term. -/
theorem split_zero_of_short_left (hp : IsMacdonaldP macQ macT P)
    (hμ : μ.length < n) (g : Alphabet n) :
    split (toPoly n (macJ macQ macT P μ)) g 0 = 0 := by
  have hs : shiftOp macQ (∅ : Finset (Fin n)) = AlgHom.id QQt (Alphabet n) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [shiftOp_X]
  rw [split,powersetCard_zero,sum_singleton,compl_empty,hs,AlgHom.id_apply,
    lower_integral_zero hp hμ,mul_zero,zero_mul]

/-- The maximal assignment lowers the entire second input, so it
vanishes if that diagram is shorter than the alphabet. -/
theorem split_last_of_short_right (hp : IsMacdonaldP macQ macT P)
    (hν : ν.length < n) (f : Alphabet n) :
    split f (toPoly n (macJ macQ macT P ν)) n = 0 := by
  apply sum_eq_zero
  intro I hi
  obtain ⟨hI,hc⟩ := mem_powersetCard.mp hi
  have he := eq_of_subset_of_card_le hI (by simp [hc])
  rw [he,lower_integral_zero hp hν,mul_zero]

/-- The two extreme assignments outside the length range have the
zero expansion in the required monic basis. No support hypothesis
and no construction of the other assignments is needed. -/
theorem coefficient_zero_of_short_end (hp : IsMacdonaldP macQ macT P) {j : ℕ}
    (h : (j = 0 ∧ μ.length < lam.length) ∨
      (j = lam.length ∧ ν.length < lam.length)) :
    IsCoefficient P μ ν lam j 0 := by
  refine ⟨0,?_,by simp [macForm,diagForm]⟩
  rcases h with ⟨rfl,hμ⟩ | ⟨rfl,hν⟩
  · rw [split_zero_of_short_left hp hμ,map_zero,map_zero]
  · rw [split_last_of_short_right hp hν,map_zero,map_zero]

end SymFun.ColumnSplit
