import StanleyConj.MacdonaldColumnSplit
import StanleyConj.MacEvalOp

/-!
# The crossing sum for the first-column product rule

Our note `column_lowering.md`, §1, Theorem 1, (1)–(3), 16 December 2026. We
prove the cancellation by expanding a Vandermonde determinant in the
reciprocal variables. This reverses the order of each crossing and avoids
taking any limit in the alphabet.

The shift ratio below generalizes the calculation of
`MacPieri.macdonald1995_vi_eq_3_5_r_vandermonde_shift_ratio` in
`MacEvalOp` to an arbitrary field, in particular a localized alphabet.
-/

noncomputable section
open Finset MvPolynomial
namespace SymFun.ColumnSplit

section Vandermonde

variable {K : Type*} [Field K] {m : ℕ}

/-- The ratio of shifted and unshifted Vandermonde determinants.
Each pair inside I contributes t. The factors for pairs on opposite
sides of the cut are the crossing factors. -/
theorem vandermonde_ratio (t : K) (x : Fin m → K) (hx : Function.Injective x)
    (I : Finset (Fin m)) :
    (Matrix.vandermonde fun i => if i ∈ I then t*x i else x i).det /
      (Matrix.vandermonde x).det =
    t^(I.card.choose 2) * ∏ i ∈ I, ∏ j ∈ Iᶜ, (t*x i-x j)/(x i-x j) := by
  let a := fun i j => if i ∈ I then if j ∈ I then if i < j then t else 1
    else (t*x i-x j)/(x i-x j) else 1
  have h : ∀ i j : Fin m, i < j →
      ((if j ∈ I then t*x j else x j) - (if i ∈ I then t*x i else x i))/(x j-x i) =
        a i j * a j i := by
    intro i j hij
    have hd : x j-x i ≠ 0 := sub_ne_zero.mpr (hx.ne hij.ne')
    have hd' : x i-x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij.ne)
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp only [a, hi, hj, hij, not_lt.mpr hij.le, ↓reduceIte, one_mul, mul_one]
    · rw [← mul_sub, mul_div_cancel_right₀ _ hd]
    · rw [div_eq_div_iff hd hd']
      ring
    · exact div_self hd
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← prod_div_distrib]
  have hprod : (∏ i : Fin m, ∏ j ∈ Ioi i, a i j * a j i) =
      ∏ i : Fin m, ∏ j : Fin m, a i j := by
    rw [MacPieri.prod_Ioi_mul_swap]
    exact prod_congr rfl fun i _ => prod_erase univ (by simp [a])
  have he : (∏ i ∈ I, ∏ j ∈ I, if i < j then t else 1) = t^(I.card.choose 2) := by
    rw [← card_product_filter_lt, ← prod_const, prod_filter, prod_product]
  refine Eq.trans (b := ∏ i : Fin m, ∏ j ∈ Ioi i, a i j * a j i) ?_ ?_
  · refine prod_congr rfl fun i _ => ?_
    rw [← prod_div_distrib]
    exact prod_congr rfl fun j hj => h i j (mem_Ioi.mp hj)
  rw [hprod, ← he, ← prod_mul_distrib]
  refine Eq.trans (prod_subset (subset_univ I) (f := fun i => ∏ j, a i j)
    (fun i _ hi => prod_eq_one fun j _ => by simp [a,hi])).symm ?_
  refine prod_congr rfl fun i hi => ?_
  rw [← prod_mul_prod_compl I (a i)]
  congr 1
  · exact prod_congr rfl fun j hj => by simp [a,hi,hj]
  · exact prod_congr rfl fun j hj => by simp [a,hi,mem_compl.mp hj]

/-- Choosing the rows scaled by t multiplies the column of degree i by
`1+z*t^i` after summing over subsets. This is a polynomial identity
even when some of the coordinates coincide. -/
theorem vandermonde_sum (z t : K) (x : Fin m → K) :
    (∑ I ∈ (univ : Finset (Fin m)).powerset,
      z^I.card * (Matrix.vandermonde fun i => if i ∈ I then t*x i else x i).det) =
    (∏ i : Fin m, (1+z*t^(i : ℕ))) * (Matrix.vandermonde x).det := by
  simp only [Matrix.det_apply', Matrix.vandermonde_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  let w := fun i : Fin m => z*t^(σ.symm i : ℕ)
  have hprod : (∏ i : Fin m, (1+z*t^(i : ℕ))) = ∏ i : Fin m, (1+w i) :=
    Fintype.prod_equiv σ _ _ fun i => by simp [w]
  rw [hprod,prod_one_add,sum_mul]
  refine sum_congr rfl fun I _ => ?_
  have he : (∏ i : Fin m, (if σ i ∈ I then t*x (σ i) else x (σ i))^(i : ℕ)) =
      (∏ j ∈ I, t^(σ.symm j : ℕ)) * ∏ i : Fin m, x (σ i)^(i : ℕ) := by
    have hh : (∏ i : Fin m, if σ i ∈ I then t^(i : ℕ) else 1) =
        ∏ j ∈ I, t^(σ.symm j : ℕ) := by
      rw [Fintype.prod_equiv σ _ (fun j => if j ∈ I then t^(σ.symm j : ℕ) else 1)
        (fun i => by simp), prod_ite_mem, univ_inter]
    rw [← hh, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split <;> simp [mul_pow]
  rw [he]
  simp only [w,prod_mul_distrib,prod_const]
  ring

end Vandermonde

variable {n m : ℕ}

/-- Embed a scalar as a constant in the localized alphabet. -/
def scalar (n : ℕ) : QQt →+* Localized n :=
  (algebraMap (Alphabet n) (Localized n)).comp C

/-- The ith alphabet variable, viewed in the same localization. -/
def letter (i : Fin n) : Localized n := algebraMap (Alphabet n) (Localized n) (X i)

/-- Distinct variables remain distinct in the localization. -/
theorem letter_injective : Function.Injective (letter (n := n)) :=
  (IsFractionRing.injective (Alphabet n) (Localized n)).comp X_injective

/-- Each variable is a nonzero element of the alphabet field. -/
theorem letter_ne_zero (i : Fin n) : letter i ≠ 0 := by
  intro h
  exact X_ne_zero (R := QQt) i (IsFractionRing.injective (Alphabet n) (Localized n)
    (h.trans (map_zero _).symm))

/-- Writing a crossing in reciprocal variables exchanges the two sides
of the cut. The distinctness and nonvanishing hypotheses hold for
independent alphabet variables. -/
private theorem reverse_factor {K : Type*} [Field K] (t : K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ y) :
    (t*x⁻¹-y⁻¹)/(x⁻¹-y⁻¹) = (t*y-x)/(y-x) := by
  rw [div_eq_div_iff (sub_ne_zero.mpr (inv_injective.ne h)) (sub_ne_zero.mpr h.symm)]
  field_simp

/-- Restrict the reciprocal Vandermonde to any embedded alphabet.
Only pairs with their second index in I enter the crossing on the right. -/
theorem reciprocal_ratio (e : Fin m ↪ Fin n) (I : Finset (Fin m)) :
    (Matrix.vandermonde fun i => if i ∈ I then scalar n macT * (letter (e i))⁻¹
      else (letter (e i))⁻¹).det /
    (Matrix.vandermonde fun i => (letter (e i))⁻¹).det =
      (scalar n macT)^(I.card.choose 2) * crossing (Iᶜ.map e) (I.map e) := by
  have hx : Function.Injective (fun i => (letter (e i))⁻¹) :=
    inv_injective.comp (letter_injective.comp e.injective)
  rw [vandermonde_ratio _ _ hx]
  congr 1
  rw [crossing,prod_map,prod_comm]
  simp only [prod_map,map_sub,map_mul]
  refine prod_congr rfl fun j hj => prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := fun he => mem_compl.mp hj (he ▸ hi)
  exact reverse_factor (scalar n macT) (letter_ne_zero (e i)) (letter_ne_zero (e j))
    (letter_injective.ne (e.injective.ne hij))

/-- Reindex all subsets of a subalphabet by its ordered list of letters. -/
theorem sum_subalphabet {A : Type*} [AddCommMonoid A] (e : Fin m ↪ Fin n)
    (f : Finset (Fin n) → A) :
    ∑ J ∈ (univ.map e).powerset, f J =
      ∑ I ∈ (univ : Finset (Fin m)).powerset, f (I.map e) := by
  rw [sum_powerset, sum_powerset, card_map]
  refine sum_congr rfl fun r _ => ?_
  rw [powersetCard_map, sum_map]
  rfl

/-- The generating version of the Gaussian crossing sum (3) for
arbitrary subalphabets. Reciprocity supplies the required orientation.
There is no specialization of either Macdonald parameter. -/
theorem crossing_sum (B : Finset (Fin n)) (z : Localized n) :
    (∑ I ∈ B.powerset, z^I.card * (scalar n macT)^(I.card.choose 2) * crossing (B \ I) I) =
      ∏ i : Fin B.card, (1+z*(scalar n macT)^(i : ℕ)) := by
  let e := (B.orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = B := B.map_orderEmbOfFin_univ rfl
  let x := fun i => (letter (e i))⁻¹
  have hd : (Matrix.vandermonde x).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (inv_injective.comp (letter_injective.comp e.injective))
  have hs := sum_subalphabet e (fun I =>
    z^I.card * (scalar n macT)^(I.card.choose 2) * crossing (B \ I) I)
  rw [he] at hs
  rw [hs]
  have hV := vandermonde_sum z (scalar n macT) x
  rw [← mul_div_cancel_right₀ (∏ i : Fin B.card, (1+z*(scalar n macT)^(i : ℕ))) hd,
    ← hV, sum_div]
  refine sum_congr rfl fun I _ => ?_
  rw [card_map, mul_assoc, mul_div_assoc, reciprocal_ratio e]
  rw [show Iᶜ.map e = B \ I.map e by
    change (univ \ I).map e = _
    rw [Finset.map_sdiff, he]]

/-- The alternating sum needed in the product rule is one on the
empty block and zero on every nonempty block. The degree-zero
Vandermonde column gives the vanishing factor. -/
theorem crossing_cancel (B : Finset (Fin n)) :
    (∑ I ∈ B.powerset, (-1 : Localized n)^I.card * (scalar n macT)^(I.card.choose 2) *
        crossing (B \ I) I) = if B = ∅ then 1 else 0 := by
  rw [crossing_sum]
  split
  · subst B
    exact prod_eq_one fun i _ => Fin.elim0 i
  · rename_i hb
    have hpos : 0 < B.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hb)
    exact prod_eq_zero (mem_univ (⟨0,hpos⟩ : Fin B.card)) (by simp)

end SymFun.ColumnSplit
