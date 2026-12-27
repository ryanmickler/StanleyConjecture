import StanleyConj.MacdonaldSchubert

/-!
# Crossing identities for the two-block Hecke sum

For the grouping in `bottom_positions.md` (17 December 2026, version
`585b6fbf46c8`), (2) and (6), we work directly with rational functions.
The identities below give the coefficient after moving one letter
through a block and then summing over its possible original positions.
-/

noncomputable section
open Finset MvPolynomial KnopInterp
namespace SymFun.ColumnSplit.Schubert

variable {n : ℕ}

/-- A crossing between single letters, with the first in the selected block. -/
def pair (i j : Fin n) : Localized n :=
  (scalar n macT * letter i - letter j) / (letter i - letter j)

/-- Product of the single-letter factors. -/
theorem crossing_eq (A B : Finset (Fin n)) :
    crossing A B = ∏ i ∈ A, ∏ j ∈ B, pair i j := by
  simp only [crossing, pair, letter, scalar, RingHom.comp_apply, map_sub, map_mul]

/-- Renaming the letters transports a single crossing. -/
theorem embed_pair (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    embed σ.toEmbedding (pair i j) = pair (σ i) (σ j) := by
  simp only [pair, scalar, letter, RingHom.comp_apply, map_div₀, map_sub,
    map_mul, embed_apply, Equiv.coe_toEmbedding, rename_C, rename_X]

/-- Constants are unchanged by permutations of the alphabet. -/
theorem embed_scalar (σ : Equiv.Perm (Fin n)) (u : QQt) :
    embed σ.toEmbedding (scalar n u) = scalar n u := by
  rw [scalar, RingHom.comp_apply, embed_apply, rename_C]

/-- Rational action of `g = tH` on two consecutive letters. -/
def step (x y : Fin n) (f : Localized n) : Localized n :=
  (pair x y - scalar n macT) * f +
    pair y x * embed (Equiv.swap x y).toEmbedding f

/-- The rational action agrees with the normalized polynomial operator. -/
theorem step_poly (i : Fin n) (f : Alphabet (n+1)) :
    algebraMap _ (Localized (n+1)) (macT • positionHecke (n+1) i.val f) =
      step i.castSucc i.succ (algebraMap _ (Localized (n+1)) f) := by
  let ι := algebraMap (Alphabet (n+1)) (Localized (n+1))
  have hd := congrArg ι (ddiff_spec i f)
  rw [map_mul, map_sub, map_sub] at hd
  have hn : letter i.castSucc - letter i.succ ≠ 0 :=
    sub_ne_zero.mpr (letter_injective.ne Fin.castSucc_lt_succ.ne)
  have hr := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hn))
  rw [positionHecke, heckeBarN, dite_eq_left i.isLt, LinearMap.smul_apply,
    smul_inv_smul₀ _root_.macT_ne_zero, heckeBar_apply, smul_eq_C_mul, map_sub, map_mul,
    map_mul, map_sub, map_sub, map_one, map_one, step, embed_apply]
  change ι (sw i f) - (1 - scalar (n+1) macT) * (letter i.succ * ι (ddiff i f)) =
    (pair i.castSucc i.succ - _) * ι f + pair i.succ i.castSucc * ι (sw i f)
  change (letter i.castSucc - letter i.succ) * ι (ddiff i f) = ι f - ι (sw i f) at hd
  rw [show ι f = _ from (sub_eq_iff_eq_add.mp hd.symm)]
  unfold pair
  field_simp
  ring

/-- The three-letter identity when a crossing is added on the left. -/
theorem pair_insert {i x z : Fin n} (hix : i ≠ x) (hiz : i ≠ z) (hxz : x ≠ z) :
    pair x z * (pair i z - scalar n macT) =
      pair x i * (pair i z - scalar n macT) +
        (pair x z - scalar n macT) * (pair i x - scalar n macT) := by
  have h₁ := sub_ne_zero.mpr (letter_injective.ne hix)
  have h₂ := sub_ne_zero.mpr (letter_injective.ne hix.symm)
  have h₃ := sub_ne_zero.mpr (letter_injective.ne hiz)
  have h₄ := sub_ne_zero.mpr (letter_injective.ne hxz)
  unfold pair
  field_simp
  ring

/-- Transport the correction for an earlier letter through one more step. -/
theorem pair_step {i x y : Fin n} (hix : i ≠ x) (hiy : i ≠ y) (hxy : x ≠ y) :
    (pair x y - scalar n macT) * (pair i x - scalar n macT) +
      pair y x * (pair i y - scalar n macT) =
      pair i x * (pair i y - scalar n macT) := by
  have h₁ := sub_ne_zero.mpr (letter_injective.ne hix)
  have h₂ := sub_ne_zero.mpr (letter_injective.ne hiy)
  have h₃ := sub_ne_zero.mpr (letter_injective.ne hxy)
  have h₄ := sub_ne_zero.mpr (letter_injective.ne hxy.symm)
  unfold pair
  field_simp
  ring

/-- Partial fractions for the correction to the no-move contribution.
Induction uses the same identity at two different outside letters. -/
theorem correction (A : Finset (Fin n)) {z : Fin n} (hz : z ∉ A) :
    crossing A {z} = scalar n macT ^ A.card +
      ∑ i ∈ A, crossing (A.erase i) {i} * (pair i z - scalar n macT) := by
  induction A using Finset.induction_on generalizing z with
  | empty => simp [crossing]
  | @insert x A hx ih =>
    obtain ⟨hzx,hza⟩ := not_or.mp (mt mem_insert.mpr hz)
    have left (B : Finset (Fin n)) (h : x ∉ B) (u : Fin n) :
        crossing (insert x B) {u} = pair x u * crossing B {u} := by
      simp only [crossing_eq, prod_insert h, prod_singleton]
    rw [left A hx, card_insert_of_notMem hx, sum_insert hx, erase_insert hx,
      ih hza, ih hx, pow_succ, mul_add, add_mul, mul_sum, sum_mul]
    have he : ∀ i ∈ A, crossing ((insert x A).erase i) {i} *
        (pair i z - scalar n macT) =
        pair x z * (crossing (A.erase i) {i} * (pair i z - scalar n macT)) -
          crossing (A.erase i) {i} * (pair i x - scalar n macT) * (pair x z - scalar n macT) := by
      intro i hi
      have hix : i ≠ x := ne_of_mem_of_not_mem hi hx
      rw [erase_insert_of_ne hix.symm, left _ (fun h => hx (mem_of_mem_erase h))]
      linear_combination -crossing (A.erase i) {i} *
        pair_insert hix (ne_of_mem_of_not_mem hi hza) (Ne.symm hzx)
    rw [sum_congr rfl he, sum_sub_distrib]
    ring

end SymFun.ColumnSplit.Schubert
