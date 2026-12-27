import StanleyConj.MacdonaldColumnEigen
import StanleyConj.MacdonaldFlowPieri

/-!
# Removing the first column of a Macdonald polynomial

Our note `column_lowering.md`, 16 December 2026, §2, (8). We work first in
the monic basis. The eigenvalue is the product of the upper hooks of the
first column. In the integral basis both hook products occur. The resulting
norm quotient is what is needed for the scalar coefficient in (6).

We use the library proofs of Macdonald, *Symmetric Functions and Hall
Polynomials*, 2nd ed. (1995), VI (4.10), (4.15), pp. 323–325, and
VI (6.24)(iv), pp. 340–341. Only the restored diagram in the vertical
Pieri sum has at most as many rows as the alphabet has letters.
-/

noncomputable section
open Finset MvPolynomial YoungDiagram MacdonaldFlow
namespace SymFun.ColumnSplit

variable {n : ℕ} {P : YoungDiagram → SymFun QQt} {μ ν : YoungDiagram}

/-- Deletion of a column cannot increase the number of rows. -/
theorem shortened_length (μ : YoungDiagram) : (shortened μ).length ≤ μ.length := by
  change (remainder μ).colLen 0 ≤ μ.colLen 0
  rw [colLen_remainder]
  exact μ.colLen_anti _ _ (by decide)

/-- Knowing the height of the removed column and the remaining diagram
determines every row of the original diagram. -/
theorem shortened_injective (hlen : μ.length = ν.length)
    (h : shortened μ = shortened ν) : μ = ν := by
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  change (i,j) ∈ μ ↔ (i,j) ∈ ν
  rw [mem_iff_lt_colLen, mem_iff_lt_colLen]
  cases j with
  | zero => rw [show μ.colLen 0 = ν.colLen 0 from hlen]
  | succ j =>
    change remainder μ = remainder ν at h
    rw [← colLen_remainder, ← colLen_remainder, h]

/-- For a diagram with exactly n rows the monic polynomial in n letters
is the product of the letters times the polynomial of the shortened
diagram. This includes the empty alphabet. -/
theorem determinant_shift (hp : IsMacdonaldP macQ macT P) (h : μ.length = n) :
    toPoly n (P μ) = (∏ i : Fin n, X i) * toPoly n (P (shortened μ)) := by
  classical
  subst n
  by_cases hz : μ.length = 0
  · have he : shortened μ = μ := by
      apply YoungDiagram.ext
      ext ⟨i,j⟩
      have ha := shortened_length μ
      have h1 := (shortened μ).colLen_anti 0 j (Nat.zero_le j)
      have h2 := μ.colLen_anti 0 j (Nat.zero_le j)
      change (i,j) ∈ shortened μ ↔ (i,j) ∈ μ
      rw [mem_iff_lt_colLen,mem_iff_lt_colLen]
      unfold YoungDiagram.length at *
      omega
    rw [he]
    have hx : (∏ i : Fin μ.length, (X i : Alphabet μ.length)) = 1 := by
      exact prod_eq_one fun i _ => False.elim (by have := i.isLt; omega)
    rw [hx,one_mul]
  have hv := macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds P hp (remainder μ)
    μ.length (Nat.pos_of_ne_zero hz)
  rw [← sum_erase_add _ _ (mem_restore μ),restore_coeff,one_smul] at hv
  have he : toPoly μ.length (eFun μ.length : SymFun QQt) =
      ∏ i : Fin μ.length, X i := by
    rw [toPoly_eFun,esymm,show powersetCard μ.length (univ : Finset (Fin μ.length)) =
      {univ} by simpa using powersetCard_self (univ : Finset (Fin μ.length)),sum_singleton]
  change _ = _ * toPoly μ.length (P (remainder μ))
  rw [mul_comm,← he,← map_mul,hv,map_add,map_sum]
  symm
  apply add_eq_right.mpr
  refine sum_eq_zero fun ρ hρ => ?_
  rw [map_smul,macdonald1995_vi_eq_4_10_p_eq_zero_few_variables hp
    (otherPieriTerms_bounds (μ := μ) hρ).2.1,smul_zero]

/-- The factor of each sort of hook in the first column. -/
def firstHooks (H : YoungDiagram → ℕ × ℕ → QQt) (μ : YoungDiagram) : QQt :=
  ∏ i : Fin μ.length, H μ (i,0)

/-- A cell outside column zero has the same arm and leg after translation.
Partitioning the hook product by that column works for any function of
the two lengths. -/
theorem split_hooks (μ : YoungDiagram) (f : ℕ → ℕ → QQt) :
    (∏ c ∈ μ.cells, f (μ.arm c) (μ.leg c)) =
      firstHooks (fun ρ c => f (ρ.arm c) (ρ.leg c)) μ *
        ∏ c ∈ (shortened μ).cells, f ((shortened μ).arm c) ((shortened μ).leg c) := by
  rw [← prod_filter_mul_prod_filter_not (s := μ.cells) (p := fun c => c.2 = 0)]
  congr 1
  · unfold firstHooks
    symm
    refine prod_bij (fun i _ => (i.val,0)) ?_ ?_ ?_ (by intros; rfl)
    · intro i _
      exact mem_filter.mpr ⟨mem_iff_lt_colLen.mpr i.isLt,rfl⟩
    · intro i _ j _ he
      exact Fin.ext (Prod.mk.inj he).1
    · rintro ⟨i,j⟩ h
      obtain ⟨hm,rfl⟩ := mem_filter.mp h
      exact ⟨⟨i,mem_iff_lt_colLen.mp hm⟩, mem_univ _,rfl⟩
  · change _ = ∏ c ∈ (remainder μ).cells, f ((remainder μ).arm c) ((remainder μ).leg c)
    symm
    refine prod_bij (fun c _ => (c.1,c.2+1)) ?_ ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      have hm := mem_iff_lt_colLen.mp (show (i,j) ∈ remainder μ from h)
      rw [colLen_remainder] at hm
      exact mem_filter.mpr ⟨mem_iff_lt_colLen.mpr hm, Nat.succ_ne_zero _⟩
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _
      simp
    · rintro ⟨i,_|j⟩ h
      · exact False.elim ((mem_filter.mp h).2 rfl)
      have hm := mem_iff_lt_colLen.mp (show (i,j+1) ∈ μ from (mem_filter.mp h).1)
      rw [← colLen_remainder] at hm
      exact ⟨(i,j),mem_iff_lt_colLen.mpr hm,rfl⟩
    · rintro ⟨i,j⟩ _
      simp only [YoungDiagram.arm,YoungDiagram.leg,rowLen_remainder,colLen_remainder]
      congr 1
      omega

/-- On full height, the generating eigenvalue at one is the upper
first-column hook product. The determinant shift cancels the denominator. -/
theorem lower_monic (hp : IsMacdonaldP macQ macT P) (h : μ.length = n) :
    lower univ (toPoly n (P μ)) =
      scalar n (firstHooks (macUpper macQ macT) μ) *
        algebraMap (Alphabet n) (Localized n) (toPoly n (P (shortened μ))) := by
  subst n
  rw [lower_eq_difference, difference_P hp 1 le_rfl]
  have he : (∏ i : Fin μ.length,
      (1-1*scalar μ.length (macQ ^ μ.rowLen i * macT ^ (μ.length-1-(i : ℕ))))) =
        scalar μ.length (firstHooks (macUpper macQ macT) μ) := by
    rw [firstHooks,map_prod]
    refine prod_congr rfl fun i _ => ?_
    have hi : 0 < μ.rowLen i := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr i.isLt)
    simp only [one_mul,macUpper,YoungDiagram.arm,YoungDiagram.leg,Nat.sub_zero,
      Nat.sub_add_cancel hi, map_sub,map_one]
    rw [show μ.colLen 0 - i.val - 1 = μ.length - 1 - i.val by
      unfold YoungDiagram.length; omega]
  have hd : denominator (univ : Finset (Fin μ.length)) ≠ 0 := by
    rw [denominator,map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => letter_ne_zero i
  rw [he,determinant_shift hp (μ := μ) rfl,map_mul,div_eq_iff hd,denominator]
  ac_rfl

/-- Lowering on an arbitrary block is additive. -/
theorem lower_add (B : Finset (Fin n)) (f g : Alphabet n) :
    lower B (f + g) = lower B f + lower B g := by
  simp only [lower, map_add, mul_add, add_mul, sum_add_distrib, add_div]

/-- A scalar in the parameter field factors out of the lowering operator. -/
theorem lower_smul (B : Finset (Fin n)) (c : QQt) (f : Alphabet n) :
    lower B (c • f) = scalar n c * lower B f := by
  rw [lower_eq_difference,lower_eq_difference,← mul_div_assoc,smul_eq_C_mul,
    difference,difference,mul_sum]
  congr 1
  refine sum_congr rfl fun I _ => ?_
  simp only [shifted,shiftOp,map_mul,aeval_C,scalar,RingHom.comp_apply]
  ac_rfl

/-- The integral normalization separates into the lower hooks of column
zero and the lower hooks of the remaining diagram. -/
theorem macC_column (μ : YoungDiagram) :
    macC macQ macT μ = firstHooks (macLower macQ macT) μ * macC macQ macT (shortened μ) :=
  split_hooks μ (fun a l => 1 - macQ ^ a * macT ^ (l+1))

/-- The product of the upper hooks separates in the same way. -/
theorem upper_column (μ : YoungDiagram) :
    upper μ = firstHooks (macUpper macQ macT) μ * upper (shortened μ) :=
  split_hooks μ (fun a l => 1 - macQ ^ (a+1) * macT ^ l)

/-- The factor removed from the integral norm is the product of both
sorts of hooks on the first column. -/
theorem norm_column (μ : YoungDiagram) :
    macNorm macQ macT μ / macNorm macQ macT (shortened μ) =
      firstHooks (macUpper macQ macT) μ * firstHooks (macLower macQ macT) μ := by
  have he (ρ : YoungDiagram) : macNorm macQ macT ρ = upper ρ * macC macQ macT ρ :=
    prod_mul_distrib
  rw [div_eq_iff (MacCongruence.macNorm_ne_zero _),he,he,upper_column μ,macC_column μ]
  ac_rfl

/-- Formula (8) in the column note for full height. The quotient of norms
exactly compensates for replacing the output by its shortened diagram. -/
theorem lower_integral (hp : IsMacdonaldP macQ macT P) (h : μ.length = n) :
    lower univ (toPoly n (macJ macQ macT P μ)) =
      scalar n (macNorm macQ macT μ / macNorm macQ macT (shortened μ)) *
        algebraMap (Alphabet n) (Localized n)
          (toPoly n (macJ macQ macT P (shortened μ))) := by
  rw [macJ,macJ,map_smul,map_smul,lower_smul,lower_monic hp h,norm_column,
    macC_column μ,smul_eq_C_mul,map_mul,map_mul,map_mul]
  change _ = _ * (scalar n _ * _)
  ac_rfl

end SymFun.ColumnSplit
