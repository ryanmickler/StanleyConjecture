import StanleyConj.ShiftedMolev
import StanleyConj.ShiftedJackMain

/-!
# Monic and integral shifted coefficients

Alexandersson and Mickler, *New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3, §4, p. 23](https://arxiv.org/pdf/2309.13870v3#page=23),
write the first input twice in the denominator above Conjecture 4.1.
We derive the symmetric denominator from multiplication. At parameter
one the repeated denominator would give a false hook-product criterion.
-/

open YoungDiagram SymFun Finset MacCongruence UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
variable {P : YoungDiagram → SymFun K}

/-- The shifted Jack function whose highest part is monic. -/
def shiftedP (P : YoungDiagram → SymFun K) (μ : YoungDiagram) :=
  shift P (P μ)

/-- Change of basis from the integral product to the monic product.
Each input contributes its own lower hook product in the denominator. -/
def monicCoeff (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) :=
  lrCoeff P μ ν lam * jackC α lam / (jackC α μ * jackC α ν)

/-- Linearity of the shift gives the same change of basis as for
ordinary Jack functions. -/
theorem shiftedJ_eq (P : YoungDiagram → SymFun K) (μ : YoungDiagram) :
    shiftedJ P μ = jackC α μ • shiftedP P μ := by
  rw [shiftedJ,jackJ,map_smul,shiftedP]

/-- The symmetric ratio of hook products is the coefficient in the
monic shifted multiplication rule. -/
theorem shiftedP_mul (hP : IsJackP α P) (μ ν : YoungDiagram) :
    shiftedP P μ * shiftedP P ν =
      ∑ κ ∈ sizeLE (μ.size + ν.size), monicCoeff P μ ν κ • shiftedP P κ := by
  have h := shiftedJ_mul hP μ ν
  rw [shiftedJ_eq,shiftedJ_eq,smul_mul_assoc,mul_smul_comm,smul_smul] at h
  have he := congrArg (fun v => (jackC α μ * jackC α ν)⁻¹ • v) h
  rw [inv_smul_smul₀ (mul_ne_zero (jackC_ne_zero μ) (jackC_ne_zero ν)),smul_sum] at he
  refine he.trans (sum_congr rfl fun κ _ => ?_)
  rw [shiftedJ_eq,smul_smul,smul_smul,monicCoeff,div_eq_inv_mul,mul_assoc]

/-- The product of the two lower input hook products and the upper
output product clears the monic coefficient to the shifted pairing. -/
theorem pairing_eq_monic (P : YoungDiagram → SymFun K) (μ ν lam : YoungDiagram) :
    pairing P μ ν lam =
      jackC α μ * jackC α ν * jackCU α lam * monicCoeff P μ ν lam := by
  have he : jackNorm α lam = jackCU α lam * jackC α lam := by
    rw [jackNorm,prod_mul_distrib,jackC,jackCU]
  have hn := jackNorm_ne_zero lam
  unfold monicCoeff lrCoeff
  field_simp [jackC_ne_zero]
  rw [he]
  ring

namespace Molev

/-- One-row containment in zero-based coordinates. -/
private theorem in_row {i j n : ℕ} : (i,j) ∈ rect n 1 ↔ i = 0 ∧ j < n := by
  rw [mem_iff_lt_rowLen,rowLen_rect]
  split <;> omega

/-- A single box times a nonempty row has diagonal coefficient
equal to the row length. There is one unbarred label and no growth. -/
theorem box_row_diagonal {n : ℕ} (hn : 0 < n) :
    shiftedLR (rect 1 1) (rect n 1) (rect n 1) = n := by
  let T : Filling := ⟨fun _ _ => 0, fun _ t => (rect n 1).rowLen t⟩
  have hv : Valid (rect 1 1) (rect n 1) (rect n 1) T := by
    constructor
    · constructor
      · intros; rfl
      · intros; exact le_rfl
      · intro a b j h hb
        have := (in_row.mp hb).1
        omega
      · intro j h
        have := (in_row.mp h).2
        exact in_row.mpr ⟨rfl,by omega⟩
    · intros; rfl
    · intros; rfl
    · intro k t
      simp [T,rowLen_rect]
    · intros; exact Or.inl rfl
  have ht : tabs (rect 1 1) (rect n 1) (rect n 1) = {T} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_tabs.mpr hv,?_⟩
    intro S hs
    have v := mem_tabs.mp hs
    have he : S.e = T.e := by
      funext a j
      by_cases h : (a,j) ∈ rect 1 1
      · exact (in_row.mp (mem_iff_lt_rowLen.mpr (v.bound_cell h))).1
      · exact v.empty _ _ h
    have hr : S.r = T.r := funext fun k => funext fun t =>
      le_antisymm (v.le k t) ((v.start t).symm.le.trans (v.mono t (Nat.zero_le k)))
    exact congrArg₂ Filling.mk he hr
  rw [shiftedLR,doubleLR,ht,total,sum_singleton,wt]
  have hl : loose (rect 1 1) T = {(0,0)} := by
    ext ⟨i,j⟩
    simp [loose,in_row,Free,T]
  rw [hl,prod_singleton]
  simp [left,right,T,rowLen_rect]

/-- At one, every choice of hook on a box has the same value. -/
theorem product_one (μ ν lam : YoungDiagram) (D : StanleyDiagram μ ν lam) :
    StanleyDiagram.stanleyProduct (jackHook (1 : ℚ)) D =
      jackC 1 μ * jackC 1 ν * jackC 1 lam := by
  have h (u : HookState) : jackHook (1 : ℚ) u = jackLower 1 := by
    cases u
    · funext ρ c; simp [jackHook,jackUpper,jackLower]; ring
    · rfl
  simp only [StanleyDiagram.stanleyProduct,h,jackC]
  rw [← prod_coe_sort μ.cells (jackLower (1 : ℚ) μ),
    ← prod_coe_sort ν.cells (jackLower (1 : ℚ) ν),
    ← prod_coe_sort lam.cells (jackLower (1 : ℚ) lam)]

/-- With the repeated first denominator of the display on p. 23, the
test gives one on ((2),(1),(2)). The actual normalized value at one
is eight and every possible product is four. -/
theorem repeated_denominator_counterexample :
    let μ := rect 2 1
    let ν := rect 1 1
    let C := (shiftedLR μ ν μ : ℚ)
    let H := jackC (1 : ℚ)
    C * H ν / H μ = 1 ∧ C * H μ * H ν * H μ = 8 ∧
      ∀ D : StanleyDiagram μ ν μ, StanleyDiagram.stanleyProduct (jackHook (1 : ℚ)) D = 4 := by
  have hc : shiftedLR (rect 2 1) (rect 1 1) (rect 2 1) = 2 :=
    (swap _ _ _ (fun k => -k)).trans (box_row_diagonal (by decide) |>.trans (by norm_num))
  have hleg (n j : ℕ) : (rect n 1).leg (0,j) = 0 := by
    have h : (rect n 1).colLen j ≤ 1 := by
      by_contra! he
      exact one_ne_zero (in_row.mp (mem_iff_lt_colLen.mpr he)).1
    simp only [leg]
    omega
  have h₁ : jackC (1 : ℚ) (rect 1 1) = 1 := by
    have he : (rect 1 1).cells = {(0,0)} := by ext ⟨i,j⟩; simp [in_row]
    rw [jackC,he]
    norm_num [jackLower,arm,hleg,rowLen_rect]
  have h₂ : jackC (1 : ℚ) (rect 2 1) = 2 := by
    have he : (rect 2 1).cells = {(0,0),(0,1)} := by
      ext ⟨i,j⟩
      simp only [mem_cells,in_row,mem_insert,mem_singleton,Prod.mk.injEq]
      omega
    rw [jackC,he]
    norm_num [jackLower,arm,hleg,rowLen_rect]
  dsimp only
  norm_num [product_one,hc,h₁,h₂]

end Molev
end ShiftedJack
