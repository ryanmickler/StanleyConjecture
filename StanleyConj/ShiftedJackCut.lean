import StanleyConj.ShiftedCutTransfer

/-!
# Deletion identity for the norm-cleared shifted Jack pairing

Equation (1) of `notes/shifted_jack/shifted_strong_stanley.md` (12 December 2026).
The proof works at arbitrary
multiplicity, provided the defect is one and the same box is removable
from all three shapes. Only the final diagram application will use
multiplicity one.
-/

open SymFun MvPolynomial Finset UnionCorr.GrojProofs
open scoped Classical

noncomputable section
namespace ShiftedJack

local notation "K" => RatFunc ℚ
local notation "α" => jackAlpha
local notation "J" => jackJ α
variable {μ ν lam η β γ : YoungDiagram} {P : YoungDiagram → SymFun K}

open YoungDiagram SymFun.Jack613Aux
variable {ρ τ : YoungDiagram} {b : ℕ × ℕ} {t j k : ℕ}

open HookState

/-- A removable box has upper hook α and lower hook one. -/
theorem Corner.hooks (h : Corner μ b) :
    jackUpper α μ b = α ∧ jackLower α μ b = 1 := by
  simp [jackUpper,jackLower,arm,leg,h.1,h.2]

/-- Outside the distinguished row and column both hooks are unchanged. -/
theorem Cut.stable (m : Cut μ η b) {c : ℕ × ℕ}
    (hi : c.1 ≠ b.1) (hj : c.2 ≠ b.2) (s : HookState) :
    jackHook α s μ c = jackHook α s η c := by
  rcases b with ⟨t,j⟩
  cases s <;> simp only [jackHook,jackLower,jackUpper,arm,leg,m.row_eq hi,m.col_eq hj]

/-- The one-box Pieri product accounts for all changes of box ratios
outside the distinguished row. -/
theorem cf_restore (m : Cut μ η b) {c : ℕ × ℕ} (hc : c ∈ η.cells) :
    cf η μ c * (rowCell b μ c / rowCell b η c) =
      jackBox α μ c / jackBox α η c := by
  rcases b with ⟨t,j⟩
  rcases c with ⟨i,k⟩
  have hne := (m.mem.mp hc).1
  by_cases hi : i = t
  · subst i
    have hr (δ : YoungDiagram) : rowCell (t,j) δ (t,k) = jackBox α δ (t,k) :=
      if_pos ⟨rfl,hne⟩
    rw [hr,hr]
    simp [cf,mem_colNotRow,m.before.row,m.row]
  have hr (δ : YoungDiagram) : rowCell (t,j) δ (i,k) = 1 :=
    if_neg fun e => hi e.1
  rw [hr,hr,div_one,mul_one]
  exact cf_row m.sub (m.row_eq hi).symm (m.sub hc)

/-- The box ratio product on a whole diagram. -/
theorem boxes (μ : YoungDiagram) :
    ∏ c ∈ μ.cells, jackBox α μ c = jackC α μ / jackCU α μ := by
  rw [jackC,jackCU,← prod_div_distrib]
  exact prod_congr rfl fun c hc => if_pos hc

/-- Removing the new box from a product isolates its single factor. -/
theorem Cut.prod (m : Cut μ η b) (f : ℕ × ℕ → K) :
    ∏ c ∈ μ.cells, f c = f b * ∏ c ∈ η.cells, f c := by
  rw [← m.insert,prod_insert m.absent]

/-- The ordinary one-box derivative multiplier agrees with the input
correction from the vertical Pieri comparison. -/
theorem remove_eq_input (m : Cut μ η b) :
    removeFactor μ η = inputRatio b μ η := by
  have hp : jackVPieriCoeff α η μ = ∏ c ∈ η.cells, cf η μ c := by
    rw [JackWindow.pieri_cf,m.prod]
    have hb : cf η μ b = 1 := by
      rcases b with ⟨i,k⟩
      simp [cf,mem_colNotRow,m.before.row,m.row]
    rw [hb,one_mul]
  have hr : rowProd b μ = ∏ c ∈ η.cells, rowCell b μ c := by
    rw [rowProd,m.prod]; simp [rowCell]
  have hq : ∏ c ∈ η.cells, jackBox α μ c = α * (jackC α μ / jackCU α μ) := by
    have H := boxes μ
    have ha : α ≠ 0 := RatFunc.X_ne_zero
    rw [m.prod, jackBox,if_pos (show b ∈ μ.cells from m.corner.mem),m.corner.hooks.1,m.corner.hooks.2] at H
    rw [← H]
    field_simp
  have he : jackVPieriCoeff α η μ * (rowProd b μ / rowProd b η) =
      (α * (jackC α μ / jackCU α μ)) / (jackC α η / jackCU α η) := by
    rw [hp,hr,rowProd,← hq,← boxes,← prod_div_distrib,← prod_mul_distrib,← prod_div_distrib]
    exact prod_congr rfl fun c hc => cf_restore m hc
  have ha : α ≠ 0 := RatFunc.X_ne_zero
  rw [removeFactor,inputRatio,correction,m.eq]
  field_simp [row_ne,JackWindow.upper_ne,jackC_ne_zero] at he ⊢
  linear_combination he

/-- Defect-one reduction, in terms of the endpoint quotients for row
corrections. All three norm factors are included in the ratios. -/
theorem pairing_cut_ratios (hP : IsJackP α P) (m : Cut μ η b) (n : Cut ν β b)
    (l : Cut lam γ b) (hd : μ.size + ν.size = lam.size+1) :
    pairing P μ ν lam = inputRatio b μ η * inputRatio b ν β *
      outputRatio b lam γ * jackPair α P η β γ := by
  rw [pairing_first_cut hP m n.corner l.corner hd,remove_eq_input m,pair_cut hP n l]
  ring

/-- The factor at an old cell of the distinguished row or column.
The input uses state U in the row, the output uses L. -/
def crossCell (s : HookState) (b : ℕ × ℕ) (μ : YoungDiagram) (c : ℕ × ℕ) : K :=
  if c = b then 1 else if c.1 = b.1 then jackHook α s μ c
  else if c.2 = b.2 then jackHook α s.flip μ c else 1

/-- The product A (s = U) or B (s = L) from the deletion identity.
The corner is always omitted. -/
def cross (s : HookState) (b : ℕ × ℕ) (μ : YoungDiagram) :=
  ∏ c ∈ μ.cells, crossCell s b μ c

/-- Nonvanishing of every chosen Jack hook over the rational function field. -/
theorem hook_ne (s : HookState) (μ : YoungDiagram) (c : ℕ × ℕ) :
    jackHook α s μ c ≠ 0 := by
  cases s
  · exact jackUpper_alpha_ne_zero _ _
  · exact jackLower_alpha_ne_zero _ _

/-- Nonvanishing of the row and column factors. -/
theorem cross_ne (s : HookState) (b : ℕ × ℕ) (μ : YoungDiagram) : cross s b μ ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro c _
  unfold crossCell
  split_ifs <;> first | exact one_ne_zero | exact hook_ne _ _ _

/-- A hook assignment on the old diagram is compatible with the cut
when the indicated row and column have the specified opposite states. -/
def Fits (s : HookState) (b : ℕ × ℕ) (η : YoungDiagram) (f : ℕ × ℕ → HookState) : Prop :=
  ∀ c ∈ η.cells, (c.1 = b.1 → f c = s) ∧ (c.2 = b.2 → f c = s.flip)

/-- At every old cell the hook changes by precisely its cross factor. -/
theorem hook_compare (m : Cut μ η b) {s : HookState} {f : ℕ × ℕ → HookState}
    (hf : Fits s b η f) {c : ℕ × ℕ} (hc : c ∈ η.cells) :
    jackHook α (f c) μ c * crossCell s b η c =
      crossCell s b μ c * jackHook α (f c) η c := by
  have hn := (m.mem.mp hc).1
  rw [crossCell,crossCell,if_neg hn,if_neg hn]
  by_cases h : c.1 = b.1
  · rw [if_pos h,if_pos h,(hf c hc).1 h]
  rw [if_neg h,if_neg h]
  by_cases g : c.2 = b.2
  · rw [if_pos g,if_pos g,(hf c hc).2 g]
  rw [if_neg g,if_neg g,m.stable h g,mul_one,one_mul]

/-- Restoring a corner in a compatible assignment multiplies the product
by the quotient of the row and column factors and the new hook. -/
theorem hook_restore (m : Cut μ η b) {s : HookState} {f : ℕ × ℕ → HookState}
    (hf : Fits s b η f) :
    ∏ c ∈ μ.cells, jackHook α (f c) μ c =
      jackHook α (f b) μ b * (cross s b μ / cross s b η) *
        ∏ c ∈ η.cells, jackHook α (f c) η c := by
  rw [m.prod,mul_assoc,div_mul_eq_mul_div]
  congr 1
  rw [eq_div_iff (cross_ne _ _ _),cross,cross,m.prod (crossCell s b μ),
    show crossCell s b μ b = 1 by simp [crossCell],one_mul,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl fun c hc => hook_compare m hf hc

/-- For calculating the quotient use the row state on the old row
and its opposite everywhere else, including the new corner. -/
def canonical (s : HookState) (b c : ℕ × ℕ) : HookState :=
  if c.1 = b.1 ∧ c ≠ b then s else s.flip

/-- This assignment satisfies both prescriptions because the missing
corner is the only intersection. -/
theorem canonical_fits (m : Cut μ η b) (s : HookState) : Fits s b η (canonical s b) := by
  intro c hc
  have hn := (m.mem.mp hc).1
  exact ⟨fun h => if_pos ⟨h,hn⟩,fun h => if_neg fun e => hn (Prod.ext e.1 h)⟩

/-- Canonical input product in terms of the lower norm factor. -/
theorem canonical_input (b : ℕ × ℕ) (μ : YoungDiagram) :
    ∏ c ∈ μ.cells, jackHook α (canonical U b c) μ c = jackC α μ / rowProd b μ := by
  rw [jackC,rowProd,← prod_div_distrib]
  refine prod_congr rfl fun c hc => ?_
  unfold canonical rowCell
  split
  · rw [jackHook,jackBox,if_pos hc]
    field_simp [jackLower_alpha_ne_zero,jackUpper_alpha_ne_zero]
  · simp [jackHook]

/-- Canonical output product in terms of the upper norm factor. -/
theorem canonical_output (b : ℕ × ℕ) (μ : YoungDiagram) :
    ∏ c ∈ μ.cells, jackHook α (canonical L b c) μ c = jackCU α μ * rowProd b μ := by
  rw [jackCU,rowProd,← prod_mul_distrib]
  refine prod_congr rfl fun c hc => ?_
  unfold canonical rowCell
  split
  · rw [jackHook,jackBox,if_pos hc]
    field_simp [jackUpper_alpha_ne_zero]
  · simp [jackHook]

/-- Restoring an input box contributes A(μ)/A(η). -/
theorem input_cross (m : Cut μ η b) :
    inputRatio b μ η = cross U b μ / cross U b η := by
  have he := hook_restore m (canonical_fits m U)
  rw [canonical_input,canonical_input,show canonical U b b = L by simp [canonical],
    jackHook,m.corner.hooks.2,one_mul] at he
  rw [inputRatio,correction,m.eq]
  field_simp [row_ne,cross_ne,jackC_ne_zero] at he ⊢
  linear_combination he

/-- Restoring the output box contributes α B(λ)/B(γ). -/
theorem output_cross (l : Cut lam γ b) :
    outputRatio b lam γ = α * (cross L b lam / cross L b γ) := by
  have he := hook_restore l (canonical_fits l L)
  rw [canonical_output,canonical_output,show canonical L b b = U by simp [canonical],
    jackHook,l.corner.hooks.1] at he
  rw [outputRatio,correction,l.eq]
  field_simp [row_ne,cross_ne,JackWindow.upper_ne] at he ⊢
  linear_combination he

/-- **Common corner deletion.** See `notes/shifted_jack/shifted_strong_stanley.md`
(12 December 2026), §3, equation (1).
For any three partitions of defect one sharing a removable corner,
the shifted pairing is the reduced ordinary pairing times the three
hook quotients and α. There is no Schur multiplicity assumption. -/
theorem pairing_common_corner (hP : IsJackP α P) (m : Cut μ η b) (n : Cut ν β b)
    (l : Cut lam γ b) (hd : μ.size + ν.size = lam.size+1) :
    pairing P μ ν lam = α * (cross U b μ * cross U b ν * cross L b lam /
      (cross U b η * cross U b β * cross L b γ)) * jackPair α P η β γ := by
  rw [pairing_cut_ratios hP m n l hd,input_cross m,input_cross n,output_cross l]
  field_simp [cross_ne]

end ShiftedJack
