import StanleyConj.JackWindow
import StanleyConj.MaxFillCancel

/-!
# Extending a Stanley diagram from a rectangular window

R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=9), Definition 2.7,
p. 9 and Theorem 2.10, pp. 10–11. In the case of a window formed by deleting
initial rows and columns, extend any hook assignment by matching exterior states
on the first input and the output. The exterior counts cancel in the weight.
The flipped output hooks supply the remaining factors in the integral pairing.
-/

noncomputable section
open YoungDiagram Finset
namespace SymFun.JackWindow

local notation "K" => RatFunc ℚ
variable {a b : ℕ} {μ ν lam : YoungDiagram} {P : YoungDiagram → SymFun K}

/-- The exterior factors of the integral pairing use the opposite output
hooks to the coefficient denominator. -/
def flippedExterior (a b : ℕ) (lam : YoungDiagram) : K :=
  ∏ c ∈ exterior a b lam, jackHook jackAlpha (exteriorState a c).flip lam c

/-- The output norm splits into the two choices of exterior hook and the
norm of the translated diagram. -/
private theorem norm_split (a b : ℕ) (lam : YoungDiagram) :
    jackNorm jackAlpha lam =
      exteriorProduct a b lam * flippedExterior a b lam * jackNorm jackAlpha (crop a b lam) := by
  rw [jackNorm, prod_split a b lam, exteriorProduct, flippedExterior, ← prod_mul_distrib]
  congr 1
  · refine prod_congr rfl fun c _ => ?_
    cases exteriorState a c <;> simp [jackHook, mul_comm]
  · refine prod_congr rfl fun c _ => ?_
    exact congrArg₂ (· * ·) (hook_shift a b lam c .U) (hook_shift a b lam c .L)

/-- The norm-cleared form of locality. The denominator exterior product cancels
against the output norm, leaving the flipped exterior product. -/
theorem pairing_crop (hP : IsJackP jackAlpha P) (hle : μ ≤ lam)
    (h : Covers a b μ lam) (ν : YoungDiagram) :
    jackPair jackAlpha P μ ν lam = exteriorProduct a b μ * flippedExterior a b lam *
      jackPair jackAlpha P (crop a b μ) ν (crop a b lam) := by
  have he := (div_eq_iff (norm_ne lam)).mp (coefficient_crop hP hle h ν)
  rw [he, norm_split a b lam, exteriorFactor]
  field_simp [exteriorProduct_ne, norm_ne]

/-- Extend an assignment on translated cells by the common exterior choice.
The coordinates are row first, column second. -/
def place (a b : ℕ) (f : ℕ × ℕ → HookState) (c : ℕ × ℕ) : HookState :=
  if c.1 < a ∨ c.2 < b then exteriorState a c else f (c.1 - a, c.2 - b)

/-- The extended state on a retained cell is its local state. -/
@[simp] theorem place_shift (a b : ℕ) (f : ℕ × ℕ → HookState) (c : ℕ × ℕ) :
    place a b f (shift a b c) = f c := by
  simp [place, shift]

/-- Restrict three coordinate assignments to the cells of their diagrams. -/
def diagram (μ ν lam : YoungDiagram) (x y z : ℕ × ℕ → HookState) : StanleyDiagram μ ν lam :=
  (fun c => x c, fun c => y c, fun c => z c)

/-- Extend the first and third assignments to the ambient diagrams. The
second input is unchanged by windowing. -/
def extendDiagram (a b : ℕ) (μ ν lam : YoungDiagram) (x y z : ℕ × ℕ → HookState) :
    StanleyDiagram μ ν lam :=
  diagram μ ν lam (place a b x) y (place a b z)

/-- Each extension adds precisely the number of exterior cells in state L. -/
private theorem numL_place (a b : ℕ) (ρ : YoungDiagram) (x : ℕ × ℕ → HookState) :
    StanleyDiagram.numL (fun c : ρ.cells => place a b x c) =
      ((exterior a b ρ).filter fun c => exteriorState a c = .L).card +
        StanleyDiagram.numL (fun c : (crop a b ρ).cells => x c) := by
  rw [MaxFill.numL_coe, MaxFill.numL_coe, card_filter, card_filter, card_filter,
    cells_split a b ρ, sum_union (disjoint_shift a b ρ), sum_image (shift_injective a b).injOn]
  congr 1
  · refine sum_congr rfl fun c hc => ?_
    rw [place, if_pos (mem_filter.mp hc).2]
  · simp only [place_shift]

/-- A covered interval has matching exterior states on the input and output.
The extension therefore preserves the weight of every diagram. -/
theorem weight_extendDiagram (hle : μ ≤ lam) (h : Covers a b μ lam)
    (ν : YoungDiagram) (x y z : ℕ × ℕ → HookState) :
    StanleyDiagram.weight (extendDiagram a b μ ν lam x y z) =
      StanleyDiagram.weight (diagram (crop a b μ) ν (crop a b lam) x y z) := by
  simp only [StanleyDiagram.weight, extendDiagram, diagram, numL_place, h.exterior_eq hle,
    Nat.cast_add]
  ring

/-- Multiplying the hooks of an extended input separates the exterior hooks
from the unchanged hooks of the translated input. -/
private theorem input_product (a b : ℕ) (ρ : YoungDiagram) (x : ℕ × ℕ → HookState) :
    ∏ c : ρ.cells, jackHook jackAlpha (place a b x c) ρ c =
      exteriorProduct a b ρ *
        ∏ c : (crop a b ρ).cells, jackHook jackAlpha (x c) (crop a b ρ) c := by
  rw [prod_coe_sort ρ.cells (fun c => jackHook jackAlpha (place a b x c) ρ c),
    prod_coe_sort (crop a b ρ).cells (fun c => jackHook jackAlpha (x c) (crop a b ρ) c),
    prod_split a b ρ, exteriorProduct]
  congr 1
  · refine prod_congr rfl fun c hc => ?_
    rw [place, if_pos (mem_filter.mp hc).2]
  · simp only [place_shift, hook_shift]

/-- On the output all hooks are flipped, including the exterior hooks. -/
private theorem output_product (a b : ℕ) (ρ : YoungDiagram) (z : ℕ × ℕ → HookState) :
    ∏ c : ρ.cells, jackHook jackAlpha (place a b z c).flip ρ c =
      flippedExterior a b ρ *
        ∏ c : (crop a b ρ).cells, jackHook jackAlpha (z c).flip (crop a b ρ) c := by
  rw [prod_coe_sort ρ.cells (fun c => jackHook jackAlpha (place a b z c).flip ρ c),
    prod_coe_sort (crop a b ρ).cells (fun c => jackHook jackAlpha (z c).flip (crop a b ρ) c),
    prod_split a b ρ, flippedExterior]
  congr 1
  · refine prod_congr rfl fun c hc => ?_
    rw [place, if_pos (mem_filter.mp hc).2]
  · simp only [place_shift, hook_shift]

/-- If a diagram in the window gives the integral Jack pairing and has weight
zero, extending it across the common exterior gives both conclusions for the
original triple. This uses `pairing_crop` for the value and the matching
exterior assignments for the weight. -/
theorem extend_pairing (hP : IsJackP jackAlpha P) (hle : μ ≤ lam)
    (h : Covers a b μ lam) (x y z : ℕ × ℕ → HookState)
    (hw : jackPair jackAlpha P (crop a b μ) ν (crop a b lam) =
        StanleyDiagram.value (jackHook jackAlpha) (diagram (crop a b μ) ν (crop a b lam) x y z) ∧
      StanleyDiagram.weight (diagram (crop a b μ) ν (crop a b lam) x y z) = 0) :
    jackPair jackAlpha P μ ν lam =
        StanleyDiagram.value (jackHook jackAlpha) (extendDiagram a b μ ν lam x y z) ∧
      StanleyDiagram.weight (extendDiagram a b μ ν lam x y z) = 0 := by
  refine ⟨?_, (weight_extendDiagram hle h ν x y z).trans hw.2⟩
  rw [pairing_crop hP hle h, hw.1]
  simp only [StanleyDiagram.value, extendDiagram, diagram, input_product, output_product]
  ring

end SymFun.JackWindow
