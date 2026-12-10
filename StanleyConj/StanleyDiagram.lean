import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import StanleyConj.Partition

/-!
# Stanley diagrams

This file defines Stanley diagrams, their value and weight, and Stanley's product in
Conjecture 8.5, and proves that, when `|μ| + |ν| = |λ|`, Stanley's formulation and the formulation
by diagrams of weight `0` describe the same values.

**Sources.**
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  Conjecture 8.5.
* R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3, Definition 1.4 (Stanley
  diagram) and Conjecture 1.5.
* `staircase.tex` (`stanley/hidden_structure_2/`, version of 5 December 2026), Definition 2.3, and
  `wall_factorization_2.tex` (same directory, version of 7 December 2026), Definition 2.6, ours and
  unpublished.

For a triple `T = (μ, ν; λ)`, a Stanley diagram assigns a state `U` or `L` to every cell of `μ`,
`ν` and `λ`. For a hook function `h` (Jack or Macdonald hooks),

* the value is `[D] = Π_{c ∈ μ ⊔ ν} h^{D(c)}(c) · Π_{c ∈ λ} h^{D̄(c)}(c)`, where a cell of
  `λ` contributes the hook of the opposite state;
* the weight is `wt(D) = #{c ∈ μ ⊔ ν : D(c) = L} - #{c ∈ λ : D(c) = L}`.

Stanley's own formulation of Conjecture 8.5 uses a choice of upper or lower hook for every cell
of `μ`, `ν` and `λ` with no flip on `λ`, and asks for exactly `|λ|` upper and `|λ|` lower hooks.
`stanleyProduct` is that product, and `exists_stanleyForm_iff_exists_diagram` proves that, when
`|μ| + |ν| = |λ|`, the two formulations describe the same values.
-/

/-- The state of a cell: `U` selects the upper hook, `L` the lower hook. -/
inductive HookState
  | U
  | L
  deriving DecidableEq, Repr

namespace HookState

instance : Fintype HookState := ⟨{U, L}, by intro x; cases x <;> simp⟩

/-- The opposite state, `Ū = L` and `L̄ = U`. -/
def flip : HookState → HookState
  | U => L
  | L => U

@[simp] lemma flip_U : flip U = L := rfl
@[simp] lemma flip_L : flip L = U := rfl
@[simp] lemma flip_flip (s : HookState) : s.flip.flip = s := by cases s <;> rfl

end HookState

open HookState

/-- A Stanley diagram for `(μ, ν; λ)`: a state for every cell of `μ`, of `ν` and of `λ`. -/
abbrev StanleyDiagram (μ ν lam : YoungDiagram) : Type :=
  (μ.cells → HookState) × (ν.cells → HookState) × (lam.cells → HookState)

namespace StanleyDiagram

variable {μ ν lam : YoungDiagram}

/-- The number of cells in state `L`. -/
def numL {X : Finset (ℕ × ℕ)} (s : X → HookState) : ℕ :=
  (Finset.univ.filter fun c => s c = L).card

/-- The number of cells in state `U`. -/
def numU {X : Finset (ℕ × ℕ)} (s : X → HookState) : ℕ :=
  (Finset.univ.filter fun c => s c = U).card

/-- The weight `wt(D) = #{c ∈ μ ⊔ ν : D(c) = L} - #{c ∈ λ : D(c) = L}`. -/
def weight (D : StanleyDiagram μ ν lam) : ℤ :=
  (numL D.1 : ℤ) + numL D.2.1 - numL D.2.2

variable {R : Type*} [CommMonoid R]

/-- The value `[D]` for the hook function `h`: a cell `c` of a partition `σ` in state `s`
contributes `h s σ c`, and a cell of `λ` contributes the hook of the opposite state. -/
def value (h : HookState → YoungDiagram → ℕ × ℕ → R) (D : StanleyDiagram μ ν lam) : R :=
  (∏ c : μ.cells, h (D.1 c) μ c) * (∏ c : ν.cells, h (D.2.1 c) ν c) *
    ∏ c : lam.cells, h (D.2.2 c).flip lam c

/-- Stanley's product in Conjecture 8.5: each cell of `μ`, `ν`, `λ` contributes the hook of its
own state, with no flip on `λ`. -/
def stanleyProduct (h : HookState → YoungDiagram → ℕ × ℕ → R)
    (s : StanleyDiagram μ ν lam) : R :=
  (∏ c : μ.cells, h (s.1 c) μ c) * (∏ c : ν.cells, h (s.2.1 c) ν c) *
    ∏ c : lam.cells, h (s.2.2 c) lam c

/-- Flip the states of the cells of `λ`. -/
def flipLam (D : StanleyDiagram μ ν lam) : StanleyDiagram μ ν lam :=
  (D.1, D.2.1, fun c => (D.2.2 c).flip)

@[simp] lemma flipLam_flipLam (D : StanleyDiagram μ ν lam) : flipLam (flipLam D) = D := by
  simp [flipLam]

lemma value_eq_stanleyProduct_flipLam (h : HookState → YoungDiagram → ℕ × ℕ → R)
    (D : StanleyDiagram μ ν lam) : value h D = stanleyProduct h (flipLam D) := rfl

/-- For an assignment `s` of states to the cells of `X`, the numbers of cells in state `U` and in
state `L` add up to the number of cells of `X`. -/
lemma numU_add_numL {X : Finset (ℕ × ℕ)} (s : X → HookState) : numU s + numL s = X.card := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset X)) (fun c => s c = U)
  have hneg : (Finset.univ.filter fun c => ¬ s c = U) = Finset.univ.filter fun c => s c = L := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize s c = x
    cases x <;> simp
  rw [hneg, Finset.card_univ, Fintype.card_coe] at h
  exact h

/-- After flipping every state of `s`, the number of cells in state `L` is the number of cells of
`s` in state `U`. -/
lemma numL_flip {X : Finset (ℕ × ℕ)} (s : X → HookState) :
    numL (fun c => (s c).flip) = numU s := by
  unfold numL numU
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize s c = x
  cases x <;> simp

/-- After flipping every state of `s`, the number of cells in state `U` is the number of cells of
`s` in state `L`. -/
lemma numU_flip {X : Finset (ℕ × ℕ)} (s : X → HookState) :
    numU (fun c => (s c).flip) = numL s := by
  unfold numL numU
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  generalize s c = x
  cases x <;> simp

/-- When `|μ| + |ν| = |λ|`, Stanley's formulation of Conjecture 8.5 (a choice of upper or lower
hook for every cell of `μ`, `ν`, `λ`, with exactly `|λ|` upper and `|λ|` lower hooks) and the
formulation by Stanley diagrams of weight `0` give the same values. -/
theorem exists_stanleyForm_iff_exists_diagram (h : HookState → YoungDiagram → ℕ × ℕ → R)
    (hsize : μ.cells.card + ν.cells.card = lam.cells.card) (x : R) :
    (∃ s : StanleyDiagram μ ν lam, x = stanleyProduct h s ∧
        numU s.1 + numU s.2.1 + numU s.2.2 = lam.cells.card ∧
        numL s.1 + numL s.2.1 + numL s.2.2 = lam.cells.card) ↔
      ∃ D : StanleyDiagram μ ν lam, weight D = 0 ∧ x = value h D := by
  have hμ := numU_add_numL (X := μ.cells)
  have hν := numU_add_numL (X := ν.cells)
  have hl := numU_add_numL (X := lam.cells)
  constructor
  · rintro ⟨s, hx, -, hL⟩
    refine ⟨flipLam s, ?_, ?_⟩
    · have h3 := hl s.2.2
      simp only [weight, flipLam, numL_flip]
      omega
    · rw [value_eq_stanleyProduct_flipLam, flipLam_flipLam]
      exact hx
  · rintro ⟨D, hw, hx⟩
    refine ⟨flipLam D, ?_, ?_, ?_⟩
    · exact hx
    · have h1 := hμ D.1
      have h2 := hν D.2.1
      have h3 := hl D.2.2
      simp only [weight] at hw
      simp only [flipLam, numU_flip]
      omega
    · have h3 := hl D.2.2
      simp only [weight] at hw
      simp only [flipLam, numL_flip]
      omega

end StanleyDiagram
