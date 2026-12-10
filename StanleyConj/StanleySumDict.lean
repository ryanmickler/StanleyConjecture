import StanleyConj.StanleySumDefs

/-!
# The dictionary with the paper, and Proposition 5.4

This file proves the dictionary between the Stanley sums of the note and the Stanley sums of the
library: the evaluation and weight of the diagrams `D(A)` (proof of Theorem 1.2 (iii)), the
bijection `A ↦ D(A)`, and Proposition 5.4. The source is `stanley_sums_note.tex`
(`stanley/hidden_structure_2/`, version of 8 December 2026), ours and unpublished. The "paper" in
the names of the statements is R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3.
-/

open MvPolynomial SymFun StanleyDiagram

namespace UnionCorr

noncomputable section

namespace StanleySum

namespace Aux

/-- `evalJack` of the linear form of `U_b` is the upper hook `l + (a+1) α`. -/
theorem evalJack_lin_boxU {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    evalJack (Geo.lin (boxU b)) =
      ((boxAL b).2 : RatFunc ℚ) + (((boxAL b).1 : RatFunc ℚ) + 1) * jackAlpha := by
  rw [evalJack_lin]
  simp [boxU, wt2]
  ring

/-- `evalJack` of the linear form of `L_b` is the lower hook `l + 1 + a α`. -/
theorem evalJack_lin_boxL {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    evalJack (Geo.lin (boxL b)) =
      ((boxAL b).2 : RatFunc ℚ) + 1 + ((boxAL b).1 : RatFunc ℚ) * jackAlpha := by
  rw [evalJack_lin]
  simp [boxL, wt2]
  ring

/-- `[D(A)]` is the product of the upper hooks on `A` and the lower hooks off `A`. -/
theorem value_diagOf {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    value (jackHook jackAlpha) (diagOf A) =
      ∏ b, if b ∈ A then evalJack (Geo.lin (boxU b)) else evalJack (Geo.lin (boxL b)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [value, diagOf]
  rw [mul_assoc]
  congr 1
  · apply Fintype.prod_congr
    intro c
    split_ifs <;>
      simp [jackHook, jackUpper, jackLower, evalJack_lin_boxU, evalJack_lin_boxL, boxAL]
  congr 1
  · apply Fintype.prod_congr
    intro c
    split_ifs <;>
      simp [jackHook, jackUpper, jackLower, evalJack_lin_boxU, evalJack_lin_boxL, boxAL]
  · apply Fintype.prod_congr
    intro c
    split_ifs <;>
      simp [jackHook, jackUpper, jackLower, evalJack_lin_boxU, evalJack_lin_boxL, boxAL]

/-- The state `U` on `f c ∈ A` and `L` elsewhere has `L` exactly where `f c ∉ A`. -/
theorem numL_ite_UL {X : Finset (ℕ × ℕ)} {β : Type*} [DecidableEq β] (f : X → β)
    (A : Finset β) :
    numL (fun c => if f c ∈ A then HookState.U else HookState.L) =
      ∑ c, if f c ∈ A then 0 else 1 := by
  unfold numL
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : f c ∈ A <;> simp [h]

/-- The state `L` on `f c ∈ A` and `U` elsewhere has `L` exactly where `f c ∈ A`. -/
theorem numL_ite_LU {X : Finset (ℕ × ℕ)} {β : Type*} [DecidableEq β] (f : X → β)
    (A : Finset β) :
    numL (fun c => if f c ∈ A then HookState.L else HookState.U) =
      ∑ c, if f c ∈ A then 1 else 0 := by
  unfold numL
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : f c ∈ A <;> simp [h]

/-- The cells with `f c ∈ A` and those with `f c ∉ A` together are all cells of `X`. -/
theorem sum_ite_add_sum_ite {X : Finset (ℕ × ℕ)} {β : Type*} [DecidableEq β] (f : X → β)
    (A : Finset β) :
    (∑ c : X, if f c ∈ A then 1 else 0) + (∑ c : X, if f c ∈ A then 0 else 1) = X.card := by
  rw [← Finset.sum_add_distrib]
  have : ∀ c : X, ((if f c ∈ A then 1 else 0) + (if f c ∈ A then 0 else 1) : ℕ) = 1 := by
    intro c
    split_ifs <;> rfl
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]

/-- The number of boxes outside `A`, split over the cells of `μ`, `ν` and `λ`. -/
theorem card_compl_eq {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    Aᶜ.card = (∑ c : μ.cells, if (Sum.inl c : Box μ ν lam) ∈ A then 0 else 1) +
      ((∑ c : ν.cells, if (Sum.inr (Sum.inl c) : Box μ ν lam) ∈ A then 0 else 1) +
        ∑ c : lam.cells, if (Sum.inr (Sum.inr c) : Box μ ν lam) ∈ A then 0 else 1) := by
  have h1 : Aᶜ = Finset.univ.filter fun b => ¬ b ∈ A := by
    ext b
    simp
  rw [h1, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [ite_not]

/-- The state of `D` on a box, flipped on the boxes of `λ`. -/
def boxState {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) : Box μ ν lam → HookState
  | .inl c => D.1 c
  | .inr (.inl c) => D.2.1 c
  | .inr (.inr c) => (D.2.2 c).flip

/-- The state of `D(A)` on a box, flipped on `λ`, is `U` on `A` and `L` off `A`. -/
theorem boxState_diagOf {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) (b : Box μ ν lam) :
    boxState (diagOf A) b = if b ∈ A then HookState.U else HookState.L := by
  rcases b with c | c | c
  · simp [boxState, diagOf]
  · simp [boxState, diagOf]
  · simp only [boxState, diagOf]
    split_ifs <;> rfl

/-- `D(A)` for `A` the boxes on which the state of `D`, flipped on `λ`, is `U`, is `D`. -/
theorem diagOf_filter_boxState {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) :
    diagOf (Finset.univ.filter fun b => boxState D b = HookState.U) = D := by
  obtain ⟨D1, D2, D3⟩ := D
  simp only [diagOf, Finset.mem_filter, Finset.mem_univ, true_and]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext c
    cases h : D1 c <;> simp [boxState, h]
  · funext c
    cases h : D2 c <;> simp [boxState, h]
  · funext c
    cases h : D3 c <;> simp [boxState, h]

/-- Two boxes with different (arm, leg) are different. -/
theorem ne_of_boxAL_ne {μ ν lam : YoungDiagram} {b b' : Box μ ν lam}
    (h : boxAL b ≠ boxAL b') : b ≠ b' := fun e => h (e ▸ rfl)

end Aux

/-- For every set `A` of boxes, the value of `D(A) = diagOf A` with Jack hooks is the product of
the upper hooks `evalJack (U_b)` over `b ∈ A` and the lower hooks `evalJack (L_b)` over `b ∉ A`
(`DictValue`). -/
theorem dictValue : DictValue := by
  intro μ ν lam A
  rw [Aux.value_diagOf, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h : (Finset.univ.filter fun x => ¬ x ∈ A) = Aᶜ := by
    ext b
    simp
  rw [h]

/-- For every set `A` of boxes, the weight of `D(A) = diagOf A` is the number of boxes outside `A`
minus `|λ|` (`DictWeight`). -/
theorem dictWeight : DictWeight := by
  intro μ ν lam A
  simp only [weight, diagOf]
  rw [Aux.numL_ite_UL (fun c => (Sum.inl c : Box μ ν lam)) A,
    Aux.numL_ite_UL (fun c => (Sum.inr (Sum.inl c) : Box μ ν lam)) A,
    Aux.numL_ite_LU (fun c => (Sum.inr (Sum.inr c) : Box μ ν lam)) A, Aux.card_compl_eq A]
  have h := Aux.sum_ite_add_sum_ite (fun c => (Sum.inr (Sum.inr c) : Box μ ν lam)) A
  simp only [YoungDiagram.size]
  omega

/-- The map `A ↦ D(A)` from sets of boxes of the triple to Stanley diagrams is a bijection. -/
theorem diagOf_bijective (μ ν lam : YoungDiagram) :
    Function.Bijective (diagOf (μ := μ) (ν := ν) (lam := lam)) := by
  constructor
  · intro A B h
    ext b
    have hb := congrArg (fun D => Aux.boxState D b) h
    simp only [Aux.boxState_diagOf] at hb
    by_cases hA : b ∈ A <;> by_cases hB : b ∈ B <;> simp_all
  · intro D
    exact ⟨_, Aux.diagOf_filter_boxState D⟩

namespace Aux

/-- For boxes with (arm, leg) `(1,0)`, `(0,1)`, `(0,0)`: `[D({b₃})] = [D({b₁, b₂})]`. -/
theorem value_three {μ ν lam : YoungDiagram} (b₁ b₂ b₃ : Box μ ν lam)
    (h₁ : boxAL b₁ = (1, 0)) (h₂ : boxAL b₂ = (0, 1)) (h₃ : boxAL b₃ = (0, 0)) :
    value (jackHook jackAlpha) (diagOf ({b₃} : Finset (Box μ ν lam))) =
      value (jackHook jackAlpha) (diagOf ({b₁, b₂} : Finset (Box μ ν lam))) := by
  have h12 : b₁ ≠ b₂ := ne_of_boxAL_ne (by rw [h₁, h₂]; decide)
  have h13 : b₁ ≠ b₃ := ne_of_boxAL_ne (by rw [h₁, h₃]; decide)
  have h23 : b₂ ≠ b₃ := ne_of_boxAL_ne (by rw [h₂, h₃]; decide)
  rw [value_diagOf, value_diagOf]
  set S : Finset (Box μ ν lam) := {b₁, b₂, b₃}
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_mul_prod_compl S]
  have hS : ∀ b ∈ Sᶜ, b ≠ b₁ ∧ b ≠ b₂ ∧ b ≠ b₃ := by
    intro b hb
    simpa [S] using hb
  have hQ : (∏ b ∈ Sᶜ, if b ∈ ({b₃} : Finset (Box μ ν lam)) then evalJack (Geo.lin (boxU b))
        else evalJack (Geo.lin (boxL b))) =
      ∏ b ∈ Sᶜ, if b ∈ ({b₁, b₂} : Finset (Box μ ν lam)) then evalJack (Geo.lin (boxU b))
        else evalJack (Geo.lin (boxL b)) := by
    apply Finset.prod_congr rfl
    intro b hb
    obtain ⟨n1, n2, n3⟩ := hS b hb
    simp [n1, n2, n3]
  rw [hQ]
  congr 1
  have m1 : b₁ ∉ ({b₂, b₃} : Finset (Box μ ν lam)) := by simp [h12, h13]
  have m2 : b₂ ∉ ({b₃} : Finset (Box μ ν lam)) := by simp [h23]
  simp only [S]
  rw [Finset.prod_insert m1, Finset.prod_insert m2, Finset.prod_singleton,
    Finset.prod_insert m1, Finset.prod_insert m2, Finset.prod_singleton]
  simp only [Finset.mem_singleton, Finset.mem_insert, h12, h13, h23, h12.symm, h13.symm,
    h23.symm, if_true, if_false, true_or, or_true, or_false, false_or, evalJack_lin_boxU,
    evalJack_lin_boxL, h₁, h₂, h₃]
  push_cast
  ring

/-- For boxes with (arm, leg) `(1,0)`, `(0,1)`: `|D({b₃})| = |D({b₁, b₂})| + 1`. -/
theorem weight_three {μ ν lam : YoungDiagram} (b₁ b₂ b₃ : Box μ ν lam)
    (h₁ : boxAL b₁ = (1, 0)) (h₂ : boxAL b₂ = (0, 1)) :
    weight (diagOf ({b₃} : Finset (Box μ ν lam))) =
      weight (diagOf ({b₁, b₂} : Finset (Box μ ν lam))) + 1 := by
  have h12 : b₁ ≠ b₂ := ne_of_boxAL_ne (by rw [h₁, h₂]; decide)
  rw [dictWeight, dictWeight, Finset.card_compl, Finset.card_compl, Finset.card_singleton,
    Finset.card_pair h12]
  have := Finset.card_le_univ ({b₁, b₂} : Finset (Box μ ν lam))
  rw [Finset.card_pair h12] at this
  omega

end Aux

/-- **Proposition 5.4 of `stanley_sums_note.tex`** (`WeightCorrection`): for a Jack family and a
triple with boxes of (arm, leg) `(1, 0)`, `(0, 1)`, `(0, 0)`, every integer Stanley sum that
evaluates to `g_T` can be changed to one of weight `Σ_D c_D wt(D) = 0` with the same evaluation and
the same sum of coefficients. -/
theorem weightCorrection : WeightCorrection := by
  intro P hP μ ν lam ⟨b₁, b₂, b₃, h₁, h₂, h₃⟩ c hc
  have hv := Aux.value_three b₁ b₂ b₃ h₁ h₂ h₃
  have hw := Aux.weight_three b₁ b₂ b₃ h₁ h₂
  set D₁ := diagOf ({b₃} : Finset (Box μ ν lam))
  set D₂ := diagOf ({b₁, b₂} : Finset (Box μ ν lam))
  set s := ∑ D, c D * weight D with hs
  refine ⟨fun D => c D - s * ((if D = D₁ then 1 else 0) - (if D = D₂ then 1 else 0)),
    ?_, ?_, ?_⟩
  · rw [← hc]
    push_cast
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hv, sub_self, mul_zero,
      sub_zero]
  · simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← hs, hw]
    ring
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sub_self, mul_zero, sub_zero]

end StanleySum

end

end UnionCorr
