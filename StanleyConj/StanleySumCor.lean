import StanleyConj.StanleySumDict
import StanleyConj.TangentSpaceProof
import StanleyConj.UnionJackTheorem

/-!
# Corollary 1.3 and Proposition 1.5 (ii) from Theorem 1.2

This file proves Corollary 1.3 and Proposition 1.5 (ii) of `stanley_sums_note.tex`
(`stanley/hidden_structure_2/`, version of 8 December 2026, ours and unpublished; the statements
are in `StanleySumDefs.lean`). The results assume `StanleyDegeneration` (Theorem 1.2 (i)–(ii)) and
`JackAtOne` as hypotheses and use the Jack equality `unionJack`. `StanleySumDegeneration.lean`
proves `StanleyDegeneration` and states the results without hypotheses.

* `signedSum_eq_lrCoeff` (Theorem 1.2 (iv)): `Σ_A (-1)^{|D(A)|} c_A = c^λ_{μν}`.
* `jack_stanley_sum_with_sign_rule_exists_of_stanley_degeneration_and_jack_at_one` (Corollary 1.3
  with the sign rule), and
  `mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_of_stanley_degeneration_and_jack_at_one`.
* `mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes_of_stanley_degeneration_and_jack_at_one`:
  Conjecture 1.7 with `|S| = 0` at the triples with the three boxes of Proposition 5.4.
* `kappaZeroClass` (Proposition 1.5 (ii)).
-/

open MvPolynomial SymFun StanleyDiagram

namespace UnionCorr

noncomputable section

namespace StanleySum

namespace Aux

/-- A product of negatives over `s` is `(-1)^{#s}` times the product. -/
theorem prod_neg_eq {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, -f i = (-1) ^ s.card * ∏ i ∈ s, f i := by
  simp_rw [neg_eq_neg_one_mul (f _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- `evalJack` does not see the shift by the total degree. -/
theorem evalJack_lin_addDeg (γ : TBasis →₀ ℤ) :
    evalJack (Geo.lin (addDeg γ)) = evalJack (Geo.lin γ) := by
  simp [evalJack_lin, addDeg]

/-- The sign of `D(A)` is `(-1)^N (-1)^{#(boxes outside A)}`. -/
theorem neg_one_pow_weight {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    ((-1 : ℤ) ^ (weight (diagOf A)).natAbs) = (-1) ^ lam.size * (-1) ^ Aᶜ.card := by
  have key : Even (weight (diagOf A)).natAbs ↔ Even (lam.size + Aᶜ.card) := by
    rw [Int.natAbs_even, dictWeight, Int.even_sub, Nat.even_add, Int.even_coe_nat,
      Int.even_coe_nat]
    tauto
  rw [← pow_add]
  rcases Nat.even_or_odd (lam.size + Aᶜ.card) with h | h
  · rw [h.neg_one_pow, (key.2 h).neg_one_pow]
  · have h' : Odd (weight (diagOf A)).natAbs :=
      Nat.not_even_iff_odd.1 fun he => Nat.not_even_iff_odd.2 h (key.1 he)
    rw [h.neg_one_pow, h'.neg_one_pow]

/-- From `[TC_T] = [V_T] Σ_A c_A …` and the Jack equality: `g_T = Σ_A (-1)^{|D(A)|} c_A [D(A)]`. -/
theorem jackPair_eq_sum (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P)
    (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size)
    (c : Finset (Box μ ν lam) → ℕ) (hc : DegenerationClass μ ν lam c) :
    jackPair jackAlpha P μ ν lam = ∑ A : Finset (Box μ ν lam),
      (((-1) ^ (weight (diagOf A)).natAbs * (c A : ℤ) : ℤ) : RatFunc ℚ) *
        value (jackHook jackAlpha) (diagOf A) := by
  have h1 := congrArg evalJack hc
  rw [unionJack P hP μ ν lam hs] at h1
  have hT := tangentSpaceNonzero μ ν lam hs
  simp only [smul_eq_C_mul, map_mul, map_sum, MvPolynomial.algHom_C, map_natCast, map_prod,
    evalJack_lin_addDeg, Geo.JackPoly.lin_neg, map_neg] at h1
  have h2 : (-1) ^ lam.size * jackPair jackAlpha P μ ν lam =
      ∑ A : Finset (Box μ ν lam), (c A : RatFunc ℚ) * ((∏ b ∈ A, evalJack (Geo.lin (boxU b))) *
        ∏ b ∈ Aᶜ, -evalJack (Geo.lin (boxL b))) := by
    apply mul_right_cancel₀ hT
    rw [h1, mul_comm]
  have hsq : ((-1 : RatFunc ℚ) ^ lam.size) * (-1) ^ lam.size = 1 := by
    rw [← mul_pow]
    norm_num
  calc jackPair jackAlpha P μ ν lam
      = (-1) ^ lam.size * ((-1) ^ lam.size * jackPair jackAlpha P μ ν lam) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = _ := by
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A _
        rw [dictValue μ ν lam A, neg_one_pow_weight A, prod_neg_eq]
        push_cast
        ring

/-- The polynomial upper hook `(a+1) X + l`. -/
def polyU {μ ν lam : YoungDiagram} (b : Box μ ν lam) : Polynomial ℚ :=
  (((boxAL b).1 + 1 : ℕ) : Polynomial ℚ) * Polynomial.X + ((boxAL b).2 : Polynomial ℚ)

/-- The polynomial lower hook `a X + l + 1`. -/
def polyL {μ ν lam : YoungDiagram} (b : Box μ ν lam) : Polynomial ℚ :=
  ((boxAL b).1 : Polynomial ℚ) * Polynomial.X + (((boxAL b).2 + 1 : ℕ) : Polynomial ℚ)

/-- The polynomial upper hook maps to the upper hook in `ℚ(α)`. -/
theorem algebraMap_polyU {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (polyU b) = evalJack (Geo.lin (boxU b)) := by
  rw [StanleySum.Aux.evalJack_lin_boxU]
  simp [polyU, RatFunc.algebraMap_X]
  ring

/-- The polynomial lower hook maps to the lower hook in `ℚ(α)`. -/
theorem algebraMap_polyL {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (polyL b) = evalJack (Geo.lin (boxL b)) := by
  rw [StanleySum.Aux.evalJack_lin_boxL]
  simp [polyL, RatFunc.algebraMap_X]
  ring

/-- At `α = 1` the upper hook is the hook length `a + l + 1`. -/
theorem eval_polyU {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    (polyU b).eval 1 = (((boxAL b).1 + (boxAL b).2 + 1 : ℕ) : ℚ) := by
  simp [polyU]
  ring

/-- At `α = 1` the lower hook is the hook length `a + l + 1`. -/
theorem eval_polyL {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    (polyL b).eval 1 = (((boxAL b).1 + (boxAL b).2 + 1 : ℕ) : ℚ) := by
  simp [polyL]
  ring

/-- The value of `D(A)` is the image of a polynomial in `α`. -/
theorem value_diagOf_eq_algebraMap {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    value (jackHook jackAlpha) (diagOf A) = algebraMap (Polynomial ℚ) (RatFunc ℚ)
      ((∏ b ∈ A, polyU b) * ∏ b ∈ Aᶜ, polyL b) := by
  rw [dictValue μ ν lam A, map_mul, map_prod, map_prod]
  simp only [algebraMap_polyU, algebraMap_polyL]

/-- The product of the hook lengths of all boxes is `H_μ H_ν H_λ`. -/
theorem prod_hook (μ ν lam : YoungDiagram) :
    ∏ b : Box μ ν lam, (((boxAL b).1 + (boxAL b).2 + 1 : ℕ) : ℚ) =
      (∏ c ∈ μ.cells, ((μ.arm c + μ.leg c + 1 : ℕ) : ℚ)) *
        (∏ c ∈ ν.cells, ((ν.arm c + ν.leg c + 1 : ℕ) : ℚ)) *
          ∏ c ∈ lam.cells, ((lam.arm c + lam.leg c + 1 : ℕ) : ℚ) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc]
  simp only [boxAL]
  rw [Finset.prod_coe_sort μ.cells (fun c => ((μ.arm c + μ.leg c + 1 : ℕ) : ℚ)),
    Finset.prod_coe_sort ν.cells (fun c => ((ν.arm c + ν.leg c + 1 : ℕ) : ℚ)),
    Finset.prod_coe_sort lam.cells (fun c => ((lam.arm c + lam.leg c + 1 : ℕ) : ℚ))]

end Aux

/-- **Theorem 1.2 (iv)**: given `JackAtOne`, for a triple with `|λ| = |μ| + |ν|` and multiplicities
`c_A` that satisfy `DegenerationClass`, `Σ_A (-1)^{|wt D(A)|} c_A = c^λ_{μν}`, where
`|wt D(A)|` is the absolute value of the weight `wt D(A)` of `D(A) = diagOf A`. -/
theorem signedSum_eq_lrCoeff (hJ : JackAtOne) (P : YoungDiagram → SymFun (RatFunc ℚ))
    (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram) (hs : lam.size = μ.size + ν.size)
    (c : Finset (Box μ ν lam) → ℕ) (hc : DegenerationClass μ ν lam c) :
    ((∑ A : Finset (Box μ ν lam), (-1) ^ (weight (diagOf A)).natAbs * (c A : ℤ) : ℤ) : ℚ) =
      lrCoeff μ ν lam := by
  set p : Polynomial ℚ := ∑ A : Finset (Box μ ν lam),
    (((-1) ^ (weight (diagOf A)).natAbs * (c A : ℤ) : ℤ) : Polynomial ℚ) *
      ((∏ b ∈ A, Aux.polyU b) * ∏ b ∈ Aᶜ, Aux.polyL b) with hp
  have hmap : algebraMap (Polynomial ℚ) (RatFunc ℚ) p = jackPair jackAlpha P μ ν lam := by
    rw [Aux.jackPair_eq_sum P hP μ ν lam hs c hc, hp, map_sum]
    apply Finset.sum_congr rfl
    intro A _
    rw [map_mul, map_intCast, Aux.value_diagOf_eq_algebraMap]
  have h1 := hJ P hP μ ν lam p hmap
  have heval : p.eval 1 = (∑ A : Finset (Box μ ν lam),
      ((((-1) ^ (weight (diagOf A)).natAbs * (c A : ℤ) : ℤ) : ℚ))) *
        ∏ b : Box μ ν lam, (((boxAL b).1 + (boxAL b).2 + 1 : ℕ) : ℚ) := by
    rw [hp, Polynomial.eval_finset_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [Polynomial.eval_mul, Polynomial.eval_intCast, Polynomial.eval_mul, Polynomial.eval_prod,
      Polynomial.eval_prod]
    simp only [Aux.eval_polyU, Aux.eval_polyL]
    rw [Finset.prod_mul_prod_compl]
  have hH0 : ∏ b : Box μ ν lam, (((boxAL b).1 + (boxAL b).2 + 1 : ℕ) : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b _ => by positivity
  rw [heval, Aux.prod_hook] at h1
  rw [Aux.prod_hook] at hH0
  rw [Int.cast_sum]
  exact mul_right_cancel₀ hH0 h1

/-- **Corollary 1.3 of `stanley_sums_note.tex` with the sign rule**, from `StanleyDegeneration`
and `JackAtOne`: for every Jack family and every triple with `|λ| = |μ| + |ν|`, `g_T` is a Stanley
sum `Σ_D c_D [D]` with integer coefficients that add up to `c^λ_{μν}`, with `c_D ≥ 0` for `D` of
even weight and `c_D ≤ 0` for `D` of odd weight (`jack_stanley_sum_with_sign_rule_exists`). -/
theorem jack_stanley_sum_with_sign_rule_exists_of_stanley_degeneration_and_jack_at_one
    (hS : StanleyDegeneration) (hJ : JackAtOne) :
    jack_stanley_sum_with_sign_rule_exists := by
  intro P hP μ ν lam hs
  obtain ⟨c, hc⟩ := hS μ ν lam hs
  let e := Equiv.ofBijective _ (diagOf_bijective μ ν lam)
  refine ⟨fun D => (-1) ^ (weight D).natAbs * (c (e.symm D) : ℤ), ?_, ?_, ?_⟩
  · rw [Aux.jackPair_eq_sum P hP μ ν lam hs c hc, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro A _
    simp only [e, Equiv.ofBijective_apply, Equiv.ofBijective_symm_apply_apply]
  · rw [← signedSum_eq_lrCoeff hJ P hP μ ν lam hs c hc, ← Equiv.sum_comp e]
    simp only [e, Equiv.ofBijective_apply, Equiv.ofBijective_symm_apply_apply]
  · intro D
    constructor
    · intro he
      show 0 ≤ (-1) ^ (weight D).natAbs * (c (e.symm D) : ℤ)
      rw [(Int.natAbs_even.2 he).neg_one_pow, one_mul]
      positivity
    · intro ho
      show (-1) ^ (weight D).natAbs * (c (e.symm D) : ℤ) ≤ 0
      rw [(Int.natAbs_odd.2 ho).neg_one_pow]
      simp

/-- **Conjecture 1.7 of Mickler, arXiv:2401.01582v3, without its weight condition**, from
`StanleyDegeneration` and `JackAtOne`: for every Jack family and every triple with
`|λ| = |μ| + |ν|`, `g_T` is a Stanley sum `Σ_D c_D [D]` with integer coefficients `c_D`. -/
theorem mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_of_stanley_degeneration_and_jack_at_one
    (hS : StanleyDegeneration) (hJ : JackAtOne) :
    mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight := by
  intro P hP μ ν lam hs
  obtain ⟨c, hc, -, -⟩ :=
    jack_stanley_sum_with_sign_rule_exists_of_stanley_degeneration_and_jack_at_one hS hJ P hP μ ν
      lam hs
  exact ⟨c, hc⟩

/-- **Conjecture 1.7 with `|S| = 0`** at the triples with the three boxes (Proposition 5.4).
Given `StanleyDegeneration` and `JackAtOne`, for a Jack family and a triple with
`|λ| = |μ| + |ν|` that has boxes with (arm, leg) `(1, 0)`, `(0, 1)`, `(0, 0)` (`ThreeBoxes`), `g_T`
is a Stanley sum `Σ_D c_D [D]` with integer coefficients and `Σ_D c_D wt(D) = 0`. -/
theorem mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes_of_stanley_degeneration_and_jack_at_one
    (hS : StanleyDegeneration) (hJ : JackAtOne)
    (P : YoungDiagram → SymFun (RatFunc ℚ)) (hP : IsJackP jackAlpha P) (μ ν lam : YoungDiagram)
    (hs : lam.size = μ.size + ν.size) (h3 : ThreeBoxes μ ν lam) :
    ∃ c : StanleyDiagram μ ν lam → ℤ,
      ∑ D, (c D : RatFunc ℚ) * value (jackHook jackAlpha) D = jackPair jackAlpha P μ ν lam ∧
      ∑ D, c D * weight D = 0 := by
  obtain ⟨c, hc, -, -⟩ :=
    jack_stanley_sum_with_sign_rule_exists_of_stanley_degeneration_and_jack_at_one hS hJ P hP μ ν
      lam hs
  obtain ⟨c', hc', hw, -⟩ := weightCorrection P hP μ ν lam h3 c hc
  exact ⟨c', hc', hw⟩

namespace Aux

/-- `kappaSpec` of a linear form: `ε₁ ↦ ε₁`, `ε₂ ↦ ε₂`, `σ ↦ -(ε₁ + ε₂)/2`. -/
theorem kappaSpec_lin (γ : TBasis →₀ ℤ) :
    kappaSpec (Geo.lin γ) = C (γ TBasis.e1 : ℚ) * X 0 + C (γ TBasis.e2 : ℚ) * X 1 -
      C (γ TBasis.deg : ℚ) * (C (1 / 2 : ℚ) * (X 0 + X 1)) := by
  induction γ using Finsupp.induction_linear with
  | zero => simp [Geo.Moments.lin_zero]
  | add f g hf hg =>
    rw [Geo.JackPoly.lin_add, map_add, hf, hg, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.add_apply]
    push_cast
    simp only [C_add]
    ring
  | single b k =>
    have : Geo.lin (Finsupp.single b k) = C (k : ℚ) * X b := by
      simp [Geo.lin, Finsupp.sum_single_index]
    rw [this]
    rcases b <;> simp [kappaSpec]

/-- `C (1/2) · 2 = 1` in `ℚ[ε₁, ε₂]`. -/
theorem C_half_mul_two : (C (1 / 2 : ℚ) : MvPolynomial (Fin 2) ℚ) * 2 = 1 := by
  rw [show (2 : MvPolynomial (Fin 2) ℚ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
  norm_num

/-- On the plane `κ = 0`, `U_b + σ` restricts to `ℓ_b`. -/
theorem kappaSpec_boxU {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    kappaSpec (Geo.lin (addDeg (boxU b))) = ellB b := by
  rw [kappaSpec_lin]
  simp only [addDeg, boxU, wt2, ellB, Finsupp.add_apply, Finsupp.single_apply,
    reduceCtorEq, if_true, if_false, add_zero, zero_add]
  push_cast
  simp only [map_add, map_mul, map_neg, map_natCast, map_one, map_zero, map_ofNat]
  linear_combination (-(((boxAL b).1 + 1 : MvPolynomial (Fin 2) ℚ) * X 0 -
    ((boxAL b).2 : MvPolynomial (Fin 2) ℚ) * X 1)) * C_half_mul_two

/-- On the plane `κ = 0`, `-L_b + σ` restricts to `-ℓ_b`. -/
theorem kappaSpec_boxL {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    kappaSpec (Geo.lin (addDeg (-boxL b))) = -ellB b := by
  rw [kappaSpec_lin]
  simp only [addDeg, boxL, wt2, ellB, Finsupp.add_apply, Finsupp.neg_apply,
    Finsupp.single_apply, reduceCtorEq, if_true, if_false, add_zero, zero_add, neg_zero]
  push_cast
  simp only [map_add, map_mul, map_neg, map_sub, map_natCast, map_one, map_zero, map_ofNat]
  linear_combination (((boxAL b).1 : MvPolynomial (Fin 2) ℚ) * X 0 -
    (((boxAL b).2 : MvPolynomial (Fin 2) ℚ) + 1) * X 1) * C_half_mul_two

end Aux

/-- **Proposition 1.5 (ii) of `stanley_sums_note.tex`**, from `StanleyDegeneration` and
`JackAtOne`: for every triple with `|λ| = |μ| + |ν|`, on the plane `κ = β + 2σ = 0` the class of
`TC_T` for `𝕋` and the scalings is `(-1)^N c^λ_{μν} Π_b ℓ_b` times `[V_T]`, with `N = |λ|` and
`ℓ_b = ((2a+1) ε₁ - (2l+1) ε₂)/2` (`KappaZeroClass`). -/
theorem kappaZeroClass (hS : StanleyDegeneration) (hJ : JackAtOne) : KappaZeroClass := by
  intro P hP μ ν lam hs
  obtain ⟨c, hc⟩ := hS μ ν lam hs
  have hsum := signedSum_eq_lrCoeff hJ P hP μ ν lam hs c hc
  simp only [Aux.neg_one_pow_weight] at hsum
  push_cast at hsum
  have hsq : ((-1 : ℚ) ^ lam.size) * (-1) ^ lam.size = 1 := by
    rw [← mul_pow]
    norm_num
  have hq : ∑ A : Finset (Box μ ν lam), (c A : ℚ) * (-1) ^ Aᶜ.card =
      (-1) ^ lam.size * lrCoeff μ ν lam := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro A _
    linear_combination (-(c A : ℚ) * (-1) ^ Aᶜ.card) * hsq
  have hterm : ∀ A : Finset (Box μ ν lam),
      kappaSpec ((c A : ℚ) • ((∏ b ∈ A, Geo.lin (addDeg (boxU b))) *
        ∏ b ∈ Aᶜ, Geo.lin (addDeg (-boxL b)))) =
      C ((c A : ℚ) * (-1) ^ Aᶜ.card) * ∏ b : Box μ ν lam, ellB b := by
    intro A
    rw [map_smul, smul_eq_C_mul, map_mul, map_prod, map_prod]
    simp only [Aux.kappaSpec_boxU, Aux.kappaSpec_boxL]
    rw [Aux.prod_neg_eq, ← Finset.prod_mul_prod_compl A (fun b => ellB b), map_mul, map_pow,
      map_neg, map_one]
    ring
  rw [hc, map_mul, map_sum]
  simp only [hterm]
  rw [← Finset.sum_mul, ← map_sum, hq, map_mul, map_pow, map_neg, map_one]

end StanleySum

end

end UnionCorr
