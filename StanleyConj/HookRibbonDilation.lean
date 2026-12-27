import StanleyConj.HookRibbonUniversal

/-!
# Weighted dilation of the hook active factor

In the independent variables of `HookRibbonUniversal` write `s` for the second plane
character and adjoin `u`. Give the spans weight `k_A` and the gaps weight `k_B`. The
substitution in the active factor is

`(q, t, L_i, W_i) ↦ (q, s, u ^ k_A * L_i, u ^ k_B * W_i)`.

Every monomial retains all its old exponents, with the old exponent of `t` now on `s`.
This gives admissibility in the rational function field and an explicit polynomial
expansion from `UniversalActiveExpansion`. The same list of terms works for every
pair of natural weights.

For comparison start with the original nodes at `t = s u^(k_A+k_B)`. The substitution
fixes their normalized `Y` nodes and multiplies their `X` nodes by `u^k_A`
(`Dilation.nodeYU_values`, `Dilation.nodeXU_values`).

This is an algebraic substitution. It does not assert that the weights define an
action on a germ or identify the active factor with a geometric K-polynomial.
-/

noncomputable section

namespace SymFun.HookRibbon

open Finsupp (single)
open MvPolynomial (X monomial)

variable {p a : ℕ}

namespace Dilation

/-- The variable `none` is `u`, and `some .q`, `some .t`, `some (.span i)`, `some (.gap i)`
are `q`, `s`, `L_i`, `W_i` respectively. As in `HookVar`, the last gap is unused by the nodes. -/
abbrev Var (p : ℕ) := Option (HookVar p)

/-- The polynomial ring in the independent variables `q, s, u, L, W`. -/
abbrev Poly (p : ℕ) := MvPolynomial (Var p) ℚ

/-- The rational function field `ℚ(q,s,u,L,W)`. -/
abbrev Frac (p : ℕ) := FractionRing (Poly p)

/-- An independent variable as an element of the rational function field. -/
def indet (v : Var p) : Frac p := algebraMap (Poly p) (Frac p) (X v)

variable (k_A k_B : ℕ)

/-- The power of `u` attached to a single variable. The two plane characters have weight zero. -/
def varWeight : HookVar p → ℕ
  | .q | .t => 0
  | .span _ => k_A
  | .gap _ => k_B

/-- The values `q, s, u^k_A L_i, u^k_B W_i` of the four kinds of hook variables. -/
def values (v : HookVar p) : Frac p :=
  indet none ^ varWeight k_A k_B v * indet (some v)

/-- The first plane character remains `q`. -/
@[simp] theorem values_q : values k_A k_B (HookVar.q (p := p)) = indet (some .q) := by
  simp [values, varWeight]

/-- The second plane character in the active factor is `s`. -/
@[simp] theorem values_t : values k_A k_B (HookVar.t (p := p)) = indet (some .t) := by
  simp [values, varWeight]

/-- Each span gains the factor `u^k_A`. -/
@[simp] theorem values_span (i : Fin p) :
    values k_A k_B (.span i) = indet none ^ k_A * indet (some (.span i)) := rfl

/-- Each gap gains the factor `u^k_B`. -/
@[simp] theorem values_gap (i : Fin p) :
    values k_A k_B (.gap i) = indet none ^ k_B * indet (some (.gap i)) := rfl

/-- The substituted hook variables are algebraically independent over `ℚ`. Setting `u = 1`
on the polynomial ring recovers the original variables, and passage to the fraction field
is injective. -/
theorem algebraicIndependent_values :
    AlgebraicIndependent ℚ (values (p := p) k_A k_B) := by
  let f : HookVar p → Poly p := fun v => X none ^ varWeight k_A k_B v * X (some v)
  let forget : Poly p →ₐ[ℚ] MvPolynomial (HookVar p) ℚ :=
    MvPolynomial.aeval fun v => v.elim 1 X
  have hf : AlgebraicIndependent ℚ f := by
    apply AlgebraicIndependent.of_comp forget
    have h : forget ∘ f = X := by
      funext v
      simp [forget, f]
    rw [h]
    exact MvPolynomial.algebraicIndependent_X _ _
  let ι := IsScalarTower.toAlgHom ℚ (Poly p) (Frac p)
  have hι : Function.Injective ι := IsFractionRing.injective (Poly p) (Frac p)
  have h : values k_A k_B = ι ∘ f := by
    funext v
    simp only [Function.comp_apply, f, map_mul, map_pow]
    rfl
  rw [h]
  exact hf.map' hι

/-- The exponent after dilation by the two weights. Its new coordinate is the weighted
sum of the old exponents of the spans and gaps. -/
def exponent (e : HookVar p →₀ ℕ) : Var p →₀ ℕ :=
  single none (Finsupp.weight (varWeight k_A k_B) e) + e.mapDomain some

/-- The exponent of `u` is the total weight of the old monomial. -/
@[simp] theorem exponent_none (e : HookVar p →₀ ℕ) :
    exponent k_A k_B e none = Finsupp.weight (varWeight k_A k_B) e := by
  rw [exponent, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]

/-- Every old exponent is preserved, in particular those of `q` and `s`. -/
@[simp] theorem exponent_some (e : HookVar p →₀ ℕ) (v : HookVar p) :
    exponent k_A k_B e (some v) = e v := by
  rw [exponent, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), zero_add,
    Finsupp.mapDomain_apply (Option.some_injective _)]

/-- The dilated monomial is the image of a polynomial monomial with coefficient one. -/
theorem mono_values (e : HookVar p →₀ ℕ) :
    mono (values k_A k_B) e =
      algebraMap (Poly p) (Frac p) (monomial (exponent k_A k_B e) 1) := by
  rw [exponent, MvPolynomial.monomial_single_add, ← MvPolynomial.rename_monomial,
    ← MvPolynomial.prod_X_pow_eq_monomial]
  simp only [mono, Finsupp.prod, values, indet, mul_pow, ← pow_mul, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, map_mul, map_pow, map_prod, MvPolynomial.rename_X,
    Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm (e _)]

/-- Distinct monomials in the original variables remain distinct after dilation. -/
theorem mono_values_injective :
    Function.Injective (mono (values (p := p) k_A k_B)) := by
  intro e f h
  rw [mono_values, mono_values] at h
  have he := MvPolynomial.monomial_left_injective (one_ne_zero : (1 : ℚ) ≠ 0)
    (IsFractionRing.injective (Poly p) (Frac p) h)
  ext v
  simpa only [exponent_some] using DFunLike.congr_fun he (some v)

/-- The weighted values are admissible for every pair of natural weights. Indeed no
nonconstant monomial becomes one, even when both plane exponents are zero. -/
theorem admissible_values : Admissible (values (p := p) k_A k_B) where
  ne_zero v := (algebraicIndependent_values k_A k_B).ne_zero v
  q_ne_t := (algebraicIndependent_values k_A k_B).injective.ne (by simp)
  mono_ne_one e he := by
    intro h
    have h0 := mono_values_injective k_A k_B (h.trans (mono_zero _).symm)
    simp [h0] at he

/-- The undilated spans and gaps with the original second character expressed as
`t = s u^k`. The comparison with `values` takes `k = k_A + k_B`. -/
def originalValues (k : ℕ) (v : HookVar p) : Frac p :=
  match v with
  | .t => indet (some .t) * indet none ^ k
  | w => indet (some w)

/-- In a step `Y_i / Y_{i+1}`, the span and gap together contribute `u^(k_A+k_B)`.
This gives the same step as the original choice `t = s u^(k_A+k_B)`. -/
theorem mono_step_values {i : ℕ} (hi : i + 1 < p) :
    mono (values (p := p) k_A k_B) (step i) =
      mono (originalValues (k_A + k_B)) (step i) := by
  simp only [step, mono_add, mono_single, pow_one, spanAt, gapAt, hi, show i < p by omega,
    ↓reduceDIte, values_q, values_t, values_span, values_gap, originalValues, pow_add]
  ac_rfl

/-- With `t = s u^(k_A+k_B)` the normalized `Y` nodes agree, since all their steps agree. -/
theorem nodeYU_values (i : Fin p) :
    nodeYU (values k_A k_B) i = nodeYU (originalValues (k_A + k_B)) i := by
  rw [nodeYU, nodeYU, yExp, mono_sum, mono_sum]
  exact Finset.prod_congr rfl fun j hj => mono_step_values k_A k_B (by
    have := (Finset.mem_Ico.mp hj).2
    omega)

/-- With `t = s u^(k_A+k_B)` each `X_i = q L_i Y_i` gains precisely `u^k_A`. -/
theorem nodeXU_values (i : Fin p) :
    nodeXU (values k_A k_B) i =
      indet none ^ k_A * nodeXU (originalValues (k_A + k_B)) i := by
  rw [nodeXU_eq, nodeXU_eq, nodeYU_values]
  simp only [values_q, spanAt, i.isLt, ↓reduceDIte, values_span, originalValues]
  ac_rfl

/-- A sum of terms in `ℚ[q,s,u,L,W]`. Each pair `(α,B)` contributes the monomial of
dilated exponent `α` times the product of `1 - m` for the dilated monomials of `B`. -/
def polySum (M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))) : Poly p :=
  (M.map fun e => monomial (exponent k_A k_B e.1) 1 *
    (e.2.map fun β => 1 - monomial (exponent k_A k_B β) 1).prod).sum

/-- Evaluation of a hook sum at the weighted values agrees with its explicit polynomial. -/
theorem hookSum_values (M : Multiset ((HookVar p →₀ ℕ) × Multiset (HookVar p →₀ ℕ))) :
    hookSum (values k_A k_B) M = algebraMap (Poly p) (Frac p) (polySum k_A k_B M) := by
  simp only [hookSum, polySum, mono_values, map_multiset_sum, map_multiset_prod,
    Multiset.map_map, Function.comp_def, map_mul, map_sub, map_one]

end Dilation

open SymFun.HookRibbon.Dilation

/-- The active factor at `q, s, u^k_A L_i, u^k_B W_i` is a sum of monomials times
`p² + 1` binomials in the independent variables. Each binomial monomial involves `q` or
`s` by `HookData` and `Dilation.exponent_some`. A single multiset works for all weights. -/
def DilatedActiveExpansion (p a : ℕ) : Prop :=
  ∃ M, HookData (p ^ 2 + 1) M ∧ ∀ k_A k_B : ℕ,
    activeFactor p a (indet (some .q) / indet (some .t))
      (nodeXU (values k_A k_B)) (nodeYU (values k_A k_B)) =
        algebraMap (Poly p) (Frac p) (polySum k_A k_B M)

/-- The universal expansion specializes to the weighted dilation. The proof uses
admissibility over the rational function field, with no inequalities on the weights. -/
theorem UniversalActiveExpansion.dilation (h : UniversalActiveExpansion p a) :
    DilatedActiveExpansion p a := by
  obtain ⟨M, hM, hval⟩ := h
  refine ⟨M, hM, fun k_A k_B => ?_⟩
  simpa only [values_q, values_t, hookSum_values] using
    hval (Frac p) (values k_A k_B) (admissible_values k_A k_B)

end SymFun.HookRibbon
