import StanleyConj.Conjectures
import StanleyConj.GenStanleySums
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Macdonald Stanley sums

This file defines Macdonald Stanley sums, a sum over the Stanley diagrams of a triple with
coefficients that are Laurent polynomials in `s`, `s² = t/q`. It states the general structure
conjecture for them, `wall_factorization_2_conj_macstanley`, as printed, with one coefficient `φ_D`
per diagram `D`. That the coefficients depend only on `d(D)` is part of the `C = 2` statements only.
The frame-torus Macdonald expansion is a definition with its `C = 2` theorem, and there is no
conjecture about it for every triple. The statements at `C = 2` are in `S6MacStanleySums.lean`.

**Sources.** All three are ours and unpublished.
* `wall_factorization_2.tex` (`stanley/hidden_structure_2/`, line numbers of the version of
  9 December 2026): `conj:macstanley` (l. 842), `def:stanleysum` (l. 640), `prop:physicalschur`
  (l. 861), `def:physicalstanley` (l. 570), `lem:characters` (l. 729).
* `positivity_notes.md` (`stanley/hidden_structure_2/`, version of 9 December 2026): §76.1, item 2.
* `macdonald_stanley_sums_lean_brief.md` (an uncommitted file in the worktree `blissful-wu-bcf352`,
  version of 9 December 2026), Part 2 (c): the frame-torus expansion.

**Conventions.**
* `macPair macQ macT Q μ ν λ = ⟨J_μ J_ν, J_λ⟩_{q,t}` with `J_λ = c_λ(q,t) P_λ` (library) is the
  paper's `G_T` (`lem:characters`, l. 729: `G_T = ⟨J_μ J_ν, J_λ⟩`), with no further normalization.
* The library's `macHook` is the paper's: `U ↦ 1 - M_b`, `L ↦ 1 - κ M_b`, `M_b = q^{a+1} t^l`,
  `κ = t/q`. The library's `StanleyDiagram.value` and `StanleyDiagram.weight` are the paper's value
  and weight (`def:physicalstanley`, l. 570).
* **The field.** A Laurent polynomial in `s` is a finitely supported function `ℤ →₀ ℚ` (exponent
  to coefficient). An identity "in `ℚ(q,t)(s)` with `s² = t/q`" is stated in every field `F` with a
  ring map `ι : ℚ(q,t) → F` (the library's `QQt`) and an element `s` with `s² · ι(q) = ι(t)`:
  `MacRepresents` quantifies over all such `(F, ι, s)`. The embedding of `QQt` is `ι`. One such
  field is the algebraic closure of `QQt` with `ι = algebraMap` (`exists_sqrtTonq`, proved here),
  so the condition is not vacuous. Another is the field of rational functions in `s` and `q` with
  `t := s² q`. Its embedding of `QQt` needs the injectivity of `ℚ[q,t] → ℚ[s,q]`,
  `(q, t) ↦ (q, s² q)`, which is not proved here.

**Statements.**
* `IsMacStanleySum`, `macStanleyValue`, `MacRepresents` (`def:stanleysum`, l. 640): definitions.
* `wall_factorization_2_conj_macstanley` (`conj:macstanley`, l. 842): conjecture.
* `MacSchurNormalization` (`prop:physicalschur`, l. 861): proved in the paper, not in Lean.
* `weight_sum_eq_zero_of_shift_sum`, `weight_clause_of_schur`,
  `wall_factorization_2_conj_macstanley_iff` (the remark after `prop:physicalschur`, l. 883;
  `positivity_notes.md` §76.1, item 2): proved here.
* The frame torus (`macdonald_stanley_sums_lean_brief.md`, Part 2 (c)): `IsMacExpansion`
  (definition), `MacExpansionUnique`
  (by hand, not refereed, not proved in Lean).
-/

open MvPolynomial SymFun StanleyDiagram

namespace MacStanleySums

noncomputable section

/-! ## Laurent polynomials in `s` -/

/-- A Laurent polynomial in `s` with rational coefficients: the coefficient of `s^k` at `k`. -/
abbrev SLaurent := ℤ →₀ ℚ

/-- Invariance under the inversion `ι : s ↦ s⁻¹` (wall_factorization_2.tex, Definition
`def:stanleysum`, l. 650, and the ring `ℚ[s^±]^ι`, l. 829: `φ(s) = φ(s⁻¹)`). -/
def IsInvInvariant (f : SLaurent) : Prop := ∀ k, f (-k) = f k

/-- Integer coefficients. -/
def HasIntCoeffs (f : SLaurent) : Prop := ∀ k, ∃ z : ℤ, f k = z

/-- The value at `s = 1`. -/
def at1 (f : SLaurent) : ℚ := f.sum fun _ a => a

/-- Multiplication by `s^w`. -/
def shift (f : SLaurent) (w : ℤ) : SLaurent := f.mapDomain (· + w)

/-- The value of `f` at an element `s` of a field `F` with a ring map `ι : QQt → F`. -/
def lpEval {F : Type*} [Field F] (ι : QQt →+* F) (f : SLaurent) (s : F) : F :=
  f.sum fun k a => ι (a : QQt) * s ^ k

/-- `s` is a square root of `t/q = κ`: `s² · ι(q) = ι(t)`. -/
def IsSqrtTonq {F : Type*} [Field F] (ι : QQt →+* F) (s : F) : Prop := s ^ 2 * ι macQ = ι macT

/-- `q ≠ 0` in `ℚ(q,t)`. -/
theorem macQ_ne_zero : macQ ≠ 0 := by
  unfold macQ
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt)).2
    (MvPolynomial.X_ne_zero 0)

/-- **A field with a square root of `t/q`** (proved here): the algebraic closure of `QQt`. -/
theorem exists_sqrtTonq :
    ∃ s : AlgebraicClosure QQt, IsSqrtTonq (algebraMap QQt (AlgebraicClosure QQt)) s := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap QQt (AlgebraicClosure QQt) (macT / macQ)) (n := 2) (by norm_num)
  refine ⟨z, ?_⟩
  rw [IsSqrtTonq, hz, map_div₀, div_mul_cancel₀]
  exact (map_ne_zero _).2 macQ_ne_zero

/-! ## Macdonald Stanley sums (`def:stanleysum`, l. 640) -/

variable {μ ν lam : YoungDiagram}

/-- **A Macdonald Stanley sum** (wall_factorization_2.tex, Definition `def:stanleysum`, l. 640):
coefficients `c_D ∈ ℚ[s, s⁻¹]`, one for each Stanley diagram `D` of the triple, each invariant under
`s ↦ s⁻¹`. -/
def IsMacStanleySum (c : StanleyDiagram μ ν lam → SLaurent) : Prop := ∀ D, IsInvInvariant (c D)

/-- **The value of a Macdonald Stanley sum** (Definition `def:stanleysum`, l. 651):
`Σ_D c_D(s) s^{-wt(D)} [D]` with Macdonald hooks, in a field `F` with `ι : QQt → F`. -/
def macStanleyValue {F : Type*} [Field F] (ι : QQt →+* F) (s : F)
    (c : StanleyDiagram μ ν lam → SLaurent) : F :=
  ∑ D, lpEval ι (c D) s * s ^ (-(weight D)) * value (macHook (ι macQ) (ι macT)) D

/-- **The sum represents `G_T`** (Definition `def:stanleysum`, l. 652): its value is
`G_T = macPair macQ macT Q μ ν λ`, in every field `F` with `ι : QQt → F` and every `s` with
`s² = ι(t)/ι(q)`. -/
def MacRepresents (Q : YoungDiagram → SymFun QQt) (c : StanleyDiagram μ ν lam → SLaurent) : Prop :=
  ∀ (F : Type) [Field F] (ι : QQt →+* F) (s : F), IsSqrtTonq ι s →
    macStanleyValue ι s c = ι (macPair macQ macT Q μ ν lam)

/-! ## The conjecture (`conj:macstanley`, l. 842) -/

/-- **General structure conjecture, Macdonald case** (wall_factorization_2.tex,
Conjecture `conj:macstanley`, l. 842, as printed). For every triple `(μ, ν; λ)` there is a
Macdonald Stanley sum representing `G_T` whose coefficients `φ_D` are Laurent polynomials in `s`
with integer coefficients, invariant under `s ↦ s⁻¹`, with `Σ_D φ_D(1) wt(D) = 0`. Status:
conjecture. By `wall_factorization_2_conj_macstanley_iff` (proved here) the last clause follows from
the others and `MacSchurNormalization`. The Jack case is the library's
`mickler_2401_01582v3_conj_1_7_general_structure_jack`. -/
def wall_factorization_2_conj_macstanley : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ μ ν lam : YoungDiagram, ∃ φ : StanleyDiagram μ ν lam → SLaurent,
      IsMacStanleySum φ ∧ (∀ D, HasIntCoeffs (φ D)) ∧ MacRepresents Q φ ∧
        ∑ D, at1 (φ D) * (weight D : ℚ) = 0

/-! ## Schur normalization (`prop:physicalschur`, l. 861) -/

/-- **Schur normalization** (wall_factorization_2.tex, Proposition `prop:physicalschur`, l. 861).
For every Macdonald Stanley sum `φ` representing `G_T`,
`Σ_D φ_D(s) s^{-wt(D)} = c_T` and `Σ_D φ_D(s) s^{+wt(D)} = c_T` as Laurent polynomials in `s`,
`c_T = lrCoeff μ ν λ`. Set `t = s² q`, then specialize to `q = 0` at fixed `s`.
`MacStanleySchur.lean` proves this statement using `macAtZero` and the substitution on
polynomials. -/
def MacSchurNormalization : Prop :=
  ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
    ∀ (μ ν lam : YoungDiagram) (φ : StanleyDiagram μ ν lam → SLaurent),
      IsMacStanleySum φ → MacRepresents Q φ →
        ∑ D, shift (φ D) (-(weight D)) = Finsupp.single 0 (lrCoeff μ ν lam) ∧
          ∑ D, shift (φ D) (weight D) = Finsupp.single 0 (lrCoeff μ ν lam)

/-- The derivative at `s = 1`: `Σ_k k a_k`. -/
def d1 : SLaurent →+ ℚ := Finsupp.liftAddHom fun k => AddMonoidHom.mulLeft (k : ℚ)

theorem d1_apply (f : SLaurent) : d1 f = f.sum fun k a => (k : ℚ) * a := by
  rw [d1, Finsupp.liftAddHom_apply]
  rfl

theorem d1_shift (f : SLaurent) (w : ℤ) : d1 (shift f w) = d1 f + (w : ℚ) * at1 f := by
  rw [d1_apply, d1_apply, shift,
    Finsupp.sum_mapDomain_index (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _), at1,
    Finsupp.mul_sum, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun k _ => ?_
  push_cast
  ring

theorem d1_eq_zero_of_invariant (f : SLaurent) (hf : IsInvInvariant f) : d1 f = 0 := by
  have hneg : f.mapDomain Neg.neg = f := by
    ext k
    have h := Finsupp.mapDomain_apply neg_injective f (-k)
    rw [neg_neg] at h
    rw [h, hf]
  have h2 : d1 (f.mapDomain Neg.neg) = -d1 f := by
    rw [d1_apply, d1_apply,
      Finsupp.sum_mapDomain_index (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _)]
    unfold Finsupp.sum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [hneg] at h2
  linarith

/-- **The weight clause from the Schur normalization** (`positivity_notes.md` §76.1, item 2,
proved here).
If `Σ_i φ_i(s) s^{-w_i}` is a constant and every `φ_i` is invariant under `s ↦ s⁻¹`, then
`Σ_i φ_i(1) w_i = 0`: the derivative at `s = 1` vanishes on invariant Laurent polynomials and sends
`φ(s) s^{-w}` to `φ'(1) - w φ(1)`. -/
theorem weight_sum_eq_zero_of_shift_sum {ι : Type*} [Fintype ι] (φ : ι → SLaurent) (w : ι → ℤ)
    (c : ℚ) (hφ : ∀ i, IsInvInvariant (φ i))
    (h : ∑ i, shift (φ i) (-(w i)) = Finsupp.single 0 c) :
    ∑ i, at1 (φ i) * (w i : ℚ) = 0 := by
  have hz : ∀ i, d1 (φ i) = 0 := fun i => d1_eq_zero_of_invariant _ (hφ i)
  have h0 : d1 (Finsupp.single 0 c) = 0 := by
    rw [d1_apply, Finsupp.sum_single_index (by simp)]
    simp
  have h1 := congrArg d1 h
  rw [map_sum, h0] at h1
  simp only [d1_shift, hz, zero_add] at h1
  have h2 : ∑ i, at1 (φ i) * (w i : ℚ) = -∑ i, ((-(w i) : ℤ) : ℚ) * at1 (φ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [h2, h1, neg_zero]

/-- With the Schur normalization, every Macdonald Stanley sum representing `G_T` satisfies
`Σ_D φ_D(1) wt(D) = 0` (proved here). -/
theorem weight_clause_of_schur (hS : MacSchurNormalization) (Q : YoungDiagram → SymFun QQt)
    (hQ : IsMacdonaldP macQ macT Q) (φ : StanleyDiagram μ ν lam → SLaurent)
    (hφ : IsMacStanleySum φ) (hR : MacRepresents Q φ) :
    ∑ D, at1 (φ D) * (weight D : ℚ) = 0 :=
  weight_sum_eq_zero_of_shift_sum φ weight _ hφ (hS Q hQ μ ν lam φ hφ hR).1

/-- **With the Schur normalization, the weight clause of `conj:macstanley` follows from the other
clauses** (proved here, the remark after `prop:physicalschur`, l. 883). -/
theorem wall_factorization_2_conj_macstanley_iff (hS : MacSchurNormalization) :
    wall_factorization_2_conj_macstanley ↔
      ∀ Q : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT Q →
        ∀ μ ν lam : YoungDiagram, ∃ φ : StanleyDiagram μ ν lam → SLaurent,
          IsMacStanleySum φ ∧ (∀ D, HasIntCoeffs (φ D)) ∧ MacRepresents Q φ := by
  constructor
  · intro H Q hQ μ ν lam
    obtain ⟨φ, h1, h2, h3, -⟩ := H Q hQ μ ν lam
    exact ⟨φ, h1, h2, h3⟩
  · intro H Q hQ μ ν lam
    obtain ⟨φ, h1, h2, h3⟩ := H Q hQ μ ν lam
    exact ⟨φ, h1, h2, h3, weight_clause_of_schur hS Q hQ φ h1 h3⟩

end

end MacStanleySums

/-! ## The frame torus -/

namespace UnionCorr

namespace FrameSums

noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Laurent polynomials in the characters `T_b` (`b` an upper coordinate) and `c` of the frame
torus. -/
abbrev FrameLaurent (σ : Type*) := AddMonoidAlgebra ℤ (Option σ →₀ ℤ)

/-- The monomial `e^γ`. -/
def frameMono (γ : Option σ →₀ ℤ) : FrameLaurent σ := AddMonoidAlgebra.single γ 1

/-- A Laurent polynomial in `c` alone: `Σ_k f(k) c^k`. -/
def cLaurent (f : ℤ →₀ ℤ) : FrameLaurent σ :=
  f.sum fun k a => AddMonoidAlgebra.single (k • Finsupp.single none 1) a

/-- **The right side of a Macdonald expansion**:
`Σ_{A ⊆ upper} ψ_A(c) ∏_{b ∈ A} (1 - T_b) ∏_{b ∈ upper \ A} (1 - T_b / c)`, where the upper
coordinate `b = u_b` names its box, `T_b` is its character, `1 - T_b` the upper hook and
`1 - T_b / c` the lower hook. -/
def macExpansionSum (F : Frame σ) (ψ : Finset σ → ℤ →₀ ℤ) : FrameLaurent σ :=
  ∑ A ∈ F.upper.powerset, cLaurent (ψ A) *
    (∏ b ∈ A, (1 - frameMono (Finsupp.single (some b) 1))) *
    ∏ b ∈ F.upper \ A, (1 - frameMono (Finsupp.single (some b) 1 - Finsupp.single none 1))

/-- **A Macdonald expansion of `J`** (`macdonald_stanley_sums_lean_brief.md`, Part 2 (c)): a
definition, ours. It says that `e^m · 𝒦_frame(J)` equals `macExpansionSum F ψ`, coefficient by
coefficient, where `𝒦_frame(J)` is the library's `kPoly` for the frame grading (the coefficient of
`e^γ` at `γ`), `e^m` is a monomial and every `ψ_A` is a Laurent polynomial in `c` with integer
coefficients. `A` is the set of the boxes whose coordinate `u_b` vanishes. -/
def IsMacExpansion (F : Frame σ) (J : Ideal (MvPolynomial σ ℂ)) (m : Option σ →₀ ℤ)
    (ψ : Finset σ → ℤ →₀ ℤ) : Prop :=
  ∀ γ, Geo.kPoly (frameWt F) J (γ - m) = (macExpansionSum F ψ).coeff γ

/-- **Uniqueness of the coefficients** (`macdonald_stanley_sums_lean_brief.md`, Part 2 (c): the
products are linearly independent over the Laurent polynomials in `c`). For a fixed monomial `m`,
two Macdonald expansions of `J` have the same `ψ_A` for every set `A` of boxes. Status: by hand,
not refereed, not proved in Lean. -/
def MacExpansionUnique (F : Frame σ) : Prop :=
  ∀ (J : Ideal (MvPolynomial σ ℂ)) (m : Option σ →₀ ℤ) (ψ ψ' : Finset σ → ℤ →₀ ℤ),
    IsMacExpansion F J m ψ → IsMacExpansion F J m ψ' → ∀ A ⊆ F.upper, ψ A = ψ' A

open scoped Pointwise in
omit [Fintype σ] in
private theorem support_mul_bound {b : σ} (a d : ℤ) (p q : FrameLaurent σ)
    (hp : ∀ γ ∈ p.coeff.support, 0 ≤ γ (some b) ∧ γ (some b) ≤ a)
    (hq : ∀ γ ∈ q.coeff.support, 0 ≤ γ (some b) ∧ γ (some b) ≤ d)
    (γ : Option σ →₀ ℤ) (hγ : γ ∈ (p * q).coeff.support) :
    0 ≤ γ (some b) ∧ γ (some b) ≤ a + d := by
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset p q hγ)
  have h₁ := hp x hx
  have h₂ := hq y hy
  rw [Finsupp.add_apply]
  omega

omit [Fintype σ] in
private theorem hookProd_bound (b : σ) (S : Finset σ) (e : σ → ℤ)
    (γ : Option σ →₀ ℤ)
    (hγ : γ ∈ (∏ j ∈ S,
      (1 - frameMono (Finsupp.single (some j) 1 - Finsupp.single none (e j)))).coeff.support) :
    0 ≤ γ (some b) ∧ γ (some b) ≤ if b ∈ S then 1 else 0 := by
  induction S using Finset.induction_on generalizing γ with
  | empty =>
    have h0 : γ = 0 := by
      simpa [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] using hγ
    simp [h0]
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj] at hγ
    have hh (x : Option σ →₀ ℤ)
        (hx : x ∈ (1 - frameMono (Finsupp.single (some j) 1 -
          Finsupp.single none (e j))).coeff.support) :
        0 ≤ x (some b) ∧ x (some b) ≤ if b = j then 1 else 0 := by
      have hx' : x = 0 ∨ x = Finsupp.single (some j) 1 - Finsupp.single none (e j) := by
        by_contra! hn
        apply (Finsupp.mem_support_iff.mp hx)
        simp [AddMonoidAlgebra.one_def, frameMono, AddMonoidAlgebra.coeff_single,
          Ne.symm hn.1, Ne.symm hn.2]
      rcases hx' with rfl | rfl <;> by_cases h : b = j <;>
        simp [h, Ne.symm]
    have h := support_mul_bound _ _ _ _ hh ih γ hγ
    by_cases hb : b = j
    · subst b
      simpa [hj] using h
    · simpa [hb] using h

omit [Fintype σ] [DecidableEq σ] in
private theorem cLaurent_bound (b : σ) (f : ℤ →₀ ℤ) (γ : Option σ →₀ ℤ)
    (hγ : γ ∈ (cLaurent (σ := σ) f).coeff.support) :
    0 ≤ γ (some b) ∧ γ (some b) ≤ 0 := by
  suffices h : γ (some b) = 0 by simp [h]
  by_contra h
  apply Finsupp.mem_support_iff.mp hγ
  unfold cLaurent Finsupp.sum
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hne : k • (Finsupp.single none 1 : Option σ →₀ ℤ) ≠ γ := by
    intro he
    apply h
    simpa using (congrArg (fun x : Option σ →₀ ℤ => x (some b)) he).symm
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]

/-- In a frame expansion the exponent of any box character has only the two possible
values obtained by shifting `0` and `1` by the normalizing monomial. -/
theorem IsMacExpansion.exponent_bounds {F : Frame σ} {J : Ideal (MvPolynomial σ ℂ)}
    {m : Option σ →₀ ℤ} {ψ : Finset σ → ℤ →₀ ℤ} (h : IsMacExpansion F J m ψ)
    (b : σ) (γ : Option σ →₀ ℤ) (hγ : Geo.kPoly (frameWt F) J γ ≠ 0) :
    0 ≤ γ (some b) + m (some b) ∧ γ (some b) + m (some b) ≤ 1 := by
  have hne := h (γ + m)
  rw [add_sub_cancel_right] at hne
  have hn : (macExpansionSum F ψ).coeff (γ + m) ≠ 0 := hne ▸ hγ
  unfold macExpansionSum at hn
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hn
  obtain ⟨A, hA, hcoef⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have ha := Finset.mem_powerset.mp hA
  have hprod :
      (∏ j ∈ A, (1 - frameMono (Finsupp.single (some j) 1))) *
          (∏ j ∈ F.upper \ A, (1 - frameMono (Finsupp.single (some j) 1 -
            Finsupp.single none 1))) =
        ∏ j ∈ F.upper, (1 - frameMono (Finsupp.single (some j) 1 -
          Finsupp.single none (if j ∈ A then 0 else 1))) := by
    rw [← Finset.prod_sdiff ha]
    rw [mul_comm]
    congr 1 <;> apply Finset.prod_congr rfl <;> intro j hj
    · simp [(Finset.mem_sdiff.mp hj).2]
    · simp [hj]
  rw [mul_assoc, hprod] at hcoef
  have hh := support_mul_bound 0 _ _ _ (cLaurent_bound b _) (hookProd_bound b _ _) _
    (Finsupp.mem_support_iff.mpr hcoef)
  rw [Finsupp.add_apply, zero_add] at hh
  exact ⟨hh.1, hh.2.trans (by split_ifs <;> omega)⟩

/-- Two exponents at distance at least two in one box obstruct the one-hook-per-box expansion,
independently of the choice of monomial normalization. -/
theorem no_macExpansion_of_exponent_gap (F : Frame σ) (J : Ideal (MvPolynomial σ ℂ))
    (b : σ) (γ₁ γ₂ : Option σ →₀ ℤ)
    (h₁ : Geo.kPoly (frameWt F) J γ₁ ≠ 0) (h₂ : Geo.kPoly (frameWt F) J γ₂ ≠ 0)
    (hgap : 1 < γ₂ (some b) - γ₁ (some b)) :
    ¬ ∃ m ψ, IsMacExpansion F J m ψ := by
  rintro ⟨m, ψ, h⟩
  have e₁ := h.exponent_bounds b γ₁ h₁
  have e₂ := h.exponent_bounds b γ₂ h₂
  omega

/-- Three distinct exponents in one box obstruct the one-hook-per-box expansion,
independently of the choice of monomial normalization. -/
theorem no_macExpansion_of_three_exponents (F : Frame σ) (J : Ideal (MvPolynomial σ ℂ))
    (b : σ) (γ₁ γ₂ γ₃ : Option σ →₀ ℤ)
    (h₁ : Geo.kPoly (frameWt F) J γ₁ ≠ 0) (h₂ : Geo.kPoly (frameWt F) J γ₂ ≠ 0)
    (h₃ : Geo.kPoly (frameWt F) J γ₃ ≠ 0)
    (h₁₂ : γ₁ (some b) ≠ γ₂ (some b)) (h₁₃ : γ₁ (some b) ≠ γ₃ (some b))
    (h₂₃ : γ₂ (some b) ≠ γ₃ (some b)) :
    ¬ ∃ m ψ, IsMacExpansion F J m ψ := by
  rintro ⟨m, ψ, h⟩
  have e₁ := h.exponent_bounds b γ₁ h₁
  have e₂ := h.exponent_bounds b γ₂ h₂
  have e₃ := h.exponent_bounds b γ₃ h₃
  omega

end

end FrameSums

end UnionCorr
