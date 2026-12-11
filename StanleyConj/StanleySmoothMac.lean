import StanleyConj.StanleySmoothDefs
import StanleyConj.StanleySumDict
import StanleyConj.TangentSpaceProof
import StanleyConj.WeightZero

/-!
# The Macdonald form of Stanley's Conjecture 8.5 from the shape of `𝒦(TC_T)`

This file proves that if the `K`-polynomial of the tangent cone `TC_T` has the shape `KTCLinear`
and Claim K holds in its weak form, then `G_T = ε q^i t^j [D(A₀)]`, and deduces that, when
`c^λ_{μν} = 1`, `G_T = [D(A₀)]` with a diagram of weight `0`.

**Sources.** All are ours and unpublished, in `stanley/hidden_structure_2/`:
`stanley85_from_smoothness_note.tex` (version of 9 December 2026), called the note, Proposition 1.2
and Theorem 1.3; `positivity_s85_from_smoothness_for_lean.md` (version of 9 December 2026), called
the report, §8; `positivity_notes.md` (version of 10 December 2026), §72 (proved by hand there, not
refereed).

For a triple `T = (μ, ν; λ)` with `N = |λ|`, `G_T` is `macPair macQ macT Q μ ν lam`, the coefficient
of `J_λ` in `J_μ J_ν` times `∏_{b∈λ} (1 - q^{a_b+1} t^{l_b})(1 - q^{a_b} t^{l_b+1})`. For a set `A`
of boxes, `value (macHook macQ macT) (diagOf A)` is
`∏_{b∈A} (1 - q^{a_b+1} t^{l_b}) ∏_{b∉A} (1 - q^{a_b} t^{l_b+1})` (`MacAux.value_diagOf_eq`).

**What this file uses.** The weak form of Claim K at `T` (`ClaimKWeakAt`) and the regularity of
`G_T` at `q = t = 0` with the value `c^λ_{μν}` (`MacAtZero`). Both are hypotheses of the theorems
of this file. The lemma `claimKWeakAt_of_unionMac` obtains the
weak form from Claim K. The proof `unionMac` in `UnionFKTheorem.lean` uses the three
cited inputs of Statement F_K.
`MacAtZero` is proved as `macAtZero` (`MacAtZero.lean`), and the theorems of this file keep it as a
hypothesis. The shape of `𝒦(TC_T)` (`KTCLinear`) is a hypothesis too. It holds at a smooth point of
the union correspondence (note, proof of Theorem 1.1 (i), with
input (I4)), which is `ktcLinear_of_smooth` in `StanleySmoothJack.lean`. The file also
uses `tangentSpaceKPoly` (`TangentSpaceProof.lean`), to divide by `𝒦(V_T)`, and
Macdonald's symmetry `P_λ(q⁻¹, t⁻¹) = P_λ(q, t)` in the form of `SymFun.macPair_map_inversion`
(`WeightZero.lean`).

The Jack statements of `StanleySmoothJack.lean` do not depend on this file.

**Results.**
* `claimKWeakAt_of_unionMac`: Claim K (`UnionMac`) gives its weak form at every triple with
  `I_T ∈ 𝔏`, with the sign `(-1)^N` and the monomial `q^{n(μ') + n(ν')} t^{n(λ) + N}`, where
  `n(ρ') = armSum ρ` is the sum of the arms and `n(λ) = legSum λ` the sum of the legs.
* `macPair_eq_monomial_value` (note, proof of Theorem 1.3): if `𝒦(TC_T)` has the shape of
  `KTCLinear` for `A₀` and the weak form of Claim K holds at `T`, then `G_T = ε q^i t^j [D(A₀)]`.
* `monomial_value_count` (note, Proposition 1.2 (ii), and report §8 (ii)): if
  `G_T = ε q^i t^j [D]`, then `j = -i` and `wt(D) = 2 i`. For `D = D(A)` this is `|A| = N - 2 i`
  (`monomial_value_count_diagOf`).
* `macPair_eq_sign_mul_value_of_monomial` (note, Proposition 1.2 (iii)): given `MacAtZero`,
  the equality `G_T = ε q^i t^j [D(A₀)]` gives `c^λ_{μν} = ε`, `G_T = ε [D(A₀)]` and
  `wt(D(A₀)) = 0`.
* `macPair_eq_sign_mul_value_of_ktcLinear` and `macPair_eq_value_and_weight_zero_of_ktcLinear`
  (note, Theorem 1.3): `macPair_eq_sign_mul_value_of_monomial` applied to
  `macPair_eq_monomial_value`. If moreover `c^λ_{μν} = 1`, then `G_T = [D(A₀)]`.

**The input `tangentSpaceKPoly`** (proved in `TangentSpaceProof.lean`). It reaches no `sorry`
(see its docstring): Fogarty's dimension bound and Stacks tags 00KQ and 00NQ, which
`WGA.initialChart` uses, are proved. `macPair_eq_monomial_value`,
`macPair_eq_sign_mul_value_of_ktcLinear` and `macPair_eq_value_and_weight_zero_of_ktcLinear` use
it. `macPair_eq_monomial_value_of_kTS` has `𝒦(V_T) ≠ 0` at `u = q`, `v = 1/t` as a hypothesis
instead, and `claimKWeakAt_of_unionMac`, `monomial_value_count` and
`macPair_eq_sign_mul_value_of_monomial` do not use `tangentSpaceKPoly`.
-/

open MvPolynomial SymFun StanleyDiagram

namespace UnionCorr

namespace StanleySmooth

open StanleySum StairTC

noncomputable section

namespace MacAux

/-! ## Signed monomials `ε q^i t^j` -/

/-- `x = ε q^i t^j` with `ε = ±1` and integers `i`, `j`. -/
def IsSignMono (x : QQt) : Prop :=
  ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧ x = (ε : QQt) * macQ ^ i * macT ^ j

/-- For a sign `ε = ±1` and arbitrary integer exponents `i, j`,
`ε q^i t^j` is a signed Laurent monomial. -/
theorem isSignMono_mk {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i j : ℤ) :
    IsSignMono ((ε : QQt) * macQ ^ i * macT ^ j) :=
  ⟨ε, i, j, hε, rfl⟩

/-- The unit is the signed Laurent monomial with positive sign and both exponents zero. -/
theorem isSignMono_one : IsSignMono 1 := ⟨1, 0, 0, Or.inl rfl, by simp⟩

/-- The product of two signed monomials `ε q^i t^j` is a signed monomial. -/
theorem IsSignMono.mul {x y : QQt} (hx : IsSignMono x) (hy : IsSignMono y) :
    IsSignMono (x * y) := by
  obtain ⟨ε, i, j, hε, rfl⟩ := hx
  obtain ⟨ε', i', j', hε', rfl⟩ := hy
  refine ⟨ε * ε', i + i', j + j', ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · rw [zpow_add₀ macQ_ne_zero, zpow_add₀ macT_ne_zero]
    push_cast
    ring

/-- A finite product of signed Laurent monomials is a signed Laurent monomial.
This combines the correction factors from the lower hooks. -/
theorem isSignMono_prod {ι : Type*} (s : Finset ι) (f : ι → QQt)
    (hf : ∀ b ∈ s, IsSignMono (f b)) : IsSignMono (∏ b ∈ s, f b) :=
  Finset.prod_induction f IsSignMono (fun _ _ ha hb => ha.mul hb) isSignMono_one hf

/-- `-(q^a t^b)⁻¹ = (-1) q^{-a} t^{-b}`. -/
theorem isSignMono_neg_inv (a b : ℕ) : IsSignMono (-(macQ ^ a * macT ^ b)⁻¹) := by
  refine ⟨-1, -(a : ℤ), -(b : ℤ), Or.inr rfl, ?_⟩
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_inv]
  push_cast
  ring

/-! ## The monomials `q^a t^b` -/

/-- `q^a t^b` for integers `a`, `b`. -/
def qtMono (a b : ℤ) : QQt := macQ ^ a * macT ^ b

/-- Multiplying two Laurent monomials in `q` and `t` adds their exponent pairs. -/
theorem qtMono_mul (a b c d : ℤ) : qtMono a b * qtMono c d = qtMono (a + c) (b + d) := by
  unfold qtMono
  rw [zpow_add₀ macQ_ne_zero, zpow_add₀ macT_ne_zero]
  ring

/-- `q^a t^b = q^c t^d` only for `a = c` and `b = d`. -/
theorem qtMono_inj {a b c d : ℤ} (h : qtMono a b = qtMono c d) : a = c ∧ b = d := by
  have h1 : qtMono (a - c) (b - d) = 1 := by
    have h2 := congrArg (· * qtMono (-c) (-d)) h
    simp only [qtMono_mul, ← sub_eq_add_neg, sub_self] at h2
    rw [h2]
    simp [qtMono]
  have h3 : macQ ^ (a - c) * macT⁻¹ ^ (d - b) = 1 := by
    rw [inv_zpow', neg_sub]
    exact h1
  by_contra hne
  refine macQ_zpow_mul_ne_one (a - c) (d - b) ?_ h3
  by_contra h4
  push Not at h4
  exact hne ⟨by omega, by omega⟩

/-! ## The value of `D(A)` as a product over the boxes -/

/-- The hook of state `s` of a box `b`, in the partition of `b`. -/
def boxHook {R : Type*} (h : HookState → YoungDiagram → ℕ × ℕ → R) (s : HookState)
    {μ ν lam : YoungDiagram} : Box μ ν lam → R
  | .inl c => h s μ c
  | .inr (.inl c) => h s ν c
  | .inr (.inr c) => h s lam c

/-- `value h (D(A)) = ∏_{b∈A} h^U_b ∏_{b∉A} h^L_b`, for every hook function `h`. -/
theorem value_diagOf_eq {R : Type*} [CommMonoid R] (h : HookState → YoungDiagram → ℕ × ℕ → R)
    {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam)) :
    value h (diagOf A) = (∏ b ∈ A, boxHook h .U b) * ∏ b ∈ Aᶜ, boxHook h .L b := by
  have h1 : value h (diagOf A) =
      ∏ b, boxHook h (if b ∈ A then HookState.U else HookState.L) b := by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    unfold value
    rw [mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_) <;>
      refine Fintype.prod_congr _ _ fun c => ?_
    · by_cases hc : (Sum.inl c : Box μ ν lam) ∈ A <;> simp [diagOf, boxHook, hc]
    · by_cases hc : (Sum.inr (Sum.inl c) : Box μ ν lam) ∈ A <;> simp [diagOf, boxHook, hc]
    · by_cases hc : (Sum.inr (Sum.inr c) : Box μ ν lam) ∈ A <;> simp [diagOf, boxHook, hc]
  rw [h1, ← Finset.prod_mul_prod_compl A]
  congr 1
  · exact Finset.prod_congr rfl fun b hb => by rw [if_pos hb]
  · exact Finset.prod_congr rfl fun b hb => by rw [if_neg (Finset.mem_compl.mp hb)]

/-- The upper Macdonald hook of a box: `1 - q^{a+1} t^{l}`. -/
theorem boxHook_macHook_U {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    boxHook (macHook macQ macT) .U b = 1 - macQ ^ ((boxAL b).1 + 1) * macT ^ (boxAL b).2 := by
  rcases b with c | c | c <;> rfl

/-- The lower Macdonald hook of a box: `1 - q^{a} t^{l+1}`. -/
theorem boxHook_macHook_L {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    boxHook (macHook macQ macT) .L b = 1 - macQ ^ (boxAL b).1 * macT ^ ((boxAL b).2 + 1) := by
  rcases b with c | c | c <;> rfl

/-! ## `𝒦(V_T)` and `𝒦(TC_T)` at `u = q`, `v = 1/t` -/

/-- `𝒦(V_T)` at `u = q`, `v = 1/t` is nonzero, for every triple. By `tangentSpaceKPoly`
(`TangentSpaceProof.lean`),
`𝒦(V_T) ∏_w (1 - e^{w + σ})` is the product of the factors `1 - e^w` over the weights `w` of the
coordinates of the chart, and each such factor is `1 - q^a t^{-b}` with `(a, b) ≠ 0`. -/
theorem kEval_kTS_ne_zero (μ ν lam : YoungDiagram) : kEval macQ macT⁻¹ (kTS μ ν lam) ≠ 0 := by
  have hq : macQ ≠ 0 := macQ_ne_zero
  have ht : macT⁻¹ ≠ 0 := inv_ne_zero macT_ne_zero
  have h2 := congrArg (kEval macQ macT⁻¹) (tangentSpaceKPoly μ ν lam)
  rw [kEval_altSumM _ _ hq ht _ _ (kTS_finite _ _ _),
    kEval_altSumM _ _ hq ht _ _ delta0_support_finite, kEval_delta0, mul_one] at h2
  intro h0
  rw [h0, mul_zero, eq_comm] at h2
  refine Multiset.prod_ne_zero (fun hz => ?_) h2
  obtain ⟨v, hv, hv0⟩ := Multiset.mem_map.mp hz
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hv
  apply macQ_zpow_mul_ne_one (wT _ _ _ x TBasis.e1) (wT _ _ _ x TBasis.e2)
  · by_contra hc
    push Not at hc
    apply wT_ne_zero _ _ _ x
    ext b
    rcases b
    · exact hc.1
    · exact hc.2
    · exact wT_deg _ _ _ x
  · have h0' : 1 - macQ ^ (wT _ _ _ x TBasis.e1) * macT⁻¹ ^ (wT _ _ _ x TBasis.e2) = 0 := by
      simpa [wT'] using hv0
    exact (sub_eq_zero.mp h0').symm

/-- Adding the total-degree character leaves the first plane weight unchanged. -/
theorem addDeg_e1 (γ : TBasis →₀ ℤ) : addDeg γ TBasis.e1 = γ TBasis.e1 := by simp [addDeg]

/-- Adding the total-degree character leaves the second plane weight unchanged. -/
theorem addDeg_e2 (γ : TBasis →₀ ℤ) : addDeg γ TBasis.e2 = γ TBasis.e2 := by simp [addDeg]

/-- The factor of `U_b + σ` at `u = q`, `v = 1/t` is the upper Macdonald hook of `b`. -/
theorem factor_boxU {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    1 - macQ ^ (addDeg (boxU b) TBasis.e1) * macT⁻¹ ^ (addDeg (boxU b) TBasis.e2) =
      boxHook (macHook macQ macT) .U b := by
  have e1 : addDeg (boxU b) TBasis.e1 = (((boxAL b).1 + 1 : ℕ) : ℤ) := by
    rw [addDeg_e1, boxU, wt2_e1]
    norm_cast
  have e2 : addDeg (boxU b) TBasis.e2 = -(((boxAL b).2 : ℕ) : ℤ) := by
    rw [addDeg_e2, boxU, wt2_e2]
  rw [e1, e2, boxHook_macHook_U, inv_zpow', neg_neg, zpow_natCast, zpow_natCast]

/-- The factor of `-L_b + σ` at `u = q`, `v = 1/t` is `-(q^{a} t^{l+1})⁻¹` times the lower
Macdonald hook of `b`. -/
theorem factor_boxL {μ ν lam : YoungDiagram} (b : Box μ ν lam) :
    1 - macQ ^ (addDeg (-boxL b) TBasis.e1) * macT⁻¹ ^ (addDeg (-boxL b) TBasis.e2) =
      -(macQ ^ (boxAL b).1 * macT ^ ((boxAL b).2 + 1))⁻¹ * boxHook (macHook macQ macT) .L b := by
  have e1 : addDeg (-boxL b) TBasis.e1 = -(((boxAL b).1 : ℕ) : ℤ) := by
    rw [addDeg_e1, Finsupp.neg_apply, boxL, wt2_e1]
  have e2 : addDeg (-boxL b) TBasis.e2 = (((boxAL b).2 + 1 : ℕ) : ℤ) := by
    rw [addDeg_e2, Finsupp.neg_apply, boxL, wt2_e2]
    push_cast
    ring
  rw [e1, e2, boxHook_macHook_L, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, ← mul_inv]
  have hx : macQ ^ (boxAL b).1 * macT ^ ((boxAL b).2 + 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)
  rw [mul_sub, mul_one, neg_mul, inv_mul_cancel₀ hx]
  ring

/-- For any function `F` on weights, the product of its values on the normal
weights of `A` splits into the degree-shifted upper weights on `A` and the
degree-shifted negatives of the lower weights on its complement. -/
theorem prod_map_normalWts {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam))
    (F : (TBasis →₀ ℤ) → QQt) :
    ((normalWts A).map F).prod =
      (∏ b ∈ A, F (addDeg (boxU b))) * ∏ b ∈ Aᶜ, F (addDeg (-boxL b)) := by
  simp only [normalWts, Multiset.map_add, Multiset.prod_add, Multiset.map_map]
  rfl

/-- Under `KTCLinear` for `A`, `𝒦(TC_T) = C · [D(A)] · 𝒦(V_T)` at `u = q`, `v = 1/t`, with the
signed monomial `C = ∏_{b∉A} (-(q^{a_b} t^{l_b+1})⁻¹)`. Note, proof of Theorem 1.3. -/
theorem kEval_kTC_of_linear {μ ν lam : YoungDiagram} {A : Finset (Box μ ν lam)}
    (hL : KTCLinear μ ν lam A) :
    ∃ C : QQt, IsSignMono C ∧ kEval macQ macT⁻¹ (kTC μ ν lam) =
      C * value (macHook macQ macT) (diagOf A) * kEval macQ macT⁻¹ (kTS μ ν lam) := by
  have hq : macQ ≠ 0 := macQ_ne_zero
  have ht : macT⁻¹ ≠ 0 := inv_ne_zero macT_ne_zero
  have hL0 : kTC μ ν lam = altSumM (normalWts A) (kTS μ ν lam) := hL
  refine ⟨∏ b ∈ Aᶜ, -(macQ ^ (boxAL b).1 * macT ^ ((boxAL b).2 + 1))⁻¹,
    isSignMono_prod _ _ fun b _ => isSignMono_neg_inv _ _, ?_⟩
  rw [hL0, kEval_altSumM _ _ hq ht _ _ (kTS_finite _ _ _), prod_map_normalWts,
    value_diagOf_eq]
  simp only [factor_boxU, factor_boxL, Finset.prod_mul_distrib]
  ring

/-! ## Regularity at `q = t = 0` -/

/-- `Polynomial.eval 0 ∘ aeval g` is the constant coefficient when every `g k` vanishes at `0`. -/
theorem eval_zero_aeval (g : Fin 2 → Polynomial ℚ) (hg : ∀ k, (g k).eval 0 = 0)
    (f : MvPolynomial (Fin 2) ℚ) : (aeval g f).eval 0 = constantCoeff f := by
  have h : (Polynomial.evalRingHom 0).comp (aeval g).toRingHom = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro k
      simp [hg k]
  exact RingHom.congr_fun h f

/-- The specialization `q = s z`, `t = z` followed by `z = 0`, applied to
`ε q^m t^n v r = p q^n t^m`: `ε s^m r(0, 0) = s^n p(0, 0)`. -/
theorem specialize_at_zero (ε : ℤ) (c : ℚ) (m n : ℕ) (v r p : MvPolynomial (Fin 2) ℚ)
    (hv : constantCoeff v = 1) (hp : constantCoeff p = c * constantCoeff r)
    (h : (ε : MvPolynomial (Fin 2) ℚ) * X 0 ^ m * X 1 ^ n * v * r = p * X 0 ^ n * X 1 ^ m)
    (s : ℚ) : (ε : ℚ) * s ^ m * constantCoeff r = s ^ n * (c * constantCoeff r) := by
  obtain ⟨g, hg0, hg1⟩ : ∃ g : Fin 2 → Polynomial ℚ,
      g 0 = Polynomial.C s * Polynomial.X ∧ g 1 = Polynomial.X :=
    ⟨![Polynomial.C s * Polynomial.X, Polynomial.X], rfl, rfl⟩
  have hg : ∀ k, (g k).eval 0 = 0 := Fin.forall_fin_two.mpr ⟨by simp [hg0], by simp [hg1]⟩
  have h1 := congrArg (aeval g) h
  simp only [map_mul, map_pow, map_intCast, aeval_X, hg0, hg1, mul_pow] at h1
  have h2 : Polynomial.X ^ (m + n) *
      ((ε : Polynomial ℚ) * Polynomial.C (s ^ m) * aeval g v * aeval g r) =
      Polynomial.X ^ (m + n) * (Polynomial.C (s ^ n) * aeval g p) := by
    rw [Polynomial.C_pow, Polynomial.C_pow, pow_add]
    linear_combination h1
  have h3 := mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) h2
  have h4 := congrArg (Polynomial.eval 0) h3
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_intCast,
    eval_zero_aeval g hg] at h4
  rw [hv, hp] at h4
  linear_combination h4

/-- If `ε q^i t^{-i} v r = p` in `ℚ(q, t)` for polynomials `v`, `r`, `p` with `v(0, 0) = 1`,
`r(0, 0) ≠ 0` and `p(0, 0) = c r(0, 0)`, then `i = 0` and `ε = c`. The proof specializes at
`q = t = z` and at `q = 2 z`, `t = z`, and sets `z = 0`. -/
theorem signMono_regular (ε i : ℤ) (hε : ε = 1 ∨ ε = -1) (c : ℚ)
    (v r p : MvPolynomial (Fin 2) ℚ) (hv : constantCoeff v = 1) (hr : constantCoeff r ≠ 0)
    (hp : constantCoeff p = c * constantCoeff r)
    (h : (ε : QQt) * macQ ^ i * macT ^ (-i) * algebraMap (MvPolynomial (Fin 2) ℚ) QQt v *
      algebraMap (MvPolynomial (Fin 2) ℚ) QQt r = algebraMap (MvPolynomial (Fin 2) ℚ) QQt p) :
    i = 0 ∧ (ε : ℚ) = c := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) QQt) :=
    IsFractionRing.injective _ _
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℕ, (m : ℤ) - n = i :=
    ⟨i.toNat, (-i).toNat, Int.toNat_sub_toNat_neg i⟩
  have hpoly : (ε : MvPolynomial (Fin 2) ℚ) * X 0 ^ m * X 1 ^ n * v * r =
      p * X 0 ^ n * X 1 ^ m := by
    apply hinj
    have e1 : macQ ^ m = macQ ^ i * macQ ^ n := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ macQ_ne_zero]
      congr 1
      omega
    have e2 : macT ^ n = macT ^ (-i) * macT ^ m := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ macT_ne_zero]
      congr 1
      omega
    simp only [map_mul, map_pow, map_intCast]
    change (ε : QQt) * macQ ^ m * macT ^ n * _ * _ = _ * macQ ^ n * macT ^ m
    rw [← h, e1, e2]
    ring
  have h1 := specialize_at_zero ε c m n v r p hv hp hpoly 1
  have h2 := specialize_at_zero ε c m n v r p hv hp hpoly 2
  simp only [one_pow, mul_one, one_mul] at h1
  have hεc : (ε : ℚ) = c := mul_right_cancel₀ hr h1
  refine ⟨?_, hεc⟩
  rw [← hεc] at h2
  have hε0 : (ε : ℚ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h3 : (2 : ℚ) ^ m = 2 ^ n := by
    have h5 : ((ε : ℚ) * constantCoeff r) * 2 ^ m = ((ε : ℚ) * constantCoeff r) * 2 ^ n := by
      linear_combination h2
    exact mul_left_cancel₀ (mul_ne_zero hε0 hr) h5
  have h4 : m = n := by
    have h5 : (2 : ℕ) ^ m = 2 ^ n := by exact_mod_cast h3
    exact Nat.pow_right_injective (le_refl 2) h5
  omega

/-- The Macdonald hooks as polynomials in `q`, `t`. -/
def polyHook : HookState → YoungDiagram → ℕ × ℕ → MvPolynomial (Fin 2) ℚ
  | .U, σ, c => 1 - X 0 ^ (σ.arm c + 1) * X 1 ^ σ.leg c
  | .L, σ, c => 1 - X 0 ^ σ.arm c * X 1 ^ (σ.leg c + 1)

/-- A homomorphism of commutative rings sends the value of a Stanley diagram
to the value of the same diagram with the homomorphism applied to each hook. -/
theorem value_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : HookState → YoungDiagram → ℕ × ℕ → R) {μ ν lam : YoungDiagram}
    (D : StanleyDiagram μ ν lam) : f (value h D) = value (fun s σ c => f (h s σ c)) D := by
  simp only [value, map_mul, map_prod]

/-- `[D]` with Macdonald hooks is the image of a polynomial `v` in `q`, `t` with `v(0, 0) = 1`. -/
theorem value_macHook_eq_algebraMap {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) :
    ∃ v : MvPolynomial (Fin 2) ℚ,
      value (macHook macQ macT) D = algebraMap (MvPolynomial (Fin 2) ℚ) QQt v ∧
        constantCoeff v = 1 := by
  refine ⟨value polyHook D, ?_, ?_⟩
  · rw [value_map_ringHom (algebraMap (MvPolynomial (Fin 2) ℚ) QQt) polyHook D]
    congr 1
    funext s σ c
    cases s <;> simp [polyHook, macHook, macUpper, macLower, macQ, macT]
  · rw [value_map_ringHom constantCoeff polyHook D]
    have h1 : (fun s σ c => constantCoeff (polyHook s σ c)) =
        fun (_ : HookState) (_ : YoungDiagram) (_ : ℕ × ℕ) => (1 : ℚ) := by
      funext s σ c
      cases s <;> simp [polyHook]
    rw [h1]
    simp [value]

end MacAux

open MacAux

/-! ## Item 1: Claim K gives its weak form -/

/-- **Claim K gives its weak form at `T`.** Claim K (`UnionMac`, union note eq. (2.2)) at a
triple with `|λ| = |μ| + |ν|` and `I_T ∈ 𝔏` is the weak form (`ClaimKWeakAt`, report §8, note
input (I7)) with the sign `(-1)^N`, `i = n(μ') + n(ν')` and `j = n(λ) + N`. Here `n(ρ')` is the
sum of the arms of `ρ` (`armSum`) and `n(λ)` the sum of the legs of `λ` (`legSum`), so that
`macMono = q^i t^j` (`UnionCorr.macMono_eq`). -/
theorem claimKWeakAt_of_unionMac (hK : UnionMac) (Q : YoungDiagram → SymFun QQt)
    (hQ : IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram)
    (hs : lam.size = μ.size + ν.size) (hon : OnUnion μ ν lam) : ClaimKWeakAt Q μ ν lam := by
  refine ⟨(-1) ^ lam.size, ((armSum μ + armSum ν : ℕ) : ℤ), ((legSum lam + lam.size : ℕ) : ℤ),
    neg_one_pow_eq_or ℤ lam.size, ?_⟩
  rw [hK Q hQ μ ν lam hs hon, UnionCorr.macMono_eq, zpow_natCast, zpow_natCast]
  push_cast
  ring

/-! ## Item 2: `G_T` is a signed monomial times `[D(A₀)]` -/

/-- `macPair_eq_monomial_value` with `𝒦(V_T) ≠ 0` at `u = q`, `v = 1/t` as a hypothesis. This form
does not use `tangentSpaceKPoly`. -/
theorem macPair_eq_monomial_value_of_kTS (Q : YoungDiagram → SymFun QQt)
    (μ ν lam : YoungDiagram) (A₀ : Finset (Box μ ν lam))
    (hS : kEval macQ macT⁻¹ (kTS μ ν lam) ≠ 0) (hL : KTCLinear μ ν lam A₀)
    (hK : ClaimKWeakAt Q μ ν lam) :
    ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      macPair macQ macT Q μ ν lam =
        (ε : QQt) * macQ ^ i * macT ^ j * value (macHook macQ macT) (diagOf A₀) := by
  obtain ⟨ε, i, j, hε, h⟩ := hK
  obtain ⟨C, hC, hTC⟩ := kEval_kTC_of_linear hL
  rw [hTC] at h
  have h' : macPair macQ macT Q μ ν lam =
      ((ε : QQt) * macQ ^ i * macT ^ j * C) * value (macHook macQ macT) (diagOf A₀) := by
    apply mul_right_cancel₀ hS
    rw [h]
    ring
  obtain ⟨ε', i', j', hε', he⟩ := (isSignMono_mk hε i j).mul hC
  exact ⟨ε', i', j', hε', by rw [h', he]⟩

/-- **`G_T = ε q^i t^j [D(A₀)]`** (note, proof of Theorem 1.3). If `𝒦(TC_T)` is `𝒦(V_T)` times
`∏_{b∈A₀} (1 - e^{U_b + σ}) ∏_{b∉A₀} (1 - e^{-L_b + σ})` (`KTCLinear`) and the weak form of
Claim K holds at `T`, then `G_T` is a sign times a monomial `q^i t^j` times
`∏_{b∈A₀} (1 - q^{a_b+1} t^{l_b}) ∏_{b∉A₀} (1 - q^{a_b} t^{l_b+1})`. The division by `𝒦(V_T)` uses
`tangentSpaceKPoly` (`MacAux.kEval_kTS_ne_zero`). -/
theorem macPair_eq_monomial_value (Q : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (A₀ : Finset (Box μ ν lam)) (hL : KTCLinear μ ν lam A₀) (hK : ClaimKWeakAt Q μ ν lam) :
    ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      macPair macQ macT Q μ ν lam =
        (ε : QQt) * macQ ^ i * macT ^ j * value (macHook macQ macT) (diagOf A₀) :=
  macPair_eq_monomial_value_of_kTS Q μ ν lam A₀ (kEval_kTS_ne_zero μ ν lam) hL hK

/-! ## Item 3: the count from the inversion `(q, t) ↦ (1/q, 1/t)` -/

/-- **The count is automatic** (note, Proposition 1.2 (ii), and report §8 (ii)). Let `Q` be a
Macdonald family (`IsMacdonaldP macQ macT Q`) and `|μ| + |ν| = |λ|`. If
`G_T = ε q^i t^j [D]` for a Stanley diagram `D` with Macdonald hooks, `ε = ±1` and integers `i`,
`j`, then `j = -i` and `wt(D) = 2 i`. The proof compares the images of both sides under the
inversion `ι` (`SymFun.macPair_map_inversion`, `StanleyDiagram.value_macHook_map_inversion`). -/
theorem monomial_value_count {Q : YoungDiagram → SymFun QQt} (hQ : IsMacdonaldP macQ macT Q)
    {μ ν lam : YoungDiagram} (D : StanleyDiagram μ ν lam) (ε i j : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hsize : μ.size + ν.size = lam.size)
    (h : macPair macQ macT Q μ ν lam =
      (ε : QQt) * macQ ^ i * macT ^ j * value (macHook macQ macT) D) :
    j = -i ∧ weight D = 2 * i := by
  obtain ⟨ι, hιq, hιt⟩ := exists_inversion
  have h1 := macPair_map_inversion ι hιq hιt hQ hsize
  have h2 := StanleyDiagram.value_macHook_map_inversion ι hιq hιt hsize D
  set V := value (macHook macQ macT) D
  set K := (macT / macQ) ^ lam.size * macKappa macQ macT μ * macKappa macQ macT ν *
      macKappa macQ macT lam
  have hV : V ≠ 0 := value_macHook_ne_zero D
  have hK : K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero macT_ne_zero
      macQ_ne_zero)) (macKappa_ne_zero μ)) (macKappa_ne_zero ν)) (macKappa_ne_zero lam)
  have hε0 : (ε : QQt) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hι : ι ((ε : QQt) * macQ ^ i * macT ^ j * V) = (ε : QQt) * qtMono (-i) (-j) * ι V := by
    rw [map_mul, map_mul, map_mul, map_intCast, map_zpow₀, map_zpow₀, hιq, hιt, inv_zpow',
      inv_zpow']
    unfold qtMono
    ring
  have hw : (macT / macQ) ^ (-weight D) = qtMono (weight D) (-weight D) := by
    unfold qtMono
    rw [div_zpow, zpow_neg macQ, div_inv_eq_mul, mul_comm]
  rw [h, hι, h2, hw] at h1
  have h3 : ((ε : QQt) * K * V) * (qtMono (-i) (-j) * qtMono (weight D) (-weight D)) =
      ((ε : QQt) * K * V) * qtMono i j := by
    unfold qtMono at h1 ⊢
    linear_combination h1
  have h4 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hε0 hK) hV) h3
  rw [qtMono_mul] at h4
  obtain ⟨h5, h6⟩ := qtMono_inj h4
  constructor <;> omega

/-- **The count for `D(A)`** (report §8 (ii), `|S| = N - 2 i`). Let `Q` be a Macdonald family and
`|μ| + |ν| = |λ|`. If `G_T = ε q^i t^j [D(A)]` with `ε = ±1`, then `j = -i` and
`|A| = |λ| - 2 i`. -/
theorem monomial_value_count_diagOf {Q : YoungDiagram → SymFun QQt}
    (hQ : IsMacdonaldP macQ macT Q) {μ ν lam : YoungDiagram} (A : Finset (Box μ ν lam))
    (ε i j : ℤ) (hε : ε = 1 ∨ ε = -1) (hsize : μ.size + ν.size = lam.size)
    (h : macPair macQ macT Q μ ν lam =
      (ε : QQt) * macQ ^ i * macT ^ j * value (macHook macQ macT) (diagOf A)) :
    j = -i ∧ (A.card : ℤ) = lam.size - 2 * i := by
  obtain ⟨hj, hw⟩ := monomial_value_count hQ (diagOf A) ε i j hε hsize h
  refine ⟨hj, ?_⟩
  have hd := dictWeight μ ν lam A
  have hc : A.card + Aᶜ.card = μ.size + ν.size + lam.size := by
    rw [Finset.card_add_card_compl]
    simp only [Box, Fintype.card_sum, Fintype.card_coe, YoungDiagram.size]
    omega
  omega

/-! ## Item 4: the Macdonald form of Conjecture 8.5 at `T` -/

/-- **From `G_T = ε q^i t^j [D(A₀)]` to `G_T = c^λ_{μν} [D(A₀)]`** (note, Proposition 1.2 (iii),
and report §8 (iii)). Let `Q` be a Macdonald family. Given `MacAtZero` and
`G_T = ε q^i t^j [D(A₀)]` with `ε = ±1` and integers `i`, `j`, the sign `ε' = c^λ_{μν}` is `±1`,
`G_T = ε' [D(A₀)]` and `wt(D(A₀)) = 0`. By `monomial_value_count`, `j = -i`.
The value `[D(A₀)]` is a polynomial with the value `1` at `q = t = 0`, so `MacAtZero` gives a
polynomial identity, and its specializations `q = t = z` and `q = 2 z`, `t = z` at `z = 0` give
`ε = c^λ_{μν}` and `i = 0`. -/
theorem macPair_eq_sign_mul_value_of_monomial (hZ : MacAtZero) (Q : YoungDiagram → SymFun QQt)
    (hQ : IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram) (A₀ : Finset (Box μ ν lam))
    (hm : ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      macPair macQ macT Q μ ν lam =
        (ε : QQt) * macQ ^ i * macT ^ j * value (macHook macQ macT) (diagOf A₀)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ lrCoeff μ ν lam = ε ∧ weight (diagOf A₀) = 0 ∧
      macPair macQ macT Q μ ν lam = (ε : QQt) * value (macHook macQ macT) (diagOf A₀) := by
  obtain ⟨ε, i, j, hε, h⟩ := hm
  have hV := value_macHook_ne_zero (diagOf A₀)
  have hε0 : (ε : QQt) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hne : macPair macQ macT Q μ ν lam ≠ 0 := by
    rw [h]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hε0 (zpow_ne_zero _ macQ_ne_zero))
      (zpow_ne_zero _ macT_ne_zero)) hV
  have hsize : μ.size + ν.size = lam.size := by
    by_contra hs
    exact hne (macPair_eq_zero_of_size_ne hQ hs)
  obtain ⟨hji, hw⟩ := monomial_value_count hQ (diagOf A₀) ε i j hε hsize h
  subst hji
  obtain ⟨p, r, hr, hpr, hp⟩ := hZ Q hQ μ ν lam
  obtain ⟨v, hvV, hv1⟩ := value_macHook_eq_algebraMap (diagOf A₀)
  have key : (ε : QQt) * macQ ^ i * macT ^ (-i) * algebraMap (MvPolynomial (Fin 2) ℚ) QQt v *
      algebraMap (MvPolynomial (Fin 2) ℚ) QQt r = algebraMap (MvPolynomial (Fin 2) ℚ) QQt p := by
    rw [← hpr, h, hvV]
  obtain ⟨hi0, hεc⟩ := signMono_regular ε i hε (lrCoeff μ ν lam) v r p hv1 hr hp key
  subst hi0
  refine ⟨ε, hε, hεc.symm, by simpa using hw, ?_⟩
  rw [h]
  simp

/-- **The Macdonald form of Conjecture 8.5 at `T`, with the sign** (note, Proposition 1.2 (iii)
and Theorem 1.3, and report §8 (iii)). Given `MacAtZero`, `KTCLinear` for `A₀` and the weak form of
Claim K at `T`, there is `ε = ±1` with `c^λ_{μν} = ε`, `G_T = ε [D(A₀)]` and `wt(D(A₀)) = 0`. It is
`macPair_eq_sign_mul_value_of_monomial` applied to `macPair_eq_monomial_value`. -/
theorem macPair_eq_sign_mul_value_of_ktcLinear (hZ : MacAtZero) (Q : YoungDiagram → SymFun QQt)
    (hQ : IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram) (A₀ : Finset (Box μ ν lam))
    (hL : KTCLinear μ ν lam A₀) (hK : ClaimKWeakAt Q μ ν lam) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ lrCoeff μ ν lam = ε ∧ weight (diagOf A₀) = 0 ∧
      macPair macQ macT Q μ ν lam = (ε : QQt) * value (macHook macQ macT) (diagOf A₀) :=
  macPair_eq_sign_mul_value_of_monomial hZ Q hQ μ ν lam A₀
    (macPair_eq_monomial_value Q μ ν lam A₀ hL hK)

/-- **The Macdonald form of Conjecture 8.5 at `T`** (note, Theorem 1.3, and report §8). Given
`MacAtZero`, `c^λ_{μν} = 1`, `KTCLinear` for `A₀` and the weak form of Claim K at `T`:
`G_T = ∏_{b∈A₀} (1 - q^{a_b+1} t^{l_b}) ∏_{b∉A₀} (1 - q^{a_b} t^{l_b+1})` and `wt(D(A₀)) = 0`,
which is `|A₀| = N` (`monomial_value_count_diagOf` with `i = 0`). -/
theorem macPair_eq_value_and_weight_zero_of_ktcLinear (hZ : MacAtZero)
    (Q : YoungDiagram → SymFun QQt) (hQ : IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram)
    (A₀ : Finset (Box μ ν lam))
    (hc1 : lrCoeff μ ν lam = 1) (hL : KTCLinear μ ν lam A₀) (hK : ClaimKWeakAt Q μ ν lam) :
    weight (diagOf A₀) = 0 ∧
      macPair macQ macT Q μ ν lam = value (macHook macQ macT) (diagOf A₀) := by
  obtain ⟨ε, -, hεc, hw, h⟩ := macPair_eq_sign_mul_value_of_ktcLinear hZ Q hQ μ ν lam A₀ hL hK
  have hε1 : ε = 1 := by
    have h1 : (ε : ℚ) = 1 := hεc.symm.trans hc1
    exact_mod_cast h1
  subst hε1
  refine ⟨hw, ?_⟩
  rw [h]
  simp

end

end StanleySmooth

end UnionCorr
