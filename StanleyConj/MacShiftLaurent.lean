import StanleyConj.MacCongruence
import StanleyConj.ShiftedMacExistence
import StanleyConj.MonomialBasis

/-!
# Theorem 3 of congruences.tex: the Laurent shift isomorphism (lemmas)

This file holds the lemmas for Theorem 3 of Mickler's congruences paper: a combination
`Σ_ρ a_ρ J_ρ` of the integral Macdonald functions has coefficients in `ℚ[q^±, t^±]` if and only if
the same combination `Σ_ρ a_ρ J#_ρ` of the integral shifted Macdonald functions has. (K1), (K2) and
Theorem 3 itself are in `MacShiftLaurentMain.lean`, which imports Knop's proof of (K2)
(`KnopIntegrality.lean`, which imports this file through `KnopInterp.lean`).

Model, as in `MacCongruenceDefs.lean`: `Λ` and `Λ*` are both `SymFun QQt`, the variable `k` standing
for `p_k` in `Λ` and for `p°_k = Σ_{i ≥ 0} t^{-k i} (x_i^k - 1)` in `Λ*` (rows from `0`). The
spaces `Λ_{[q±,t±]}` and `Λ*_{[q±,t±]}` consist of the polynomials in these variables with
coefficients in `ℚ[q^±, t^±]`.

`mickler_2606_17822v3_thm_3_laurent_shift_iff`: `Σ_ρ a_ρ J_ρ ∈ Λ_{[q±,t±]}` if and only if
`Σ_ρ a_ρ J#_ρ ∈ Λ*_{[q±,t±]}`.

The two inputs, both stated and proved in `MacShiftLaurentMain.lean`:
* (K1) `bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part`: the top homogeneous part of
  `J#_μ` is `J_μ(Y)`, `Y_i = x_i t^{-i}`.
* (K2) `knop_q_alg_9603028v1_prop_5_3_integrality`: Knop's integrality of the inverse of the
  top-part map.

**Sources.**
* R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*, arXiv:2606.17822v3
  (`congruences/congruences.tex`, tag `congruences-arxiv-v3`), Theorem 3 (`thm:mac-laurent`).
* H. Ben Dali and M. D'Adderio, arXiv:2404.03904v2, Theorem 4.1.
* F. Knop, arXiv:q-alg/9603028v1, §2 (the points `q^λ ρ`), Corollary 5.2(b) and the proof of
  Proposition 5.3.

Proof. In `N = d` variables `Y_0, …, Y_{N-1}` put `φ_N(p°_k) = p_k(Y) - Σ_{i<N} t^{-k i}`, so that
`φ_N(F)(q^{μ_i} t^{-i})_{i<N} = F(q^μ)` for `ℓ(μ) ≤ N` (`eval_knopPoint`). Here `φ_N` is the
substitution `constShift (rhoPowerSum N)` followed by `toPoly N`.
* If `F` has degree at most `d`, Laurent top part, and vanishes at every `q^μ` with `|μ| < d`, then
  `φ_d(F)` is the polynomial of (K2), so it has Laurent coefficients, and then so does `F`
  (`isLaurentSF_of_top`). The passage back uses the fundamental theorem of symmetric polynomials
  over `ℚ[q^±, t^±]` (`isLaurentSF_of_toPoly`) and the inverse substitution.
* Forward direction: split `Σ_ρ a_ρ J_ρ` by degree. The degree-`d` part of `Σ_ρ a_ρ J#_ρ` has top
  part `Σ_{|ρ|=d} a_ρ J_ρ` by (K1) and vanishes at `q^μ` for `|μ| < d`.
* Converse: induction on the largest `|ρ|`. The top part of `Σ_ρ a_ρ J#_ρ` is
  `Σ_{|ρ| = D} a_ρ J_ρ` by (K1). Subtract its image under the forward direction.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

/-! ## Polynomials with coefficients in `ℚ[q^±, t^±]` -/

/-- The polynomials over `ℚ(q,t)` whose coefficients lie in `ℚ[q^±, t^±]`. -/
def laurentPoly (σ : Type*) : Subring (MvPolynomial σ QQt) where
  carrier := {P | ∀ m, coeff m P ∈ laurentQt}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact sum_mem fun x _ => mul_mem (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [coeff_add]
    exact add_mem (hP m) (hQ m)
  zero_mem' m := by
    rw [coeff_zero]
    exact zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact neg_mem (hP m)

/-- A polynomial lies in `laurentPoly σ` if and only if each of its coefficients lies in
`ℚ[q^±, t^±]`. -/
theorem mem_laurentPoly {σ : Type*} {P : MvPolynomial σ QQt} :
    P ∈ laurentPoly σ ↔ ∀ m, coeff m P ∈ laurentQt := Iff.rfl

/-- A symmetric function lies in `Λ_{[q±,t±]}` if and only if, as a polynomial in the power sums
`p_k`, it lies in `laurentPoly ℕ+`. -/
theorem isLaurentSF_iff {f : SymFun QQt} : IsLaurentSF f ↔ f ∈ laurentPoly ℕ+ := Iff.rfl

/-- The constant polynomial `a` has coefficients in `ℚ[q^±, t^±]` when `a ∈ ℚ[q^±, t^±]`. -/
theorem C_mem_laurentPoly {σ : Type*} {a : QQt} (ha : a ∈ laurentQt) :
    (C a : MvPolynomial σ QQt) ∈ laurentPoly σ := by
  classical
  intro m
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem _

/-- Each variable `X_i` has coefficients in `ℚ[q^±, t^±]`. -/
theorem X_mem_laurentPoly {σ : Type*} (i : σ) : (X i : MvPolynomial σ QQt) ∈ laurentPoly σ := by
  classical
  intro m
  rw [coeff_X']
  split_ifs
  · exact one_mem _
  · exact zero_mem _

/-- If `a ∈ ℚ[q^±, t^±]` and `P` has coefficients in `ℚ[q^±, t^±]`, so does `a P`. -/
theorem smul_mem_laurentPoly {σ : Type*} {a : QQt} (ha : a ∈ laurentQt) {P : MvPolynomial σ QQt}
    (hP : P ∈ laurentPoly σ) : a • P ∈ laurentPoly σ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C_mem_laurentPoly ha) hP

/-- Substituting polynomials with coefficients in `ℚ[q^±, t^±]` for the variables of a polynomial
with coefficients in `ℚ[q^±, t^±]` gives a polynomial with coefficients in `ℚ[q^±, t^±]`. -/
theorem aeval_mem_laurentPoly {σ τ : Type*} {f : σ → MvPolynomial τ QQt}
    (hf : ∀ i, f i ∈ laurentPoly τ) {P : MvPolynomial σ QQt} (hP : P ∈ laurentPoly σ) :
    aeval f P ∈ laurentPoly τ := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun d _ => mul_mem ?_ (prod_mem fun i _ => pow_mem (hf i) _)
  rw [MvPolynomial.algebraMap_eq]
  exact C_mem_laurentPoly (hP d)

theorem psum_mem_laurentPoly (N k : ℕ) : psum (Fin N) QQt k ∈ laurentPoly (Fin N) :=
  sum_mem fun i _ => pow_mem (X_mem_laurentPoly i) k

/-- `toPoly N` sends Laurent symmetric functions to polynomials with Laurent coefficients. -/
theorem toPoly_mem_laurentPoly (N : ℕ) {f : SymFun QQt} (hf : IsLaurentSF f) :
    toPoly N f ∈ laurentPoly (Fin N) :=
  aeval_mem_laurentPoly (f := fun k : ℕ+ => psum (Fin N) QQt (k : ℕ))
    (fun k => psum_mem_laurentPoly N k) hf

/-- With `p_k` of weight `k`, the weight of `ρ` is `|ρ|`. -/
theorem weight_eq_size (ρ : PowType) : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = ρ.size := by
  rw [Finsupp.weight_apply, PowType.size]
  exact Finsupp.sum_congr fun k _ => by rw [smul_eq_mul, mul_comm]

/-- A homogeneous component of a Laurent symmetric function is Laurent. -/
theorem isLaurentSF_weightedHomogeneousComponent {f : SymFun QQt} (hf : IsLaurentSF f) (n : ℕ) :
    IsLaurentSF (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) n f) := by
  classical
  intro ρ
  rw [coeff_weightedHomogeneousComponent]
  split_ifs
  · exact hf ρ
  · exact zero_mem _

/-- If `f` has degree at most `e < n`, its homogeneous component of degree `n` is `0`. -/
theorem weightedHomogeneousComponent_eq_zero_of_degLE {f : SymFun QQt} {e n : ℕ} (hf : DegLE f e)
    (hen : e < n) : weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) n f = 0 := by
  classical
  ext ρ
  rw [coeff_weightedHomogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hne
    have := hf ρ hne
    rw [weight_eq_size] at h
    omega
  · rfl

/-! ## The substitution `p°_k ↦ p_k - c_k` -/

/-- The span of the monomials `p_ρ` with `|ρ| < d`. -/
def ltSub (d : ℕ) : Submodule QQt (SymFun QQt) := restrictSupport QQt {ρ : PowType | ρ.size < d}

theorem mem_ltSub {f : SymFun QQt} {d : ℕ} :
    f ∈ ltSub d ↔ ∀ ρ : PowType, coeff ρ f ≠ 0 → ρ.size < d := by
  rw [ltSub, mem_restrictSupport_iff]
  constructor
  · intro h ρ hρ
    exact h (mem_support_iff.mpr hρ)
  · intro h ρ hρ
    exact h ρ (mem_support_iff.mp hρ)

theorem ltSub_mono {d e : ℕ} (hde : d ≤ e) {f : SymFun QQt} (hf : f ∈ ltSub d) : f ∈ ltSub e :=
  mem_ltSub.mpr fun ρ hρ => lt_of_lt_of_le (mem_ltSub.mp hf ρ hρ) hde

theorem degLE_of_mem_ltSub {f : SymFun QQt} {d : ℕ} (hf : f ∈ ltSub d) : DegLE f d :=
  fun ρ hρ => (mem_ltSub.mp hf ρ hρ).le

theorem degLE_add {f g : SymFun QQt} {d : ℕ} (hf : DegLE f d) (hg : DegLE g d) :
    DegLE (f + g) d := by
  rw [ShiftedInterp.degLE_iff_mem] at hf hg ⊢
  exact Submodule.add_mem _ hf hg

theorem mul_mem_ltSub {f g : SymFun QQt} {a b : ℕ} (hf : f ∈ ltSub a) (hg : DegLE g b) :
    f * g ∈ ltSub (a + b) := by
  classical
  rw [mem_ltSub] at hf ⊢
  intro ρ hρ
  rw [coeff_mul] at hρ
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hρ
  rw [Finset.mem_antidiagonal] at hx
  rw [← hx, ShiftedInterp.powType_size_add]
  have h1 := hf _ (left_ne_zero_of_mul hne)
  have h2 := hg _ (right_ne_zero_of_mul hne)
  omega

theorem mul_mem_ltSub' {f g : SymFun QQt} {a b : ℕ} (hf : DegLE f a) (hg : g ∈ ltSub b) :
    f * g ∈ ltSub (a + b) := by
  rw [mul_comm, add_comm]
  exact mul_mem_ltSub hg hf

theorem degLE_monomial (ρ : PowType) (c : QQt) : DegLE (monomial ρ c) ρ.size := by
  classical
  intro σ hσ
  rw [coeff_monomial] at hσ
  split_ifs at hσ with h
  · rw [h]
  · exact absurd rfl hσ

/-- The substitution `p°_k ↦ p_k - c_k`. -/
def constShift (c : ℕ+ → QQt) : SymFun QQt →ₐ[QQt] SymFun QQt := aeval fun k => X k - C (c k)

theorem constShift_mul_sub (c : ℕ+ → QQt) {u v : SymFun QQt} {m n : ℕ} (hu : DegLE u m)
    (hu' : constShift c u - u ∈ ltSub m) (hv : DegLE v n) (hv' : constShift c v - v ∈ ltSub n) :
    constShift c (u * v) - u * v ∈ ltSub (m + n) := by
  have hTv : DegLE (constShift c v) n := by
    have e : constShift c v = v + (constShift c v - v) := by ring
    rw [e]
    exact degLE_add hv (degLE_of_mem_ltSub hv')
  have e : constShift c (u * v) - u * v =
      (constShift c u - u) * constShift c v + u * (constShift c v - v) := by
    rw [map_mul]
    ring
  rw [e]
  exact add_mem (mul_mem_ltSub hu' hTv) (mul_mem_ltSub' hu hv')

theorem constShift_X_sub (c : ℕ+ → QQt) (k : ℕ+) : constShift c (X k) - X k ∈ ltSub k := by
  classical
  rw [constShift, aeval_X, sub_sub_cancel_left, mem_ltSub]
  intro ρ hρ
  rw [coeff_neg, coeff_C] at hρ
  split_ifs at hρ with h
  · rw [← h]
    simp [PowType.size]
  · exact absurd neg_zero hρ

theorem constShift_X_pow_sub (c : ℕ+ → QQt) (k : ℕ+) (b : ℕ) :
    constShift c (X k ^ b) - X k ^ b ∈ ltSub ((k : ℕ) * b) := by
  induction b with
  | zero =>
    rw [pow_zero, map_one, sub_self]
    exact zero_mem _
  | succ b ih =>
    rw [pow_succ, mul_add, mul_one]
    exact constShift_mul_sub c (ShiftedInterp.degLE_pow (ShiftedInterp.degLE_X k) b) ih
      (ShiftedInterp.degLE_X k) (constShift_X_sub c k)

theorem constShift_monomial_sub (c : ℕ+ → QQt) (ρ : PowType) :
    constShift c (monomial ρ 1) - monomial ρ 1 ∈ ltSub ρ.size := by
  induction ρ using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact zero_mem _
  | single_add a b f _ _ ih =>
    have e : (monomial (Finsupp.single a b + f) (1 : QQt)) = X a ^ b * monomial f 1 := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    rw [e, ShiftedInterp.powType_size_add, ShiftedInterp.powType_size_single]
    refine constShift_mul_sub c ?_ (constShift_X_pow_sub c a b) (degLE_monomial f 1) ih
    exact ShiftedInterp.degLE_pow (ShiftedInterp.degLE_X a) b

/-- For `G` of degree at most `d`, `G` and its substitution `p°_k ↦ p_k - c_k` differ by terms of
degree less than `d`. -/
theorem constShift_sub_mem_ltSub (c : ℕ+ → QQt) {G : SymFun QQt} {d : ℕ} (hG : DegLE G d) :
    constShift c G - G ∈ ltSub d := by
  have hG' : G = ∑ ρ ∈ G.support, coeff ρ G • monomial ρ (1 : QQt) := by
    conv_lhs => rw [G.as_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hG', map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun ρ hρ => ?_
  rw [map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (ltSub_mono (hG ρ (mem_support_iff.mp hρ))
    (constShift_monomial_sub c ρ))

/-- If `G` has degree at most `d`, so does its image under the substitution
`p°_k ↦ p_k - c_k`. -/
theorem degLE_constShift (c : ℕ+ → QQt) {G : SymFun QQt} {d : ℕ} (hG : DegLE G d) :
    DegLE (constShift c G) d := by
  have e : constShift c G = G + (constShift c G - G) := by ring
  rw [e]
  exact degLE_add hG (degLE_of_mem_ltSub (constShift_sub_mem_ltSub c hG))

/-- For `G` of degree at most `d`, the substitution `p°_k ↦ p_k - c_k` does not change the
homogeneous component of degree `d`. -/
theorem weightedHomogeneousComponent_constShift (c : ℕ+ → QQt) {G : SymFun QQt} {d : ℕ}
    (hG : DegLE G d) :
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d (constShift c G) =
      weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) d G := by
  classical
  ext ρ
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  split_ifs with h
  · rw [weight_eq_size] at h
    by_contra hne
    have := mem_ltSub.mp (constShift_sub_mem_ltSub c hG) ρ
      (by rw [coeff_sub]; exact sub_ne_zero.mpr hne)
    omega
  · rfl

/-- The substitution `p_k ↦ p_k + c_k` inverts `p°_k ↦ p_k - c_k`. -/
theorem constShift_neg_constShift (c : ℕ+ → QQt) (G : SymFun QQt) :
    constShift (fun k => -c k) (constShift c G) = G := by
  rw [constShift, constShift, ShiftedInterp.aeval_aeval_poly]
  conv_rhs => rw [← aeval_X_left_apply G]
  refine congrArg (fun f => aeval f G) (funext fun k => ?_)
  simp only [map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, C_neg]
  ring

/-- If every `c_k` lies in `ℚ[q^±, t^±]` and `G ∈ Λ_{[q±,t±]}`, then the image of `G` under the
substitution `p°_k ↦ p_k - c_k` lies in `Λ_{[q±,t±]}`. -/
theorem constShift_mem_laurentPoly {c : ℕ+ → QQt} (hc : ∀ k, c k ∈ laurentQt) {G : SymFun QQt}
    (hG : IsLaurentSF G) : IsLaurentSF (constShift c G) :=
  aeval_mem_laurentPoly (fun k => sub_mem (X_mem_laurentPoly k) (C_mem_laurentPoly (hc k))) hG

/-! ## Evaluation at Knop's points -/

/-- `Σ_{i<N} t^{-k i}`, the value of `p_k` at `(1, t^{-1}, …, t^{1-N})`. -/
def rhoPowerSum (N : ℕ) (k : ℕ+) : QQt := ∑ i ∈ Finset.range N, macT ^ (-((k : ℕ) * i : ℤ))

/-- `Σ_{i<N} t^{-k i}` lies in `ℚ[q^±, t^±]`. -/
theorem rhoPowerSum_mem (N : ℕ) (k : ℕ+) : rhoPowerSum N k ∈ laurentQt :=
  sum_mem fun _ _ => macT_zpow_mem _

/-- Knop's point `q^μ ρ = (q^{μ_i} t^{-i})_{i<N}` (rows from `0`), where
`ρ = (1, t^{-1}, …, t^{1-N})` (Knop, arXiv:q-alg/9603028v1, §2). -/
def knopPoint (N : ℕ) (μ : YoungDiagram) : Fin N → QQt :=
  fun i => macQ ^ μ.rowLen i * macT ^ (-((i : ℕ) : ℤ))

/-- For `ℓ(μ) ≤ N`, `φ_N(F)(q^μ ρ) = F(q^μ)`, where `φ_N` sends `p°_k` to
`p_k(Y_0, …, Y_{N-1}) - Σ_{i<N} t^{-k i}`. -/
theorem eval_knopPoint {N : ℕ} {μ : YoungDiagram} (hμ : μ.length ≤ N) (F : SymFun QQt) :
    eval (knopPoint N μ) (toPoly N (constShift (rhoPowerSum N) F)) = shiftedEval μ F := by
  have hhom : shiftedEval μ =
      (aeval (knopPoint N μ)).comp ((toPoly N).comp (constShift (rhoPowerSum N))) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, shiftedEval, aeval_X, constShift, toPoly, map_sub, aeval_C,
      MvPolynomial.algebraMap_eq, psum, map_sum, map_pow, knopPoint]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [shiftedPowerSumAt, sum_range_length_eq μ
      (fun i r => macT ^ (-((k : ℕ) * i : ℤ)) * (macQ ^ ((k : ℕ) * r) - 1)) (fun i => by simp) hμ,
      rhoPowerSum, Fin.sum_univ_eq_sum_range
        (fun i => (macQ ^ μ.rowLen i * macT ^ (-(i : ℤ))) ^ (k : ℕ)) N,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, ← zpow_natCast (macT ^ (-(i : ℤ))), ← zpow_mul,
      show -(i : ℤ) * ((k : ℕ) : ℤ) = -((k : ℕ) * i : ℤ) by ring, mul_comm (μ.rowLen i)]
    ring
  rw [hhom]
  rfl

/-! ## From `N` variables back to the power sums -/

/-- The elementary symmetric function `e_k` has rational coefficients in the power sums. -/
theorem eFun_mem_laurentPoly (k : ℕ) : (eFun k : SymFun QQt) ∈ laurentPoly ℕ+ := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [eFun_zero]
      exact one_mem _
    · rw [eFun_eq hk.ne']
      refine smul_mem_laurentPoly ?_
        (mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a ha => ?_))
      · have h := @Subalgebra.algebraMap_mem ℚ QQt _ _ OreLocalization.instAlgebra laurentQt
          ((k : ℚ)⁻¹)
        rwa [map_inv₀, map_natCast] at h
      · obtain ⟨_, hlt⟩ := Finset.mem_filter.1 ha
        refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih a.1 hlt)) ?_
        unfold pNat
        split_ifs
        · exact X_mem_laurentPoly _
        · exact zero_mem _

/-- Base change of the elementary symmetric polynomials. -/
theorem map_aeval_esymm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    (g : MvPolynomial (Fin N) R) :
    map φ (aeval (fun i : Fin N => esymm (Fin N) R ((i : ℕ) + 1)) g) =
      aeval (fun i : Fin N => esymm (Fin N) S ((i : ℕ) + 1)) (map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, map_mul, map_X, aeval_X, aeval_X, map_esymm]

/-- Let `h` have degree at most `N`. If `h(x_0, …, x_{N-1})` has coefficients in `ℚ[q^±, t^±]`,
so does `h` in the power sums. The proof uses the fundamental theorem of symmetric polynomials
over `ℚ[q^±, t^±]`. -/
theorem isLaurentSF_of_toPoly {N : ℕ} {h : SymFun QQt} (hh : DegLE h N)
    (hP : toPoly N h ∈ laurentPoly (Fin N)) : IsLaurentSF h := by
  classical
  obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).1 (ShiftedInterp.mem_range_eAlgHom_of_degLE le_rfl hh)
  have hval : toPoly N (eAlgHom N g) =
      (esymmAlgHom (Fin N) QQt N g : MvPolynomial (Fin N) QQt) := by
    have h := congrArg (fun φ => φ g) (toPoly_comp_eAlgHom (F := QQt) N)
    simpa using h
  set P := toPoly N (eAlgHom N g) with hPdef
  let φ : laurentQt →+* QQt := SubsemiringClass.subtype laurentQt
  have hφ : Function.Injective φ := Subtype.val_injective
  let PA : MvPolynomial (Fin N) laurentQt := ∑ m ∈ P.support, monomial m ⟨coeff m P, hP m⟩
  have hPA : map φ PA = P := by
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_monomial]
    rfl
  have hPsym : P.IsSymmetric := ShiftedInterp.isSymmetric_toPoly N _
  have hPAsym : PA.IsSymmetric := by
    intro e
    apply map_injective φ hφ
    rw [map_rename, hPA]
    exact hPsym e
  obtain ⟨gA, hgA⟩ := esymmAlgHom_surjective (σ := Fin N) (R := laurentQt) (n := N) (by simp)
    ⟨PA, hPAsym⟩
  have hgA' : aeval (fun i : Fin N => esymm (Fin N) laurentQt ((i : ℕ) + 1)) gA = PA := by
    have := congrArg Subtype.val hgA
    rwa [esymmAlgHom_apply] at this
  have hmap : esymmAlgHom (Fin N) QQt N (map φ gA) = esymmAlgHom (Fin N) QQt N g := by
    apply Subtype.ext
    rw [esymmAlgHom_apply, ← hval, ← hPA, ← hgA', map_aeval_esymm]
  have hg : g = map φ gA :=
    (esymmAlgHom_injective (σ := Fin N) (R := QQt) (n := N) (by simp) hmap).symm
  rw [hg]
  refine aeval_mem_laurentPoly (fun i => eFun_mem_laurentPoly _) ?_
  intro m
  rw [coeff_map]
  exact (coeff m gA).2

end MacCongruence
