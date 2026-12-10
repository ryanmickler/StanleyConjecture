import StanleyConj.MacShiftLaurentMain
import StanleyConj.MWFormula

/-!
# Proposition 6 of congruences.tex and `J_λ ∈ Λ_{[q±,t±]}` by duality

This file proves Proposition 6 of Mickler's congruences paper (`prop:mac-skew-laurent`, numbering of
arXiv:2606.17822v3) and `J_λ ∈ Λ_{[q±,t±]}`, with Macdonald's norm formula as a hypothesis. The
method is Okounkov's duality `ϖ`, which relates the shifted Macdonald functions for `(q,t)` to those
for `(1/t,1/q)`, and a dual lattice `Λ_L^∨` of `Λ_{[q±,t±]}` (defined below). The route is the one
of `lean/stanley/external_results_plan.md` §6, whose Steps 1–8 label the sections below. The paper
follows the same route: Steps 1 and 2 are its Lemma 9 (`lem:mac-duality`), Step 3 its equation (13)
(`eq:hook-swap`), Step 6 its Lemma 8 (`lem:mac-dual-lattice`), and Steps 5 and 8 its proof of
Proposition 6. The paper cites Step 7 (`macJ_isLaurent`) to Knop (Crelle), Theorems 6.1 and 6.2,
instead. Rows and columns of a partition are numbered from `0`, and `κ'` is the conjugate partition
(`YoungDiagram.transpose`).

The file proves Steps 1–8 with the norm formula as a hypothesis
`hN : macdonald1995_vi_eq_6_19_norm_formula` (`macJ_isLaurent_of_normFormula`,
`mickler_2606_17822v3_lem_8_skew_sum_dual_laurent`, `varpi_skewSum`). The norm formula is proved in
`MacNormFormula.lean`, which uses `varpi_macJ` from this file. The final results `macJ_isLaurent`,
`mickler_2606_17822v3_prop_6_skew_laurent` and
`mickler_2606_17822v2_prop_7_skew_laurent_of_subset` are in `MacSkewDualityMain.lean`. (K1) and (K2)
enter through Theorem 3 `mickler_2606_17822v3_thm_3_laurent_shift_iff` (`MacShiftLaurentMain.lean`),
and both are proved.

**Sources.**
* R. Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*, arXiv:2606.17822v3
  (`congruences/congruences.tex`, tag `congruences-arxiv-v3`): Proposition 6, Lemmas 8 and 9,
  equation (13), Theorem 3.
* A. Okounkov, *(Shifted) Macdonald polynomials: q-integral representation and combinatorial
  formula*, Compositio Math. 112 (1998), numbering of arXiv:q-alg/9605013v2: Proposition 6.1,
  Corollary 6.2, Theorem IV, Example 6.3.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (5.1), (6.19),
  (8.3), (8.5), (8.6), (8.7).
* F. Knop, *Integrality of two variable Kostka functions*, J. reine angew. Math. 482 (1997),
  Theorems 6.1 and 6.2 (cited in the paper for `J_λ ∈ Λ_{[q±,t±]}`, not used here).

Notation (external_results_plan.md §2):
* `σ = dualAut`, the automorphism of `ℚ(q,t)` with `q ↦ t⁻¹`, `t ↦ q⁻¹`; an involution with
  `σ(ℚ[q^±, t^±]) = ℚ[q^±, t^±]`.
* `γ_k = (1 - t^{-k}) / (1 - q^k)` (`gammaK`) and `ϖ = varpi`, the `σ`-semilinear ring
  automorphism of `SymFun QQt` with `ϖ(a p_ρ) = σ(a) γ_ρ p_ρ`; it acts on `Λ` and on `Λ*`, is an
  involution and preserves degree.
* `Λ_L = Λ_{[q±,t±]}` and `Λ*_L = Λ*_{[q±,t±]}` (`IsLaurentSF`): the symmetric functions, and the
  shifted symmetric functions, whose coefficients in the `p_ρ`, resp. the `p°_ρ`, lie in
  `ℚ[q^±, t^±]`.
* `Λ_L^∨` (`IsDualLaurentSF`): `[p_ρ] f · w_ρ ∈ ℚ[q^±, t^±]` for every `ρ`, with
  `w_ρ = ⟨p_ρ, p_ρ⟩_{q,t}`.
* `e_τ = q^{-n(τ)-|τ|} t^{-n(τ')-|τ|}` (`dualFactor`), which is `σ(u_τ j_τ) / (u_{τ'} j_{τ'})`.

Steps:
* Step 1 `okounkov_q_alg_9605013v2_prop_6_1_varpi_eval`: `ϖ(F)(q^κ) = σ(F(q^{κ'}))`.
* Step 2 `okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac`: `ϖ(J#_τ) = e_τ J#_{τ'}` (interpolation uniqueness).
* Step 3 `mickler_2606_17822v3_eq_13_hook_swap`, `dualAut_uFactor_mul_macNorm`, `dualFactor_eq_div`,
  `dualFactor_sq_mul_macNorm_div`: the hook identities.
* Step 4 `varpi_macJ`: `ϖ(J_τ) = e_τ J_{τ'}` (Step 2 and (K1)).
* Step 5 `dualAut_shiftedLR`: `σ(d^κ_{μν}) e_κ = e_μ e_ν d^{κ'}_{μ'ν'}`.
* Step 6 `mickler_2606_17822v3_lem_8_skew_sum_dual_laurent`: if `J#_μ ∈ Λ*_L`, then `Ψ^{(m)}_{λ/μ} ∈ Λ_L^∨` (Theorem 3, the
  norm formula, the orthogonality of the `J_τ` and the spanning of the degree-`m` part by the
  `J_τ`, `|τ| = m`; `jBasis`, `eq_sum_macJ_of_isHomogeneous`).
* `varpi_dual_eq`: `ϖ(Λ_L^∨) = Λ_L`.
* Steps 7 and 8 as above; `varpi_skewSum` is the coefficient computation
  `ϖ(Ψ^{(m)}_{λ'/μ'}) = c Ψ^{(m)}_{λ/μ}` with `c` a unit (`skewConst`).

No containment `μ ⊆ λ` and no extra vanishing is used.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

/-! ## The automorphism `σ : q ↦ t⁻¹, t ↦ q⁻¹` of `ℚ(q,t)` -/

/-- `p(t⁻¹, q⁻¹) = 0` implies `p = 0`: it is `p` with the variables exchanged, evaluated at
`(q⁻¹, t⁻¹)`. -/
theorem ev_dual_injective : Function.Injective (QQt.ev ![macT⁻¹, macQ⁻¹]) := by
  have h : QQt.ev ![macT⁻¹, macQ⁻¹] =
      (QQt.ev ![macQ⁻¹, macT⁻¹]).comp (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [QQt.ev]
    · intro i
      fin_cases i <;> simp [QQt.ev]
  rw [h]
  exact QQt.ev_inv_injective.comp (rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective)

/-- The ring automorphism `σ` of `ℚ(q,t)` with `σ(q) = t⁻¹` and `σ(t) = q⁻¹`. -/
def dualAut : QQt →+* QQt := IsFractionRing.lift ev_dual_injective

/-- `σ(q) = t⁻¹`. -/
theorem dualAut_macQ : dualAut macQ = macT⁻¹ := by
  show IsFractionRing.lift _ (algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 0)) = _
  rw [IsFractionRing.lift_algebraMap]
  simp [QQt.ev]

/-- `σ(t) = q⁻¹`. -/
theorem dualAut_macT : dualAut macT = macQ⁻¹ := by
  show IsFractionRing.lift _ (algebraMap (MvPolynomial (Fin 2) ℚ) QQt (X 1)) = _
  rw [IsFractionRing.lift_algebraMap]
  simp [QQt.ev]

theorem dualAut_comp_dualAut : dualAut.comp dualAut = RingHom.id QQt := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 2) ℚ))
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← RingHom.comp_apply (algebraMap _ QQt) C,
      eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ) QQt).comp C) r, map_ratCast, map_ratCast]
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply]
    fin_cases i
    · show dualAut (dualAut macQ) = macQ
      rw [dualAut_macQ, map_inv₀, dualAut_macT, inv_inv]
    · show dualAut (dualAut macT) = macT
      rw [dualAut_macT, map_inv₀, dualAut_macQ, inv_inv]

/-- `σ` is an involution. -/
theorem dualAut_dualAut (x : QQt) : dualAut (dualAut x) = x := by
  rw [← RingHom.comp_apply, dualAut_comp_dualAut, RingHom.id_apply]

theorem ratCast_mem' (r : ℚ) : (r : QQt) ∈ laurentQt := by
  rw [← eq_ratCast (@algebraMap ℚ QQt _ _ OreLocalization.instAlgebra) r]
  exact @Subalgebra.algebraMap_mem ℚ QQt _ _ OreLocalization.instAlgebra laurentQt r

/-- `σ` maps `ℚ[q^±, t^±]` into itself. -/
theorem dualAut_mem {x : QQt} (hx : x ∈ laurentQt) : dualAut x ∈ laurentQt := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · rw [dualAut_macQ]; exact macT_inv_mem
    · rw [map_inv₀, dualAut_macQ, inv_inv]; exact macT_mem
    · rw [dualAut_macT]; exact macQ_inv_mem
    · rw [map_inv₀, dualAut_macT, inv_inv]; exact macQ_mem
  | algebraMap r =>
    rw [eq_ratCast (@algebraMap ℚ QQt _ _ OreLocalization.instAlgebra) r, map_ratCast]
    exact ratCast_mem' r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem dualAut_mem_iff {x : QQt} : dualAut x ∈ laurentQt ↔ x ∈ laurentQt :=
  ⟨fun h => by rw [← dualAut_dualAut x]; exact dualAut_mem h, dualAut_mem⟩

theorem dualAut_zpow_macQ (n : ℤ) : dualAut (macQ ^ n) = macT ^ (-n) := by
  rw [map_zpow₀, dualAut_macQ, inv_zpow']

theorem dualAut_zpow_macT (n : ℤ) : dualAut (macT ^ n) = macQ ^ (-n) := by
  rw [map_zpow₀, dualAut_macT, inv_zpow']

/-! ## Rescaling the power sums -/

/-- The algebra map `p_k ↦ s_k p_k`. -/
def scaleHom (s : ℕ+ → QQt) : SymFun QQt →ₐ[QQt] SymFun QQt := aeval fun k => C (s k) * X k

theorem scaleHom_monomial (s : ℕ+ → QQt) (ρ : PowType) (a : QQt) :
    scaleHom s (monomial ρ a) = monomial ρ (a * ρ.prod fun k e => s k ^ e) := by
  rw [scaleHom, aeval_monomial, algebraMap_eq, monomial_eq, map_mul, map_finsuppProd]
  simp only [mul_pow, ← C_pow]
  rw [Finsupp.prod_mul]
  ring

theorem coeff_scaleHom (s : ℕ+ → QQt) (f : SymFun QQt) (ρ : PowType) :
    coeff ρ (scaleHom s f) = (ρ.prod fun k e => s k ^ e) * coeff ρ f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial σ a =>
    rw [scaleHom_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · rw [mul_zero]
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]

/-! ## The map `ϖ` -/

/-- `γ_k = (1 - t^{-k}) / (1 - q^k)`. -/
def gammaK (k : ℕ+) : QQt := (1 - macT⁻¹ ^ (k : ℕ)) / (1 - macQ ^ (k : ℕ))

/-- `t^k ≠ 1` in `ℚ(q,t)` for every integer `k ≥ 1`. -/
theorem macT_pow_ne_one' (k : ℕ+) : (macT ^ (k : ℕ) : QQt) ≠ 1 := by
  intro h
  apply one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := k) (Or.inr k.ne_zero)
  rw [pow_zero, one_mul, h, sub_self]

theorem macQ_pow_ne_one' (k : ℕ+) : (macQ ^ (k : ℕ) : QQt) ≠ 1 := by
  intro h
  apply one_sub_macQ_pow_mul_macT_pow_ne_zero (i := k) (j := 0) (Or.inl k.ne_zero)
  rw [pow_zero, mul_one, h, sub_self]

/-- `1 - t^{-k} ≠ 0` in `ℚ(q,t)` for every integer `k ≥ 1`. -/
theorem one_sub_macT_inv_pow_ne_zero' (k : ℕ+) : (1 - macT⁻¹ ^ (k : ℕ) : QQt) ≠ 0 := by
  intro h
  apply macT_pow_ne_one' k
  rw [← inv_eq_one, ← inv_pow]
  linear_combination -h

/-- `1 - q^k ≠ 0` in `ℚ(q,t)` for every integer `k ≥ 1`. -/
theorem one_sub_macQ_pow_ne_zero' (k : ℕ+) : (1 - macQ ^ (k : ℕ) : QQt) ≠ 0 := by
  have h := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := k) (j := 0) (Or.inl k.ne_zero)
  rwa [pow_zero, mul_one] at h

theorem one_sub_macQ_inv_pow_ne_zero (k : ℕ+) : (1 - macQ⁻¹ ^ (k : ℕ) : QQt) ≠ 0 := by
  intro h
  apply macQ_pow_ne_one' k
  rw [← inv_eq_one, ← inv_pow]
  linear_combination -h

theorem gammaK_ne_zero (k : ℕ+) : gammaK k ≠ 0 :=
  div_ne_zero (one_sub_macT_inv_pow_ne_zero' k) (one_sub_macQ_pow_ne_zero' k)

/-- `σ(γ_k) γ_k = 1` for every `k ≥ 1`, where `γ_k = (1 - t^{-k}) / (1 - q^k)`. -/
theorem dualAut_gammaK_mul (k : ℕ+) : dualAut (gammaK k) * gammaK k = 1 := by
  rw [gammaK, map_div₀, map_sub, map_one, map_pow, map_inv₀, dualAut_macT, inv_inv, map_sub,
    map_one, map_pow, dualAut_macQ, div_mul_div_comm, mul_comm (1 - macQ ^ (k : ℕ)),
    div_self (mul_ne_zero (one_sub_macT_inv_pow_ne_zero' k) (one_sub_macQ_pow_ne_zero' k))]

/-- `ϖ`, the `σ`-semilinear ring automorphism of `SymFun QQt` with `ϖ(a p_ρ) = σ(a) γ_ρ p_ρ`,
`γ_ρ = Π_i γ_{ρ_i}`. The same formula acts on `Λ` and on `Λ*`. -/
def varpi : SymFun QQt →+* SymFun QQt :=
  (scaleHom gammaK).toRingHom.comp (MvPolynomial.map dualAut)

theorem varpi_apply (f : SymFun QQt) : varpi f = scaleHom gammaK (MvPolynomial.map dualAut f) :=
  rfl

theorem varpi_C (c : QQt) : varpi (C c) = C (dualAut c) := by
  rw [varpi_apply, map_C, scaleHom, aeval_C, algebraMap_eq]

/-- `ϖ(p_k) = γ_k p_k`. -/
theorem varpi_X (k : ℕ+) : varpi (X k) = C (gammaK k) * X k := by
  rw [varpi_apply, map_X, scaleHom, aeval_X]

/-- `[p_ρ] ϖ(f) = γ_ρ σ([p_ρ] f)`. -/
theorem coeff_varpi (f : SymFun QQt) (ρ : PowType) :
    coeff ρ (varpi f) = (ρ.prod fun k e => gammaK k ^ e) * dualAut (coeff ρ f) := by
  rw [varpi_apply, coeff_scaleHom, coeff_map]

/-- `ϖ(c f) = σ(c) ϖ(f)`. -/
theorem varpi_smul (c : QQt) (f : SymFun QQt) : varpi (c • f) = dualAut c • varpi f := by
  rw [smul_eq_C_mul, map_mul, varpi_C, ← smul_eq_C_mul]

/-- `ϖ` is an involution. -/
theorem varpi_varpi (f : SymFun QQt) : varpi (varpi f) = f := by
  have h : varpi.comp varpi = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply, varpi_C, varpi_C, dualAut_dualAut, RingHom.id_apply]
    · intro k
      rw [RingHom.comp_apply, varpi_X, map_mul, varpi_C, varpi_X, RingHom.id_apply, ← mul_assoc,
        ← C_mul, dualAut_gammaK_mul, C_1, one_mul]
  rw [← RingHom.comp_apply, h, RingHom.id_apply]

theorem degLE_varpi {f : SymFun QQt} {d : ℕ} (hf : DegLE f d) : DegLE (varpi f) d := by
  intro ρ hρ
  rw [coeff_varpi] at hρ
  refine hf ρ fun h0 => hρ ?_
  rw [h0, map_zero, mul_zero]

/-- `ϖ` commutes with taking the homogeneous component of degree `n`. -/
theorem weightedHomogeneousComponent_varpi (n : ℕ) (f : SymFun QQt) :
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) n (varpi f) =
      varpi (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) n f) := by
  classical
  ext ρ
  rw [coeff_weightedHomogeneousComponent, coeff_varpi, coeff_varpi,
    coeff_weightedHomogeneousComponent]
  split_ifs
  · rfl
  · rw [map_zero, mul_zero]

/-! ## Sums over cells, by rows and by columns -/

/-- The conjugate partition `μ'` has the same size as `μ`: `|μ'| = |μ|`. -/
theorem size_transpose' (μ : YoungDiagram) : μ.transpose.size = μ.size := by
  show ((Equiv.prodComm ℕ ℕ).finsetCongr μ.cells).card = μ.cells.card
  rw [Equiv.finsetCongr_apply, Finset.card_map]

theorem sum_cells_transpose {R : Type*} [AddCommMonoid R] (μ : YoungDiagram) (f : ℕ × ℕ → R) :
    ∑ c ∈ μ.transpose.cells, f c = ∑ c ∈ μ.cells, f c.swap := by
  show ∑ c ∈ (Equiv.prodComm ℕ ℕ).finsetCongr μ.cells, f c = _
  rw [Equiv.finsetCongr_apply, Finset.sum_map]
  rfl

/-- For a function `f` on cells, `Π_{c ∈ μ'} f(c) = Π_{(i,j) ∈ μ} f(j, i)`. -/
theorem prod_cells_transpose {R : Type*} [CommMonoid R] (μ : YoungDiagram) (f : ℕ × ℕ → R) :
    ∏ c ∈ μ.transpose.cells, f c = ∏ c ∈ μ.cells, f c.swap := by
  show ∏ c ∈ (Equiv.prodComm ℕ ℕ).finsetCongr μ.cells, f c = _
  rw [Equiv.finsetCongr_apply, Finset.prod_map]
  rfl

/-- `p°_k(q^κ) = (q^k - 1) Σ_{(i,j) ∈ κ} q^{kj} t^{-ki}`, counting the cells of `κ` by rows. -/
theorem shiftedPowerSumAt_eq_cells (κ : YoungDiagram) (k : ℕ+) :
    shiftedPowerSumAt κ k =
      (macQ ^ (k : ℕ) - 1) * ∑ c ∈ κ.cells, macQ ^ ((k : ℕ) * c.2) * macT⁻¹ ^ ((k : ℕ) * c.1) := by
  rw [shiftedPowerSumAt, sum_cells, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : macT ^ (-((k : ℕ) * i : ℤ)) = macT⁻¹ ^ ((k : ℕ) * i) := by
    rw [zpow_neg, show ((k : ℕ) * i : ℤ) = (((k : ℕ) * i : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, inv_pow]
  rw [e1]
  have hg := geom_sum_mul (macQ ^ (k : ℕ)) (κ.rowLen i)
  simp_rw [← pow_mul] at hg
  rw [← hg, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Okounkov, Proposition 6.1 (6.3).** For every partition `κ` and every `F ∈ Λ*`,
`ϖ(F)(q^κ) = σ(F(q^{κ'}))`, where `κ'` is the conjugate partition (Step 1 of the route; Lemma 9 (1)
of congruences.tex). Okounkov's (6.3) is `[ϖ_O(F)](t^{-κ}) = F(q^{κ'})` for the isomorphism
`ϖ_O` there.
The Lean statement is (6.3) after composing `ϖ_O` with `σ` on the coefficients, as in the proof of
Lemma 9 (1) of congruences.tex, which applies `σ` to both sides. Proof: on the generators `p°_k`,
by the sum over the cells in Okounkov's (6.4) (Macdonald VI §5, Example 1(a)). -/
theorem okounkov_q_alg_9605013v2_prop_6_1_varpi_eval (κ : YoungDiagram) (F : SymFun QQt) :
    shiftedEval κ (varpi F) = dualAut (shiftedEval κ.transpose F) := by
  have h : ((shiftedEval κ : SymFun QQt →ₐ[QQt] QQt) : SymFun QQt →+* QQt).comp varpi =
      dualAut.comp ((shiftedEval κ.transpose : SymFun QQt →ₐ[QQt] QQt) : SymFun QQt →+* QQt) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RingHom.coe_coe, varpi_C, shiftedEval, aeval_C,
        Algebra.algebraMap_self_apply]
    · intro k
      simp only [RingHom.comp_apply, RingHom.coe_coe, varpi_X, map_mul, shiftedEval, aeval_C,
        aeval_X, Algebra.algebraMap_self_apply]
      rw [shiftedPowerSumAt_eq_cells, shiftedPowerSumAt_eq_cells, sum_cells_transpose, map_mul,
        map_sum, map_sub, map_pow, dualAut_macQ, map_one]
      simp only [map_mul, map_pow, map_inv₀, dualAut_macQ, dualAut_macT, inv_inv, Prod.fst_swap,
        Prod.snd_swap]
      rw [gammaK, ← mul_assoc]
      congr 1
      · have hq := one_sub_macQ_pow_ne_zero' k
        field_simp
        ring
      · refine Finset.sum_congr rfl fun c _ => ?_
        ring
  exact congrArg (fun φ : SymFun QQt →+* QQt => φ F) h

/-! ## Step 3: hook identities -/

/-- The leg of `μ` at the cell `(i, j)` equals the arm of the conjugate `μ'` at `(j, i)`, for
every pair `(i, j)`. -/
theorem leg_eq_arm_transpose (μ : YoungDiagram) (c : ℕ × ℕ) :
    μ.leg c = μ.transpose.arm c.swap := by
  have h := YoungDiagram.arm_eq_leg_transpose μ.transpose c.swap
  rw [YoungDiagram.transpose_transpose, Prod.swap_swap] at h
  exact h.symm

/-- `Σ_{c ∈ μ} l_μ(c) = n(μ)`. -/
theorem sum_leg_eq_nPart (μ : YoungDiagram) : ∑ c ∈ μ.cells, μ.leg c = nPart μ := by
  rw [nPart_eq_sum_cells]
  have key : ∀ f : ℕ × ℕ → ℕ, ∑ c ∈ μ.cells, f c =
      ∑ i ∈ Finset.range μ.transpose.length, ∑ j ∈ Finset.range (μ.colLen i), f (j, i) := by
    intro f
    have h := sum_cells_transpose μ.transpose f
    rw [YoungDiagram.transpose_transpose] at h
    rw [h, sum_cells]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [YoungDiagram.rowLen_transpose]
    rfl
  rw [key, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  show μ.colLen i - (μ.colLen i - 1 - j) - 1 = j
  omega

/-- `Σ_{c ∈ μ} a_μ(c) = n(μ')`. -/
theorem sum_arm_eq_nPart_transpose (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, μ.arm c = nPart μ.transpose := by
  rw [YoungDiagram.sum_arm_eq_legSum_transpose, YoungDiagram.legSum, sum_leg_eq_nPart]

/-- **Equation (13) of congruences.tex (arXiv:2606.17822v3).**
`σ(j_τ) = q^{-2n(τ)-|τ|} t^{-2n(τ')-|τ|} j_{τ'}`, where `j_τ = c_τ c'_τ` (`macNorm`). This is the
printed statement (Step 3 of the route). Proof, as in the paper: the cell `s` of `τ` corresponds to
the cell `s'` of `τ'`, with arm and leg exchanged, and `σ` sends each hook factor of `j_τ` at `s` to
a monomial times a hook factor of `j_{τ'}` at `s'`. -/
theorem mickler_2606_17822v3_eq_13_hook_swap (τ : YoungDiagram) :
    dualAut (macNorm macQ macT τ) =
      (macQ ^ (2 * nPart τ + τ.size) * macT ^ (2 * nPart τ.transpose + τ.size))⁻¹ *
        macNorm macQ macT τ.transpose := by
  have key : ∀ c ∈ τ.cells, dualAut (macUpper macQ macT τ c * macLower macQ macT τ c) =
      (macQ ^ (2 * τ.leg c + 1) * macT ^ (2 * τ.arm c + 1))⁻¹ *
        (macUpper macQ macT τ.transpose c.swap * macLower macQ macT τ.transpose c.swap) := by
    intro c _
    simp only [macUpper, macLower, map_mul, map_sub, map_one, map_pow, dualAut_macQ,
      dualAut_macT]
    rw [← YoungDiagram.arm_eq_leg_transpose, ← leg_eq_arm_transpose, inv_pow, inv_pow, inv_pow,
      inv_pow]
    have hq := macQ_ne_zero
    have ht := macT_ne_zero
    field_simp
    ring
  rw [macNorm, map_prod, Finset.prod_congr rfl key, Finset.prod_mul_distrib, macNorm,
    prod_cells_transpose]
  congr 1
  rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_leg_eq_nPart, sum_arm_eq_nPart_transpose, Finset.sum_const,
    smul_eq_mul, mul_one]
  rfl

/-- `e_τ = q^{-n(τ)-|τ|} t^{-n(τ')-|τ|}`; by `dualFactor_eq_div` it is
`σ(u_τ j_τ) / (u_{τ'} j_{τ'})`, the factor of Step 2 of external_results_plan.md §6. -/
def dualFactor (τ : YoungDiagram) : QQt :=
  (macQ ^ (nPart τ + τ.size) * macT ^ (nPart τ.transpose + τ.size))⁻¹

/-- `e_τ = q^{-n(τ)-|τ|} t^{-n(τ')-|τ|}` is nonzero. -/
theorem dualFactor_ne_zero (τ : YoungDiagram) : dualFactor τ ≠ 0 :=
  inv_ne_zero (mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero))

theorem dualFactor_inv_mem (τ : YoungDiagram) : (dualFactor τ)⁻¹ ∈ laurentQt := by
  rw [dualFactor, inv_inv]
  exact mul_mem (macQ_pow_mem _) (macT_pow_mem _)

theorem dualFactor_mem (τ : YoungDiagram) : dualFactor τ ∈ laurentQt := by
  rw [dualFactor, mul_inv, ← inv_pow, ← inv_pow]
  exact mul_mem (macQ_inv_pow_mem _) (macT_inv_pow_mem _)

theorem zpow_neg_two_mul (x : QQt) (n : ℕ) : x ^ (-2 * (n : ℤ)) = (x ^ (2 * n))⁻¹ := by
  rw [show (-2 * (n : ℤ)) = -((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]

/-- `σ(u_τ j_τ) = e_τ u_{τ'} j_{τ'}`. -/
theorem dualAut_uFactor_mul_macNorm (τ : YoungDiagram) :
    dualAut (uFactor τ * macNorm macQ macT τ) =
      dualFactor τ * (uFactor τ.transpose * macNorm macQ macT τ.transpose) := by
  rw [map_mul, mickler_2606_17822v3_eq_13_hook_swap, uFactor, uFactor, YoungDiagram.transpose_transpose,
    size_transpose', zpow_neg_two_mul, zpow_neg_two_mul, map_mul, map_mul, map_pow, map_neg,
    map_one, map_pow, dualAut_macQ, map_inv₀, map_pow, dualAut_macT, dualFactor]
  simp only [inv_pow, inv_inv, pow_add, pow_mul']
  have ha : macQ ^ nPart τ ≠ 0 := pow_ne_zero _ macQ_ne_zero
  have hb : macQ ^ τ.size ≠ 0 := pow_ne_zero _ macQ_ne_zero
  have hc : macT ^ nPart τ.transpose ≠ 0 := pow_ne_zero _ macT_ne_zero
  have hE : macT ^ τ.size ≠ 0 := pow_ne_zero _ macT_ne_zero
  generalize macQ ^ nPart τ = a at ha ⊢
  generalize macQ ^ τ.size = b at hb ⊢
  generalize macT ^ nPart τ.transpose = c at hc ⊢
  generalize macT ^ τ.size = e at hE ⊢
  simp only [mul_inv, ← inv_pow]
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  calc _ = (-1) ^ τ.size * macNorm macQ macT τ.transpose * b⁻¹ * c⁻¹ ^ 3 * e⁻¹ *
        (a * a⁻¹) ^ 2 := by ring
    _ = (-1) ^ τ.size * macNorm macQ macT τ.transpose * b⁻¹ * c⁻¹ ^ 3 * e⁻¹ * (a * a⁻¹) := by
        rw [h1]; ring
    _ = _ := by ring

/-- `e_τ = σ(u_τ j_τ) / (u_{τ'} j_{τ'})`, the definition of external_results_plan.md §6,
Step 2. -/
theorem dualFactor_eq_div (τ : YoungDiagram) :
    dualFactor τ = dualAut (uFactor τ * macNorm macQ macT τ) /
      (uFactor τ.transpose * macNorm macQ macT τ.transpose) := by
  rw [dualAut_uFactor_mul_macNorm, mul_div_assoc, div_self (mul_ne_zero (uFactor_ne_zero _)
    (macNorm_ne_zero _)), mul_one]

/-- `e_{τ'}² q^{2n(τ')+|τ|} t^{2n(τ)+|τ|} = (q t)^{-|τ|}`. -/
theorem dualFactor_transpose_sq (τ : YoungDiagram) :
    dualFactor τ.transpose * dualFactor τ.transpose *
        (macQ ^ (2 * nPart τ.transpose + τ.size) * macT ^ (2 * nPart τ + τ.size)) =
      (macQ ^ τ.size * macT ^ τ.size)⁻¹ := by
  rw [dualFactor, YoungDiagram.transpose_transpose, size_transpose']
  simp only [pow_add, pow_mul']
  have ha : macQ ^ nPart τ.transpose ≠ 0 := pow_ne_zero _ macQ_ne_zero
  have hb : macQ ^ τ.size ≠ 0 := pow_ne_zero _ macQ_ne_zero
  have hc : macT ^ nPart τ ≠ 0 := pow_ne_zero _ macT_ne_zero
  have hE : macT ^ τ.size ≠ 0 := pow_ne_zero _ macT_ne_zero
  generalize macQ ^ nPart τ.transpose = a at ha ⊢
  generalize macQ ^ τ.size = b at hb ⊢
  generalize macT ^ nPart τ = c at hc ⊢
  generalize macT ^ τ.size = e at hE ⊢
  simp only [mul_inv, ← inv_pow]
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have h3 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
  have h4 : e * e⁻¹ = 1 := mul_inv_cancel₀ hE
  calc _ = b⁻¹ * e⁻¹ * (a * a⁻¹) ^ 2 * (c * c⁻¹) ^ 2 * (b * b⁻¹) * (e * e⁻¹) := by ring
    _ = _ := by rw [h1, h2, h3, h4]; ring

/-- **Step 3, second part.** `e_{τ'}² j_τ / σ(j_{τ'}) = (q t)^{-|τ|}`, which depends only on
`|τ|`. -/
theorem dualFactor_sq_mul_macNorm_div (τ : YoungDiagram) :
    dualFactor τ.transpose ^ 2 * macNorm macQ macT τ / dualAut (macNorm macQ macT τ.transpose) =
      (macQ ^ τ.size * macT ^ τ.size)⁻¹ := by
  rw [mickler_2606_17822v3_eq_13_hook_swap, YoungDiagram.transpose_transpose, size_transpose', ←
    dualFactor_transpose_sq τ]
  have hj := macNorm_ne_zero τ
  generalize macQ ^ (2 * nPart τ.transpose + τ.size) * macT ^ (2 * nPart τ + τ.size) = X
  generalize macNorm macQ macT τ = j at hj ⊢
  rw [mul_comm X⁻¹ j, ← div_div, mul_div_cancel_right₀ _ hj, div_inv_eq_mul, sq]

/-! ## Step 2: duality of the shifted functions -/

/-- **Okounkov, Theorem IV (6.8), with Corollary 6.2.** `ϖ(J#_τ) = e_τ J#_{τ'}`, with
`e_τ = dualFactor τ` (Step 2 of the route; Lemma 9 (2), first identity, of congruences.tex).
Okounkov's (6.8) is `ϖ_O(P*_μ(q,t)) = (-t)^{|μ|} b_{μ'}(t,q) P*_{μ'}(1/t,1/q)` for the monic shifted
Macdonald polynomials `P*`. The Lean statement is for the integral normalization `J#` and for `ϖ`,
which is `ϖ_O` followed by `σ` on the coefficients. Proof: `ϖ(J#_τ) - e_τ J#_{τ'}` has degree at most
`|τ|` and vanishes at every `q^κ` with `|κ| ≤ |τ|` by `okounkov_q_alg_9605013v2_prop_6_1_varpi_eval`,
so it is `0`, as in Corollary 6.2. -/
theorem okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    (τ : YoungDiagram) : varpi (Js τ) = dualFactor τ • Js τ.transpose := by
  have hdeg : DegLE (varpi (Js τ) - dualFactor τ • Js τ.transpose) τ.size := by
    rw [ShiftedInterp.degLE_iff_mem]
    refine Submodule.sub_mem _ (ShiftedInterp.degLE_iff_mem.mp (degLE_varpi (hJs.deg τ)))
      (Submodule.smul_mem _ _ (ShiftedInterp.degLE_iff_mem.mp ?_))
    have h := hJs.deg τ.transpose
    rwa [size_transpose'] at h
  refine sub_eq_zero.1 (eq_zero_of_shiftedEval_eq_zero hdeg fun κ hκ => ?_)
  rw [map_sub, map_smul, okounkov_q_alg_9605013v2_prop_6_1_varpi_eval, smul_eq_mul]
  by_cases hκτ : κ = τ.transpose
  · subst hκτ
    rw [YoungDiagram.transpose_transpose, hJs.diag, hJs.diag, dualAut_uFactor_mul_macNorm,
      sub_self]
  · have h1 : shiftedEval κ.transpose (Js τ) = 0 :=
      hJs.vanish τ κ.transpose (fun h => hκτ (by rw [← h, YoungDiagram.transpose_transpose]))
        (by rw [size_transpose']; exact hκ)
    have h2 : shiftedEval κ (Js τ.transpose) = 0 :=
      hJs.vanish τ.transpose κ hκτ (by rw [size_transpose']; exact hκ)
    rw [h1, h2, map_zero, mul_zero, sub_zero]

/-! ## Step 4: Macdonald duality -/

/-- `ϖ(J_τ) = e_τ J_{τ'}` (Step 4 of the route; Lemma 9 (2), second identity, of congruences.tex).
Compare Macdonald VI (5.1) and (8.6) composed with (8.5), and Okounkov, Example 6.3. Proof: take
the degree-`|τ|` components in `okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac` and use (K1)
`bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part`. -/
theorem varpi_macJ {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (τ : YoungDiagram) :
    varpi (macJ macQ macT P τ) = dualFactor τ • macJ macQ macT P τ.transpose := by
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  have h := congrArg (weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) τ.size)
    (okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac hJs τ)
  have htop := bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part hP hJs τ.transpose
  rw [size_transpose'] at htop
  rwa [weightedHomogeneousComponent_varpi, bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part hP hJs τ, map_smul, htop] at h

/-! ## Step 5: the shifted Littlewood–Richardson coefficients -/

/-- Reindexing a sum over a set of partitions closed under conjugation. -/
theorem sum_transpose_eq {M : Type*} [AddCommMonoid M] {S : Finset YoungDiagram}
    (hS : ∀ κ, κ ∈ S ↔ κ.transpose ∈ S) (F : YoungDiagram → M) :
    ∑ κ ∈ S, F κ.transpose = ∑ κ ∈ S, F κ :=
  Finset.sum_nbij' YoungDiagram.transpose YoungDiagram.transpose (fun κ h => (hS κ).1 h)
    (fun κ h => (hS κ).1 h) (fun κ _ => YoungDiagram.transpose_transpose κ)
    (fun κ _ => YoungDiagram.transpose_transpose κ) (fun _ _ => rfl)

/-- **Step 5 of external_results_plan.md §6.** `σ(d^κ_{μν}) e_κ = e_μ e_ν d^{κ'}_{μ'ν'}`. Apply
`ϖ` to `J#_μ J#_ν = Σ_κ d^κ_{μν} J#_κ`, use Step 2 and the linear independence of the `J#`. -/
theorem dualAut_shiftedLR {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν κ : YoungDiagram) :
    dualAut (d μ ν κ) * dualFactor κ =
      dualFactor μ * dualFactor ν * d μ.transpose ν.transpose κ.transpose := by
  classical
  set S := sizeLE (μ.size + ν.size) with hSdef
  have hS : ∀ x, x ∈ S ↔ x.size ≤ μ.size + ν.size := fun _ => mem_sizeLE
  have hS' : ∀ x, x ∈ S ↔ x.size ≤ μ.transpose.size + ν.transpose.size := fun x => by
    rw [size_transpose', size_transpose', hS]
  have hST : ∀ x, x ∈ S ↔ x.transpose ∈ S := fun x => by rw [hS, hS, size_transpose']
  by_cases hκ : κ ∈ S
  · have e1 := congrArg varpi (hd.expand μ ν S hS)
    rw [map_mul, okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac hJs, okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac hJs, smul_mul_smul_comm,
      hd.expand μ.transpose ν.transpose S hS', map_sum] at e1
    simp_rw [varpi_smul, okounkov_q_alg_9605013v2_thm_iv_varpi_shifted_mac hJs, smul_smul] at e1
    have hre : ∑ x ∈ S, (dualAut (d μ ν x) * dualFactor x) • Js x.transpose =
        ∑ x ∈ S, (dualAut (d μ ν x.transpose) * dualFactor x.transpose) • Js x := by
      rw [← sum_transpose_eq hST
        (fun x => (dualAut (d μ ν x.transpose) * dualFactor x.transpose) • Js x)]
      simp only [YoungDiagram.transpose_transpose]
    rw [hre, Finset.smul_sum] at e1
    simp_rw [smul_smul] at e1
    have e2 : ∑ x ∈ S, (dualFactor μ * dualFactor ν * d μ.transpose ν.transpose x -
        dualAut (d μ ν x.transpose) * dualFactor x.transpose) • Js x = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, e1, sub_self]
    have h0 := coeff_eq_zero_of_sum_eq_zero hJs S _ e2 κ.transpose ((hST κ).1 hκ)
    rw [YoungDiagram.transpose_transpose] at h0
    exact (sub_eq_zero.1 h0).symm
  · have h1 : μ.size + ν.size < κ.size := by
      rw [hS] at hκ
      omega
    rw [hd.support μ ν κ h1, hd.support μ.transpose ν.transpose κ.transpose
      (by rw [size_transpose', size_transpose', size_transpose']; exact h1), map_zero, zero_mul,
      mul_zero]

/-! ## The basis `{J_τ}` -/

section Basis

variable {P : YoungDiagram → SymFun QQt}

/-- `c_λ(q,t) = Π_{s ∈ λ} (1 - q^{a(s)} t^{l(s)+1})` is nonzero in `ℚ(q,t)`. -/
theorem macC_ne_zero (lam : YoungDiagram) : macC macQ macT lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ =>
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero _))

theorem macP_ne_zero (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) : P lam ≠ 0 := by
  intro h
  have h1 := hP.monic lam
  rw [h] at h1
  simp [monCoeff] at h1

theorem macJ_ne_zero (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    macJ macQ macT P lam ≠ 0 :=
  smul_ne_zero (macC_ne_zero lam) (macP_ne_zero hP lam)

theorem macForm_zero_left (g : SymFun QQt) : macForm macQ macT 0 g = 0 := by
  simp [macForm, diagForm]

/-- The scalar product `⟨·,·⟩_{q,t}` is linear in its first argument:
`⟨Σ_{i ∈ s} c_i f_i, g⟩_{q,t} = Σ_{i ∈ s} c_i ⟨f_i, g⟩_{q,t}`. -/
theorem macForm_sum_smul_left' {ι : Type*} (s : Finset ι) (c : ι → QQt) (f : ι → SymFun QQt)
    (g : SymFun QQt) :
    macForm macQ macT (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * macForm macQ macT (f i) g := by
  classical
  have hadd : ∀ x y : SymFun QQt,
      macForm macQ macT (x + y) g = macForm macQ macT x g + macForm macQ macT y g := by
    intro x y
    show diagForm _ _ _ = diagForm _ _ _ + diagForm _ _ _
    rw [diagForm_comm, diagForm_add_right, diagForm_comm, diagForm_comm _ g y]
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, macForm_zero_left]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, macForm_smul_left]

/-- `⟨J_ρ, J_κ⟩_{q,t} = 0` for `ρ ≠ κ`. -/
theorem macJ_orthogonal (hP : IsMacdonaldP macQ macT P) {ρ κ : YoungDiagram} (h : ρ ≠ κ) :
    macForm macQ macT (macJ macQ macT P ρ) (macJ macQ macT P κ) = 0 := by
  have h0 : diagForm (macWeight macQ macT) (P ρ) (P κ) = 0 := hP.orthogonal ρ κ h
  show diagForm _ _ _ = 0
  rw [macJ, macJ, diagForm_smul_right, diagForm_comm, diagForm_smul_right, diagForm_comm, h0,
    mul_zero, mul_zero]

theorem macJ_self_ne_zero (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    macForm macQ macT (macJ macQ macT P lam) (macJ macQ macT P lam) ≠ 0 := fun h =>
  macJ_ne_zero hP lam (macForm_anisotropic _ h)

theorem macJ_linearIndependent (hP : IsMacdonaldP macQ macT P) :
    LinearIndependent QQt (macJ macQ macT P) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (fun x => macForm macQ macT x (macJ macQ macT P i)) hg
  rw [macForm_sum_smul_left', Finset.sum_eq_single i
    (fun j _ hji => by rw [macJ_orthogonal hP hji, mul_zero]) (fun h => absurd hi h),
    macForm_zero_left] at h
  exact (mul_eq_zero.1 h).resolve_right (macJ_self_ne_zero hP i)

/-- `m_μ` lies in the span of the `P_λ`, by triangularity. -/
theorem monomialSF_mem_span (hP : IsMacdonaldP macQ macT P) (μ : YoungDiagram) :
    (monomialSF μ : SymFun QQt) ∈ Submodule.span QQt (Set.range P) := by
  have hhom : SymFun.IsHomogeneous (monomialSF μ - P μ : SymFun QQt) μ.size :=
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) μ.size).sub_mem
      (isHomogeneous_monomialSF μ) (hP.homogeneous μ)
  have hsupp : ∀ ν : YoungDiagram, ν.length ≤ μ.size →
      monCoeff μ.size ν (monomialSF μ - P μ : SymFun QQt) ≠ 0 →
        ν.DomLE μ ∧ ν ≠ μ ∧ ν.domMeasure < μ.domMeasure := by
    intro ν hν hne
    rw [monCoeff_sub, monCoeff_monomialSF μ ν hν] at hne
    by_cases hνμ : ν = μ
    · subst hνμ
      rw [if_pos rfl, hP.monic, sub_self] at hne
      exact absurd rfl hne
    · rw [if_neg hνμ, zero_sub, neg_ne_zero] at hne
      have hdom := hP.triangular μ ν hν hne
      exact ⟨hdom, hνμ, YoungDiagram.domMeasure_lt hdom hνμ⟩
  have hmem := mem_span_of_monCoeff hP μ μ.domMeasure _ hhom hsupp
  have h2 : Submodule.span QQt (P '' {ν | ν.DomLE μ ∧ ν ≠ μ}) ≤
      Submodule.span QQt (Set.range P) :=
    Submodule.span_mono (Set.image_subset_range _ _)
  have h3 : P μ ∈ Submodule.span QQt (Set.range P) := Submodule.subset_span ⟨μ, rfl⟩
  have h4 := Submodule.add_mem _ (h2 hmem) h3
  rwa [sub_add_cancel] at h4

theorem mem_span_macP (hP : IsMacdonaldP macQ macT P) (f : SymFun QQt) :
    f ∈ Submodule.span QQt (Set.range P) := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun ρ _ => ?_
  have hhom : SymFun.IsHomogeneous (monomial ρ (coeff ρ f) : SymFun QQt) (PowType.size ρ) :=
    isWeightedHomogeneous_monomial _ _ _ (weight_eq_size ρ)
  rw [eq_sum_monomialSF hhom]
  exact Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ (monomialSF_mem_span hP μ)

theorem macJ_span (hP : IsMacdonaldP macQ macT P) :
    ⊤ ≤ Submodule.span QQt (Set.range (macJ macQ macT P)) := by
  intro f _
  have hle : Submodule.span QQt (Set.range P) ≤
      Submodule.span QQt (Set.range (macJ macQ macT P)) := by
    rw [Submodule.span_le]
    rintro _ ⟨lam, rfl⟩
    have h : P lam = (macC macQ macT lam)⁻¹ • macJ macQ macT P lam := by
      rw [macJ, smul_smul, inv_mul_cancel₀ (macC_ne_zero lam), one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, rfl⟩)
  exact hle (mem_span_macP hP f)

/-- The basis `{J_τ}` of `Λ` over `ℚ(q,t)`. -/
def jBasis (hP : IsMacdonaldP macQ macT P) : Module.Basis YoungDiagram QQt (SymFun QQt) :=
  Module.Basis.mk (macJ_linearIndependent hP) (macJ_span hP)

theorem jBasis_apply (hP : IsMacdonaldP macQ macT P) (τ : YoungDiagram) :
    jBasis hP τ = macJ macQ macT P τ :=
  Module.Basis.mk_apply _ _ _

/-- The scalar product with `g` as a linear functional. -/
def formL (g : SymFun QQt) : SymFun QQt →ₗ[QQt] QQt where
  toFun x := macForm macQ macT g x
  map_add' x y := diagForm_add_right _ _ _ _
  map_smul' c x := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact diagForm_smul_right _ _ _ _

theorem formL_apply (g x : SymFun QQt) : formL g x = macForm macQ macT g x := rfl

/-- `⟨J_τ, x⟩ = [J_τ]x · ⟨J_τ, J_τ⟩`, where `[J_τ]x` is the coefficient of `J_τ` in `x`. -/
theorem macForm_macJ_eq_repr (hP : IsMacdonaldP macQ macT P) (τ : YoungDiagram) (x : SymFun QQt) :
    macForm macQ macT (macJ macQ macT P τ) x =
      (jBasis hP).repr x τ * macForm macQ macT (macJ macQ macT P τ) (macJ macQ macT P τ) := by
  have h : formL (macJ macQ macT P τ) =
      macForm macQ macT (macJ macQ macT P τ) (macJ macQ macT P τ) • (jBasis hP).coord τ := by
    apply (jBasis hP).ext
    intro κ
    rw [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self, jBasis_apply,
      smul_eq_mul,
      formL_apply]
    by_cases hτκ : τ = κ
    · subst hτκ
      rw [Finsupp.single_eq_same, mul_one]
    · rw [Finsupp.single_eq_of_ne' (Ne.symm hτκ), mul_zero]
      exact macJ_orthogonal hP hτκ
  have h2 := congrArg (fun φ : SymFun QQt →ₗ[QQt] QQt => φ x) h
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, formL_apply] at h2
  rw [h2, mul_comm]

/-- The expansion `x = Σ_τ [J_τ]x · J_τ`. -/
theorem sum_repr_macJ (hP : IsMacdonaldP macQ macT P) (x : SymFun QQt) :
    ∑ τ ∈ ((jBasis hP).repr x).support, (jBasis hP).repr x τ • macJ macQ macT P τ = x := by
  have h := (jBasis hP).linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
  simpa only [jBasis_apply] using h

/-- The `J_τ` with `|τ| = m` span the degree-`m` part: for `f` homogeneous of degree `m` and `s`
the set of partitions of `m`, `f = Σ_{τ ∈ s} [J_τ]f · J_τ`. -/
theorem eq_sum_macJ_of_isHomogeneous (hP : IsMacdonaldP macQ macT P) {f : SymFun QQt} {m : ℕ}
    (hf : SymFun.IsHomogeneous f m) (s : Finset YoungDiagram) (hs : ∀ τ, τ ∈ s ↔ τ.size = m) :
    f = ∑ τ ∈ s, (jBasis hP).repr f τ • macJ macQ macT P τ := by
  classical
  have h1 : weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) m f = f := by
    rw [weightedHomogeneousComponent_of_mem hf, if_pos rfl]
  conv_lhs => rw [← h1, ← sum_repr_macJ hP f]
  rw [weightedHomogeneousComponent_sum_macJ hP]
  refine Finset.sum_subset (fun τ hτ => ?_) (fun τ hτs hτ => ?_)
  · exact (hs τ).2 (Finset.mem_filter.1 hτ).2
  · rw [Finset.mem_filter, not_and] at hτ
    have h0 : (jBasis hP).repr f τ = 0 := by
      by_contra hne
      exact hτ (Finsupp.mem_support_iff.2 hne) ((hs τ).1 hτs)
    rw [h0, zero_smul]

end Basis

/-! ## Macdonald's norm formula, as a hypothesis here -/

/-- **Macdonald VI (8.7), first equality, p. 353.** `⟨J_κ, J_κ⟩_{q,t} = c_κ c'_κ = j_κ`, where
`J_κ = c_κ P_κ` (VI (8.3)). The Lean theorem assumes the norm formula `hN`
(VI (6.19)), and it is proved from it and `J_κ = c_κ P_κ`. -/
theorem macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula {P : YoungDiagram → SymFun QQt} (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (hP : IsMacdonaldP macQ macT P) (κ : YoungDiagram) :
    macForm macQ macT (macJ macQ macT P κ) (macJ macQ macT P κ) = macNorm macQ macT κ := by
  unfold macJ
  rw [macForm_smul_left, macForm_smul_right, hN P hP κ, macNorm, Finset.prod_mul_distrib]
  have hc := macC_ne_zero κ
  rw [macC] at hc ⊢
  generalize ∏ c ∈ κ.cells, macLower macQ macT κ c = c at hc ⊢
  rw [mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hc, mul_comm]

/-! ## The dual lattice `Λ_L^∨` -/

/-- `Λ_L^∨`: `f` with `[p_ρ] f · w_ρ ∈ ℚ[q^±, t^±]` for every `ρ`, where
`w_ρ = ⟨p_ρ, p_ρ⟩_{q,t}`; equivalently `⟨f, h⟩_{q,t} ∈ ℚ[q^±, t^±]` for every `h ∈ Λ_L`
(`isDualLaurentSF_iff`). It is the `ℚ[q^±, t^±]`-span of the `p_ρ / w_ρ`. -/
def IsDualLaurentSF (f : SymFun QQt) : Prop :=
  ∀ ρ : PowType, coeff ρ f * macWeight macQ macT ρ ∈ laurentQt

theorem macForm_pMon_right (f : SymFun QQt) (ρ : PowType) :
    macForm macQ macT f (pMon ρ) = coeff ρ f * macWeight macQ macT ρ := by
  classical
  unfold macForm diagForm
  simp only [pMon, coeff_monomial]
  rw [Finset.sum_eq_single ρ]
  · rw [if_pos rfl, mul_one]
  · intro σ _ hσ
    rw [if_neg (Ne.symm hσ), mul_zero, zero_mul]
  · intro h
    rw [notMem_support_iff.1 h, zero_mul, zero_mul]

theorem isDualLaurentSF_iff {f : SymFun QQt} :
    IsDualLaurentSF f ↔ ∀ h : SymFun QQt, IsLaurentSF h → macForm macQ macT f h ∈ laurentQt := by
  refine ⟨fun hf h hh => ?_, fun H ρ => ?_⟩
  · unfold macForm diagForm
    refine sum_mem fun ρ _ => ?_
    rw [mul_right_comm]
    exact mul_mem (hf ρ) (hh ρ)
  · rw [← macForm_pMon_right]
    refine H _ fun σ => ?_
    classical
    rw [pMon, coeff_monomial]
    split_ifs
    exacts [one_mem _, zero_mem _]

/-- `z_ρ⁻¹ Π_i (-q^{-ρ_i})`, a unit of `ℚ[q^±, t^±]`. -/
def weightUnit (ρ : PowType) : QQt :=
  (ρ.zee : QQt)⁻¹ * ρ.prod fun k e => (-(macQ ^ (k : ℕ))⁻¹) ^ e

theorem zee_ne_zero (ρ : PowType) : (ρ.zee : QQt) ≠ 0 := by
  rw [Nat.cast_ne_zero, PowType.zee, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.2 fun k _ =>
    mul_ne_zero (pow_ne_zero _ k.ne_zero) (Nat.factorial_ne_zero _)

theorem weightUnit_mem (ρ : PowType) : weightUnit ρ ∈ laurentQt := by
  refine mul_mem ?_ (prod_mem fun k _ => pow_mem (neg_mem (macQ_inv_pow_mem _ |>
    fun h => by rwa [inv_pow] at h)) _)
  rw [← Rat.cast_natCast, ← Rat.cast_inv]
  exact ratCast_mem' _

theorem weightUnit_inv_mem (ρ : PowType) : (weightUnit ρ)⁻¹ ∈ laurentQt := by
  rw [weightUnit, mul_inv, inv_inv, Finsupp.prod, ← Finset.prod_inv_distrib]
  refine mul_mem ?_ (prod_mem fun k _ => ?_)
  · rw [← Rat.cast_natCast]
    exact ratCast_mem' _
  · rw [← inv_pow, inv_neg, inv_inv]
    exact pow_mem (neg_mem (macQ_pow_mem _)) _

/-- `γ_ρ = σ(w_ρ) z_ρ⁻¹ Π_i (-q^{-ρ_i})`. -/
theorem prod_gammaK_eq (ρ : PowType) :
    (ρ.prod fun k e => gammaK k ^ e) = dualAut (macWeight macQ macT ρ) * weightUnit ρ := by
  unfold macWeight weightUnit
  rw [map_mul, map_natCast, map_finsuppProd]
  simp only [map_pow, map_div₀, map_sub, map_one, dualAut_macQ, dualAut_macT]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (zee_ne_zero ρ), one_mul, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun k _ => ?_
  rw [← mul_pow, gammaK]
  congr 1
  have h1 := one_sub_macQ_inv_pow_ne_zero k
  have h2 := one_sub_macQ_pow_ne_zero' k
  have h3 : (macQ ^ (k : ℕ) : QQt) ≠ 0 := pow_ne_zero _ macQ_ne_zero
  simp only [inv_pow] at h1 ⊢
  generalize macQ ^ (k : ℕ) = Q at h1 h2 h3 ⊢
  generalize (macT ^ (k : ℕ))⁻¹ = T
  rw [div_mul_eq_mul_div, div_eq_div_iff h2 h1]
  have hQQ : Q * Q⁻¹ = 1 := mul_inv_cancel₀ h3
  linear_combination (-(1 - T)) * hQQ

/-- `[p_ρ] ϖ(f) = σ([p_ρ] f · w_ρ) · z_ρ⁻¹ Π_i (-q^{-ρ_i})`. -/
theorem coeff_varpi_eq (f : SymFun QQt) (ρ : PowType) :
    coeff ρ (varpi f) = dualAut (coeff ρ f * macWeight macQ macT ρ) * weightUnit ρ := by
  rw [coeff_varpi, prod_gammaK_eq, map_mul]
  ring

/-- `ϖ(f) ∈ Λ_L` if and only if `f ∈ Λ_L^∨`. -/
theorem isLaurentSF_varpi_iff {f : SymFun QQt} : IsLaurentSF (varpi f) ↔ IsDualLaurentSF f := by
  refine ⟨fun h ρ => ?_, fun h ρ => ?_⟩
  · have hU : weightUnit ρ ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero (zee_ne_zero ρ)) ?_
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.2 fun k _ =>
        pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ macQ_ne_zero)))
    have h1 := mul_mem (h ρ) (weightUnit_inv_mem ρ)
    rw [coeff_varpi_eq, mul_assoc, mul_inv_cancel₀ hU, mul_one] at h1
    exact dualAut_mem_iff.1 h1
  · rw [coeff_varpi_eq]
    exact mul_mem (dualAut_mem (h ρ)) (weightUnit_mem ρ)

/-- **`ϖ(Λ_L^∨) = Λ_L`** (external_results_plan.md §6, Step 7). -/
theorem varpi_dual_eq : varpi '' {f | IsDualLaurentSF f} = {g | IsLaurentSF g} := by
  ext g
  refine ⟨?_, fun hg => ⟨varpi g, ?_, varpi_varpi g⟩⟩
  · rintro ⟨f, hf, rfl⟩
    exact isLaurentSF_varpi_iff.2 hf
  · show IsDualLaurentSF (varpi g)
    rw [← isLaurentSF_varpi_iff, varpi_varpi]
    exact hg

/-! ## Step 6: the dual-lattice statement -/

/-- The sum `Σ_{τ ∈ s} (g^λ_{μτ} / j_τ) J_τ` over a finite set `s` of partitions, where
`g^λ_{μτ} = j_λ d^λ_{μτ}` is the normalized shifted coefficient (`gShifted`). When `s` is the set of
partitions of `m`, this is `Ψ^{(m)}_{λ/μ}`. -/
def skewSum (P : YoungDiagram → SymFun QQt)
    (d : YoungDiagram → YoungDiagram → YoungDiagram → QQt) (μ lam : YoungDiagram)
    (s : Finset YoungDiagram) : SymFun QQt :=
  ∑ τ ∈ s, (gShifted d μ τ lam / macNorm macQ macT τ) • macJ macQ macT P τ

theorem isHomogeneous_skewSum {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (d : YoungDiagram → YoungDiagram → YoungDiagram → QQt) (μ lam : YoungDiagram) {m : ℕ}
    {s : Finset YoungDiagram} (hs : ∀ τ, τ ∈ s ↔ τ.size = m) :
    SymFun.IsHomogeneous (skewSum P d μ lam s) m :=
  (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) m).sum_mem fun τ hτ =>
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) m).smul_mem _ (by
      have h := isHomogeneous_macJ hP τ
      rw [(hs τ).1 hτ] at h
      exact h)

/-- The first two equalities of Step 6: `⟨Ψ^{(m)}_{λ/μ}, p_ρ⟩_{q,t} = j_λ Σ_τ d^λ_{μτ} [J_τ] p_ρ`.
They use the orthogonality of the `J_τ` and the norm formula. -/
theorem macForm_skewSum_pMon {P : YoungDiagram → SymFun QQt} (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (hP : IsMacdonaldP macQ macT P) (d : YoungDiagram → YoungDiagram → YoungDiagram → QQt)
    (μ lam : YoungDiagram) (s : Finset YoungDiagram) (ρ : PowType) :
    macForm macQ macT (skewSum P d μ lam s) (pMon ρ) =
      macNorm macQ macT lam * ∑ τ ∈ s, d μ τ lam * (jBasis hP).repr (pMon ρ) τ := by
  rw [skewSum, macForm_sum_smul_left', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [macForm_macJ_eq_repr hP, macdonald1995_vi_eq_8_7_integral_form_norm_of_norm_formula hN hP, gShifted]
  have hj := macNorm_ne_zero τ
  field_simp

/-- The coefficients `b_κ = Σ_τ a_τ d^κ_{μτ}` of `J#_μ sh(p_ρ) = Σ_κ b_κ J#_κ`, where
`sh(p_ρ) = Σ_τ a_τ J#_τ` is the image of `p_ρ = Σ_τ a_τ J_τ` under the linear map `J_τ ↦ J#_τ`,
and `a_τ = [J_τ] p_ρ`. -/
def outputCoeff {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (d : YoungDiagram → YoungDiagram → YoungDiagram → QQt) (μ : YoungDiagram)
    (s : Finset YoungDiagram) (ρ : PowType) (κ : YoungDiagram) : QQt :=
  ∑ τ ∈ s, (jBasis hP).repr (pMon ρ) τ * d μ τ κ

theorem shiftedMacJ_mul_shift_pMon {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) {Js : YoungDiagram → SymFun QQt}
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ : YoungDiagram) {m : ℕ} {s : Finset YoungDiagram} (hs : ∀ τ, τ ∈ s ↔ τ.size = m)
    (ρ : PowType) :
    Js μ * ∑ τ ∈ s, (jBasis hP).repr (pMon ρ) τ • Js τ =
      ∑ κ ∈ sizeLE (μ.size + m), outputCoeff hP d μ s ρ κ • Js κ := by
  rw [Finset.mul_sum]
  have h1 : ∀ τ ∈ s, Js μ * ((jBasis hP).repr (pMon ρ) τ • Js τ) =
      ∑ κ ∈ sizeLE (μ.size + m), ((jBasis hP).repr (pMon ρ) τ * d μ τ κ) • Js κ := by
    intro τ hτ
    rw [mul_smul_comm, hd.expand μ τ (sizeLE (μ.size + m))
      (fun κ => by rw [mem_sizeLE, (hs τ).1 hτ]), Finset.smul_sum]
    simp_rw [smul_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [outputCoeff, Finset.sum_smul]

/-- The third equality of Step 6: with `F_ρ = Σ_{|κ| = |λ|} b_κ J#_κ`,
`F_ρ(q^λ) = u_λ j_λ b_λ`. No containment `μ ⊆ λ` and no extra vanishing is used. -/
theorem shiftedEval_outputF {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ lam : YoungDiagram) {m : ℕ} {s : Finset YoungDiagram} (hs : ∀ τ, τ ∈ s ↔ τ.size = m)
    (ρ : PowType) :
    shiftedEval lam (∑ κ ∈ (sizeLE (μ.size + m)).filter (fun κ => κ.size = lam.size),
        outputCoeff hP d μ s ρ κ • Js κ) =
      outputCoeff hP d μ s ρ lam * (uFactor lam * macNorm macQ macT lam) := by
  classical
  have hsz : ∀ κ ∈ (sizeLE (μ.size + m)).filter (fun κ => κ.size = lam.size),
      lam.size ≤ κ.size := fun κ hκ => (Finset.mem_filter.1 hκ).2.ge
  by_cases hl : lam.size ≤ μ.size + m
  · exact shiftedEval_sum_smul_of_mem hJs _ hsz
      (Finset.mem_filter.2 ⟨mem_sizeLE.2 hl, rfl⟩)
  · rw [shiftedEval_sum_smul_of_not_mem hJs _ hsz
      (fun h => hl (mem_sizeLE.1 (Finset.mem_filter.1 h).1))]
    have hb : outputCoeff hP d μ s ρ lam = 0 :=
      Finset.sum_eq_zero fun τ hτ => by
        rw [hd.support μ τ lam (by rw [(hs τ).1 hτ]; omega), mul_zero]
    rw [hb, zero_mul]

/-- **Lemma 8 of congruences.tex (arXiv:2606.17822v3), `lem:mac-dual-lattice`.** For all
partitions `μ, λ` and every `m`, `Ψ^{(m)}_{λ/μ} = Σ_{|τ|=m} (g^λ_{μτ} / j_τ) J_τ` (`skewSum`)
lies in `Λ_L^∨`. The Lean statement assumes the norm formula `hN` and `J#_μ ∈ Λ*_L` (`hJsμ`), which
the paper obtains from `J_μ ∈ Λ_L` and Theorem 3. Proof, as in the paper: for `ρ ⊢ m`,
`w_ρ [p_ρ] Ψ = ⟨Ψ, p_ρ⟩ = j_λ b_λ = u_λ⁻¹ F_ρ(q^λ)`, and `F_ρ ∈ Λ*_L` by Theorem 3 (forward,
backward after multiplying by `J#_μ`, the degree filter, and forward again). -/
theorem mickler_2606_17822v3_lem_8_skew_sum_dual_laurent {P : YoungDiagram → SymFun QQt} (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (hP : IsMacdonaldP macQ macT P) {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    {μ : YoungDiagram} (hJsμ : IsLaurentSF (Js μ)) (lam : YoungDiagram) (m : ℕ)
    (s : Finset YoungDiagram) (hs : ∀ τ, τ ∈ s ↔ τ.size = m) :
    IsDualLaurentSF (skewSum P d μ lam s) := by
  classical
  intro ρ
  by_cases hρ : ρ.size = m
  · rw [← macForm_pMon_right, macForm_skewSum_pMon hN hP]
    have hρhom : SymFun.IsHomogeneous (pMon ρ : SymFun QQt) m := by
      rw [← hρ]
      exact isWeightedHomogeneous_monomial _ _ _ (weight_eq_size ρ)
    have hexp := eq_sum_macJ_of_isHomogeneous hP hρhom s hs
    have hpL : IsLaurentSF (pMon ρ : SymFun QQt) := fun σ => by
      rw [pMon, coeff_monomial]
      split_ifs
      exacts [one_mem _, zero_mem _]
    have hsh : IsLaurentSF (∑ τ ∈ s, (jBasis hP).repr (pMon ρ) τ • Js τ) :=
      (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs s _).1 (by rw [← hexp]; exact hpL)
    have hL1 : IsLaurentSF (∑ κ ∈ sizeLE (μ.size + m), outputCoeff hP d μ s ρ κ • Js κ) := by
      rw [← shiftedMacJ_mul_shift_pMon hP hd μ hs ρ]
      exact hJsμ.mul hsh
    have hL2 := (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs _ _).2 hL1
    have hL3 : IsLaurentSF (∑ κ ∈ (sizeLE (μ.size + m)).filter (fun κ => κ.size = lam.size),
        outputCoeff hP d μ s ρ κ • macJ macQ macT P κ) := by
      rw [← weightedHomogeneousComponent_sum_macJ hP]
      exact isLaurentSF_weightedHomogeneousComponent hL2 _
    have hL4 := (mickler_2606_17822v3_thm_3_laurent_shift_iff hP hJs _ _).1 hL3
    have hmem := shiftedEval_mem_laurent hL4 lam
    rw [shiftedEval_outputF hP hJs hd μ lam hs ρ] at hmem
    have h2 := mul_mem (uFactor_inv_mem lam) hmem
    have e : (uFactor lam)⁻¹ * (outputCoeff hP d μ s ρ lam * (uFactor lam * macNorm macQ macT lam))
        = macNorm macQ macT lam * ∑ τ ∈ s, d μ τ lam * (jBasis hP).repr (pMon ρ) τ := by
      rw [outputCoeff]
      have hu := uFactor_ne_zero lam
      rw [show ∑ τ ∈ s, d μ τ lam * (jBasis hP).repr (pMon ρ) τ =
          ∑ τ ∈ s, (jBasis hP).repr (pMon ρ) τ * d μ τ lam from
        Finset.sum_congr rfl fun τ _ => mul_comm _ _]
      field_simp
    rwa [e] at h2
  · have h0 : coeff ρ (skewSum P d μ lam s) = 0 := by
      by_contra hne
      exact hρ (by
        have := isHomogeneous_skewSum hP d μ lam hs hne
        rwa [weight_eq_size] at this)
    rw [h0, zero_mul]
    exact zero_mem _

/-! ## Step 7: `J_λ ∈ Λ_L` -/

theorem macNorm_bot : macNorm macQ macT (⊥ : YoungDiagram) = 1 := by
  rw [macNorm, YoungDiagram.cells_bot, Finset.prod_empty]

theorem size_bot' : (⊥ : YoungDiagram).size = 0 := by
  rw [YoungDiagram.size, YoungDiagram.cells_bot, Finset.card_empty]

theorem nPart_bot : nPart (⊥ : YoungDiagram) = 0 := by
  rw [nPart_eq_sum_cells, YoungDiagram.cells_bot, Finset.sum_empty]

theorem nPart_transpose_bot : nPart (⊥ : YoungDiagram).transpose = 0 := by
  rw [nPart_eq_sum_cells, sum_cells_transpose, YoungDiagram.cells_bot, Finset.sum_empty]

theorem uFactor_bot : uFactor (⊥ : YoungDiagram) = 1 := by
  rw [uFactor, size_bot', nPart_bot, nPart_transpose_bot]
  simp

/-- For the family `J#` of integral shifted Macdonald functions (`IsShiftedMacJ`), the function
`J#_∅` of the empty partition is `1`. -/
theorem shiftedMacJ_bot {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) :
    Js ⊥ = 1 := by
  have hconst : Js ⊥ = C (coeff 0 (Js ⊥)) := by
    ext ρ
    rw [coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra hne
      have h1 := hJs.deg ⊥ ρ hne
      rw [size_bot', Nat.le_zero] at h1
      have h0 : ρ = 0 := Finsupp.ext fun k => by
        have hk := ShiftedInterp.powType_mul_le_size ρ k
        rw [h1, Nat.le_zero, Nat.mul_eq_zero] at hk
        rcases hk with hk | hk
        · exact absurd hk k.ne_zero
        · simpa using hk
      exact h h0.symm
  have h2 := hJs.diag ⊥
  rw [uFactor_bot, macNorm_bot, mul_one, hconst, shiftedEval, aeval_C,
    Algebra.algebraMap_self_apply] at h2
  rw [hconst, h2, C_1]

open Classical in
/-- The shifted Littlewood–Richardson coefficients with `μ = ∅` are `d^κ_{∅τ} = δ_{κτ}`, where
`J#_μ J#_τ = Σ_κ d^κ_{μτ} J#_κ` (`IsShiftedLR`). -/
theorem shiftedLR_bot {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (τ κ : YoungDiagram) : d ⊥ τ κ = if κ = τ then 1 else 0 := by
  classical
  by_cases hκ : κ.size ≤ (⊥ : YoungDiagram).size + τ.size
  · set S := sizeLE ((⊥ : YoungDiagram).size + τ.size)
    have hS : ∀ x, x ∈ S ↔ x.size ≤ (⊥ : YoungDiagram).size + τ.size := fun _ => mem_sizeLE
    have hτS : τ ∈ S := (hS τ).2 (by rw [size_bot', zero_add])
    have e := hd.expand ⊥ τ S hS
    rw [shiftedMacJ_bot hJs, one_mul] at e
    have e2 : ∑ x ∈ S, (d ⊥ τ x - if x = τ then 1 else 0) • Js x = 0 := by
      simp_rw [sub_smul, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' S τ, if_pos hτS, ← e, sub_self]
    exact sub_eq_zero.1 (coeff_eq_zero_of_sum_eq_zero hJs S _ e2 κ ((hS κ).2 hκ))
  · rw [hd.support ⊥ τ κ (by omega), if_neg]
    intro h
    rw [h, size_bot', zero_add] at hκ
    exact hκ le_rfl

/-- With `μ = ∅` and `s` the set of partitions of `|λ|`, the sum `Ψ^{(|λ|)}_{λ/∅}` (`skewSum`) is
`J_λ`. -/
theorem skewSum_bot {P : YoungDiagram → SymFun QQt} {Js : YoungDiagram → SymFun QQt}
    (hJs : IsShiftedMacJ Js) {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt}
    (hd : IsShiftedLR Js d) (lam : YoungDiagram) (s : Finset YoungDiagram)
    (hs : ∀ τ, τ ∈ s ↔ τ.size = lam.size) : skewSum P d ⊥ lam s = macJ macQ macT P lam := by
  classical
  rw [skewSum, Finset.sum_eq_single lam]
  · rw [gShifted, shiftedLR_bot hJs hd, if_pos rfl, mul_one,
      div_self (macNorm_ne_zero lam), one_smul]
  · intro τ _ hne
    rw [gShifted, shiftedLR_bot hJs hd, if_neg (Ne.symm hne), mul_zero, zero_div, zero_smul]
  · intro h
    exact absurd ((hs lam).2 rfl) h

/-- `J_λ ∈ Λ_L^∨`: Step 6 with `μ = ∅`. -/
theorem macJ_isDualLaurent {P : YoungDiagram → SymFun QQt} (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    IsDualLaurentSF (macJ macQ macT P lam) := by
  obtain ⟨Js, hJs⟩ := exists_isShiftedMacJ
  obtain ⟨d, hd⟩ := exists_isShiftedLR hJs
  have hJs0 : IsLaurentSF (Js ⊥) := by
    rw [shiftedMacJ_bot hJs]
    exact one_mem (laurentPoly ℕ+)
  rw [← skewSum_bot (P := P) hJs hd lam (sizeEq lam.size) fun _ => mem_sizeEq]
  exact mickler_2606_17822v3_lem_8_skew_sum_dual_laurent hN hP hJs hd hJs0 lam lam.size _ fun _ => mem_sizeEq

/-- **Step 7 of external_results_plan.md §6**, with the norm formula as a hypothesis.
`J_λ ∈ Λ_L^∨`, so `ϖ(J_λ) = e_λ J_{λ'} ∈ Λ_L`, and `e_λ` is a unit. -/
theorem macJ_isLaurent_of_normFormula {P : YoungDiagram → SymFun QQt} (hN : macdonald1995_vi_eq_6_19_norm_formula)
    (hP : IsMacdonaldP macQ macT P) (lam : YoungDiagram) :
    IsLaurentSF (macJ macQ macT P lam) := by
  have h := isLaurentSF_varpi_iff.2 (macJ_isDualLaurent hN hP lam.transpose)
  rw [varpi_macJ hP, YoungDiagram.transpose_transpose] at h
  have h2 := smul_mem_laurentPoly (dualFactor_inv_mem lam.transpose) h
  rwa [smul_smul, inv_mul_cancel₀ (dualFactor_ne_zero _), one_smul] at h2

/-! ## Step 8: Proposition 6 -/

/-- The constant `c = σ(j_{λ'}) e_{μ'} / (e_{λ'} j_λ) · (q t)^{-m}` of Step 8, with
`σ(j_{λ'}) / j_λ = q^{-2n(λ')-|λ|} t^{-2n(λ)-|λ|}` (Step 3). -/
def skewConst (μ lam : YoungDiagram) (m : ℕ) : QQt :=
  (macQ ^ (2 * nPart lam.transpose + lam.size) * macT ^ (2 * nPart lam + lam.size))⁻¹ *
    dualFactor μ.transpose * (dualFactor lam.transpose)⁻¹ * (macQ ^ m * macT ^ m)⁻¹

/-- The constant `c` of Step 8 (`skewConst μ λ m`) is nonzero. -/
theorem skewConst_ne_zero (μ lam : YoungDiagram) (m : ℕ) : skewConst μ lam m ≠ 0 := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  unfold skewConst
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hq)
    (pow_ne_zero _ ht))) (dualFactor_ne_zero _)) (inv_ne_zero (dualFactor_ne_zero _)))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht)))

/-- The inverse `c⁻¹` of the constant `c = skewConst μ λ m` of Step 8 lies in `ℚ[q^±, t^±]`. -/
theorem skewConst_inv_mem (μ lam : YoungDiagram) (m : ℕ) : (skewConst μ lam m)⁻¹ ∈ laurentQt := by
  unfold skewConst
  simp only [mul_inv, inv_inv]
  refine mul_mem (mul_mem (mul_mem (mul_mem (macQ_pow_mem _) (macT_pow_mem _))
    (dualFactor_inv_mem _)) (dualFactor_mem _)) (mul_mem (macQ_pow_mem _) (macT_pow_mem _))

/-- The coefficient computation of Step 8: `ϖ(Ψ^{(m)}_{λ'/μ'}) = c Ψ^{(m)}_{λ/μ}`, from Steps 3, 4
and 5, reindexing `τ` by `τ'`. -/
theorem varpi_skewSum {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ lam : YoungDiagram) {m : ℕ} {s : Finset YoungDiagram} (hs : ∀ τ, τ ∈ s ↔ τ.size = m) :
    varpi (skewSum P d μ.transpose lam.transpose s) = skewConst μ lam m • skewSum P d μ lam s := by
  classical
  have hST : ∀ τ, τ ∈ s ↔ τ.transpose ∈ s := fun τ => by rw [hs, hs, size_transpose']
  rw [skewSum, map_sum]
  simp_rw [varpi_smul, varpi_macJ hP, smul_smul]
  have hre : ∑ τ ∈ s, (dualAut (gShifted d μ.transpose τ lam.transpose / macNorm macQ macT τ) *
      dualFactor τ) • macJ macQ macT P τ.transpose =
      ∑ τ ∈ s, (dualAut (gShifted d μ.transpose τ.transpose lam.transpose /
        macNorm macQ macT τ.transpose) * dualFactor τ.transpose) • macJ macQ macT P τ := by
    rw [← sum_transpose_eq hST (fun τ => (dualAut (gShifted d μ.transpose τ.transpose
      lam.transpose / macNorm macQ macT τ.transpose) * dualFactor τ.transpose) •
        macJ macQ macT P τ)]
    simp only [YoungDiagram.transpose_transpose]
  rw [hre, skewSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [smul_smul]
  congr 1
  have hτm : τ.size = m := (hs τ).1 hτ
  have F1 : dualAut (macNorm macQ macT lam.transpose) =
      (macQ ^ (2 * nPart lam.transpose + lam.size) * macT ^ (2 * nPart lam + lam.size))⁻¹ *
        macNorm macQ macT lam := by
    rw [mickler_2606_17822v3_eq_13_hook_swap, YoungDiagram.transpose_transpose, size_transpose']
  have F2 : dualAut (macNorm macQ macT τ.transpose) =
      (macQ ^ (2 * nPart τ.transpose + τ.size) * macT ^ (2 * nPart τ + τ.size))⁻¹ *
        macNorm macQ macT τ := by
    rw [mickler_2606_17822v3_eq_13_hook_swap, YoungDiagram.transpose_transpose, size_transpose']
  have F3 := dualAut_shiftedLR hJs hd μ.transpose τ.transpose lam.transpose
  simp only [YoungDiagram.transpose_transpose] at F3
  have F4 := dualFactor_transpose_sq τ
  have hd' : dualAut (d μ.transpose τ.transpose lam.transpose) =
      dualFactor μ.transpose * dualFactor τ.transpose * d μ τ lam /
        dualFactor lam.transpose := by
    rw [eq_div_iff (dualFactor_ne_zero _), F3]
  rw [gShifted, gShifted, map_div₀, map_mul, F1, F2, hd', skewConst, ← hτm]
  generalize macQ ^ (2 * nPart τ.transpose + τ.size) * macT ^ (2 * nPart τ + τ.size) = Bi at F4 ⊢
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  linear_combination
    ((macQ ^ (2 * nPart lam.transpose + lam.size) * macT ^ (2 * nPart lam + lam.size))⁻¹ *
      macNorm macQ macT lam * dualFactor μ.transpose * d μ τ lam *
      (dualFactor lam.transpose)⁻¹ * (macNorm macQ macT τ)⁻¹) * F4

end MacCongruence
