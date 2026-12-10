import StanleyConj.JackLimitInt
import StanleyConj.Jack613

/-!
# The vertical Pieri formula and the norm formula for Jack functions, from Macdonald's

This file proves the vertical Pieri formula and the norm formula for Jack functions as the residues
at the Jack limit of the corresponding formulas of Macdonald, and proves that the Jack family is
unique. The statements are proved here for any Jack family `P`, and
`JackLimitMain.lean` restates them under their final names.

Notation of `JackLimitDefs.lean`: `ι : ℚ(q,t) → ℚ(α)((ε))` sends `q ↦ 1 + α ε` and `t ↦ 1 + ε`.
An element of `ℚ(α)((ε))` is integral if it has no negative powers of `ε`, and its residue is its
coefficient of `ε^0`. `resSym f` is the symmetric function
whose coefficients are the residues of `ι` of the coefficients of `f`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (6.13),
p. 336, VI (6.19), p. 339, VI (6.24)(iv), pp. 340–341, VI (10.13), (10.14), p. 379. The Jack norm
formula is also Stanley, Adv. Math. 77 (1989), Theorem 5.8, p. 97.

* `JackLimit.vPieriCoeff_limit`: `ι(ψ'_{λ/μ}(q, t))` (Macdonald VI (6.13), `SymFun.vPieriCoeff`) is
  integral with residue `SymFun.jackVPieriCoeff613 μ λ`. Each factor of (6.13) is the quotient of
  a product of two elements `1 − q^A t^B` by a product of two such elements with `B ≥ 1`
  (`iota_one_sub`); the factors `ε` cancel.
* `JackLimit.jackP_unique`: at most one family satisfies `IsJackP α` over `ℚ(α)`, since the Jack
  scalar product is anisotropic (`JackLimit.jackForm_anisotropic`, proved as
  `SymFun.macForm_anisotropic`, with rational points `α > 0`).
* `JackLimit.knop_sahi1996_thm_6_3_jack_vertical_pieri_of_limit : knop_sahi1996_thm_6_3_jack_vertical_pieri`: take the residue of
  `macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds` for a Macdonald family `Q` (`SymFun.macdonald1995_vi_eq_4_7_existence`), with
  `resSym (eFun r) = eFun r`, `vPieriCoeff_limit` and `jackVPieriCoeff613_eq`. The residue family is
  a Jack family (`isJackP_limit`), and every Jack family equals it (`JackLimit.jackP_unique`).
* `JackLimit.jackForm_jackJ_self_of_limit`: take the residue of
  `MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`, `⟨P_λ, P_λ⟩_{q,t} = c'_λ / c_λ`: the quotient of the
  Macdonald hook products `Π (1 − q^{a+1} t^l) / Π (1 − q^a t^{l+1})` has residue `c'_λ(α) / c_λ(α)`.
  With `J_λ = c_λ(α) P_λ` this is `⟨J_λ, J_λ⟩_α = c_λ(α) c'_λ(α)` (`SymFun.jackNorm`).
-/

open MvPolynomial

noncomputable section

namespace JackLimit

/-! ### Integral elements: products, quotients, linear forms -/

/-- `ε ≠ 0` in `ℚ(α)((ε))`. -/
theorem eps_ne_zero : eps ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

/-- `1` is integral, with residue `1`. -/
theorem isInt_one_res : IsInt 1 ∧ res 1 = 1 := by
  simpa using isInt_algebraMap_rat 1

theorem isInt_zero_res : IsInt 0 ∧ res 0 = 0 := by
  simpa using isInt_algebraMap_rat 0

/-- A finite product of integral elements is integral, with residue the product of the residues. -/
theorem isInt_prod_res {β : Type*} (s : Finset β) (f : β → L) (g : β → K)
    (hf : ∀ b ∈ s, IsInt (f b) ∧ res (f b) = g b) :
    IsInt (∏ b ∈ s, f b) ∧ res (∏ b ∈ s, f b) = ∏ b ∈ s, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInt_one_res
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨h1, h2⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact ⟨h1.mul ih1, by rw [res_mul h1 ih1, h2, ih2]⟩

/-- A finite sum of integral elements is integral, with residue the sum of the residues. -/
theorem isInt_sum_res {β : Type*} (s : Finset β) (f : β → L) (g : β → K)
    (hf : ∀ b ∈ s, IsInt (f b) ∧ res (f b) = g b) :
    IsInt (∑ b ∈ s, f b) ∧ res (∑ b ∈ s, f b) = ∑ b ∈ s, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInt_zero_res
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact ⟨h1.add ih1, by rw [res_add, h2, ih2]⟩

/-- The quotient of integral elements, the denominator with nonzero residue. -/
theorem isInt_div {x y : L} (hx : IsInt x) (hy : IsInt y) (h0 : res y ≠ 0) :
    IsInt (x / y) ∧ res (x / y) = res x / res y := by
  obtain ⟨hi, hr⟩ := hy.inv h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨hx.mul hi, by rw [res_mul hx hi, hr]⟩

/-- `a α + b ≠ 0` in `ℚ(α)` for `b ≠ 0`. -/
theorem linForm_ne_zero (a : ℕ) {b : ℕ} (hb : b ≠ 0) : (a : K) * RatFunc.X + (b : K) ≠ 0 := by
  intro h
  have h' : ((a : Polynomial ℚ) * Polynomial.X + (b : Polynomial ℚ)) = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_zero, map_add, map_mul, map_natCast, map_natCast, RatFunc.algebraMap_X]
    exact h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h'
  simp at h0
  exact hb h0

/-! ### `resSym` -/

theorem resSym_zero : resSym 0 = 0 := by
  ext ρ
  rw [coeff_resSym, coeff_zero, coeff_zero, map_zero]
  exact isInt_zero_res.2

/-- The coefficientwise residue `resSym` of a finite sum is the sum of the coefficientwise
residues. -/
theorem resSym_sum {β : Type*} (s : Finset β) (f : β → SymFun QQt) :
    resSym (∑ b ∈ s, f b) = ∑ b ∈ s, resSym (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using resSym_zero
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, resSym_add, ih]

/-- If `ι(c)` is integral and `f` is an integral symmetric function, then the coefficientwise
residue of `c f` is `res(ι c)` times the coefficientwise residue of `f`. -/
theorem resSym_smul {c : QQt} {f : SymFun QQt} (hc : IsInt (ι c)) (hf : IntSym f) :
    resSym (c • f) = res (ι c) • resSym f := by
  ext ρ
  rw [coeff_resSym, coeff_smul, coeff_smul, coeff_resSym, smul_eq_mul, smul_eq_mul, map_mul,
    res_mul hc (hf ρ)]

/-- `e_k` has rational coefficients: it is the image of `e_k` over any subfield. -/
theorem map_eFun {F F' : Type*} [Field F] [Field F'] (φ : F →+* F') (k : ℕ) :
    MvPolynomial.map φ (SymFun.eFun k : SymFun F) = SymFun.eFun k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [SymFun.eFun_zero, SymFun.eFun_zero, map_one]
    · rw [SymFun.eFun_eq hk.ne', SymFun.eFun_eq hk.ne', MvPolynomial.smul_eq_C_mul,
        MvPolynomial.smul_eq_C_mul, map_mul, map_C, map_inv₀, map_natCast, map_mul, map_pow,
        map_neg, map_one, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := (Finset.mem_filter.1 ha).2
      rw [map_mul, map_mul, map_pow, map_neg, map_one, ih a.1 ha']
      congr 1
      unfold SymFun.pNat
      split_ifs <;> simp [SymFun.p] <;> exact map_X φ _

theorem intSym_eFun (r : ℕ) : IntSym (SymFun.eFun r) := by
  intro ρ
  rw [← map_eFun (algebraMap ℚ QQt) r, coeff_map]
  exact (isInt_algebraMap_rat _).1

theorem resSym_eFun (r : ℕ) : resSym (SymFun.eFun r) = SymFun.eFun r := by
  ext ρ
  rw [coeff_resSym, ← map_eFun (algebraMap ℚ QQt) r, ← map_eFun (algebraMap ℚ K) r, coeff_map,
    coeff_map]
  exact (isInt_algebraMap_rat _).2

/-- The residue of the Macdonald scalar product (VI (1.5)) of integral symmetric functions is the
Jack scalar product (VI (1.4)) of their residues. -/
theorem macForm_limit {f g : SymFun QQt} (hf : IntSym f) (hg : IntSym g) :
    IsInt (ι (SymFun.macForm macQ macT f g)) ∧
      res (ι (SymFun.macForm macQ macT f g)) =
        SymFun.jackForm (RatFunc.X : K) (resSym f) (resSym g) := by
  unfold SymFun.macForm SymFun.diagForm
  rw [map_sum]
  have h := isInt_sum_res f.support
    (fun ρ => ι (coeff ρ f * coeff ρ g * SymFun.macWeight macQ macT ρ))
    (fun ρ => res (ι (coeff ρ f)) * res (ι (coeff ρ g)) * SymFun.jackWeight (RatFunc.X : K) ρ)
    (fun ρ _ => by
      obtain ⟨hw1, hw2⟩ := macWeight_limit ρ
      simp only [map_mul]
      refine ⟨((hf ρ).mul (hg ρ)).mul hw1, ?_⟩
      rw [res_mul ((hf ρ).mul (hg ρ)) hw1, res_mul (hf ρ) (hg ρ), hw2])
  refine ⟨h.1, h.2.trans ?_⟩
  unfold SymFun.jackForm
  rw [SymFun.diagForm_eq_sum_of_subset _ (support_resSym_subset f)]
  rfl

/-! ### Uniqueness of the Jack family -/

/-- **Uniqueness of the family characterized by Macdonald VI (10.13), (10.14)** (p. 379) over `ℚ(α)`.
Proof: the argument of VI (4.7), with `jackForm_anisotropic` of `JackLimitInt.lean`. -/
theorem jackP_unique {P P' : YoungDiagram → SymFun K} (hP : SymFun.IsJackP (RatFunc.X : K) P)
    (hP' : SymFun.IsJackP (RatFunc.X : K) P') : P = P' :=
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  SymFun.IsOrthoTriangular.unique (w := SymFun.jackWeight (RatFunc.X : K)) jackForm_anisotropic
    hP hP'

/-! ### The three results -/

/-- `ψ'_{λ/μ}(q, t)` of Macdonald VI (6.13) (p. 336) has residue `jackVPieriCoeff613 μ λ`. The
proof does not use the two hypotheses: every denominator factor `1 − q^A t^{j−i}` has `j − i ≥ 1`,
and the numerator factors only need to be integral. -/
theorem vPieriCoeff_limit {μ lam : YoungDiagram} (_hle : μ ≤ lam)
    (_hv : ∀ i, lam.rowLen i ≤ μ.rowLen i + 1) :
    IsInt (ι (SymFun.vPieriCoeff μ lam)) ∧
      res (ι (SymFun.vPieriCoeff μ lam)) = SymFun.jackVPieriCoeff613 μ lam := by
  have key : ∀ A A' B : ℕ, 0 < B →
      IsInt (ι (((1 - macQ ^ A * macT ^ (B - 1)) * (1 - macQ ^ A' * macT ^ (B + 1))) /
        ((1 - macQ ^ A * macT ^ B) * (1 - macQ ^ A' * macT ^ B)))) ∧
      res (ι (((1 - macQ ^ A * macT ^ (B - 1)) * (1 - macQ ^ A' * macT ^ (B + 1))) /
        ((1 - macQ ^ A * macT ^ B) * (1 - macQ ^ A' * macT ^ B)))) =
      (((A : K) * jackAlpha + ((B - 1 : ℕ) : K)) * ((A' : K) * jackAlpha + ((B + 1 : ℕ) : K))) /
        (((A : K) * jackAlpha + (B : K)) * ((A' : K) * jackAlpha + (B : K))) := by
    intro A A' B hB
    obtain ⟨y1, hy1, hr1, he1⟩ := iota_one_sub A (B - 1)
    obtain ⟨y2, hy2, hr2, he2⟩ := iota_one_sub A' (B + 1)
    obtain ⟨y3, hy3, hr3, he3⟩ := iota_one_sub A B
    obtain ⟨y4, hy4, hr4, he4⟩ := iota_one_sub A' B
    have hε := eps_ne_zero
    have hcancel : eps * y1 * (eps * y2) / (eps * y3 * (eps * y4)) = (y1 * y2) / (y3 * y4) := by
      rw [show eps * y1 * (eps * y2) = (eps * eps) * (y1 * y2) by ring,
        show eps * y3 * (eps * y4) = (eps * eps) * (y3 * y4) by ring]
      exact mul_div_mul_left _ _ (mul_ne_zero hε hε)
    rw [map_div₀, map_mul, map_mul, he1, he2, he3, he4, hcancel]
    have hden : res (y3 * y4) ≠ 0 := by
      rw [res_mul hy3 hy4, hr3, hr4, neg_mul_neg]
      exact mul_ne_zero (linForm_ne_zero A hB.ne') (linForm_ne_zero A' hB.ne')
    obtain ⟨hi, hr⟩ := isInt_div (hy1.mul hy2) (hy3.mul hy4) hden
    refine ⟨hi, ?_⟩
    rw [hr, res_mul hy1 hy2, res_mul hy3 hy4, hr1, hr2, hr3, hr4, neg_mul_neg, neg_mul_neg]
  unfold SymFun.vPieriCoeff SymFun.jackVPieriCoeff613
  simp only [map_prod]
  refine isInt_prod_res _ _ _ fun j _ => isInt_prod_res _ _ _ fun i hi => ?_
  have hij : i < j := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  exact key _ _ _ (Nat.sub_pos_of_lt hij)

/-- Proof of `knop_sahi1996_thm_6_3_jack_vertical_pieri` (`JackPieri.lean`), the vertical Pieri
formula for Jack functions. It is the residue of Macdonald's VI (6.24)(iv)
(`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds`) for a Macdonald family, and every Jack family
equals the residue family. -/
theorem knop_sahi1996_thm_6_3_jack_vertical_pieri_of_limit : knop_sahi1996_thm_6_3_jack_vertical_pieri := by
  intro P hP μ r hr
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  have hPQ : P = fun lam => resSym (Q lam) := jackP_unique hP (isJackP_limit hQ)
  subst hPQ
  have h := congrArg resSym (macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds Q hQ μ r hr)
  rw [resSym_mul (int_macP hQ μ) (intSym_eFun r), resSym_eFun, resSym_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  simp only [SymFun.vStrips, Finset.mem_filter] at hlam
  obtain ⟨_, hle, hv⟩ := hlam
  obtain ⟨hi, hres⟩ := vPieriCoeff_limit hle hv
  rw [resSym_smul hi (int_macP hQ lam), hres, SymFun.jackVPieriCoeff613_eq hle hv]

/-- `ι(h^U_λ(c) / h^L_λ(c))` is integral with residue `h^*_λ(c) / h_*^λ(c)`, for the Macdonald
hooks `h^U_λ(c) = 1 - q^{a(c)+1} t^{l(c)}` and `h^L_λ(c) = 1 - q^{a(c)} t^{l(c)+1}`, the factors of
`c'_λ(q, t)` and `c_λ(q, t)` of Macdonald VI (8.1), (8.1'). -/
theorem hookQuot_limit (lam : YoungDiagram) (c : ℕ × ℕ) :
    IsInt (ι (SymFun.macUpper macQ macT lam c / SymFun.macLower macQ macT lam c)) ∧
      res (ι (SymFun.macUpper macQ macT lam c / SymFun.macLower macQ macT lam c)) =
        SymFun.jackUpper (RatFunc.X : K) lam c / SymFun.jackLower (RatFunc.X : K) lam c := by
  obtain ⟨y, hy, hry, hey⟩ := iota_one_sub (lam.arm c + 1) (lam.leg c)
  obtain ⟨z, hz, hrz, hez⟩ := iota_one_sub (lam.arm c) (lam.leg c + 1)
  unfold SymFun.macUpper SymFun.macLower
  rw [map_div₀, hey, hez, mul_div_mul_left _ _ eps_ne_zero]
  have hz0 : res z ≠ 0 := by
    rw [hrz]
    exact neg_ne_zero.2 (linForm_ne_zero _ (Nat.succ_ne_zero _))
  obtain ⟨hi, hr⟩ := isInt_div hy hz hz0
  refine ⟨hi, ?_⟩
  rw [hr, hry, hrz, neg_div_neg_eq]
  unfold SymFun.jackUpper SymFun.jackLower
  push_cast
  ring

/-- The lower hook `h_*^λ(c) = l_λ(c) + 1 + a_λ(c) α` is nonzero in `ℚ(α)`, for every cell `c`. -/
theorem jackLower_ne_zero (lam : YoungDiagram) (c : ℕ × ℕ) :
    SymFun.jackLower (RatFunc.X : K) lam c ≠ 0 := by
  intro h
  apply linForm_ne_zero (lam.arm c) (Nat.succ_ne_zero (lam.leg c))
  unfold SymFun.jackLower at h
  push_cast
  linear_combination h

/-- **The Jack norm formula** `⟨J_λ, J_λ⟩_α = Π_{c ∈ λ} h^*_λ(c) h_*^λ(c)` (Stanley (1989),
Theorem 5.8, p. 97), the residue of Macdonald's norm formula VI (6.19)
(`MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds`). -/
theorem jackForm_jackJ_self_of_limit {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : SymFun.IsJackP jackAlpha P) (lam : YoungDiagram) :
    SymFun.jackForm jackAlpha (SymFun.jackJ jackAlpha P lam) (SymFun.jackJ jackAlpha P lam) =
      SymFun.jackNorm jackAlpha lam := by
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  have hPQ : P = fun lam => resSym (Q lam) := jackP_unique hP (isJackP_limit hQ)
  subst hPQ
  have hN := MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds Q hQ lam
  obtain ⟨_, hres⟩ := macForm_limit (int_macP hQ lam) (int_macP hQ lam)
  rw [hN, SymFun.macC, ← Finset.prod_div_distrib, map_prod] at hres
  rw [(isInt_prod_res _ _ _ fun c _ => hookQuot_limit lam c).2, Finset.prod_div_distrib] at hres
  have hc : SymFun.jackC (RatFunc.X : K) lam ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c _ => jackLower_ne_zero lam c
  unfold SymFun.jackJ SymFun.jackForm
  rw [SymFun.diagForm_smul_right, SymFun.diagForm_comm, SymFun.diagForm_smul_right,
    SymFun.diagForm_comm]
  change _ * (_ * SymFun.jackForm (RatFunc.X : K) _ _) = _
  rw [← hres, SymFun.jackNorm, Finset.prod_mul_distrib]
  change SymFun.jackC (RatFunc.X : K) lam * (SymFun.jackC (RatFunc.X : K) lam *
    ((∏ c ∈ lam.cells, SymFun.jackUpper (RatFunc.X : K) lam c) /
      SymFun.jackC (RatFunc.X : K) lam)) = _ * SymFun.jackC (RatFunc.X : K) lam
  field_simp

end JackLimit

end
