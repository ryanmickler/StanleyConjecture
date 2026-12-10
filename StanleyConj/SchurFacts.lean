import StanleyConj.KernelIdentity
import StanleyConj.Homogeneity

/-!
# Schur functions: the bialternant formula and orthonormality (Macdonald I (3.1), (4.8))

The library defines `SymFun.schur λ` as the Jacobi–Trudi determinant `det(h_{λ_i - i + j})`
(Macdonald I (3.4)). This file proves, over `ℚ`, the bialternant formula, the triangularity of
`s_λ` in the monomials and the orthonormality of the `s_λ` for the Hall scalar product. They are
used for the Pieri rule (`SchurPieri.lean`), for `P_λ(x; 0, 0) = s_λ` (`MacAtZero.lean`) and for
the Schur functions of the KTT files (`KTTDefs.lean`, `GenKTT.lean`, `GenKTTSchur.lean`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995).

In `N ≥ ℓ(λ)` variables:

* `SchurFacts.macdonald1995_i_eq_3_1_bialternant`: `a_{λ+δ} = s_λ(x) a_δ` (Macdonald I (3.1)),
  where `a_α = det(x_i^{α_j})` (`SchurFacts.alt`) and `δ = (N - 1, …, 1, 0)`;
* `SchurFacts.isDom_of_coeff_schur`, `SchurFacts.coeff_schur_self`: every monomial `x^d` of
  `s_λ(x)` is dominated by `λ` (`SymFun.IsDom`), and the coefficient of `x^λ` is `1`;
* `SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal` (Macdonald I (4.8)): `⟨s_λ, s_μ⟩ = δ_{λμ}`
  for the Hall scalar product.

Proof of the bialternant formula (Macdonald I (3.4), proof). Put `H(z) = Σ_m h_m(x) z^m` and
`Q_i(z) = Π_{k ≠ i} (1 - x_k z)`. At `q = t = 2` the functions `g_m(x; q, t)` of
`CauchyKernel.lean` are the `h_m` (`gFun_two_eq_hFun`), and `gSer_eq_prod` gives
`H(z) = Π_k (1 - x_k z)^{-1}`. So `H(z) Q_i(z) = (1 - x_i z)^{-1}`, and the coefficient of `z^m`
is `x_i^m = Σ_{k < N} c_{ik} h_{m-k}`, with `c_{ik}` the coefficient of `z^k` in `Q_i`. Hence
`(x_i^{α_j}) = C · (h_{α_j - k})_{k,j}` and `a_α = det C · det(h_{α_j - k})`. For
`α = λ + δ` the second determinant is `± s_λ` by reversing the rows; for `α = δ` it is the same
sign times `1`.

Proof of orthonormality. Let `N ≥ ℓ(λ), ℓ(μ)`. The Jacobi–Trudi determinant is
`s_λ = Σ_σ sign(σ) Π_i h_{λ_i - i + σ(i)}`, and `⟨h_{β_0} ⋯ h_{β_{N-1}}, f⟩` is the coefficient of
`x^β` in `f(x_1, …, x_N)` (`hallForm_prod_hFun`, the case `q = t` of Macdonald VI (2.11)). The
exponent `β_i = λ_i - i + σ(i)` has partial sums at least those of `λ`, with equality for all
lengths only for `σ = 1`, and the monomials of `s_μ` are dominated by `μ`. So `⟨s_λ, s_μ⟩ = 0`
unless `λ ≤ μ`, and `⟨s_λ, s_λ⟩` is the coefficient of `x^λ` in `s_λ`, which is `1`. Symmetry
of the form gives the remaining case.
-/

open MvPolynomial Finset SymFun

noncomputable section

namespace SchurFacts

/-! ## `q = t = 2`: the functions `g_m` are the `h_m` -/

theorem two_pow_ne_one (r : ℕ) (hr : 0 < r) : (2 : ℚ) ^ r ≠ 1 :=
  (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hr.ne').ne'

theorem gCoef_two (r : ℕ) (hr : 0 < r) : gCoef (2 : ℚ) 2 r = 1 :=
  div_self (sub_ne_zero.2 (two_pow_ne_one r hr).symm)

/-- At `q = t = 2`, the function `g_n(x; q, t)` of `CauchyKernel.lean` is the complete homogeneous
symmetric function `h_n`, for every `n`. For `q = t` the defining product (Macdonald VI (2.8),
p. 311) is `Π_i 1 / (1 - x_i y)`. -/
theorem gFun_two_eq_hFun (n : ℕ) : gFun (2 : ℚ) 2 n = hFun n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [gFun_zero, hFun]
    | succ n =>
      rw [gFun_succ, hFun]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [gCoef_two _ (by omega), one_smul, ih _ (by omega)]

theorem macWeight_two (ρ : PowType) : macWeight (2 : ℚ) 2 ρ = ρ.zee := by
  unfold macWeight
  rw [Finsupp.prod, Finset.prod_eq_one, mul_one]
  intro k _
  rw [div_self (sub_ne_zero.2 (two_pow_ne_one k k.pos).symm), one_pow]

theorem qbinCoef_two (k : ℕ) : qbinCoef (2 : ℚ) 2 k = 1 := by
  unfold qbinCoef
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← pow_succ', div_self (sub_ne_zero.2 (two_pow_ne_one (i + 1) (by omega)).symm)]

/-- **The duality of `h` and the monomials** (Macdonald I (4.5), p. 63, which is the case `q = t`
of VI (2.11)): for every `f` and every `β ∈ ℕ^N`, `⟨h_{β_0} ⋯ h_{β_{N-1}}, f⟩` is the coefficient
of `x^β` in `f(x_1, …, x_N)`. The book states it for `f = m_μ` and partitions `β`. -/
theorem hallForm_prod_hFun {N : ℕ} (β : Fin N → ℕ) (f : SymFun ℚ) :
    hallForm (∏ j, hFun (β j)) f = coeff (Finsupp.equivFunOnFinite.symm β) (toPoly N f) := by
  classical
  have hq : ∀ r : ℕ, 0 < r → (2 : ℚ) ^ r ≠ 1 := two_pow_ne_one
  unfold hallForm
  rw [diagForm_comm]
  unfold diagForm
  conv_rhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [show (monomial ρ (coeff ρ f) : SymFun ℚ) = coeff ρ f • pMon ρ by
      rw [pMon, smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul, ← macWeight_mul_coeff_gComp hq hq β ρ, macWeight_two]
  simp only [gComp, gFun_two_eq_hFun]
  ring

/-! ## `h_m` in `N` variables -/

variable {N : ℕ}

/-- `Q_i(z) = Π_{k ≠ i} (1 - x_k z)`. -/
def cq (N : ℕ) (i : Fin N) : PowerSeries (MvPolynomial (Fin N) ℚ) :=
  ∏ k ∈ univ.erase i, linSer (X k)

theorem gOneSer_two_mul (i : Fin N) : gOneSer (2 : ℚ) 2 i * linSer (X i) = 1 := by
  refine PowerSeries.ext fun k => ?_
  cases k with
  | zero =>
    rw [coeff_zero_mul_linSer]
    simp [gOneSer, qbinCoef_two]
  | succ k =>
    rw [coeff_succ_mul_linSer]
    simp only [gOneSer, PowerSeries.coeff_mk, qbinCoef_two, map_one, one_mul,
      PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    ring

theorem gSer_two_mul_cq (i : Fin N) : gSer (2 : ℚ) 2 N * cq N i = gOneSer 2 2 i := by
  rw [gSer_eq_prod two_pow_ne_one, cq, ← Finset.mul_prod_erase univ _ (mem_univ i), mul_assoc,
    ← prod_mul_distrib, prod_congr rfl fun j _ => gOneSer_two_mul j, prod_const_one, mul_one]

theorem coeff_prod_linSer_eq_zero (s : Finset (Fin N)) :
    ∀ k, s.card < k → PowerSeries.coeff k (∏ j ∈ s, linSer (X j : MvPolynomial (Fin N) ℚ)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k hk
    rw [prod_empty, PowerSeries.coeff_one, if_neg (by simp at hk; omega)]
  | @insert a s ha ih =>
    intro k hk
    rw [card_insert_of_notMem ha] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [prod_insert ha, mul_comm, coeff_succ_mul_linSer, ih (k + 1) (by omega), ih k (by omega),
      mul_zero, sub_zero]

/-- `c_{ik}`, the coefficient of `z^k` in `Q_i(z)`. -/
def cMat (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℚ) :=
  Matrix.of fun i k => PowerSeries.coeff (k : ℕ) (cq N i)

theorem toPoly_hInt_natCast (m : ℕ) : (toPoly N (hInt (m : ℤ)) : MvPolynomial (Fin N) ℚ) =
    toPoly N (hFun m) := by
  rw [hInt, if_neg (by omega), Int.toNat_natCast]

/-- `x_i^m = Σ_{k < N} c_{ik} h_{m-k}(x)`, from `H(z) Q_i(z) = (1 - x_i z)^{-1}`. -/
theorem X_pow_eq_sum (i : Fin N) (m : ℕ) :
    (X i : MvPolynomial (Fin N) ℚ) ^ m =
      ∑ k : Fin N, PowerSeries.coeff (k : ℕ) (cq N i) * toPoly N (hInt ((m : ℤ) - k)) := by
  have h1 : (X i : MvPolynomial (Fin N) ℚ) ^ m =
      PowerSeries.coeff m (cq N i * gSer (2 : ℚ) 2 N) := by
    rw [mul_comm, gSer_two_mul_cq]
    simp [gOneSer, qbinCoef_two]
  set g : ℕ → MvPolynomial (Fin N) ℚ :=
    fun k => PowerSeries.coeff k (cq N i) * toPoly N (hInt ((m : ℤ) - k)) with hg
  have hcard : (univ.erase i).card = N - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hNpos : 0 < N := Fin.pos i
  have hvan : ∀ k, (m < k ∨ N ≤ k) → g k = 0 := by
    intro k hk
    rcases hk with hk | hk
    · rw [hg]
      simp only
      rw [hInt_of_neg (by omega), map_zero, mul_zero]
    · rw [hg]
      simp only
      rw [cq, coeff_prod_linSer_eq_zero _ k (by omega), zero_mul]
  rw [h1, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (cq N i) * PowerSeries.coeff b (gSer (2 : ℚ) 2 N)) m]
  have h2 : ∀ k ∈ range m.succ, PowerSeries.coeff k (cq N i) *
      PowerSeries.coeff (m - k) (gSer (2 : ℚ) 2 N) = g k := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [hg]
    simp only
    rw [gSer, PowerSeries.coeff_mk, gx, gFun_two_eq_hFun, show ((m : ℤ) - k) = ((m - k : ℕ) : ℤ) by
      omega, toPoly_hInt_natCast]
  rw [sum_congr rfl h2, Fin.sum_univ_eq_sum_range (fun k => g k) N]
  have hsub1 : range m.succ ⊆ range (m + 1 + N) := range_subset_range.2 (by omega)
  have hsub2 : range N ⊆ range (m + 1 + N) := range_subset_range.2 (by omega)
  rw [sum_subset hsub1 fun k hk hk' => hvan k (Or.inl (by
      simp only [mem_range] at hk hk'; omega)),
    sum_subset hsub2 fun k hk hk' => hvan k (Or.inr (by simp only [mem_range] at hk'; omega))]

/-! ## The Jacobi–Trudi matrix of size `N` -/

/-- The empty partition has length `0`. -/
theorem length_bot : (⊥ : YoungDiagram).length = 0 := by
  by_contra hne
  have := YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne)
  exact YoungDiagram.notMem_bot _ this

/-- Every row of the empty partition has length `0`. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 :=
  YoungDiagram.rowLen_eq_zero_of_length_le (by rw [length_bot]; omega)

/-- The Schur function of the empty partition is `1`. -/
theorem schur_bot : (schur (⊥ : YoungDiagram) : SymFun ℚ) = 1 := by
  unfold schur
  have : IsEmpty (Fin (⊥ : YoungDiagram).length) := by rw [length_bot]; infer_instance
  exact Matrix.det_isEmpty

theorem hInt_zero : (hInt 0 : SymFun ℚ) = 1 := by
  rw [hInt, if_neg (lt_irrefl 0)]
  show hFun 0 = 1
  rw [hFun]

/-- `(h_{λ_i - i + j})_{i, j < N}`. -/
def jtMat (lam : YoungDiagram) (N : ℕ) : Matrix (Fin N) (Fin N) (SymFun ℚ) :=
  Matrix.of fun i j => hInt ((lam.rowLen i : ℤ) - i + j)

/-- The Jacobi–Trudi determinant of size `N ≥ ℓ(λ)` is `s_λ` (Macdonald I (3.4), which allows any
`n ≥ ℓ(λ)`). The rows `i ≥ ℓ(λ)` are `(h_{j - i})_j`, with `0` left of the diagonal and `1` on
it. -/
theorem det_jtMat (lam : YoungDiagram) {N : ℕ} (h : lam.length ≤ N) :
    (jtMat lam N).det = schur lam := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    have hrow : lam.rowLen N = 0 := YoungDiagram.rowLen_eq_zero_of_length_le hN
    rw [Matrix.det_succ_row _ (Fin.last N), Fin.sum_univ_castSucc, sum_eq_zero, zero_add]
    · have hsub : (jtMat lam (N + 1)).submatrix (Fin.last N).succAbove (Fin.last N).succAbove =
          jtMat lam N := by
        ext i j
        simp [jtMat, Fin.succAbove_last]
      have hent : jtMat lam (N + 1) (Fin.last N) (Fin.last N) = 1 := by
        simp only [jtMat, Matrix.of_apply, Fin.val_last, hrow]
        rw [show ((0 : ℕ) : ℤ) - N + N = 0 by ring, hInt_zero]
      rw [hsub, ih, hent, Fin.val_last, Even.neg_one_pow ⟨N, rfl⟩, one_mul, one_mul]
    · intro j _
      have hent : jtMat lam (N + 1) (Fin.last N) (Fin.castSucc j) = 0 := by
        simp only [jtMat, Matrix.of_apply, Fin.val_last, hrow, Fin.val_castSucc]
        exact hInt_of_neg (by have := j.isLt; omega)
      rw [hent, mul_zero, zero_mul]

/-! ## Alternants and the bialternant formula -/

/-- The alternant `a_α = det(x_i^{α_j})_{i, j < N}`. -/
def alt (N : ℕ) (α : Fin N → ℕ) : MvPolynomial (Fin N) ℚ :=
  (Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℚ) ^ (α j)).det

/-- `(h_{α_j - k}(x))_{k, j < N}`. -/
def hMat (N : ℕ) (α : Fin N → ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℚ) :=
  Matrix.of fun k j => toPoly N (hInt ((α j : ℤ) - k))

theorem alt_eq_det_mul (α : Fin N → ℕ) : alt N α = (cMat N).det * (hMat N α).det := by
  rw [alt, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply, X_pow_eq_sum i (α j)]
  rfl

theorem det_hMat_add_rho (lam : YoungDiagram) (h : lam.length ≤ N) :
    (hMat N fun j => lam.rowLen j + (N - 1 - j)).det =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : MvPolynomial (Fin N) ℚ) *
        toPoly N (schur lam) := by
  have e : (hMat N fun j => lam.rowLen j + (N - 1 - j)) =
      ((toPoly N).mapMatrix (jtMat lam N)).transpose.submatrix Fin.revPerm id := by
    refine Matrix.ext fun k j => ?_
    simp only [hMat, jtMat, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      AlgHom.mapMatrix_apply, Matrix.map_apply, id, Fin.revPerm_apply, Fin.val_rev]
    congr 2
    have := j.isLt
    have := k.isLt
    omega
  rw [e, Matrix.det_permute, Matrix.det_transpose, ← AlgHom.map_det, det_jtMat lam h]

/-- **The bialternant formula** (Macdonald I (3.1)): `a_{λ+δ} = s_λ(x) a_δ` in `N ≥ ℓ(λ)`
variables, with `a_α = det(x_i^{α_j})` and `δ = (N - 1, …, 1, 0)`. Macdonald defines `s_λ` by
(3.1) and proves the Jacobi–Trudi formula I (3.4). Here `s_λ` is defined by (3.4), so (3.1) is the
theorem, with `a_δ` multiplied out. The proof is the argument of Macdonald's proof of (3.4)
(module docstring). -/
theorem macdonald1995_i_eq_3_1_bialternant (lam : YoungDiagram) (h : lam.length ≤ N) :
    alt N (fun j => lam.rowLen j + (N - 1 - j)) =
      toPoly N (schur lam) * alt N (fun j => N - 1 - j) := by
  have hbot := det_hMat_add_rho (⊥ : YoungDiagram) (N := N) (by rw [length_bot]; omega)
  simp only [rowLen_bot, zero_add, schur_bot, map_one, mul_one] at hbot
  rw [alt_eq_det_mul, alt_eq_det_mul, det_hMat_add_rho lam h, hbot]
  ring

theorem alt_eq_sum (α : Fin N → ℕ) : alt N α = ∑ σ : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign σ : ℤ) : ℚ) •
      monomial (Finsupp.equivFunOnFinite.symm fun k => α (σ.symm k)) (1 : ℚ) := by
  rw [alt, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  congr 1
  simp only [Matrix.of_apply]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), C_1, one_mul]
  have h := Equiv.prod_comp σ (fun k => (X k : MvPolynomial (Fin N) ℚ) ^ α (σ.symm k))
  simp only [Equiv.symm_apply_apply] at h
  rw [h]
  rfl

/-- Every monomial of `a_α` is a rearrangement of `x^α`. -/
theorem exists_perm_of_coeff_alt_ne_zero {α : Fin N → ℕ} {d : Fin N →₀ ℕ}
    (h : coeff d (alt N α) ≠ 0) : ∃ w : Equiv.Perm (Fin N), ∀ i, d i = α (w i) := by
  rw [alt_eq_sum, coeff_sum] at h
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [coeff_smul, coeff_monomial] at hσ
  split_ifs at hσ with hexp
  · exact ⟨σ.symm, fun i => by rw [← hexp]; rfl⟩
  · simp at hσ

/-- For injective `α`, the coefficient of `x^α` in `a_α` is `1`. -/
theorem coeff_alt_self {α : Fin N → ℕ} (hα : Function.Injective α) :
    coeff (Finsupp.equivFunOnFinite.symm α) (alt N α) = 1 := by
  rw [alt_eq_sum, coeff_sum, sum_eq_single 1]
  · rw [coeff_smul, coeff_monomial, if_pos (by ext; rfl)]
    simp
  · intro σ _ hσ
    rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
    intro hexp
    apply hσ
    ext k
    have h1 : α (σ.symm (σ k)) = α (σ k) := DFunLike.congr_fun hexp (σ k)
    rw [Equiv.symm_apply_apply] at h1
    rw [Equiv.Perm.one_apply, ← hα h1]
  · intro h
    exact absurd (mem_univ _) h

/-- The constant with `Π_{i<j} (x_i - x_j) = vdConst N · a_δ`. -/
def vdConst (N : ℕ) : ℚ :=
  (∏ i : Fin N, ∏ _j ∈ Ioi i, (-1 : ℚ)) *
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℚ)

theorem vdConst_ne_zero : vdConst N ≠ 0 :=
  mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => prod_ne_zero_iff.2 fun _ _ =>
    neg_ne_zero.2 one_ne_zero) (Int.cast_ne_zero.2 (Units.ne_zero _))

theorem vandermondeProd_eq_alt :
    vandermondeProd N ℚ = C (vdConst N) * alt N (fun j => N - 1 - j) := by
  have h1 : alt N (fun j => N - 1 - j) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : MvPolynomial (Fin N) ℚ) *
        (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin N) ℚ)).det := by
    rw [← Matrix.det_permute']
    unfold alt
    congr 1
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Matrix.vandermonde_apply,
      Fin.revPerm_apply, Fin.val_rev]
    rw [show N - 1 - (j : ℕ) = N - ((j : ℕ) + 1) by omega]
  have hs : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : MvPolynomial (Fin N) ℚ) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : MvPolynomial (Fin N) ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [vandermondeProd_eq_mul_det, h1, vdConst, map_mul, map_intCast]
  simp only [map_prod, map_neg, map_one]
  linear_combination (-((∏ i : Fin N, ∏ _j ∈ Ioi i, (-1 : MvPolynomial (Fin N) ℚ)) *
    (Matrix.vandermonde fun i => (X i : MvPolynomial (Fin N) ℚ)).det)) * hs

/-! ## Triangularity of `s_λ` in the monomials -/

theorem rowLen_add_rho_injective (lam : YoungDiagram) :
    Function.Injective (fun j : Fin N => lam.rowLen j + (N - 1 - j)) := by
  intro a b hab
  simp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := lam.rowLen_anti a b (le_of_lt h)
    have h2 : (a : ℕ) < b := h
    have := b.isLt
    omega
  · have h1 := lam.rowLen_anti b a (le_of_lt h)
    have h2 : (b : ℕ) < a := h
    have := a.isLt
    omega

theorem coeff_vandermondeProd_mul_schur (lam : YoungDiagram) (h : lam.length ≤ N)
    (d : Fin N →₀ ℕ) :
    coeff d (vandermondeProd N ℚ * toPoly N (schur lam)) =
      vdConst N * coeff d (alt N fun j => lam.rowLen j + (N - 1 - j)) := by
  rw [vandermondeProd_eq_alt, mul_assoc, mul_comm (alt _ _), ← macdonald1995_i_eq_3_1_bialternant lam h, coeff_C_mul]

/-- Every monomial `x^d` of `s_λ(x_1, …, x_N)` is dominated by `λ`. This is the triangularity
`K_{λμ} = 0` unless `λ ≥ μ` of the Kostka matrix, Macdonald I (6.5), p. 101. -/
theorem isDom_of_coeff_schur (lam : YoungDiagram) (h : lam.length ≤ N) (d : Fin N →₀ ℕ)
    (hd : coeff d (toPoly N (schur lam : SymFun ℚ)) ≠ 0) : IsDom d (expVec lam N) := by
  refine isDom_of_coeff_ne_zero_of_vandermondeProd_mul (toPoly_isSymmetric N _) ?_ d hd
  intro d' hd'
  rw [coeff_vandermondeProd_mul_schur lam h] at hd'
  obtain ⟨w, hw⟩ := exists_perm_of_coeff_alt_ne_zero (right_ne_zero_of_mul hd')
  have hanti : Antitone (⇑(expVec lam N) + ⇑(rhoVec N)) :=
    (expVec_antitone lam).add rhoVec_antitone
  convert isDom_comp_perm_self hanti w using 1
  funext i
  rw [hw i]
  simp [expVec_apply', rhoVec_apply]

/-- The coefficient of `x^λ` in `s_λ(x_1, …, x_N)` is `1`, that is `K_{λλ} = 1`
(Macdonald I (6.5), p. 101). -/
theorem coeff_schur_self (lam : YoungDiagram) (h : lam.length ≤ N) :
    coeff (expVec lam N) (toPoly N (schur lam : SymFun ℚ)) = 1 := by
  have h1 := coeff_vandermondeProd_mul_of_isDom (D := toPoly N (schur lam)) (L := expVec lam N)
    (isDom_of_coeff_schur lam h)
  rw [coeff_vandermondeProd_mul_schur lam h, vandermondeProd_eq_alt, coeff_C_mul] at h1
  have e1 : coeff (expVec lam N + rhoVec N) (alt N fun j => lam.rowLen j + (N - 1 - j)) = 1 := by
    convert coeff_alt_self (rowLen_add_rho_injective lam (N := N)) using 2
    ext j
    simp [expVec_apply', rhoVec_apply]
  have e2 : coeff (rhoVec N) (alt N fun j => N - 1 - j) = 1 := by
    convert coeff_alt_self (α := fun j : Fin N => N - 1 - j) ?_ using 2
    · rfl
    intro a b hab
    simp only at hab
    exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
  rw [e1, e2] at h1
  simp only [mul_one] at h1
  exact (mul_right_eq_self₀.1 h1.symm).resolve_right vdConst_ne_zero

/-! ## Orthonormality: Macdonald I (4.8) -/

theorem diagForm_sum_smul_right' (w : PowType → ℚ) (f : SymFun ℚ) {ι : Type*} (s : Finset ι)
    (c : ι → ℚ) (g : ι → SymFun ℚ) :
    diagForm w f (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i * diagForm w f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, diagForm_zero_right]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, diagForm_add_right, diagForm_smul_right, ih]

theorem hallForm_comm (f g : SymFun ℚ) : hallForm f g = hallForm g f := diagForm_comm _ f g

theorem hallForm_sum_smul_left {ι : Type*} (s : Finset ι) (c : ι → ℚ) (f : ι → SymFun ℚ)
    (g : SymFun ℚ) : hallForm (∑ i ∈ s, c i • f i) g = ∑ i ∈ s, c i * hallForm (f i) g := by
  rw [hallForm_comm]
  unfold hallForm
  rw [diagForm_sum_smul_right']
  exact sum_congr rfl fun i _ => by rw [diagForm_comm]

theorem hallForm_zero_left (g : SymFun ℚ) : hallForm 0 g = 0 := by
  simp [hallForm, diagForm]

theorem hInt_natCast (m : ℕ) : (hInt (m : ℤ) : SymFun ℚ) = hFun m := by
  rw [hInt, if_neg (by omega), Int.toNat_natCast]

/-- The Leibniz expansion `s_λ = Σ_σ sign(σ) Π_i h_{λ_i - i + σ(i)}` of the Jacobi–Trudi
determinant of size `N ≥ ℓ(λ)` (Macdonald I (3.4)). -/
theorem schur_eq_sum (lam : YoungDiagram) {N : ℕ} (h : lam.length ≤ N) :
    (schur lam : SymFun ℚ) = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℚ) •
      ∏ i : Fin N, hInt ((lam.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)) := by
  rw [← det_jtMat lam h, ← Matrix.det_transpose, Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  rfl

/-- `0 + 1 + ⋯ + (k - 1) ≤ σ(0) + ⋯ + σ(k - 1)` for a permutation `σ` of `{0, …, N - 1}`. -/
theorem sum_initSeg_val_le_perm (σ : Equiv.Perm (Fin N)) {k : ℕ} (hk : k ≤ N) :
    ∑ i ∈ initSeg N k, (i : ℕ) ≤ ∑ i ∈ initSeg N k, (σ i : ℕ) := by
  have h := sum_le_sum_initSeg (L := ⇑(rhoVec N)) rhoVec_antitone
    ((initSeg N k).map σ.toEmbedding)
  rw [sum_map, card_map, card_initSeg hk] at h
  have e1 : ∑ i ∈ initSeg N k, rhoVec N (σ.toEmbedding i) + ∑ i ∈ initSeg N k, (σ i : ℕ) =
      ∑ _i ∈ initSeg N k, (N - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Equiv.toEmbedding_apply, rhoVec_apply]
    have := (σ i).isLt
    omega
  have e2 : ∑ i ∈ initSeg N k, rhoVec N i + ∑ i ∈ initSeg N k, (i : ℕ) =
      ∑ _i ∈ initSeg N k, (N - 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [rhoVec_apply]
    have := i.isLt
    omega
  omega

/-- A term `Π_i h_{λ_i - i + σ(i)}` of the Jacobi–Trudi expansion of `s_λ` pairs to `0` with
`s_μ` unless `λ ≤ μ` in dominance order; if moreover `μ ≤ λ`, it pairs to `0` unless
`σ = 1`. -/
theorem pair_term_ne_zero (lam μ : YoungDiagram) {N : ℕ} (hμ : μ.length ≤ N)
    (σ : Equiv.Perm (Fin N))
    (hne : hallForm (∏ i : Fin N, (hInt ((lam.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)) : SymFun ℚ))
      (schur μ) ≠ 0) :
    (∀ k ≤ N, ∑ i ∈ initSeg N k, lam.rowLen i ≤ ∑ i ∈ initSeg N k, μ.rowLen i) ∧
      ((∀ k ≤ N, ∑ i ∈ initSeg N k, μ.rowLen i ≤ ∑ i ∈ initSeg N k, lam.rowLen i) →
        σ = 1) := by
  have hnn : ∀ i : Fin N, 0 ≤ (lam.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ) := by
    intro i
    by_contra hneg
    push_neg at hneg
    apply hne
    rw [prod_eq_zero (mem_univ i) (hInt_of_neg hneg), hallForm_zero_left]
  set β : Fin N → ℕ := fun i => ((lam.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)).toNat with hβ
  have hprod : ∏ i : Fin N, hInt ((lam.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)) =
      ∏ i, (hFun (β i) : SymFun ℚ) := by
    refine prod_congr rfl fun i _ => ?_
    rw [hInt, if_neg (not_lt.2 (hnn i))]
  rw [hprod, hallForm_prod_hFun] at hne
  have hdom := isDom_of_coeff_schur μ hμ _ hne
  have hβ' : ∀ i, (β i : ℤ) = lam.rowLen i - i + ((σ i : ℕ) : ℤ) :=
    fun i => Int.toNat_of_nonneg (hnn i)
  have hsumβ : ∀ k, (∑ i ∈ initSeg N k, (β i : ℤ)) = ∑ i ∈ initSeg N k, (lam.rowLen i : ℤ) +
      (∑ i ∈ initSeg N k, ((σ i : ℕ) : ℤ) - ∑ i ∈ initSeg N k, ((i : ℕ) : ℤ)) := by
    intro k
    rw [sum_congr rfl fun i _ => hβ' i, sum_add_distrib, sum_sub_distrib]
    ring
  have hle : ∀ k ≤ N, ∑ i ∈ initSeg N k, β i ≤ ∑ i ∈ initSeg N k, μ.rowLen i := by
    intro k hk
    have := hdom.sum_initSeg_le hk
    simpa [expVec_apply'] using this
  refine ⟨fun k hk => ?_, fun hrev => ?_⟩
  · have h1 := hle k hk
    have h2 := sum_initSeg_val_le_perm σ hk
    have h3 := hsumβ k
    zify at h1 h2 ⊢
    linarith
  · have heq : ∀ k ≤ N, ∑ i ∈ initSeg N k, (σ i : ℕ) = ∑ i ∈ initSeg N k, (i : ℕ) := by
      intro k hk
      have h1 := hle k hk
      have h2 := sum_initSeg_val_le_perm σ hk
      have h3 := hsumβ k
      have h4 := hrev k hk
      zify at h1 h2 h4 ⊢
      linarith
    have hfun := eq_of_sum_initSeg_eq (e := fun i => (σ i : ℕ)) (D := fun i => (i : ℕ)) heq
    ext i
    exact congrFun hfun i

/-- `⟨s_λ, s_μ⟩ = Σ_σ sign(σ) ⟨Π_i h_{λ_i - i + σ(i)}, s_μ⟩`. -/
theorem hallForm_schur_eq_sum (lam μ : YoungDiagram) {N : ℕ} (hlam : lam.length ≤ N) :
    hallForm (schur lam : SymFun ℚ) (schur μ) = ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        hallForm (∏ i : Fin N, (hInt ((lam.rowLen i : ℤ) - i + ((σ i : ℕ) : ℤ)) : SymFun ℚ))
          (schur μ) := by
  rw [schur_eq_sum lam hlam, hallForm_sum_smul_left]

theorem hallForm_schur_eq_zero (lam μ : YoungDiagram) {N : ℕ} (hlam : lam.length ≤ N)
    (hμ : μ.length ≤ N)
    (h : ¬ ∀ k ≤ N, ∑ i ∈ initSeg N k, lam.rowLen i ≤ ∑ i ∈ initSeg N k, μ.rowLen i) :
    hallForm (schur lam : SymFun ℚ) (schur μ) = 0 := by
  rw [hallForm_schur_eq_sum lam μ hlam]
  refine sum_eq_zero fun σ _ => ?_
  by_contra hne
  exact h (pair_term_ne_zero lam μ hμ σ (right_ne_zero_of_mul hne)).1

theorem hallForm_schur_self (lam : YoungDiagram) {N : ℕ} (hlam : lam.length ≤ N) :
    hallForm (schur lam : SymFun ℚ) (schur lam) = 1 := by
  rw [hallForm_schur_eq_sum lam lam hlam, sum_eq_single 1]
  · have hprod : ∏ i : Fin N, (hInt ((lam.rowLen i : ℤ) - i +
        (((1 : Equiv.Perm (Fin N)) i : ℕ) : ℤ)) : SymFun ℚ) =
          ∏ i : Fin N, (hFun (lam.rowLen i) : SymFun ℚ) := by
      refine prod_congr rfl fun i _ => ?_
      rw [Equiv.Perm.one_apply, sub_add_cancel, hInt_natCast]
    rw [hprod, hallForm_prod_hFun, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
    exact coeff_schur_self lam hlam
  · intro σ _ hσ
    by_contra hne
    exact hσ ((pair_term_ne_zero lam lam hlam σ (right_ne_zero_of_mul hne)).2
      (fun k _ => le_refl _))
  · intro h
    exact absurd (mem_univ _) h

theorem eq_of_partial_sums {lam μ : YoungDiagram} {N : ℕ} (hlam : lam.length ≤ N)
    (hμ : μ.length ≤ N)
    (h1 : ∀ k ≤ N, ∑ i ∈ initSeg N k, lam.rowLen i ≤ ∑ i ∈ initSeg N k, μ.rowLen i)
    (h2 : ∀ k ≤ N, ∑ i ∈ initSeg N k, μ.rowLen i ≤ ∑ i ∈ initSeg N k, lam.rowLen i) :
    lam = μ := by
  apply YoungDiagram.expVec_injOn hlam hμ
  have hfun := eq_of_sum_initSeg_eq (e := fun i : Fin N => lam.rowLen i)
    (D := fun i => μ.rowLen i) (fun k hk => le_antisymm (h1 k hk) (h2 k hk))
  ext i
  exact congrFun hfun i

open Classical in
/-- **Orthonormality** (Macdonald I (4.8)): `⟨s_λ, s_μ⟩ = δ_{λμ}` for the Hall scalar product.
The printed statement, with `s_λ` the Jacobi–Trudi determinant. Proved from the Jacobi–Trudi
expansion, the duality `hallForm_prod_hFun` and the triangularity `isDom_of_coeff_schur` (module
docstring), not by Macdonald's route through the Cauchy identity. -/
theorem macdonald1995_i_eq_4_8_schur_orthonormal (lam μ : YoungDiagram) :
    hallForm (schur lam : SymFun ℚ) (schur μ) = if lam = μ then 1 else 0 := by
  have hlam : lam.length ≤ lam.size + μ.size :=
    (YoungDiagram.length_le_size lam).trans (Nat.le_add_right _ _)
  have hμ : μ.length ≤ lam.size + μ.size :=
    (YoungDiagram.length_le_size μ).trans (Nat.le_add_left _ _)
  by_cases heq : lam = μ
  · subst heq
    rw [if_pos rfl]
    exact hallForm_schur_self lam hlam
  · rw [if_neg heq]
    by_cases h1 : ∀ k ≤ lam.size + μ.size,
        ∑ i ∈ initSeg (lam.size + μ.size) k, lam.rowLen i ≤
          ∑ i ∈ initSeg (lam.size + μ.size) k, μ.rowLen i
    · have h2 : ¬ ∀ k ≤ lam.size + μ.size,
          ∑ i ∈ initSeg (lam.size + μ.size) k, μ.rowLen i ≤
            ∑ i ∈ initSeg (lam.size + μ.size) k, lam.rowLen i :=
        fun h2 => heq (eq_of_partial_sums hlam hμ h1 h2)
      rw [hallForm_comm]
      exact hallForm_schur_eq_zero μ lam hμ hlam h2
    · exact hallForm_schur_eq_zero lam μ hlam hμ h1

end SchurFacts
