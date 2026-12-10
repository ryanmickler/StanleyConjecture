import StanleyConj.KnopInterp
import StanleyConj.MacdonaldExists

/-!
# (K1): the top homogeneous part of `J#_μ`

Proof of `MacCongruence.bendali_daddario_2404_03904v2_thm_4_1_shifted_mac_top_part` (stated and proved in `MacShiftLaurentMain.lean`), as
`KnopTopPart.shiftedMacJ_top_holds`, with the same statement: for the Macdonald family `P` and the
integral shifted Macdonald functions `J#`, the homogeneous component of degree `|μ|` of `J#_μ` is
`J_μ = c_μ P_μ`. No result is left as `sorry`.

Notation as in `KnopInterp.lean`: `n + 1` variables `z_0, …, z_n` (Knop's `z_1, …, z_n`), Knop's
symmetric interpolation polynomial `P^K_λ = KnopInterp.P q t λ` (Theorem 2.4 (b)), its points
`λ̄_i = q^{λ_i} t^{-i}` for a partition `λ`, the Hecke operators `H_i`, `H̄_i`, Knop's `ξ_i^{-1}`
(`xiInv`) and `Ξ_i` (`Xi`). Macdonald's `D_n^1` is `SymFun.macD n 1`, and `T_{u, x_j}` is
`SymFun.shiftOp u {j}`. Theorem, corollary and lemma numbers refer to F. Knop, *Symmetric and
non-symmetric quantum Capelli polynomials*, Comment. Math. Helv. 72 (1997) 84–100,
arXiv:q-alg/9603028v1, as in `KnopInterp.lean`.

**Sources.**
* H. Ben Dali and M. D'Adderio, *Macdonald characters from a new formula for Macdonald
  polynomials*, arXiv:2404.03904v2, Theorem 4.1 (attributed there to Okounkov, see also Knop and
  Sahi), last sentence: the statement proved here.
* F. Knop, arXiv:q-alg/9603028v1 (the reference above): Theorem 2.3, Theorem 2.4 (b), Corollary 3.8,
  Theorem 3.9, and the steps of the proof of Theorem 2.3.
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (3.10), p. 317,
  VI (4.6), p. 322, VI (4.14)(iv), p. 324.

## Route

By the bridge `toPoly_shiftedMacJ_eq_smul_P`, `φ_{n+1}(J#_μ) = s · P^K_μ(Y)` for `|μ| = n + 1`,
with `s = J#_μ(q^μ) / P^K_μ(μ̄)`. Two facts finish the proof.

(ii) **The value `P^K_μ(μ̄)`** (`eval_P_ydFun`): `P^K_μ(μ̄) = u_μ c'_μ`, with
`u_μ = (-1)^{|μ|} q^{n(μ')} t^{-2n(μ)}` and `c'_μ = Π_{c ∈ μ} (1 - q^{a(c)+1} t^{l(c)})`, so
`s = u_μ j_μ / (u_μ c'_μ) = c_μ` (`bridge_scalar_eq_macC`). Here the value `J#_μ(q^μ)`
(`shiftedEval`) is `u_μ j_μ` by the normalization `IsShiftedMacJ.diag`, with
`j_μ = Π_{c ∈ μ} (1 - q^{a(c)+1} t^{l(c)}) (1 - q^{a(c)} t^{l(c)+1})` (`macNorm`).
The proof uses the two steps of Knop's proof of Theorem 2.3. For a partition `λ = (λ°, 0)` with
`λ_n = 0` and `λ°` its first `n - 1` parts, `P^K_λ(z', t^{-n+1}) = P^K_{λ°}(z')`
(`restr_P_snoc`). For a partition `λ` with `n` nonzero parts,
`P^K_λ = q^{|λ| - n} Π_i (z_i - t^{-n+1}) P^K_{λ - (1^n)}(z / q)` (`P_eq_prod_mul`). Induction
gives `P^K_λ(λ̄) = Π_{(i, j) ∈ λ} q^{a} (q^{a+1} t^{-i} - t^{-i-l})`, `a = λ_i - j - 1`,
`l = λ'_j - i - 1` (`eval_P_self`), which is `u_λ c'_λ` (`evalProd_ydFun`). This route needs
neither the `E_λ` nor Knop's Lemma 3.10 and Theorem 3.11.

(i) **The top part** (`knop_q_alg_9603028v1_thm_3_9_top_part_sym_interp`): the homogeneous component of degree
`|μ| = n + 1` of `P^K_μ(z_0, …, z_n)` is `P_μ(z_0, …, z_n; q, t)`.
* `Σ_i Ξ_i` is multiplication by `Σ_i λ̄_i^{-1}` on `𝒫_λ` (`sum_Xi_of_mem_orbitSpace`, Knop's
  Corollary 3.8 for `p = e_1`), and the component of degree `d` of `Ξ_i f` is `ξ_i^{-1}` of the
  component of degree `d` of `f` when `deg f ≤ d` (`homogeneousComponent_Xi`).
* **Coset identity** (`sum_xiInv_of_isSymmetric`): on symmetric polynomials in `n + 1` variables,
  `Σ_i ξ_i^{-1} = t^n D_{n+1}^1(q^{-1}, t^{-1})`. On a symmetric `F`, `H_i F = t F` and
  `Δ F = T_{q^{-1}, x_n} F`, so `Σ_i ξ_i^{-1} F = R_n g` with `R_k = Σ_{a ≤ k} t^a H̄_a ⋯ H̄_{k-1}`
  and `g = T_{q^{-1}, x_n} F`. For `h` invariant under the permutations of `z_0, …, z_{k-1}`,
  `V_k R_k h = t^k Σ_{j ≤ k} (T_{t^{-1}, x_j} V_k) · (j k) h`, where `V_k` is the Vandermonde
  product of `z_0, …, z_k` (`Vk_mul_Rop`, induction on `k` with
  `(z_k - z_{k+1}) H̄_k h = (z_k - t z_{k+1}) s_k h + (t - 1) z_{k+1} h`). The coefficient of `h`
  in the induction step is identified from the case `h = 1` (`Xp_eq`) and from
  `Σ_{j ≤ m} T_{u, x_j} V_m = (Σ_{i ≤ m} u^i) V_m` (`sum_shiftOp_Vk`), the eigenvalue of `D_{m+1}^1`
  on `1` (Macdonald VI (3.10), `macdonald1995_vi_eq_3_10_macd_one_eigenvalue`).
* Hence `t^n D_{n+1}^1(q^{-1}, t^{-1}) top(P^K_μ) = (Σ_i μ̄_i^{-1}) top(P^K_μ)` (`top_P_eigen`).
  Applying the inversion `ι : q ↦ q^{-1}, t ↦ t^{-1}` to the coefficients turns this into
  `D_{n+1}^1(q, t) G = (Σ_i q^{μ_i} t^{n-i}) G`. In `|μ|` variables, an eigenvector of `D_{|μ|}^1`
  on `Λ^{|μ|}` with this eigenvalue and coefficient `1` at `m_μ` is `P_μ` (`eq_P_of_macE`:
  self-adjointness `macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity`, distinct eigenvalues `macdonald1995_vi_sec_3_eigenvalues_distinct`, the `P_ν` span
  `Λ^{|μ|}`, anisotropy `macForm_anisotropic`). Then `P_μ(q^{-1}, t^{-1}) = P_μ(q, t)`
  (Macdonald VI (4.14)(iv), `macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion`) removes `ι`.

Assembly (`shiftedMacJ_top_holds`): compare components of degree `|μ|` in the bridge, and use the
injectivity of `toPoly (n + 1)` on homogeneous elements of degree `n + 1`. For `|μ| = 0` both
sides are `1`.
-/

open MvPolynomial

noncomputable section

namespace KnopTopPart

open KnopInterp

variable {K : Type*} [Field K]

/-! ## The value `P^K_λ(λ̄)` -/

section Evaluation

variable {m : ℕ}

/-- `λ'_j = #{k : j < λ_k}`, the length of column `j` of `λ` (columns from `0`). -/
def colLenF (lam : Fin m → ℕ) (j : ℕ) : ℕ := ∑ k, if j < lam k then 1 else 0

/-- The factor of the cell `(i, j)` in `P^K_λ(λ̄)`:
`q^{λ_i - j - 1} (q^{λ_i - j} t^{-i} - t^{1 - λ'_j})`. -/
def cellFac (q t : K) (lam : Fin m → ℕ) (i : Fin m) (j : ℕ) : K :=
  q ^ (lam i - j - 1) * (q ^ (lam i - j) * t ^ (-((i : ℕ) : ℤ)) - t ^ (1 - (colLenF lam j : ℤ)))

/-- `Π_{(i, j) ∈ λ}` of the cell factors `cellFac`. -/
def evalProd (q t : K) (lam : Fin m → ℕ) : K :=
  ∏ i, ∏ j ∈ Finset.range (lam i), cellFac q t lam i j

theorem colLenF_snoc_zero (lam' : Fin m → ℕ) (j : ℕ) :
    colLenF (Fin.snoc lam' 0 : Fin (m + 1) → ℕ) j = colLenF lam' j := by
  rw [colLenF, colLenF, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.not_lt_zero, if_false, add_zero]

theorem colLenF_sub_one (lam : Fin m → ℕ) (j : ℕ) :
    colLenF (fun i => lam i - 1) j = colLenF lam (j + 1) := by
  unfold colLenF
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  by_cases h : j + 1 < lam k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem colLenF_zero_of_pos {lam : Fin m → ℕ} (h : ∀ i, lam i ≠ 0) : colLenF lam 0 = m := by
  unfold colLenF
  rw [Finset.sum_congr rfl fun k _ => if_pos (Nat.pos_of_ne_zero (h k)), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem evalProd_snoc_zero (q t : K) (lam' : Fin m → ℕ) :
    evalProd q t (Fin.snoc lam' 0 : Fin (m + 1) → ℕ) = evalProd q t lam' := by
  unfold evalProd
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Finset.range_zero, Finset.prod_empty, mul_one, Fin.snoc_castSucc]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [cellFac, Fin.snoc_castSucc, colLenF_snoc_zero, Fin.coe_castSucc]

/-- Removing the first column: for `λ` with `m + 1` nonzero parts,
`evalProd λ = Π_i q^{λ_i - 1} (q^{λ_i} t^{-i} - t^{-m}) · evalProd (λ - (1^{m+1}))`. -/
theorem evalProd_sub_one (q t : K) {lam : Fin (m + 1) → ℕ} (h : ∀ i, lam i ≠ 0) :
    evalProd q t lam = (∏ i : Fin (m + 1),
        q ^ (lam i - 1) * (q ^ lam i * t ^ (-((i : ℕ) : ℤ)) - cst t m)) *
      evalProd q t (fun i => lam i - 1) := by
  unfold evalProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (h i)
  rw [ha, Finset.prod_range_succ', show a.succ - 1 = a from rfl]
  refine (mul_comm _ _).trans ?_
  congr 1
  · simp only [cellFac, colLenF_zero_of_pos h, cst, ha]
    congr 2
    push_cast
    ring_nf
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [cellFac, colLenF_sub_one]
    rw [show lam i - (j + 1) - 1 = lam i - 1 - j - 1 by omega,
      show lam i - (j + 1) = lam i - 1 - j by omega]

/-- For generic `q`, `t`: `P^K_λ(z', t^{-m}) = P^K_{λ°}(z')` for a partition `λ = (λ°, 0)` with
`m + 1` parts, `λ°` its first `m` parts. -/
theorem restr_P_snoc {q t : K} (hg : Generic q t) {lam : Fin (m + 1) → ℕ} (hlam : Antitone lam)
    (hl : lam (Fin.last m) = 0) :
    restr (cst t m) (P q t lam) = P q t (fun i => lam i.castSucc) := by
  have hsz : size (fun i => lam i.castSucc) = size lam := by
    rw [← size_snoc_zero, snoc_init_eq hl]
  have hdeg : (P q t lam).totalDegree ≤ size (fun i => lam i.castSucc) :=
    hsz ▸ totalDegree_P_le hg lam
  refine knop_q_alg_9603028v1_thm_2_4_b_sym_interp_unique hg (antitone_castSucc hlam) (isSymmetric_restr _ (isSymmetric_P hg lam))
    ((totalDegree_restr_le _ _).trans hdeg) (fun mu' hmu' hsz' hne => ?_) ?_
  · rw [eval_restr, cst, ← bar_snoc_zero]
    refine eval_P_eq_zero hg (antitone_snoc_zero hmu') (by rw [size_snoc_zero]; omega) ?_
    intro h'
    apply hne
    rw [← snoc_init_eq hl] at h'
    simpa [Fin.init_snoc] using congrArg Fin.init h'
  · rw [coeff_restr _ _ hdeg, snoc_init_eq hl, coeff_P_self hg hlam]

/-- For a partition `λ` with `m + 1` nonzero parts,
`P^K_λ = q^{|λ| - m - 1} Π_i (z_i - t^{-m}) P^K_{λ - (1^{m+1})}(z / q)`. -/
theorem P_eq_prod_mul {q t : K} (hg : Generic q t) {lam : Fin (m + 1) → ℕ} (hlam : Antitone lam)
    (hpos : ∀ i, lam i ≠ 0) :
    P q t lam = (q ^ size (fun i => lam i - 1)) • ((∏ i, (X i - C (cst t m))) *
      MacCongruence.ShiftedInterp.affineSubst (m + 1) q⁻¹ 0 (P q t (fun i => lam i - 1))) := by
  set lamm : Fin (m + 1) → ℕ := fun i => lam i - 1
  have hlamm : Antitone lamm := fun a b hab => Nat.sub_le_sub_right (hlam hab) 1
  have hszm : size lamm + (m + 1) = size lam := by
    have e : ∑ i : Fin (m + 1), (lamm i + 1) = ∑ i, lam i :=
      Finset.sum_congr rfl fun i _ => by have := hpos i; simp only [lamm]; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at e
    exact e
  set H := MacCongruence.ShiftedInterp.affineSubst (m + 1) q⁻¹ 0 (P q t lamm)
  have hHs : H.IsSymmetric :=
    MacCongruence.ShiftedInterp.isSymmetric_affineSubst _ _ _ (isSymmetric_P hg lamm)
  have hHd : H.totalDegree ≤ size lamm :=
    (MacCongruence.ShiftedInterp.totalDegree_affineSubst_le _ _ _ _).trans (totalDegree_P_le hg _)
  have hprods : (∏ i, (X i - C (cst t m)) : MvPolynomial (Fin (m + 1)) K).IsSymmetric := by
    intro σ
    rw [map_prod]
    simp only [map_sub, rename_X, rename_C]
    exact Equiv.prod_comp σ (fun i => (X i - C (cst t m) : MvPolynomial (Fin (m + 1)) K))
  have hprodd : (∏ i, (X i - C (cst t m)) : MvPolynomial (Fin (m + 1)) K).totalDegree ≤
      m + 1 := by
    refine (totalDegree_finset_prod _ _).trans ?_
    calc ∑ i, (X i - C (cst t m) : MvPolynomial (Fin (m + 1)) K).totalDegree
        ≤ ∑ _i : Fin (m + 1), 1 := Finset.sum_le_sum fun i _ => totalDegree_X_sub_C_le i _
      _ = m + 1 := by simp
  symm
  refine knop_q_alg_9603028v1_thm_2_4_b_sym_interp_unique hg hlam ((hprods.mul hHs).smul _)
    ((totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans (by omega)))
    (fun mu hmu hsz hne => ?_) ?_
  · rw [eval_smul', eval_mul]
    by_cases hml : mu (Fin.last m) = 0
    · rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ (Fin.last m)) (by
        simp [bar_last_of_eq_zero q t hml]), zero_mul, mul_zero]
    · have hmpos := ne_zero_of_antitone hmu hml
      set mum : Fin (m + 1) → ℕ := fun i => mu i - 1
      have hmum : Antitone mum := fun a b hab => Nat.sub_le_sub_right (hmu hab) 1
      have hszm' : size mum + (m + 1) = size mu := by
        have e : ∑ i : Fin (m + 1), (mum i + 1) = ∑ i, mu i :=
          Finset.sum_congr rfl fun i _ => by have := hmpos i; simp only [mum]; omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one] at e
        exact e
      have hbar : (fun i => q⁻¹ * bar q t mu i + 0) = bar q t mum := by
        funext i
        rw [bar_of_antitone q t hmu, bar_of_antitone q t hmum, add_zero]
        obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hmpos i)
        simp only [mum, ha, Nat.succ_sub_one, pow_succ]
        field_simp [hg.q_ne_zero]
      rw [MacCongruence.ShiftedInterp.eval_affineSubst, hbar, eval_P_eq_zero hg hmum (by omega),
        mul_zero, mul_zero]
      intro h'
      apply hne
      funext i
      have := congrFun h' i
      have h1 := hmpos i
      have h2 := hpos i
      simp only [mum, lamm] at this
      omega
  · rw [coeff_smul, coeff_prod_X_sub_C_mul (cst t m) H Finset.univ lam
      (fun i _ => Nat.one_le_iff_ne_zero.mpr (hpos i)) (by simp; omega)]
    simp only [Finset.mem_univ, if_true]
    rw [coeff_affineSubst, coeff_P_self hg hlamm, mul_one, smul_eq_mul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ hg.q_ne_zero)]

/-- **The value `P^K_λ(λ̄)`.** For generic `q`, `t` and a partition `λ` with `m` parts (some may
be `0`), `P^K_λ(λ̄) = Π_{(i, j) ∈ λ} q^{λ_i - j - 1} (q^{λ_i - j} t^{-i} - t^{1 - λ'_j})`. -/
theorem eval_P_self {q t : K} (hg : Generic q t) :
    ∀ (m : ℕ) (lam : Fin m → ℕ), Antitone lam →
      eval (bar q t lam) (P q t lam) = evalProd q t lam := by
  intro m
  induction m with
  | zero =>
    intro lam hlam
    have h1 := coeff_P_self hg hlam
    rw [eq_C_of_isEmpty (P q t lam), Subsingleton.elim (mono lam) 0, coeff_C, if_pos rfl] at h1
    rw [eq_C_of_isEmpty (P q t lam), h1, eval_C]
    simp [evalProd]
  | succ m ih =>
    suffices hd : ∀ (d : ℕ) (lam : Fin (m + 1) → ℕ), Antitone lam → size lam = d →
        eval (bar q t lam) (P q t lam) = evalProd q t lam from fun lam hl => hd _ lam hl rfl
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro lam hlam hd
      by_cases hlast : lam (Fin.last m) = 0
      · set lam' : Fin m → ℕ := fun i => lam i.castSucc
        have hb : bar q t lam = Fin.snoc (α := fun _ => K) (bar q t lam') (cst t m) := by
          rw [← snoc_init_eq hlast, bar_snoc_zero]
          rfl
        rw [hb, ← eval_restr, restr_P_snoc hg hlam hlast, ih lam' (antitone_castSucc hlam),
          ← evalProd_snoc_zero q t lam', snoc_init_eq hlast]
      · have hpos := ne_zero_of_antitone hlam hlast
        set lamm : Fin (m + 1) → ℕ := fun i => lam i - 1
        have hlamm : Antitone lamm := fun a b hab => Nat.sub_le_sub_right (hlam hab) 1
        have hszm : size lamm + (m + 1) = size lam := by
          have e : ∑ i : Fin (m + 1), (lamm i + 1) = ∑ i, lam i :=
            Finset.sum_congr rfl fun i _ => by have := hpos i; simp only [lamm]; omega
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one] at e
          exact e
        have hbar : (fun i => q⁻¹ * bar q t lam i + 0) = bar q t lamm := by
          funext i
          rw [bar_of_antitone q t hlam, bar_of_antitone q t hlamm, add_zero]
          obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hpos i)
          simp only [lamm, ha, Nat.succ_sub_one, pow_succ]
          field_simp [hg.q_ne_zero]
        rw [P_eq_prod_mul hg hlam hpos, eval_smul', eval_mul,
          MacCongruence.ShiftedInterp.eval_affineSubst, hbar,
          ihd (size lamm) (by omega) lamm hlamm rfl, evalProd_sub_one q t hpos, map_prod,
          ← mul_assoc]
        congr 1
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_sub, eval_X, eval_C, bar_of_antitone q t hlam]

end Evaluation

/-! ## The value `P_μ(μ̄)` in terms of hooks -/

section Hooks

open MacCongruence SymFun

/-- `Π_{c ∈ μ} f(c) = Π_{i < ℓ(μ)} Π_{j < μ_i} f(i, j)`. -/
theorem prod_cells {M : Type*} [CommMonoid M] (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∏ c ∈ μ.cells, f c =
      ∏ i ∈ Finset.range μ.length, ∏ j ∈ Finset.range (μ.rowLen i), f (i, j) :=
  Finset.prod_finset_product _ _ _ fun p => by
    rw [YoungDiagram.mem_cells, Finset.mem_range, Finset.mem_range]
    exact ⟨fun hc => ⟨lt_length_of_mem hc, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩,
      fun hc => YoungDiagram.mem_iff_lt_rowLen.mpr hc.2⟩

/-- `Σ_{c ∈ ν} a_ν(c) = n(ν')`. -/
theorem sum_arm_eq_nPart_transpose (ν : YoungDiagram) :
    ∑ c ∈ ν.cells, ν.arm c = nPart ν.transpose := by
  rw [sum_cells, nPart_transpose]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.choose_two_right, ← Finset.sum_range_id, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  simp only [YoungDiagram.arm]
  omega

/-- `Σ_{c ∈ μ} l_μ(c) = n(μ)`. -/
theorem legSum_eq_nPart (μ : YoungDiagram) : μ.legSum = nPart μ := by
  have h := YoungDiagram.sum_arm_eq_legSum_transpose μ.transpose
  rw [YoungDiagram.transpose_transpose, sum_arm_eq_nPart_transpose,
    YoungDiagram.transpose_transpose] at h
  exact h.symm

theorem colLenF_ydFun {N : ℕ} {μ : YoungDiagram} (h : μ.length ≤ N) (j : ℕ) :
    colLenF (ydFun N μ) j = μ.colLen j := by
  have hc : μ.colLen j ≤ N := (μ.colLen_anti 0 j (Nat.zero_le j)).trans h
  show (∑ k : Fin N, if j < μ.rowLen k then 1 else 0) = μ.colLen j
  rw [Fin.sum_univ_eq_sum_range (fun k => if j < μ.rowLen k then 1 else 0) N,
    ← Finset.sum_range_add_sum_Ico _ hc]
  have h1 : ∀ k ∈ Finset.range (μ.colLen j), (if j < μ.rowLen k then 1 else 0) = 1 := by
    intro k hk
    rw [if_pos]
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    exact Finset.mem_range.mp hk
  have h2 : ∀ k ∈ Finset.Ico (μ.colLen j) N, (if j < μ.rowLen k then 1 else 0) = 0 := by
    intro k hk
    rw [if_neg]
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    exact not_lt.mpr (Finset.mem_Ico.mp hk).1
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp

/-- For a partition `μ` with `ℓ(μ) ≤ N`, the product `evalProd q t (μ_1, …, μ_N)` is
`(-1)^{|μ|} q^{n(μ')} t^{-2 n(μ)} Π_{c ∈ μ} (1 - q^{a(c)+1} t^{l(c)})`. -/
theorem evalProd_ydFun (q t : K) (ht : t ≠ 0) {N : ℕ} {μ : YoungDiagram} (h : μ.length ≤ N) :
    evalProd q t (ydFun N μ) = (-1) ^ μ.size * q ^ nPart μ.transpose *
      t ^ (-2 * (nPart μ : ℤ)) * ∏ c ∈ μ.cells, macUpper q t μ c := by
  set g : ℕ × ℕ → K := fun c => q ^ (μ.rowLen c.1 - c.2 - 1) *
    (q ^ (μ.rowLen c.1 - c.2) * t ^ (-((c.1 : ℕ) : ℤ)) - t ^ (1 - (μ.colLen c.2 : ℤ))) with hg
  have e1 : evalProd q t (ydFun N μ) =
      ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range (μ.rowLen i), g (i, j) := by
    refine Eq.trans ?_
      (Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Finset.range (μ.rowLen i), g (i, j)) N)
    unfold evalProd
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [cellFac, colLenF_ydFun h, g, ydFun]
  have e2 : ∏ i ∈ Finset.range N, ∏ j ∈ Finset.range (μ.rowLen i), g (i, j) =
      ∏ i ∈ Finset.range μ.length, ∏ j ∈ Finset.range (μ.rowLen i), g (i, j) := by
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr h)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [rowLen_eq_zero_of_length_le hi, Finset.range_zero, Finset.prod_empty]
  have e4 : ∀ c ∈ μ.cells, g c = (-1) * q ^ μ.arm c * t⁻¹ ^ c.1 * t⁻¹ ^ μ.leg c *
      macUpper q t μ c := by
    rintro ⟨i, j⟩ hc
    have hr : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hc
    have hcl : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
    have ha : μ.rowLen i - j = μ.arm (i, j) + 1 := by simp only [YoungDiagram.arm]; omega
    have hl : μ.colLen j = i + μ.leg (i, j) + 1 := by simp only [YoungDiagram.leg]; omega
    have ha' : μ.rowLen i - j - 1 = μ.arm (i, j) := rfl
    simp only [g, macUpper]
    rw [ha', ha, hl]
    set a := μ.arm (i, j)
    set l := μ.leg (i, j)
    have hz1 : t ^ (-((i : ℕ) : ℤ)) = t⁻¹ ^ i := by rw [zpow_neg, zpow_natCast, inv_pow]
    have hz2 : t ^ (1 - ((i + l + 1 : ℕ) : ℤ)) = t⁻¹ ^ i * t⁻¹ ^ l := by
      rw [show (1 : ℤ) - ((i + l + 1 : ℕ) : ℤ) = -((i + l : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, ← inv_pow, pow_add]
    have hinv : t⁻¹ ^ l * t ^ l = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ht)]
    rw [hz1, hz2]
    linear_combination (-(q ^ a * q ^ (a + 1) * t⁻¹ ^ i)) * hinv
  rw [e1, e2, ← prod_cells, Finset.prod_congr rfl e4]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hl : ∑ c ∈ μ.cells, μ.leg c = nPart μ := legSum_eq_nPart μ
  rw [sum_arm_eq_nPart_transpose, ← nPart_eq_sum_cells, hl]
  have hz : t ^ (-2 * (nPart μ : ℤ)) = t⁻¹ ^ nPart μ * t⁻¹ ^ nPart μ := by
    rw [← pow_add, show -2 * (nPart μ : ℤ) = -((nPart μ + nPart μ : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, inv_pow]
  rw [hz]
  unfold YoungDiagram.size
  ring

/-- **(ii) The normalization.** For a partition `μ` with `ℓ(μ) ≤ N`, Knop's symmetric
interpolation polynomial satisfies `P^K_μ(μ̄) = u_μ c'_μ`, with
`u_μ = (-1)^{|μ|} q^{n(μ')} t^{-2 n(μ)}` and `c'_μ = Π_{c ∈ μ} (1 - q^{a(c)+1} t^{l(c)})`. -/
theorem eval_P_ydFun {N : ℕ} {μ : YoungDiagram} (h : μ.length ≤ N) :
    eval (bar macQ macT (ydFun N μ)) (P macQ macT (ydFun N μ)) =
      uFactor μ * ∏ c ∈ μ.cells, macUpper macQ macT μ c := by
  rw [eval_P_self generic_macQ_macT N _ (antitone_ydFun N μ),
    evalProd_ydFun _ _ generic_macQ_macT.t_ne_zero h, uFactor]

/-- The scalar of the bridge is `c_μ`: for `ℓ(μ) ≤ N`,
`J#_μ(q^μ) / P^K_μ(μ̄) = u_μ j_μ / (u_μ c'_μ) = c_μ`, where the value `J#_μ(q^μ)` (`shiftedEval`)
is `u_μ j_μ` by the normalization `IsShiftedMacJ.diag` of `hJs`, and
`j_μ = Π_{c ∈ μ} (1 - q^{a(c)+1} t^{l(c)}) (1 - q^{a(c)} t^{l(c)+1})` (`macNorm`). -/
theorem bridge_scalar_eq_macC {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {N : ℕ} {μ : YoungDiagram} (h : μ.length ≤ N) :
    shiftedEval μ (Js μ) / eval (bar macQ macT (ydFun N μ)) (P macQ macT (ydFun N μ)) =
      macC macQ macT μ := by
  have hu := ShiftedInterp.uFactor_ne_zero μ
  have hU : ∏ c ∈ μ.cells, macUpper macQ macT μ c ≠ 0 := by
    have h1 := ShiftedInterp.macNorm_ne_zero μ
    rw [macNorm, Finset.prod_mul_distrib] at h1
    exact left_ne_zero_of_mul h1
  rw [hJs.diag, eval_P_ydFun h, macNorm, Finset.prod_mul_distrib, macC]
  field_simp

end Hooks

/-! ## `Σ_i ξ_i^{-1}` on symmetric polynomials is `t^{n-1} D_n^1(q^{-1}, t^{-1})` -/

section HeckeSum

open SymFun

variable {n : ℕ}

/-- The variable with number `j mod (n + 1)`; for `j ≤ n` it is the variable `j`. -/
def ix (n j : ℕ) : Fin (n + 1) := ⟨j % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem ix_val {j : ℕ} (h : j ≤ n) : (ix n j : ℕ) = j := Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem ix_fin (i : Fin (n + 1)) : ix n i = i := Fin.ext (ix_val (Nat.lt_succ_iff.mp i.isLt))

theorem ix_inj {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : ix n i = ix n j) : i = j := by
  rw [← ix_val hi, ← ix_val hj, h]

theorem ix_ne {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : i ≠ j) : ix n i ≠ ix n j :=
  fun e => h (ix_inj hi hj e)

theorem castSucc_eq_ix {k : ℕ} (hk : k < n) : (⟨k, hk⟩ : Fin n).castSucc = ix n k :=
  Fin.ext (ix_val (by omega)).symm

theorem succ_eq_ix {k : ℕ} (hk : k < n) : (⟨k, hk⟩ : Fin n).succ = ix n (k + 1) :=
  Fin.ext (ix_val (by omega)).symm

theorem Ioi_castSucc (m : ℕ) (i : Fin m) :
    Finset.Ioi i.castSucc = insert (Fin.last m) ((Finset.Ioi i).map Fin.castSuccEmb) := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Fin.castSucc_lt_last]
  · rw [Finset.mem_insert, Finset.mem_map, Finset.mem_Ioi, Fin.castSucc_lt_castSucc_iff]
    constructor
    · intro h
      exact Or.inr ⟨j, Finset.mem_Ioi.mpr h, rfl⟩
    · rintro (h | ⟨a, ha, e⟩)
      · exact absurd h (Fin.castSucc_lt_last j).ne
      · have hav : a = j := Fin.ext (by have := congrArg Fin.val e; simpa using this)
        exact hav ▸ Finset.mem_Ioi.mp ha

/-- `a_δ(z_0, …, z_m) = a_δ(z_0, …, z_{m-1}) · Π_{i < m} (z_i - z_m)`, for the Vandermonde product
`a_δ = vandermondeProd`. -/
theorem vandermondeProd_succ (m : ℕ) :
    vandermondeProd (m + 1) K =
      rename Fin.castSucc (vandermondeProd m K) * ∏ i : Fin m, (X i.castSucc - X (Fin.last m)) := by
  have hlast : Finset.Ioi (Fin.last m) = ∅ := by
    ext j
    simp [Fin.le_last]
  unfold vandermondeProd
  rw [Fin.prod_univ_castSucc, hlast, Finset.prod_empty, mul_one, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hnot : Fin.last m ∉ (Finset.Ioi i).map Fin.castSuccEmb := fun h => by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
    exact (Fin.castSucc_lt_last a).ne ha
  rw [Ioi_castSucc, Finset.prod_insert hnot, Finset.prod_map, map_prod, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [map_sub, rename_X]
  rfl

theorem vandermondeProd_zero : vandermondeProd 0 K = 1 := by
  simp [vandermondeProd]

/-- `V_m = Π_{a < b ≤ m} (z_a - z_b)`, the Vandermonde product of the variables `0, …, m` among the
`n + 1` variables. -/
def Vk (n m : ℕ) : MvPolynomial (Fin (n + 1)) K :=
  rename (fun i : Fin (m + 1) => ix n i) (vandermondeProd (m + 1) K)

theorem Vk_zero : (Vk n 0 : MvPolynomial (Fin (n + 1)) K) = 1 := by
  rw [Vk, vandermondeProd_succ, vandermondeProd_zero]
  simp

theorem Vk_succ (m : ℕ) : (Vk n (m + 1) : MvPolynomial (Fin (n + 1)) K) =
    Vk n m * ∏ a ∈ Finset.range (m + 1), (X (ix n a) - X (ix n (m + 1))) := by
  rw [Vk, vandermondeProd_succ, map_mul, rename_rename, map_prod, Vk]
  congr 1
  refine Eq.trans ?_
    (Fin.prod_univ_eq_prod_range (fun a => (X (ix n a) - X (ix n (m + 1)) :
      MvPolynomial (Fin (n + 1)) K)) (m + 1))
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

theorem Vk_self : (Vk n n : MvPolynomial (Fin (n + 1)) K) = vandermondeProd (n + 1) K := by
  rw [Vk, show (fun i : Fin (n + 1) => ix n i) = id from funext ix_fin, rename_id_apply]

/-- For injective `f`, `f(T_{u, x_j} p) = T_{u, x_{f j}} f(p)`. -/
theorem rename_shiftOp_single {m : ℕ} (f : Fin m → Fin (n + 1)) (hf : Function.Injective f)
    (u : K) (j : Fin m) (p : MvPolynomial (Fin m) K) :
    rename f (shiftOp u {j} p) = shiftOp u {f j} (rename f p) := by
  have h : (rename f).comp (shiftOp u {j}) = (shiftOp u {f j}).comp (rename (R := K) f) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, shiftOp_X, rename_X, Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij, if_neg (hf.ne hij), rename_X]
  exact congrArg (fun φ : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin (n + 1)) K => φ p) h

/-- Every row of the empty Young diagram has length `0`. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  by_contra h
  exact YoungDiagram.notMem_bot (i, 0)
    (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h))

theorem msymmPoly_bot (m : ℕ) : msymmPoly m (⊥ : YoungDiagram) = (1 : MvPolynomial (Fin m) K) := by
  have h0 : expVec (⊥ : YoungDiagram) m = 0 := by
    ext i
    simp [expVec, rowLen_bot]
  rw [msymmPoly, orbit, h0]
  simp only [Finsupp.mapDomain_zero]
  rw [Finset.image_const Finset.univ_nonempty, Finset.sum_singleton, monomial_zero', C_1]

/-- `D_m^1 1 = Σ_{i < m} u^{m - 1 - i}`, the eigenvalue of `m_∅` (Macdonald VI (3.10)). -/
theorem macD_one (m : ℕ) (q u : K) :
    macD m 1 q u (1 : MvPolynomial (Fin m) K) = C (∑ i : Fin m, u ^ (m - 1 - i)) := by
  have hsym : (1 : MvPolynomial (Fin m) K).IsSymmetric := fun σ => map_one _
  have hhom := macdonald1995_vi_sec_3_macd_preserves_degree (r := 1) (q := q) (t := u) hsym (isHomogeneous_one (Fin m) K)
  have hC : macD m 1 q u 1 = C (coeff 0 (macD m 1 q u 1)) :=
    (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp hhom.totalDegree_le)
  rw [hC]
  congr 1
  have h0 : expVec (⊥ : YoungDiagram) m = 0 := by
    ext i
    simp [expVec, rowLen_bot]
  have := macdonald1995_vi_eq_3_10_macd_one_eigenvalue (n := m) q u (⊥ : YoungDiagram)
  rw [msymmPoly_bot, h0] at this
  rw [this]
  simp [rowLen_bot]

/-- `Σ_{j ≤ m} T_{u, x_j} V_m = (Σ_{i ≤ m} u^i) V_m`, from `D_{m+1}^1 1` (`macD_one`). -/
theorem sum_shiftOp_Vk {m : ℕ} (hm : m ≤ n) (u : K) :
    ∑ j ∈ Finset.range (m + 1), shiftOp u {ix n j} (Vk n m : MvPolynomial (Fin (n + 1)) K) =
      (∑ i ∈ Finset.range (m + 1), u ^ i) • Vk n m := by
  have hinj : Function.Injective (fun i : Fin (m + 1) => ix n i) := fun a b h =>
    Fin.ext (ix_inj (by omega) (by omega) h)
  have h1 := macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (n := m + 1) (r := 1) (q := (1 : K)) (t := u)
    (f := 1) (fun σ => map_one _)
  rw [macD_one, macDNum, Finset.powersetCard_one, Finset.sum_map] at h1
  simp only [Function.Embedding.coeFn_mk, map_one, mul_one] at h1
  have h2 := congrArg (rename (fun i : Fin (m + 1) => ix n i)) h1
  rw [map_mul, rename_C, map_sum (rename (R := K) (fun i : Fin (m + 1) => ix n i))] at h2
  simp only [rename_shiftOp_single _ hinj] at h2
  rw [← Vk] at h2
  rw [← Fin.sum_univ_eq_sum_range (fun j => shiftOp u {ix n j} (Vk n m)) (m + 1), ← h2,
    smul_eq_C_mul, mul_comm]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun i => u ^ (m + 1 - 1 - i)) (m + 1),
    ← Finset.sum_range_reflect (fun i => u ^ i) (m + 1)]

/-- `h` is invariant under the permutations fixing every variable with number `≥ k`. -/
def SymBelow (k : ℕ) (h : MvPolynomial (Fin (n + 1)) K) : Prop :=
  ∀ σ : Equiv.Perm (Fin (n + 1)), (∀ i : Fin (n + 1), k ≤ (i : ℕ) → σ i = i) → rename σ h = h

/-- `R_k = Σ_{a ≤ k} t^a H̄_a ⋯ H̄_{k-1}`. -/
def Rop (t : K) (n k : ℕ) : Module.End K (MvPolynomial (Fin (n + 1)) K) :=
  ∑ a ∈ Finset.range (k + 1), t ^ a • hbProd n t a k

theorem hbProd_snoc (t : K) {a b : ℕ} (h : a ≤ b) :
    hbProd n t a (b + 1) = hbProd n t a b * heckeBarN n t b := by
  rw [hbProd, hbProd, show b + 1 - a = (b - a) + 1 by omega, List.range'_1_concat]
  simp [show a + (b - a) = b by omega]

theorem comp_swap_comm {σ : Equiv.Perm (Fin (n + 1))} {a b : Fin (n + 1)} (ha : σ a = a)
    (hb : σ b = b) : (σ : Fin (n + 1) → Fin (n + 1)) ∘ Equiv.swap a b = Equiv.swap a b ∘ σ := by
  funext x
  simp only [Function.comp_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left, hb, ha, Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right, ha, hb, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hxa (σ.injective (h.trans ha.symm))
      · exact fun h => hxb (σ.injective (h.trans hb.symm))

theorem rename_sw_comm {σ : Equiv.Perm (Fin (n + 1))} (i : Fin n) (h1 : σ i.castSucc = i.castSucc)
    (h2 : σ i.succ = i.succ) (f : MvPolynomial (Fin (n + 1)) K) :
    rename σ (sw i f) = sw i (rename σ f) := by
  rw [sw, rename_rename, rename_rename, comp_swap_comm h1 h2]

theorem rename_ddiff_comm {σ : Equiv.Perm (Fin (n + 1))} (i : Fin n)
    (h1 : σ i.castSucc = i.castSucc) (h2 : σ i.succ = i.succ) (f : MvPolynomial (Fin (n + 1)) K) :
    rename σ (ddiff i f) = ddiff i (rename σ f) := by
  symm
  apply ddiff_eq
  rw [← rename_sw_comm i h1 h2, ← map_sub, ← ddiff_spec, map_mul, map_sub, rename_X, rename_X, h1,
    h2]

theorem rename_heckeBar_comm {σ : Equiv.Perm (Fin (n + 1))} (t : K) (i : Fin n)
    (h1 : σ i.castSucc = i.castSucc) (h2 : σ i.succ = i.succ) (f : MvPolynomial (Fin (n + 1)) K) :
    rename σ (heckeBar t i f) = heckeBar t i (rename σ f) := by
  rw [heckeBar_apply, heckeBar_apply, map_sub, map_smul, map_mul, rename_X, h2,
    rename_sw_comm i h1 h2, rename_ddiff_comm i h1 h2]

theorem symBelow_heckeBar (t : K) {k : ℕ} (hk : k < n) {h : MvPolynomial (Fin (n + 1)) K}
    (hh : SymBelow (k + 1) h) : SymBelow k (heckeBar t ⟨k, hk⟩ h) := by
  intro σ hσ
  have h1 : σ (⟨k, hk⟩ : Fin n).castSucc = (⟨k, hk⟩ : Fin n).castSucc := hσ _ (by simp)
  have h2 : σ (⟨k, hk⟩ : Fin n).succ = (⟨k, hk⟩ : Fin n).succ := hσ _ (by simp)
  rw [rename_heckeBar_comm t _ h1 h2, hh σ fun i hi => hσ i (by omega)]

theorem heckeBar_one (t : K) (i : Fin n) : heckeBar t i (1 : MvPolynomial (Fin (n + 1)) K) = 1 := by
  have h0 : ddiff i (1 : MvPolynomial (Fin (n + 1)) K) = 0 := ddiff_eq (by rw [map_one]; ring)
  rw [heckeBar_apply, h0, map_one]
  simp

theorem hbProd_one (t : K) (a b : ℕ) : hbProd n t a b (1 : MvPolynomial (Fin (n + 1)) K) = 1 := by
  unfold hbProd
  induction (List.range' a (b - a)) with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    unfold heckeBarN
    split_ifs
    · exact heckeBar_one t _
    · rfl

theorem Rop_one (t : K) (k : ℕ) :
    Rop t n k (1 : MvPolynomial (Fin (n + 1)) K) = (∑ a ∈ Finset.range (k + 1), t ^ a) • 1 := by
  rw [Rop, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, hbProd_one]

theorem Rop_succ (t : K) {k : ℕ} (hk : k < n) (h : MvPolynomial (Fin (n + 1)) K) :
    Rop t n (k + 1) h = Rop t n k (heckeBar t ⟨k, hk⟩ h) + t ^ (k + 1) • h := by
  rw [Rop, Finset.sum_range_succ, hbProd_self, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Rop, LinearMap.sum_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hbProd_snoc t (by simpa [Nat.lt_succ_iff] using ha),
    Module.End.mul_apply, show heckeBarN n t k = heckeBar t ⟨k, hk⟩ from heckeBarN_of_lt t ⟨k, hk⟩]

theorem rename_swap_fix {k j : ℕ} (hk : k ≤ n) (hj : j ≤ k) {h : MvPolynomial (Fin (n + 1)) K}
    (hh : SymBelow (k + 1) h) : rename (Equiv.swap (ix n j) (ix n k)) h = h := by
  refine hh _ fun i hi => Equiv.swap_apply_of_ne_of_ne ?_ ?_
  · intro e
    have := congrArg Fin.val e
    rw [ix_val (by omega)] at this
    omega
  · intro e
    have := congrArg Fin.val e
    rw [ix_val hk] at this
    omega

theorem rename_swap_sw {k j : ℕ} (hk : k < n) (hj : j ≤ k) {h : MvPolynomial (Fin (n + 1)) K}
    (hh : SymBelow (k + 1) h) :
    rename (Equiv.swap (ix n j) (ix n k)) (sw ⟨k, hk⟩ h) =
      rename (Equiv.swap (ix n j) (ix n (k + 1))) h := by
  set a := ix n j
  set b := ix n k
  set c := ix n (k + 1)
  have hab : (a : ℕ) = j := ix_val (by omega)
  have hb : (b : ℕ) = k := ix_val (by omega)
  have hc : (c : ℕ) = k + 1 := ix_val (by omega)
  have hca : c ≠ a := fun e => by have := congrArg Fin.val e; omega
  have hcb : c ≠ b := fun e => by have := congrArg Fin.val e; omega
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap a c * Equiv.swap a b * Equiv.swap b c
  have hσ : rename σ h = h := by
    refine hh σ fun i hi => ?_
    by_cases hic : i = c
    · subst hic
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
        Equiv.swap_apply_left]
    · have hia : i ≠ a := fun e => by have := congrArg Fin.val e; omega
      have hib : i ≠ b := fun e => by have := congrArg Fin.val e; omega
      simp only [σ, Equiv.Perm.coe_mul, Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hib hic, Equiv.swap_apply_of_ne_of_ne hia hib,
        Equiv.swap_apply_of_ne_of_ne hia hic]
  have hsw : (sw ⟨k, hk⟩ : MvPolynomial (Fin (n + 1)) K →ₐ[K] _) = rename (Equiv.swap b c) := by
    rw [sw, castSucc_eq_ix, succ_eq_ix]
  rw [hsw]
  conv_rhs => rw [← hσ]
  rw [rename_rename, rename_rename]
  congr 1
  rw [← Equiv.Perm.coe_mul, ← Equiv.Perm.coe_mul]
  congr 1
  simp only [σ, ← mul_assoc, Equiv.swap_mul_self, one_mul]

/-- `Π_{a ≤ k, a ≠ j} (z_a - z_{k+1})`. -/
def Wp (n k j : ℕ) : MvPolynomial (Fin (n + 1)) K :=
  ∏ a ∈ (Finset.range (k + 1)).erase j, (X (ix n a) - X (ix n (k + 1)))

theorem prod_eq_mul_Wp {k j : ℕ} (hj : j ∈ Finset.range (k + 1)) :
    (∏ a ∈ Finset.range (k + 1), (X (ix n a) - X (ix n (k + 1))) :
      MvPolynomial (Fin (n + 1)) K) = (X (ix n j) - X (ix n (k + 1))) * Wp n k j :=
  (Finset.mul_prod_erase _ _ hj).symm

theorem shiftOp_Vk_succ {k j : ℕ} (hk : k + 1 ≤ n) (hj : j ≤ k) (u : K) :
    shiftOp u {ix n j} (Vk n (k + 1) : MvPolynomial (Fin (n + 1)) K) =
      shiftOp u {ix n j} (Vk n k) * ((C u * X (ix n j) - X (ix n (k + 1))) * Wp n k j) := by
  rw [Vk_succ, map_mul, prod_eq_mul_Wp (n := n) (k := k) (j := j) (Finset.mem_range.mpr (by omega)),
    map_mul, map_sub,
    shiftOp_X, shiftOp_X, if_pos (Finset.mem_singleton_self _),
    if_neg (by rw [Finset.mem_singleton]; exact ix_ne (by omega) (by omega) (by omega))]
  congr 2
  rw [Wp, map_prod]
  refine Finset.prod_congr rfl fun a ha => ?_
  have ha' := Finset.mem_erase.mp ha
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'.2)
  rw [map_sub, shiftOp_X, shiftOp_X,
    if_neg (by rw [Finset.mem_singleton]; exact ix_ne (by omega) (by omega) ha'.1),
    if_neg (by rw [Finset.mem_singleton]; exact ix_ne (by omega) (by omega) (by omega))]

/-- `Xp t n k = t^k Σ_{j ≤ k} (T_{t⁻¹, x_j} V_k) · W_{k,j} · (t - 1) z_{k+1} + t^{k+1} V_{k+1}`,
that is `t ^ k • Σ_{j ≤ k} shiftOp t⁻¹ {ix n j} (Vk n k) * Wp n k j * (C (t - 1) * X (ix n (k + 1)))`
`+ t ^ (k + 1) • Vk n (k + 1)`: the coefficient of `h` in the induction step `stepA` for
`Vk n (k + 1) * Rop t n (k + 1) h`. -/
def Xp (t : K) (n k : ℕ) : MvPolynomial (Fin (n + 1)) K :=
  t ^ k • ∑ j ∈ Finset.range (k + 1),
      shiftOp t⁻¹ {ix n j} (Vk n k) * Wp n k j * (C (t - 1) * X (ix n (k + 1))) +
    t ^ (k + 1) • Vk n (k + 1)

theorem stepA (t : K) (ht : t ≠ 0) {k : ℕ} (hk : k + 1 ≤ n)
    (ih : ∀ h : MvPolynomial (Fin (n + 1)) K, SymBelow k h →
      Vk n k * Rop t n k h = t ^ k • ∑ j ∈ Finset.range (k + 1),
        shiftOp t⁻¹ {ix n j} (Vk n k) * rename (Equiv.swap (ix n j) (ix n k)) h)
    (h : MvPolynomial (Fin (n + 1)) K) (hh : SymBelow (k + 1) h) :
    Vk n (k + 1) * Rop t n (k + 1) h = t ^ (k + 1) • ∑ j ∈ Finset.range (k + 1),
        shiftOp t⁻¹ {ix n j} (Vk n (k + 1)) * rename (Equiv.swap (ix n j) (ix n (k + 1))) h +
      Xp t n k * h := by
  have hkn : k < n := by omega
  set i : Fin n := ⟨k, hkn⟩
  set W : MvPolynomial (Fin (n + 1)) K :=
    ∏ a ∈ Finset.range (k + 1), (X (ix n a) - X (ix n (k + 1)))
  have hterm : ∀ j ∈ Finset.range (k + 1),
      W * rename (Equiv.swap (ix n j) (ix n k)) (heckeBar t i h) =
        Wp n k j * ((X (ix n j) - C t * X (ix n (k + 1))) *
          rename (Equiv.swap (ix n j) (ix n (k + 1))) h + C (t - 1) * X (ix n (k + 1)) * h) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hc1 : Equiv.swap (ix n j) (ix n k) (ix n k) = ix n j := Equiv.swap_apply_right _ _
    have hc2 : Equiv.swap (ix n j) (ix n k) (ix n (k + 1)) = ix n (k + 1) :=
      Equiv.swap_apply_of_ne_of_ne (ix_ne (by omega) (by omega) (by omega))
        (ix_ne (by omega) (by omega) (by omega))
    have key := congrArg (rename (Equiv.swap (ix n j) (ix n k))) (X_sub_X_mul_heckeBar t i h)
    simp only [map_mul, map_sub, map_add, rename_X, rename_C, i, castSucc_eq_ix, succ_eq_ix,
      hc1, hc2] at key
    rw [rename_swap_sw hkn hjk hh, rename_swap_fix (by omega) hjk hh] at key
    rw [show W = (X (ix n j) - X (ix n (k + 1))) * Wp n k j from prod_eq_mul_Wp hj,
      mul_comm (X (ix n j) - X (ix n (k + 1))) (Wp n k j), mul_assoc, key, C_sub]
  have hCt : (C t * C t⁻¹ : MvPolynomial (Fin (n + 1)) K) = 1 := by
    rw [← C_mul, mul_inv_cancel₀ ht, C_1]
  have e1 : Vk n (k + 1) * Rop t n k (heckeBar t i h) = W * (Vk n k * Rop t n k (heckeBar t i h)) := by
    rw [Vk_succ]
    ring
  have hL : Vk n (k + 1) * Rop t n (k + 1) h =
      t ^ k • ∑ j ∈ Finset.range (k + 1), shiftOp t⁻¹ {ix n j} (Vk n k) *
        (Wp n k j * ((X (ix n j) - C t * X (ix n (k + 1))) *
          rename (Equiv.swap (ix n j) (ix n (k + 1))) h + C (t - 1) * X (ix n (k + 1)) * h)) +
      t ^ (k + 1) • (Vk n (k + 1) * h) := by
    rw [Rop_succ t hkn, mul_add, mul_smul_comm, e1, ih _ (symBelow_heckeBar t hkn hh), mul_smul_comm,
      Finset.mul_sum]
    refine congrArg (· + t ^ (k + 1) • (Vk n (k + 1) * h))
      (congrArg (fun y : MvPolynomial (Fin (n + 1)) K => t ^ k • y) ?_)
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hterm j hj]
    ring
  have hR : ∑ j ∈ Finset.range (k + 1), shiftOp t⁻¹ {ix n j} (Vk n (k + 1)) *
      rename (Equiv.swap (ix n j) (ix n (k + 1))) h =
      ∑ j ∈ Finset.range (k + 1), shiftOp t⁻¹ {ix n j} (Vk n k) *
        ((C t⁻¹ * X (ix n j) - X (ix n (k + 1))) * Wp n k j) *
          rename (Equiv.swap (ix n j) (ix n (k + 1))) h :=
    Finset.sum_congr rfl fun j hj => by
      rw [shiftOp_Vk_succ hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  rw [hL, hR, Xp]
  simp only [smul_eq_C_mul, Finset.mul_sum, Finset.sum_mul, add_mul, map_pow]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (-(C t ^ k * shiftOp t⁻¹ {ix n j} (Vk n k) * Wp n k j *
      rename (Equiv.swap (ix n j) (ix n (k + 1))) h * X (ix n j))) * hCt
  · ring

/-- `t^m Σ_{i ≤ m} t^{-i} = Σ_{a ≤ m} t^a`. -/
theorem pow_mul_sum_inv_pow {t : K} (ht : t ≠ 0) (m : ℕ) :
    t ^ m * ∑ i ∈ Finset.range (m + 1), t⁻¹ ^ i = ∑ a ∈ Finset.range (m + 1), t ^ a := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun a => t ^ a)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 1 - 1 - i = m - i by omega, pow_sub₀ t ht hle, inv_pow]

/-- Let `t ≠ 0` and `k + 1 ≤ n`, and assume the identity of `Vk_mul_Rop` at `k`. Then the
coefficient `Xp t n k` of `h` in the induction step is `t^{k+1} T_{t^{-1}, x_{k+1}} V_{k+1}`. The
proof compares the case `h = 1` of `stepA` with `sum_shiftOp_Vk`. -/
theorem Xp_eq (t : K) (ht : t ≠ 0) {k : ℕ} (hk : k + 1 ≤ n)
    (ih : ∀ h : MvPolynomial (Fin (n + 1)) K, SymBelow k h →
      Vk n k * Rop t n k h = t ^ k • ∑ j ∈ Finset.range (k + 1),
        shiftOp t⁻¹ {ix n j} (Vk n k) * rename (Equiv.swap (ix n j) (ix n k)) h) :
    Xp t n k = t ^ (k + 1) • shiftOp t⁻¹ {ix n (k + 1)} (Vk n (k + 1)) := by
  have h1 := stepA t ht hk ih 1 (fun σ _ => map_one _)
  simp only [map_one, mul_one, Rop_one, mul_smul_comm] at h1
  have h2 := sum_shiftOp_Vk (K := K) (n := n) (m := k + 1) hk t⁻¹
  rw [Finset.sum_range_succ] at h2
  rw [← pow_mul_sum_inv_pow ht, mul_smul, ← h2, smul_add] at h1
  exact (add_left_cancel h1).symm

/-- For `t ≠ 0`, `k ≤ n` and `h` invariant under the permutations of the variables
`0, …, k - 1`, `V_k Σ_{a ≤ k} t^a H̄_a ⋯ H̄_{k-1} h = t^k Σ_{j ≤ k} (T_{t^{-1}, x_j} V_k) (j k) h`. -/
theorem Vk_mul_Rop (t : K) (ht : t ≠ 0) : ∀ k : ℕ, k ≤ n → ∀ h : MvPolynomial (Fin (n + 1)) K,
    SymBelow k h → Vk n k * Rop t n k h = t ^ k • ∑ j ∈ Finset.range (k + 1),
      shiftOp t⁻¹ {ix n j} (Vk n k) * rename (Equiv.swap (ix n j) (ix n k)) h := by
  intro k
  induction k with
  | zero =>
    intro _ h _
    simp [Rop, hbProd_self, Vk_zero]
  | succ k ih =>
    intro hk h hh
    have ih' := ih (by omega)
    rw [stepA t ht hk ih' h hh, Xp_eq t ht hk ih', Finset.sum_range_succ _ (k + 1), smul_add,
      smul_mul_assoc]
    simp only [Equiv.swap_self, Equiv.coe_refl, rename_id, AlgHom.id_apply]

theorem sw_of_isSymmetric (i : Fin n) {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsSymmetric) :
    sw i F = F := hF _

theorem ddiff_of_isSymmetric (i : Fin n) {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsSymmetric) :
    ddiff i F = 0 :=
  ddiff_eq (by rw [sw_of_isSymmetric i hF, mul_zero, sub_self])

theorem hecke_of_isSymmetric (t : K) (i : Fin n) {F : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsSymmetric) : hecke t i F = t • F := by
  rw [hecke_apply, sw_of_isSymmetric i hF, ddiff_of_isSymmetric i hF, mul_zero, smul_zero, sub_zero]

theorem listProd_heckeN_of_isSymmetric (t : K) {F : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsSymmetric) : ∀ l : List ℕ, (∀ j ∈ l, j < n) →
      (l.map (heckeN n t)).prod F = t ^ l.length • F := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons j l ih =>
    intro hl
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih fun x hx => hl x (by simp [hx]),
      map_smul, List.length_cons, pow_succ, mul_smul]
    rw [show heckeN n t j = hecke t ⟨j, hl j (by simp)⟩ from heckeN_of_lt t ⟨j, hl j (by simp)⟩,
      hecke_of_isSymmetric t _ hF, smul_comm]

theorem hProd_zero_of_isSymmetric (t : K) {F : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsSymmetric) (a : Fin (n + 1)) : hProd n t 0 a F = t ^ (a : ℕ) • F := by
  rw [hProd, listProd_heckeN_of_isSymmetric t hF _ (fun j hj => by
    rw [List.mem_range'] at hj
    have := a.isLt
    omega), List.length_range', Nat.sub_zero]

/-- For symmetric `F`, Knop's operator `Δ` (`delta`) acts as `Δ F = F(z_0, …, z_{n-1}, z_n / q)`. -/
theorem delta_of_isSymmetric (q : K) {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsSymmetric) :
    delta q n F = shiftOp q⁻¹ {Fin.last n} F := by
  rw [delta, shiftOp]
  conv_lhs => rw [← hF (finRotate (n + 1)), aeval_rename]
  congr 2
  funext i
  have h := congrFun (Fin.snoc_eq_cons_rotate (α := MvPolynomial (Fin (n + 1)) K)
    (fun i : Fin n => X i.castSucc) (C q⁻¹ * X (Fin.last n))) i
  simp only [Function.comp_apply]
  rw [← h]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [(Fin.castSucc_lt_last j).ne]

theorem xiInv_of_isSymmetric (q t : K) {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsSymmetric)
    (a : Fin (n + 1)) :
    xiInv q t n a F = t ^ (a : ℕ) • hbProd n t a n (shiftOp q⁻¹ {Fin.last n} F) := by
  rw [xiInv, Module.End.mul_apply, Module.End.mul_apply, hProd_zero_of_isSymmetric t hF,
    AlgHom.toLinearMap_apply, map_smul, delta_of_isSymmetric q hF, map_smul]

/-- **`Σ_i ξ_i^{-1}` on symmetric polynomials.** In `n + 1` variables, for symmetric `F`,
`Σ_i ξ_i^{-1} F = t^n D_{n+1}^1(q^{-1}, t^{-1}) F` (Knop's `ξ_i^{-1}`, Macdonald's `D_{n+1}^1`). -/
theorem sum_xiInv_of_isSymmetric {q t : K} (ht : t ≠ 0) {F : MvPolynomial (Fin (n + 1)) K}
    (hF : F.IsSymmetric) : ∑ a, xiInv q t n a F = t ^ n • macD (n + 1) 1 q⁻¹ t⁻¹ F := by
  set g := shiftOp q⁻¹ {Fin.last n} F with hg
  have hsum : ∑ a, xiInv q t n a F = Rop t n n g := by
    rw [Rop, LinearMap.sum_apply]
    simp only [xiInv_of_isSymmetric q t hF, LinearMap.smul_apply]
    exact Fin.sum_univ_eq_sum_range (fun a => t ^ a • hbProd n t a n g) (n + 1)
  have hsym : SymBelow n g := by
    intro σ hσ
    have hl : σ (Fin.last n) = Fin.last n := hσ _ (by simp)
    rw [hg, rename_shiftOp, Finset.map_singleton, Equiv.toEmbedding_apply, hl, hF σ]
  have hlast : ix n n = Fin.last n := Fin.ext (ix_val le_rfl)
  have hswap : ∀ j ∈ Finset.range (n + 1),
      shiftOp t⁻¹ {ix n j} (Vk n n) * rename (Equiv.swap (ix n j) (ix n n)) g =
        shiftOp t⁻¹ {ix n j} (vandermondeProd (n + 1) K) * shiftOp q⁻¹ {ix n j} F := by
    intro j _
    rw [Vk_self, hlast, hg, rename_shiftOp, Finset.map_singleton, Equiv.toEmbedding_apply,
      Equiv.swap_apply_right, hF]
  have hnum : t ^ n • ∑ j ∈ Finset.range (n + 1),
      shiftOp t⁻¹ {ix n j} (Vk n n) * rename (Equiv.swap (ix n j) (ix n n)) g =
        t ^ n • macDNum (n + 1) 1 q⁻¹ t⁻¹ F := by
    rw [Finset.sum_congr rfl hswap, macDNum, Finset.powersetCard_one, Finset.sum_map]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun j => shiftOp t⁻¹ {ix n j} (vandermondeProd (n + 1) K) *
      shiftOp q⁻¹ {ix n j} F) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ix_fin, Function.Embedding.coeFn_mk]
  have key := Vk_mul_Rop t ht n le_rfl g hsym
  rw [hnum, Vk_self, ← hsum, ← macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hF, ← mul_smul_comm] at key
  exact mul_left_cancel₀ vandermondeProd_ne_zero key

end HeckeSum

/-! ## The top homogeneous part of `P^K_λ` is an eigenvector of `D_n^1(q^{-1}, t^{-1})` -/

section TopPart

open SymFun

variable {n : ℕ}

theorem isHomogeneous_sw (i : Fin n) {f : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hf : f.IsHomogeneous k) : (sw i f).IsHomogeneous k :=
  hf.rename_isHomogeneous

theorem isHomogeneous_X_mul_ddiff (i : Fin n) (j : Fin (n + 1)) {f : MvPolynomial (Fin (n + 1)) K}
    {k : ℕ} (hf : f.IsHomogeneous k) : (X j * ddiff i f).IsHomogeneous k := by
  rcases k with _ | b
  · have hc : f = C (coeff 0 f) :=
      (totalDegree_eq_zero_iff_eq_C).mp (Nat.le_zero.mp hf.totalDegree_le)
    have h0 : ddiff i f = 0 := ddiff_eq (by
      rw [mul_zero, hc, sw, rename_C, sub_self])
    rw [h0, mul_zero]
    exact isHomogeneous_zero _ _ _
  · have hp : (X i.castSucc - X i.succ : MvPolynomial (Fin (n + 1)) K).IsHomogeneous 1 :=
      (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    have hd : (ddiff i f).IsHomogeneous b := by
      refine SymFun.isHomogeneous_of_mul_left hp (X_sub_X_ne_zero i) ?_
      rw [ddiff_spec, add_comm 1 b]
      exact hf.sub (isHomogeneous_sw i hf)
    have h := (isHomogeneous_X K j).mul hd
    rw [show 1 + b = b + 1 from Nat.add_comm 1 b] at h
    exact h

theorem isHomogeneous_hecke (t : K) (i : Fin n) {f : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hf : f.IsHomogeneous k) : (hecke t i f).IsHomogeneous k := by
  rw [hecke_apply, smul_eq_C_mul, smul_eq_C_mul]
  exact ((isHomogeneous_sw i hf).C_mul t).sub ((isHomogeneous_X_mul_ddiff i _ hf).C_mul _)

theorem isHomogeneous_heckeBar (t : K) (i : Fin n) {f : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hf : f.IsHomogeneous k) : (heckeBar t i f).IsHomogeneous k := by
  rw [heckeBar_apply, smul_eq_C_mul]
  exact (isHomogeneous_sw i hf).sub ((isHomogeneous_X_mul_ddiff i _ hf).C_mul _)

theorem isHomogeneous_listProd_heckeN (t : K) (l : List ℕ) {f : MvPolynomial (Fin (n + 1)) K}
    {k : ℕ} (hf : f.IsHomogeneous k) : ((l.map (heckeN n t)).prod f).IsHomogeneous k := by
  induction l with
  | nil => simpa using hf
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    unfold heckeN
    split_ifs
    · exact isHomogeneous_hecke t _ ih
    · exact ih

theorem isHomogeneous_listProd_heckeBarN (t : K) (l : List ℕ) {f : MvPolynomial (Fin (n + 1)) K}
    {k : ℕ} (hf : f.IsHomogeneous k) : ((l.map (heckeBarN n t)).prod f).IsHomogeneous k := by
  induction l with
  | nil => simpa using hf
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    unfold heckeBarN
    split_ifs
    · exact isHomogeneous_heckeBar t _ ih
    · exact ih

theorem isHomogeneous_delta (q : K) {f : MvPolynomial (Fin (n + 1)) K} {k : ℕ}
    (hf : f.IsHomogeneous k) : (delta q n f).IsHomogeneous k := by
  have hg : ∀ i, ((Fin.cons (C q⁻¹ * X (Fin.last n)) (fun i : Fin n => X i.castSucc) :
      Fin (n + 1) → MvPolynomial (Fin (n + 1)) K) i).IsHomogeneous 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (isHomogeneous_X K (Fin.last n)).C_mul q⁻¹
    · simpa using isHomogeneous_X K j.castSucc
  have h := hf.aeval _ hg
  rw [one_mul] at h
  exact h

/-- `ξ_i^{-1}` sends a homogeneous polynomial of degree `k` to a homogeneous polynomial of
degree `k`. -/
theorem isHomogeneous_xiInv (q t : K) (a : Fin (n + 1)) {f : MvPolynomial (Fin (n + 1)) K}
    {k : ℕ} (hf : f.IsHomogeneous k) : (xiInv q t n a f).IsHomogeneous k := by
  rw [xiInv, Module.End.mul_apply, Module.End.mul_apply, AlgHom.toLinearMap_apply]
  exact isHomogeneous_listProd_heckeBarN t _
    (isHomogeneous_delta q (isHomogeneous_listProd_heckeN t _ hf))

/-- A linear map preserving every homogeneous degree commutes with taking homogeneous
components. -/
theorem homogeneousComponent_map_of_isHomogeneous {σ : Type*}
    (φ : MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (hφ : ∀ (k : ℕ) (f : MvPolynomial σ K), f.IsHomogeneous k → (φ f).IsHomogeneous k) (d : ℕ)
    (f : MvPolynomial σ K) :
    homogeneousComponent d (φ f) = φ (homogeneousComponent d f) := by
  classical
  have hc : ∀ j, homogeneousComponent d (φ (homogeneousComponent j f)) =
      if d = j then φ (homogeneousComponent j f) else 0 := fun j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (hφ j _ (homogeneousComponent_isHomogeneous j f)))
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, map_sum]
  by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
  · rw [Finset.sum_eq_single d]
    · rw [hc, if_pos rfl]
    · intro j _ hjd
      rw [hc, if_neg (Ne.symm hjd)]
    · intro h
      exact absurd hd h
  · rw [Finset.sum_eq_zero, homogeneousComponent_eq_zero _ _ (by simp at hd; omega), map_zero]
    intro j hj
    rw [hc, if_neg]
    rintro rfl
    exact hd hj

theorem isSymmetric_homogeneousComponent {σ : Type*} {p : MvPolynomial σ K} (hp : p.IsSymmetric)
    (d : ℕ) : (homogeneousComponent d p).IsSymmetric := by
  intro e
  have h := homogeneousComponent_map_of_isHomogeneous (rename (R := K) e).toLinearMap
    (fun k f hf => hf.rename_isHomogeneous) d p
  simp only [AlgHom.toLinearMap_apply] at h
  rw [← h, hp e]

/-- For `deg f ≤ d`, the component of degree `d` of `Ξ_i f` is `ξ_i^{-1}` of the component of
degree `d` of `f` (Knop, proof of Theorem 3.9). -/
theorem homogeneousComponent_Xi {q t : K} (hg : Generic q t) (a : Fin (n + 1)) {d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.totalDegree ≤ d) :
    homogeneousComponent d (Xi q t n a f) = xiInv q t n a (homogeneousComponent d f) := by
  have h0 : homogeneousComponent d (Xi q t n a f - xiInv q t n a f) = 0 := by
    rcases totalDegree_Xi_sub_xiInv hg a f with h | h
    · rw [h, map_zero]
    · exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, homogeneousComponent_map_of_isHomogeneous (xiInv q t n a)
    (fun k f hf => isHomogeneous_xiInv q t a hf)]

/-- For generic `q`, `t` and a partition `λ`: on Knop's space `𝒫_λ` (`orbitSpace`, the polynomials
of degree at most `|λ|` that vanish at `μ̄` for every `μ ∉ Wλ` with `|μ| ≤ |λ|`), `Σ_i Ξ_i` is
multiplication by `Σ_i λ̄_i^{-1}` (Corollary 3.8 for `p = e_1`). -/
theorem sum_Xi_of_mem_orbitSpace {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ}
    (hl : Antitone lam) {f : MvPolynomial (Fin (n + 1)) K} (hf : f ∈ orbitSpace q t lam) :
    ∑ a, Xi q t n a f = (∑ a, (bar q t lam a)⁻¹) • f := by
  have key : ∀ a, Xi q t n a f = XiLin hg n a f := fun a => rfl
  simp only [key]
  rw [eq_sum_E_of_mem_orbitSpace hg hf]
  simp only [map_sum, map_smul, XiLin_apply, knop_q_alg_9603028v1_thm_3_6_xi_eigen hg, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun nu hnu => ?_
  have hs : sortC nu = lam := by
    rw [sortC_eq_of_inOrbit (mem_orbitFin.mp hnu), sortC_of_antitone hl]
  have hsum : ∑ a, (bar q t nu a)⁻¹ = ∑ a, (bar q t lam a)⁻¹ := by
    rw [bar_eq_bar_sortC q t nu, hs]
    exact Equiv.sum_comp (kPerm nu) (fun a => (bar q t lam a)⁻¹)
  rw [← Finset.sum_smul, ← Finset.mul_sum, hsum, mul_comm]

/-- **The top part of `P^K_λ`.** For generic `q`, `t` and a partition `λ` with `n + 1` parts (some
may be `0`), the homogeneous component `top(P^K_λ)` of degree `|λ|` of Knop's `P^K_λ` satisfies
`t^n D_{n+1}^1(q^{-1}, t^{-1}) top(P^K_λ) = (Σ_i λ̄_i^{-1}) top(P^K_λ)`. -/
theorem top_P_eigen {q t : K} (hg : Generic q t) {lam : Fin (n + 1) → ℕ} (hl : Antitone lam) :
    t ^ n • macD (n + 1) 1 q⁻¹ t⁻¹ (homogeneousComponent (size lam) (P q t lam)) =
      (∑ a, (bar q t lam a)⁻¹) • homogeneousComponent (size lam) (P q t lam) := by
  have hdeg := totalDegree_P_le hg lam
  have h2 := congrArg (homogeneousComponent (size lam))
    (sum_Xi_of_mem_orbitSpace hg hl (P_mem_orbitSpace hg lam))
  rw [map_sum, map_smul] at h2
  simp only [homogeneousComponent_Xi hg _ hdeg] at h2
  rw [← sum_xiInv_of_isSymmetric hg.t_ne_zero
    (isSymmetric_homogeneousComponent (isSymmetric_P hg lam) _)]
  exact h2

end TopPart

/-! ## Coefficient maps -/

section MapCoeff

open SymFun

variable {F' : Type*} [Field F'] (φ : K →+* F')

/-- A field homomorphism `φ` applied to the coefficients commutes with `T_{u, x_I}`:
`φ(T_{u, x_I} p) = T_{φ(u), x_I} φ(p)`. -/
theorem map_shiftOp {m : ℕ} (u : K) (I : Finset (Fin m)) (p : MvPolynomial (Fin m) K) :
    map φ (shiftOp u I p) = shiftOp (φ u) I (map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftOp]
  | add p r hp hr => rw [map_add, map_add, hp, hr, map_add, map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, shiftOp_X, map_X]
    split_ifs <;> simp

/-- A field homomorphism `φ` applied to the coefficients sends the Vandermonde product `a_δ` to
`a_δ`. -/
theorem map_vandermondeProd (m : ℕ) : map φ (vandermondeProd m K) = vandermondeProd m F' := by
  simp [vandermondeProd, map_prod]

/-- A field homomorphism `φ` applied to the coefficients sends the numerator `a_δ D_m^r f`
(`macDNum`) at `(q, t)` to the numerator at `(φ q, φ t)` of `φ(f)`. -/
theorem map_macDNum {m r : ℕ} (q t : K) (f : MvPolynomial (Fin m) K) :
    map φ (macDNum m r q t f) = macDNum m r (φ q) (φ t) (map φ f) := by
  simp only [macDNum, map_sum, map_mul, map_shiftOp, map_vandermondeProd]

/-- For symmetric `f`, a field homomorphism `φ` applied to the coefficients sends `D_m^r(q, t) f`
to `D_m^r(φ q, φ t) φ(f)`. -/
theorem map_macD {m r : ℕ} (q t : K) {f : MvPolynomial (Fin m) K} (hf : f.IsSymmetric) :
    map φ (macD m r q t f) = macD m r (φ q) (φ t) (map φ f) := by
  symm
  apply macD_eq_of_mul_eq (hf.map φ)
  rw [← map_vandermondeProd φ m, ← map_mul, macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd hf, map_macDNum]

/-- A field homomorphism `φ` applied to the coefficients sends `c p` to `φ(c) φ(p)`. -/
theorem map_smul' {m : ℕ} (c : K) (p : MvPolynomial (Fin m) K) :
    map φ (c • p) = φ c • map φ p := by
  rw [smul_eq_C_mul, map_mul, map_C, smul_eq_C_mul]

end MapCoeff

/-! ## Eigenvectors of `D_d^1` on `Λ^d` -/

section EigenUnique

open SymFun MacCongruence

theorem kernelIdentity_all (d : ℕ) : macdonald1995_vi_eq_3_12_kernel_identity_d1 macQ macT d := fun μ hμ s hs =>
  macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis (fun _ hr => macQ_pow_ne_one hr) _root_.macT_ne_zero μ hμ s hs

/-- `D_d^1 P_λ = (Σ_i q^{λ_i} t^{d-i}) P_λ` on `Λ^d`, `d = |λ|`: the eigenvalue equation of the
existence proof (`exists_isOrthoTriangular_eigen_of_operators`) with the uniqueness of the
family (`macdonald1995_vi_eq_4_7_uniqueness`). -/
theorem macE_P {Pm : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT Pm)
    (lam : YoungDiagram) :
    macE macQ macT lam.size (Pm lam) = macEigen macQ macT lam.size lam • Pm lam := by
  obtain ⟨P0, hP0, heig⟩ := exists_isOrthoTriangular_eigen_of_operators fun d =>
    isTriangularSelfAdjoint_macE d (kernelIdentity_all d)
  have h : P0 = Pm := macdonald1995_vi_eq_4_7_uniqueness hP0 hP
  rw [← h]
  exact heig lam

/-- The `P_ν` with `|ν| = d` span `Λ^d`. -/
theorem mem_span_P {Pm : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT Pm) {d : ℕ}
    {f : SymFun QQt} (hf : SymFun.IsHomogeneous f d) :
    f ∈ Submodule.span QQt (Pm '' {ν | ν.size = d}) := by
  rw [eq_sum_monomialSF hf]
  refine Submodule.sum_mem _ fun ν hν => Submodule.smul_mem _ _ ?_
  obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset _).1 hν
  have hνd : ν.size = d := size_eq_of_monCoeff_ne_zero hf h1 h2
  subst hνd
  have hmhom : SymFun.IsHomogeneous (monomialSF ν : SymFun QQt) ν.size :=
    isHomogeneous_monomialSF ν
  have hhom : SymFun.IsHomogeneous (monomialSF ν - Pm ν : SymFun QQt) ν.size :=
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) ν.size).sub_mem hmhom
      (IsOrthoTriangular.homogeneous hP ν)
  have hsupp : ∀ μ : YoungDiagram, μ.length ≤ ν.size →
      monCoeff ν.size μ (monomialSF ν - Pm ν) ≠ 0 →
        μ.DomLE ν ∧ μ ≠ ν ∧ μ.domMeasure < ν.domMeasure := by
    intro μ hμ hne
    rw [monCoeff_sub, monCoeff_monomialSF ν μ hμ] at hne
    by_cases hμν : μ = ν
    · subst hμν
      rw [if_pos rfl, IsOrthoTriangular.monic hP, sub_self] at hne
      exact absurd rfl hne
    · rw [if_neg hμν, zero_sub, neg_ne_zero] at hne
      have hdom := IsOrthoTriangular.triangular hP ν μ hμ hne
      exact ⟨hdom, hμν, YoungDiagram.domMeasure_lt hdom hμν⟩
  have hsub := mem_span_of_monCoeff hP ν ν.domMeasure _ hhom hsupp
  have hmono : Submodule.span QQt (Pm '' {μ | μ.DomLE ν ∧ μ ≠ ν}) ≤
      Submodule.span QQt (Pm '' {μ | μ.size = ν.size}) :=
    Submodule.span_mono (Set.image_mono fun μ hμ => hμ.1.1)
  have hPν : Pm ν ∈ Submodule.span QQt (Pm '' {μ | μ.size = ν.size}) :=
    Submodule.subset_span ⟨ν, rfl, rfl⟩
  have h3 := Submodule.add_mem _ (hmono hsub) hPν
  rwa [sub_add_cancel] at h3

/-- **Eigenvectors of `D_d^1`.** A homogeneous `G` of degree `d = |μ|` with
`D_d^1 G = (Σ_i q^{μ_i} t^{d-i}) G` and coefficient `1` at `m_μ` is `P_μ`. -/
theorem eq_P_of_macE {Pm : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT Pm)
    (μ : YoungDiagram) {G : SymFun QQt} (hG : SymFun.IsHomogeneous G μ.size)
    (hE : macE macQ macT μ.size G = macEigen macQ macT μ.size μ • G)
    (hm : monCoeff μ.size μ G = 1) : G = Pm μ := by
  set d := μ.size with hd
  have hq : ∀ r : ℕ, 0 < r → macQ ^ r ≠ 1 := fun _ hr => macQ_pow_ne_one hr
  have ht : ∀ r : ℕ, 0 < r → macT ^ r ≠ 1 := fun _ hr => macT_pow_ne_one hr
  have hPhom : ∀ ν : YoungDiagram, ν.size = d → SymFun.IsHomogeneous (Pm ν) d := fun ν hν =>
    hν ▸ IsOrthoTriangular.homogeneous hP ν
  have horth : ∀ ν : YoungDiagram, ν.size = d → ν ≠ μ → macForm macQ macT G (Pm ν) = 0 := by
    intro ν hν hne
    have hEν : macE macQ macT d (Pm ν) = macEigen macQ macT d ν • Pm ν := by
      rw [← hν]
      exact macE_P hP ν
    have h1 := macdonald1995_vi_eq_4_6_e_self_adjoint_of_kernel_identity hq ht (kernelIdentity_all d) hG (hPhom ν hν)
    rw [hE, hEν, macForm_smul_left, macForm_smul_right] at h1
    have hne' := macdonald1995_vi_sec_3_eigenvalues_distinct ν μ hν hd.symm hne
    have h2 : (macEigen macQ macT d ν - macEigen macQ macT d μ) *
        macForm macQ macT G (Pm ν) = 0 := by
      rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne')
  have hPP : macForm macQ macT (Pm μ) (Pm μ) ≠ 0 := fun h0 => by
    have h1 := macForm_anisotropic (Pm μ) h0
    have hm1 := IsOrthoTriangular.monic hP μ
    rw [h1, monCoeff_zero] at hm1
    exact zero_ne_one hm1
  set c := macForm macQ macT G (Pm μ) / macForm macQ macT (Pm μ) (Pm μ) with hc
  set D := G - c • Pm μ with hD
  have hDorth : ∀ x ∈ Pm '' {ν | ν.size = d}, diagForm (macWeight macQ macT) D x = 0 := by
    rintro _ ⟨ν, hν, rfl⟩
    have e : diagForm (macWeight macQ macT) D (Pm ν) =
        macForm macQ macT G (Pm ν) - c * macForm macQ macT (Pm μ) (Pm ν) := by
      rw [hD, diagForm_sub_left, ← macForm_smul_left]
      rfl
    rw [e]
    by_cases hνμ : ν = μ
    · subst hνμ
      rw [hc, div_mul_cancel₀ _ hPP, sub_self]
    · rw [horth ν hν hνμ, IsOrthoTriangular.orthogonal hP μ ν (Ne.symm hνμ), mul_zero, sub_zero]
  have hDspan : D ∈ Submodule.span QQt (Pm '' {ν | ν.size = d}) :=
    Submodule.sub_mem _ (mem_span_P hP hG)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, hd.symm, rfl⟩))
  have hD0 : D = 0 :=
    macForm_anisotropic D (diagForm_eq_zero_of_mem_span _ hDorth hDspan)
  have hGc : G = c • Pm μ := sub_eq_zero.mp hD0
  rw [hGc, monCoeff_smul, IsOrthoTriangular.monic hP μ, mul_one] at hm
  rw [hGc, hm, one_smul]

end EigenUnique

/-! ## (i): the top homogeneous part of Knop's `P_μ` is Macdonald's `P_μ` -/

section Main

open SymFun MacCongruence

theorem macEigen_eq_inv {ι : QQt →+* QQt} (hιq : ι macQ = macQ⁻¹) (hιt : ι macT = macT⁻¹)
    (n : ℕ) (μ : YoungDiagram) :
    macT ^ n * ι (∑ a : Fin (n + 1), (bar macQ macT (ydFun (n + 1) μ) a)⁻¹) =
      macEigen macQ macT (n + 1) μ := by
  rw [map_sum, Finset.mul_sum, macEigen]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [bar_of_antitone _ _ (antitone_ydFun _ _), map_inv₀, map_mul, map_pow, map_zpow₀, hιq, hιt]
  simp only [ydFun]
  have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.isLt
  rw [show n + 1 - 1 - (a : ℕ) = n - a by omega,
    show macT ^ n = macT ^ (n - a) * macT ^ (a : ℕ) by rw [← pow_add, Nat.sub_add_cancel ha],
    inv_zpow', neg_neg, zpow_natCast, inv_pow]
  have hq := _root_.macQ_ne_zero
  have ht := _root_.macT_ne_zero
  field_simp

/-- **(i) The top part** (Knop, Theorem 3.9, last sentence). For a partition `μ` of `n + 1`, the
homogeneous component of degree `|μ|` of Knop's symmetric interpolation polynomial `P_μ` in `n + 1`
variables is Macdonald's `P_μ(q, t)` in `n + 1` variables. Knop's statement is that the top part is
"a symmetric Macdonald polynomial". Proof: `top_P_eigen` and `eq_P_of_macE`, not Knop's. -/
theorem knop_q_alg_9603028v1_thm_3_9_top_part_sym_interp {Pm : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT Pm) {n : ℕ} {μ : YoungDiagram} (hμ : μ.size = n + 1) :
    homogeneousComponent μ.size (P macQ macT (ydFun (n + 1) μ)) = toPoly (n + 1) (Pm μ) := by
  have hg := generic_macQ_macT
  have hlen : μ.length ≤ n + 1 := hμ ▸ YoungDiagram.length_le_size μ
  have hl := antitone_ydFun (n + 1) μ
  have hsz : size (ydFun (n + 1) μ) = μ.size := size_ydFun hlen
  set F := homogeneousComponent μ.size (P macQ macT (ydFun (n + 1) μ)) with hFdef
  have hFs : F.IsSymmetric := isSymmetric_homogeneousComponent (isSymmetric_P hg _) _
  have hFh : F.IsHomogeneous μ.size := homogeneousComponent_isHomogeneous _ _
  have hFm : coeff (expVec μ (n + 1)) F = 1 := by
    rw [hFdef, coeff_homogeneousComponent, if_pos (degree_expVec hlen)]
    exact coeff_P_self hg hl
  have hE := top_P_eigen hg hl
  rw [hsz] at hE
  obtain ⟨ι, hιq, hιt⟩ := exists_inversion
  set G := map ι F with hGdef
  have hGs : G.IsSymmetric := hFs.map ι
  have hGh : G.IsHomogeneous μ.size := hFh.map ι
  have hD : macD (n + 1) 1 macQ macT G = macEigen macQ macT (n + 1) μ • G := by
    have h1 := congrArg (map ι) hE
    rw [map_smul', map_smul', map_macD ι _ _ hFs, map_inv₀, map_inv₀, hιq, hιt, inv_inv, inv_inv,
      map_pow, hιt] at h1
    rw [← macEigen_eq_inv hιq hιt n μ, mul_smul, ← h1, smul_smul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero _ _root_.macT_ne_zero), one_smul]
  obtain ⟨Gs, hGsh, hGs'⟩ := exists_homogeneous_toPoly_eq hGs hGh
  have hE' : macE macQ macT μ.size Gs = macEigen macQ macT μ.size μ • Gs := by
    refine toPoly_injective_of_homogeneous le_rfl (isHomogeneous_macE _ _ _ _)
      (isHomogeneous_smul hGsh _) ?_
    rw [toPoly_macE _ _ hGsh, map_smul, hμ, hGs', hD]
  have hm : monCoeff μ.size μ Gs = 1 := by
    rw [monCoeff, hμ, hGs', hGdef, coeff_map, hFm, map_one]
  have hGP := eq_P_of_macE hP μ hGsh hE' hm
  rw [hGP] at hGs'
  apply map_injective ι ι.injective
  rw [← hGdef, ← hGs', ← toPoly_map, macdonald1995_vi_eq_4_14_iv_p_fixed_by_inversion ι hιq hιt hP μ]

end Main

/-! ## (K1) -/

section K1

open SymFun MacCongruence

theorem powType_eq_zero_of_size {ρ : PowType} (h : ρ.size = 0) : ρ = 0 := by
  rw [PowType.size, Finsupp.sum, Finset.sum_eq_zero_iff] at h
  ext k
  by_contra hk
  rcases Nat.mul_eq_zero.mp (h k (Finsupp.mem_support_iff.mpr hk)) with h1 | h1
  · exact k.ne_zero h1
  · exact hk h1

/-- A symmetric function whose nonzero coefficients sit at `ρ` with `|ρ| = 0` is a constant. -/
theorem eq_C_of_size_zero {f : SymFun QQt} (h : ∀ ρ : PowType, coeff ρ f ≠ 0 → ρ.size = 0) :
    f = C (coeff 0 f) := by
  ext ρ
  rw [coeff_C]
  split_ifs with hρ
  · rw [hρ]
  · by_contra hne
    exact hρ (powType_eq_zero_of_size (h ρ hne)).symm

/-- **(K1).** For the Macdonald family `P` and the integral shifted Macdonald functions
`J#`, the homogeneous component of degree `|μ|` of `J#_μ` is `J_μ = c_μ P_μ`.

Proof. For `|μ| = n + 1 ≥ 1`, in `n + 1` variables `Y`, the bridge `toPoly_shiftedMacJ_eq_smul_P`
gives `φ_{n+1}(J#_μ) = s P^K_μ(Y)`, with Knop's symmetric interpolation polynomial `P^K_μ` and
`s = J#_μ(q^μ) / P^K_μ(μ̄)`. By `bridge_scalar_eq_macC`, `s = c_μ`, from the evaluation
`P^K_μ(μ̄) = u_μ c'_μ` (`eval_P_ydFun`). By `knop_q_alg_9603028v1_thm_3_9_top_part_sym_interp`, the component of
degree `|μ|` of `P^K_μ(Y)` is `P_μ(Y)`. The component of degree `|μ|` of `φ_{n+1}(J#_μ)` is the
image of the component of degree `|μ|` of `J#_μ`, and `toPoly (n + 1)` is injective on
homogeneous elements of degree `n + 1`. For `|μ| = 0` both sides are `1`. -/
theorem shiftedMacJ_top_holds {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js) (μ : YoungDiagram) :
    weightedHomogeneousComponent (fun k : ℕ+ => (k : ℕ)) μ.size (Js μ) = macJ macQ macT P μ := by
  rcases Nat.eq_zero_or_pos μ.size with h0 | hpos
  · have hcells : μ.cells = ∅ := Finset.card_eq_zero.mp h0
    have hlen0 : μ.length = 0 := by
      have := YoungDiagram.length_le_size μ
      omega
    have hJ : Js μ = C (coeff 0 (Js μ)) := eq_C_of_size_zero fun ρ hρ => by
      have := hJs.deg μ ρ hρ
      omega
    have hP0 : P μ = C (coeff 0 (P μ)) := eq_C_of_size_zero fun ρ hρ => by
      have h1 := IsOrthoTriangular.homogeneous hP μ hρ
      rw [weight_eq_size, h0] at h1
      exact h1
    have hval : coeff 0 (Js μ) = 1 := by
      have h1 := hJs.diag μ
      rw [hJ, shiftedEval, aeval_C, Algebra.algebraMap_self_apply] at h1
      rw [h1, uFactor, macNorm, hcells, Finset.prod_empty, h0, nPart_transpose, nPart, hlen0]
      simp
    have hmon : coeff 0 (P μ) = 1 := by
      have h1 := IsOrthoTriangular.monic hP μ
      rw [hP0, monCoeff, toPoly, aeval_C, MvPolynomial.algebraMap_eq, coeff_C, if_pos] at h1
      · exact h1
      · rw [h0]
        exact Subsingleton.elim _ _
    rw [h0, hJ, hval, macJ, macC, hcells, Finset.prod_empty, one_smul, hP0, hmon,
      weightedHomogeneousComponent_zero _ (fun i : ℕ+ => PNat.ne_zero i), coeff_C, if_pos rfl]
  · obtain ⟨n, hn⟩ : ∃ n, μ.size = n + 1 := ⟨μ.size - 1, by omega⟩
    have hlen : μ.length ≤ n + 1 := hn ▸ YoungDiagram.length_le_size μ
    have hbr := toPoly_shiftedMacJ_eq_smul_P hJs μ hlen
    rw [bridge_scalar_eq_macC hJs hlen] at hbr
    have h2 := congrArg (homogeneousComponent μ.size) hbr
    rw [← toPoly_weightedHomogeneousComponent,
      weightedHomogeneousComponent_constShift _ (hJs.deg μ), map_smul,
      knop_q_alg_9603028v1_thm_3_9_top_part_sym_interp hP hn] at h2
    refine toPoly_injective_of_homogeneous (N := n + 1) hn.le
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (isHomogeneous_macJ hP μ) ?_
    rw [h2, macJ, map_smul]

end K1

end KnopTopPart
