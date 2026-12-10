import StanleyConj.GeoJackWalls

/-!
# The wall factorization of the master lattice sum

Proves that the master lattice sum `𝔤_n`, multiplied by the product of the `n²` factors `1 - M_e`,
is a Laurent polynomial, and that modulo `1 - M_kl` this product equals an explicit product over
the boxes of the `n × n` array (`uall_gMac_laurent`, `uall_gMac_wall`). No other file of the
library uses these two theorems.

`gMac n` (`GeoPolynomials.lean`) is the residue expansion of the master sum
`𝔤_n = ∑_j ∏_i (1 - κ M_ij)/(1 - M_ij) ∏_{i ≠ j} (1 - κ C_i/C_j)/(1 - C_i/C_j)`
(`wall_factorization_2.tex`, Lemma 4.17), where `M_ij = ξ_i C_j`, `ξ_i = e^{row_i}`,
`C_j = e^{col_j}` and `κ = tonq n = t/q = e^{-β}`. `Uall n = ∏_e (1 - M_e)` is the product over
all `n²` boxes.

**Sources.** `wall_factorization_2.tex` (`stanley/hidden_structure_2/`, version of 7 December
2026), Theorem 5.1 (`thm:gwallsub`), with Theorem 4.18 (`thm:wallfacttri`) and Lemma 4.17
(`lem:residues`). These results are ours and unpublished. The statements were checked for
`n = 1, 2, 3, 4` by `checks/wall_main_statement_check.sage`.

* `uall_gMac_laurent` (Theorem `thm:gwallsub`, first sentence): `Uall n · gMac n` is a Laurent
  polynomial.
* `uall_gMac_wall` (Theorem `thm:gwallsub`): for every box `b = (k, l)`, modulo `1 - M_kl`,
  `Uall n · gMac n ≡ ∏_{e ∈ cross} (1 - κ M_e) ∏_{e ∉ cross} (1 - M_e)`, where the cross of `b`
  consists of the `2n - 1` boxes of row `k` and column `l`, the box `b` included. The quotient
  is a Laurent polynomial.

## Proof

The paper proves the Laurent property by the triangulation expansion (Lemma
`thm:triexpansion`). This file uses the residue expansion only. In the polynomial ring
`ℚ[row, col, β]`, write `x_i = X row_i`, `c_j = X col_j`, `b = X β`, so that
`M_ij = x_i c_j` and `κ = b⁻¹`.

1. After multiplication by `Uall n`, the `j`-th term of `gMac n` is
   `N_j / (b^{2n-1} D_j)` with `D_j = ∏_{j' ≠ j} (c_j - c_j')` and the polynomial
   `N_j = ∏_i (b - x_i c_j) · ∏_i ∏_{j' ≠ j} (1 - x_i c_j') · ∏_{j' ≠ j} (b c_j - c_j')`
   (`term_eq`). With the Vandermonde product `V = D_j W_j` of `GeoJackPoly.lean`,
   `V · Uall n · gMac n = b^{-(2n-1)} ∑_j N_j W_j`. The polynomial `∑_j N_j W_j` changes sign
   under every transposition of the `c_j`, so `V` divides it (`Vp_dvd_sum_mul_Wp`), with
   quotient `Q`. Then `Uall n · gMac n = b^{-(2n-1)} Q` (`uall_gMac_eq`).
2. Let `u = 1 - x_k c_l` and let `Π` be the polynomial
   `∏_{e ∈ cross} (b - x_e c_e) ∏_{e ∉ cross} (1 - x_e c_e)`, so that the product of the
   statement is `b^{-(2n-1)} Π` (`cross_eq`). For `j ≠ l`, `u` divides `N_j`, since the box
   `(k, l)` lies in the second product of `N_j`. For `j = l`, both `N_l` and `Π D_l` contain
   `∏_i (b - x_i c_l) ∏_{i ≠ k, j' ≠ l} (1 - x_i c_j')`, and the remaining factors satisfy
   `(1 - x_k c_j')(b c_l - c_j') - (b - x_k c_j')(c_l - c_j') = u (b - 1) c_j'`. Hence `u`
   divides `V (Q - Π) = ∑_j N_j W_j - Π D_l W_l`, say `V (Q - Π) = u S` (`dvd_PpM_sub`).
   Substituting `c_a ↦ c_b` for `a < b` sends `V` to `0` and `u` to a nonzero polynomial, so
   `S` vanishes under the substitution and `V` divides `S` (`Vp_dvd_of_rename`). Cancelling `V`
   gives `Q - Π = u S'` (`QM_sub_PiC`), and the quotient of the statement is `b^{-(2n-1)} S'`.
-/

open MvPolynomial

namespace Geo

noncomputable section

/-- The product of the upper factors `1 - M_e` over all `n²` boxes. -/
def Uall (n : ℕ) : SymFrac n := ∏ e : Fin n × Fin n, (1 - Mij e.1 e.2)

/-- A Laurent polynomial in the generators: a polynomial times a Laurent monomial. -/
def IsLaurentW {n : ℕ} (x : SymFrac n) : Prop :=
  ∃ (p : MvPolynomial (GBasis n) ℚ) (γ : Wt n), x = algebraMap _ _ p * expW γ

namespace MacWalls

open Finset Equiv JackPoly

variable {n : ℕ}

/-! ### Laurent monomials -/

theorem X_alg_ne_zero (b : GBasis n) :
    algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X b) ≠ 0 :=
  JackWalls.alg_ne_zero (X_ne_zero b)

/-- The Laurent monomial of a sum is the product of the Laurent monomials:
`e^{γ + δ} = e^γ e^δ` in `SymFrac n`. -/
theorem expW_add (γ δ : Wt n) : expW (γ + δ) = expW γ * expW δ :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _)
    (fun b k₁ k₂ => zpow_add₀ (X_alg_ne_zero b) k₁ k₂)

/-- For a basis element `b` of `Wt n` and `k ∈ ℤ`, the Laurent monomial `e^{k b}` is the `k`-th
power of the variable `X b` in `SymFrac n`. -/
theorem expW_single (b : GBasis n) (k : ℤ) :
    expW (Finsupp.single b k) = algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X b) ^ k := by
  simp [expW, Finsupp.prod_single_index]

/-- `C_j = e^{col_j}` is the variable `X col_j`. -/
theorem expW_col (j : Fin n) :
    expW (col j) = algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X (.col j)) := by
  rw [col, expW_single, zpow_one]

/-- `M_ij = X row_i · X col_j`. -/
theorem Mij_eq (i j : Fin n) :
    Mij i j = algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X (.row i) * X (.col j)) := by
  rw [Mij, tt, expW_add, row, col, expW_single, expW_single, zpow_one, zpow_one, map_mul]

/-- `κ = e^{-β}` is the inverse of the variable `X β`. -/
theorem tonq_eq :
    tonq n = (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X .beta))⁻¹ := by
  rw [tonq, bet, ← Finsupp.single_neg, expW_single, zpow_neg, zpow_one]

/-- The Laurent monomial `e^{-(2n-1)β}` is the inverse of `b^{2n-1}`, where `b = X β` in
`SymFrac n`. -/
theorem expW_wexp :
    expW (Finsupp.single GBasis.beta (-((2 * n - 1 : ℕ) : ℤ))) =
      (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X .beta) ^ (2 * n - 1))⁻¹ := by
  rw [expW_single, zpow_neg, zpow_natCast]

theorem one_sub_X_mul_X_ne_zero (a b : GBasis n) :
    (1 - X a * X b : MvPolynomial (GBasis n) ℚ) ≠ 0 := by
  intro h
  have := congrArg (eval fun _ => (0 : ℚ)) h
  simp at this

theorem rename_one_sub_X_mul_X_ne_zero (ρ : GBasis n → GBasis n) (a b : GBasis n) :
    rename ρ (1 - X a * X b : MvPolynomial (GBasis n) ℚ) ≠ 0 := by
  rw [map_sub, map_one, map_mul, rename_X, rename_X]
  exact one_sub_X_mul_X_ne_zero _ _

/-! ### The polynomials `N_j` -/

/-- `∏_i (b - x_i c_j)`. -/
def SpM (j : Fin n) : MvPolynomial (GBasis n) ℚ := ∏ i, (X .beta - X (.row i) * X (.col j))

/-- `∏_i ∏_{j' ≠ j} (1 - x_i c_j')`. -/
def RpM (j : Fin n) : MvPolynomial (GBasis n) ℚ :=
  ∏ i, ∏ j' ∈ univ.erase j, (1 - X (.row i) * X (.col j'))

/-- `∏_{j' ≠ j} (b c_j - c_j')`. -/
def EpM (j : Fin n) : MvPolynomial (GBasis n) ℚ :=
  ∏ j' ∈ univ.erase j, (X .beta * X (.col j) - X (.col j'))

/-- `N_j = ∏_i (b - x_i c_j) · ∏_i ∏_{j' ≠ j} (1 - x_i c_j') · ∏_{j' ≠ j} (b c_j - c_j')`. -/
def NpM (j : Fin n) : MvPolynomial (GBasis n) ℚ := SpM j * RpM j * EpM j

/-- `∑_j N_j W_j`, equal to `b^{2n-1} V · Uall n · gMac n`. -/
def PpM (n : ℕ) : MvPolynomial (GBasis n) ℚ := ∑ j, NpM j * Wp j

theorem rename_SpM (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (SpM j) = SpM (τ j) := by
  simp [SpM, colMap]

theorem rename_RpM (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (RpM j) = RpM (τ j) := by
  simp only [RpM, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_erase_perm τ j
    (fun j' => (1 - X (GBasis.row i) * X (GBasis.col j') : MvPolynomial (GBasis n) ℚ))]
  simp [colMap]

theorem rename_EpM (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (EpM j) = EpM (τ j) := by
  have h := prod_erase_perm τ j
    (fun j' => (X .beta * X (.col (τ j)) - X (.col j') : MvPolynomial (GBasis n) ℚ))
  rw [EpM, EpM, map_prod, ← h]
  simp [colMap]

theorem rename_NpM (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (NpM j) = NpM (τ j) := by
  rw [NpM, NpM, map_mul, map_mul, rename_SpM, rename_RpM, rename_EpM]

/-! ### Divisibility by the Vandermonde product -/

/-- `V` divides every polynomial that vanishes under each substitution `c_a ↦ c_b`, `a < b`. -/
theorem Vp_dvd_of_rename {f : MvPolynomial (GBasis n) ℚ}
    (h : ∀ a b : Fin n, a < b → rename (replaceVar (GBasis.col a) (GBasis.col b)) f = 0) :
    Vp n ∣ f := by
  rw [Vp_eq_prod]
  refine prod_X_sub_X_dvd (κ := (_ : Fin n) × Fin n) (fun x => GBasis.col x.1)
    (fun x => GBasis.col x.2) _ ?_ f ?_
  · rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy h
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx hy
    rw [replaceVar_col, replaceVar_col, GBasis.col.injEq] at h
    obtain ⟨rfl, rfl⟩ := replaceVar_eq_replaceVar_imp hx hy h
    rfl
  · rintro ⟨x₁, x₂⟩ hx
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    exact h x₁ x₂ hx

/-- If the polynomials `F_j` are permuted by the permutations of the `c_j`, then `V` divides
`∑_j F_j W_j`. -/
theorem Vp_dvd_sum_mul_Wp (F : Fin n → MvPolynomial (GBasis n) ℚ)
    (hF : ∀ (τ : Perm (Fin n)) (j : Fin n), rename (colMap τ) (F j) = F (τ j)) :
    Vp n ∣ ∑ j, F j * Wp j := by
  have hsym : ∀ τ : Perm (Fin n), rename (colMap τ) (∑ j, F j * Wp j) =
      (Perm.sign τ : ℤ) • ∑ j, F j * Wp j := by
    intro τ
    simp only [map_sum, map_mul, hF, rename_Wp, mul_smul_comm, smul_sum]
    exact Fintype.sum_equiv τ _ _ fun _ => rfl
  refine Vp_dvd_of_rename fun a b hab => rename_replaceVar_eq_zero two_ne_zero ?_
  rw [← colMap_swap, hsym, Perm.sign_swap hab.ne]
  simp

theorem Vp_dvd_PpM : Vp n ∣ PpM n := Vp_dvd_sum_mul_Wp NpM rename_NpM

/-- The quotient `Q = PpM n / V`. -/
def QM (n : ℕ) : MvPolynomial (GBasis n) ℚ := Classical.choose (Vp_dvd_PpM (n := n))

theorem PpM_eq : PpM n = Vp n * QM n := Classical.choose_spec (Vp_dvd_PpM (n := n))

/-! ### `Uall n · gMac n = b^{-(2n-1)} Q` -/

/-- The `j`-th term of `gMac n`, multiplied by `V · Uall n`, is `b^{-(2n-1)} N_j W_j`. -/
theorem term_eq (j : Fin n) :
    algebraMap _ (SymFrac n) (Vp n) * (Uall n *
      ((∏ i : Fin n, (1 - tonq n * Mij i j) / (1 - Mij i j)) *
        ∏ i ∈ univ.erase j,
          (1 - tonq n * expW (col i) / expW (col j)) / (1 - expW (col i) / expW (col j)))) =
    algebraMap _ (SymFrac n) (NpM j * Wp j) *
      (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X .beta) ^ (2 * n - 1))⁻¹ := by
  set φ := algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) with hφ
  have hb : φ (X .beta) ≠ 0 := X_alg_ne_zero _
  have h1 : ∏ i : Fin n, (1 - tonq n * Mij i j) / (1 - Mij i j) =
      φ (SpM j) / (φ (X .beta) ^ n * φ (∏ i : Fin n, (1 - X (.row i) * X (.col j)))) := by
    have e1 : ∀ i : Fin n,
        1 - tonq n * Mij i j = φ (X .beta - X (.row i) * X (.col j)) / φ (X .beta) := by
      intro i
      rw [tonq_eq, Mij_eq, map_sub, ← hφ]
      field_simp
    have e2 : ∀ i : Fin n, 1 - Mij i j = φ (1 - X (.row i) * X (.col j)) := by
      intro i
      rw [Mij_eq, map_sub, map_one]
    rw [prod_div_distrib, prod_congr rfl fun i _ => e1 i, prod_congr rfl fun i _ => e2 i,
      prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← map_prod, ← map_prod, SpM,
      div_div]
  have h2 : ∏ i ∈ univ.erase j,
      (1 - tonq n * expW (col i) / expW (col j)) / (1 - expW (col i) / expW (col j)) =
      φ (EpM j) / (φ (X .beta) ^ (n - 1) * φ (Dp j)) := by
    have e : ∀ i ∈ univ.erase j,
        (1 - tonq n * expW (col i) / expW (col j)) / (1 - expW (col i) / expW (col j)) =
        φ (X .beta * X (.col j) - X (.col i)) / (φ (X .beta) * φ (X (.col j) - X (.col i))) := by
      intro i hi
      have hc : φ (X (.col j)) ≠ 0 := X_alg_ne_zero _
      have hd : φ (X (.col j)) - φ (X (.col i)) ≠ 0 := by
        rw [← map_sub]
        exact JackWalls.alg_ne_zero
          (sub_ne_zero.2 (X_injective.ne (by simpa using (ne_of_mem_erase hi).symm)))
      rw [tonq_eq, expW_col, expW_col, map_sub, map_sub, map_mul, ← hφ]
      field_simp
    rw [prod_congr rfl e, prod_div_distrib, prod_mul_distrib, prod_const,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, ← map_prod, ← map_prod, EpM,
      Dp]
  have hU : Uall n = φ (∏ i : Fin n, (1 - X (.row i) * X (.col j))) * φ (RpM j) := by
    rw [← map_mul, RpM, ← prod_mul_distrib, map_prod, Uall, Fintype.prod_prod_type]
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_prod_erase univ _ (mem_univ j), map_mul, map_prod]
    simp only [Mij_eq, map_sub, map_one, ← hφ]
  have hT : φ (∏ i : Fin n, (1 - X (.row i) * X (.col j))) ≠ 0 :=
    JackWalls.alg_ne_zero (prod_ne_zero_iff.2 fun i _ => one_sub_X_mul_X_ne_zero _ _)
  have hD : φ (Dp j) ≠ 0 := JackWalls.alg_ne_zero (Dp_ne_zero j)
  have hn : 2 * n - 1 = n + (n - 1) := by have := j.pos; omega
  rw [h1, h2, hU, Vp_eq j, NpM, hn, pow_add]
  simp only [map_mul]
  generalize φ (∏ i : Fin n, (1 - X (.row i) * X (.col j))) = T at hT ⊢
  generalize φ (Dp j) = D at hD ⊢
  field_simp

theorem Vp_mul_Uall_gMac :
    algebraMap _ (SymFrac n) (Vp n) * (Uall n * gMac n) =
      algebraMap _ (SymFrac n) (PpM n) *
        (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X .beta) ^ (2 * n - 1))⁻¹ := by
  rw [gMac, mul_sum, mul_sum, PpM, map_sum, sum_mul]
  exact sum_congr rfl fun j _ => term_eq j

/-- `Uall n · gMac n = b^{-(2n-1)} Q`. -/
theorem uall_gMac_eq :
    Uall n * gMac n = algebraMap _ (SymFrac n) (QM n) *
      (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X .beta) ^ (2 * n - 1))⁻¹ := by
  have hV : algebraMap _ (SymFrac n) (Vp n) ≠ 0 := JackWalls.alg_ne_zero Vp_ne_zero
  apply mul_left_cancel₀ hV
  rw [Vp_mul_Uall_gMac, PpM_eq, map_mul, mul_assoc]

/-! ### The wall -/

/-- `Π = ∏_{e ∈ cross} (b - x_e c_e) ∏_{e ∉ cross} (1 - x_e c_e)` for the cross of `(k, l)`. -/
def PiC (k l : Fin n) : MvPolynomial (GBasis n) ℚ :=
  ∏ e : Fin n × Fin n, if InCross k l e then X .beta - X (.row e.1) * X (.col e.2)
    else 1 - X (.row e.1) * X (.col e.2)

/-- The cross of a box has `2n - 1` boxes. -/
theorem card_cross (k l : Fin n) : (univ.filter (InCross k l)).card = 2 * n - 1 := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n × Fin n)))
    (InCross k l)
  have h2 : univ.filter (fun b => ¬ InCross k l b) = (univ.erase k) ×ˢ (univ.erase l) := by
    ext ⟨i, j⟩
    simp [InCross, not_or]
  rw [h2, card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _)] at h1
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k.pos; omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have : (univ.filter (InCross k l)).card = 2 * m + 1 := by nlinarith
  omega

/-- The product of the statement of the wall is `b^{-(2n-1)} Π`. -/
theorem cross_eq (k l : Fin n) :
    ∏ e : Fin n × Fin n,
      (if InCross k l e then 1 - tonq n * Mij e.1 e.2 else 1 - Mij e.1 e.2) =
    algebraMap _ (SymFrac n) (PiC k l) *
      (algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) (X .beta) ^ (2 * n - 1))⁻¹ := by
  set φ := algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) with hφ
  have hb : φ (X .beta) ≠ 0 := X_alg_ne_zero _
  have he : ∀ x : Fin n × Fin n,
      (if InCross k l x then 1 - tonq n * Mij x.1 x.2 else 1 - Mij x.1 x.2) =
      φ (if InCross k l x then X GBasis.beta - X (GBasis.row x.1) * X (GBasis.col x.2)
        else 1 - X (GBasis.row x.1) * X (GBasis.col x.2)) *
      (if InCross k l x then (φ (X GBasis.beta))⁻¹ else 1) := by
    intro x
    split_ifs
    · rw [tonq_eq, Mij_eq, map_sub, ← hφ]
      field_simp
    · rw [Mij_eq, map_sub, map_one, mul_one]
  rw [prod_congr rfl fun x _ => he x, prod_mul_distrib, ← map_prod]
  congr 1
  rw [prod_ite, prod_const, prod_const_one, mul_one, card_cross, inv_pow]

theorem dvd_RpM {k l j : Fin n} (hj : j ≠ l) :
    (1 - X (GBasis.row k) * X (GBasis.col l) : MvPolynomial (GBasis n) ℚ) ∣ RpM j := by
  have h1 : (1 - X (GBasis.row k) * X (GBasis.col l) : MvPolynomial (GBasis n) ℚ) ∣
      ∏ j' ∈ univ.erase j, (1 - X (GBasis.row k) * X (GBasis.col j')) :=
    dvd_prod_of_mem (fun j' => (1 - X (GBasis.row k) * X (GBasis.col j') :
      MvPolynomial (GBasis n) ℚ)) (mem_erase.2 ⟨hj.symm, mem_univ l⟩)
  exact h1.trans (dvd_prod_of_mem (fun i => ∏ j' ∈ univ.erase j,
    (1 - X (GBasis.row i) * X (GBasis.col j') : MvPolynomial (GBasis n) ℚ)) (mem_univ k))

/-- If `u` divides each `f_i - g_i`, it divides `∏ f_i - ∏ g_i`. -/
theorem dvd_prod_sub_prod {ι A : Type*} [CommRing A] (u : A) (s : Finset ι) (f g : ι → A)
    (h : ∀ i ∈ s, u ∣ f i - g i) : u ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have e : f a * ∏ i ∈ t, f i - g a * ∏ i ∈ t, g i =
        f a * (∏ i ∈ t, f i - ∏ i ∈ t, g i) + (f a - g a) * ∏ i ∈ t, g i := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (ih fun i hi => h i (mem_insert_of_mem hi)) _)
      (dvd_mul_of_dvd_left (h a (mem_insert_self a t)) _)

/-- `u = 1 - x_k c_l` divides `N_l - Π D_l`. -/
theorem dvd_NpM_sub (k l : Fin n) :
    (1 - X (GBasis.row k) * X (GBasis.col l) : MvPolynomial (GBasis n) ℚ) ∣
      NpM l - PiC k l * Dp l := by
  set Z : MvPolynomial (GBasis n) ℚ :=
    ∏ i ∈ univ.erase k, ∏ j ∈ univ.erase l, (1 - X (.row i) * X (.col j)) with hZ
  have hPi : PiC k l = SpM l *
      ((∏ j ∈ univ.erase l, (X GBasis.beta - X (GBasis.row k) * X (GBasis.col j))) * Z) := by
    rw [PiC, Fintype.prod_prod_type,
      prod_congr rfl fun i _ => (mul_prod_erase univ _ (mem_univ l)).symm, prod_mul_distrib]
    congr 1
    · rw [SpM]
      exact prod_congr rfl fun i _ => by simp [InCross]
    · rw [← mul_prod_erase univ _ (mem_univ k)]
      congr 1
      · exact prod_congr rfl fun j _ => by simp [InCross]
      · exact prod_congr rfl fun i hi => prod_congr rfl fun j hj => by
          simp [InCross, ne_of_mem_erase hi, ne_of_mem_erase hj]
  have hR : RpM l = (∏ j ∈ univ.erase l, (1 - X (.row k) * X (.col j))) * Z := by
    rw [RpM, ← mul_prod_erase univ _ (mem_univ k)]
  have e : NpM l - PiC k l * Dp l = SpM l * Z *
      ((∏ j ∈ univ.erase l, (1 - X (.row k) * X (.col j))) * EpM l -
        (∏ j ∈ univ.erase l, (X .beta - X (.row k) * X (.col j))) * Dp l) := by
    rw [NpM, hPi, hR]
    ring
  rw [e]
  apply dvd_mul_of_dvd_right
  rw [EpM, Dp, ← prod_mul_distrib, ← prod_mul_distrib]
  refine dvd_prod_sub_prod _ _ _ _ fun j _ => ⟨(X .beta - 1) * X (.col j), by ring⟩

/-- `u` divides `∑_j N_j W_j - Π V`. -/
theorem dvd_PpM_sub (k l : Fin n) :
    (1 - X (GBasis.row k) * X (GBasis.col l) : MvPolynomial (GBasis n) ℚ) ∣
      PpM n - PiC k l * Vp n := by
  rw [PpM, ← add_sum_erase univ _ (mem_univ l), Vp_eq l]
  have e : NpM l * Wp l + ∑ j ∈ univ.erase l, NpM j * Wp j - PiC k l * (Dp l * Wp l) =
      (NpM l - PiC k l * Dp l) * Wp l + ∑ j ∈ univ.erase l, NpM j * Wp j := by ring
  rw [e]
  refine dvd_add (dvd_mul_of_dvd_left (dvd_NpM_sub k l) _) (dvd_sum fun j hj => ?_)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_RpM (ne_of_mem_erase hj)) _) _) _

/-- `Q - Π = u S'` for a polynomial `S'`. -/
theorem QM_sub_PiC (k l : Fin n) :
    ∃ S : MvPolynomial (GBasis n) ℚ,
      QM n - PiC k l = (1 - X (GBasis.row k) * X (GBasis.col l)) * S := by
  obtain ⟨S, hS⟩ := dvd_PpM_sub k l
  have hVS : Vp n ∣ S := Vp_dvd_of_rename fun a b hab => by
    have h := congrArg (rename (replaceVar (GBasis.col a) (GBasis.col b))) hS
    rw [PpM_eq, map_sub, map_mul, map_mul, map_mul, rename_replaceVar_Vp hab.ne, zero_mul,
      mul_zero, sub_zero, eq_comm] at h
    exact (mul_eq_zero.1 h).resolve_left (rename_one_sub_X_mul_X_ne_zero _ _ _)
  obtain ⟨S', rfl⟩ := hVS
  refine ⟨S', mul_left_cancel₀ (Vp_ne_zero (n := n)) ?_⟩
  linear_combination hS - PpM_eq (n := n)

end MacWalls

open MacWalls

/-- **Theorem 5.1, first sentence** (`wall_factorization_2.tex`, `thm:gwallsub`).
`Uall n · gMac n` is a Laurent polynomial in the generators. Proved from `uall_gMac_eq`. -/
theorem uall_gMac_laurent (n : ℕ) : IsLaurentW (Uall n * gMac n) :=
  ⟨QM n, Finsupp.single GBasis.beta (-((2 * n - 1 : ℕ) : ℤ)), by
    rw [uall_gMac_eq, expW_wexp]⟩

/-- **Theorem 5.1** (`wall_factorization_2.tex`, `thm:gwallsub`). For the box `(k, l)`, modulo
`1 - M_kl`, `Uall n · gMac n` is congruent to the product of `1 - κ M_e` over the `2n - 1` boxes
`e` of row `k` and column `l` and of `1 - M_e` over the other boxes, and the quotient is a
Laurent polynomial. -/
theorem uall_gMac_wall (n : ℕ) (k l : Fin n) : ∃ y, IsLaurentW y ∧
    Uall n * gMac n - ∏ e : Fin n × Fin n,
      (if InCross k l e then 1 - tonq n * Mij e.1 e.2 else 1 - Mij e.1 e.2) =
      (1 - Mij k l) * y := by
  obtain ⟨S, hS⟩ := QM_sub_PiC k l
  refine ⟨algebraMap _ (SymFrac n) S *
      expW (Finsupp.single GBasis.beta (-((2 * n - 1 : ℕ) : ℤ))), ⟨S, _, rfl⟩, ?_⟩
  have hM : 1 - Mij k l =
      algebraMap _ (SymFrac n) (1 - X (.row k) * X (.col l) : MvPolynomial (GBasis n) ℚ) := by
    rw [Mij_eq, map_sub, map_one]
  rw [uall_gMac_eq, cross_eq, expW_wexp, hM, ← sub_mul, ← map_sub, hS, map_mul, mul_assoc]

end

end Geo
