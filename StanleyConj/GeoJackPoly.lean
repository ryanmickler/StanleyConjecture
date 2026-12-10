import StanleyConj.GeoStatements
import StanleyConj.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# `W_C` and `P_C` are polynomials; the divisibility lemma

This file proves that `W_C` and `P_C` are polynomials and the divisibility lemma, the first part of
the identification `𝒞(𝒫) = ε P_C` by walls, without the fixed-point formula. The notation (`𝒫`,
`t_ij = row_i + col_j`, `β`, `hookLp`, `𝔤^J_n`, `W_C`, `P_C`) is that of `GeoVarieties.lean` and
`GeoPolynomials.lean`, and `ε = (-1)^{C(n,2)}` (`eps`).

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`, version of 10 December 2026),
ours and unpublished: §12 ("What the walls determine") and §17. The argument:

1. `𝒞(𝒫)` and `ε P_C` satisfy the `n²` lattice walls and the pivot wall, congruences modulo
   `n² + 1` pairwise non-proportional linear forms, so their difference is `c · hookLp · ∏ t_ij`
   (`eq_C_mul_prod_of_mem_span`, this file).
2. The reverse walls `t_ac = β` and induction on `n` from `n = 2` give `c = 0`.

The walls of `P_C` are in `GeoJackWalls.lean`, and those of `𝒞(𝒫)` in `GeoClassWalls.lean` and
`GeoClassWallsReverse.lean` (`positivity_notes.md` §17).

Without the sign, `WuF n = ∏_{i,j} t_ij · 𝔤^J_n` and
`PuF n = ∏_{i,j} t_ij · (hookLp 𝔤^J_n - hookLp + β)`, the products over all `n²` lattice boxes
without signs. Then `W_C = ε WuF` and `P_C = ε PuF` (`WC_eq_eps_mul`, `PC_eq_eps_mul`), so the
identification `𝒞(𝒫) = ε P_C` reads `𝒞(𝒫) = PuF n`, and `𝒞(𝒩) = -ε W_C` reads
`𝒞(𝒩) = -WuF n`.

* `exists_poly_WuF`: `WuF n` is a homogeneous polynomial of degree `n²`. The factors `t_ij` cancel
  the denominators `t_ij` of `𝔤^J_n`. The denominators `col_j - col_j'` cancel because the sum
  over `j`, multiplied by the Vandermonde product `V` in the `col_j`, is a polynomial that changes
  sign under every transposition of the `col_j`, hence is divisible by `V` (`prod_X_sub_X_dvd`,
  `rename_replaceVar_eq_zero`, `Vandermonde.lean`).
* `exists_poly_PuF`: `PuF n` is a homogeneous polynomial of degree `n² + 1`.
* `eq_C_mul_prod_of_mem_span`: a homogeneous polynomial of degree `k` over `ℚ` that is divisible
  by each of `k` pairwise non-proportional nonzero linear forms is a constant multiple of their
  product.
* `tt_hookLp_pairwise`: the `n² + 1` forms `t_ij` and `hookLp n` are pairwise non-proportional
  for `n ≥ 2`.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

/-- `WuF n = ∏_{i,j} t_ij · 𝔤^J_n`, the product over all lattice boxes, without signs. -/
def WuF (n : ℕ) : SymFrac n :=
  (∏ b : Fin n × Fin n, linF (tt b.1 b.2)) * gJ n

/-- `PuF n = ∏_{i,j} t_ij · (hookLp 𝔤^J_n - hookLp + β)`. -/
def PuF (n : ℕ) : SymFrac n :=
  (∏ b : Fin n × Fin n, linF (tt b.1 b.2)) *
    (linF (hookLp n) * gJ n - linF (hookLp n) + linF bet)

namespace JackPoly

/-! ### Linear forms -/

section Lin

variable {G : Type*}

/-- The linear form of a sum of weights is the sum of their linear forms. -/
theorem lin_add (α β : G →₀ ℤ) : lin (α + β) = lin α + lin β := by
  unfold lin
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; rw [map_add, add_mul])]

/-- `lin (-γ) = -lin γ`. -/
theorem lin_neg (γ : G →₀ ℤ) : lin (-γ) = -lin γ := by
  unfold lin
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  simp [Finsupp.sum]

/-- `lin (α - β) = lin α - lin β`. -/
theorem lin_sub (α β : G →₀ ℤ) : lin (α - β) = lin α - lin β := by
  rw [sub_eq_add_neg, lin_add, lin_neg, sub_eq_add_neg]

/-- The linear form of the basis element `b` is the variable `X b`. -/
theorem lin_single_one (b : G) : lin (Finsupp.single b 1) = X b := by
  unfold lin
  rw [Finsupp.sum_single_index (by simp)]
  simp

/-- The coefficient of `X v` in `lin γ` is `γ v`. -/
theorem coeff_lin [DecidableEq G] (γ : G →₀ ℤ) (v : G) :
    coeff (Finsupp.single v 1) (lin γ) = (γ v : ℚ) := by
  unfold lin
  simp only [Finsupp.sum, coeff_sum, coeff_C_mul, coeff_X']
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb
    simp [Finsupp.single_left_inj one_ne_zero, hb]
  · intro hv
    simp [Finsupp.notMem_support_iff.mp hv]

/-- The linear form of a weight is homogeneous of degree `1`. -/
theorem lin_isHomogeneous (γ : G →₀ ℤ) : (lin γ).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ b

end Lin

/-- The linear form of `t_ij` is `X row_i + X col_j`. -/
theorem lin_tt (i j : Fin n) : lin (tt i j) = X (.row i) + X (.col j) := by
  rw [tt, row, col, lin_add, lin_single_one, lin_single_one]

theorem lin_tt_sub_bet (i j : Fin n) :
    lin (tt i j - bet) = X (.row i) + X (.col j) - X .beta := by
  rw [lin_sub, lin_tt, bet, lin_single_one]

theorem lin_col_sub_col (j j' : Fin n) : lin (col j - col j') = X (.col j) - X (.col j') := by
  rw [lin_sub, col, col, lin_single_one, lin_single_one]

theorem lin_col_sub_col_add_bet (j j' : Fin n) :
    lin (col j - col j' + bet) = X (.col j) - X (.col j') + X .beta := by
  rw [lin_add, lin_col_sub_col, bet, lin_single_one]

/-! ### The sign `ε` -/

theorem sum_card_Ioi (n : ℕ) : ∑ a : Fin n, (Finset.Ioi a).card = n.choose 2 := by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun a => n - 1 - a) n, Finset.sum_range_reflect (fun a => a) n,
    Finset.sum_range_id, Nat.choose_two_right]

/-- `#{(i, j) : i < j} = C(n, 2)`. -/
theorem card_lt_pairs (n : ℕ) :
    (Finset.univ.filter fun b : Fin n × Fin n => b.1 < b.2).card = n.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type, ← sum_card_Ioi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.filter_lt_eq_Ioi, Finset.card_filter]

theorem linF_hookU (b : Fin n × Fin n) :
    linF (hookU b.1 b.2) = (if b.2 ≤ b.1 then 1 else -1) * linF (tt b.1 b.2) := by
  unfold hookU
  split_ifs <;> simp [linF, lin_neg]

/-- `∏_b hookU_b = ε ∏_b t_b`. -/
theorem prod_linF_hookU :
    ∏ b : Fin n × Fin n, linF (hookU b.1 b.2) =
      (eps n : SymFrac n) * ∏ b : Fin n × Fin n, linF (tt b.1 b.2) := by
  rw [Finset.prod_congr rfl (fun b _ => linF_hookU b), Finset.prod_mul_distrib, Finset.prod_ite,
    Finset.prod_const_one, one_mul, Finset.prod_const]
  simp only [not_le]
  rw [card_lt_pairs]
  simp [eps]

end JackPoly

/-- `W_C = ε WuF`: the product of the upper hooks is `ε` times the product of the `t_ij`. -/
theorem WC_eq_eps_mul : WC n = (eps n : SymFrac n) * WuF n := by
  rw [WC, WuF, JackPoly.prod_linF_hookU, mul_assoc]

/-- `P_C = ε PuF`: with `ε = (-1)^{C(n,2)}`, the polynomial `P_C` of `GeoPolynomials.lean` is `ε`
times the unsigned product `PuF n`, since the product of the upper hooks is `ε` times the product
of the `t_ij`. -/
theorem PC_eq_eps_mul : PC n = (eps n : SymFrac n) * PuF n := by
  rw [PC, PuF, JackPoly.prod_linF_hookU, mul_assoc]

namespace JackPoly

open Finset Equiv

/-! ### Homogeneous components of products -/

section Homog

variable {σ R : Type*} [CommRing R]

/-- If `p` is homogeneous of degree `m`, the component of degree `m + i` of `p * q` is
`p` times the component of degree `i` of `q`. -/
theorem homogeneousComponent_mul_left {p q : MvPolynomial σ R} {m : ℕ} (hp : p.IsHomogeneous m)
    (i : ℕ) : homogeneousComponent (m + i) (p * q) = p * homogeneousComponent i q := by
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [Finset.mul_sum, map_sum]
  have h : ∀ k, homogeneousComponent (m + i) (p * homogeneousComponent k q) =
      if k = i then p * homogeneousComponent i q else 0 := by
    intro k
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hp.mul (homogeneousComponent_isHomogeneous k q)))]
    by_cases hk : k = i
    · subst hk; simp
    · rw [if_neg (by omega), if_neg hk]
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [homogeneousComponent_eq_zero, mul_zero]
    simp only [Finset.mem_range, not_lt] at hi
    omega

theorem exists_degree_eq_totalDegree {a : MvPolynomial σ R} (ha : a ≠ 0) :
    ∃ d, coeff d a ≠ 0 ∧ d.degree = a.totalDegree := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup a.support (support_nonempty.mpr ha)
    (fun s => s.sum fun _ e => e)
  exact ⟨d, mem_support_iff.mp hd, by rw [totalDegree, he]; rfl⟩

theorem homogeneousComponent_totalDegree_ne_zero {a : MvPolynomial σ R} (ha : a ≠ 0) :
    homogeneousComponent a.totalDegree a ≠ 0 := by
  obtain ⟨d, hd, he⟩ := exists_degree_eq_totalDegree ha
  intro h
  have := congrArg (coeff d) h
  rw [coeff_homogeneousComponent, if_pos he, coeff_zero] at this
  exact hd this

/-- The top homogeneous component of a product is the product of the top components. -/
theorem homogeneousComponent_mul_top (a b : MvPolynomial σ R) :
    homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
  have e : a * b = ∑ i ∈ Finset.range (a.totalDegree + 1), homogeneousComponent i a * b := by
    rw [← Finset.sum_mul, sum_homogeneousComponent]
  rw [e, map_sum, Finset.sum_eq_single a.totalDegree]
  · rw [homogeneousComponent_mul_left (homogeneousComponent_isHomogeneous _ _)]
  · intro i hi hne
    simp only [Finset.mem_range] at hi
    obtain ⟨k, hk⟩ : ∃ k, a.totalDegree + b.totalDegree = i + k :=
      ⟨_, (Nat.add_sub_of_le (by omega)).symm⟩
    rw [hk, homogeneousComponent_mul_left (homogeneousComponent_isHomogeneous _ _),
      homogeneousComponent_eq_zero k b (by omega), mul_zero]
  · intro h
    simp at h

variable [IsDomain R]

/-- If `a * b` is homogeneous of degree `N` and `a, b ≠ 0`, the total degrees add up to `N`. -/
theorem totalDegree_add_of_isHomogeneous_mul {a b : MvPolynomial σ R} {N : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : (a * b).IsHomogeneous N) : a.totalDegree + b.totalDegree = N := by
  have h1 := homogeneousComponent_mul_top a b
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h)] at h1
  by_contra hne
  rw [if_neg hne] at h1
  exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero ha)
    (homogeneousComponent_totalDegree_ne_zero hb) h1.symm

/-- If `p ≠ 0` is homogeneous of degree `m` and `p * q` is homogeneous of degree `N`, every
monomial of `q` with nonzero coefficient has degree `N - m`. -/
theorem add_degree_of_mul {p q : MvPolynomial σ R} {m N : ℕ} (hp : p.IsHomogeneous m)
    (hp0 : p ≠ 0) (hpq : (p * q).IsHomogeneous N) {d : σ →₀ ℕ} (hd : coeff d q ≠ 0) :
    m + d.degree = N := by
  have h1 := homogeneousComponent_mul_left (q := q) hp d.degree
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hpq)] at h1
  by_contra hne
  rw [if_neg hne] at h1
  refine mul_ne_zero hp0 (fun h => hd ?_) h1.symm
  have := congrArg (coeff d) h
  rwa [coeff_homogeneousComponent, if_pos rfl, coeff_zero] at this

/-- If `p ≠ 0` is homogeneous of degree `m` and `p * q` is homogeneous of degree `N`, then `q` is
homogeneous of degree `N - m`. -/
theorem isHomogeneous_of_mul_left {p q : MvPolynomial σ R} {m N : ℕ} (hp : p.IsHomogeneous m)
    (hp0 : p ≠ 0) (hpq : (p * q).IsHomogeneous N) : q.IsHomogeneous (N - m) := by
  intro d hd
  have := add_degree_of_mul hp hp0 hpq hd
  show Finsupp.weight (fun _ => (1 : ℕ)) d = N - m
  rw [← Finsupp.degree_eq_weight_one]
  omega

end Homog

/-! ### The polynomial `Pp n = V · WuF n`

With `V = ∏_{j < j'} (col_j - col_j')` (`Vp`) and `D_j = ∏_{j' ≠ j} (col_j - col_j')` (`Dp`),
`D_j` divides `V`, with quotient `Wp j`. The `j`-th term of `V · WuF n` is the polynomial
`Sp j · Rp j · Ep j · Wp j`. Their sum `Pp n` is antisymmetric in the `col_j`, so `V` divides it,
and the quotient is `WuF n`. -/

/-- The map of the basis of `Γ` that sends `col_j` to `col_{τ j}` and fixes `row_i` and `β`. -/
def colMap (τ : Fin n → Fin n) : GBasis n → GBasis n
  | .row i => .row i
  | .col j => .col (τ j)
  | .beta => .beta

/-- For the transposition of `a` and `b`, `colMap` is the transposition of `col_a` and `col_b`. -/
theorem colMap_swap (a b : Fin n) :
    colMap (n := n) (swap a b) = swap (GBasis.col a) (GBasis.col b) := by
  funext x
  cases x with
  | row i => simp [colMap, swap_apply_of_ne_of_ne]
  | col j =>
    simp only [colMap, swap_apply_def, GBasis.col.injEq]
    split_ifs <;> rfl
  | beta => simp [colMap, swap_apply_of_ne_of_ne]

/-- `t_ij = row_i + col_j` as a polynomial. -/
def tX (i j : Fin n) : MvPolynomial (GBasis n) ℚ := X (.row i) + X (.col j)

/-- `∏_i (t_ij - β)`. -/
def Sp (j : Fin n) : MvPolynomial (GBasis n) ℚ := ∏ i, (tX i j - X .beta)

/-- `∏_i ∏_{j' ≠ j} t_ij'`. -/
def Rp (j : Fin n) : MvPolynomial (GBasis n) ℚ := ∏ i, ∏ j' ∈ univ.erase j, tX i j'

/-- `∏_{j' ≠ j} (col_j - col_j' + β)`. -/
def Ep (j : Fin n) : MvPolynomial (GBasis n) ℚ :=
  ∏ j' ∈ univ.erase j, (X (.col j) - X (.col j') + X .beta)

/-- `∏_{j' ≠ j} (col_j - col_j')`. -/
def Dp (j : Fin n) : MvPolynomial (GBasis n) ℚ := ∏ j' ∈ univ.erase j, (X (.col j) - X (.col j'))

/-- The Vandermonde product `∏_{j < j'} (col_j - col_j')`. -/
def Vp (n : ℕ) : MvPolynomial (GBasis n) ℚ := rename GBasis.col (vandermondeProd n ℚ)

/-- Replacing `col_a` by `col_b` sends `col_c` to `col_{c'}`, where `c'` is `c` with `a` replaced
by `b`. -/
theorem replaceVar_col (a b c : Fin n) :
    replaceVar (GBasis.col a) (GBasis.col b) (GBasis.col c) = GBasis.col (replaceVar a b c) := by
  simp only [replaceVar, GBasis.col.injEq]
  split_ifs <;> rfl

theorem replaceVar_col_comp (a b : Fin n) :
    replaceVar (GBasis.col a) (GBasis.col b) ∘ GBasis.col = GBasis.col ∘ replaceVar a b :=
  funext fun c => replaceVar_col a b c

/-- For `a ≠ b`, the substitution `X col_a ↦ X col_b` sends the Vandermonde product `V` to `0`. -/
theorem rename_replaceVar_Vp {a b : Fin n} (hab : a ≠ b) :
    rename (replaceVar (GBasis.col a) (GBasis.col b)) (Vp n) = 0 := by
  rw [Vp, rename_rename, replaceVar_col_comp, ← rename_rename,
    rename_replaceVar_eq_zero two_ne_zero
      (rename_swap_eq_neg_of_isAntisymmetric vandermondeProd_isAntisymmetric hab), map_zero]

theorem Dp_dvd_Vp (j : Fin n) : Dp j ∣ Vp n := by
  refine prod_X_sub_X_dvd (fun _ => GBasis.col j) GBasis.col (univ.erase j) ?_ (Vp n) ?_
  · intro x _ y hy h
    rw [replaceVar_col, replaceVar_col, GBasis.col.injEq] at h
    simp only [replaceVar, if_pos rfl] at h
    rwa [if_neg (ne_of_mem_erase hy)] at h
  · intro x hx
    exact rename_replaceVar_Vp (ne_of_mem_erase hx).symm

/-- The quotient `V / D_j`. -/
def Wp (j : Fin n) : MvPolynomial (GBasis n) ℚ := Classical.choose (Dp_dvd_Vp j)

/-- `V = D_j · W_j`, with `W_j` the quotient `Wp j`. -/
theorem Vp_eq (j : Fin n) : Vp n = Dp j * Wp j := Classical.choose_spec (Dp_dvd_Vp j)

/-- `V · WuF n`, as a polynomial. -/
def Pp (n : ℕ) : MvPolynomial (GBasis n) ℚ := ∑ j, Sp j * Rp j * Ep j * Wp j

/-- For a permutation `τ` of `Fin n`, `∏_{j' ≠ j} f(τ j') = ∏_{j' ≠ τ j} f(j')`. -/
theorem prod_erase_perm {M : Type*} [CommMonoid M] (τ : Perm (Fin n)) (j : Fin n)
    (f : Fin n → M) : ∏ j' ∈ univ.erase j, f (τ j') = ∏ j' ∈ univ.erase (τ j), f j' :=
  prod_equiv τ (fun i => by simp [τ.injective.ne_iff]) (fun _ _ => rfl)

theorem rename_Sp (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (Sp j) = Sp (τ j) := by
  simp [Sp, tX, colMap]

theorem rename_Rp (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (Rp j) = Rp (τ j) := by
  simp only [Rp, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_erase_perm τ j (tX i)]
  simp [tX, colMap]

theorem rename_Ep (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (Ep j) = Ep (τ j) := by
  have h := prod_erase_perm τ j
    (fun j' => (X (.col (τ j)) - X (.col j') + X .beta : MvPolynomial (GBasis n) ℚ))
  rw [Ep, Ep, map_prod, ← h]
  simp [colMap]

theorem rename_Dp (τ : Perm (Fin n)) (j : Fin n) : rename (colMap τ) (Dp j) = Dp (τ j) := by
  have h := prod_erase_perm τ j
    (fun j' => (X (.col (τ j)) - X (.col j') : MvPolynomial (GBasis n) ℚ))
  rw [Dp, Dp, map_prod, ← h]
  simp [colMap]

theorem rename_Vp (τ : Perm (Fin n)) : rename (colMap τ) (Vp n) = (Perm.sign τ : ℤ) • Vp n := by
  rw [Vp, rename_rename, show colMap τ ∘ GBasis.col = GBasis.col ∘ τ from funext fun _ => rfl,
    ← rename_rename, vandermondeProd_isAntisymmetric τ, map_zsmul]

/-- `D_j = ∏_{j' ≠ j} (col_j - col_j')` is nonzero. -/
theorem Dp_ne_zero (j : Fin n) : Dp j ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hj' =>
    sub_ne_zero.mpr (X_injective.ne fun e => (ne_of_mem_erase hj') (GBasis.col.inj e).symm)

/-- Permuting the `col_j` by `τ` sends `W_j` to `sign(τ) · W_{τ j}`. -/
theorem rename_Wp (τ : Perm (Fin n)) (j : Fin n) :
    rename (colMap τ) (Wp j) = (Perm.sign τ : ℤ) • Wp (τ j) := by
  have h1 := congrArg (rename (colMap τ)) (Vp_eq j)
  rw [rename_Vp, map_mul, rename_Dp, Vp_eq (τ j)] at h1
  refine (mul_left_cancel₀ (Dp_ne_zero (τ j)) ?_).symm
  rw [mul_smul_comm]
  exact h1

theorem rename_Pp (τ : Perm (Fin n)) : rename (colMap τ) (Pp n) = (Perm.sign τ : ℤ) • Pp n := by
  simp only [Pp, map_sum, map_mul, rename_Sp, rename_Rp, rename_Ep, rename_Wp, mul_smul_comm,
    smul_sum]
  exact Fintype.sum_equiv τ _ _ fun _ => rfl

theorem rename_swap_Pp {a b : Fin n} (hab : a ≠ b) :
    rename (swap (GBasis.col a) (GBasis.col b)) (Pp n) = -Pp n := by
  rw [← colMap_swap, rename_Pp, Perm.sign_swap hab]
  simp

/-- `V = ∏_{j < j'} (col_j - col_j')`, written as a product over the pairs `(j, j')` with
`j < j'`. -/
theorem Vp_eq_prod : Vp n =
    ∏ x ∈ univ.sigma (fun i : Fin n => Ioi i), (X (GBasis.col x.1) - X (GBasis.col x.2)) := by
  rw [Vp, vandermondeProd]
  simp only [map_prod, map_sub, rename_X]
  rw [prod_sigma']

theorem Vp_dvd_Pp : Vp n ∣ Pp n := by
  rw [Vp_eq_prod]
  refine prod_X_sub_X_dvd (κ := (_ : Fin n) × Fin n) (fun x => GBasis.col x.1)
    (fun x => GBasis.col x.2) _ ?_ (Pp n) ?_
  · rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy h
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx hy
    rw [replaceVar_col, replaceVar_col, GBasis.col.injEq] at h
    obtain ⟨rfl, rfl⟩ := replaceVar_eq_replaceVar_imp hx hy h
    rfl
  · rintro ⟨x₁, x₂⟩ hx
    simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hx
    exact rename_replaceVar_eq_zero two_ne_zero (rename_swap_Pp hx.ne)

/-! ### Degrees -/

theorem tX_isHomogeneous (i j : Fin n) : (tX i j).IsHomogeneous 1 :=
  (isHomogeneous_X ℚ _).add (isHomogeneous_X ℚ _)

theorem Sp_isHomogeneous (j : Fin n) : (Sp j).IsHomogeneous n := by
  simpa [Sp] using IsHomogeneous.prod univ (fun i => tX i j - X .beta) (fun _ => 1)
    fun i _ => (tX_isHomogeneous i j).sub (isHomogeneous_X ℚ _)

theorem Rp_isHomogeneous (j : Fin n) : (Rp j).IsHomogeneous (n * (n - 1)) := by
  have h : ∀ i, (∏ j' ∈ univ.erase j, tX i j').IsHomogeneous (n - 1) := fun i => by
    simpa using IsHomogeneous.prod (univ.erase j) (fun j' => tX i j') (fun _ => 1)
      fun j' _ => tX_isHomogeneous i j'
  simpa [Rp] using IsHomogeneous.prod univ (fun i => ∏ j' ∈ univ.erase j, tX i j') (fun _ => n - 1)
    fun i _ => h i

theorem Ep_isHomogeneous (j : Fin n) : (Ep j).IsHomogeneous (n - 1) := by
  simpa [Ep] using IsHomogeneous.prod (univ.erase j)
    (fun j' => (X (.col j) - X (.col j') + X .beta : MvPolynomial (GBasis n) ℚ)) (fun _ => 1)
    fun j' _ => ((isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _)).add (isHomogeneous_X ℚ _)

theorem Dp_isHomogeneous (j : Fin n) : (Dp j).IsHomogeneous (n - 1) := by
  simpa [Dp] using IsHomogeneous.prod (univ.erase j)
    (fun j' => (X (.col j) - X (.col j') : MvPolynomial (GBasis n) ℚ)) (fun _ => 1)
    fun j' _ => (isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _)

theorem Vp_isHomogeneous : (Vp n).IsHomogeneous (n.choose 2) := by
  rw [Vp_eq_prod]
  have := IsHomogeneous.prod (univ.sigma fun i : Fin n => Ioi i)
    (fun x => (X (GBasis.col x.1) - X (GBasis.col x.2) : MvPolynomial (GBasis n) ℚ)) (fun _ => 1)
    fun x _ => (isHomogeneous_X ℚ _).sub (isHomogeneous_X ℚ _)
  rwa [sum_const, smul_eq_mul, mul_one, card_sigma, sum_card_Ioi] at this

/-- The Vandermonde product `V` is nonzero. -/
theorem Vp_ne_zero : Vp n ≠ 0 := by
  rw [Vp]
  exact (rename_injective _ fun _ _ h => GBasis.col.inj h).ne_iff.mpr vandermondeProd_ne_zero

theorem Wp_isHomogeneous (j : Fin n) : (Wp j).IsHomogeneous (n.choose 2 - (n - 1)) :=
  isHomogeneous_of_mul_left (Dp_isHomogeneous j) (Dp_ne_zero j) (Vp_eq j ▸ Vp_isHomogeneous)

theorem deg_identity (n : ℕ) (hn : 0 < n) :
    n + n * (n - 1) + (n - 1) + (n.choose 2 - (n - 1)) = n ^ 2 + n.choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  ring

theorem Pp_isHomogeneous : (Pp n).IsHomogeneous (n ^ 2 + n.choose 2) := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h := (((Sp_isHomogeneous j).mul (Rp_isHomogeneous j)).mul (Ep_isHomogeneous j)).mul
    (Wp_isHomogeneous j)
  rwa [deg_identity n j.pos] at h

/-! ### `Pp n = V · WuF n` in the fraction field -/

theorem tX_ne_zero (i j : Fin n) : tX i j ≠ 0 := by
  intro h
  have := congrArg (eval fun _ => (1 : ℚ)) h
  norm_num [tX] at this

theorem algebraMap_Pp :
    algebraMap _ (SymFrac n) (Pp n) = algebraMap _ (SymFrac n) (Vp n) * WuF n := by
  set φ := algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) with hφ
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have l1 : ∀ i j : Fin n, linF (tt i j) = φ (tX i j) := fun i j => by
    rw [linF, lin_tt]; rfl
  have l2 : ∀ i j : Fin n, linF (tt i j - bet) = φ (tX i j - X .beta) := fun i j => by
    rw [linF, lin_tt_sub_bet]; rfl
  have l3 : ∀ j j' : Fin n,
      linF (col j - col j' + bet) = φ (X (.col j) - X (.col j') + X .beta) :=
    fun j j' => by rw [linF, lin_col_sub_col_add_bet]
  have l4 : ∀ j j' : Fin n, linF (col j - col j') = φ (X (.col j) - X (.col j')) :=
    fun j j' => by rw [linF, lin_col_sub_col]
  unfold WuF gJ
  rw [Finset.mul_sum, Finset.mul_sum, Pp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [l1, l2, l3, l4]
  rw [prod_div_distrib, prod_div_distrib]
  have e1 : ∏ i, φ (tX i j - X .beta) = φ (Sp j) := by rw [Sp, map_prod]
  have e2 : ∏ i, φ (tX i j) = φ (∏ i, tX i j) := (map_prod _ _ _).symm
  have e3 : ∏ j' ∈ univ.erase j, φ (X (.col j) - X (.col j') + X .beta) = φ (Ep j) := by
    rw [Ep, map_prod]
  have e4 : ∏ j' ∈ univ.erase j, φ (X (.col j) - X (.col j')) = φ (Dp j) := by
    rw [Dp, map_prod]
  have e5 : ∏ b : Fin n × Fin n, φ (tX b.1 b.2) = φ (∏ i, tX i j) * φ (Rp j) := by
    rw [Fintype.prod_prod_type, Rp, map_prod, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [map_prod, Finset.mul_prod_erase univ (fun j' => φ (tX i j')) (mem_univ j)]
  have hT : φ (∏ i, tX i j) ≠ 0 :=
    (map_ne_zero_iff φ hinj).mpr (prod_ne_zero_iff.mpr fun i _ => tX_ne_zero i j)
  have hD : φ (Dp j) ≠ 0 := (map_ne_zero_iff φ hinj).mpr (Dp_ne_zero j)
  rw [e5, e1, e3, e4, e2, Vp_eq j]
  simp only [map_mul]
  generalize φ (∏ i, tX i j) = T at hT ⊢
  generalize φ (Dp j) = D at hD ⊢
  field_simp

end JackPoly

/-- `WuF n` is a homogeneous polynomial of degree `n²`. -/
theorem exists_poly_WuF (n : ℕ) :
    ∃ p : MvPolynomial (GBasis n) ℚ, p.IsHomogeneous (n ^ 2) ∧ algebraMap _ (SymFrac n) p = WuF n := by
  obtain ⟨Q, hQ⟩ := JackPoly.Vp_dvd_Pp (n := n)
  refine ⟨Q, ?_, ?_⟩
  · have := JackPoly.isHomogeneous_of_mul_left JackPoly.Vp_isHomogeneous JackPoly.Vp_ne_zero
      (hQ ▸ JackPoly.Pp_isHomogeneous)
    rwa [Nat.add_sub_cancel] at this
  · have hV : algebraMap _ (SymFrac n) (JackPoly.Vp n) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr JackPoly.Vp_ne_zero
    apply mul_left_cancel₀ hV
    rw [← map_mul, ← hQ, JackPoly.algebraMap_Pp]

/-- `PuF n` is a homogeneous polynomial of degree `n² + 1`. -/
theorem exists_poly_PuF (n : ℕ) :
    ∃ p : MvPolynomial (GBasis n) ℚ, p.IsHomogeneous (n ^ 2 + 1) ∧
      algebraMap _ (SymFrac n) p = PuF n := by
  obtain ⟨Q, hQh, hQ⟩ := exists_poly_WuF n
  set T : MvPolynomial (GBasis n) ℚ := ∏ b : Fin n × Fin n, lin (tt b.1 b.2) with hTdef
  have hT : T.IsHomogeneous (n ^ 2) := by
    simpa [sq] using IsHomogeneous.prod Finset.univ (fun b : Fin n × Fin n => lin (tt b.1 b.2))
      (fun _ => 1) fun b _ => JackPoly.lin_isHomogeneous (tt b.1 b.2)
  refine ⟨Q * lin (hookLp n) - T * lin (hookLp n) + T * lin bet, ?_, ?_⟩
  · exact ((hQh.mul (JackPoly.lin_isHomogeneous _)).sub
      (hT.mul (JackPoly.lin_isHomogeneous _))).add (hT.mul (JackPoly.lin_isHomogeneous _))
  · have hTm : algebraMap _ (SymFrac n) T = ∏ b : Fin n × Fin n, linF (tt b.1 b.2) :=
      map_prod _ _ _
    have hl : ∀ γ : Wt n, algebraMap _ (SymFrac n) (lin γ) = linF γ := fun _ => rfl
    rw [map_add, map_sub, map_mul, map_mul, map_mul, hQ, hTm, hl, hl]
    unfold WuF PuF
    ring

namespace JackPoly

/-! ### Linear forms are prime -/

section Divisibility

variable {σ : Type*}

theorem eq_C_of_totalDegree_eq_zero {u : MvPolynomial σ ℚ} (h : u.totalDegree = 0) :
    ∃ c, u = C c :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.mp h⟩

theorem irreducible_of_isHomogeneous_one {ℓ : MvPolynomial σ ℚ} (h1 : ℓ.IsHomogeneous 1)
    (h0 : ℓ ≠ 0) : Irreducible ℓ := by
  have hdeg := h1.totalDegree h0
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
  · obtain ⟨u, hu⟩ := hu.exists_right_inv
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have := totalDegree_add_of_isHomogeneous_mul h0 hu0 (hu ▸ isHomogeneous_one σ ℚ)
    omega
  · have ha : a ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hab)
    have hb : b ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hab)
    have hab' := totalDegree_add_of_isHomogeneous_mul ha hb (hab ▸ h1)
    have unit_of : ∀ x : MvPolynomial σ ℚ, x ≠ 0 → x.totalDegree = 0 → IsUnit x := by
      intro x hx hx0
      obtain ⟨c, rfl⟩ := eq_C_of_totalDegree_eq_zero hx0
      exact (isUnit_iff_ne_zero.mpr fun hc => hx (by rw [hc, C_0])).map C
    rcases Nat.eq_zero_or_pos a.totalDegree with h | h
    · exact Or.inl (unit_of a ha h)
    · exact Or.inr (unit_of b hb (by omega))

/-- A nonzero linear form over `ℚ` is a prime element of the polynomial ring. -/
theorem prime_of_isHomogeneous_one {ℓ : MvPolynomial σ ℚ} (h1 : ℓ.IsHomogeneous 1)
    (h0 : ℓ ≠ 0) : Prime ℓ :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one h1 h0)

/-- A nonzero linear form divides a linear form `ℓ'` only if `ℓ'` is a multiple of it by a
constant. -/
theorem not_dvd_of_forall_ne_C_mul {ℓ ℓ' : MvPolynomial σ ℚ} (h1 : ℓ.IsHomogeneous 1)
    (h1' : ℓ'.IsHomogeneous 1) (h0 : ℓ ≠ 0) (h0' : ℓ' ≠ 0) (hprop : ∀ c, ℓ' ≠ C c * ℓ) :
    ¬ ℓ ∣ ℓ' := by
  rintro ⟨u, hu⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact h0' (by simpa using hu)
  have := totalDegree_add_of_isHomogeneous_mul h0 hu0 (hu ▸ h1')
  rw [h1.totalDegree h0] at this
  obtain ⟨c, rfl⟩ := eq_C_of_totalDegree_eq_zero (show u.totalDegree = 0 by omega)
  exact hprop c (by rw [hu, mul_comm])

/-- If the `p k`, `k ∈ s`, are primes, none dividing another, and each divides `q`, then
`∏_{k ∈ s} p k` divides `q`. -/
theorem prod_dvd_of_prime {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℚ)
    (hp : ∀ k ∈ s, Prime (p k)) (hnd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ¬ p k ∣ p k')
    (q : MvPolynomial σ ℚ) (hq : ∀ k ∈ s, p k ∣ q) : ∏ k ∈ s, p k ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨r, hr⟩ := ih (fun k hk => hp k (Finset.mem_insert_of_mem hk))
      (fun k hk k' hk' => hnd k (Finset.mem_insert_of_mem hk) k' (Finset.mem_insert_of_mem hk'))
      (fun k hk => hq k (Finset.mem_insert_of_mem hk))
    have hpa := hp a (Finset.mem_insert_self a t)
    have hr' : p a ∣ r := by
      have h1 : p a ∣ (∏ k ∈ t, p k) * r := hr ▸ hq a (Finset.mem_insert_self a t)
      rcases hpa.dvd_or_dvd h1 with h | h
      · exfalso
        obtain ⟨k, hk, hdk⟩ := (hpa.dvd_finset_prod_iff _).mp h
        exact hnd a (Finset.mem_insert_self a t) k (Finset.mem_insert_of_mem hk)
          (fun e => ha (e ▸ hk)) hdk
      · exact h
    obtain ⟨r', rfl⟩ := hr'
    rw [Finset.prod_insert ha, hr]
    exact ⟨r', by ring⟩

end Divisibility

end JackPoly

/-- **Divisibility lemma.** Let `ℓ_k`, `k ∈ s`, be nonzero linear forms over `ℚ`, pairwise
non-proportional. A homogeneous polynomial `q` of degree `|s|` that lies in each ideal `(ℓ_k)` is
`c · ∏_{k ∈ s} ℓ_k` for some `c ∈ ℚ`. -/
theorem eq_C_mul_prod_of_mem_span {σ ι : Type*} (s : Finset ι) (ℓ : ι → MvPolynomial σ ℚ)
    (hlin : ∀ k ∈ s, (ℓ k).IsHomogeneous 1) (hne : ∀ k ∈ s, ℓ k ≠ 0)
    (hprop : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ c : ℚ, ℓ k ≠ C c * ℓ k')
    (q : MvPolynomial σ ℚ) (hq : q.IsHomogeneous s.card)
    (hmem : ∀ k ∈ s, q ∈ Ideal.span {ℓ k}) :
    ∃ c : ℚ, q = C c * ∏ k ∈ s, ℓ k := by
  obtain ⟨u, hu⟩ := JackPoly.prod_dvd_of_prime s ℓ
    (fun k hk => JackPoly.prime_of_isHomogeneous_one (hlin k hk) (hne k hk))
    (fun k hk k' hk' hkk' => JackPoly.not_dvd_of_forall_ne_C_mul (hlin k hk) (hlin k' hk')
      (hne k hk) (hne k' hk') (hprop k' hk' k hk (Ne.symm hkk')))
    q (fun k hk => Ideal.mem_span_singleton.mp (hmem k hk))
  have hP : (∏ k ∈ s, ℓ k).IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s ℓ (fun _ => 1) hlin
  have hP0 : ∏ k ∈ s, ℓ k ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hu0 : u.IsHomogeneous 0 := by
    have := JackPoly.isHomogeneous_of_mul_left hP hP0 (hu ▸ hq)
    rwa [Nat.sub_self] at this
  obtain ⟨c, rfl⟩ := JackPoly.eq_C_of_totalDegree_eq_zero
    ((totalDegree_zero_iff_isHomogeneous σ).mpr hu0)
  exact ⟨c, by rw [hu, mul_comm]⟩

namespace JackPoly

/-! ### Coefficients of `t_ij` and `hookLp` -/

/-- The `row_{i'}`-coefficient of `t_ij` is `1` if `i = i'` and `0` otherwise. -/
theorem tt_apply_row (i j i' : Fin n) : (tt i j) (.row i') = if i = i' then 1 else 0 := by
  simp [tt, row, col, Finsupp.single_apply]

/-- The `col_{j'}`-coefficient of `t_ij` is `1` if `j = j'` and `0` otherwise. -/
theorem tt_apply_col (i j j' : Fin n) : (tt i j) (.col j') = if j = j' then 1 else 0 := by
  simp [tt, row, col, Finsupp.single_apply]

/-- The `β`-coefficient of `t_ij` is `0`. -/
theorem tt_apply_beta (i j : Fin n) : (tt i j) .beta = 0 := by
  simp [tt, row, col, Finsupp.single_apply]

/-- Every `row_{i'}`-coefficient of `hookLp n = Σ_i t_ii - (n - 1) β` is `1`. -/
theorem hookLp_apply_row (i' : Fin n) : (hookLp n) (.row i') = 1 := by
  simp [hookLp, tt, row, col, bet, Finsupp.single_apply]

/-- The `β`-coefficient of `hookLp n` is `1 - n`. -/
theorem hookLp_apply_beta : (hookLp n) .beta = 1 - n := by
  simp [hookLp, tt, row, col, bet, Finsupp.single_apply]

end JackPoly

open JackPoly in
/-- The `n² + 1` linear forms `t_ij` and `hookLp n` are nonzero and pairwise non-proportional for
`n ≥ 2`, indexed by `Option (Fin n × Fin n)` (`none` is `hookLp`). -/
theorem tt_hookLp_pairwise (hn : 2 ≤ n) :
    let ℓ : Option (Fin n × Fin n) → MvPolynomial (GBasis n) ℚ :=
      fun o => match o with
        | none => lin (hookLp n)
        | some b => lin (tt b.1 b.2)
    (∀ o, ℓ o ≠ 0) ∧ ∀ o o', o ≠ o' → ∀ c : ℚ, ℓ o ≠ C c * ℓ o' := by
  intro ℓ
  have hn' : (1 : ℚ) - n ≠ 0 := by
    intro h
    have h1 : (n : ℚ) = 1 := by linarith
    norm_cast at h1
    omega
  have i0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun o h => ?_, fun o o' hoo c h => ?_⟩
  · cases o with
    | none =>
      have := congrArg (coeff (Finsupp.single (GBasis.row i0) 1)) h
      simp [ℓ, coeff_lin, hookLp_apply_row] at this
    | some b =>
      have := congrArg (coeff (Finsupp.single (GBasis.row b.1) 1)) h
      simp [ℓ, coeff_lin, tt_apply_row] at this
  · have hc := fun v => congrArg (coeff (Finsupp.single v 1)) h
    simp only [coeff_C_mul] at hc
    cases o with
    | none =>
      cases o' with
      | none => exact hoo rfl
      | some b' =>
        have := hc .beta
        simp [ℓ, coeff_lin, tt_apply_beta, hookLp_apply_beta] at this
        exact hn' this
    | some b =>
      cases o' with
      | none =>
        have h1 := hc .beta
        have h2 := hc (.row b.1)
        simp [ℓ, coeff_lin, tt_apply_beta, hookLp_apply_beta, tt_apply_row,
          hookLp_apply_row] at h1 h2
        rcases h1 with h1 | h1
        · rw [h1] at h2
          exact one_ne_zero h2
        · exact hn' h1
      | some b' =>
        obtain ⟨i, j⟩ := b
        obtain ⟨i', j'⟩ := b'
        by_cases hi : i = i'
        · subst hi
          have hj : j ≠ j' := fun hj => hoo (by rw [hj])
          have := hc (.col j)
          simp [ℓ, coeff_lin, tt_apply_col, Ne.symm hj] at this
        · have := hc (.row i)
          simp [ℓ, coeff_lin, tt_apply_row, Ne.symm hi] at this

end

end Geo
