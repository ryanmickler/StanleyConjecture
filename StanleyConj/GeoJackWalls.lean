import StanleyConj.GeoJackPoly

/-!
# The walls of `W_C` and `P_C`

This file proves the walls of `W_C` and `P_C`: congruences modulo the linear forms `t_ac`,
`hookLp` and `t_ac - β`, in the unsigned form of `GeoJackPoly.lean`
(`WuF n = ∏ t_ij · 𝔤^J_n`, `PuF n = ∏ t_ij · (hookLp 𝔤^J_n - hookLp + β)`).

**Sources.** Both are ours and unpublished. The draft is `geo_section_draft.tex` (version of
5 December 2026, in `stanley/hidden_structure_2/` of the worktree
`subdivision-content-extraction-5ccead`), the draft section "Stanley non-negativity via geometry",
Proposition `geo:prop:walls`. `positivity_notes.md` (`stanley/hidden_structure_2/`, version of
10 December 2026), §12, called the notes in this file.

The statements are congruences of polynomials: `p` and `q` are the polynomials with
`algebraMap p = PuF n`, `algebraMap q = WuF n` (`exists_poly_PuF`, `exists_poly_WuF`). Let `b =
(a, c)` be a lattice box and its cross the boxes `(i, j)` with `i = a` or `j = c`.

The notation (`t_ij = row_i + col_j`, `β`, `hookLp = Σ_i t_ii - (n - 1) β`, `𝔤^J_n`, `W_C`, `P_C`)
is that of `GeoVarieties.lean` and `GeoPolynomials.lean`.

* Lattice wall (notes (W1), draft (i)): modulo `t_ac`,
  `WuF ≡ -∏_{(i,j) ∉ cross} t_ij · ∏_{(i,j) ∈ cross} (β - t_ij)`. In `𝔤^J_n` only the term `j = c`
  has `t_ac` in a denominator; on the wall `col_c - col_j' = -t_aj'` and
  `col_c - col_j' + β = β - t_aj'`.
* Lattice wall for `PuF` (notes (W2), draft (ii)): `PuF ≡ hookLp · WuF` modulo `t_ac`.
* Pivot wall (notes (W3), draft (ii)): `PuF ≡ β ∏ t_ij` modulo `hookLp`.
* Reverse wall (notes (W4), draft (iii)): for `n = m + 1` and the box `(a, c)`, modulo
  `t_ac - β`, `WuF (m+1) ≡ ∏_{cross} t_ij · ι(WuF m)` and `PuF (m+1) ≡ ∏_{cross} t_ij · ι(PuF m)`,
  where `ι` sends the variables of the lattice of size `m` to those of the lattice without row `a`
  and column `c` (`Fin.succAbove`). On the wall the term `j = c` of `𝔤^J` vanishes, and in the
  other terms the factor of `i = a` cancels the factor of `j' = c`, since
  `col_j - col_c = t_aj - β`. The pivot hooks agree on the wall:
  `hookLp (m+1) = ι(hookLp m) + t_ac - β`.
-/

open MvPolynomial

namespace Geo

noncomputable section

/-- The variables of the lattice of size `m` as variables of the lattice of size `m + 1` without
row `a` and column `c`. -/
def skipVar {m : ℕ} (a c : Fin (m + 1)) : GBasis m → GBasis (m + 1)
  | .row i => .row (a.succAbove i)
  | .col j => .col (c.succAbove j)
  | .beta => .beta

/-- The cross of the box `(a, c)`: the boxes in row `a` or in column `c`. -/
def InCross {n : ℕ} (a c : Fin n) (b : Fin n × Fin n) : Prop := b.1 = a ∨ b.2 = c

instance {n : ℕ} (a c : Fin n) : DecidablePred (InCross a c) := fun _ => by
  unfold InCross; infer_instance

/-! ## Helpers

The polynomials `p`, `q` are known only through `algebraMap`. A congruence modulo a linear form
`ℓ = X v - g` is proved by the substitution `φ = aeval (update X v g)`: its kernel is contained in
`(ℓ)` (`mem_span_of_aeval_update_eq_zero`). The value of `φ` on `p` is computed in the fraction
field by `RegAt`: an element `x = r / d` with `φ d ≠ 0` has the well-defined value `φ r / φ d`,
and these values are additive and multiplicative (`RegAt.add`, `RegAt.mul`, `RegAt.div`). On the
lattice wall `φ` is `col_c ↦ -row_a`, on the reverse wall `col_c ↦ β - row_a`. -/

namespace JackWalls

/-! ### Linear forms -/

section Lin

variable {G : Type*}

/-- The linear form of the weight `0` is `0`. -/
theorem lin_zero : lin (0 : G →₀ ℤ) = 0 := by simp [lin]

/-- The linear form of a sum of weights is the sum of their linear forms. -/
theorem lin_add (γ δ : G →₀ ℤ) : lin (γ + δ) = lin γ + lin δ := by
  unfold lin
  rw [Finsupp.sum_add_index' (by simp) (by intros; simp [C_add, add_mul])]

/-- `lin (-γ) = -lin γ`. -/
theorem lin_neg (γ : G →₀ ℤ) : lin (-γ) = -lin γ := by
  unfold lin
  rw [Finsupp.sum_neg_index (by simp)]
  simp [Finsupp.sum, Finset.sum_neg_distrib]

/-- `lin (γ - δ) = lin γ - lin δ`. -/
theorem lin_sub (γ δ : G →₀ ℤ) : lin (γ - δ) = lin γ - lin δ := by
  rw [sub_eq_add_neg, lin_add, lin_neg, ← sub_eq_add_neg]

/-- The linear form of `k` times the basis element `b` is `k · X b`. -/
theorem lin_single (b : G) (k : ℤ) : lin (Finsupp.single b k) = C (k : ℚ) * X b := by
  unfold lin
  rw [Finsupp.sum_single_index (by simp)]

/-- `lin (k γ) = k · lin γ` for `k ∈ ℤ`. -/
theorem lin_zsmul (k : ℤ) (γ : G →₀ ℤ) : lin (k • γ) = C (k : ℚ) * lin γ := by
  unfold lin
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast; rw [C_mul]; ring

/-- The linear form of a finite sum of weights is the sum of their linear forms. -/
theorem lin_sum {ι : Type*} (s : Finset ι) (f : ι → G →₀ ℤ) :
    lin (∑ i ∈ s, f i) = ∑ i ∈ s, lin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin_zero]
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add, ih]

end Lin

variable {n : ℕ}

/-- The linear form of `row_i` is the variable `X row_i`. -/
@[simp] theorem lin_row (i : Fin n) : lin (row i) = X (GBasis.row i) := by
  simp [row, lin_single]
/-- The linear form of `col_j` is the variable `X col_j`. -/
@[simp] theorem lin_col (j : Fin n) : lin (col j) = X (GBasis.col j) := by
  simp [col, lin_single]
/-- The linear form of `β` is the variable `X β`. -/
@[simp] theorem lin_bet : lin (bet : Wt n) = X GBasis.beta := by
  simp [bet, lin_single]
/-- The linear form of `t_ij` is `X row_i + X col_j`. -/
@[simp] theorem lin_tt (i j : Fin n) : lin (tt i j) = X (GBasis.row i) + X (GBasis.col j) := by
  simp [tt, lin_add]

/-! ### Regular values along a ring map -/

section RegAt

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {F : Type*} [FunLike F R R] [RingHomClass F R R]

/-- `x ∈ K` is regular along `φ : R → R` with value `y`: `x = r / d` with `φ d ≠ 0` and
`y = φ r / φ d`. -/
def RegAt (φ : F) (x y : K) : Prop :=
  ∃ r d : R, φ d ≠ 0 ∧ x * algebraMap R K d = algebraMap R K r ∧
    y * algebraMap R K (φ d) = algebraMap R K (φ r)

variable {φ : F}

/-- A polynomial is regular, with value its image under `φ`. -/
theorem regAt_alg (φ : F) (r : R) : RegAt φ (algebraMap R K r) (algebraMap R K (φ r)) :=
  ⟨r, 1, by simp, by simp, by simp⟩

/-- If `x` is regular along `φ` with value `y` and `x'` with value `y'`, then `x + x'` is regular
with value `y + y'`. -/
theorem RegAt.add {x y x' y' : K} (h : RegAt φ x y) (h' : RegAt φ x' y') :
    RegAt φ (x + x') (y + y') := by
  obtain ⟨r, d, hd, h1, h2⟩ := h
  obtain ⟨r', d', hd', h1', h2'⟩ := h'
  refine ⟨r * d' + r' * d, d * d', by simpa using mul_ne_zero hd hd', ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination (algebraMap R K d') * h1 + (algebraMap R K d) * h1'
  · simp only [map_add, map_mul]
    linear_combination (algebraMap R K (φ d')) * h2 + (algebraMap R K (φ d)) * h2'

/-- If `x` is regular along `φ` with value `y` and `x'` with value `y'`, then `x x'` is regular
with value `y y'`. -/
theorem RegAt.mul {x y x' y' : K} (h : RegAt φ x y) (h' : RegAt φ x' y') :
    RegAt φ (x * x') (y * y') := by
  obtain ⟨r, d, hd, h1, h2⟩ := h
  obtain ⟨r', d', hd', h1', h2'⟩ := h'
  refine ⟨r * r', d * d', by simpa using mul_ne_zero hd hd', ?_, ?_⟩
  · simp only [map_mul]
    linear_combination (x' * algebraMap R K d') * h1 + (algebraMap R K r) * h1'
  · simp only [map_mul]
    linear_combination (y' * algebraMap R K (φ d')) * h2 + (algebraMap R K (φ r)) * h2'

/-- If `x` is regular along `φ` with value `y`, then `-x` is regular with value `-y`. -/
theorem RegAt.neg {x y : K} (h : RegAt φ x y) : RegAt φ (-x) (-y) := by
  obtain ⟨r, d, hd, h1, h2⟩ := h
  exact ⟨-r, d, hd, by simp [h1], by simp [h2]⟩

/-- If `x` is regular along `φ` with value `y` and `x'` with value `y'`, then `x - x'` is regular
with value `y - y'`. -/
theorem RegAt.sub {x y x' y' : K} (h : RegAt φ x y) (h' : RegAt φ x' y') :
    RegAt φ (x - x') (y - y') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- If `x` is regular along `φ` with a value `y ≠ 0`, then `x⁻¹` is regular with value `y⁻¹`. -/
theorem RegAt.inv {x y : K} (h : RegAt φ x y) (hy : y ≠ 0) : RegAt φ x⁻¹ y⁻¹ := by
  obtain ⟨r, d, hd, h1, h2⟩ := h
  have hinj := IsFractionRing.injective R K
  have hd' : algebraMap R K (φ d) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R K)]; exact fun e => hd (hinj e)
  have hr : φ r ≠ 0 := by
    intro e; rw [e, map_zero] at h2
    exact mul_ne_zero hy hd' h2
  have hr' : r ≠ 0 := by rintro rfl; simp at hr
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, eq_comm, ← map_zero (algebraMap R K)] at h1
    exact hr' (hinj h1)
  refine ⟨d, r, hr, ?_, ?_⟩
  · rw [← h1]; field_simp
  · rw [← h2]; field_simp

/-- If `x` is regular along `φ` with value `y` and `x'` with a value `y' ≠ 0`, then `x / x'` is
regular with value `y / y'`. -/
theorem RegAt.div {x y x' y' : K} (h : RegAt φ x y) (h' : RegAt φ x' y') (hy : y' ≠ 0) :
    RegAt φ (x / x') (y / y') := by
  simpa [div_eq_mul_inv] using h.mul (h'.inv hy)

/-- The value along `φ` is well defined: if `x` is regular along `φ` with values `y` and `y'`,
then `y = y'`. -/
theorem RegAt.unique {x y y' : K} (h : RegAt φ x y) (h' : RegAt φ x y') : y = y' := by
  obtain ⟨r, d, hd, h1, h2⟩ := h
  obtain ⟨r', d', hd', h1', h2'⟩ := h'
  have hinj := IsFractionRing.injective R K
  have e : r * d' = r' * d := by
    apply hinj
    simp only [map_mul, ← h1, ← h1']; ring
  have e' : algebraMap R K (φ r) * algebraMap R K (φ d') =
      algebraMap R K (φ r') * algebraMap R K (φ d) := by
    simp only [← map_mul, e]
  have hd1 : algebraMap R K (φ d) ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R K)]; exact fun e => hd (hinj e)
  have hd2 : algebraMap R K (φ d') ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap R K)]; exact fun e => hd' (hinj e)
  have : (y - y') * (algebraMap R K (φ d) * algebraMap R K (φ d')) = 0 := by
    linear_combination (algebraMap R K (φ d')) * h2 - (algebraMap R K (φ d)) * h2' + e'
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (mul_ne_zero hd1 hd2)

theorem RegAt.alg_eq {p : R} {y : K} (h : RegAt φ (algebraMap R K p) y) :
    algebraMap R K (φ p) = y :=
  (regAt_alg φ p).unique h

theorem regAt_zero : RegAt φ (0 : K) 0 := by
  simpa using regAt_alg (K := K) φ 0

theorem regAt_one : RegAt φ (1 : K) 1 := by
  simpa using regAt_alg (K := K) φ 1

/-- If each `f i`, `i ∈ s`, is regular along `φ` with value `g i`, then `∏_{i ∈ s} f i` is regular
with value `∏_{i ∈ s} g i`. -/
theorem RegAt.prod {ι : Type*} (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, RegAt φ (f i) (g i)) :
    RegAt φ (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regAt_one
  | insert _ _ ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- If each `f i`, `i ∈ s`, is regular along `φ` with value `g i`, then `Σ_{i ∈ s} f i` is regular
with value `Σ_{i ∈ s} g i`. -/
theorem RegAt.sum {ι : Type*} (s : Finset ι) {f g : ι → K} (h : ∀ i ∈ s, RegAt φ (f i) (g i)) :
    RegAt φ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regAt_zero
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end RegAt

/-! ### The kernel of a substitution -/

/-- `f - f(X_v ↦ g)` lies in the ideal `(X_v - g)`. -/
theorem sub_aeval_update_mem {σ : Type*} [DecidableEq σ] (v : σ) (g f : MvPolynomial σ ℚ) :
    f - aeval (Function.update X v g) f ∈ Ideal.span {X v - g} := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    have e : p * X i - aeval (Function.update X v g) p * Function.update X v g i =
        (p - aeval (Function.update X v g) p) * X i +
          aeval (Function.update X v g) p * (X i - Function.update X v g i) := by ring
    rw [e]
    refine add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    by_cases h : i = v
    · subst h; simpa using Ideal.subset_span (Set.mem_singleton _)
    · simp [Function.update_of_ne h]

/-- A polynomial that vanishes under the substitution `X_v ↦ g` lies in the ideal `(X_v - g)`. -/
theorem mem_span_of_aeval_update_eq_zero {σ : Type*} [DecidableEq σ] (v : σ)
    (g f : MvPolynomial σ ℚ) (h : aeval (Function.update X v g) f = 0) :
    f ∈ Ideal.span {X v - g} := by
  simpa [h] using sub_aeval_update_mem v g f

/-! ### Products over finite sets -/

theorem prod_erase_eq_prod_ite {α M : Type*} [CommMonoid M] [DecidableEq α] (s : Finset α)
    {e : α} (he : e ∈ s) (h : α → M) :
    ∏ x ∈ s.erase e, h x = ∏ x ∈ s, if x = e then 1 else h x := by
  rw [← Finset.mul_prod_erase s _ he, if_pos rfl, one_mul]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [if_neg (Finset.ne_of_mem_erase hx)]

/-- The product over `Fin (m + 1)` without `a` is the product over `Fin m` along `a.succAbove`. -/
theorem prod_erase_succAbove {M : Type*} [CommMonoid M] {m : ℕ} (a : Fin (m + 1))
    (g : Fin (m + 1) → M) :
    ∏ i ∈ Finset.univ.erase a, g i = ∏ i : Fin m, g (a.succAbove i) := by
  rw [prod_erase_eq_prod_ite _ (Finset.mem_univ a), Fin.prod_univ_succAbove _ a, if_pos rfl,
    one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_neg (Fin.succAbove_ne a i)]

theorem prod_erase_succAbove' {M : Type*} [CommMonoid M] {m : ℕ} (c : Fin (m + 1)) (j : Fin m)
    (h : Fin (m + 1) → M) :
    ∏ x ∈ Finset.univ.erase (c.succAbove j), h x =
      h c * ∏ y ∈ Finset.univ.erase j, h (c.succAbove y) := by
  rw [prod_erase_eq_prod_ite _ (Finset.mem_univ _), Fin.prod_univ_succAbove _ c,
    if_neg (Fin.succAbove_ne c j).symm, prod_erase_eq_prod_ite _ (Finset.mem_univ j)]
  congr 1
  refine Finset.prod_congr rfl fun y _ => ?_
  simp only [Fin.succAbove_right_inj]

/-! ### The cross of a box -/

/-- The product over the boxes outside the cross of `(a, c)`. -/
theorem prod_not_cross {M : Type*} [CommMonoid M] (a c : Fin n) (f : Fin n × Fin n → M) :
    ∏ b ∈ Finset.univ.filter (fun b => ¬ InCross a c b), f b =
      ∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.univ.erase c, f (i, j) := by
  have : Finset.univ.filter (fun b => ¬ InCross a c b) =
      (Finset.univ.erase a) ×ˢ (Finset.univ.erase c) := by
    ext ⟨i, j⟩; simp [InCross, not_or]
  rw [this, Finset.prod_product]

/-- The product over the cross of `(a, c)`: row `a`, then column `c` without `(a, c)`. -/
theorem prod_cross {M : Type*} [CommMonoid M] (a c : Fin n) (f : Fin n × Fin n → M) :
    ∏ b ∈ Finset.univ.filter (InCross a c), f b =
      (∏ j, f (a, j)) * ∏ i ∈ Finset.univ.erase a, f (i, c) := by
  rw [Finset.prod_filter, Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  congr 1
  · simp [InCross]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi : i ≠ a := Finset.ne_of_mem_erase hi
    simp [InCross, hi]

theorem prod_not_cross_succAbove {M : Type*} [CommMonoid M] {m : ℕ} (a c : Fin (m + 1))
    (f : Fin (m + 1) × Fin (m + 1) → M) :
    ∏ b ∈ Finset.univ.filter (fun b => ¬ InCross a c b), f b =
      ∏ b : Fin m × Fin m, f (a.succAbove b.1, c.succAbove b.2) := by
  rw [prod_not_cross, prod_erase_succAbove, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_erase_succAbove]

/-! ### Substitutions of a column variable -/

/-- The substitution `col_c ↦ g`. -/
abbrev substCol (c : Fin n) (g : MvPolynomial (GBasis n) ℚ) :
    MvPolynomial (GBasis n) ℚ →ₐ[ℚ] MvPolynomial (GBasis n) ℚ :=
  aeval (Function.update X (GBasis.col c) g)

@[simp] theorem substCol_row (c i : Fin n) (g : MvPolynomial (GBasis n) ℚ) :
    substCol c g (X (GBasis.row i)) = X (GBasis.row i) := by
  simp [Function.update_of_ne]

@[simp] theorem substCol_col (c j : Fin n) (g : MvPolynomial (GBasis n) ℚ) :
    substCol c g (X (GBasis.col j)) = if j = c then g else X (GBasis.col j) := by
  by_cases h : j = c
  · subst h; simp
  · simp [h, Function.update_of_ne]

@[simp] theorem substCol_beta (c : Fin n) (g : MvPolynomial (GBasis n) ℚ) :
    substCol c g (X GBasis.beta) = X GBasis.beta := by
  simp [Function.update_of_ne]

theorem substCol_lin_tt {c j : Fin n} (i : Fin n) (g : MvPolynomial (GBasis n) ℚ) (hj : j ≠ c) :
    substCol c g (lin (tt i j)) = lin (tt i j) := by
  simp only [lin_tt, map_add, substCol_row, substCol_col, if_neg hj]

theorem substCol_lin_tt_sub {c j : Fin n} (i : Fin n) (g : MvPolynomial (GBasis n) ℚ)
    (hj : j ≠ c) : substCol c g (lin (tt i j - bet)) = lin (tt i j - bet) := by
  simp only [lin_sub, lin_tt, lin_bet, map_sub, map_add, substCol_row, substCol_col,
    substCol_beta, if_neg hj]

theorem substCol_lin_bet_sub {c j : Fin n} (i : Fin n) (g : MvPolynomial (GBasis n) ℚ)
    (hj : j ≠ c) : substCol c g (lin (bet - tt i j)) = lin (bet - tt i j) := by
  simp only [lin_sub, lin_tt, lin_bet, map_sub, map_add, substCol_row, substCol_col,
    substCol_beta, if_neg hj]

theorem substCol_lin_col_add {c j j' : Fin n} (g : MvPolynomial (GBasis n) ℚ) (hj : j ≠ c)
    (hj' : j' ≠ c) : substCol c g (lin (col j - col j' + bet)) = lin (col j - col j' + bet) := by
  simp only [lin_add, lin_sub, lin_col, lin_bet, map_add, map_sub, substCol_col, substCol_beta,
    if_neg hj, if_neg hj']

theorem substCol_lin_col_sub {c j j' : Fin n} (g : MvPolynomial (GBasis n) ℚ) (hj : j ≠ c)
    (hj' : j' ≠ c) : substCol c g (lin (col j - col j')) = lin (col j - col j') := by
  simp only [lin_sub, lin_col, map_sub, substCol_col, if_neg hj, if_neg hj']

/-- On the lattice wall `col_c = -row_a`, `t_ac = 0`. -/
theorem latt_lin_tt (a c : Fin n) : substCol c (-X (GBasis.row a)) (lin (tt a c)) = 0 := by
  simp only [lin_tt, map_add, substCol_row, substCol_col, eq_self_iff_true, if_true]; ring

/-- On the lattice wall, `col_c - col_j + β = β - t_aj`. -/
theorem latt_lin_col_add (a : Fin n) {c j : Fin n} (hj : j ≠ c) :
    substCol c (-X (GBasis.row a)) (lin (col c - col j + bet)) = lin (bet - tt a j) := by
  simp only [lin_add, lin_sub, lin_col, lin_bet, lin_tt, map_add, map_sub, substCol_col,
    substCol_beta, eq_self_iff_true, if_true, if_neg hj]; ring

/-- On the lattice wall, `col_c - col_j = -t_aj`. -/
theorem latt_lin_col_sub (a : Fin n) {c j : Fin n} (hj : j ≠ c) :
    substCol c (-X (GBasis.row a)) (lin (col c - col j)) = -lin (tt a j) := by
  simp only [lin_sub, lin_col, lin_tt, map_sub, substCol_col, eq_self_iff_true, if_true,
    if_neg hj]; ring

/-- On the reverse wall `col_c = β - row_a`, `t_ac - β = 0`. -/
theorem rev_lin_tt_sub (a c : Fin n) :
    substCol c (X GBasis.beta - X (GBasis.row a)) (lin (tt a c - bet)) = 0 := by
  simp only [lin_sub, lin_tt, lin_bet, map_sub, map_add, substCol_row, substCol_col,
    substCol_beta, eq_self_iff_true, if_true]; ring

/-- On the reverse wall, `col_j - col_c + β = t_aj`. -/
theorem rev_lin_col_add (a : Fin n) {c j : Fin n} (hj : j ≠ c) :
    substCol c (X GBasis.beta - X (GBasis.row a)) (lin (col j - col c + bet)) = lin (tt a j) := by
  simp only [lin_add, lin_sub, lin_col, lin_bet, lin_tt, map_add, map_sub, substCol_col,
    substCol_beta, eq_self_iff_true, if_true, if_neg hj]; ring

/-- On the reverse wall, `col_j - col_c = t_aj - β`. -/
theorem rev_lin_col_sub (a : Fin n) {c j : Fin n} (hj : j ≠ c) :
    substCol c (X GBasis.beta - X (GBasis.row a)) (lin (col j - col c)) = lin (tt a j - bet) := by
  simp only [lin_sub, lin_col, lin_tt, lin_bet, map_sub, substCol_col, eq_self_iff_true, if_true,
    if_neg hj]; ring

/-- The evaluation point used to show that linear forms are nonzero. -/
def pt : GBasis n → ℚ
  | .row _ => 1
  | .col k => (k : ℕ)
  | .beta => 1 / 2

/-- A polynomial with a nonzero value at the point `pt` is nonzero. -/
theorem ne_zero_of_eval_pt {f : MvPolynomial (GBasis n) ℚ} (h : eval pt f ≠ 0) : f ≠ 0 := by
  rintro rfl; simp at h

/-- The linear form of `t_ij` is nonzero. -/
theorem lin_tt_ne_zero (i j : Fin n) : lin (tt i j) ≠ 0 := by
  apply ne_zero_of_eval_pt
  simp [pt]; positivity

/-- The linear form of `t_ij - β` is nonzero. -/
theorem lin_tt_sub_bet_ne_zero (i j : Fin n) : lin (tt i j - bet) ≠ 0 := by
  apply ne_zero_of_eval_pt
  simp [pt, lin_sub]; linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℚ) ≤ _)]

theorem val_ne {j j' : Fin n} (h : j ≠ j') : ((j : ℕ) : ℚ) ≠ ((j' : ℕ) : ℚ) := by
  exact_mod_cast Fin.val_ne_of_ne h

theorem latt_col_ne_zero (a c : Fin n) {j j' : Fin n} (h : j ≠ j') :
    substCol c (-X (GBasis.row a)) (lin (col j - col j')) ≠ 0 := by
  apply ne_zero_of_eval_pt
  have h0 := (Nat.cast_nonneg (j : ℕ) : (0 : ℚ) ≤ _)
  have h1 := (Nat.cast_nonneg (j' : ℕ) : (0 : ℚ) ≤ _)
  have h2 := val_ne h
  simp only [lin_sub, lin_col, map_sub, substCol_col]
  split_ifs with hj hj'
  · exact absurd (hj.trans hj'.symm) h
  · simp [pt]; linarith
  · simp [pt]; linarith
  · simp [pt]; exact sub_ne_zero.2 h2

theorem rev_tt_ne_zero (a c : Fin n) (i j : Fin n) :
    substCol c (X GBasis.beta - X (GBasis.row a)) (lin (tt i j)) ≠ 0 := by
  apply ne_zero_of_eval_pt
  have h0 := (Nat.cast_nonneg (j : ℕ) : (0 : ℚ) ≤ _)
  simp only [lin_tt, map_add, substCol_row, substCol_col]
  split_ifs with hj
  · simp [pt]
  · simp [pt]; linarith

theorem rev_col_ne_zero (a c : Fin n) {j j' : Fin n} (h : j ≠ j') :
    substCol c (X GBasis.beta - X (GBasis.row a)) (lin (col j - col j')) ≠ 0 := by
  apply ne_zero_of_eval_pt
  have h0 := (Nat.cast_nonneg (j : ℕ) : (0 : ℚ) ≤ _)
  have h1 := (Nat.cast_nonneg (j' : ℕ) : (0 : ℚ) ≤ _)
  have h2 := val_ne h
  simp only [lin_sub, lin_col, map_sub, substCol_col]
  split_ifs with hj hj'
  · exact absurd (hj.trans hj'.symm) h
  · simp [pt]; linarith
  · simp [pt]; linarith
  · simp [pt]; exact sub_ne_zero.2 h2

/-- A nonzero polynomial is nonzero in the fraction field. -/
theorem alg_ne_zero {f : MvPolynomial (GBasis n) ℚ} (h : f ≠ 0) :
    algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) f ≠ 0 := fun e =>
  h (IsFractionRing.injective _ (SymFrac n) (e.trans (map_zero _).symm))

/-- `∏_{x ∈ s} (-f x) = (-1)^{|s|} ∏_{x ∈ s} f x`. -/
theorem prod_neg_eq {α M : Type*} [CommRing M] (s : Finset α) (f : α → M) :
    ∏ x ∈ s, -f x = (-1) ^ s.card * ∏ x ∈ s, f x := by
  simp_rw [neg_eq_neg_one_mul (f _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- `p = hookLp · q + (β - hookLp) ∏ t_ij` for the polynomials `p`, `q` of `PuF n`, `WuF n`. -/
theorem PuF_poly_eq (p q : MvPolynomial (GBasis n) ℚ)
    (hp : algebraMap _ (SymFrac n) p = PuF n) (hq : algebraMap _ (SymFrac n) q = WuF n) :
    p = lin (hookLp n) * q +
      (lin bet - lin (hookLp n)) * ∏ b : Fin n × Fin n, lin (tt b.1 b.2) := by
  apply IsFractionRing.injective _ (SymFrac n)
  rw [hp, map_add, map_mul, hq, map_mul, map_sub, map_prod]
  unfold PuF WuF
  simp only [linF]
  ring

theorem skipVar_injective {m : ℕ} (a c : Fin (m + 1)) : Function.Injective (skipVar a c) := by
  intro x y h
  cases x <;> cases y <;> simp_all [skipVar, Fin.succAbove_right_inj]

/-- `ι` on fractions: the extension of `rename (skipVar a c)` to the fraction fields. -/
def skipFrac {m : ℕ} (a c : Fin (m + 1)) : SymFrac m →+* SymFrac (m + 1) :=
  IsFractionRing.lift (g := (algebraMap (MvPolynomial (GBasis (m + 1)) ℚ) (SymFrac (m + 1))).comp
    (rename (R := ℚ) (skipVar a c)).toRingHom)
    ((IsFractionRing.injective _ _).comp (rename_injective _ (skipVar_injective a c)))

theorem skipFrac_alg {m : ℕ} (a c : Fin (m + 1)) (x : MvPolynomial (GBasis m) ℚ) :
    skipFrac a c (algebraMap _ _ x) = algebraMap _ (SymFrac (m + 1)) (rename (skipVar a c) x) :=
  IsFractionRing.lift_algebraMap _ x

section Rename

variable {m : ℕ} (a c : Fin (m + 1))

@[simp] theorem rename_lin_tt (i j : Fin m) :
    rename (R := ℚ) (skipVar a c) (lin (tt i j)) = lin (tt (a.succAbove i) (c.succAbove j)) := by
  simp [skipVar]

@[simp] theorem rename_lin_tt_sub (i j : Fin m) :
    rename (R := ℚ) (skipVar a c) (lin (tt i j - bet)) =
      lin (tt (a.succAbove i) (c.succAbove j) - bet) := by
  simp [skipVar, lin_sub]

@[simp] theorem rename_lin_col_add (j j' : Fin m) :
    rename (R := ℚ) (skipVar a c) (lin (col j - col j' + bet)) =
      lin (col (c.succAbove j) - col (c.succAbove j') + bet) := by
  simp [skipVar, lin_sub, lin_add]

@[simp] theorem rename_lin_col_sub (j j' : Fin m) :
    rename (R := ℚ) (skipVar a c) (lin (col j - col j')) =
      lin (col (c.succAbove j) - col (c.succAbove j')) := by
  simp [skipVar, lin_sub]

@[simp] theorem rename_lin_bet :
    rename (R := ℚ) (skipVar a c) (lin (bet : Wt m)) = lin (bet : Wt (m + 1)) := by
  simp [skipVar]

theorem rename_lin_hookLp :
    rename (R := ℚ) (skipVar a c) (lin (hookLp m)) + lin (tt a c - bet) = lin (hookLp (m + 1)) := by
  simp only [hookLp, lin_sub, lin_sum, lin_zsmul, lin_tt, lin_bet, map_sub, map_sum, map_add,
    map_mul, rename_X, algHom_C, skipVar]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Fin.sum_univ_succAbove _ a,
    Fin.sum_univ_succAbove (fun i => X (GBasis.col i)) c]
  simp only [algebraMap_eq]
  push_cast
  rw [C_sub, C_sub, C_add, C_1]
  ring

theorem substCol_rename (g : MvPolynomial (GBasis (m + 1)) ℚ) (f : MvPolynomial (GBasis m) ℚ) :
    substCol c g (rename (skipVar a c) f) = rename (skipVar a c) f := by
  have : (substCol c g).comp (rename (skipVar a c)) = rename (skipVar a c) := by
    apply algHom_ext
    intro b
    cases b <;> simp [skipVar, Fin.succAbove_ne]
  exact congrArg
    (fun F : MvPolynomial (GBasis m) ℚ →ₐ[ℚ] MvPolynomial (GBasis (m + 1)) ℚ => F f) this

end Rename

/-- On the reverse wall `col_c = β - row_a`, `𝔤^J_{m+1}` is regular with value `ι(𝔤^J_m)`. -/
theorem regAt_gJ_reverse {m : ℕ} (a c : Fin (m + 1)) :
    RegAt (substCol c (X GBasis.beta - X (GBasis.row a))) (gJ (m + 1)) (skipFrac a c (gJ m)) := by
  set φ := substCol c (X GBasis.beta - X (GBasis.row a)) with hφ
  set alg := algebraMap (MvPolynomial (GBasis (m + 1)) ℚ) (SymFrac (m + 1)) with halg
  -- values of `φ`
  have r1 : ∀ i j, j ≠ c → φ (lin (tt i j)) = lin (tt i j) := fun i _ hj =>
    substCol_lin_tt i _ hj
  have r1' : ∀ i j, j ≠ c → φ (lin (tt i j - bet)) = lin (tt i j - bet) := fun i _ hj =>
    substCol_lin_tt_sub i _ hj
  have r2 : φ (lin (tt a c - bet)) = 0 := rev_lin_tt_sub a c
  have r3 : ∀ j, j ≠ c → φ (lin (col j - col c + bet)) = lin (tt a j) := fun _ hj =>
    rev_lin_col_add a hj
  have r4 : ∀ j, j ≠ c → φ (lin (col j - col c)) = lin (tt a j - bet) := fun _ hj =>
    rev_lin_col_sub a hj
  have r5 : ∀ j j', j ≠ c → j' ≠ c →
      φ (lin (col j - col j' + bet)) = lin (col j - col j' + bet) := fun _ _ hj hj' =>
    substCol_lin_col_add _ hj hj'
  have r6 : ∀ j j', j ≠ c → j' ≠ c → φ (lin (col j - col j')) = lin (col j - col j') :=
    fun _ _ hj hj' => substCol_lin_col_sub _ hj hj'
  have hreg : RegAt φ (gJ (m + 1))
      (∑ j, (∏ i, alg (φ (lin (tt i j - bet))) / alg (φ (lin (tt i j)))) *
        ∏ j' ∈ Finset.univ.erase j,
          alg (φ (lin (col j - col j' + bet))) / alg (φ (lin (col j - col j')))) :=
    RegAt.sum _ fun j _ => (RegAt.prod _ fun i _ =>
      (regAt_alg φ _).div (regAt_alg φ _) (alg_ne_zero (rev_tt_ne_zero a c i j))).mul
      (RegAt.prod _ fun j' hj' => (regAt_alg φ _).div (regAt_alg φ _)
        (alg_ne_zero (rev_col_ne_zero a c (Finset.ne_of_mem_erase hj').symm)))
  convert hreg using 1
  -- the value is `ι(𝔤^J_m)`
  rw [Fin.sum_univ_succAbove _ c]
  have h0 : (∏ i, alg (φ (lin (tt i c - bet))) / alg (φ (lin (tt i c)))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by rw [r2, map_zero, zero_div])
  rw [h0, zero_mul, zero_add]
  unfold gJ
  simp only [map_sum, map_mul, map_prod, map_div₀, linF, skipFrac_alg, rename_lin_tt,
    rename_lin_tt_sub, rename_lin_col_add, rename_lin_col_sub, ← halg]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : c.succAbove j ≠ c := Fin.succAbove_ne c j
  rw [Fin.prod_univ_succAbove _ a, prod_erase_succAbove' c j, r3 _ hj, r4 _ hj, r1 _ _ hj,
    r1' _ _ hj]
  have e1 : ∀ i : Fin m, alg (φ (lin (tt (a.succAbove i) (c.succAbove j) - bet))) /
      alg (φ (lin (tt (a.succAbove i) (c.succAbove j)))) =
      alg (lin (tt (a.succAbove i) (c.succAbove j) - bet)) /
        alg (lin (tt (a.succAbove i) (c.succAbove j))) := fun i => by
    rw [r1 _ _ hj, r1' _ _ hj]
  have e2 : ∀ y ∈ Finset.univ.erase j,
      alg (φ (lin (col (c.succAbove j) - col (c.succAbove y) + bet))) /
        alg (φ (lin (col (c.succAbove j) - col (c.succAbove y)))) =
      alg (lin (col (c.succAbove j) - col (c.succAbove y) + bet)) /
        alg (lin (col (c.succAbove j) - col (c.succAbove y))) := fun y _ => by
    rw [r5 _ _ hj (Fin.succAbove_ne c y), r6 _ _ hj (Fin.succAbove_ne c y)]
  rw [Finset.prod_congr rfl fun i _ => e1 i, Finset.prod_congr rfl e2]
  have hne1 : alg (lin (tt a (c.succAbove j))) ≠ 0 := alg_ne_zero (lin_tt_ne_zero _ _)
  have hne2 : alg (lin (tt a (c.succAbove j) - bet)) ≠ 0 :=
    alg_ne_zero (lin_tt_sub_bet_ne_zero _ _)
  have h1 : alg (lin (tt a (c.succAbove j) - bet)) / alg (lin (tt a (c.succAbove j))) *
      (alg (lin (tt a (c.succAbove j))) / alg (lin (tt a (c.succAbove j) - bet))) = 1 := by
    rw [div_mul_div_comm, mul_comm (alg (lin (tt a (c.succAbove j)))),
      div_self (mul_ne_zero hne2 hne1)]
  linear_combination -(∏ i : Fin m, alg (lin (tt (a.succAbove i) (c.succAbove j) - bet)) /
        alg (lin (tt (a.succAbove i) (c.succAbove j)))) *
      (∏ y ∈ Finset.univ.erase j, alg (lin (col (c.succAbove j) - col (c.succAbove y) + bet)) /
        alg (lin (col (c.succAbove j) - col (c.succAbove y)))) * h1

/-- `∏ t_ij = ∏_{cross} t_ij · ι(∏ t_ij)` for the lattices of sizes `m + 1` and `m`. -/
theorem prod_tt_eq_cross_mul_rename {m : ℕ} (a c : Fin (m + 1)) :
    ∏ b : Fin (m + 1) × Fin (m + 1), lin (tt b.1 b.2) =
      (∏ b ∈ Finset.univ.filter (InCross a c), lin (tt b.1 b.2)) *
        rename (skipVar a c) (∏ b : Fin m × Fin m, lin (tt b.1 b.2)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (InCross a c),
    prod_not_cross_succAbove, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun b _ => (rename_lin_tt a c b.1 b.2).symm

end JackWalls

open JackWalls

variable {n : ℕ}

/-- **Lattice wall for `WuF`** (notes (W1)). Modulo `t_ac`,
`WuF ≡ -∏_{(i,j) ∉ cross} t_ij · ∏_{(i,j) ∈ cross} (β - t_ij)`. -/
theorem WuF_lattice_wall (a c : Fin n) (q : MvPolynomial (GBasis n) ℚ)
    (hq : algebraMap _ (SymFrac n) q = WuF n) :
    q + (∏ b ∈ Finset.univ.filter (fun b => ¬ InCross a c b), lin (tt b.1 b.2)) *
        ∏ b ∈ Finset.univ.filter (InCross a c), lin (bet - tt b.1 b.2) ∈
      Ideal.span {lin (tt a c)} := by
  set φ := substCol c (-X (GBasis.row a)) with hφ
  set alg := algebraMap (MvPolynomial (GBasis n) ℚ) (SymFrac n) with halg
  have hinj : Function.Injective alg := IsFractionRing.injective _ _
  -- values of `φ`
  have v1 : ∀ i j, j ≠ c → φ (lin (tt i j)) = lin (tt i j) := fun i _ hj =>
    substCol_lin_tt i _ hj
  have v2 : φ (lin (tt a c)) = 0 := latt_lin_tt a c
  have v3 : ∀ j, j ≠ c → φ (lin (col c - col j + bet)) = lin (bet - tt a j) := fun _ hj =>
    latt_lin_col_add a hj
  have v4 : ∀ j, j ≠ c → φ (lin (col c - col j)) = -lin (tt a j) := fun _ hj =>
    latt_lin_col_sub a hj
  have v5 : ∀ i j, j ≠ c → φ (lin (bet - tt i j)) = lin (bet - tt i j) := fun i _ hj =>
    substCol_lin_bet_sub i _ hj
  have v6 : ∀ i, φ (lin (tt i c - bet)) = -φ (lin (bet - tt i c)) := by
    intro i; rw [← map_neg]; congr 1; simp only [lin_sub]; ring
  -- the regular value of `WuF n` along `φ`
  have hsplit : WuF n = (∏ i, (linF (tt i c - bet) * ∏ j ∈ Finset.univ.erase c, linF (tt i j))) *
        ∏ j ∈ Finset.univ.erase c, linF (col c - col j + bet) / linF (col c - col j) +
      (∏ b : Fin n × Fin n, linF (tt b.1 b.2)) * ∑ j ∈ Finset.univ.erase c,
        (∏ i, linF (tt i j - bet) / linF (tt i j)) *
          ∏ j' ∈ Finset.univ.erase j, linF (col j - col j' + bet) / linF (col j - col j') := by
    unfold WuF gJ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c), mul_add, ← mul_assoc]
    congr 2
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    have : linF (tt i c) ≠ 0 := alg_ne_zero (lin_tt_ne_zero i c)
    field_simp
  have hreg : RegAt φ (alg q)
      ((∏ i, (alg (φ (lin (tt i c - bet))) * ∏ j ∈ Finset.univ.erase c, alg (φ (lin (tt i j))))) *
        ∏ j ∈ Finset.univ.erase c, alg (φ (lin (col c - col j + bet))) /
          alg (φ (lin (col c - col j))) + 0) := by
    rw [hq, hsplit]
    refine RegAt.add ?_ ?_
    · refine RegAt.mul (RegAt.prod _ fun i _ => (regAt_alg φ _).mul
        (RegAt.prod _ fun j _ => regAt_alg φ _)) (RegAt.prod _ fun j hj => (regAt_alg φ _).div
          (regAt_alg φ _) (alg_ne_zero (latt_col_ne_zero a c (Finset.ne_of_mem_erase hj).symm)))
    · have h0 : RegAt φ (∏ b : Fin n × Fin n, linF (tt b.1 b.2)) 0 := by
        have := RegAt.prod (φ := φ) Finset.univ fun (b : Fin n × Fin n) _ =>
          regAt_alg (K := SymFrac n) φ (lin (tt b.1 b.2))
        have hz : (∏ b : Fin n × Fin n, alg (φ (lin (tt b.1 b.2)))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (a, c)) (by simp only [v2, map_zero])
        rw [hz] at this; exact this
      have hw := RegAt.sum (φ := φ) (Finset.univ.erase c) fun j hj =>
        (RegAt.prod Finset.univ fun i _ => (regAt_alg (K := SymFrac n) φ (lin (tt i j - bet))).div
          (regAt_alg φ (lin (tt i j)))
          (alg_ne_zero (by rw [v1 i j (Finset.ne_of_mem_erase hj)]; exact lin_tt_ne_zero i j))).mul
        (RegAt.prod (Finset.univ.erase j) fun j' hj' =>
          (regAt_alg (K := SymFrac n) φ (lin (col j - col j' + bet))).div
          (regAt_alg φ (lin (col j - col j')))
          (alg_ne_zero (latt_col_ne_zero a c (Finset.ne_of_mem_erase hj').symm)))
      have := h0.mul hw
      rw [zero_mul] at this; exact this
  have hval := hreg.alg_eq
  rw [show lin (tt a c) = X (GBasis.col c) - (-X (GBasis.row a)) by simp only [lin_tt]; ring]
  apply mem_span_of_aeval_update_eq_zero
  apply hinj
  rw [map_zero]
  change alg (φ _) = 0
  rw [map_add, map_add, hval, add_zero, map_mul, map_mul, prod_not_cross, prod_cross]
  simp only [map_mul, map_prod]
  have hrow : ∀ i, ∏ j ∈ Finset.univ.erase c, alg (φ (lin (tt i j))) =
      ∏ j ∈ Finset.univ.erase c, linF (tt i j) := fun i =>
    Finset.prod_congr rfl fun j hj => by rw [v1 i j (Finset.ne_of_mem_erase hj)]; rfl
  have hcolc : ∏ j ∈ Finset.univ.erase c,
      alg (φ (lin (col c - col j + bet))) / alg (φ (lin (col c - col j))) =
      ∏ j ∈ Finset.univ.erase c, linF (bet - tt a j) / -linF (tt a j) :=
    Finset.prod_congr rfl fun j hj => by
      rw [v3 j (Finset.ne_of_mem_erase hj), v4 j (Finset.ne_of_mem_erase hj), map_neg]; rfl
  have hrowa : ∏ j, alg (φ (lin (bet - tt a j))) =
      alg (φ (lin (bet - tt a c))) * ∏ j ∈ Finset.univ.erase c, linF (bet - tt a j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [v5 a j (Finset.ne_of_mem_erase hj)]; rfl
  have hcanc : (∏ j ∈ Finset.univ.erase c, linF (tt a j)) *
      ∏ j ∈ Finset.univ.erase c, linF (bet - tt a j) / -linF (tt a j) =
      ∏ j ∈ Finset.univ.erase c, -linF (bet - tt a j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : linF (tt a j) ≠ 0 := alg_ne_zero (lin_tt_ne_zero a j)
    rw [div_neg, mul_neg, neg_inj]; field_simp
  have hk : (Finset.univ.erase a).card = (Finset.univ.erase c).card := by
    simp [Finset.card_erase_of_mem]
  have hsign : ((-1 : SymFrac n) ^ (Finset.univ.erase c).card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; simp
  simp_rw [hrow, v6, map_neg]
  rw [hcolc, hrowa, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Finset.prod_mul_distrib,
    prod_neg_eq (Finset.univ.erase a), hk]
  rw [prod_neg_eq] at hcanc
  linear_combination (-(alg (φ (lin (bet - tt a c)))) * (-1) ^ (Finset.univ.erase c).card *
      (∏ i ∈ Finset.univ.erase a, alg (φ (lin (bet - tt i c)))) *
      ∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.univ.erase c, linF (tt i j)) * hcanc +
    (-(alg (φ (lin (bet - tt a c)))) *
      (∏ i ∈ Finset.univ.erase a, alg (φ (lin (bet - tt i c)))) *
      (∏ i ∈ Finset.univ.erase a, ∏ j ∈ Finset.univ.erase c, linF (tt i j)) *
      ∏ j ∈ Finset.univ.erase c, linF (bet - tt a j)) * hsign

/-- **Lattice wall for `PuF`** (notes (W2)). `PuF ≡ hookLp · WuF` modulo `t_ac`. -/
theorem PuF_lattice_wall (a c : Fin n) (p q : MvPolynomial (GBasis n) ℚ)
    (hp : algebraMap _ (SymFrac n) p = PuF n) (hq : algebraMap _ (SymFrac n) q = WuF n) :
    p - lin (hookLp n) * q ∈ Ideal.span {lin (tt a c)} := by
  have hdvd : lin (tt a c) ∣ ∏ b : Fin n × Fin n, lin (tt b.1 b.2) := by
    have := Finset.dvd_prod_of_mem (fun b : Fin n × Fin n => lin (tt b.1 b.2))
      (Finset.mem_univ (a, c))
    exact this
  have hmem : ∏ b : Fin n × Fin n, lin (tt b.1 b.2) ∈ Ideal.span {lin (tt a c)} :=
    Ideal.mem_span_singleton.2 hdvd
  rw [PuF_poly_eq p q hp hq, add_sub_cancel_left]
  exact Ideal.mul_mem_left _ _ hmem

/-- **Pivot wall** (notes (W3)). `PuF ≡ β ∏_{i,j} t_ij` modulo `hookLp`. -/
theorem PuF_pivot_wall (p q : MvPolynomial (GBasis n) ℚ)
    (hp : algebraMap _ (SymFrac n) p = PuF n) (hq : algebraMap _ (SymFrac n) q = WuF n) :
    p - lin bet * ∏ b : Fin n × Fin n, lin (tt b.1 b.2) ∈ Ideal.span {lin (hookLp n)} := by
  rw [PuF_poly_eq p q hp hq]
  have : lin (hookLp n) * q + (lin bet - lin (hookLp n)) * ∏ b : Fin n × Fin n, lin (tt b.1 b.2) -
      lin bet * ∏ b : Fin n × Fin n, lin (tt b.1 b.2) =
      lin (hookLp n) * (q - ∏ b : Fin n × Fin n, lin (tt b.1 b.2)) := by ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- **Reverse wall for `WuF`** (notes (W4)). Modulo `t_ac - β`,
`WuF (m+1) ≡ ∏_{cross} t_ij · ι(WuF m)`. -/
theorem WuF_reverse_wall {m : ℕ} (a c : Fin (m + 1)) (q : MvPolynomial (GBasis (m + 1)) ℚ)
    (q' : MvPolynomial (GBasis m) ℚ) (hq : algebraMap _ (SymFrac (m + 1)) q = WuF (m + 1))
    (hq' : algebraMap _ (SymFrac m) q' = WuF m) :
    q - (∏ b ∈ Finset.univ.filter (InCross a c), lin (tt b.1 b.2)) * rename (skipVar a c) q' ∈
      Ideal.span {lin (tt a c - bet)} := by
  set φ := substCol c (X GBasis.beta - X (GBasis.row a)) with hφ
  set alg := algebraMap (MvPolynomial (GBasis (m + 1)) ℚ) (SymFrac (m + 1)) with halg
  have hinj : Function.Injective alg := IsFractionRing.injective _ _
  have hreg : RegAt φ (alg q)
      (alg (φ (∏ b : Fin (m + 1) × Fin (m + 1), lin (tt b.1 b.2))) * skipFrac a c (gJ m)) := by
    rw [hq]
    unfold WuF
    rw [show (∏ b : Fin (m + 1) × Fin (m + 1), linF (tt b.1 b.2)) =
      alg (∏ b : Fin (m + 1) × Fin (m + 1), lin (tt b.1 b.2)) from (map_prod _ _ _).symm]
    exact (regAt_alg φ _).mul (regAt_gJ_reverse a c)
  have hval := hreg.alg_eq
  rw [show lin (tt a c - bet) = X (GBasis.col c) - (X GBasis.beta - X (GBasis.row a)) by
    simp only [lin_sub, lin_tt, lin_bet]; ring]
  apply mem_span_of_aeval_update_eq_zero
  apply hinj
  rw [map_zero]
  change alg (φ _) = 0
  rw [map_sub, map_sub, hval, prod_tt_eq_cross_mul_rename a c, map_mul, map_mul, map_mul, map_mul,
    substCol_rename, substCol_rename, halg, ← skipFrac_alg, ← skipFrac_alg, hq']
  unfold WuF
  simp only [map_mul, map_prod, linF]
  ring

/-- **Reverse wall for `PuF`** (notes (W4)). Modulo `t_ac - β`,
`PuF (m+1) ≡ ∏_{cross} t_ij · ι(PuF m)`. -/
theorem PuF_reverse_wall {m : ℕ} (a c : Fin (m + 1)) (p : MvPolynomial (GBasis (m + 1)) ℚ)
    (p' : MvPolynomial (GBasis m) ℚ) (hp : algebraMap _ (SymFrac (m + 1)) p = PuF (m + 1))
    (hp' : algebraMap _ (SymFrac m) p' = PuF m) :
    p - (∏ b ∈ Finset.univ.filter (InCross a c), lin (tt b.1 b.2)) * rename (skipVar a c) p' ∈
      Ideal.span {lin (tt a c - bet)} := by
  set φ := substCol c (X GBasis.beta - X (GBasis.row a)) with hφ
  set alg := algebraMap (MvPolynomial (GBasis (m + 1)) ℚ) (SymFrac (m + 1)) with halg
  have hinj : Function.Injective alg := IsFractionRing.injective _ _
  have hb : φ (lin bet) = lin bet := by simp only [hφ, lin_bet, substCol_beta]
  have hH : φ (lin (hookLp (m + 1))) = rename (skipVar a c) (lin (hookLp m)) := by
    rw [← rename_lin_hookLp a c, map_add, substCol_rename]
    have : φ (lin (tt a c - bet)) = 0 := rev_lin_tt_sub a c
    rw [this, add_zero]
  have hreg : RegAt φ (alg p)
      (alg (φ (∏ b : Fin (m + 1) × Fin (m + 1), lin (tt b.1 b.2))) *
        (alg (φ (lin (hookLp (m + 1)))) * skipFrac a c (gJ m) - alg (φ (lin (hookLp (m + 1)))) +
          alg (φ (lin bet)))) := by
    rw [hp]
    unfold PuF
    rw [show (∏ b : Fin (m + 1) × Fin (m + 1), linF (tt b.1 b.2)) =
      alg (∏ b : Fin (m + 1) × Fin (m + 1), lin (tt b.1 b.2)) from (map_prod _ _ _).symm]
    exact (regAt_alg φ _).mul ((((regAt_alg φ _).mul (regAt_gJ_reverse a c)).sub
      (regAt_alg φ _)).add (regAt_alg φ _))
  have hval := hreg.alg_eq
  rw [show lin (tt a c - bet) = X (GBasis.col c) - (X GBasis.beta - X (GBasis.row a)) by
    simp only [lin_sub, lin_tt, lin_bet]; ring]
  apply mem_span_of_aeval_update_eq_zero
  apply hinj
  rw [map_zero]
  change alg (φ _) = 0
  rw [map_sub, map_sub, hval, hH, hb, prod_tt_eq_cross_mul_rename a c, map_mul, map_mul, map_mul,
    map_mul, substCol_rename, substCol_rename, halg, ← skipFrac_alg, ← skipFrac_alg,
    ← skipFrac_alg, hp']
  unfold PuF
  simp only [map_mul, map_add, map_sub, map_prod, linF, skipFrac_alg, rename_lin_bet]
  ring

end

end Geo
