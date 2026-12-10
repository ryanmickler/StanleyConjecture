import StanleyConj.KTTDefs

/-!
# `KTT.HookModel`: weighted homogeneity of polynomials and of matrices

Defines weighted homogeneity for polynomials in one variable and for matrices with polynomial
entries, and proves that it is preserved by sums, products, powers, composition and the
characteristic polynomial. A matrix with polynomial entries is *of degree* `γ` for the degrees `d`
of its indices if its entry `(i, j)` is weighted homogeneous of weight `γ + d j - d i`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, ours, unpublished and not
refereed), Lemma 2.5 (label `lem:weights`, its proof is Step 8) and Step 21.

The weights `w : σ → M` of the variables of `ℂ[σ] = MvPolynomial σ ℂ` lie in an additive
commutative group `M`.

* `PolyWt w γ P W`: a polynomial `P` in one variable `y` with coefficients in `ℂ[σ]`, where `y`
  has the weight `γ`, is homogeneous of total weight `W`, that is, its coefficient of `y^j` is
  weighted homogeneous of weight `W - j γ`. Closure under sums, differences, products, powers,
  composition, the division `divX` by `y`, and evaluation at an element of weight `γ`.
* `MatDeg w d γ A`: the square matrix `A` with entries in `ℂ[σ]` is of degree `γ`. Closure
  under sums, products, powers, multiplication by a homogeneous scalar and evaluation `P(A)` of
  a polynomial `P` with `PolyWt w γ P W`. The trace of a matrix of degree `γ` is homogeneous of
  weight `γ`.
* `polyWt_charpoly`: the characteristic polynomial `det(y - A)` of a matrix `A` of degree `γ`
  on an index set with `n` elements satisfies `PolyWt w γ (charpoly A) (n γ)`: its coefficient of
  `y^j` is homogeneous of weight `(n - j) γ`. In particular `det A` is homogeneous of weight
  `n γ` (`MatDeg.det`). This is the computation in the proof of Step 21 for `Ξ`.
-/

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

open MvPolynomial (IsWeightedHomogeneous)

variable {σ : Type*} {M : Type*} [AddCommGroup M]

/-- A polynomial `P` in one variable of weight `γ` with coefficients in `ℂ[σ]` is homogeneous of
total weight `W`: its coefficient of `y^j` is weighted homogeneous of weight `W - j γ`. -/
def PolyWt (w : σ → M) (γ : M) (P : Polynomial (MvPolynomial σ ℂ)) (W : M) : Prop :=
  ∀ j : ℕ, MvPolynomial.IsWeightedHomogeneous w (P.coeff j) (W - j • γ)

/-- A square matrix with entries in `ℂ[σ]` is of degree `γ` for the degrees `d` of its indices:
the entry `(i, j)` is weighted homogeneous of weight `γ + d j - d i`. -/
def MatDeg {ι : Type*} (w : σ → M) (d : ι → M) (γ : M) (A : Matrix ι ι (MvPolynomial σ ℂ)) :
    Prop :=
  ∀ i j, MvPolynomial.IsWeightedHomogeneous w (A i j) (γ + d j - d i)

/-! ## Weighted homogeneous elements of `ℂ[σ]` -/

section IsWH

variable {w : σ → M} {φ ψ : MvPolynomial σ ℂ} {m m' : M}

/-- Weighted homogeneity of weight `m` is weighted homogeneity of weight `m'` when `m = m'`. -/
theorem isWH_congr (h : IsWeightedHomogeneous w φ m) (hm : m = m') :
    IsWeightedHomogeneous w φ m' :=
  hm ▸ h

/-- The negative of a weighted homogeneous polynomial is weighted homogeneous of the same
weight. -/
theorem isWH_neg (h : IsWeightedHomogeneous w φ m) : IsWeightedHomogeneous w (-φ) m := by
  intro e he
  rw [MvPolynomial.coeff_neg, neg_ne_zero] at he
  exact h he

/-- The difference of two weighted homogeneous polynomials of weight `m` is weighted
homogeneous of weight `m`. -/
theorem isWH_sub (hφ : IsWeightedHomogeneous w φ m) (hψ : IsWeightedHomogeneous w ψ m) :
    IsWeightedHomogeneous w (φ - ψ) m := by
  rw [sub_eq_add_neg]
  exact hφ.add (isWH_neg hψ)

end IsWH

/-! ## Polynomials of a total weight -/

section PolyWt

variable {w : σ → M} {γ W W' : M} {P Q : Polynomial (MvPolynomial σ ℂ)}

/-- The zero polynomial is homogeneous of every total weight. -/
theorem polyWt_zero (W : M) : PolyWt w γ 0 W := fun j => by
  rw [Polynomial.coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _

/-- A constant `c` of weight `W` is a polynomial of total weight `W`. -/
theorem polyWt_C {c : MvPolynomial σ ℂ} (hc : IsWeightedHomogeneous w c W) :
    PolyWt w γ (Polynomial.C c) W := fun j => by
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    rwa [zero_smul, sub_zero]
  · exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _

/-- The variable `y` is of total weight `γ`. -/
theorem polyWt_X : PolyWt w γ (Polynomial.X : Polynomial (MvPolynomial σ ℂ)) γ := fun j => by
  rw [Polynomial.coeff_X]
  split_ifs with h
  · subst h
    rw [one_smul, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one ℂ w
  · exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _

/-- The polynomial `1` is of total weight `0`. -/
theorem polyWt_one : PolyWt w γ (1 : Polynomial (MvPolynomial σ ℂ)) 0 := by
  have h := polyWt_C (γ := γ) (MvPolynomial.isWeightedHomogeneous_one ℂ w)
  rwa [map_one] at h

namespace PolyWt

/-- A polynomial of total weight `W` is of total weight `W'` when `W = W'`. -/
theorem congr_wt (hP : PolyWt w γ P W) (h : W = W') : PolyWt w γ P W' :=
  h ▸ hP

/-- The sum of two polynomials of total weight `W` is of total weight `W`. -/
theorem add (hP : PolyWt w γ P W) (hQ : PolyWt w γ Q W) : PolyWt w γ (P + Q) W := fun j => by
  rw [Polynomial.coeff_add]
  exact (hP j).add (hQ j)

/-- The negative of a polynomial of total weight `W` is of total weight `W`. -/
theorem neg (hP : PolyWt w γ P W) : PolyWt w γ (-P) W := fun j => by
  rw [Polynomial.coeff_neg]
  exact isWH_neg (hP j)

/-- The difference of two polynomials of total weight `W` is of total weight `W`. -/
theorem sub (hP : PolyWt w γ P W) (hQ : PolyWt w γ Q W) : PolyWt w γ (P - Q) W := fun j => by
  rw [Polynomial.coeff_sub]
  exact isWH_sub (hP j) (hQ j)

/-- The product of an integer unit and a polynomial of total weight `W` is of total weight
`W`. -/
theorem units_smul (u : ℤˣ) (hP : PolyWt w γ P W) : PolyWt w γ (u • P) W := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hP.neg

/-- The product of polynomials of total weights `W` and `W'` is of total weight `W + W'`. -/
theorem mul (hP : PolyWt w γ P W) (hQ : PolyWt w γ Q W') : PolyWt w γ (P * Q) (W + W') :=
  fun n => by
    rw [Polynomial.coeff_mul]
    refine IsWeightedHomogeneous.sum _ _ _ fun x hx => isWH_congr ((hP x.1).mul (hQ x.2)) ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, add_smul]
    abel

/-- The `n`-th power of a polynomial of total weight `W` is of total weight `n W`. -/
theorem pow (hP : PolyWt w γ P W) (n : ℕ) : PolyWt w γ (P ^ n) (n • W) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact polyWt_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hP

/-- A finite sum of polynomials of total weight `W` is of total weight `W`. -/
theorem sum {κ : Type*} (s : Finset κ) {P : κ → Polynomial (MvPolynomial σ ℂ)}
    (h : ∀ k ∈ s, PolyWt w γ (P k) W) : PolyWt w γ (∑ k ∈ s, P k) W := fun j => by
  rw [Polynomial.finsetSum_coeff]
  exact IsWeightedHomogeneous.sum _ _ _ fun k hk => h k hk j

/-- A finite product of polynomials of total weights `W k` is of total weight `Σ_k W k`. -/
theorem prod {κ : Type*} (s : Finset κ) {P : κ → Polynomial (MvPolynomial σ ℂ)} {W : κ → M}
    (h : ∀ k ∈ s, PolyWt w γ (P k) (W k)) : PolyWt w γ (∏ k ∈ s, P k) (∑ k ∈ s, W k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact polyWt_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- If `P` is of total weight `W` and `Q` of total weight `γ`, then `P(Q)` is of total
weight `W`. -/
theorem comp (hP : PolyWt w γ P W) (hQ : PolyWt w γ Q γ) : PolyWt w γ (P.comp Q) W := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum]
  exact PolyWt.sum _ fun n _ => ((polyWt_C (hP n)).mul (hQ.pow n)).congr_wt (sub_add_cancel _ _)

/-- If `P` is of total weight `W`, then `P.divX = (P - P(0))/y` is of total weight `W - γ`. -/
theorem divX (hP : PolyWt w γ P W) : PolyWt w γ P.divX (W - γ) := fun n => by
  rw [Polynomial.coeff_divX]
  refine isWH_congr (hP (n + 1)) ?_
  rw [succ_nsmul]
  abel

/-- The value of a polynomial of total weight `W` at an element of weight `γ` is weighted
homogeneous of weight `W`. -/
theorem eval (hP : PolyWt w γ P W) {x : MvPolynomial σ ℂ} (hx : IsWeightedHomogeneous w x γ) :
    IsWeightedHomogeneous w (P.eval x) W := by
  rw [Polynomial.eval_eq_sum_range]
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    isWH_congr ((hP i).mul (hx.pow i)) (sub_add_cancel _ _)

end PolyWt

/-- The polynomial `Σ_{i < n} c_i y^i` is of total weight `W` if each `c_i` is weighted
homogeneous of weight `W - i γ`. -/
theorem polyWt_sum_C_mul_X_pow {n : ℕ} {c : Fin n → MvPolynomial σ ℂ}
    (hc : ∀ i : Fin n, IsWeightedHomogeneous w (c i) (W - (i : ℕ) • γ)) :
    PolyWt w γ (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) W :=
  PolyWt.sum _ fun i _ => ((polyWt_C (hc i)).mul (polyWt_X.pow _)).congr_wt (sub_add_cancel _ _)

end PolyWt

/-! ## Matrices of a degree -/

section MatDeg

variable {ι : Type*} {w : σ → M} {d : ι → M} {γ γ' W : M}
  {A B : Matrix ι ι (MvPolynomial σ ℂ)}

/-- The zero matrix is of every degree. -/
theorem matDeg_zero (γ : M) : MatDeg w d γ (0 : Matrix ι ι (MvPolynomial σ ℂ)) := fun i j => by
  rw [Matrix.zero_apply]
  exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _

/-- The identity matrix is of degree `0`. -/
theorem matDeg_one [DecidableEq ι] : MatDeg w d 0 (1 : Matrix ι ι (MvPolynomial σ ℂ)) :=
  fun i j => by
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      exact isWH_congr (MvPolynomial.isWeightedHomogeneous_one ℂ w) (by abel)
    · exact MvPolynomial.isWeightedHomogeneous_zero ℂ w _

namespace MatDeg

/-- A matrix of degree `γ` is of degree `γ'` when `γ = γ'`. -/
theorem congr_deg (hA : MatDeg w d γ A) (h : γ = γ') : MatDeg w d γ' A :=
  h ▸ hA

/-- The sum of two matrices of degree `γ` is of degree `γ`. -/
theorem add (hA : MatDeg w d γ A) (hB : MatDeg w d γ B) : MatDeg w d γ (A + B) := fun i j => by
  rw [Matrix.add_apply]
  exact (hA i j).add (hB i j)

/-- The negative of a matrix of degree `γ` is of degree `γ`. -/
theorem neg (hA : MatDeg w d γ A) : MatDeg w d γ (-A) := fun i j => by
  rw [Matrix.neg_apply]
  exact isWH_neg (hA i j)

/-- The difference of two matrices of degree `γ` is of degree `γ`. -/
theorem sub (hA : MatDeg w d γ A) (hB : MatDeg w d γ B) : MatDeg w d γ (A - B) := fun i j => by
  rw [Matrix.sub_apply]
  exact isWH_sub (hA i j) (hB i j)

/-- A finite sum of matrices of degree `γ` is of degree `γ`. -/
theorem sum {κ : Type*} (s : Finset κ) {A : κ → Matrix ι ι (MvPolynomial σ ℂ)}
    (h : ∀ k ∈ s, MatDeg w d γ (A k)) : MatDeg w d γ (∑ k ∈ s, A k) := fun i j => by
  rw [Matrix.sum_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun k hk => h k hk i j

/-- The product of matrices of degrees `γ` and `γ'` is of degree `γ + γ'`. -/
theorem mul [Fintype ι] (hA : MatDeg w d γ A) (hB : MatDeg w d γ' B) :
    MatDeg w d (γ + γ') (A * B) := fun i k => by
  rw [Matrix.mul_apply]
  exact IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    isWH_congr ((hA i j).mul (hB j k)) (by abel)

/-- The product of a weighted homogeneous polynomial `c` of weight `W` and a matrix of degree
`γ` is of degree `W + γ`. -/
theorem smul {c : MvPolynomial σ ℂ} (hc : IsWeightedHomogeneous w c W) (hA : MatDeg w d γ A) :
    MatDeg w d (W + γ) (c • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]
  exact isWH_congr (hc.mul (hA i j)) (by abel)

/-- The `n`-th power of a matrix of degree `γ` is of degree `n γ`. -/
theorem pow [Fintype ι] [DecidableEq ι] (hA : MatDeg w d γ A) (n : ℕ) :
    MatDeg w d (n • γ) (A ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    exact matDeg_one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact ih.mul hA

/-- If `A` is of degree `γ` and `P` of total weight `W`, then `P(A)` is of degree `W`. -/
theorem aeval [Fintype ι] [DecidableEq ι] {P : Polynomial (MvPolynomial σ ℂ)}
    (hA : MatDeg w d γ A) (hP : PolyWt w γ P W) : MatDeg w d W (Polynomial.aeval A P) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact MatDeg.sum _ fun i _ => ((hA.pow i).smul (hP i)).congr_deg (sub_add_cancel _ _)

/-- The trace of a matrix of degree `γ` is weighted homogeneous of weight `γ`. -/
theorem trace [Fintype ι] (hA : MatDeg w d γ A) : IsWeightedHomogeneous w A.trace γ := by
  unfold Matrix.trace
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ => isWH_congr (hA i i) (by abel)

end MatDeg

/-- The determinant of a square matrix `B` with entries in `ℂ[σ][y]` whose entry `(i, j)` is of
total weight `γ + d j - d i` is of total weight `n γ`, where `n` is the number of indices. -/
theorem polyWt_det_of_entries [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι (Polynomial (MvPolynomial σ ℂ))}
    (hB : ∀ i j, PolyWt w γ (B i j) (γ + d j - d i)) :
    PolyWt w γ B.det (Fintype.card ι • γ) := by
  rw [Matrix.det_apply]
  refine PolyWt.sum _ fun τ _ => PolyWt.units_smul _ ?_
  refine (PolyWt.prod Finset.univ fun i _ => hB (τ i) i).congr_wt ?_
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Equiv.sum_comp τ d, Finset.sum_const,
    Finset.card_univ]
  abel

/- Proof (source).
Step 21 of `hook_model_algebraic.tex`, proof for $\Xi$: ``with $w$ of weight $\et$, every term
of the expansion of $\det(w-B)$ over the permutations $\sigma$ of $S$ has the weight
$s\et+\sum_k(d(\sigma k)-d(k))=s\et$, so $\chi_j$ has the weight $(s-j)\et$.''
In the present notation: let $A$ be a matrix on the index set $\iota$ with $n$ elements, of
degree $\gamma$, so that $A_{ij}$ is homogeneous of weight $\gamma+d(j)-d(i)$, and give the
variable $y$ the weight $\gamma$. The entry $(i,j)$ of $y-A$ is $y-A_{ii}$ for $i=j$ and
$-A_{ij}$ for $i\neq j$, of total weight $\gamma+d(j)-d(i)$ in both cases. Then
\[
  \det(y-A)=\sum_{\tau}\operatorname{sign}(\tau)\prod_{i}(y-A)_{\tau(i),i},
\]
and the term of $\tau$ is of total weight
$\sum_i\bigl(\gamma+d(i)-d(\tau(i))\bigr)=n\gamma$, since $\tau$ is a permutation of $\iota$.
Hence the coefficient of $y^j$ in $\det(y-A)$ is homogeneous of weight $n\gamma-j\gamma$.
-/
/-- The characteristic polynomial `det(y - A)` of a matrix `A` of degree `γ` on `n` indices is
of total weight `n γ` when `y` has the weight `γ`: its coefficient of `y^j` is weighted
homogeneous of weight `n γ - j γ`. -/
theorem polyWt_charpoly [Fintype ι] [DecidableEq ι] (hA : MatDeg w d γ A) :
    PolyWt w γ A.charpoly (Fintype.card ι • γ) := by
  unfold Matrix.charpoly
  refine polyWt_det_of_entries (d := d) fun i j => ?_
  by_cases h : i = j
  · subst h
    rw [Matrix.charmatrix_apply_eq]
    exact (polyWt_X.sub (polyWt_C (isWH_congr (hA i i) (by abel)))).congr_wt (by abel)
  · rw [Matrix.charmatrix_apply_ne _ _ _ h]
    exact (polyWt_C (hA i j)).neg

/-- The determinant of a matrix of degree `γ` on `n` indices is weighted homogeneous of
weight `n γ`. -/
theorem MatDeg.det [Fintype ι] [DecidableEq ι] (hA : MatDeg w d γ A) :
    IsWeightedHomogeneous w A.det (Fintype.card ι • γ) := by
  rw [Matrix.det_eq_sign_charpoly_coeff]
  have h1 : IsWeightedHomogeneous w ((-1 : MvPolynomial σ ℂ) ^ Fintype.card ι)
      (Fintype.card ι • (0 : M)) :=
    (isWH_neg (MvPolynomial.isWeightedHomogeneous_one ℂ w)).pow _
  exact isWH_congr (h1.mul (polyWt_charpoly hA 0)) (by simp)

end MatDeg

end

end Hook

end KTT

end UnionCorr
