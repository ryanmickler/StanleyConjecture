import StanleyConj.KTTHookModelAlg

/-!
# `KTT.HookModel`: the tuple of a chart point and the chart point of a tuple

Defines the tuple `κ(z)` of a point `z` of the chart of `ν = (2, 1^k)`, and proves that `κ` is a
left inverse of the map `ζ` from tuples to chart points and that every commuting chart point is
`ζ(κ(z))`. These are Lemmas 2.2 to 2.4 of `hook_model_algebraic.tex` (called the note below).

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, ours, unpublished and not
refereed), Section 2: Lemma 2.2 (`lem:zeta`), Step 4 (the map `κ`), Lemma 2.3 (`lem:kappazeta`,
the identity `κ ∘ ζ = id`), Lemma 2.4 (`lem:Unu`, the inverse on `U_ν`).

The two matrices `Zx`, `Zy` of a point of the chart of `ν = (2, 1^k)` are indexed by `Fin (k + 2)`
as in `KTTHookModelDefs`: the column of index `i < k` of `Zy` is `e_{i+1}` and the column of index
`0` of `Zx` is `e_x` (`IsChartShape`); the other entries are the coordinates of the chart.

* `kap Zx Zy`: the tuple `κ(z) = (e, p, a, b, t, ψ)` of the note's Step 4, defined by polynomials
  in the entries over any commutative ring; `kap_map`: it commutes with ring homomorphisms.
* `kap_model` (`eq:kz`): `κ(ζ(u)) = u`, where `ζ(u)` is the chart point with the matrices
  `Xmod u`, `Ymod u` (`isChartShape_model`).
* `kap_chart` (Lemma 2.4): for commuting `Zx`, `Zy` of chart shape, `δ(κ(z)) = 0`,
  `Zy = Ymod (κ z)` and `Zx = Xmod (κ z)`.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {R : Type*} [CommRing R] {k : ℕ}

/-! ## Vectors and matrices -/

/-- For `i ≤ k`, the vector `toV y^i 0` is the standard basis vector `e_i`. -/
theorem toV_X_pow_zero {i : ℕ} (hi : i < k + 1) :
    toV (k := k) (X ^ i : R[X]) 0 = Pi.single (⟨i, by omega⟩ : Fin (k + 2)) 1 := by
  ext r
  simp only [toV_apply, Pi.single_apply, Fin.ext_iff, Fin.val_mk, coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem toV_zero_one : toV (k := k) (0 : R[X]) 1 = Pi.single (Fin.last (k + 1)) 1 := by
  ext r
  have := r.isLt
  simp only [toV_apply, Pi.single_apply, Fin.ext_iff, Fin.val_last, coeff_zero]
  split_ifs <;> first | rfl | omega

theorem toV_decomp (φ : R[X]) (c : R) : toV (k := k) φ c = toV φ 0 + c • toV 0 1 := by
  rw [← toV_smul, smul_zero, mul_one, ← toV_add, add_zero, zero_add]

/-- For `i ≤ k`, the entry `r` of `M (toV y^i 0)` is the entry of `M` in row `r` and column `i`. -/
theorem mulVec_toV_X_pow (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) {i : ℕ} (hi : i < k + 1)
    (r : Fin (k + 2)) : M.mulVec (toV (X ^ i) 0) r = M r ⟨i, by omega⟩ := by
  simp only [toV_X_pow_zero hi, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The entry `r` of `M e_x`, with `e_x = toV 0 1`, is the entry of `M` in row `r` and column
`k + 1`. -/
theorem mulVec_toV_zero_one (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) (r : Fin (k + 2)) :
    M.mulVec (toV 0 1) r = M r (Fin.last (k + 1)) := by
  simp only [toV_zero_one, Matrix.mulVec_single_one, Matrix.col_apply]

theorem mulVec_finset_sum {m : Type*} [Fintype m] {ι : Type*} (M : Matrix m m R) (s : Finset ι)
    (v : ι → m → R) : M.mulVec (∑ i ∈ s, v i) = ∑ i ∈ s, M.mulVec (v i) :=
  map_sum M.mulVecLin v s

/-- A finite sum of matrices applied to a vector is the sum of the matrices applied to it:
`(Σ_i M_i) v = Σ_i M_i v`. -/
theorem finset_sum_mulVec {m : Type*} [Fintype m] {ι : Type*} (s : Finset ι)
    (M : ι → Matrix m m R) (v : m → R) : (∑ i ∈ s, M i).mulVec v = ∑ i ∈ s, (M i).mulVec v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-- For `DegLe k φ`, `M (toV φ 0) = Σ_i φ_i M (toV y^i 0)`. -/
theorem mulVec_toV_sum (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) {φ : R[X]} (hφ : DegLe k φ) :
    M.mulVec (toV φ 0) = ∑ i : Fin (k + 1), φ.coeff i • M.mulVec (toV (X ^ (i : ℕ)) 0) := by
  have h : toV (k := k) φ 0 = ∑ i : Fin (k + 1), φ.coeff i • toV (X ^ (i : ℕ)) 0 := by
    have h1 : ∀ i : Fin (k + 1), φ.coeff i • toV (k := k) (X ^ (i : ℕ)) 0 =
        toV (φ.coeff i • X ^ (i : ℕ)) (φ.coeff i * 0) := fun i => (toV_smul _ _ _).symm
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← toV_sum]
    simp only [mul_zero, Finset.sum_const_zero]
    exact congrArg₂ toV (sum_eq_of_degLe hφ) rfl
  rw [h, mulVec_finset_sum]
  simp only [Matrix.mulVec_smul]

/-- `p(P A Q) = P p(A) Q` for `P Q = 1` and `Q P = 1`. -/
theorem aeval_conj {m : Type*} [Fintype m] [DecidableEq m] (P A Q : Matrix m m R)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (f : R[X]) : aeval (P * A * Q) f = P * aeval A f * Q := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial]
    have hpow : (P * A * Q) ^ n = P * A ^ n * Q := by
      induction n with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hPQ]
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
    rw [hpow, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

/-- For a square matrix `A` and a polynomial `f`, `f(A)` commutes with `A`. -/
theorem commute_aeval_self {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m R) (f : R[X]) :
    Commute (aeval A f) A := by
  have h : aeval A (f * X) = aeval A (X * f) := by rw [mul_comm]
  show aeval A f * A = A * aeval A f
  simpa only [map_mul, aeval_X] using h

/-- For a ring homomorphism `g`, applying `g` to the entries of `f(A)` gives `g(f)(g(A))`, the
polynomial with `g` applied to the coefficients evaluated at the matrix with `g` applied to the
entries. -/
theorem aeval_map_matrix {S : Type*} [CommRing S] (g : R →+* S) {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m R) (f : R[X]) : (aeval A f).map g = aeval (A.map g) (f.map g) := by
  have h1 : g.mapMatrix.comp (algebraMap R (Matrix m m R)) =
      (algebraMap S (Matrix m m S)).comp g := by
    refine RingHom.ext fun r => ?_
    ext i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  have h2 := hom_eval₂ f (algebraMap R (Matrix m m R)) g.mapMatrix A
  rw [h1, ← eval₂_map] at h2
  exact h2

/-! ## Chart shape -/

/-- The matrices `Zx`, `Zy` have the shape of the chart of `(2, 1^k)`: the column of index `i < k`
of `Zy` is `e_{i+1}` and the column of index `0` of `Zx` is `e_x`. -/
structure IsChartShape (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : Prop where
  y : ∀ (r : Fin (k + 2)) (i : ℕ) (hi : i < k),
    Zy r ⟨i, by omega⟩ = if (r : ℕ) = i + 1 then 1 else 0
  x : ∀ r : Fin (k + 2), Zx r 0 = if (r : ℕ) = k + 1 then 1 else 0

theorem IsChartShape.mulVec_y {Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R}
    (h : IsChartShape Zx Zy) {i : ℕ} (hi : i < k) :
    Zy.mulVec (toV (X ^ i) 0) = toV (X ^ (i + 1)) 0 := by
  ext r
  rw [mulVec_toV_X_pow Zy (by omega), h.y r i hi, toV_apply, coeff_X_pow]
  have := r.isLt
  split_ifs <;> first | rfl | omega

/-- For matrices of chart shape, `Zx e_0 = e_x`, with `e_0 = toV 1 0` and `e_x = toV 0 1`. -/
theorem IsChartShape.mulVec_x {Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R}
    (h : IsChartShape Zx Zy) : Zx.mulVec (toV 1 0) = toV 0 1 := by
  ext r
  have h1 : (1 : R[X]) = X ^ 0 := (pow_zero _).symm
  have h0 : (⟨0, by omega⟩ : Fin (k + 2)) = 0 := rfl
  rw [h1, mulVec_toV_X_pow Zx (by omega), h0, h.x r, toV_apply, coeff_zero]
  have := r.isLt
  split_ifs <;> first | rfl | omega

theorem mulVec_pow_of_shift {Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R}
    (h : ∀ i : ℕ, i < k → Zy.mulVec (toV (X ^ i) 0) = toV (X ^ (i + 1)) 0) {i : ℕ} (hi : i ≤ k) :
    (Zy ^ i).mulVec (toV 1 0) = toV (X ^ i) 0 := by
  induction i with
  | zero => rw [pow_zero, Matrix.one_mulVec, pow_zero]
  | succ i ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), h i (by omega)]

/-- If `Zy e_i = e_{i+1}` for every `i < k`, then `p(Zy) e_0 = toV p 0`, the vector of the
coefficients of `p = pP u`. -/
theorem aeval_pP_of_shift {Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R}
    (h : ∀ i : ℕ, i < k → Zy.mulVec (toV (X ^ i) 0) = toV (X ^ (i + 1)) 0) (u : PVar k → R) :
    (aeval Zy (pP u)).mulVec (toV 1 0) = toV (pP u) 0 := by
  rw [pP, map_sum, finset_sum_mulVec]
  have h0 : (0 : R) = ∑ j : Fin k, u (.p j) * 0 := by simp
  conv_rhs => rw [h0]
  rw [toV_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mulVec, mulVec_pow_of_shift h (by have := j.isLt; omega),
    ← smul_eq_C_mul, toV_smul]

/-! ## The model matrices `Ymod`, `Xmod` -/

theorem coeff_add_smul_pP (u : PVar k → R) (φ : R[X]) (c : R) :
    (φ + c • pP u).coeff k = φ.coeff k := by
  rw [coeff_add, coeff_smul, coeff_pP_of_le u le_rfl, smul_zero, add_zero]

theorem degLe_X_sub_mul_pP (u : PVar k → R) (e : R) : DegLe k ((X - C e) * pP u) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_pP_of_le u (by omega),
    coeff_pP_of_le u (by omega), mul_zero, sub_zero]

theorem Ymod_mulVec (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Ymod u).mulVec (toV φ c) =
      toV (X * φ - φ.coeff k • (ψP u + u .b • pP u) +
          c • (C (u .a * u .b) + (X - C (u .e)) * pP u))
        (u .b * φ.coeff k + c * u .e) := by
  have h1 : DegLe k (φ + c • pP u) := hφ.add ((degLe_pP u).smul c)
  have h2 := degLe_fY u h1
  rw [Ymod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Um_mulVec u hφ, Ym_mulVec u h1,
    Uinv_mulVec u (h2.add ((degLe_C _).smul c)), coeff_add_smul_pP]
  refine congrArg₂ toV ?_ rfl
  simp only [smul_eq_C_mul, C_mul, C_add]
  ring

/-- A matrix whose columns are those of `mkM F G F₀ G₀` is `mkM F G F₀ G₀`. -/
theorem eq_mkM_of_cols (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) (F : R[X] →ₗ[R] R[X])
    (G : R[X] →ₗ[R] R) (F₀ : R[X]) (G₀ : R)
    (hcol : ∀ i : ℕ, i < k + 1 → M.mulVec (toV (X ^ i) 0) = toV (F (X ^ i)) (G (X ^ i)))
    (hlast : M.mulVec (toV 0 1) = toV F₀ G₀) : M = mkM F G F₀ G₀ := by
  ext r j
  rw [mkM_apply]
  split_ifs with hj
  · have := congrFun (hcol j hj) r
    rw [mulVec_toV_X_pow M hj] at this
    exact this
  · have hjl : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    have := congrFun hlast r
    rw [mulVec_toV_zero_one] at this
    rw [hjl]
    exact this

theorem degLe_X_mul_sub {q φ : R[X]} (hq : DegLe (k + 1) q) (hq1 : q.coeff (k + 1) = 1)
    (hφ : DegLe k φ) : DegLe k (X * φ - φ.coeff k • q) := by
  intro n hn
  rw [coeff_sub, coeff_smul, smul_eq_mul]
  rcases Nat.lt_or_ge (k + 1) n with h2 | h2
  · rw [hφ.X_mul n h2, hq n h2, mul_zero, sub_zero]
  · obtain rfl : n = k + 1 := by omega
    rw [coeff_X_mul, hq1, mul_one, sub_self]

theorem coeff_dd_X_pow_of_le (e : R) {j n : ℕ} (hn : j ≤ n) : (dd e (X ^ j)).coeff n = 0 := by
  rcases j with _ | j
  · rw [pow_zero, dd_one, coeff_zero]
  · exact (degLe_X_pow (k := j + 1) le_rfl).dd_pred e n (by omega)

theorem degLe_one : DegLe k (1 : R[X]) := by
  rw [← C_1]
  exact degLe_C 1

/-- If `φ` has degree at most `k`, then so does `-φ`. -/
theorem DegLe.neg {φ : R[X]} (h : DegLe k φ) : DegLe k (-φ) :=
  fun n hn => by rw [coeff_neg, h n hn, neg_zero]

theorem dd_sum (e : R) {ι : Type*} (s : Finset ι) (φ : ι → R[X]) :
    dd e (∑ i ∈ s, φ i) = ∑ i ∈ s, dd e (φ i) := map_sum (ddL e) φ s

/-! ## The tuple of a chart point (Step 4) -/

/-- The entry `e = z^y_{c_x, c_x}`. -/
def kE (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : R := Zy (Fin.last (k + 1)) (Fin.last (k + 1))

/-- The polynomial `r(y) = Σ_{i ≤ k} z^y_{c_i, c_x} y^i`. -/
def kR (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : R[X] := ofV fun r => Zy r (Fin.last (k + 1))

/-- `p = r^1`. -/
def kp (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : R[X] := dd (kE Zy) (kR Zy)

/-- The entry `b = z^y_{c_x, c_k}`. -/
def kB (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : R := Zy (Fin.last (k + 1)) (Fin.last k).castSucc

/-- `Q = Zx - p(Zy)`, with `p = kp Zy`. -/
def kQ (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  Zx - aeval Zy (kp Zy)

/-- `Q² e_0`. -/
def kQ2 (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : Fin (k + 2) → R :=
  (kQ Zx Zy * kQ Zx Zy).mulVec (toV 1 0)

/-- **The map `κ`** (note, Step 4): `e = z^y_{c_x,c_x}`, `p = r^1`, `b = z^y_{c_x,c_k}`,
`ψ_i = -z^y_{c_i,c_k} - b p_i`, and `t`, `a` the components `e_x`, `e_k` of `Q² e_0`. -/
def kap (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : PVar k → R
  | .e => kE Zy
  | .p j => (kp Zy).coeff j
  | .a => kQ2 Zx Zy (Fin.last k).castSucc
  | .b => kB Zy
  | .t => kQ2 Zx Zy (Fin.last (k + 1))
  | .ψ i => -Zy i.castSucc (Fin.last k).castSucc - kB Zy * (kp Zy).coeff i

theorem coeff_kp_of_le (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) {n : ℕ} (hn : k ≤ n) :
    (kp Zy).coeff n = 0 := by
  by_cases h0 : kp Zy = 0
  · rw [h0, coeff_zero]
  · have h1 := natDegree_dd h0
    have h2 := (degLe_iff _).1 (degLe_ofV (fun r => Zy r (Fin.last (k + 1))))
    exact coeff_eq_zero_of_natDegree_lt (by unfold kp kR at *; omega)

theorem pP_kap (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) : pP (kap Zx Zy) = kp Zy := by
  ext n
  by_cases hn : n < k
  · rw [coeff_pP_lt _ hn]
    rfl
  · rw [coeff_pP_of_le _ (by omega), coeff_kp_of_le Zy (by omega)]

theorem kR_map {S : Type*} [CommRing S] (f : R →+* S) (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    (kR Zy).map f = kR (Zy.map f) := by
  simp [kR, ofV, Polynomial.map_sum]

theorem kp_map {S : Type*} [CommRing S] (f : R →+* S) (Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    (kp Zy).map f = kp (Zy.map f) := by
  rw [kp, dd_map, kR_map]
  rfl

theorem kQ_map {S : Type*} [CommRing S] (f : R →+* S) (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    (kQ Zx Zy).map f = kQ (Zx.map f) (Zy.map f) := by
  rw [kQ, kQ, Matrix.map_sub _ (map_sub f), aeval_map_matrix, kp_map]

/-- For a ring homomorphism `f`, applying `f` to the tuple `κ(Zx, Zy)` gives the tuple
`κ(f(Zx), f(Zy))` of the matrices with `f` applied to the entries. -/
theorem kap_map {S : Type*} [CommRing S] (f : R →+* S)
    (Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    f ∘ kap Zx Zy = kap (Zx.map f) (Zy.map f) := by
  have hQ2 : ∀ r, f (kQ2 Zx Zy r) = kQ2 (Zx.map f) (Zy.map f) r := fun r => by
    rw [kQ2, kQ2, ← kQ_map, ← Matrix.map_mul, RingHom.map_mulVec]
    congr 2
    funext j
    rw [Function.comp_apply, toV_map, Polynomial.map_one, map_zero]
  have hp : ∀ n, f ((kp Zy).coeff n) = (kp (Zy.map f)).coeff n := fun n => by
    rw [← kp_map, coeff_map]
  funext v
  rcases v with _ | j | _ | _ | _ | i
  · rfl
  · exact hp j
  · exact hQ2 _
  · rfl
  · exact hQ2 _
  · simp only [Function.comp_apply, kap, map_sub, map_neg, map_mul, hp]
    rfl

/-! ## `κ ∘ ζ = id` (Lemma 2.3, `eq:kz`) -/

/-- The last column (index `k + 1`) of `Ymod u = 𝖴⁻¹ 𝖸 𝖴` is `toV (a b + (y - e) p) e`. -/
theorem Ymod_apply_last (u : PVar k → R) (r : Fin (k + 2)) :
    Ymod u r (Fin.last (k + 1)) =
      toV (C (u .a * u .b) + (X - C (u .e)) * pP u) (u .e) r := by
  rw [← mulVec_toV_zero_one (Ymod u) r, Ymod_mulVec u degLe_zero]
  simp

/-- The column of index `k` of `Ymod u = 𝖴⁻¹ 𝖸 𝖴` is `toV (y^{k+1} - ψ - b p) b`. -/
theorem Ymod_apply_k (u : PVar k → R) (r : Fin (k + 2)) :
    Ymod u r (Fin.last k).castSucc = toV (X ^ (k + 1) - (ψP u + u .b • pP u)) (u .b) r := by
  have h := mulVec_toV_X_pow (Ymod u) (i := k) (by omega) r
  have hk : (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc := rfl
  rw [hk] at h
  rw [← h, Ymod_mulVec u (degLe_X_pow le_rfl)]
  simp [← pow_succ']

theorem kR_Ymod (u : PVar k → R) : kR (Ymod u) = C (u .a * u .b) + (X - C (u .e)) * pP u := by
  have h : (fun r => Ymod u r (Fin.last (k + 1))) =
      toV (C (u .a * u .b) + (X - C (u .e)) * pP u) (u .e) := funext (Ymod_apply_last u)
  rw [kR, h, ofV_toV ((degLe_C _).add (degLe_X_sub_mul_pP u _))]

theorem kE_Ymod (u : PVar k → R) : kE (Ymod u) = u .e := by
  rw [kE, Ymod_apply_last, toV_last]

theorem kp_Ymod (u : PVar k → R) : kp (Ymod u) = pP u := by
  rw [kp, kR_Ymod, kE_Ymod, dd_add, dd_C, dd_X_sub_mul, zero_add]

theorem kB_Ymod (u : PVar k → R) : kB (Ymod u) = u .b := by
  rw [kB, Ymod_apply_k, toV_last]

theorem kQ_model (u : PVar k → R) : kQ (Xmod u) (Ymod u) = Uinv u * Qm u * Um u := by
  rw [kQ, kp_Ymod, Ymod, aeval_conj _ _ _ (Uinv_mul_Um u) (Um_mul_Uinv u), Xmod,
    Matrix.mul_add, Matrix.add_mul, add_sub_cancel_right]

theorem kQ2_model (u : PVar k → R) :
    kQ2 (Xmod u) (Ymod u) = toV (C (u .a) * dd (u .e) (ψP u) - u .t • pP u) (u .t) := by
  have hd : DegLe k (C (u .a) * dd (u .e) (ψP u)) := ((degLe_ψP u).dd_pred _).C_mul _
  have h1 : (Um u).mulVec (toV 1 0) = toV 1 0 := by
    rw [Um_mulVec u degLe_one]
    simp
  have h2 : (Qm u).mulVec (toV 1 0) = toV 0 1 := by
    rw [Qm_mulVec u degLe_one]
    simp [dd_one]
  have h3 : (Uinv u).mulVec (toV 0 1) = toV (-pP u) 1 := by
    rw [Uinv_mulVec u degLe_zero]
    simp
  have h4 : (Um u).mulVec (toV (-pP u) 1) = toV 0 1 := by
    rw [Um_mulVec u (degLe_pP u).neg]
    simp
  have h5 : (Qm u).mulVec (toV 0 1) = toV (C (u .a) * dd (u .e) (ψP u)) (u .t) := by
    rw [Qm_mulVec u degLe_zero]
    have : dd (u .e) (0 : R[X]) = 0 := by
      have h := dd_C (u .e) (0 : R)
      rwa [C_0] at h
    simp [this]
  rw [kQ2, kQ_model]
  simp only [← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, h2, h3, h4, h5, Uinv_mulVec u hd]

/- Proof (source). `hook_model_algebraic.tex`, Step 5: "By the two columns of
Lemma~\ref{lem:zeta}: $z^y_{c_x,c_x}=e$; $r=ab+(y-e)p$, so $r^1=p$; $z^y_{c_x,c_{s-2}}=b$; and
$-z^y_{c_i,c_{s-2}}-b\,p_i$ is the coefficient of $y^i$ in $(\psi-y^{s-1}+b\,p)-b\,p$. So
$Q(\zeta(u))=\sU^{-1}\sQ\,\sU$ by \eqref{eq:zeta}, and since $\sU\be_0=\be_0$ and $\sQ\be_0=\be_x$,
$Q(\zeta(u))^2\be_0=\sU^{-1}\sQ\be_x=t\,(\be_x-[p])+a\,[\psi^1]$. Its component $\be_x$ is $t$, and
its component $\be_{s-2}$ is $a$, because $\psi^1$ is monic of degree $s-2$ and $\deg p\le s-3$."
The Lean proof is the same computation over an arbitrary commutative ring, with the chart point
$\zeta(u)$ given by its two matrices `Xmod u`, `Ymod u`. -/
/-- **(`eq:kz`)** `κ(ζ(u)) = u`, over any commutative ring. -/
theorem kap_model (u : PVar k → R) : kap (Xmod u) (Ymod u) = u := by
  funext v
  rcases v with _ | j | _ | _ | _ | i
  · exact kE_Ymod u
  · show (kp (Ymod u)).coeff j = _
    rw [kp_Ymod, coeff_pP_lt u j.isLt]
  · show kQ2 (Xmod u) (Ymod u) (Fin.last k).castSucc = _
    rw [kQ2_model, toV_castSucc, Fin.val_last, coeff_sub, coeff_C_mul, coeff_dd_ψP, coeff_smul,
      coeff_pP_of_le u le_rfl, smul_zero, sub_zero, mul_one]
  · exact kB_Ymod u
  · show kQ2 (Xmod u) (Ymod u) (Fin.last (k + 1)) = _
    rw [kQ2_model, toV_last]
  · show -Ymod u i.castSucc (Fin.last k).castSucc - kB (Ymod u) * (kp (Ymod u)).coeff i = _
    rw [Ymod_apply_k, toV_castSucc, kB_Ymod, kp_Ymod, coeff_sub, coeff_X_pow,
      if_neg (by have := i.isLt; omega), coeff_add, coeff_smul, smul_eq_mul,
      coeff_ψP_lt u i i.isLt]
    ring

theorem Ym_shift (u : PVar k → R) {i : ℕ} (hi : i < k) :
    (Ym u).mulVec (toV (X ^ i) 0) = toV (X ^ (i + 1)) 0 := by
  rw [Ym_mulVec u (degLe_X_pow (by omega)), coeff_X_pow, if_neg (by omega)]
  simp [← pow_succ']

/-- The matrices `Xmod u`, `Ymod u` have the shape of the chart: they are the matrices of a point
`ζ(u)` of the chart space (Lemma 2.2). -/
theorem isChartShape_model (u : PVar k → R) : IsChartShape (Xmod u) (Ymod u) := by
  constructor
  · intro r i hi
    rw [← mulVec_toV_X_pow (Ymod u) (i := i) (by omega) r, Ymod_mulVec u (degLe_X_pow (by omega)),
      coeff_X_pow, if_neg (by omega)]
    simp only [zero_smul, sub_zero, zero_mul, add_zero, mul_zero, ← pow_succ', toV_apply,
      coeff_X_pow]
    have := r.isLt
    split_ifs <;> first | rfl | omega
  · intro r
    have h0 : (0 : Fin (k + 2)) = ⟨0, by omega⟩ := rfl
    have h1 : (1 : R[X]) = X ^ 0 := (pow_zero _).symm
    have hv : (Xmod u).mulVec (toV 1 0) = toV 0 1 := by
      have e1 : (Um u).mulVec (toV 1 0) = toV 1 0 := by
        rw [Um_mulVec u degLe_one]
        simp
      have e2 : (Qm u).mulVec (toV 1 0) = toV 0 1 := by
        rw [Qm_mulVec u degLe_one]
        simp [dd_one]
      have e3 := aeval_pP_of_shift (fun i hi => Ym_shift u hi) u
      rw [Xmod, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, Matrix.add_mulVec, e2, e3,
        ← toV_add, zero_add, add_zero, Uinv_mulVec u (degLe_pP u), one_smul, sub_self]
    rw [h0, ← mulVec_toV_X_pow (Xmod u) (i := 0) (by omega) r, ← h1, hv, toV_apply, coeff_zero]
    have := r.isLt
    split_ifs <;> first | rfl | omega

/-! ## Lemma 2.4: the tuple of a point of `U_ν` -/

/- Proof (source). `hook_model_algebraic.tex`, Step 7 (proof of Lemma 2.4). Let
$Y_\nu=Z_y$, $Q=Z_x-p(Z_y)$, $\gamma=r(e)$, so that $r=(y-e)p+\gamma$. Conjugating by $\sU$
(the basis $f_i = \be_i$, $f_x = \be_x - [p]$ of the note), $\hat Y = \sU Z_y \sU^{-1}$ maps
$[\phi] + c\be_x$ to $[y\phi - \phi_k\psi + c\gamma] + (b\phi_k + ce)\be_x$ (items (1)–(3)), and
$\hat Q = \sU Q \sU^{-1}$ commutes with $\hat Y$ and maps $\be_0$ to $\be_x$. Hence
$\hat Q[\phi] = \hat Y^{\,\cdot}\hat Q\be_0$ gives $\hat Q[\phi]=\phi(e)\be_x+\gamma[\phi^1]$ (item
(4)); write $\hat Q\be_x=t\be_x+[\rho]$ with $\rho_k = a$ (item (5), from the definitions of $t$,
$a$). The commutation on $\be_x$ gives $\gamma = ab$ and $(y-e)\rho = a\psi - t\gamma$ (item (6));
on $\be_k$ it gives $\psi(e) - bt = 0$ (item (7)); so $(y-e)\rho = a(\psi - \psi(e))$ and
$\rho = a\psi^1$ (item (8)), after cancelling the monic polynomial $y - e$. Then $\hat Y = \sY(u)$,
$\hat Q = \sQ(u)$, and $Z_y = \sU^{-1}\sY\sU$, $Z_x = \sU^{-1}(\sQ+p(\sY))\sU$. The Lean proof
follows the note; it works over any commutative ring and does not use that the field is `ℂ`. -/
/-- **Lemma 2.4**: for commuting matrices of chart shape, `δ(κ(z)) = 0`, `Z_y = 𝖴⁻¹ 𝖸 𝖴` and
`Z_x = 𝖴⁻¹ (𝖰 + p(𝖸)) 𝖴` at `u = κ(z)`. -/
theorem kap_chart {Zx Zy : Matrix (Fin (k + 2)) (Fin (k + 2)) R} (h : IsChartShape Zx Zy)
    (hc : Zx * Zy = Zy * Zx) :
    dlt (kap Zx Zy) = 0 ∧ Zy = Ymod (kap Zx Zy) ∧ Zx = Xmod (kap Zx Zy) := by
  set u := kap Zx Zy with hu_def
  have hpu : pP u = kp Zy := pP_kap Zx Zy
  have hpk : (pP u).coeff k = 0 := coeff_pP_of_le u le_rfl
  set γ := (kR Zy).eval (u .e) with hγ
  have hR : kR Zy = (X - C (u .e)) * pP u + C γ := by
    rw [hpu]
    exact (dd_spec (kE Zy) (kR Zy)).symm
  -- the polynomial `ψ + b p`
  have hq : DegLe (k + 1) (ψP u + u .b • pP u) :=
    (degLe_ψP u).add (((degLe_pP u).mono (by omega)).smul _)
  have hq1 : (ψP u + u .b • pP u).coeff (k + 1) = 1 := by
    rw [coeff_add, coeff_ψP_top, coeff_smul, coeff_pP_of_le u (by omega), smul_zero, add_zero]
  -- (a) `Zy` on vectors
  have hZy : Zy = mkM (LinearMap.mulLeft R (X : R[X]) -
      (lcoeff R k).smulRight (ψP u + u .b • pP u)) (gY u) (kR Zy) (u .e) := by
    refine eq_mkM_of_cols Zy _ _ _ _ (fun i hi => ?_) ?_
    · simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smulRight_apply,
        lcoeff_apply, gY, LinearMap.smul_apply, smul_eq_mul]
      rcases Nat.lt_or_ge i k with hik | hik
      · rw [h.mulVec_y hik, coeff_X_pow, if_neg (by omega), zero_smul, sub_zero, mul_zero,
          ← pow_succ']
      · obtain rfl : i = k := by omega
        ext r
        rw [mulVec_toV_X_pow Zy hi, coeff_X_pow_self, one_smul, mul_one, toV_apply]
        have hk : (⟨i, by omega⟩ : Fin (i + 2)) = (Fin.last i).castSucc := rfl
        rw [hk]
        split_ifs with hr
        · have hr' : r = (⟨r, hr⟩ : Fin (i + 1)).castSucc := rfl
          rw [coeff_sub, ← pow_succ', coeff_X_pow, if_neg (by omega), zero_sub, coeff_add,
            coeff_smul, smul_eq_mul, coeff_ψP_lt u r hr, hpu]
          show _ = -((-Zy (⟨r, hr⟩ : Fin (i + 1)).castSucc (Fin.last i).castSucc -
            kB Zy * (kp Zy).coeff r) + kB Zy * (kp Zy).coeff r)
          rw [← hr']
          ring
        · have hr' : r = Fin.last (i + 1) := Fin.ext (by have := r.isLt; simp only [Fin.val_last]; omega)
          rw [hr']
          rfl
    · have h1 : Zy.mulVec (toV 0 1) = fun r => Zy r (Fin.last (k + 1)) :=
        funext (mulVec_toV_zero_one Zy)
      rw [h1, kR]
      exact (toV_ofV _).symm
  have hZyv : ∀ φ c, DegLe k φ → Zy.mulVec (toV φ c) =
      toV (X * φ - φ.coeff k • (ψP u + u .b • pP u) + c • kR Zy) (u .b * φ.coeff k + c * u .e) := by
    intro φ c hφ
    conv_lhs => rw [hZy]
    rw [mkM_mulVec _ _ _ _ hφ]
    rfl
  -- (b) `Ŷ = 𝖴 Z_y 𝖴⁻¹`
  set Yh := Um u * Zy * Uinv u with hYh_def
  have hYh : ∀ φ c, DegLe k φ → Yh.mulVec (toV φ c) =
      toV (X * φ - φ.coeff k • ψP u + c • C γ) (u .b * φ.coeff k + c * u .e) := by
    intro φ c hφ
    have h1 : DegLe k (φ - c • pP u) := hφ.sub ((degLe_pP u).smul c)
    have h2 : (φ - c • pP u).coeff k = φ.coeff k := by
      rw [coeff_sub, coeff_smul, hpk, smul_zero, sub_zero]
    have hkR : DegLe k (kR Zy) := degLe_ofV _
    have h3 := (degLe_X_mul_sub hq hq1 h1).add (hkR.smul c)
    rw [hYh_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Uinv_mulVec u hφ, hZyv _ _ h1,
      Um_mulVec u h3, h2]
    refine congrArg₂ toV ?_ rfl
    rw [hR]
    simp only [smul_eq_C_mul, C_add, C_mul]
    ring
  -- (c) `Q`
  set Q := kQ Zx Zy with hQ_def
  have hshift : ∀ i : ℕ, i < k → Zy.mulVec (toV (X ^ i) 0) = toV (X ^ (i + 1)) 0 :=
    fun i hi => h.mulVec_y hi
  have hQ0 : Q.mulVec (toV 1 0) = toV (-pP u) 1 := by
    rw [hQ_def, kQ, ← hpu, Matrix.sub_mulVec, h.mulVec_x, aeval_pP_of_shift hshift u, ← toV_sub,
      zero_sub, sub_zero]
  set Qh := Um u * Q * Uinv u with hQh_def
  have hQh0 : Qh.mulVec (toV 1 0) = toV 0 1 := by
    have e1 : (Uinv u).mulVec (toV 1 0) = toV 1 0 := by
      rw [Uinv_mulVec u degLe_one]
      simp
    rw [hQh_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, hQ0,
      Um_mulVec u (degLe_pP u).neg, one_smul, neg_add_cancel]
  -- (d) commuting
  have hQZ : Q * Zy = Zy * Q := by
    rw [hQ_def, kQ, Matrix.sub_mul, Matrix.mul_sub, hc, (commute_aeval_self Zy (kp Zy)).eq]
  have hUU := Uinv_mul_Um u
  have hcomm : Qh * Yh = Yh * Qh := by
    have e1 : Qh * Yh = Um u * (Q * Zy) * Uinv u := by
      rw [hQh_def, hYh_def]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Uinv u) (Um u), hUU, Matrix.one_mul]
    have e2 : Yh * Qh = Um u * (Zy * Q) * Uinv u := by
      rw [hQh_def, hYh_def]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Uinv u) (Um u), hUU, Matrix.one_mul]
    rw [e1, e2, hQZ]
  -- (e) powers of `Ŷ`
  have hpow0 : ∀ j, j ≤ k → (Yh ^ j).mulVec (toV 1 0) = toV (X ^ j) 0 := by
    refine fun j hj => mulVec_pow_of_shift (fun i hi => ?_) hj
    rw [hYh _ _ (degLe_X_pow (by omega)), coeff_X_pow, if_neg (by omega)]
    simp [← pow_succ']
  have hpow1 : ∀ j, j ≤ k →
      (Yh ^ j).mulVec (toV 0 1) = toV (C γ * dd (u .e) (X ^ j)) (u .e ^ j) := by
    intro j hj
    induction j with
    | zero => simp [dd_one]
    | succ j ih =>
      have hd : DegLe k (C γ * dd (u .e) (X ^ j)) :=
        ((degLe_X_pow (k := k) (by omega)).divDiff _).C_mul _
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), hYh _ _ hd, coeff_C_mul,
        coeff_dd_X_pow_of_le _ (by omega), mul_zero, zero_smul, sub_zero, mul_zero, zero_add]
      refine congrArg₂ toV ?_ (pow_succ _ _).symm
      rw [pow_succ', dd_X_mul, eval_pow, eval_X]
      simp only [smul_eq_C_mul, C_pow]
      ring
  have hQhX : ∀ j, j ≤ k → Qh.mulVec (toV (X ^ j) 0) = toV (C γ * dd (u .e) (X ^ j)) (u .e ^ j) := by
    intro j hj
    have hC : Commute Qh (Yh ^ j) := Commute.pow_right hcomm j
    rw [← hpow0 j hj, Matrix.mulVec_mulVec, hC.eq, ← Matrix.mulVec_mulVec, hQh0, hpow1 j hj]
  have hQhφ : ∀ φ, DegLe k φ → Qh.mulVec (toV φ 0) = toV (C γ * dd (u .e) φ) (φ.eval (u .e)) := by
    intro φ hφ
    rw [mulVec_toV_sum _ hφ]
    have e1 : ∀ i : Fin (k + 1), φ.coeff i • Qh.mulVec (toV (X ^ (i : ℕ)) 0) =
        toV (φ.coeff i • (C γ * dd (u .e) (X ^ (i : ℕ)))) (φ.coeff i * u .e ^ (i : ℕ)) := by
      intro i
      rw [hQhX i (by have := i.isLt; omega), toV_smul]
    rw [Finset.sum_congr rfl fun i _ => e1 i, ← toV_sum]
    conv_rhs => rw [sum_eq_of_degLe hφ]
    refine congrArg₂ toV ?_ ?_
    · rw [dd_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dd_smul, mul_smul_comm]
    · rw [eval_finset_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_smul, eval_pow, eval_X, smul_eq_mul]
  -- (f) `Q̂ e_x = [ρ] + τ e_x`
  set w := Qh.mulVec (toV 0 1) with hw_def
  set ρ := ofV w with hρ_def
  set τ := w (Fin.last (k + 1)) with hτ_def
  have hw : w = toV ρ τ := (toV_ofV w).symm
  have hρ : DegLe k ρ := degLe_ofV w
  have hQeq : Q = Uinv u * Qh * Um u := by
    rw [hQh_def]
    simp only [Matrix.mul_assoc]
    rw [hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hQ2 : kQ2 Zx Zy = toV (ρ - τ • pP u) τ := by
    have e1 : (Um u).mulVec (toV (-pP u) 1) = toV 0 1 := by
      rw [Um_mulVec u (degLe_pP u).neg, one_smul, neg_add_cancel]
    rw [kQ2, ← Matrix.mulVec_mulVec, hQ0, ← hQ_def, hQeq, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, e1, ← hw_def, hw, Uinv_mulVec u hρ]
  have hut : u .t = τ := by
    show kQ2 Zx Zy (Fin.last (k + 1)) = τ
    rw [hQ2, toV_last]
  have hua : u .a = ρ.coeff k := by
    show kQ2 Zx Zy (Fin.last k).castSucc = _
    rw [hQ2, toV_castSucc, Fin.val_last, coeff_sub, coeff_smul, hpk, smul_zero, sub_zero]
  -- (g) commuting on `e_x`
  have hYx : Yh.mulVec (toV 0 1) = toV (C γ) (u .e) := by
    rw [hYh _ _ degLe_zero]
    simp
  have hg := congrArg (fun M => M.mulVec (toV 0 1)) hcomm
  simp only [← Matrix.mulVec_mulVec] at hg
  rw [hYx, ← hw_def, hw, toV_decomp (C γ) (u .e), Matrix.mulVec_add, Matrix.mulVec_smul,
    hQhφ _ (degLe_C γ), ← hw_def, hw, hYh _ _ hρ, dd_C, mul_zero, eval_C, ← toV_smul,
    ← toV_add, zero_add] at hg
  have hfY := degLe_fY u hρ
  obtain ⟨hg1, hg2⟩ := toV_inj (hρ.smul _) (hfY.add ((degLe_C γ).smul τ)) hg
  have hγb : γ = u .b * ρ.coeff k := by linear_combination hg2
  -- (h) commuting on `e_k`
  have hh := congrArg (fun M => M.mulVec (toV (X ^ k) 0)) hcomm
  simp only [← Matrix.mulVec_mulVec] at hh
  have hXk : DegLe k (X ^ k : R[X]) := degLe_X_pow le_rfl
  rw [hYh _ _ hXk, zero_smul, add_zero, zero_mul, add_zero, toV_decomp,
    Matrix.mulVec_add, Matrix.mulVec_smul, hQhφ _ (degLe_fY u hXk), ← hw_def, hw,
    hQhX k le_rfl, hYh _ _ ((hXk.divDiff _).C_mul _)] at hh
  have hh2 := congrFun hh (Fin.last (k + 1))
  simp only [Pi.add_apply, Pi.smul_apply, toV_last, smul_eq_mul, coeff_C_mul,
    coeff_dd_X_pow, mul_zero, zero_add, eval_sub, eval_mul, eval_X, eval_smul, eval_pow,
    coeff_X_pow_self, one_mul, smul_eq_mul] at hh2
  have hδ : (ψP u).eval (u .e) - u .b * τ = 0 := by linear_combination -hh2
  -- (i) `ρ = a ψ^1`
  have hρeq : ρ = C (ρ.coeff k) * dd (u .e) (ψP u) := by
    have hs := dd_spec (u .e) (ψP u)
    have hγC : C γ = C (u .b) * C (ρ.coeff k) := by rw [hγb, C_mul]
    have hδC : C ((ψP u).eval (u .e)) = C (u .b) * C τ := by
      rw [← C_mul, sub_eq_zero.1 hδ]
    have hg1' : C (u .e) * ρ = X * ρ - C (ρ.coeff k) * ψP u + C τ * C γ := by
      simpa only [smul_eq_C_mul] using hg1
    have h2 : (X - C (u .e)) * (ρ - C (ρ.coeff k) * dd (u .e) (ψP u)) = 0 := by
      linear_combination (-1 : R[X]) * hg1' - C (ρ.coeff k) * hs - C τ * hγC +
        C (ρ.coeff k) * hδC
    rw [(monic_X_sub_C (u .e)).mul_right_eq_zero_iff] at h2
    exact sub_eq_zero.1 h2
  -- (j) `Q̂ = 𝖰`, `Ŷ = 𝖸`
  have hQhat : Qh = Qm u := by
    refine matrix_ext_toV fun φ c hφ => ?_
    rw [toV_decomp φ c, Matrix.mulVec_add, Matrix.mulVec_smul, hQhφ φ hφ, ← hw_def, hw,
      ← toV_decomp φ c, Qm_mulVec u hφ, ← toV_smul, ← toV_add, hua, hut]
    refine congrArg₂ toV ?_ rfl
    rw [hγb, ← hρeq]
    simp only [smul_eq_C_mul, C_mul]
    ring
  have hYhat : Yh = Ym u := by
    refine matrix_ext_toV fun φ c hφ => ?_
    rw [hYh φ c hφ, Ym_mulVec u hφ, hγb, hua, mul_comm (u .b)]
  -- (k) conclusion
  have hZy' : Zy = Ymod u := by
    rw [Ymod, ← hYhat, hYh_def]
    simp only [Matrix.mul_assoc]
    rw [Uinv_mul_Um u, Matrix.mul_one, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  refine ⟨?_, hZy', ?_⟩
  · show (ψP u).eval (u .e) - u .b * u .t = 0
    rw [hut]
    exact hδ
  · have hZx : Zx = Q + aeval Zy (pP u) := by
      rw [hQ_def, kQ, hpu, sub_add_cancel]
    rw [hZx, hQeq, hQhat, hZy', Ymod, aeval_conj _ _ _ hUU (Um_mul_Uinv u), Xmod,
      Matrix.mul_add, Matrix.add_mul]

end

end Hook

end KTT

end UnionCorr
