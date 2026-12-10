import StanleyConj.KTTHookModelDet

/-!
# `KTT.HookModel`: the model matrices acting on vectors, and the identities of Lemma 2.1

Proves the identities of Lemma 2.1 of `hook_model_algebraic.tex` (called the note below) for the
model matrices `𝖸`, `𝖰`, `𝖴`: their action on the vectors `toV φ c`, the trace of `𝖰`, and the
adjugate of `𝖸 - e`, for `s = k + 2`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, ours, unpublished and not
refereed), Section 2 (the matrices with label `eq:model`, Lemma 2.1 with label `lem:ids`).

* `DegLe k φ`: `φ` has degree at most `k`. The vectors `toV φ c` with `DegLe k φ` are all vectors
  (`toV_ofV`), and two matrices that agree on them are equal (`matrix_ext_toV`).
* `mkM_mulVec`: `mkM f g f₀ g₀ (toV φ c) = toV (f φ + c f₀) (g φ + c g₀)`.
* `dd`: `(y - e) φ^1 + φ(e) = φ` (`dd_spec`), and `φ^1` is the only polynomial with this property
  (`dd_unique`).
* `Ym_mulVec`, `Qm_mulVec`, `Um_mulVec`, `Uinv_mulVec`: the four model matrices on the vectors
  `toV φ c` (the note's (2.1) and items (a)–(d) after it).
* `Qm_mul_Ym_sub`: `𝖰 (𝖸 - e) = a b - δ E_{x,k}` (first identity in the proof of `eq:adj`);
  `Exx_mul_Ym_sub`: `E_{x,x} (𝖸 - e) = b E_{x,k}`; `trace_Qm` (`eq:trace`): `tr 𝖰 = t`.
* `adjugate_Ym_sub` (`eq:adj`): `(-1)^{s-1} adj(𝖸 - e) = b 𝖰 + δ E_{x,x}` over `ℂ`, proved for the
  generic tuple over the domain `ℂ[𝔸_P]` as in the note and then specialized.

Notation as in `KTTHookModelDefs.lean`: a tuple `u` has the coordinates `(e, p, a, b, t, ψ)` of
`𝔸_P`, with the polynomials `p(y)`, `ψ(y)` and `δ = ψ(e) - b t`. `𝖸`, `𝖰`, `𝖴` are the model
matrices, `toV φ c = [φ] + c e_x`, and `φ^1 = (φ - φ(e))/(y - e)` is the divided difference.
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

variable {R : Type*} [CommRing R] {k : ℕ}

/-! ## Polynomials of degree at most `k` -/

/-- `φ` has degree at most `k`. -/
def DegLe (k : ℕ) (φ : R[X]) : Prop := ∀ n, k < n → φ.coeff n = 0

/-- `φ` has degree at most `k` (all coefficients of index greater than `k` vanish) if and only if
its natural degree is at most `k`. -/
theorem degLe_iff (φ : R[X]) : DegLe k φ ↔ φ.natDegree ≤ k :=
  (natDegree_le_iff_coeff_eq_zero).symm

/-- The sum of two polynomials of degree at most `k` has degree at most `k`. -/
theorem DegLe.add {φ ψ : R[X]} (h : DegLe k φ) (h' : DegLe k ψ) : DegLe k (φ + ψ) :=
  fun n hn => by rw [coeff_add, h n hn, h' n hn, add_zero]

/-- The difference of two polynomials of degree at most `k` has degree at most `k`. -/
theorem DegLe.sub {φ ψ : R[X]} (h : DegLe k φ) (h' : DegLe k ψ) : DegLe k (φ - ψ) :=
  fun n hn => by rw [coeff_sub, h n hn, h' n hn, sub_zero]

/-- A scalar multiple `r φ` of a polynomial of degree at most `k` has degree at most `k`. -/
theorem DegLe.smul {φ : R[X]} (r : R) (h : DegLe k φ) : DegLe k (r • φ) :=
  fun n hn => by rw [coeff_smul, h n hn, smul_zero]

/-- The product of a constant polynomial and a polynomial of degree at most `k` has degree at most
`k`. -/
theorem DegLe.C_mul {φ : R[X]} (r : R) (h : DegLe k φ) : DegLe k (C r * φ) :=
  fun n hn => by rw [coeff_C_mul, h n hn, mul_zero]

/-- A polynomial of degree at most `j` has degree at most `k` for every `k ≥ j`. -/
theorem DegLe.mono {φ : R[X]} {j : ℕ} (h : DegLe j φ) (hjk : j ≤ k) : DegLe k φ :=
  fun n hn => h n (by omega)

/-- The zero polynomial has degree at most `k`. -/
theorem degLe_zero : DegLe k (0 : R[X]) := fun n _ => coeff_zero n

/-- A constant polynomial has degree at most `k`. -/
theorem degLe_C (r : R) : DegLe k (C r) := fun n hn => by rw [coeff_C, if_neg (by omega)]

/-- `y^i` has degree at most `k` for `i ≤ k`. -/
theorem degLe_X_pow {i : ℕ} (hi : i ≤ k) : DegLe k (X ^ i : R[X]) :=
  fun n hn => by rw [coeff_X_pow, if_neg (by omega)]

/-- If `φ` has degree at most `k`, then `y φ` has degree at most `k + 1`. -/
theorem DegLe.X_mul {φ : R[X]} (h : DegLe k φ) : DegLe (k + 1) (X * φ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [coeff_X_mul, h m (by omega)]

/-- A finite sum of polynomials of degree at most `k` has degree at most `k`. -/
theorem DegLe.sum {ι : Type*} (s : Finset ι) {φ : ι → R[X]} (h : ∀ i ∈ s, DegLe k (φ i)) :
    DegLe k (∑ i ∈ s, φ i) := fun n hn => by
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi => h i hi n hn

/-- A polynomial `φ` of degree at most `k` is `Σ_{i ≤ k} φ_i y^i`, with `φ_i` its coefficients. -/
theorem sum_eq_of_degLe {φ : R[X]} (h : DegLe k φ) :
    φ = ∑ i : Fin (k + 1), φ.coeff i • (X ^ (i : ℕ) : R[X]) := by
  conv_lhs => rw [as_sum_range' φ (k + 1) (Nat.lt_succ_of_le ((degLe_iff φ).1 h))]
  rw [← Fin.sum_univ_eq_sum_range (fun i => monomial i (φ.coeff i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]

/-! ## Vectors -/

/-- The entry of `toV φ c` at an index `i ≤ k` is the coefficient of `y^i` in `φ`. -/
theorem toV_castSucc (φ : R[X]) (c : R) (i : Fin (k + 1)) :
    toV φ c i.castSucc = φ.coeff i := by
  rw [toV_apply, Fin.coe_castSucc, if_pos i.isLt]

/-- The entry of `toV φ c` at the index `k + 1` (the cell `(0, 1)`) is `c`. -/
theorem toV_last (φ : R[X]) (c : R) : toV (k := k) φ c (Fin.last (k + 1)) = c := by
  rw [toV_apply, Fin.val_last, if_neg (lt_irrefl _)]

/-- `toV (φ + ψ) (c + d) = toV φ c + toV ψ d`. -/
theorem toV_add (φ ψ : R[X]) (c d : R) : toV (k := k) (φ + ψ) (c + d) = toV φ c + toV ψ d := by
  ext j
  simp only [toV_apply, Pi.add_apply, coeff_add]
  split_ifs <;> rfl

/-- `toV (φ - ψ) (c - d) = toV φ c - toV ψ d`. -/
theorem toV_sub (φ ψ : R[X]) (c d : R) : toV (k := k) (φ - ψ) (c - d) = toV φ c - toV ψ d := by
  ext j
  simp only [toV_apply, Pi.sub_apply, coeff_sub]
  split_ifs <;> rfl

/-- `toV (r φ) (r c) = r · toV φ c`. -/
theorem toV_smul (r : R) (φ : R[X]) (c : R) : toV (k := k) (r • φ) (r * c) = r • toV φ c := by
  ext j
  simp only [toV_apply, Pi.smul_apply, coeff_smul, smul_eq_mul]
  split_ifs <;> rfl

theorem toV_zero : toV (k := k) (0 : R[X]) 0 = 0 := by
  ext j
  simp only [toV_apply, coeff_zero, Pi.zero_apply, ite_self]

/-- `toV (Σ_i φ_i) (Σ_i c_i) = Σ_i toV φ_i c_i` for a finite sum. -/
theorem toV_sum {ι : Type*} (s : Finset ι) (φ : ι → R[X]) (c : ι → R) :
    toV (k := k) (∑ i ∈ s, φ i) (∑ i ∈ s, c i) = ∑ i ∈ s, toV (φ i) (c i) := by
  ext j
  simp only [toV_apply, Finset.sum_apply, finsetSum_coeff]
  split_ifs <;> rfl

theorem coeff_ofV (v : Fin (k + 2) → R) (n : ℕ) :
    (ofV v).coeff n = if h : n < k + 1 then v (Fin.castSucc ⟨n, h⟩) else 0 := by
  rw [ofV, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ i.isLt)

/-- The polynomial `ofV v` of the entries of `v` at the indices `i ≤ k` has degree at most `k`. -/
theorem degLe_ofV (v : Fin (k + 2) → R) : DegLe k (ofV v) := fun n hn => by
  rw [coeff_ofV, dif_neg (by omega)]

/-- Every vector `v` is `toV (ofV v) v_{k+1}`. -/
theorem toV_ofV (v : Fin (k + 2) → R) : toV (ofV v) (v (Fin.last (k + 1))) = v := by
  ext j
  rw [toV_apply]
  split_ifs with h
  · rw [coeff_ofV, dif_pos h]
    rfl
  · have : j = Fin.last (k + 1) := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
    rw [this]

/-- For `φ` of degree at most `k`, the polynomial of the entries of `toV φ c` at the indices
`i ≤ k` is `φ`. -/
theorem ofV_toV {φ : R[X]} (h : DegLe k φ) (c : R) : ofV (toV (k := k) φ c) = φ := by
  ext n
  rw [coeff_ofV]
  split_ifs with hn
  · rw [toV_castSucc]
  · rw [h n (by omega)]

/-- For `φ`, `ψ` of degree at most `k`, `toV φ c = toV ψ d` implies `φ = ψ` and `c = d`. -/
theorem toV_inj {φ ψ : R[X]} {c d : R} (hφ : DegLe k φ) (hψ : DegLe k ψ)
    (h : toV (k := k) φ c = toV ψ d) : φ = ψ ∧ c = d := by
  refine ⟨?_, ?_⟩
  · rw [← ofV_toV hφ c, ← ofV_toV hψ d, h]
  · rw [← toV_last φ c (k := k), ← toV_last ψ d (k := k), h]

/-- Two matrices that agree on the vectors `toV φ c` with `DegLe k φ` are equal. -/
theorem matrix_ext_toV {M N : Matrix (Fin (k + 2)) (Fin (k + 2)) R}
    (h : ∀ φ c, DegLe k φ → M.mulVec (toV φ c) = N.mulVec (toV φ c)) : M = N := by
  have hv : ∀ v, M.mulVec v = N.mulVec v := fun v => by
    rw [← toV_ofV v]
    exact h _ _ (degLe_ofV v)
  ext i j
  have := congrFun (hv (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

/-- For `φ` of degree at most `k`, `mkM f g f₀ g₀ (toV φ c) = toV (f φ + c f₀) (g φ + c g₀)`. -/
theorem mkM_mulVec (f : R[X] →ₗ[R] R[X]) (g : R[X] →ₗ[R] R) (f₀ : R[X]) (g₀ : R) {φ : R[X]}
    (hφ : DegLe k φ) (c : R) :
    (mkM (k := k) f g f₀ g₀).mulVec (toV φ c) = toV (f φ + c • f₀) (g φ + c * g₀) := by
  have hφs := sum_eq_of_degLe hφ
  have hf : f φ = ∑ i : Fin (k + 1), φ.coeff i • f (X ^ (i : ℕ)) := by
    conv_lhs => rw [hφs]
    simp only [map_sum, map_smul]
  have hg : g φ = ∑ i : Fin (k + 1), φ.coeff i • g (X ^ (i : ℕ)) := by
    conv_lhs => rw [hφs]
    simp only [map_sum, map_smul]
  rw [hf, hg, toV_add, toV_sum]
  ext r
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [Pi.add_apply, Finset.sum_apply, mkM_apply, Fin.coe_castSucc, Fin.is_lt, if_true,
    Fin.val_last, lt_irrefl, if_false, toV_castSucc, toV_last]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [toV_apply, coeff_smul, smul_eq_mul]
    split_ifs <;> ring
  · simp only [toV_apply, coeff_smul, smul_eq_mul]
    split_ifs <;> ring

/-! ## The divided difference -/

/-- The divided difference `φ^1 = dd e φ` satisfies `(y - e) φ^1 + φ(e) = φ`. -/
theorem dd_spec (e : R) (φ : R[X]) : (X - C e) * dd e φ + C (φ.eval e) = φ := by
  have h := congrArg (fun q => q.comp (X - C e)) (divX_mul_X_add (φ.comp (X + C e)))
  simp only [add_comp, mul_comp, X_comp, C_comp, comp_assoc, sub_add_cancel, comp_X] at h
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add] at h
  rw [dd, mul_comm]
  exact h

/-- If `(y - e) q + r = φ` with `q` a polynomial and `r` a constant, then `q = φ^1` and
`r = φ(e)`. -/
theorem dd_unique (e : R) {φ q : R[X]} {r : R} (h : (X - C e) * q + C r = φ) :
    q = dd e φ ∧ r = φ.eval e := by
  have hr : r = φ.eval e := by
    rw [← h]
    simp
  refine ⟨?_, hr⟩
  have h2 : (X - C e) * (q - dd e φ) = 0 := by
    have := dd_spec e φ
    rw [hr] at h
    linear_combination h - this
  rw [(monic_X_sub_C e).mul_right_eq_zero_iff] at h2
  exact sub_eq_zero.1 h2

/-- The divided difference of a constant is `0`. -/
theorem dd_C (e r : R) : dd e (C r) = 0 :=
  (dd_unique e (by rw [mul_zero, zero_add])).1.symm

/-- The divided difference of `1` is `0`. -/
theorem dd_one (e : R) : dd e (1 : R[X]) = 0 := by rw [← C_1, dd_C]

/-- The divided difference at `e` of `(y - e) φ` is `φ`. -/
theorem dd_X_sub_mul (e : R) (φ : R[X]) : dd e ((X - C e) * φ) = φ :=
  (dd_unique e (by rw [C_0, add_zero])).1.symm

/-- `(y φ)^1 = y φ^1 + φ(e)`, for the divided difference at `e`. -/
theorem dd_X_mul (e : R) (φ : R[X]) : dd e (X * φ) = X * dd e φ + C (φ.eval e) := by
  refine (dd_unique e (r := e * φ.eval e) ?_).1.symm
  have h := dd_spec e φ
  rw [C_mul]
  linear_combination X * h

/-- The divided difference of a sum is the sum of the divided differences. -/
theorem dd_add (e : R) (φ ψ : R[X]) : dd e (φ + ψ) = dd e φ + dd e ψ := (ddL e).map_add φ ψ

theorem dd_sub (e : R) (φ ψ : R[X]) : dd e (φ - ψ) = dd e φ - dd e ψ := (ddL e).map_sub φ ψ

/-- The divided difference of `r φ` is `r φ^1`. -/
theorem dd_smul (e r : R) (φ : R[X]) : dd e (r • φ) = r • dd e φ := (ddL e).map_smul r φ

theorem dd_C_mul (e r : R) (φ : R[X]) : dd e (C r * φ) = C r * dd e φ := by
  rw [← smul_eq_C_mul, dd_smul, smul_eq_C_mul]

/-- If the divided difference `φ^1` is nonzero, its natural degree is one less than that of
`φ`. -/
theorem natDegree_dd {e : R} {φ : R[X]} (h : dd e φ ≠ 0) : (dd e φ).natDegree + 1 = φ.natDegree := by
  have : Nontrivial R := by
    by_contra hR
    rw [not_nontrivial_iff_subsingleton] at hR
    exact h (Subsingleton.elim _ _)
  have h1 : ((X - C e) * dd e φ).natDegree = (dd e φ).natDegree + 1 := by
    rw [(monic_X_sub_C e).natDegree_mul' h, natDegree_X_sub_C, add_comm]
  conv_rhs => rw [← dd_spec e φ]
  rw [natDegree_add_C, h1]

/-- If `φ` has degree at most `n + 1`, then its divided difference at `e` has degree at most
`n`. -/
theorem DegLe.dd_pred {n : ℕ} {φ : R[X]} (h : DegLe (n + 1) φ) (e : R) : DegLe n (dd e φ) := by
  by_cases h0 : dd e φ = 0
  · rw [h0]
    exact degLe_zero
  · rw [degLe_iff] at h ⊢
    have := natDegree_dd h0
    omega

/-- If `φ` has degree at most `k`, then so does its divided difference at `e`. -/
theorem DegLe.divDiff {φ : R[X]} (h : DegLe k φ) (e : R) : DegLe k (dd e φ) := by
  rcases k with _ | k
  · have hφ : φ = C (φ.coeff 0) := eq_C_of_natDegree_le_zero ((degLe_iff φ).1 h)
    rw [hφ, dd_C]
    exact degLe_zero
  · exact (h.dd_pred e).mono (by omega)

theorem DegLe.coeff_dd {n : ℕ} {φ : R[X]} (h : DegLe (n + 1) φ) (e : R) :
    (dd e φ).coeff n = φ.coeff (n + 1) := by
  have h1 := h.dd_pred e
  conv_rhs => rw [← dd_spec e φ]
  rw [coeff_add, coeff_C, if_neg (Nat.succ_ne_zero n), add_zero, sub_mul, coeff_sub, coeff_X_mul,
    coeff_C_mul, h1 (n + 1) (by omega), mul_zero, sub_zero]

/-- The coefficient of `y^i` in the divided difference of `y^i` is `0`. -/
theorem coeff_dd_X_pow (e : R) (i : ℕ) : (dd e (X ^ i)).coeff i = 0 := by
  rcases i with _ | i
  · rw [pow_zero, dd_one, coeff_zero]
  · exact (degLe_X_pow (k := i + 1) le_rfl).dd_pred e (i + 1) (by omega)

/-- For a ring homomorphism `f`, applying `f` to the coefficients of the divided difference of `φ`
at `e` gives the divided difference of `f(φ)` at `f(e)`. -/
theorem dd_map {S : Type*} [CommRing S] (f : R →+* S) (e : R) (φ : R[X]) :
    (dd e φ).map f = dd (f e) (φ.map f) := by
  refine (dd_unique (f e) (r := f (φ.eval e)) ?_).1
  have h := congrArg (Polynomial.map f) (dd_spec e φ)
  simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] using h

/-! ## The polynomials of the tuple -/

/-- The coefficient of `y^n` in `p(y) = Σ_{j < k} p_j y^j` is `0` for `n ≥ k`. -/
theorem coeff_pP_of_le (u : PVar k → R) {n : ℕ} (hn : k ≤ n) : (pP u).coeff n = 0 := by
  rw [pP, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow, if_neg (by have := j.isLt; omega)]

/-- The coefficient of `y^n` in `p(y)` is the coordinate `p_n`, for `n < k`. -/
theorem coeff_pP_lt (u : PVar k → R) {n : ℕ} (hn : n < k) : (pP u).coeff n = u (.p ⟨n, hn⟩) := by
  rw [pP, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

/-- `p(y)` has degree at most `k`. -/
theorem degLe_pP (u : PVar k → R) : DegLe k (pP u) := fun _ hn => coeff_pP_of_le u hn.le

theorem degLe_ψP (u : PVar k → R) : DegLe (k + 1) (ψP u) := by
  intro n hn
  rw [ψP, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_C_mul_X_pow, if_neg (by have := i.isLt; omega)]

theorem coeff_ψP_top (u : PVar k → R) : (ψP u).coeff (k + 1) = 1 := by
  rw [ψP, coeff_add, coeff_X_pow, if_pos rfl, finsetSum_coeff, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [coeff_C_mul_X_pow, if_neg (by have := i.isLt; omega)]

/-- `y φ - φ_k ψ` has degree at most `k` when `φ` has. -/
theorem degLe_fY (u : PVar k → R) {φ : R[X]} (h : DegLe k φ) :
    DegLe k (X * φ - φ.coeff k • ψP u) := by
  intro n hn
  rw [coeff_sub, coeff_smul, smul_eq_mul]
  rcases Nat.lt_or_ge (k + 1) n with h2 | h2
  · rw [h.X_mul n h2, degLe_ψP u n h2, mul_zero, sub_zero]
  · obtain rfl : n = k + 1 := by omega
    rw [coeff_X_mul, coeff_ψP_top, mul_one, sub_self]

theorem coeff_dd_ψP (u : PVar k → R) : (dd (u .e) (ψP u)).coeff k = 1 := by
  rw [(degLe_ψP u).coeff_dd, coeff_ψP_top]

/-! ## The model matrices on vectors -/

/-- For `φ` of degree at most `k`,
`𝖸 (toV φ c) = toV (y φ - φ_k ψ + c a b) (b φ_k + c e)`, with `φ_k` the coefficient of `y^k`. -/
theorem Ym_mulVec (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Ym u).mulVec (toV φ c) =
      toV (X * φ - φ.coeff k • ψP u + c • C (u .a * u .b)) (u .b * φ.coeff k + c * u .e) := by
  rw [Ym, mkM_mulVec _ _ _ _ hφ]
  rfl

/-- For `φ` of degree at most `k`, `𝖰 (toV φ c) = toV (a b φ^1 + c a ψ^1) (φ(e) + c t)`, with
`φ^1`, `ψ^1` the divided differences at `e`. -/
theorem Qm_mulVec (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Qm u).mulVec (toV φ c) =
      toV ((u .a * u .b) • dd (u .e) φ + c • (C (u .a) * dd (u .e) (ψP u)))
        (φ.eval (u .e) + c * u .t) := by
  rw [Qm, mkM_mulVec _ _ _ _ hφ]
  rfl

/-- For `φ` of degree at most `k`, `𝖴 (toV φ c) = toV (φ + c p) c`. -/
theorem Um_mulVec (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Um u).mulVec (toV φ c) = toV (φ + c • pP u) c := by
  rw [Um, mkM_mulVec _ _ _ _ hφ]
  simp

/-- For `φ` of degree at most `k`, `𝖴⁻¹ (toV φ c) = toV (φ - c p) c`. -/
theorem Uinv_mulVec (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Uinv u).mulVec (toV φ c) = toV (φ - c • pP u) c := by
  rw [Uinv, mkM_mulVec _ _ _ _ hφ]
  simp [sub_eq_add_neg]

/-- The matrix `Uinv` is a left inverse of `𝖴`: `𝖴⁻¹ 𝖴 = 1`. -/
theorem Uinv_mul_Um (u : PVar k → R) : Uinv u * Um u = 1 := by
  refine matrix_ext_toV fun φ c hφ => ?_
  rw [← Matrix.mulVec_mulVec, Um_mulVec u hφ, Uinv_mulVec u (hφ.add ((degLe_pP u).smul c)),
    add_sub_cancel_right, Matrix.one_mulVec]

/-- The matrix `Uinv` is a right inverse of `𝖴`: `𝖴 𝖴⁻¹ = 1`. -/
theorem Um_mul_Uinv (u : PVar k → R) : Um u * Uinv u = 1 := by
  refine matrix_ext_toV fun φ c hφ => ?_
  rw [← Matrix.mulVec_mulVec, Uinv_mulVec u hφ, Um_mulVec u (hφ.sub ((degLe_pP u).smul c)),
    sub_add_cancel, Matrix.one_mulVec]

/-- The matrix `E_{x,k}`: the entry `1` in row `k + 1` (the cell `(0, 1)`) and column `k` (the cell
`(k, 0)`). -/
def Exk : Matrix (Fin (k + 2)) (Fin (k + 2)) R := mkM 0 (lcoeff R k) 0 0

/-- The matrix `E_{x,x}`: the entry `1` in row and column `k + 1`. -/
def Exx : Matrix (Fin (k + 2)) (Fin (k + 2)) R := mkM 0 0 0 1

theorem Exk_mulVec {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Exk : Matrix (Fin (k + 2)) (Fin (k + 2)) R).mulVec (toV φ c) = toV 0 (φ.coeff k) := by
  rw [Exk, mkM_mulVec _ _ _ _ hφ]
  simp

theorem Exx_mulVec {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Exx : Matrix (Fin (k + 2)) (Fin (k + 2)) R).mulVec (toV φ c) = toV 0 c := by
  rw [Exx, mkM_mulVec _ _ _ _ hφ]
  simp

theorem sub_smul_one_mulVec (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) (e : R) (v : Fin (k + 2) → R) :
    (M - e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)).mulVec v = M.mulVec v - e • v := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- `(𝖸 - e) (toV φ c) = toV ((y - e) φ - φ_k ψ + c a b) (b φ_k)`. -/
theorem Ym_sub_mulVec (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)).mulVec (toV φ c) =
      toV ((X - C (u .e)) * φ - φ.coeff k • ψP u + c • C (u .a * u .b)) (u .b * φ.coeff k) := by
  rw [sub_smul_one_mulVec, Ym_mulVec u hφ, ← toV_smul, ← toV_sub]
  refine congrArg₂ toV ?_ ?_
  · simp only [smul_eq_C_mul]
    ring
  · ring

theorem degLe_Ym_sub_arg (u : PVar k → R) {φ : R[X]} (hφ : DegLe k φ) (c : R) :
    DegLe k ((X - C (u .e)) * φ - φ.coeff k • ψP u + c • C (u .a * u .b)) := by
  have h2 : (X - C (u .e)) * φ - φ.coeff k • ψP u + c • C (u .a * u .b) =
      (X * φ - φ.coeff k • ψP u) - C (u .e) * φ + C (c * (u .a * u .b)) := by
    simp only [smul_eq_C_mul, C_mul]
    ring
  rw [h2]
  exact ((degLe_fY u hφ).sub (hφ.C_mul _)).add (degLe_C _)

/- Proof (source). `hook_model_algebraic.tex`, Step 2, proof of `eq:adj`: "By (d) with
$\phi=(y-e)y^i$, for which $\phi(e)=0$ and $\phi^1=y^i$: $\sQ(\sY-e)\be_i=ab\,\be_i$ for $i\le s-3$
[...] So $\sQ(\sY-e)=ab-\delta\,E_{c_x,c_{s-2}}$." The Lean proof computes on all vectors
`toV φ c` at once: $(\sY - e)[\phi] + c\,e_x = [(y-e)\phi - \phi_k\psi + c\,ab] + b\phi_k e_x$, and
$\sQ$ of it is $[ab\,\phi] + (c\,ab - \phi_k(\psi(e) - bt))\,e_x$, by
$((y-e)\phi)^1 = \phi$ and $\phi^1$ linear. -/
/-- `𝖰 (𝖸 - e) = a b - δ E_{x,k}`. -/
theorem Qm_mul_Ym_sub (u : PVar k → R) :
    Qm u * (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)) =
      (u .a * u .b) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) - dlt u • Exk := by
  refine matrix_ext_toV fun φ c hφ => ?_
  have hd := degLe_Ym_sub_arg u hφ c
  rw [← Matrix.mulVec_mulVec, Ym_sub_mulVec u hφ, Qm_mulVec u hd, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Exk_mulVec hφ,
    ← toV_smul, ← toV_smul, ← toV_sub]
  refine congrArg₂ toV ?_ ?_
  · rw [dd_add, dd_sub, dd_X_sub_mul, dd_smul, dd_smul, dd_C, smul_zero, add_zero, smul_zero,
      sub_zero]
    simp only [smul_eq_C_mul, C_mul]
    ring
  · simp only [eval_add, eval_sub, eval_mul, eval_smul, eval_X, eval_C, sub_self, zero_mul,
      smul_eq_mul, dlt]
    ring

/-- `E_{x,x} (𝖸 - e) = b E_{x,k}`. -/
theorem Exx_mul_Ym_sub (u : PVar k → R) :
    (Exx : Matrix (Fin (k + 2)) (Fin (k + 2)) R) *
        (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)) = u .b • Exk := by
  refine matrix_ext_toV fun φ c hφ => ?_
  have hd := degLe_Ym_sub_arg u hφ c
  rw [← Matrix.mulVec_mulVec, Ym_sub_mulVec u hφ, Exx_mulVec hd, Matrix.smul_mulVec,
    Exk_mulVec hφ, ← toV_smul, smul_zero]

/- Proof (source). `hook_model_algebraic.tex`, Step 2, proof of `eq:trace`: "By \eqref{eq:model},
$\sQ\be_i$ has no component $\be_i$ for $i\le s-2$, and the component $\be_x$ of $\sQ\be_x$ is $t$."
In the Lean proof the component $\be_i$ of $\sQ\be_i$ is $ab$ times the coefficient of $y^i$ in
$(y^i)^1$, which is $0$. -/
/-- **(`eq:trace`)** The trace of the model matrix `𝖰` of a tuple `u` is its coordinate `t`. -/
theorem trace_Qm (u : PVar k → R) : (Qm u).trace = u .t := by
  rw [Matrix.trace, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
  · simp only [Matrix.diag_apply, Qm, mkM_apply, Fin.val_last, lt_irrefl, if_false, toV_last]
  · intro i _
    simp only [Matrix.diag_apply, Qm, mkM_apply, Fin.coe_castSucc, Fin.is_lt, if_true,
      toV_castSucc, LinearMap.smul_apply, coeff_smul, smul_eq_mul]
    show u .a * u .b * (dd (u .e) (X ^ (i : ℕ))).coeff i = 0
    rw [coeff_dd_X_pow, mul_zero]

/-! ## Ring homomorphisms -/

/-- For a ring homomorphism `f`, `f` of the entry `r` of `toV φ c` is the entry `r` of
`toV (f(φ)) (f(c))`. -/
theorem toV_map {S : Type*} [CommRing S] (f : R →+* S) (φ : R[X]) (c : R) (r : Fin (k + 2)) :
    f (toV φ c r) = toV (φ.map f) (f c) r := by
  simp only [toV_apply, coeff_map]
  split_ifs <;> rfl

theorem mkM_map {S : Type*} [CommRing S] (f : R →+* S) (F : R[X] →ₗ[R] R[X]) (G : R[X] →ₗ[R] R)
    (F₀ : R[X]) (G₀ : R) (F' : S[X] →ₗ[S] S[X]) (G' : S[X] →ₗ[S] S) (F₀' : S[X]) (G₀' : S)
    (hF : ∀ i : ℕ, (F (X ^ i)).map f = F' (X ^ i)) (hG : ∀ i : ℕ, f (G (X ^ i)) = G' (X ^ i))
    (hF₀ : F₀.map f = F₀') (hG₀ : f G₀ = G₀') :
    (mkM (k := k) F G F₀ G₀).map f = mkM F' G' F₀' G₀' := by
  ext r j
  rw [Matrix.map_apply, mkM_apply, mkM_apply]
  split_ifs
  · rw [toV_map, hF, hG]
  · rw [toV_map, hF₀, hG₀]

/-- For a ring homomorphism `f`, applying `f` to the coefficients of `p(y)` gives the polynomial
`p` of the tuple `f ∘ u`. -/
theorem pP_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (pP u).map f = pP (f ∘ u) := by
  simp [pP, Polynomial.map_sum]

theorem ψP_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (ψP u).map f = ψP (f ∘ u) := by
  simp [ψP, Polynomial.map_sum]

theorem dlt_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    f (dlt u) = dlt (f ∘ u) := by
  rw [dlt, dlt, map_sub, map_mul, ← ψP_map, eval_map, ← eval₂_hom]
  rfl

/-- For a ring homomorphism `f`, applying `f` to the entries of `𝖰(u)` gives `𝖰(f ∘ u)`. -/
theorem Qm_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (Qm u).map f = Qm (f ∘ u) := by
  refine mkM_map f _ _ _ _ _ _ _ _ (fun i => ?_) (fun i => ?_) ?_ rfl
  · simp only [LinearMap.smul_apply, smul_eq_C_mul, Polynomial.map_mul, map_C, map_mul]
    show _ * (dd (u .e) (X ^ i)).map f = _ * dd (f (u .e)) (X ^ i)
    rw [dd_map, Polynomial.map_pow, map_X]
    rfl
  · simp only [leval_apply, eval_pow, eval_X, Function.comp_apply, map_pow]
  · rw [Polynomial.map_mul, map_C, dd_map, ψP_map]
    rfl

/-- For a ring homomorphism `f`, applying `f` to the entries of `𝖴(u)` gives `𝖴(f ∘ u)`. -/
theorem Um_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (Um u).map f = Um (f ∘ u) :=
  mkM_map f _ _ _ _ _ _ _ _ (fun i => by simp) (fun i => by simp) (pP_map f u) (map_one f)

/-- For a ring homomorphism `f`, applying `f` to the entries of `𝖴⁻¹(u)` gives `𝖴⁻¹(f ∘ u)`. -/
theorem Uinv_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (Uinv u).map f = Uinv (f ∘ u) :=
  mkM_map f _ _ _ _ _ _ _ _ (fun i => by simp) (fun i => by simp)
    (by rw [Polynomial.map_neg, pP_map]) (map_one f)

theorem Exx_map {S : Type*} [CommRing S] (f : R →+* S) :
    (Exx : Matrix (Fin (k + 2)) (Fin (k + 2)) R).map f = Exx :=
  mkM_map f _ _ _ _ _ _ _ _ (fun i => by simp) (fun i => by simp) (by simp) (map_one f)

/-- For a ring homomorphism `f`, applying `f` to the entries of `𝖸(u) - e` gives
`𝖸(f ∘ u) - f(e)`. -/
theorem Ym_sub_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)).map f =
      Ym (f ∘ u) - (f ∘ u) .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) S) := by
  rw [Matrix.map_sub _ (map_sub f), Ym_map]
  refine congrArg (Ym (f ∘ u) - ·) ?_
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Function.comp_apply]
  split_ifs <;> simp

/-! ## `eq:adj` -/

/-- The polynomial ring `ℂ[𝔸_P]` of the tuples. -/
abbrev PRing (k : ℕ) := MvPolynomial (PVar k) ℂ

/-- `(b 𝖰 + δ E_{x,x}) (𝖸 - e) = a b²`. -/
theorem M_mul_Ym_sub (u : PVar k → R) :
    (u .b • Qm u + dlt u • Exx) * (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R)) =
      (u .a * u .b ^ 2) • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) R) := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Qm_mul_Ym_sub, Exx_mul_Ym_sub, smul_sub,
    smul_smul, smul_smul, smul_smul, mul_comm (dlt u) (u .b), sub_add_cancel]
  congr 1
  ring

/- Proof (source). `hook_model_algebraic.tex`, Step 2, proof of `eq:adj`: "Put
$M:=b\,\sQ+\delta\,E_{c_x,c_x}$. [...] Hence $M(\sY-e)=ab^2\cdot1$, and
$\big((-1)^{s-1}\adj(\sY-e)-M\big)(\sY-e)=(-1)^{s-1}\det(\sY-e)-ab^2=0$. Multiplying on the right
by $\adj(\sY-e)$ gives $\big((-1)^{s-1}\adj(\sY-e)-M\big)\cdot(-1)^{s+1}ab^2=0$, and $ab^2$ is not a
zero divisor in the polynomial ring $\cT$." The Lean proof uses the polynomial ring over $\CC$ instead of
$\mathbb Z$, and then specializes to a point (`adjugate_Ym_sub`). -/
/-- **(`eq:adj`) for the generic tuple**: `(-1)^{s-1} adj(𝖸 - e) = b 𝖰 + δ E_{x,x}` over `ℂ[𝔸_P]`. -/
theorem adjugate_Ym_sub_generic :
    ((-1) ^ (k + 1) : PRing k) • (Ym (MvPolynomial.X : PVar k → PRing k) -
        (MvPolynomial.X (PVar.e : PVar k) : PRing k) •
          (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (PRing k))).adjugate =
      (MvPolynomial.X (PVar.b : PVar k) : PRing k) • Qm (MvPolynomial.X : PVar k → PRing k) +
        dlt (MvPolynomial.X : PVar k → PRing k) • Exx := by
  set u : PVar k → PRing k := MvPolynomial.X with hu
  set B := Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (PRing k)) with hB
  set M := u .b • Qm u + dlt u • Exx with hM
  have hdet : B.det = (-1) ^ (k + 3) * (u .a * u .b ^ 2) := det_Ym_sub u
  have hdet0 : B.det ≠ 0 := by
    rw [hdet]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (mul_ne_zero (MvPolynomial.X_ne_zero _) (pow_ne_zero 2 (MvPolynomial.X_ne_zero _)))
  have h1 : (((-1) ^ (k + 1) : PRing k) • B.adjugate - M) * B = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.adjugate_mul, hM, M_mul_Ym_sub, hdet, smul_smul,
      ← sub_smul]
    have hsq : ((-1 : PRing k) ^ (k + 1)) * (-1) ^ (k + 3) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨k + 2, by ring⟩
    convert zero_smul (PRing k) (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) (PRing k)) using 2
    linear_combination (u .a * u .b ^ 2) * hsq
  have h2 : B.det • (((-1) ^ (k + 1) : PRing k) • B.adjugate - M) = 0 := by
    have := congrArg (· * B.adjugate) h1
    simp only [Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one] at this
    exact this
  rw [smul_eq_zero] at h2
  exact sub_eq_zero.1 (h2.resolve_left hdet0)

/-- **(`eq:adj`)** at a point: `(-1)^{s-1} adj(𝖸 - e) = b 𝖰 + δ E_{x,x}`. -/
theorem adjugate_Ym_sub (u : PVar k → ℂ) :
    ((-1) ^ (k + 1) : ℂ) • (Ym u - u .e • (1 : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)).adjugate =
      u .b • Qm u + dlt u • Exx := by
  have h := congrArg (fun A => (MvPolynomial.eval u).mapMatrix A) (adjugate_Ym_sub_generic (k := k))
  have hu : (MvPolynomial.eval u : PRing k →+* ℂ) ∘ MvPolynomial.X = u := by
    funext v
    simp
  simp only [RingHom.mapMatrix_apply] at h
  rw [Matrix.map_smul' _ _ _ (map_mul _), ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, Ym_sub_map, hu, Matrix.map_add _ (map_add _),
    Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), Qm_map, Exx_map,
    hu, dlt_map, hu] at h
  simpa using h

end

end Hook

end KTT

end UnionCorr
