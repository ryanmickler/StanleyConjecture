import StanleyConj.MWPairFormProof

/-!
# The eigenvalue equation for `D_n^1`: Macdonald VI (4.15), `r = 1`

Proves Macdonald's eigenvalue equation for `D_n^1`, for `r = 1`: in `n` variables, for `ℓ(λ) ≤ n`,
`D_n^1 P_λ = (Σ_{i=1}^n q^{λ_i} t^{n-i}) P_λ`. The theorem
`macdonald1995_vi_eq_4_15_d1_eigenvalue_holds` proves the hypothesis
`macdonald1995_vi_eq_4_15_d1_eigenvalue` of `MWPairFormProof.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), Chapter
VI: (4.15), p. 324, for `r = 1`. The proof here uses (4.1), (4.2) (p. 321), (4.7) (p. 322),
(3.4) (p. 315) and (3.12) (p. 317).

Proof.
1. In `d = |λ|` variables. The operators `macE macQ macT d` on `Λ^d` satisfy the hypotheses of
   the existence proof of VI (4.7) (`SymFun.isTriangularSelfAdjoint_macE`, with the kernel
   identity `SymFun.macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis`), so some family satisfying VI (4.7) consists of
   eigenvectors (`SymFun.exists_isOrthoTriangular_eigen_of_operators`). By uniqueness
   (`SymFun.macdonald1995_vi_eq_4_7_uniqueness`) it is the given family, and `SymFun.toPoly_macE` turns
   `macE d P_λ = e_d(λ) P_λ` into `D_d^1 P_λ(x_1, …, x_d) = e_d(λ) P_λ(x_1, …, x_d)`, with
   `e_n(λ) = Σ_{i=1}^n q^{λ_i} t^{n-i}` (`SymFun.macEigen`).
2. Stability (`MacBook.killHom_macD`). Let `K` set `x_{N+1} = 0` in a polynomial in
   `x_1, …, x_{N+1}`. For symmetric `f`, `K (D_{N+1}^1 f) = t D_N^1 (K f) + K f`. Proof: apply `K`
   to `a_δ D_{N+1}^1 f = Σ_i (T_{t,x_i} a_δ)(T_{q,x_i} f)` (VI (3.4)_1). With
   `K a_δ^{(N+1)} = a_δ^{(N)} x_1 ⋯ x_N`, the terms `i ≤ N` give
   `t x_1 ⋯ x_N (T_{t,x_i} a_δ^{(N)}) (T_{q,x_i} K f)`, and the term `i = N + 1` gives
   `a_δ^{(N)} x_1 ⋯ x_N K f`. Cancel `a_δ^{(N)} x_1 ⋯ x_N`. With
   `E_N = t^{-N} D_N^1 - Σ_{i=1}^N t^{-i}` (VI (4.1)) this is `K ∘ E_{N+1} = E_N ∘ K`, the
   compatibility stated after VI (4.2), which the book derives from (4.2) instead.
3. With `e_{N+1}(λ) = t e_N(λ) + 1` for `ℓ(λ) ≤ N`, stability passes the equation from `N + 1`
   variables to `N` variables when `ℓ(λ) ≤ N` (`MacBook.eigen_down`), and from `N` to `N + 1`
   variables when `|λ| ≤ N` (`MacBook.eigen_up`): there the difference of the two sides is a
   symmetric polynomial of degree `|λ| ≤ N` in `N + 1` variables that vanishes at
   `x_{N+1} = 0`, hence is `0` (`MacBook.eq_zero_of_killHom_eq_zero`).
-/

open YoungDiagram SymFun MvPolynomial Finset

noncomputable section

namespace MacBook

variable {F : Type*} [Field F]

/-! ### Setting the last variable to `0` -/

/-- `K x_i = x_i` for `i ≤ N`, where `K` sets `x_{N+1} = 0`. -/
theorem killHom_X_castSucc (N : ℕ) (i : Fin N) :
    killHom (F := F) N (N + 1) (X (Fin.castSucc i)) = X i := by
  simp [killHom]

/-- `K x_{N+1} = 0`, where `K` sets `x_{N+1} = 0`. -/
theorem killHom_X_last (N : ℕ) : killHom (F := F) N (N + 1) (X (Fin.last N)) = 0 := by
  simp [killHom]

/-- Setting `x_{N+1} = 0` commutes with `T_{u, x_i}` for `i ≤ N`. -/
theorem killHom_shiftOp_castSucc (N : ℕ) (u : F) (i : Fin N) (p : MvPolynomial (Fin (N + 1)) F) :
    killHom N (N + 1) (shiftOp u {Fin.castSucc i} p) = shiftOp u {i} (killHom N (N + 1) p) := by
  have h : (killHom (F := F) N (N + 1)).comp (shiftOp u {Fin.castSucc i}) =
      (shiftOp u {i}).comp (killHom N (N + 1)) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have hne : Fin.last N ≠ Fin.castSucc i := (Fin.castSucc_lt_last i).ne'
      simp only [AlgHom.comp_apply, shiftOp_X, Finset.mem_singleton, hne, if_false,
        killHom_X_last, map_zero]
    · simp only [AlgHom.comp_apply, shiftOp_X, Finset.mem_singleton, Fin.castSucc_inj,
        killHom_X_castSucc]
      split_ifs <;> simp [killHom_X_castSucc]
  exact congrArg (fun φ : MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F => φ p) h

/-- Setting `x_{N+1} = 0` after `T_{u, x_{N+1}}` is setting `x_{N+1} = 0`. -/
theorem killHom_shiftOp_last (N : ℕ) (u : F) (p : MvPolynomial (Fin (N + 1)) F) :
    killHom N (N + 1) (shiftOp u {Fin.last N} p) = killHom N (N + 1) p := by
  have h : (killHom (F := F) N (N + 1)).comp (shiftOp u {Fin.last N}) = killHom N (N + 1) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [shiftOp_X, killHom_X_last]
    · have hne : Fin.castSucc k ≠ Fin.last N := (Fin.castSucc_lt_last k).ne
      simp only [AlgHom.comp_apply, shiftOp_X, Finset.mem_singleton, hne, if_false]
  exact congrArg (fun φ : MvPolynomial (Fin (N + 1)) F →ₐ[F] MvPolynomial (Fin N) F => φ p) h

/-- A product over `Ioi i` as a product over all `j` of `if i < j then g j else 1`. -/
theorem prod_Ioi_eq_prod_ite {M R : Type*} [CommMonoid R] [Fintype M] [LinearOrder M]
    [LocallyFiniteOrderTop M] (i : M) (g : M → R) :
    ∏ j ∈ Ioi i, g j = ∏ j, if i < j then g j else 1 := by
  rw [← Finset.prod_filter, Finset.filter_lt_eq_Ioi]

/-- `K a_δ^{(N+1)} = a_δ^{(N)} x_1 ⋯ x_N`, where `K` sets `x_{N+1} = 0`. -/
theorem killHom_vandermondeProd (N : ℕ) :
    killHom N (N + 1) (vandermondeProd (N + 1) F) = vandermondeProd N F * ∏ i : Fin N, X i := by
  simp only [vandermondeProd, prod_Ioi_eq_prod_ite, map_prod]
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j : Fin (N + 1), killHom (F := F) N (N + 1)
      (if Fin.last N < j then X (Fin.last N) - X j else 1) = 1 :=
    Finset.prod_eq_one fun j _ => by rw [if_neg (not_lt.2 (Fin.le_last j)), map_one]
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_castSucc, if_pos (Fin.castSucc_lt_last i), map_sub, killHom_X_castSucc,
    killHom_X_last, sub_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos (Fin.castSucc_lt_castSucc_iff.2 hij), if_pos hij, map_sub, killHom_X_castSucc,
      killHom_X_castSucc]
  · rw [if_neg (mt Fin.castSucc_lt_castSucc_iff.1 hij), if_neg hij, map_one]

/-- `T_{u, x_i} (x_1 ⋯ x_N) = u x_1 ⋯ x_N`. -/
theorem shiftOp_prod_X (N : ℕ) (u : F) (i : Fin N) :
    shiftOp u {i} (∏ j : Fin N, (X j : MvPolynomial (Fin N) F)) = C u * ∏ j : Fin N, X j := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (X j : MvPolynomial (Fin N) F)) (Finset.mem_univ i),
    shiftOp_X, if_pos (Finset.mem_singleton_self i), mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [shiftOp_X, if_neg (by simpa using Finset.ne_of_mem_erase hj)]

/-- The monomial `x_1 ⋯ x_N` is a nonzero polynomial in `N` variables over the field `F`. -/
theorem prod_X_ne_zero (N : ℕ) : (∏ j : Fin N, (X j : MvPolynomial (Fin N) F)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => X_ne_zero j

/-
Proof (Macdonald VI (3.4)$_1$, p. 315, and the compatibility stated after VI (4.2), p. 321).

Let $K$ be the substitution $x_{N+1}=0$ and $a^{(m)}=\prod_{1\le i<j\le m}(x_i-x_j)$. By
VI (3.4)$_1$,
\[ a^{(N+1)}\,D_{N+1}^1f=\sum_{i=1}^{N+1}\bigl(T_{t,x_i}a^{(N+1)}\bigr)\bigl(T_{q,x_i}f\bigr). \]
Apply $K$. Since $K a^{(N+1)}=a^{(N)}x_1\cdots x_N$, and $K$ commutes with $T_{u,x_i}$ for
$i\le N$ while $K\,T_{u,x_{N+1}}=K$,
\[ a^{(N)}x_1\cdots x_N\;K(D_{N+1}^1f)
   =\sum_{i=1}^{N}t\,x_1\cdots x_N\bigl(T_{t,x_i}a^{(N)}\bigr)\bigl(T_{q,x_i}Kf\bigr)
   +a^{(N)}x_1\cdots x_N\,Kf , \]
because $T_{t,x_i}(x_1\cdots x_N)=t\,x_1\cdots x_N$ for $i\le N$. The sum is
$t\,x_1\cdots x_N\,a^{(N)}D_N^1(Kf)$ by VI (3.4)$_1$ in $N$ variables. Cancel
$a^{(N)}x_1\cdots x_N\ne0$: $K(D_{N+1}^1f)=t\,D_N^1(Kf)+Kf$. With
$E_N=t^{-N}D_N^1-\sum_{i=1}^Nt^{-i}$ (VI (4.1)) this is $K\circ E_{N+1}=E_N\circ K$. The book
obtains this compatibility from VI (4.2). The Lean proof computes it from (3.4)$_1$ as above.
-/
/-- **Stability of `D^1`** (equivalent to the compatibility of `E_n` with `x_n = 0` stated after
Macdonald VI (4.2)). Let `K` set `x_{N+1} = 0`. For a symmetric polynomial `f` in `N + 1`
variables with `K f` symmetric, `K (D_{N+1}^1 f) = t D_N^1 (K f) + K f`. -/
theorem killHom_macD {N : ℕ} (q t : F) {f : MvPolynomial (Fin (N + 1)) F} (hf : f.IsSymmetric)
    (hKf : (killHom N (N + 1) f).IsSymmetric) :
    killHom N (N + 1) (macD (N + 1) 1 q t f) =
      t • macD N 1 q t (killHom N (N + 1) f) + killHom N (N + 1) f := by
  have h1 := congrArg (killHom N (N + 1))
    (macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (r := 1) (q := q) (t := t) hf)
  rw [map_mul, killHom_vandermondeProd, macDNum_one, map_sum, Fin.sum_univ_castSucc] at h1
  simp only [map_mul, killHom_shiftOp_castSucc, killHom_shiftOp_last, killHom_vandermondeProd,
    shiftOp_prod_X] at h1
  have h2 := macdonald1995_vi_eq_3_4_r_vandermonde_mul_macd (r := 1) (q := q) (t := t) hKf
  rw [macDNum_one] at h2
  have hsum : ∑ i : Fin N, shiftOp t {i} (vandermondeProd N F) *
      (C t * ∏ j : Fin N, (X j : MvPolynomial (Fin N) F)) *
        shiftOp q {i} (killHom N (N + 1) f) =
      C t * (∏ j : Fin N, (X j : MvPolynomial (Fin N) F)) * ∑ i : Fin N,
        shiftOp t {i} (vandermondeProd N F) * shiftOp q {i} (killHom N (N + 1) f) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, ← h2] at h1
  have hVe : vandermondeProd N F * ∏ j : Fin N, (X j : MvPolynomial (Fin N) F) ≠ 0 :=
    mul_ne_zero vandermondeProd_ne_zero (prod_X_ne_zero N)
  refine mul_left_cancel₀ hVe ?_
  rw [smul_eq_C_mul]
  linear_combination h1

/-! ### The eigenvalues in `N` and `N + 1` variables -/

/-- `e_{N+1}(λ) = t e_N(λ) + q^{λ_{N+1}}`, with `e_n(λ) = Σ_{i=1}^n q^{λ_i} t^{n-i}`. -/
theorem macEigen_succ (q t : F) (N : ℕ) (lam : YoungDiagram) :
    macEigen q t (N + 1) lam = t * macEigen q t N lam + q ^ lam.rowLen N := by
  unfold macEigen
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  simp only [Fin.coe_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show N - (i : ℕ) = N - 1 - i + 1 by omega, pow_succ]
  ring

/-- For `ℓ(λ) ≤ N`, `e_{N+1}(λ) = t e_N(λ) + 1`. -/
theorem macEigen_succ_of_length_le (q t : F) {N : ℕ} {lam : YoungDiagram}
    (hlen : lam.length ≤ N) : macEigen q t (N + 1) lam = t * macEigen q t N lam + 1 := by
  rw [macEigen_succ, rowLen_eq_zero_of_length_le hlen, pow_zero]

/-! ### Passing between `N` and `N + 1` variables -/

/-- **From `N + 1` to `N` variables.** Let `t ≠ 0` and `ℓ(λ) ≤ N`. If
`D_{N+1}^1 f(x_1, …, x_{N+1}) = e_{N+1}(λ) f(x_1, …, x_{N+1})`, then
`D_N^1 f(x_1, …, x_N) = e_N(λ) f(x_1, …, x_N)`. -/
theorem eigen_down {q t : F} (ht : t ≠ 0) {N : ℕ} {lam : YoungDiagram} (hlen : lam.length ≤ N)
    {f : SymFun F}
    (h : macD (N + 1) 1 q t (toPoly (N + 1) f) = macEigen q t (N + 1) lam • toPoly (N + 1) f) :
    macD N 1 q t (toPoly N f) = macEigen q t N lam • toPoly N f := by
  have hN : N ≤ N + 1 := Nat.le_succ N
  have hK : (killHom N (N + 1) (toPoly (N + 1) f)).IsSymmetric := by
    rw [killHom_toPoly hN]
    exact toPoly_isSymmetric _ f
  have h1 := congrArg (killHom N (N + 1)) h
  rw [killHom_macD q t (toPoly_isSymmetric _ f) hK, map_smul, killHom_toPoly hN,
    macEigen_succ_of_length_le q t hlen, add_smul, one_smul, add_left_inj, mul_smul] at h1
  exact smul_right_injective _ ht h1

/-- A symmetric polynomial `G` in `N + 1` variables, homogeneous of degree `d ≤ N`, with
`G(x_1, …, x_N, 0) = 0`, is `0`. -/
theorem eq_zero_of_killHom_eq_zero {N d : ℕ} {G : MvPolynomial (Fin (N + 1)) F}
    (hs : G.IsSymmetric) (hh : G.IsHomogeneous d) (hdN : d ≤ N) (hK : killHom N (N + 1) G = 0) :
    G = 0 := by
  ext α
  rw [coeff_zero]
  by_contra hα
  have hdeg : α.degree = d := by
    by_contra hne
    exact hα (hh.coeff_eq_zero hne)
  obtain ⟨i, hi⟩ : ∃ i, α i = 0 := by
    by_contra hall
    push_neg at hall
    have h1 : ∑ i : Fin (N + 1), (fun _ => (1 : ℕ)) i ≤ ∑ i, α i :=
      Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (hall i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      ← degree_eq_sum_univ, hdeg] at h1
    omega
  set σ := Equiv.swap i (Fin.last N) with hσ
  set β := α.mapDomain σ with hβ
  have hcβ : coeff β G = coeff α G := by
    rw [hβ]
    conv_lhs => rw [← hs σ]
    exact coeff_rename_mapDomain σ σ.injective G α
  have hβlast : β (Fin.last N) = 0 := by
    rw [hβ, show Fin.last N = σ i by rw [hσ, Equiv.swap_apply_left],
      Finsupp.mapDomain_apply σ.injective, hi]
  set β' : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => β (Fin.castSucc j) with hβ'
  have hN : N ≤ N + 1 := Nat.le_succ N
  have hmap : β'.mapDomain (Fin.castLE hN) = β := by
    ext k
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [hβlast, Finsupp.mapDomain_notin_range]
      rintro ⟨j, hj⟩
      exact (Fin.castSucc_lt_last j).ne (by rw [← hj]; rfl)
    · rw [show Fin.castSucc j = Fin.castLE hN j from rfl,
        Finsupp.mapDomain_apply (Fin.castLE_injective hN)]
      rfl
  have h2 := coeff_killHom hN G β'
  rw [hK, coeff_zero, hmap, hcβ] at h2
  exact hα h2.symm

/-- **From `N` to `N + 1` variables.** Let `f` be homogeneous of degree `d ≤ N` and
`ℓ(λ) ≤ N`. If `D_N^1 f(x_1, …, x_N) = e_N(λ) f(x_1, …, x_N)`, then
`D_{N+1}^1 f(x_1, …, x_{N+1}) = e_{N+1}(λ) f(x_1, …, x_{N+1})`. -/
theorem eigen_up {q t : F} {N d : ℕ} {lam : YoungDiagram} (hlen : lam.length ≤ N)
    {f : SymFun F} (hf : SymFun.IsHomogeneous f d) (hdN : d ≤ N)
    (h : macD N 1 q t (toPoly N f) = macEigen q t N lam • toPoly N f) :
    macD (N + 1) 1 q t (toPoly (N + 1) f) = macEigen q t (N + 1) lam • toPoly (N + 1) f := by
  have hN : N ≤ N + 1 := Nat.le_succ N
  have hsym := toPoly_isSymmetric (N + 1) f
  have hhom := isHomogeneous_toPoly (N + 1) hf
  refine sub_eq_zero.1 (eq_zero_of_killHom_eq_zero (d := d)
    ((macdonald1995_vi_sec_3_macd_preserves_symmetric hsym).sub (hsym.smul _))
    ((macdonald1995_vi_sec_3_macd_preserves_degree hsym hhom).sub ((mem_homogeneousSubmodule d _).1
      (Submodule.smul_mem _ (macEigen q t (N + 1) lam) ((mem_homogeneousSubmodule d _).2 hhom))))
    hdN ?_)
  rw [map_sub, killHom_macD q t hsym (by rw [killHom_toPoly hN]; exact toPoly_isSymmetric _ f),
    map_smul, killHom_toPoly hN, h, macEigen_succ_of_length_le q t hlen, add_smul, one_smul,
    mul_smul]
  abel

/-! ### Step 1: `|λ|` variables -/

/-- In `|λ|` variables, `D_{|λ|}^1 P_λ = e_{|λ|}(λ) P_λ`, for the family `P` of VI (4.7). -/
theorem macD_toPoly_P_size {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) :
    macD lam.size 1 macQ macT (toPoly lam.size (P lam)) =
      macEigen macQ macT lam.size lam • toPoly lam.size (P lam) := by
  obtain ⟨P', hP', hE⟩ := exists_isOrthoTriangular_eigen_of_operators
    (w := macWeight macQ macT) (E := macE macQ macT) (e := macEigen macQ macT)
    fun d => isTriangularSelfAdjoint_macE d fun μ hμ s hs =>
      macdonald1995_vi_eq_3_12_kernel_identity_r_1_g_basis (fun _ hr => macQ_pow_ne_one hr) macT_ne_zero μ hμ s hs
  have hPP : P = P' := macdonald1995_vi_eq_4_7_uniqueness hP hP'
  subst hPP
  rw [← toPoly_macE macQ macT (hP.homogeneous lam), hE lam, map_smul]

end MacBook

open MacBook

/-
Proof (Macdonald VI (4.15) for $r=1$, p. 324, with (3.4)--(3.10), (4.1)--(4.7)).

Write $e_n(\lambda)=\sum_{i=1}^nq^{\lambda_i}t^{n-i}$ (VI (3.10)).

Step 1, $n=d:=|\lambda|$. On $\Lambda^d$ the operator $E$ of VI (4.1)--(4.3), read through
$D_d^1$ in $d$ variables, is triangular on the $m_\mu$ with diagonal entries determined by
$e_d(\mu)$ (VI (3.7)--(3.10)), these are pairwise distinct, and $E$ is self-adjoint for
$\langle\ ,\ \rangle_{q,t}$ by the kernel identity VI (3.12) for $r=1$. As in the proof of
VI (4.7), such an operator has an orthogonal, unitriangular family of eigenvectors, and by the
uniqueness in VI (4.7) this family is $(P_\mu)_{|\mu|=d}$. So
$D_d^1P_\lambda(x_1,\dots,x_d)=e_d(\lambda)P_\lambda(x_1,\dots,x_d)$
(`MacBook.macD_toPoly_P_size`).

Step 2, from $N+1$ to $N$ variables when $\ell(\lambda)\le N$. Let $K$ set $x_{N+1}=0$. By
`MacBook.killHom_macD`, $K(D_{N+1}^1f)=t\,D_N^1(Kf)+Kf$, and
$e_{N+1}(\lambda)=t\,e_N(\lambda)+1$ for $\ell(\lambda)\le N$. Applying $K$ to the equation in
$N+1$ variables gives $t\,D_N^1P_\lambda+P_\lambda=(t\,e_N(\lambda)+1)P_\lambda$ in $N$
variables (`MacBook.eigen_down`).

Step 3, from $N$ to $N+1$ variables when $|\lambda|\le N$. The polynomial
$G=D_{N+1}^1P_\lambda-e_{N+1}(\lambda)P_\lambda$ in $N+1$ variables is symmetric, homogeneous
of degree $|\lambda|\le N$, and $KG=0$ by Step 2's computation and the equation in $N$
variables. A symmetric polynomial that vanishes at $x_{N+1}=0$ is divisible by
$x_1\cdots x_{N+1}$, so $G=0$ for reasons of degree (`MacBook.eigen_up`).

Steps 2 and 3 reach every $n\ge\ell(\lambda)$ from $n=d$. The book proves (4.15) for all $r$ at
once from the fact that the $D_n^r$ commute and are simultaneously diagonalized by the
$P_\lambda$. The Lean proof is for $r=1$ and uses the stability in the number of variables in
place of the scalar product in $n$ variables.
-/
/-- **Macdonald VI (4.15) for `r = 1`**, p. 324: in `n` variables, for `ℓ(λ) ≤ n`,
`D_n^1 P_λ = (Σ_{i=1}^n q^{λ_i} t^{n-i}) P_λ`. The hypothesis `macdonald1995_vi_eq_4_15_d1_eigenvalue` of
`MWPairFormProof.lean`, proved. -/
theorem macdonald1995_vi_eq_4_15_d1_eigenvalue_holds : macdonald1995_vi_eq_4_15_d1_eigenvalue := by
  intro P hP n lam hlen
  set d := lam.size with hd
  have h0 := macD_toPoly_P_size hP lam
  rw [← hd] at h0
  rcases le_total n d with hnd | hdn
  · have key : ∀ k, lam.length ≤ d - k →
        macD (d - k) 1 macQ macT (toPoly (d - k) (P lam)) =
          macEigen macQ macT (d - k) lam • toPoly (d - k) (P lam) := by
      intro k
      induction k with
      | zero => intro _; simpa using h0
      | succ k ih =>
        intro hk
        by_cases hkd : k + 1 ≤ d
        · have hk' : d - (k + 1) + 1 = d - k := by omega
          have h1 := ih (by omega)
          rw [← hk'] at h1
          exact eigen_down macT_ne_zero hk h1
        · rw [show d - (k + 1) = d - k by omega]
          exact ih (by omega)
    have h2 := key (d - n) (by rw [show d - (d - n) = n by omega]; exact hlen)
    rwa [show d - (d - n) = n by omega] at h2
  · have key : ∀ k, macD (d + k) 1 macQ macT (toPoly (d + k) (P lam)) =
        macEigen macQ macT (d + k) lam • toPoly (d + k) (P lam) := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [← add_assoc]
        exact eigen_up ((length_le_size lam).trans (Nat.le_add_right d k)) (hP.homogeneous lam)
          (Nat.le_add_right d k) ih
    have h2 := key (n - d)
    rwa [show d + (n - d) = n by omega] at h2
