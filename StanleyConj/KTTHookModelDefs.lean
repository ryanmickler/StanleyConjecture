import StanleyConj.KTTDefs

/-!
# `KTT.HookModel`: the model of the chart of `ν = (2, 1^k)`, definitions

Defines the tuples `(e, p, a, b, t, ψ)` of the affine space `𝔸_P` and the model matrices `𝖸`, `𝖰`,
`𝖴` on the cells of `ν = (2, 1^k)`, with the pair of matrices `Xmod`, `Ymod` that a tuple gives.
They are the model of the chart of `ν` in `hook_model_algebraic.tex` (called the note below), for
`s = k + 2`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, ours, unpublished and not
refereed), Section 2.

The cells of `ν = (2, 1^k)` are numbered by `Fin (k + 2)`: the cell `(i, 0)`, with the monomial
`y^i`, has the index `i ≤ k`, and the cell `(0, 1)`, with the monomial `x`, has the index `k + 1`
(`cellEquiv`). A vector of `R^{k+2}` is written `toV φ c`: the coefficients of the polynomial `φ`
of degree at most `k` at the indices `i ≤ k` and `c` at the index `k + 1`; this is the vector
`[φ] + c e_x` of the note.

* `PVar k`: the coordinates `(e, p, a, b, t, ψ)` of the affine space `𝔸_P` of the note, with
  `p = (p_0, …, p_{k-1})` and `ψ = (ψ_0, …, ψ_k)`; `pP u`, `ψP u` are the polynomials
  `p(y) = Σ p_j y^j` and `ψ(y) = y^{k+1} + Σ ψ_i y^i`, and `dlt u = ψ(e) - b t` is `δ`.
* `dd e φ = (φ - φ(e))/(y - e)`, the polynomial `φ^1` of the note.
* `mkM f g f₀ g₀`: the matrix whose column of index `i ≤ k` is `toV (f y^i) (g y^i)` and whose
  last column is `toV f₀ g₀`.
* `Ym`, `Qm`, `Um`, `Uinv`: the matrices `𝖸`, `𝖰`, `𝖴`, `𝖴⁻¹` of the note (2.1) (`eq:model`), and
  `Xmod`, `Ymod` the matrices `𝖴⁻¹ (𝖰 + p(𝖸)) 𝖴` and `𝖴⁻¹ 𝖸 𝖴` of the note (2.7) (`eq:zeta`).
-/

open Polynomial

namespace UnionCorr

namespace KTT

namespace Hook

noncomputable section

/-- The coordinates `(e, p, a, b, t, ψ)` of the tuples of `union_correspondence_note.tex`, §6.1,
for `s = k + 2`:
`p = (p_0, …, p_{k-1})` and `ψ = (ψ_0, …, ψ_k)`. -/
inductive PVar (k : ℕ)
  | e
  | p (j : Fin k)
  | a
  | b
  | t
  | ψ (i : Fin (k + 1))
  deriving DecidableEq, Fintype

variable {R : Type*} [CommRing R] {k : ℕ}

/-! ## Polynomials of the tuple -/

/-- `p(y) = Σ_{j < k} p_j y^j`. -/
def pP (u : PVar k → R) : R[X] := ∑ j : Fin k, C (u (.p j)) * X ^ (j : ℕ)

/-- `ψ(y) = y^{k+1} + Σ_{i ≤ k} ψ_i y^i`. -/
def ψP (u : PVar k → R) : R[X] := X ^ (k + 1) + ∑ i : Fin (k + 1), C (u (.ψ i)) * X ^ (i : ℕ)

/-- `δ = ψ(e) - b t`. -/
def dlt (u : PVar k → R) : R := (ψP u).eval (u .e) - u .b * u .t

/-- The divided difference `φ^1 = (φ - φ(e))/(y - e)`. -/
def dd (e : R) (φ : R[X]) : R[X] := ((φ.comp (X + C e)).divX).comp (X - C e)

/-- `dd e` as a linear map. -/
def ddL (e : R) : R[X] →ₗ[R] R[X] where
  toFun := dd e
  map_add' φ ψ := by simp only [dd, add_comp, divX_add]
  map_smul' r φ := by
    simp only [dd, RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp]
    ext n
    simp [coeff_divX, coeff_C_mul]

/-! ## Vectors and matrices on the cells of `ν` -/

/-- The vector `[φ] + c e_x`: the coefficient of `y^i` of `φ` at the index `i ≤ k` and `c` at the
index `k + 1`. -/
def toV (φ : R[X]) (c : R) : Fin (k + 2) → R :=
  fun j => if (j : ℕ) < k + 1 then φ.coeff j else c

/-- The polynomial of the entries of `v` at the indices `i ≤ k`. -/
def ofV (v : Fin (k + 2) → R) : R[X] := ∑ i : Fin (k + 1), C (v i.castSucc) * X ^ (i : ℕ)

/-- The matrix with the column `toV (f y^i) (g y^i)` at the index `i ≤ k` and the column
`toV f₀ g₀` at the index `k + 1`. -/
def mkM (f : R[X] →ₗ[R] R[X]) (g : R[X] →ₗ[R] R) (f₀ : R[X]) (g₀ : R) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  Matrix.of fun r j =>
    if (j : ℕ) < k + 1 then toV (f (X ^ (j : ℕ))) (g (X ^ (j : ℕ))) r else toV f₀ g₀ r

/-! ## The model matrices -/

/-- `φ ↦ y φ - φ_k ψ`: the part on the cells `(i, 0)` of `𝖸 [φ]`. -/
def fY (u : PVar k → R) : R[X] →ₗ[R] R[X] :=
  LinearMap.mulLeft R (X : R[X]) - (lcoeff R k).smulRight (ψP u)

/-- `φ ↦ b φ_k`: the component `e_x` of `𝖸 [φ]`. -/
def gY (u : PVar k → R) : R[X] →ₗ[R] R := u .b • lcoeff R k

/-- **The matrix `𝖸`** (note (2.1)): `𝖸 e_i = e_{i+1}` for `i < k`, `𝖸 e_k = b e_x - [ψ - y^{k+1}]`,
`𝖸 e_x = e e_x + a b e_0`. -/
def Ym (u : PVar k → R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  mkM (fY u) (gY u) (C (u .a * u .b)) (u .e)

/-- **The matrix `𝖰`** (note (2.1)): `𝖰 [φ] = φ(e) e_x + a b [φ^1]`, `𝖰 e_x = t e_x + a [ψ^1]`. -/
def Qm (u : PVar k → R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  mkM ((u .a * u .b) • ddL (u .e)) (leval (u .e)) (C (u .a) * dd (u .e) (ψP u)) (u .t)

/-- **The matrix `𝖴`** (note (2.1)): `𝖴 [φ] = [φ]`, `𝖴 e_x = e_x + [p]`. -/
def Um (u : PVar k → R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  mkM LinearMap.id 0 (pP u) 1

/-- **The matrix `𝖴⁻¹`**: `𝖴⁻¹ [φ] = [φ]`, `𝖴⁻¹ e_x = e_x - [p]`. -/
def Uinv (u : PVar k → R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  mkM LinearMap.id 0 (-pP u) 1

/-- `X_ν(ζ(u)) = 𝖴⁻¹ (𝖰 + p(𝖸)) 𝖴` (note (2.7)). -/
def Xmod (u : PVar k → R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  Uinv u * (Qm u + aeval (Ym u) (pP u)) * Um u

/-- `Y_ν(ζ(u)) = 𝖴⁻¹ 𝖸 𝖴` (note (2.7)). -/
def Ymod (u : PVar k → R) : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
  Uinv u * Ym u * Um u

/-! ## The entries of `𝖸` -/

/-- The entry of `toV φ c` at the index `j` is the coefficient of `y^j` in `φ` for `j ≤ k`, and `c`
for `j = k + 1`. -/
theorem toV_apply (φ : R[X]) (c : R) (j : Fin (k + 2)) :
    toV φ c j = if (j : ℕ) < k + 1 then φ.coeff j else c := rfl

/-- The entry of `mkM f g f₀ g₀` in row `r` and column `j` is the entry `r` of
`toV (f y^j) (g y^j)` for `j ≤ k`, and the entry `r` of `toV f₀ g₀` for `j = k + 1`. -/
theorem mkM_apply (f : R[X] →ₗ[R] R[X]) (g : R[X] →ₗ[R] R) (f₀ : R[X]) (g₀ : R)
    (r j : Fin (k + 2)) :
    mkM f g f₀ g₀ r j =
      if (j : ℕ) < k + 1 then toV (f (X ^ (j : ℕ))) (g (X ^ (j : ℕ))) r else toV f₀ g₀ r := rfl

theorem coeff_ψP_lt (u : PVar k → R) (i : ℕ) (hi : i < k + 1) :
    (ψP u).coeff i = u (.ψ ⟨i, hi⟩) := by
  rw [ψP, coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro b _ hb
    rw [if_neg, mul_zero]
    intro h
    exact hb (Fin.ext h.symm)
  · simp

/-- **The entries of `𝖸`**, row `r`, column `j`: for `j < k` the column of `𝖸` is `e_{j+1}`, the
column `k` has `-ψ_r` in the rows `r ≤ k` and `b` in the row `k + 1`, and the column `k + 1` has
`a b` in the row `0`, `e` in the row `k + 1` and `0` elsewhere. -/
theorem Ym_apply (u : PVar k → R) (r j : Fin (k + 2)) :
    Ym u r j =
      if (j : ℕ) < k then (if (r : ℕ) = j + 1 then 1 else 0)
      else if (j : ℕ) = k then
        (if h : (r : ℕ) < k + 1 then -u (.ψ ⟨r, h⟩) else u .b)
      else
        (if (r : ℕ) = 0 then u .a * u .b else if (r : ℕ) = k + 1 then u .e else 0) := by
  have hr := r.isLt
  have hj := j.isLt
  rw [Ym, mkM_apply]
  simp only [fY, gY, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.smulRight_apply,
    lcoeff_apply, coeff_X_pow, LinearMap.smul_apply, smul_eq_mul, toV_apply, ← pow_succ']
  by_cases hjk : (j : ℕ) < k
  · have h1 : (j : ℕ) < k + 1 := by omega
    have h2 : ¬ k = (j : ℕ) := by omega
    simp only [h1, hjk, h2, if_true, if_false, zero_smul, sub_zero, mul_zero]
    by_cases hrk : (r : ℕ) < k + 1
    · simp only [hrk, if_true, coeff_X_pow]
    · have h3 : ¬ (r : ℕ) = j + 1 := by omega
      simp [hrk, h3]
  · by_cases hjk' : (j : ℕ) = k
    · have h1 : (j : ℕ) < k + 1 := by omega
      have h2 : (if k = (j : ℕ) then (1 : R) else 0) = 1 := if_pos hjk'.symm
      rw [if_pos h1, if_neg hjk, if_pos hjk', h2, one_smul, mul_one]
      by_cases hrk : (r : ℕ) < k + 1
      · have h3 : ¬ (r : ℕ) = j + 1 := by omega
        rw [if_pos hrk, dif_pos hrk, coeff_sub, coeff_X_pow, if_neg h3, zero_sub,
          coeff_ψP_lt u r hrk]
      · rw [if_neg hrk, dif_neg hrk]
    · have h1 : ¬ (j : ℕ) < k + 1 := by omega
      simp only [h1, hjk, hjk', if_false]
      by_cases hrk : (r : ℕ) < k + 1
      · have h3 : ¬ (r : ℕ) = k + 1 := by omega
        simp only [hrk, h3, if_true, if_false, coeff_C]
      · have h3 : (r : ℕ) = k + 1 := by omega
        have h4 : ¬ (r : ℕ) = 0 := by omega
        simp [hrk, h3, h4]

/-- For a ring homomorphism `f : R → S`, applying `f` to the entries of `𝖸(u)` gives `𝖸(f ∘ u)`,
the matrix `𝖸` of the tuple with coordinates `f(u)`. -/
theorem Ym_map {S : Type*} [CommRing S] (f : R →+* S) (u : PVar k → R) :
    (Ym u).map f = Ym (f ∘ u) := by
  ext r j
  rw [Matrix.map_apply, Ym_apply, Ym_apply]
  split_ifs <;> simp

end

end Hook

end KTT

end UnionCorr
