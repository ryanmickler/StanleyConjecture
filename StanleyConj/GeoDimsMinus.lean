import StanleyConj.GeoPLemmas
import StanleyConj.GeoNLemmas
import StanleyConj.GeoZeroLocus
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Sym.Card

/-!
# Lemma `geo:lem:dims`, negative part

This file proves the negative part of Lemma `geo:lem:dims`, the bounds on the dimensions of
`𝒩 ∩ 𝕍⁻` and `𝒫 ∩ 𝕍'⁻`. On `𝕍⁻` the matrix `A` is strictly upper triangular and `B` is upper
triangular. In `𝕍'` there is also the coordinate `B_p`.

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`window_nonnegativity.tex` (version of 5 December 2026), Lemma 6.1, and the draft, which is
`geo_section_draft.tex` (version of 5 December 2026, in the worktree
`subdivision-content-extraction-5ccead`), the draft section "Stanley non-negativity via geometry".

Notation of `GeoVarieties.lean`: `𝕍` has the coordinates `A_ij`, `B_ji` (the entries of two
`n × n` matrices `A`, `B`), `𝕍' = 𝕍 ⊕ ℂ` has one more coordinate `B_p`, and `𝕍⁻`, `𝕍'⁻` are
spanned by the negative coordinates (`isPlus`). The set
`𝒫̃ = {(A, B, B_p) : (A, B) ∈ 𝒩, B_p A = adj(B)}` contains `𝒫` (`PtildeSet`,
`zeroLocus_Pideal_subset`, `GeoPLemmas.lean`).

* `dim (𝒩 ∩ 𝕍⁻) ≤ C(n+1,2) - 1`;
* `dim (𝒫 ∩ 𝕍'⁻) ≤ C(n+1,2) - 1`, since `𝒫 ∩ 𝕍'⁻ ⊆ 𝒫̃ ∩ 𝕍'⁻`.

Proof in the draft. For `𝒩`: the points `(0, B)` with `B` upper triangular and `det B = 0` form a
set of dimension `C(n+1,2) - 1`, the union of the hyperplanes `B_mm = 0`. A point with
`A = uvᵀ ≠ 0` lies in the stratum of `(k, r)`, where `k` is the largest index with `u_k ≠ 0` and
`r` the least with `v_r ≠ 0`, and `k < r`. There the equations `Bu = 0`, `vᵀB = 0` solve
`B_{jk}` (`j ≤ k`) and `B_{ri}` (`i ≥ r`). For `𝒫̃`: over a point of `𝒩 ∩ 𝕍⁻` with `A ≠ 0`
the equation `B_p A = adj(B)` has at most one solution `B_p`. Over a point with `A = 0` it says
`rank B ≤ n - 2`, with `B_p` free. The upper triangular matrices of rank at most `n - 2` lie in
the union of the hyperplanes `B_mm = 0`, and in each hyperplane they form a proper closed subset,
since a general point of the hyperplane has rank `n - 1`. So they form a set of dimension at most
`C(n+1,2) - 2`. In Lean: cover the zero set by zero sets of kernels of parametrizations
(`krullDim_le_of_zeroLocus_subset`, `krullDim_ker_le`). Each parametrization has
`C(n+1,2) - 1` parameters, indexed by the upper triangular positions other than one diagonal
position (`DimsMinus.UTpos`). For `𝒫̃` with `A = 0` the Lean proof uses
`adj(B)_mm = ∏_{i ≠ m} B_ii` for upper triangular `B`: `adj(B) = 0` forces two zero diagonal
entries `B_mm = B_m'm' = 0`, and `B_p` is the parameter at `(m', m')`.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

namespace DimsMinus

/-! ## Zero sets and parametrizations -/

section General

variable {σ : Type*}

/-- The extension by `0` of a point of `𝕍⁻` to a point of `𝕍`. -/
def extMinus (pos : σ → Bool) (x : MinusC pos → ℂ) : σ → ℂ :=
  fun m => if h : pos m = false then x ⟨m, h⟩ else 0

/-- Evaluation at `x` after `restrictMinus` is evaluation at the extension of `x` by `0`. -/
theorem eval_restrictMinus (pos : σ → Bool) (x : MinusC pos → ℂ) (p : MvPolynomial σ ℂ) :
    eval x (restrictMinus pos p) = eval (extMinus pos x) p := by
  have h : (eval x).comp (restrictMinus pos).toRingHom = eval (extMinus pos x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [restrictMinus]
    · intro m
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        restrictMinus, aeval_X, eval_X, extMinus]
      split_ifs <;> simp
  exact RingHom.congr_fun h p

/-- The zero set of `idealMinus pos I` consists of the points of `𝕍⁻` whose extension by `0`
lies in the zero set of `I`. -/
theorem mem_zeroLocus_idealMinus (pos : σ → Bool) (I : Ideal (MvPolynomial σ ℂ))
    (x : MinusC pos → ℂ) :
    x ∈ zeroLocus ℂ (idealMinus pos I) ↔ extMinus pos x ∈ zeroLocus ℂ I := by
  constructor
  · intro hx p hp
    rw [aeval_eq_eval, ← eval_restrictMinus]
    exact hx _ (Ideal.mem_map_of_mem _ hp)
  · intro hx p hp
    have hle : idealMinus pos I ≤ RingHom.ker (eval x) := by
      refine Ideal.map_le_iff_le_comap.mpr fun q hq => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker, eval_restrictMinus]
      exact hx q hq
    exact hle hp

/-- If a ring map `ev : R → ℂ` that is the identity on `ℂ` sends `φ (X m)` to `x m` for every
`m`, then `x` lies in the zero set of `ker φ`. -/
theorem mem_zeroLocus_ker {R : Type*} [CommRing R] [Algebra ℂ R]
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] R) (ev : R →+* ℂ) (hev : ∀ c, ev (algebraMap ℂ R c) = c)
    (x : σ → ℂ) (hx : ∀ m, ev (φ (X m)) = x m) : x ∈ zeroLocus ℂ (RingHom.ker φ) := by
  intro p hp
  have h : ev.comp φ.toRingHom = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        eval_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hev]
    · intro m; simp [hx]
  rw [aeval_eq_eval, ← RingHom.congr_fun h p]
  simp [RingHom.mem_ker.mp hp]

end General

section Params

/-- The number `C(n+1,2) - 1` of parameters of each piece of the cover. -/
abbrev nPar (n : ℕ) : ℕ := (n + 1).choose 2 - 1

/-- The parameter ring `ℂ[y_1, …, y_{C(n+1,2)-1}]`. -/
abbrev ParRing (n : ℕ) := MvPolynomial (Fin (nPar n)) ℂ

/-- The positions `(j, i)` with `j ≤ i` other than `(m, m)`. They index the parameters. -/
abbrev UTpos (m : Fin n) := {p : Fin n × Fin n // p.1 ≤ p.2 ∧ p ≠ (m, m)}

/-- There are `C(n+1,2) - 1` such positions. -/
theorem card_UTpos (m : Fin n) : Fintype.card (UTpos m) = nPar n := by
  have h1 : Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = (n + 1).choose 2 := by
    rw [← Fintype.card_congr Sym2.sortEquiv, Sym2.card, Fintype.card_fin]
  rw [Fintype.card_subtype] at h1 ⊢
  have h2 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2 ∧ p ≠ (m, m)) =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2).erase (m, m) := by
    ext p; simp [and_comm]
  rw [h2, Finset.card_erase_of_mem (by simp), h1]

/-- An enumeration of `UTpos m`. -/
def eUT (m : Fin n) : UTpos m ≃ Fin (nPar n) := Fintype.equivFinOfCardEq (card_UTpos m)

/-- The parameter at the position `p`, and `0` at a position outside `UTpos m`. -/
def pvar (m : Fin n) (p : Fin n × Fin n) : ParRing n :=
  if h : p.1 ≤ p.2 ∧ p ≠ (m, m) then X (eUT m ⟨p, h⟩) else 0

/-- The point of the parameter space with the coordinate `val p` at the position `p`. -/
def yOf (m : Fin n) (val : Fin n × Fin n → ℂ) : Fin (nPar n) → ℂ :=
  fun i => val ((eUT m).symm i).1

theorem eval_pvar (m : Fin n) (val : Fin n × Fin n → ℂ)
    (hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (m, m)) → val p = 0) (p : Fin n × Fin n) :
    eval (yOf m val) (pvar m p) = val p := by
  unfold pvar
  split_ifs with h
  · simp [yOf]
  · simp [hval p h]

theorem pvar_ne_zero (m : Fin n) (p : Fin n × Fin n) (h : p.1 ≤ p.2 ∧ p ≠ (m, m)) :
    pvar m p ≠ 0 := by
  simp only [pvar, dif_pos h]
  exact X_ne_zero _

/-- Evaluation `ℂ[y][g⁻¹] → ℂ` at a point `y` with `g(y) ≠ 0`. -/
def evAt {d : ℕ} (g : MvPolynomial (Fin d) ℂ) (y : Fin d → ℂ) (hy : eval y g ≠ 0) :
    Localization.Away g →+* ℂ :=
  IsLocalization.Away.lift g (g := eval y) (isUnit_iff_ne_zero.mpr hy)

variable {d : ℕ} {g : MvPolynomial (Fin d) ℂ} {y : Fin d → ℂ} {hy : eval y g ≠ 0}

theorem evAt_algebraMap (q : MvPolynomial (Fin d) ℂ) :
    evAt g y hy (algebraMap _ _ q) = eval y q :=
  IsLocalization.Away.lift_eq _ _ _

theorem evAt_C (c : ℂ) : evAt g y hy (algebraMap ℂ _ c) = c := by
  rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin d) ℂ), evAt_algebraMap]
  simp

theorem evAt_invSelf :
    evAt g y hy (IsLocalization.Away.invSelf (S := Localization.Away g) g) = (eval y g)⁻¹ := by
  have h := congrArg (evAt g y hy) (IsLocalization.Away.mul_invSelf (S := Localization.Away g) g)
  rw [map_mul, evAt_algebraMap, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

end Params

section Formulas

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `u_i` on the stratum `(k, r)`: the parameter at `(i, k)` for `i < k`, `u_k = 1`, and
`u_i = 0` for `i > k`. -/
def sU (k : Fin n) (P : Fin n × Fin n → R) (i : Fin n) : R :=
  if i < k then P (i, k) else if i = k then 1 else 0

/-- `v_j` on the stratum `(k, r)`: the parameter at `(r, j)` for `j ≥ r`, and `v_j = 0` for
`j < r`. -/
def sV (r : Fin n) (P : Fin n × Fin n → R) (j : Fin n) : R :=
  if r ≤ j then P (r, j) else 0

/-- `A = u vᵀ` on the stratum `(k, r)`. -/
def sA (k r : Fin n) (P : Fin n × Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => sU k P i * sV r P j

/-- `B` on the stratum `(k, r)`, with `w = 1/v_r`. For `j ≤ i` the entry `B_ji` is
`-∑_{l<k} B_jl u_l` if `i = k` (the row `j` of `Bu = 0`), `-w ∑_{l>r} v_l B_li` if `j = r`
(the column `i` of `vᵀB = 0`), and the parameter at `(j, i)` otherwise. For `j > i` it is `0`. -/
def sB (k r : Fin n) (P : Fin n × Fin n → R) (w : R) : Matrix (Fin n) (Fin n) R :=
  fun j i => if j ≤ i then
      (if i = k then -∑ l, (if l < k then P (j, l) * P (l, k) else 0)
       else if j = r then -(w * ∑ l, (if r < l then P (r, l) * P (l, i) else 0))
       else P (j, i))
    else 0

theorem map_sA (f : R →+* S) (k r : Fin n) (P : Fin n × Fin n → R) (i j : Fin n) :
    f (sA k r P i j) = sA k r (f ∘ P) i j := by
  simp only [sA, sU, sV, map_mul]
  split_ifs <;> simp

theorem map_sB (f : R →+* S) (k r : Fin n) (P : Fin n × Fin n → R) (w : R) :
    f.mapMatrix (sB k r P w) = sB k r (f ∘ P) (f w) := by
  ext j i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, sB]
  split_ifs <;> simp [map_sum, apply_ite f]

/-- The values on the coordinates `A_ij`, `B_ji` of `𝕍` given by matrices `Aφ`, `Bφ`. -/
def assignN (Aφ Bφ : Matrix (Fin n) (Fin n) R) : NCoord n → R
  | .A i j => Aφ i j
  | .B j i => Bφ j i

/-- The values on the coordinates `A_ij`, `B_ji`, `B_p` of `𝕍'` given by matrices `Aφ`, `Bφ` and
an element `b`. -/
def assignP (Aφ Bφ : Matrix (Fin n) (Fin n) R) (b : R) : Coord n → R
  | .A i j => Aφ i j
  | .B j i => Bφ j i
  | .Bp => b

/-- The splitting of the coordinates of `𝕍` into positive and negative ones. -/
abbrev posN (n : ℕ) : NCoord n → Bool := fun m => isPlus m.toCoord

/-- The map `ℂ[𝕍⁻] → R` with `A_ij ↦ Aφ i j` and `B_ji ↦ Bφ j i`. -/
def phiN [Algebra ℂ R] (Aφ Bφ : Matrix (Fin n) (Fin n) R) :
    MvPolynomial (MinusC (posN n)) ℂ →ₐ[ℂ] R :=
  aeval fun m => assignN Aφ Bφ m.1

/-- The map `ℂ[𝕍'⁻] → R` with `A_ij ↦ Aφ i j`, `B_ji ↦ Bφ j i` and `B_p ↦ b`. -/
def phiP [Algebra ℂ R] (Aφ Bφ : Matrix (Fin n) (Fin n) R) (b : R) :
    MvPolynomial (MinusC (isPlus (n := n))) ℂ →ₐ[ℂ] R :=
  aeval fun m => assignP Aφ Bφ b m.1

theorem ev_phiN [Algebra ℂ R] (Aφ Bφ : Matrix (Fin n) (Fin n) R) (ev : R →+* ℂ)
    (x : MinusC (posN n) → ℂ)
    (hA : ∀ i j, i < j → ev (Aφ i j) = matA (extMinus _ x) i j)
    (hB : ∀ j i, j ≤ i → ev (Bφ j i) = matB (extMinus _ x) j i) (m : MinusC (posN n)) :
    ev (phiN Aφ Bφ (X m)) = x m := by
  obtain ⟨m, hm⟩ := m
  cases m with
  | A i j =>
    have hij : i < j := by simpa [posN, isPlus, NCoord.toCoord] using hm
    simp only [phiN, aeval_X, assignN]
    rw [hA i j hij]
    simp only [matA, extMinus, dif_pos hm]
  | B j i =>
    have hji : j ≤ i := by simpa [posN, isPlus, NCoord.toCoord] using hm
    simp only [phiN, aeval_X, assignN]
    rw [hB j i hji]
    simp only [matB, extMinus, dif_pos hm]

theorem ev_phiP [Algebra ℂ R] (Aφ Bφ : Matrix (Fin n) (Fin n) R) (b : R) (ev : R →+* ℂ)
    (x : MinusC (isPlus (n := n)) → ℂ)
    (hA : ∀ i j, i < j → ev (Aφ i j) = matAP (extMinus _ x) i j)
    (hB : ∀ j i, j ≤ i → ev (Bφ j i) = matBP (extMinus _ x) j i)
    (hb : ev b = extMinus _ x .Bp) (m : MinusC (isPlus (n := n))) :
    ev (phiP Aφ Bφ b (X m)) = x m := by
  obtain ⟨m, hm⟩ := m
  cases m with
  | A i j =>
    have hij : i < j := by simpa [isPlus] using hm
    simp only [phiP, aeval_X, assignP]
    rw [hA i j hij]
    simp only [matAP, extMinus, dif_pos hm]
  | B j i =>
    have hji : j ≤ i := by simpa [isPlus] using hm
    simp only [phiP, aeval_X, assignP]
    rw [hB j i hji]
    simp only [matBP, extMinus, dif_pos hm]
  | Bp =>
    simp only [phiP, aeval_X, assignP]
    rw [hb]
    simp only [extMinus, dif_pos hm]

theorem matA_extN (x : MinusC (posN n) → ℂ) (i j : Fin n) (h : j ≤ i) :
    matA (extMinus _ x) i j = 0 := by
  simp [matA, extMinus, posN, isPlus, NCoord.toCoord, h]

theorem matB_extN (x : MinusC (posN n) → ℂ) (j i : Fin n) (h : i < j) :
    matB (extMinus _ x) j i = 0 := by
  simp [matB, extMinus, posN, isPlus, NCoord.toCoord, h]

theorem matA_extP (x : MinusC (isPlus (n := n)) → ℂ) (i j : Fin n) (h : j ≤ i) :
    matAP (extMinus _ x) i j = 0 := by
  simp [matAP, extMinus, isPlus, h]

theorem matB_extP (x : MinusC (isPlus (n := n)) → ℂ) (j i : Fin n) (h : i < j) :
    matBP (extMinus _ x) j i = 0 := by
  simp [matBP, extMinus, isPlus, h]

end Formulas

section Complex

/-- The `2 × 2` minors of a matrix of rank at most one vanish. -/
theorem minor_eq_of_rank_le_one (A : Matrix (Fin n) (Fin n) ℂ) (h : A.rank ≤ 1)
    (i k j r : Fin n) : A i j * A k r = A i r * A k j := by
  by_contra hne
  set M : Matrix (Fin 2) (Fin 2) ℂ := A.submatrix ![i, k] ![j, r] with hMdef
  have hM : M = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix ![i, k] (Equiv.refl _) * A *
      (1 : Matrix (Fin n) (Fin n) ℂ).submatrix (Equiv.refl _) ![j, r] := by
    rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    rfl
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [hMdef, Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    intro h'
    exact hne (by linear_combination h')
  have h2 : M.rank = 2 := by
    rw [Matrix.rank_of_isUnit M
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))]
    simp
  have h3 : M.rank ≤ A.rank := by
    rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

/-- For `A ≠ 0` there are `k`, `r` with `A_kr ≠ 0`, the rows of index greater than `k` zero and
`A_kj = 0` for `j < r`. -/
theorem exists_stratum (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ≠ 0) :
    ∃ k r, A k r ≠ 0 ∧ (∀ i, k < i → ∀ j, A i j = 0) ∧ (∀ j, j < r → A k j = 0) := by
  classical
  have h0 : ∃ i j, A i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hA (Matrix.ext h)
  obtain ⟨i₀, j₀, h₀⟩ := h0
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => ∃ j, A i j ≠ 0) id ⟨i₀, by simpa using ⟨j₀, h₀⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨r, hr, hrmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun j => A k j ≠ 0) id
    (by obtain ⟨j, hj⟩ := hk; exact ⟨j, by simpa using hj⟩)
  refine ⟨k, r, by simpa using hr, fun i hi j => ?_, fun j hj => ?_⟩
  · by_contra hne
    exact absurd hi (not_lt.mpr (hkmax i (by simpa using ⟨j, hne⟩)))
  · by_contra hne
    exact absurd hj (not_lt.mpr (hrmin j (by simpa using hne)))

/-- The parameters of a point of the stratum `(k, r)`: `u_i = A_ir / A_kr` at `(i, k)`, `i < k`,
`v_j = A_kj` at `(r, j)`, `j ≥ r`, and `B_ji` at the other upper triangular positions. -/
def valS (A B : Matrix (Fin n) (Fin n) ℂ) (k r : Fin n) (p : Fin n × Fin n) : ℂ :=
  if p.1 ≤ p.2 ∧ p ≠ (k, k) then
    (if p.2 = k then A p.1 r / A k r else if p.1 = r then A k p.2 else B p.1 p.2)
  else 0

/-- Lemma "dims", `𝒩 ∩ 𝕍⁻`, stratum `(k, r)`: at the parameters `valS A B k r` the formulas
`sA`, `sB` give `A` and `B`. -/
theorem stratum_eqs (A B : Matrix (Fin n) (Fin n) ℂ)
    (hAu : ∀ i j, j ≤ i → A i j = 0) (hBu : ∀ j i, i < j → B j i = 0)
    (hrk : A.rank ≤ 1) (hAB : A * B = 0) (hBA : B * A = 0)
    (k r : Fin n) (hkr0 : A k r ≠ 0) (hk : ∀ i, k < i → ∀ j, A i j = 0)
    (hr : ∀ j, j < r → A k j = 0) :
    k < r ∧ (∀ i j, sA k r (valS A B k r) i j = A i j) ∧
      sB k r (valS A B k r) (A k r)⁻¹ = B := by
  have hkr : k < r := by
    by_contra h
    exact hkr0 (hAu k r (not_lt.mp h))
  have hu : ∀ i j, A i j = A i r / A k r * A k j := by
    intro i j
    have := minor_eq_of_rank_le_one A hrk i k j r
    field_simp
    linear_combination this
  have hV : ∀ j, sV r (valS A B k r) j = A k j := by
    intro j
    unfold sV valS
    by_cases hj : r ≤ j
    · have h1 : (r, j) ≠ (k, k) := by
        intro h; simp only [Prod.mk.injEq] at h; exact absurd h.1 (ne_of_gt hkr)
      have h2 : j ≠ k := ne_of_gt (lt_of_lt_of_le hkr hj)
      simp [hj, h1, h2]
    · rw [if_neg hj]
      exact (hr j (not_le.mp hj)).symm
  have hU : ∀ i, sU k (valS A B k r) i = A i r / A k r := by
    intro i
    unfold sU valS
    rcases lt_trichotomy i k with h | h | h
    · have h1 : (i, k) ≠ (k, k) := by
        intro h'; simp only [Prod.mk.injEq] at h'; exact absurd h'.1 (ne_of_lt h)
      simp [h, h.le, h1]
    · subst h; simp [hkr0]
    · rw [if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h), hk i h r, zero_div]
  refine ⟨hkr, fun i j => ?_, ?_⟩
  · simp only [sA, hU, hV]
    exact (hu i j).symm
  · have hv1 : ∀ j l, l < k → valS A B k r (j, l) = B j l := by
      intro j l hl
      unfold valS
      by_cases hjl : j ≤ l
      · have h1 : (j, l) ≠ (k, k) := by
          intro h; simp only [Prod.mk.injEq] at h; exact absurd h.2 (ne_of_lt hl)
        have h2 : j ≠ r := ne_of_lt (lt_of_le_of_lt hjl (hl.trans hkr))
        simp [hjl, h1, ne_of_lt hl, h2]
      · rw [if_neg (by tauto)]
        exact (hBu j l (not_le.mp hjl)).symm
    have hv2 : ∀ l, l < k → valS A B k r (l, k) = A l r / A k r := by
      intro l hl
      have h1 : (l, k) ≠ (k, k) := by
        intro h; simp only [Prod.mk.injEq] at h; exact absurd h.1 (ne_of_lt hl)
      simp [valS, hl.le, h1]
    have hv3 : ∀ l, r ≤ l → valS A B k r (r, l) = A k l := by
      intro l hl
      have := hV l
      simpa [sV, hl] using this
    have hv4 : ∀ l i, r < l → i ≠ k → valS A B k r (l, i) = B l i := by
      intro l i hl hi
      unfold valS
      by_cases hli : l ≤ i
      · have h1 : (l, i) ≠ (k, k) := by
          intro h; simp only [Prod.mk.injEq] at h; exact hi h.2
        simp [hli, h1, hi, ne_of_gt hl]
      · rw [if_neg (by tauto)]
        exact (hBu l i (not_le.mp hli)).symm
    ext j i
    unfold sB
    by_cases hji : j ≤ i
    · rw [if_pos hji]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl]
        have hsum : ∑ l, (if l < i then valS A B i r (j, l) * valS A B i r (l, i) else 0) =
            ∑ l, (if l < i then B j l * (A l r / A i r) else 0) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with hl
          · rw [hv1 j l hl, hv2 l hl]
          · rfl
        rw [hsum]
        have h1 : ∑ l, B j l * A l r = 0 := by
          have := congrFun (congrFun hBA j) r
          simpa [Matrix.mul_apply] using this
        have h2 : ∀ l, B j l * A l r =
            ((if l < i then B j l * (A l r / A i r) else 0) + (if l = i then B j l else 0)) *
              A i r := by
          intro l
          rcases lt_trichotomy l i with h | h | h
          · simp only [h, if_true, ne_of_lt h, if_false, add_zero]
            field_simp
          · subst h; simp
          · simp [not_lt.mpr h.le, ne_of_gt h, hk l h r]
        rw [Finset.sum_congr rfl (fun l _ => h2 l), ← Finset.sum_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h1
        have h3 := (mul_eq_zero.mp h1).resolve_right hkr0
        linear_combination -h3
      · rw [if_neg hik]
        by_cases hjr : j = r
        · subst hjr
          rw [if_pos rfl]
          have hsum : ∑ l, (if j < l then valS A B k j (j, l) * valS A B k j (l, i) else 0) =
              ∑ l, (if j < l then A k l * B l i else 0) := by
            refine Finset.sum_congr rfl fun l _ => ?_
            split_ifs with hl
            · rw [hv3 l hl.le, hv4 l i hl hik]
            · rfl
          rw [hsum]
          have h1 : ∑ l, A k l * B l i = 0 := by
            have := congrFun (congrFun hAB k) i
            simpa [Matrix.mul_apply] using this
          have h2 : ∀ l, A k l * B l i =
              (if j < l then A k l * B l i else 0) + (if l = j then A k l * B l i else 0) := by
            intro l
            rcases lt_trichotomy l j with h | h | h
            · simp [not_lt.mpr h.le, ne_of_lt h, hr l h]
            · subst h; simp
            · simp [h, ne_of_gt h]
          rw [Finset.sum_congr rfl (fun l _ => h2 l), Finset.sum_add_distrib,
            Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at h1
          field_simp
          linear_combination -h1
        · rw [if_neg hjr]
          have h1 : (j, i) ≠ (k, k) := by
            intro h; simp only [Prod.mk.injEq] at h; exact hik h.2
          simp [valS, hji, h1, hik, hjr]
    · rw [if_neg hji]
      exact (hBu j i (not_le.mp hji)).symm

/-- An upper triangular `B` with `det B = 0` has a zero diagonal entry. -/
theorem exists_diag_zero (B : Matrix (Fin n) (Fin n) ℂ) (hBu : ∀ j i, i < j → B j i = 0)
    (hdet : B.det = 0) : ∃ m, B m m = 0 := by
  rw [Matrix.det_of_upperTriangular (fun j i h => hBu j i h)] at hdet
  obtain ⟨m, -, hm⟩ := Finset.prod_eq_zero_iff.mp hdet
  exact ⟨m, hm⟩

/-- For upper triangular `B`, `adj(B)_mm = ∏_{i ≠ m} B_ii`. -/
theorem adjugate_diag_upper (B : Matrix (Fin n) (Fin n) ℂ) (hBu : ∀ j i, i < j → B j i = 0)
    (m : Fin n) : B.adjugate m m = ∏ i, (if i = m then 1 else B i i) := by
  rw [Matrix.adjugate_apply, Matrix.det_of_upperTriangular]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i = m
    · subst h; simp [Matrix.updateRow_self]
    · simp [Matrix.updateRow_ne h, h]
  · intro i j hij
    by_cases h : i = m
    · subst h; simp [Matrix.updateRow_self, Pi.single_apply, ne_of_lt (show j < i from hij)]
    · simp [Matrix.updateRow_ne h, hBu i j hij]

/-- An upper triangular `B` with `adj(B) = 0` has two zero diagonal entries: by
`adjugate_diag_upper`, for every `m` some `B_ii` with `i ≠ m` vanishes. -/
theorem exists_two_diag_zero (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℂ)
    (hBu : ∀ j i, i < j → B j i = 0) (hadj : B.adjugate = 0) :
    ∃ m m', m ≠ m' ∧ B m m = 0 ∧ B m' m' = 0 := by
  have key : ∀ m, ∃ i, i ≠ m ∧ B i i = 0 := by
    intro m
    have h := adjugate_diag_upper B hBu m
    rw [hadj, Matrix.zero_apply, eq_comm, Finset.prod_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    by_cases him : i = m
    · simp [him] at hi
    · exact ⟨i, him, by simpa [him] using hi⟩
  obtain ⟨m₁, -, h₁⟩ := key ⟨0, hn⟩
  obtain ⟨m₂, h₂₁, h₂⟩ := key m₁
  exact ⟨m₂, m₁, h₂₁, h₂, h₁⟩

/-- The parameters of a point `(0, B)` with `B_mm = 0`: the entries `B_ji`, `j ≤ i`,
`(j, i) ≠ (m, m)`. -/
def valH (B : Matrix (Fin n) (Fin n) ℂ) (m : Fin n) (p : Fin n × Fin n) : ℂ :=
  if p.1 ≤ p.2 ∧ p ≠ (m, m) then B p.1 p.2 else 0

/-- The parameters of a point `(0, B, b)` with `B_mm = B_m'm' = 0`: `b` at `(m', m')` and the
entries `B_ji` at the other upper triangular positions `(j, i) ≠ (m, m)`. -/
def valZ (B : Matrix (Fin n) (Fin n) ℂ) (b : ℂ) (m m' : Fin n) (p : Fin n × Fin n) : ℂ :=
  if p.1 ≤ p.2 ∧ p ≠ (m, m) then (if p = (m', m') then b else B p.1 p.2) else 0

theorem valS_rr (A B : Matrix (Fin n) (Fin n) ℂ) (k r : Fin n) (hkr : k < r) :
    valS A B k r (r, r) = A k r := by
  have h1 : (r, r) ≠ (k, k) := by
    intro h; simp only [Prod.mk.injEq] at h; exact (ne_of_gt hkr) h.1
  simp [valS, h1, ne_of_gt hkr]

end Complex

section Pieces

/-- The parameter at the position `p`, in `ℂ[y][g⁻¹]`. -/
def Pof (m : Fin n) (g : ParRing n) (p : Fin n × Fin n) : Localization.Away g :=
  algebraMap _ _ (pvar m p)

theorem evAt_Pof (m : Fin n) (val : Fin n × Fin n → ℂ)
    (hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (m, m)) → val p = 0) (g : ParRing n)
    (hy : eval (yOf m val) g ≠ 0) (p : Fin n × Fin n) :
    evAt g (yOf m val) hy (Pof m g p) = val p := by
  rw [Pof, evAt_algebraMap, eval_pvar m val hval]

/-- `g = v_r`, the parameter at `(r, r)`. -/
def gS (k r : Fin n) : ParRing n := pvar k (r, r)

/-- `1 / v_r`. -/
def wS (k r : Fin n) : Localization.Away (gS k r) :=
  IsLocalization.Away.invSelf (S := Localization.Away (gS k r)) (gS k r)

theorem gS_ne_zero (k r : Fin n) (h : k < r) : gS k r ≠ 0 :=
  pvar_ne_zero k (r, r) ⟨le_rfl, fun h' => by
    simp only [Prod.mk.injEq] at h'; exact (ne_of_gt h) h'.1⟩

/-- The parametrization of `{(0, B) : B_mm = 0}`. -/
def phiNH (m : Fin n) :
    MvPolynomial (MinusC (posN n)) ℂ →ₐ[ℂ] Localization.Away (1 : ParRing n) :=
  phiN 0 (fun j i => if j ≤ i then Pof m 1 (j, i) else 0)

/-- The parametrization `φ_{k,r}` of the stratum `(k, r)` of `𝒩 ∩ 𝕍⁻`. -/
def phiNS (k r : Fin n) :
    MvPolynomial (MinusC (posN n)) ℂ →ₐ[ℂ] Localization.Away (gS k r) :=
  phiN (sA k r (Pof k (gS k r))) (sB k r (Pof k (gS k r)) (wS k r))

/-- The parametrization of the stratum `(k, r)` of `𝒫̃ ∩ 𝕍'⁻`: `φ_{k,r}` with
`B_p = adj(B)_{kr} / v_r`. -/
def phiPS (k r : Fin n) :
    MvPolynomial (MinusC (isPlus (n := n))) ℂ →ₐ[ℂ] Localization.Away (gS k r) :=
  phiP (sA k r (Pof k (gS k r))) (sB k r (Pof k (gS k r)) (wS k r))
    ((sB k r (Pof k (gS k r)) (wS k r)).adjugate k r * wS k r)

/-- The parametrization of `{(0, B, B_p) : B_mm = B_m'm' = 0}`, with `B_p` the parameter at
`(m', m')`. -/
def phiPZ (m m' : Fin n) :
    MvPolynomial (MinusC (isPlus (n := n))) ℂ →ₐ[ℂ] Localization.Away (1 : ParRing n) :=
  phiP 0 (fun j i => if j ≤ i ∧ (j, i) ≠ (m', m') then Pof m 1 (j, i) else 0) (Pof m 1 (m', m'))

theorem krullDim_phiNH (m : Fin n) :
    krullDim (RingHom.ker (phiNH m)) ≤ ((nPar n : ℕ) : WithBot ℕ∞) :=
  krullDim_ker_le _ _ one_ne_zero _

theorem krullDim_phiNS (k r : Fin n) (h : k < r) :
    krullDim (RingHom.ker (phiNS k r)) ≤ ((nPar n : ℕ) : WithBot ℕ∞) :=
  krullDim_ker_le _ _ (gS_ne_zero k r h) _

theorem krullDim_phiPS (k r : Fin n) (h : k < r) :
    krullDim (RingHom.ker (phiPS k r)) ≤ ((nPar n : ℕ) : WithBot ℕ∞) :=
  krullDim_ker_le _ _ (gS_ne_zero k r h) _

theorem krullDim_phiPZ (m m' : Fin n) :
    krullDim (RingHom.ker (phiPZ m m')) ≤ ((nPar n : ℕ) : WithBot ℕ∞) :=
  krullDim_ker_le _ _ one_ne_zero _

theorem evAt_wS (k r : Fin n) (val : Fin n × Fin n → ℂ)
    (hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (k, k)) → val p = 0)
    (hy : eval (yOf k val) (gS k r) ≠ 0) : evAt _ _ hy (wS k r) = (val (r, r))⁻¹ := by
  rw [wS, evAt_invSelf, gS, eval_pvar k val hval]

/-- Evaluation of the stratum matrices at the parameters `val`. -/
theorem evS_eqs (k r : Fin n) (val : Fin n × Fin n → ℂ)
    (hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (k, k)) → val p = 0)
    (hy : eval (yOf k val) (gS k r) ≠ 0) :
    (∀ i j, evAt _ _ hy (sA k r (Pof k (gS k r)) i j) = sA k r val i j) ∧
      (evAt _ _ hy).mapMatrix (sB k r (Pof k (gS k r)) (wS k r)) =
        sB k r val (val (r, r))⁻¹ := by
  have hP : (evAt _ _ hy) ∘ Pof k (gS k r) = val :=
    funext fun p => evAt_Pof k val hval _ hy p
  refine ⟨fun i j => ?_, ?_⟩
  · rw [map_sA, hP]
  · rw [map_sB, hP, evAt_wS k r val hval hy]

/-- The points `(0, B)` of `𝒩 ∩ 𝕍⁻` with `B_mm = 0` lie in the zero set of `ker (phiNH m)`. -/
theorem mem_phiNH (x : MinusC (posN n) → ℂ) (hA : matA (extMinus _ x) = 0) (m : Fin n)
    (hm : matB (extMinus _ x) m m = 0) : x ∈ zeroLocus ℂ (RingHom.ker (phiNH m)) := by
  set B := matB (extMinus _ x) with hBdef
  have hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (m, m)) → valH B m p = 0 :=
    fun p hp => by simp only [valH, if_neg hp]
  have hy : eval (yOf m (valH B m)) (1 : ParRing n) ≠ 0 := by simp
  refine mem_zeroLocus_ker _ (evAt _ _ hy) (fun c => evAt_C c) x (ev_phiN _ _ _ x ?_ ?_)
  · intro i j _
    rw [hA]; simp
  · intro j i hji
    simp only [if_pos hji]
    rw [evAt_Pof m _ hval]
    by_cases h : (j, i) = (m, m)
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [valH, ne_eq, not_true_eq_false, and_false, if_false]
      exact hm.symm
    · simp [valH, hji, h, B]

/-- The points of the stratum `(k, r)` of `𝒩 ∩ 𝕍⁻` lie in the zero set of `ker (phiNS k r)`. -/
theorem mem_phiNS (x : MinusC (posN n) → ℂ) (k r : Fin n) (hkr : k < r)
    (hkr0 : matA (extMinus _ x) k r ≠ 0)
    (hAeq : ∀ i j, sA k r (valS (matA (extMinus _ x)) (matB (extMinus _ x)) k r) i j =
      matA (extMinus _ x) i j)
    (hBeq : sB k r (valS (matA (extMinus _ x)) (matB (extMinus _ x)) k r)
      (matA (extMinus _ x) k r)⁻¹ = matB (extMinus _ x)) :
    x ∈ zeroLocus ℂ (RingHom.ker (phiNS k r)) := by
  set A := matA (extMinus _ x)
  set B := matB (extMinus _ x)
  set val := valS A B k r
  have hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (k, k)) → val p = 0 :=
    fun p hp => by simp only [val, valS, if_neg hp]
  have hrr : val (r, r) = A k r := valS_rr A B k r hkr
  have hy : eval (yOf k val) (gS k r) ≠ 0 := by
    rw [gS, eval_pvar k val hval, hrr]; exact hkr0
  obtain ⟨hA', hB'⟩ := evS_eqs k r val hval hy
  refine mem_zeroLocus_ker _ (evAt _ _ hy) (fun c => evAt_C c) x (ev_phiN _ _ _ x ?_ ?_)
  · intro i j _
    rw [hA' i j, hAeq]
  · intro j i _
    have := congrFun (congrFun hB' j) i
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, hrr, hBeq]

/-- The points of `𝒫̃ ∩ 𝕍'⁻` over the stratum `(k, r)` lie in the zero set of
`ker (phiPS k r)`. -/
theorem mem_phiPS (x : MinusC (isPlus (n := n)) → ℂ) (k r : Fin n) (hkr : k < r)
    (hkr0 : matAP (extMinus _ x) k r ≠ 0)
    (hAeq : ∀ i j, sA k r (valS (matAP (extMinus _ x)) (matBP (extMinus _ x)) k r) i j =
      matAP (extMinus _ x) i j)
    (hBeq : sB k r (valS (matAP (extMinus _ x)) (matBP (extMinus _ x)) k r)
      (matAP (extMinus _ x) k r)⁻¹ = matBP (extMinus _ x))
    (hb : extMinus _ x .Bp • matAP (extMinus _ x) = (matBP (extMinus _ x)).adjugate) :
    x ∈ zeroLocus ℂ (RingHom.ker (phiPS k r)) := by
  set A := matAP (extMinus _ x)
  set B := matBP (extMinus _ x)
  set val := valS A B k r
  have hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (k, k)) → val p = 0 :=
    fun p hp => by simp only [val, valS, if_neg hp]
  have hrr : val (r, r) = A k r := valS_rr A B k r hkr
  have hy : eval (yOf k val) (gS k r) ≠ 0 := by
    rw [gS, eval_pvar k val hval, hrr]; exact hkr0
  obtain ⟨hA', hB'⟩ := evS_eqs k r val hval hy
  have hw := evAt_wS k r val hval hy
  rw [hrr] at hB' hw
  refine mem_zeroLocus_ker _ (evAt _ _ hy) (fun c => evAt_C c) x (ev_phiP _ _ _ _ x ?_ ?_ ?_)
  · intro i j _
    rw [hA' i j, hAeq]
  · intro j i _
    have := congrFun (congrFun hB' j) i
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, hBeq]
  · have hadj := congrFun (congrFun (RingHom.map_adjugate (evAt _ _ hy)
      (sB k r (Pof k (gS k r)) (wS k r))) k) r
    rw [RingHom.mapMatrix_apply, Matrix.map_apply] at hadj
    rw [map_mul, hadj, hw, hB', hBeq, ← hb, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      mul_inv_cancel₀ hkr0, mul_one]

/-- The points `(0, B, B_p)` of `𝒫̃ ∩ 𝕍'⁻` with `B_mm = B_m'm' = 0` lie in the zero set of
`ker (phiPZ m m')`. -/
theorem mem_phiPZ (x : MinusC (isPlus (n := n)) → ℂ) (hA : matAP (extMinus _ x) = 0)
    (m m' : Fin n) (hmm' : m ≠ m') (hm : matBP (extMinus _ x) m m = 0)
    (hm' : matBP (extMinus _ x) m' m' = 0) : x ∈ zeroLocus ℂ (RingHom.ker (phiPZ m m')) := by
  set B := matBP (extMinus _ x)
  set b := extMinus _ x .Bp
  set val := valZ B b m m'
  have hval : ∀ p : Fin n × Fin n, ¬ (p.1 ≤ p.2 ∧ p ≠ (m, m)) → val p = 0 :=
    fun p hp => by simp only [val, valZ, if_neg hp]
  have hy : eval (yOf m val) (1 : ParRing n) ≠ 0 := by simp
  refine mem_zeroLocus_ker _ (evAt _ _ hy) (fun c => evAt_C c) x (ev_phiP _ _ _ _ x ?_ ?_ ?_)
  · intro i j _
    rw [hA]; simp
  · intro j i hji
    by_cases h' : (j, i) = (m', m')
    · simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      simp only [ne_eq, not_true_eq_false, and_false, if_false, map_zero]
      exact hm'.symm
    · rw [if_pos ⟨hji, h'⟩, evAt_Pof m val hval]
      by_cases h : (j, i) = (m, m)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [val, valZ, ne_eq, not_true_eq_false, and_false, if_false]
        exact hm.symm
      · simp [val, valZ, hji, h, h', B]
  · rw [evAt_Pof m val hval]
    have h1 : (m', m') ≠ (m, m) := by
      intro h; simp only [Prod.mk.injEq] at h; exact hmm' h.1.symm
    simp [val, valZ, h1, b]

end Pieces

end DimsMinus

open DimsMinus

/-- For `n ≥ 2`, `dim (𝒩 ∩ 𝕍⁻) ≤ C(n+1,2) - 1`. The proof does not use `n ≥ 2`. -/
theorem dimN_minus (hn : 2 ≤ n) :
    krullDim (idealMinus (fun m : NCoord n => isPlus m.toCoord) (Nideal n)) ≤
      (((n + 1).choose 2 - 1 : ℕ) : WithBot ℕ∞) := by
  have _ := hn
  classical
  refine krullDim_le_of_zeroLocus_subset _
    (Finset.univ : Finset (Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}))
    (Sum.elim (fun m => RingHom.ker (phiNH m)) (fun p => RingHom.ker (phiNS p.1.1 p.1.2))) ?_ _ ?_
  · intro x hx
    rw [mem_zeroLocus_idealMinus, zeroLocus_Nideal] at hx
    obtain ⟨hrk, hAB, hBA, hdet⟩ := hx
    rw [Set.mem_iUnion₂]
    by_cases hA : matA (extMinus _ x) = 0
    · obtain ⟨m, hm⟩ := exists_diag_zero _ (matB_extN x) hdet
      exact ⟨Sum.inl m, Finset.mem_univ _, mem_phiNH x hA m hm⟩
    · obtain ⟨k, r, hkr0, hk, hr⟩ := exists_stratum _ hA
      obtain ⟨hkr, hAeq, hBeq⟩ :=
        stratum_eqs _ _ (matA_extN x) (matB_extN x) hrk hAB hBA k r hkr0 hk hr
      exact ⟨Sum.inr ⟨(k, r), hkr⟩, Finset.mem_univ _, mem_phiNS x k r hkr hkr0 hAeq hBeq⟩
  · rintro (m | ⟨⟨k, r⟩, hkr⟩) -
    · exact krullDim_phiNH m
    · exact krullDim_phiNS k r hkr

/-- For `n ≥ 2`, `dim (𝒫 ∩ 𝕍'⁻) ≤ C(n+1,2) - 1`. -/
theorem dimP_minus (hn : 2 ≤ n) :
    krullDim (idealMinus (isPlus (n := n)) (Pideal n)) ≤
      (((n + 1).choose 2 - 1 : ℕ) : WithBot ℕ∞) := by
  classical
  refine krullDim_le_of_zeroLocus_subset _
    (Finset.univ : Finset ({p : Fin n × Fin n // p.1 ≠ p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2}))
    (Sum.elim (fun p => RingHom.ker (phiPZ p.1.1 p.1.2))
      (fun p => RingHom.ker (phiPS p.1.1 p.1.2))) ?_ _ ?_
  · intro x hx
    rw [mem_zeroLocus_idealMinus] at hx
    obtain ⟨hN, hb⟩ := zeroLocus_Pideal_subset hx
    obtain ⟨hrk, hAB, hBA, -⟩ := hN
    change (matAP (extMinus _ x)).rank ≤ 1 at hrk
    change matAP (extMinus _ x) * matBP (extMinus _ x) = 0 at hAB
    change matBP (extMinus _ x) * matAP (extMinus _ x) = 0 at hBA
    rw [Set.mem_iUnion₂]
    by_cases hA : matAP (extMinus _ x) = 0
    · rw [hA, smul_zero] at hb
      obtain ⟨m, m', hmm', hm, hm'⟩ := exists_two_diag_zero (by omega) _ (matB_extP x) hb.symm
      exact ⟨Sum.inl ⟨(m, m'), hmm'⟩, Finset.mem_univ _, mem_phiPZ x hA m m' hmm' hm hm'⟩
    · obtain ⟨k, r, hkr0, hk, hr⟩ := exists_stratum _ hA
      obtain ⟨hkr, hAeq, hBeq⟩ :=
        stratum_eqs _ _ (matA_extP x) (matB_extP x) hrk hAB hBA k r hkr0 hk hr
      exact ⟨Sum.inr ⟨(k, r), hkr⟩, Finset.mem_univ _, mem_phiPS x k r hkr hkr0 hAeq hBeq hb⟩
  · rintro (⟨⟨m, m'⟩, h⟩ | ⟨⟨k, r⟩, hkr⟩) -
    · exact krullDim_phiPZ m m'
    · exact krullDim_phiPS k r hkr

end

end Geo
