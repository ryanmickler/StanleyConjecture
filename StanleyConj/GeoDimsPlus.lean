import StanleyConj.GeoPLemmas
import StanleyConj.GeoNLemmas
import StanleyConj.GeoZeroLocus

/-!
# Lemma `geo:lem:dims`, positive part

This file proves the positive part of Lemma `geo:lem:dims`, the bounds on the dimensions of
`𝒩 ∩ 𝕍⁺` and `𝒫 ∩ 𝕍'⁺`. On `𝕍⁺` the matrix `A` is lower triangular, `B` is strictly lower
triangular and, in `𝕍'`, `B_p = 0`.

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`window_nonnegativity.tex` (version of 5 December 2026), Lemma 6.1, and the draft, which is
`geo_section_draft.tex` (version of 5 December 2026, in the worktree
`subdivision-content-extraction-5ccead`), the draft section "Stanley non-negativity via geometry".

Notation of `GeoVarieties.lean`: `𝕍` has the coordinates `A_ij`, `B_ji` (the entries of two
`n × n` matrices `A`, `B`), `𝕍' = 𝕍 ⊕ ℂ` has one more coordinate `B_p`, and `𝕍⁺`, `𝕍'⁺` are
spanned by the positive coordinates (`isPlus`). The set
`𝒫̃ = {(A, B, B_p) : (A, B) ∈ 𝒩, B_p A = adj(B)}` contains `𝒫` (`PtildeSet`,
`zeroLocus_Pideal_subset`, `GeoPLemmas.lean`).

* `dim (𝒩 ∩ 𝕍⁺) ≤ C(n,2) + 1`;
* `dim (𝒫 ∩ 𝕍'⁺) ≤ C(n,2) + 1`, since `𝒫 ∩ 𝕍'⁺ ⊆ 𝒫̃ ∩ 𝕍'⁺ ⊆ (𝒩 ∩ 𝕍⁺) × {0}`.

Proof in the draft: the points with `A = 0` form a space of dimension `C(n,2)`. A point with
`A = uvᵀ ≠ 0` lies in the stratum of `(k, r)`, where `k` is the least index with `u_k ≠ 0` and
`r` the largest with `v_r ≠ 0`, and `r ≤ k`. On that stratum the equations `Bu = 0`,
`vᵀB = 0` solve `B_{jk}` (`j > k`) and `B_{ri}` (`i < r`), which gives a parametrization by an
open subset of an affine space of dimension `C(n,2) + 1` after the normalization `u_k = 1`. In
Lean: cover the zero set by the zero sets of the kernels of these parametrizations
(`krullDim_le_of_zeroLocus_subset`, `krullDim_ker_le`). The zero set of `idealPlus` is the set of
points whose extension by `0` on the negative coordinates lies in the zero set of the ideal.
-/

open MvPolynomial

namespace Geo

noncomputable section

/-! The helpers live in the namespace `Geo.DimsPlus`. -/

namespace DimsPlus

/-! ### Zero sets of `idealPlus` -/

section Split

variable {σ : Type*}

/-- The extension by `0` of a point of `𝕍⁺` to a point of `𝕍`. -/
def extZero (pos : σ → Bool) (y : PlusC pos → ℂ) : σ → ℂ :=
  fun m => if h : pos m = true then y ⟨m, h⟩ else 0

theorem eval_restrictPlus (pos : σ → Bool) (y : PlusC pos → ℂ) (p : MvPolynomial σ ℂ) :
    eval y (restrictPlus pos p) = eval (extZero pos y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restrictPlus]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, hp, restrictPlus, aeval_X, eval_X, extZero]
    congr 1
    split_ifs <;> simp

/-- A point of the zero set of `idealPlus pos I` extends by `0` to a point of the zero set
of `I`. -/
theorem extZero_mem_zeroLocus [Fintype σ] [DecidableEq σ] (pos : σ → Bool)
    {I : Ideal (MvPolynomial σ ℂ)} {y : PlusC pos → ℂ} (hy : y ∈ zeroLocus ℂ (idealPlus pos I)) :
    extZero pos y ∈ zeroLocus ℂ I := by
  intro p hp
  rw [aeval_eq_eval, ← eval_restrictPlus]
  exact hy _ (Ideal.mem_map_of_mem _ hp)

end Split

/-! ### Points in the image of a map to a ring with a map to `ℂ` -/

/-- If `ev ∘ φ` sends `X c` to `z c` for every coordinate `c`, then `z` lies in the zero set of
`ker φ`. -/
theorem mem_zeroLocus_ker {σ S : Type*} [CommRing S] [Algebra ℂ S]
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] S) (ev : S →+* ℂ) (hev : ∀ a : ℂ, ev (algebraMap ℂ S a) = a)
    (z : σ → ℂ) (hz : ∀ c, ev (φ (X c)) = z c) : z ∈ zeroLocus ℂ (RingHom.ker φ) := by
  have key : ev.comp (φ : MvPolynomial σ ℂ →+* S) = eval z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, eval_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, hev]
    · intro c
      simp [hz]
  intro p hp
  rw [aeval_eq_eval, ← key]
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [RingHom.mem_ker.mp hp, map_zero]

/-! ### The parameters -/

/-- The positions `(j, i)` with `i < j`, those of a strictly lower triangular matrix. -/
abbrev LPair (n : ℕ) := {p : Fin n × Fin n // p.2 < p.1}

/-- The parameters of a stratum: one for each position `(j, i)` with `i < j`, and one more. -/
abbrev Par (n : ℕ) := Option (LPair n)

theorem card_LPair (n : ℕ) : Fintype.card (LPair n) = n.choose 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ j : Fin n, (∑ i : Fin n, if i < j then 1 else 0) = (j : ℕ) := by
    intro j
    rw [← Finset.card_filter]
    have : Finset.filter (fun i : Fin n => i < j) Finset.univ = Finset.Iio j := by
      ext i; simp
    rw [this, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun j => j) n, Finset.sum_range_id, Nat.choose_two_right]

theorem card_Par (n : ℕ) : Fintype.card (Par n) = n.choose 2 + 1 := by
  rw [Fintype.card_option, card_LPair]

variable {n : ℕ}

/-! ### The parametrization of a stratum, over any commutative ring

On the stratum `(k, r)`, `r ≤ k`, the point is `(A, B)` with `A = uvᵀ`, `u_i = 0` for `i < k`,
`u_k = 1`, `v_j = 0` for `j > r`, `v_r ≠ 0`. The parameter at `(i, k)`, `i > k`, is `u_i`, the
parameter at `(r, j)`, `j < r`, is `v_j`, the extra parameter is `v_r`, and the parameter at any
other position `(j, i)`, `i < j`, is `B_ji`. The entries `B_jk`, `j > k`, and `B_ri`, `i < r`,
are solved from `Bu = 0` and `vᵀB = 0`. -/

section Generic

variable {R : Type*} [CommRing R]

/-- The parameter at the position `(j, i)` if `i < j`, and `0` otherwise. -/
def pmat (t : Par n → R) (j i : Fin n) : R :=
  if h : i < j then t (some ⟨(j, i), h⟩) else 0

/-- The vector `u` with `u_i = 0` for `i < k`, `u_k = 1`, and `u_i` the parameter at `(i, k)`
for `i > k`. -/
def uvec (k : Fin n) (t : Par n → R) (i : Fin n) : R :=
  if i < k then 0 else if i = k then 1 else pmat t i k

/-- The vector `v` with `v_j` the parameter at `(r, j)` for `j < r`, `v_r` the extra parameter,
and `v_j = 0` for `j > r`. -/
def vvec (r : Fin n) (t : Par n → R) (j : Fin n) : R :=
  if j < r then pmat t r j else if j = r then t none else 0

/-- The entry `(j, i)` of `B` on the stratum `(k, r)`, where `w` stands for `v_r⁻¹`. In column
`k` it is solved from `Bu = 0`, in row `r` from `vᵀB = 0`, and elsewhere it is the parameter at
`(j, i)`. -/
def bval (k r : Fin n) (t : Par n → R) (w : R) (j i : Fin n) : R :=
  if i = k then -∑ l, (if k < l then pmat t j l * uvec k t l else 0)
  else if j = r then -(w * ∑ l, (if l < r then vvec r t l * pmat t l i else 0))
  else pmat t j i

/-- The point of `𝕍` with parameters `t`. The index `none` is the stratum `A = 0`, with
`B_ji` the parameter at `(j, i)`. The index `some (k, r)` is the stratum `(k, r)`, with
`A = uvᵀ` and `B` given by `bval`. -/
def pval : Option (Fin n × Fin n) → (Par n → R) → R → NCoord n → R
  | none, _, _, .A _ _ => 0
  | none, t, _, .B j i => pmat t j i
  | some (k, r), t, _, .A i j => uvec k t i * vvec r t j
  | some (k, r), t, w, .B j i => bval k r t w j i

variable {S : Type*} [CommRing S] (f : R →+* S)

theorem map_pmat (t : Par n → R) (j i : Fin n) : f (pmat t j i) = pmat (f ∘ t) j i := by
  unfold pmat; split_ifs <;> simp

theorem map_uvec (k : Fin n) (t : Par n → R) (i : Fin n) :
    f (uvec k t i) = uvec k (f ∘ t) i := by
  unfold uvec; split_ifs <;> simp [map_pmat]

theorem map_vvec (r : Fin n) (t : Par n → R) (j : Fin n) :
    f (vvec r t j) = vvec r (f ∘ t) j := by
  unfold vvec; split_ifs <;> simp [map_pmat]

theorem map_bval (k r : Fin n) (t : Par n → R) (w : R) (j i : Fin n) :
    f (bval k r t w j i) = bval k r (f ∘ t) (f w) j i := by
  unfold bval
  split_ifs <;> simp [map_pmat, map_uvec, map_vvec, map_sum, apply_ite f]

theorem map_pval (o : Option (Fin n × Fin n)) (t : Par n → R) (w : R) (m : NCoord n) :
    f (pval o t w m) = pval o (f ∘ t) (f w) m := by
  rcases o with _ | ⟨k, r⟩ <;> cases m <;> simp [pval, map_pmat, map_uvec, map_vvec, map_bval]

end Generic

/-! ### The parametrizations as maps to `ℂ[y_1, …, y_d][v_r⁻¹]`, `d = C(n,2) + 1` -/

/-- The positive coordinates of `𝕍`. -/
abbrev PC (n : ℕ) := PlusC (fun m : NCoord n => isPlus m.toCoord)

/-- A numbering of the parameters. -/
def eP (n : ℕ) : Par n ≃ Fin (n.choose 2 + 1) := Fintype.equivFinOfCardEq (card_Par n)

/-- The extra parameter `v_r`, the one that is inverted. -/
def gPar (n : ℕ) : MvPolynomial (Fin (n.choose 2 + 1)) ℂ := X (eP n none)

theorem gPar_ne_zero : gPar n ≠ 0 := X_ne_zero _

/-- `ℂ[y_1, …, y_d][v_r⁻¹]`. -/
abbrev LocP (n : ℕ) := Localization.Away (gPar n)

/-- The parameters in `LocP n`. -/
def Tgen (n : ℕ) : Par n → LocP n :=
  fun p => algebraMap (MvPolynomial (Fin (n.choose 2 + 1)) ℂ) (LocP n) (X (eP n p))

/-- `v_r⁻¹` in `LocP n`. -/
def Wgen (n : ℕ) : LocP n := IsLocalization.Away.invSelf (gPar n)

/-- The parametrization of the stratum `o`, on the coordinates of `𝕍⁺`. -/
def phiS (o : Option (Fin n × Fin n)) : MvPolynomial (PC n) ℂ →ₐ[ℂ] LocP n :=
  aeval fun c => pval o (Tgen n) (Wgen n) c.1

/-- The point with parameters `t`, where `t none ≠ 0`, lies in the zero set of
`ker (phiS o)`. -/
theorem mem_zeroLocus_ker_phiS (o : Option (Fin n × Fin n)) (t : Par n → ℂ) (ht : t none ≠ 0)
    (z : PC n → ℂ) (hz : ∀ c : PC n, z c = pval o t (t none)⁻¹ c.1) :
    z ∈ zeroLocus ℂ (RingHom.ker (phiS o)) := by
  set tC : Fin (n.choose 2 + 1) → ℂ := fun i => t ((eP n).symm i)
  have hg : IsUnit (eval tC (gPar n)) := by simp [gPar, tC, ht]
  set ev : LocP n →+* ℂ := IsLocalization.Away.lift (gPar n) hg
  have hev1 : ∀ q, ev (algebraMap _ (LocP n) q) = eval tC q :=
    fun q => IsLocalization.Away.lift_eq _ hg q
  have hT : ev ∘ Tgen n = t := by
    funext p; simp [Tgen, hev1, tC]
  have hW : ev (Wgen n) = (t none)⁻¹ := by
    have h1 := congrArg ev (IsLocalization.Away.mul_invSelf (S := LocP n) (gPar n))
    rw [map_mul, map_one, hev1] at h1
    simp only [gPar, eval_X, tC, Equiv.symm_apply_apply] at h1
    exact eq_inv_of_mul_eq_one_right h1
  apply mem_zeroLocus_ker (phiS o) ev
  · intro a
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin (n.choose 2 + 1)) ℂ) (LocP n), hev1]
    simp
  · intro c
    rw [phiS, aeval_X, map_pval, hz, hT, hW]

/-! ### The strata of `𝒩 ∩ 𝕍⁺` -/

/-- A matrix of rank at most one is `uvᵀ`. -/
theorem exists_rank_one {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    (h : A.rank ≤ 1) : ∃ u v : m → ℂ, ∀ i j, A i j = u i * v j := by
  rw [Matrix.rank, finrank_le_one_iff] at h
  obtain ⟨v0, hv0⟩ := h
  choose c hc using fun j => hv0 ⟨A.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨fun i => (v0 : m → ℂ) i, c, fun i j => ?_⟩
  have := congrArg (fun w : LinearMap.range A.mulVecLin => (w : m → ℂ) i) (hc j)
  simp at this
  rw [← this, mul_comm]

theorem sum_split_low {f : Fin n → ℂ} {k : Fin n} (h : ∀ l, l < k → f l = 0) :
    ∑ l, f l = f k + ∑ l, (if k < l then f l else 0) := by
  have : ∀ l, f l = (if l = k then f k else 0) + (if k < l then f l else 0) := by
    intro l
    rcases lt_trichotomy l k with hl | hl | hl
    · simp [h l hl, hl.ne, not_lt.mpr hl.le]
    · subst hl; simp
    · simp [hl.ne', hl]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem sum_split_high {f : Fin n → ℂ} {r : Fin n} (h : ∀ l, r < l → f l = 0) :
    ∑ l, f l = f r + ∑ l, (if l < r then f l else 0) := by
  have : ∀ l, f l = (if l = r then f r else 0) + (if l < r then f l else 0) := by
    intro l
    rcases lt_trichotomy l r with hl | hl | hl
    · simp [hl.ne, hl]
    · subst hl; simp
    · simp [h l hl, hl.ne', not_lt.mpr hl.le]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Every point of `𝒩 ∩ 𝕍⁺` is the point of some stratum for some parameters `t` with
`t none ≠ 0`. For `A = 0` the stratum is `none`. For `A = uvᵀ ≠ 0` it is `(k, r)`, where `k` is
the least index with `u_k ≠ 0` and `r` the largest with `v_r ≠ 0`. -/
theorem exists_stratum (z : PC n → ℂ)
    (hz : extZero (fun m : NCoord n => isPlus m.toCoord) z ∈ Nset n) :
    ∃ o : Option (Fin n × Fin n), ∃ t : Par n → ℂ, t none ≠ 0 ∧
      ∀ c : PC n, z c = pval o t (t none)⁻¹ c.1 := by
  have hAlow : ∀ i j : Fin n, i < j →
      matA (extZero (fun m : NCoord n => isPlus m.toCoord) z) i j = 0 := by
    intro i j h
    simp [matA, extZero, isPlus, NCoord.toCoord, not_le.mpr h]
  have hBlow : ∀ j i : Fin n, j ≤ i →
      matB (extZero (fun m : NCoord n => isPlus m.toCoord) z) j i = 0 := by
    intro j i h
    simp [matB, extZero, isPlus, NCoord.toCoord, not_lt.mpr h]
  have hval : ∀ c : PC n, z c = extZero (fun m : NCoord n => isPlus m.toCoord) z c.1 := by
    rintro ⟨m, hm⟩
    simp [extZero, hm]
  set x := extZero (fun m : NCoord n => isPlus m.toCoord) z
  obtain ⟨hrank, hAB, hBA, -⟩ := hz
  by_cases hA0 : ∀ i j, matA x i j = 0
  · refine ⟨none, fun p => p.elim 1 (fun q => matB x q.1.1 q.1.2), one_ne_zero, ?_⟩
    rintro ⟨m, hm⟩
    rw [hval]
    cases m with
    | A i j => exact hA0 i j
    | B j i =>
      have hij : i < j := by simpa [isPlus, NCoord.toCoord] using hm
      simp [pval, pmat, hij, matB]
  push_neg at hA0
  obtain ⟨i0, j0, hij0⟩ := hA0
  obtain ⟨u, v, huv⟩ := exists_rank_one _ hrank
  obtain ⟨k, huk, hulow⟩ : ∃ k, u k ≠ 0 ∧ ∀ l, l < k → u l = 0 := by
    let s := Finset.univ.filter (fun i => u i ≠ 0)
    have hs : s.Nonempty := ⟨i0, by simp [s]; intro h; exact hij0 (by rw [huv, h, zero_mul])⟩
    refine ⟨s.min' hs, by simpa [s] using s.min'_mem hs, fun l hl => ?_⟩
    by_contra h
    exact absurd (s.min'_le l (by simp [s, h])) (not_le.mpr hl)
  obtain ⟨r, hvr, hvhigh⟩ : ∃ r, v r ≠ 0 ∧ ∀ l, r < l → v l = 0 := by
    let s := Finset.univ.filter (fun j => v j ≠ 0)
    have hs : s.Nonempty := ⟨j0, by simp [s]; intro h; exact hij0 (by rw [huv, h, mul_zero])⟩
    refine ⟨s.max' hs, by simpa [s] using s.max'_mem hs, fun l hl => ?_⟩
    by_contra h
    exact absurd (s.le_max' l (by simp [s, h])) (not_le.mpr hl)
  have hrk : r ≤ k := by
    by_contra h
    have := hAlow k r (not_le.mp h)
    rw [huv] at this
    exact mul_ne_zero huk hvr this
  -- normalize `u_k = 1`
  obtain ⟨u', v', hA, hu'k, hu'low, hv'high, hv'r⟩ : ∃ u' v' : Fin n → ℂ,
      (∀ i j, matA x i j = u' i * v' j) ∧ u' k = 1 ∧ (∀ l, l < k → u' l = 0) ∧
      (∀ l, r < l → v' l = 0) ∧ v' r ≠ 0 := by
    refine ⟨fun i => u i / u k, fun j => u k * v j, fun i j => ?_, div_self huk,
      fun l hl => by simp [hulow l hl], fun l hl => by simp [hvhigh l hl], mul_ne_zero huk hvr⟩
    rw [huv]; field_simp
  -- `BA = 0` gives `Bu = 0`, and `AB = 0` gives `vᵀB = 0`
  have hBu : ∀ j, ∑ l, matB x j l * u' l = 0 := by
    intro j
    have h := congrFun (congrFun hBA j) r
    rw [Matrix.mul_apply] at h
    simp only [hA, Matrix.zero_apply] at h
    have h2 : ∑ l, matB x j l * (u' l * v' r) = (∑ l, matB x j l * u' l) * v' r := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun l _ => by ring)
    rw [h2] at h
    exact (mul_eq_zero.mp h).resolve_right hv'r
  have hvB : ∀ i, ∑ l, v' l * matB x l i = 0 := by
    intro i
    have h := congrFun (congrFun hAB k) i
    rw [Matrix.mul_apply] at h
    simpa only [hA, hu'k, one_mul, Matrix.zero_apply] using h
  -- the parameters
  obtain ⟨t, htn, hts⟩ : ∃ t : Par n → ℂ, t none = v' r ∧ ∀ q : LPair n, t (some q) =
      if q.1.2 = k then u' q.1.1 else if q.1.1 = r then v' q.1.2 else matB x q.1.1 q.1.2 :=
    ⟨fun p => p.elim (v' r) (fun q =>
      if q.1.2 = k then u' q.1.1 else if q.1.1 = r then v' q.1.2 else matB x q.1.1 q.1.2),
      rfl, fun q => rfl⟩
  have hpm : ∀ j i, i ≠ k → j ≠ r → pmat t j i = matB x j i := by
    intro j i hik hjr
    unfold pmat
    split_ifs with h
    · simp [hts, hik, hjr]
    · exact (hBlow j i (not_lt.mp h)).symm
  have huvec : ∀ i, uvec k t i = u' i := by
    intro i
    unfold uvec
    split_ifs with h1 h2
    · exact (hu'low i h1).symm
    · rw [h2, hu'k]
    · have hki : k < i := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      simp [pmat, hki, hts]
  have hvvec : ∀ j, vvec r t j = v' j := by
    intro j
    unfold vvec
    split_ifs with h1 h2
    · have hjk : j ≠ k := (lt_of_lt_of_le h1 hrk).ne
      simp [pmat, h1, hts, hjk]
    · rw [h2, htn]
    · exact (hv'high j (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm
  refine ⟨some (k, r), t, htn ▸ hv'r, ?_⟩
  rintro ⟨m, hm⟩
  rw [hval]
  cases m with
  | A i j =>
    show matA x i j = uvec k t i * vvec r t j
    rw [hA, huvec, hvvec]
  | B j i =>
    have hij : i < j := by simpa [isPlus, NCoord.toCoord] using hm
    show matB x j i = bval k r t (t none)⁻¹ j i
    unfold bval
    split_ifs with h1 h2
    · -- column `k`, row `j > k`
      subst h1
      have hjr : j ≠ r := (lt_of_le_of_lt hrk hij).ne'
      have hsum : ∑ l, (if i < l then pmat t j l * uvec i t l else 0) =
          ∑ l, (if i < l then matB x j l * u' l else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        split_ifs with hl
        · rw [hpm j l hl.ne' hjr, huvec]
        · rfl
      rw [hsum]
      have h3 := sum_split_low (f := fun l => matB x j l * u' l) (k := i)
        (fun l hl => by simp [hu'low l hl])
      rw [hBu j, hu'k, mul_one] at h3
      linear_combination -h3
    · -- row `r`, column `i < r`
      subst h2
      have hsum : ∑ l, (if l < j then vvec j t l * pmat t l i else 0) =
          ∑ l, (if l < j then v' l * matB x l i else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        split_ifs with hl
        · rw [hvvec, hpm l i h1 hl.ne]
        · rfl
      rw [hsum, htn]
      have h3 := sum_split_high (f := fun l => v' l * matB x l i) (r := j)
        (fun l hl => by simp [hv'high l hl])
      rw [hvB i] at h3
      field_simp
      linear_combination -h3
    · exact (hpm j i h1 h2).symm

/-! ### The dimension bound -/

/-- If every point of the zero set of `I` is, after the change of coordinates `e`, a point of
`𝒩 ∩ 𝕍⁺`, then `dim ℂ[τ]/I ≤ C(n,2) + 1`. The zero set of `I` is covered by the zero sets of
the kernels of the maps `phiS o ∘ rename e`. -/
theorem krullDim_le_of_mem_Nplus {τ : Type*} [Fintype τ] [DecidableEq τ] (e : τ → PC n)
    (I : Ideal (MvPolynomial τ ℂ))
    (hI : ∀ y ∈ zeroLocus ℂ I, ∃ z : PC n → ℂ,
      extZero (fun m : NCoord n => isPlus m.toCoord) z ∈ Nset n ∧ y = z ∘ e) :
    krullDim I ≤ ((n.choose 2 + 1 : ℕ) : WithBot ℕ∞) := by
  apply krullDim_le_of_zeroLocus_subset I (Finset.univ : Finset (Option (Fin n × Fin n)))
    (fun o => RingHom.ker ((phiS o).comp (rename e)))
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hI y hy
    obtain ⟨o, t, ht, hzt⟩ := exists_stratum z hz
    have hmem := mem_zeroLocus_ker_phiS o t ht z hzt
    simp only [Set.mem_iUnion]
    refine ⟨o, Finset.mem_univ _, ?_⟩
    intro p hp
    rw [aeval_eq_eval, ← eval_rename]
    exact hmem _ hp
  · intro o _
    exact krullDim_ker_le _ (gPar n) gPar_ne_zero _

/-- The positive coordinates of `𝕍'` as the positive coordinates of `𝕍`. -/
def plusPN : PlusC (isPlus (n := n)) → PC n
  | ⟨.A i j, h⟩ => ⟨.A i j, h⟩
  | ⟨.B j i, h⟩ => ⟨.B j i, h⟩
  | ⟨.Bp, h⟩ => absurd h (by simp [isPlus])

end DimsPlus

open DimsPlus

variable {n : ℕ}

/-- For `n ≥ 2`, `dim (𝒩 ∩ 𝕍⁺) ≤ C(n,2) + 1`. -/
theorem dimN_plus (hn : 2 ≤ n) :
    krullDim (idealPlus (fun m : NCoord n => isPlus m.toCoord) (Nideal n)) ≤
      ((n.choose 2 + 1 : ℕ) : WithBot ℕ∞) := by
  apply krullDim_le_of_mem_Nplus (τ := PC n) id
  intro y hy
  refine ⟨y, ?_, rfl⟩
  rw [← zeroLocus_Nideal]
  exact extZero_mem_zeroLocus _ hy

/-- For `n ≥ 2`, `dim (𝒫 ∩ 𝕍'⁺) ≤ C(n,2) + 1`. A point of the zero set extends by `0` to a point of
`𝒫 ⊆ 𝒫̃`, whose `(A, B)` part lies in `𝒩 ∩ 𝕍⁺`. -/
theorem dimP_plus (hn : 2 ≤ n) :
    krullDim (idealPlus (isPlus (n := n)) (Pideal n)) ≤ ((n.choose 2 + 1 : ℕ) : WithBot ℕ∞) := by
  apply krullDim_le_of_mem_Nplus plusPN
  intro y hy
  refine ⟨fun c => y ⟨c.1.toCoord, c.2⟩, ?_, ?_⟩
  · exact (zeroLocus_Pideal_subset (extZero_mem_zeroLocus _ hy)).1
  · funext c
    rcases c with ⟨_ | _ | _, h⟩
    · rfl
    · rfl
    · simp [isPlus] at h

end

end Geo
