import StanleyConj.GeoKWalls
import StanleyConj.GeoTwo
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# (KW1), (KW2): the lattice walls for the `K`-polynomials

The lattice walls of the `K`-polynomials of `𝒩` and `𝒫`: (KW1) `kwall_N_lattice` and (KW2)
`kwall_P_lattice` of `GeoKWalls.lean`. They are `stanley/hidden_structure_2/positivity_notes.md`
§17 (final, 6 December 2026), Proposition 17.3, (KW1) and (KW2), ours and unpublished, with the
proof by the graph of a polynomial map. Lemma 17.1 (`kPush_slice`) is applied at the coordinate
`A_ac` (`z_m = A_ac` is not in the prime ideal, because `(E_ac, 0) ∈ 𝒩` and
`(E_ac, 0, 0) ∈ 𝒫`). On the slice `A_ac = 1`, `A = u vᵀ` with `u_a = v_c = 1`, `Bu = 0`,
`vᵀB = 0`. The `n² - 1` free coordinates are `A_ic` (`i ≠ a`), `A_aj` (`j ≠ c`) and `B_ji`
(`j ≠ c`, `i ≠ a`); the others are
polynomials in them: `A_ij = A_ic A_aj`, `B_ja = -Σ_{i≠a} B_ji A_ic` (`j ≠ c`),
`B_ci = -Σ_{j≠c} A_aj B_ji` (`i ≠ a`), `B_ca = Σ_{i≠a, j≠c} A_aj B_ji A_ic`, and for `𝒫`
`B_p = adj(B)_ac`. These relations hold modulo the slice ideal (the minors, `(BA)_jc`, `(AB)_ai`
and `B_p A_ac - adj(B)_ac` lie in the ideal), so the map from the polynomial ring in the free
coordinates onto the slice ring is surjective. It is injective: an element of the slice ideal
vanishes at every `v` with `e_m + v` in the variety; for `𝒩` these are all graph points, for `𝒫`
they include the graph points with `adj(B)_ac ≠ 0`, a nonempty open subset, since `adj(B)_ac` is
`(-1)^{a+c}` times the determinant of the matrix of the free `B_ji`. Then `kPoly_ker_graph`.

## Proof in this file

The auxiliary definitions and lemmas are in the namespace `Geo.KWLattice`.

* `kSumAt_eq_of_graph`: `kSumAt` is the generating function of `kPush` (by
  `kPoly_support_finite`), and `kPush_slice` and `kPoly_ker_graph` give the product.
* `slice_eq_ker`: the slice ideal is the kernel of the map onto the free coordinates, given a map
  `G` from all coordinates to the polynomial ring of the free ones that sends `z_m` to `1`, a free
  coordinate to itself and the ideal to `0`, and that is inverse to the projection modulo the
  slice ideal.
* `G` is the generic point of the slice (`Ge`, `GP`): `A = u vᵀ` and
  `B = Q(v, e_c) M P(u, e_a)`, with `P`, `Q` of `GeoNLemmas.lean` and `M` the matrix of the free
  `B_kl` with `0` in row `c` and column `a` (`BF`), and for `𝒫` `B_p = adj(B)_ac`. By
  `adj P(u, e_a) = u e_aᵀ` and `adj Q(v, e_c) = e_c vᵀ`, `adj(B) = adj(M)_ac u vᵀ`
  (`adjugate_BF`).
* `G` sends the ideal to `0`. For `𝒩`, `G` factors through the parametrization `NParam.Phi`
  (`chiN_Phi`). For `𝒫`, `G` followed by the inclusion into the fraction field factors through
  `Pmap`, with `B_p ↦ adj(B)_ac` (`thetaL_Pmap`). This uses `det B = 0` (row `c` of `M` is `0`)
  and `adj(M)_ac ≠ 0` (`dP_ne_zero`, the sign of a transposition). In place of the open set of
  graph points, the injectivity uses these two ring maps.
* `G` is inverse to the projection modulo the slice ideal (`Ge_rel`, `GP_rel`): `graph_rel`
  derives `A = u vᵀ` and `B = Q(v, e_c) M P(u, e_a)` from the minors through `(a, c)`, `(BA)_jc`
  and `(AB)_ai`, and `B_p A_ac - adj(B)_ac` gives `B_p`.
* The `ρ`-degrees: `rhoW_eq` (degrees modulo `t_ac`), `adjugate_isWH` for `adj(B)_ac`. The
  positive homomorphism is `chiVal`. It is twice the homomorphism `γ′` given after Lemma 12.1 of
  `positivity_notes.md` for the lattice wall, when `row_i` is identified with `-z^r_i` and
  `col_j` with `z^c_j`.
-/

open MvPolynomial

namespace Geo

noncomputable section

variable {n : ℕ}

namespace KWLattice

open Matrix NParam

section Mat

variable {R : Type*} [CommRing R] (a c : Fin n)

/-- The vector `u` with `u_a = 1` and `u_i = A_ic` for `i ≠ a`. -/
def uF (xA : Fin n → Fin n → R) : Fin n → R := fun i => if i = a then 1 else xA i c

/-- The vector `v` with `v_c = 1` and `v_j = A_aj` for `j ≠ c`. -/
def vF (xA : Fin n → Fin n → R) : Fin n → R := fun j => if j = c then 1 else xA a j

/-- The matrix of the entries `B_kl` with `k ≠ c`, `l ≠ a`, and `0` in row `c` and column `a`. -/
def MF (xB : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun k l => if k ≠ c ∧ l ≠ a then xB k l else 0

/-- The matrix `B` of a point of the slice `A_ac = 1`: `Q(v, e_c) M P(u, e_a)`. -/
def BF (xA xB : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Qm (vF a c xA) (Pi.single c 1) * MF a c xB * Pm (uF a c xA) (Pi.single a 1)

variable {a c}

theorem uF_self (xA : Fin n → Fin n → R) : uF a c xA a = 1 := by simp [uF]

theorem vF_self (xA : Fin n → Fin n → R) : vF a c xA c = 1 := by simp [vF]

theorem Qm_single (v : Fin n → R) (hv : v c = 1) :
    Qm v (Pi.single c 1) = 1 - vecMulVec (Pi.single c 1) v := by
  rw [Qm, dotProduct_single, hv, mul_one, one_smul]

theorem Pm_single (u : Fin n → R) (hu : u a = 1) :
    Pm u (Pi.single a 1) = 1 - vecMulVec u (Pi.single a 1) := by
  rw [Pm, single_dotProduct, hu, mul_one, one_smul]

/-- `(Q(v, e_c) M P(u, e_a))_ji` for `u_a = v_c = 1`. -/
theorem QMP_apply (u v : Fin n → R) (M : Matrix (Fin n) (Fin n) R) (hu : u a = 1) (hv : v c = 1)
    (j i : Fin n) :
    (Qm v (Pi.single c 1) * M * Pm u (Pi.single a 1)) j i =
      M j i - (if i = a then (M *ᵥ u) j else 0) - (if j = c then (v ᵥ* M) i else 0) +
        (if j = c ∧ i = a then v ⬝ᵥ (M *ᵥ u) else 0) := by
  rw [Qm_single v hv, Pm_single u hu, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul',
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
    mul_vecMulVec', vecMulVec_mul', vecMul_vecMulVec', ← dotProduct_mulVec]
  simp only [Matrix.sub_apply, vecMulVec_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = c <;> by_cases hi : i = a <;> simp [hj, hi]
  · ring

/-- The entries of `B` on the slice: `B_ji = M_ji - [i = a] (M u)_j - [j = c] (vᵀ M)_i
+ [j = c, i = a] vᵀ M u`. -/
theorem BF_apply (xA xB : Fin n → Fin n → R) (j i : Fin n) :
    BF a c xA xB j i =
      MF a c xB j i - (if i = a then (MF a c xB *ᵥ uF a c xA) j else 0) -
        (if j = c then (vF a c xA ᵥ* MF a c xB) i else 0) +
        (if j = c ∧ i = a then vF a c xA ⬝ᵥ (MF a c xB *ᵥ uF a c xA) else 0) :=
  QMP_apply _ _ _ (uF_self xA) (vF_self xA) j i

/-- The free entries of `B` are the free coordinates. -/
theorem BF_free (xA xB : Fin n → Fin n → R) {j i : Fin n} (hj : j ≠ c) (hi : i ≠ a) :
    BF a c xA xB j i = xB j i := by
  rw [BF_apply]
  simp [hj, hi, MF]

theorem map_uF {T F : Type*} [CommRing T] [FunLike F R T] [RingHomClass F R T] (f : F)
    (xA : Fin n → Fin n → R) (i : Fin n) :
    f (uF a c xA i) = uF a c (fun i j => f (xA i j)) i := by
  by_cases h : i = a <;> simp [uF, h]

theorem map_vF {T F : Type*} [CommRing T] [FunLike F R T] [RingHomClass F R T] (f : F)
    (xA : Fin n → Fin n → R) (j : Fin n) :
    f (vF a c xA j) = vF a c (fun i j => f (xA i j)) j := by
  by_cases h : j = c <;> simp [vF, h]

theorem map_MF {T : Type*} [CommRing T] (f : R →+* T) (xB : Fin n → Fin n → R) :
    f.mapMatrix (MF a c xB) = MF a c (fun k l => f (xB k l)) := by
  ext k l
  by_cases h : k ≠ c ∧ l ≠ a <;> simp [MF, h]

theorem map_single {T : Type*} [CommRing T] (f : R →+* T) (b : Fin n) :
    (fun i => f ((Pi.single b 1 : Fin n → R) i)) = (Pi.single b 1 : Fin n → T) := by
  funext i
  by_cases h : i = b
  · subst h; simp
  · simp [Pi.single_apply, h]

/-- A ring homomorphism commutes with the construction of `B`. -/
theorem map_BF {T : Type*} [CommRing T] (f : R →+* T) (xA xB : Fin n → Fin n → R) :
    f.mapMatrix (BF a c xA xB) = BF a c (fun i j => f (xA i j)) (fun k l => f (xB k l)) := by
  rw [BF, BF, _root_.map_mul, _root_.map_mul, map_MF]
  congr 2
  · ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_Qm]
    congr 1
    · funext j; exact map_vF f xA j
    · exact map_single f c
  · ext l i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_Pm]
    congr 1
    · funext j; exact map_uF f xA j
    · exact map_single f a

theorem uF_congr {xA xA' : Fin n → Fin n → R} (h : ∀ i, i ≠ a → xA i c = xA' i c) :
    uF a c xA = uF a c xA' := by
  funext i
  by_cases hi : i = a <;> simp [uF, hi, h]

theorem vF_congr {xA xA' : Fin n → Fin n → R} (h : ∀ j, j ≠ c → xA a j = xA' a j) :
    vF a c xA = vF a c xA' := by
  funext j
  by_cases hj : j = c <;> simp [vF, hj, h]

theorem MF_congr {xB xB' : Fin n → Fin n → R} (h : ∀ k l, k ≠ c → l ≠ a → xB k l = xB' k l) :
    MF a c xB = MF a c xB' := by
  ext k l
  by_cases hkl : k ≠ c ∧ l ≠ a
  · simp [MF, hkl, h k l hkl.1 hkl.2]
  · simp [MF, hkl]

theorem BF_congr {xA xA' xB xB' : Fin n → Fin n → R} (hA : ∀ i, i ≠ a → xA i c = xA' i c)
    (hA' : ∀ j, j ≠ c → xA a j = xA' a j) (hB : ∀ k l, k ≠ c → l ≠ a → xB k l = xB' k l) :
    BF a c xA xB = BF a c xA' xB' := by
  rw [BF, BF, uF_congr hA, vF_congr hA', MF_congr hB]

theorem sum_ite_ne {f : Fin n → R} (b : Fin n) :
    ∑ l, (if l ≠ b then f l else 0) = ∑ l, f l - f b := by
  rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ b)]

/-- On the slice: if `Â_ac = 1`, the `2 × 2` minors through `(a, c)` vanish, `B̂ û = 0` and
`v̂ᵀ B̂ = 0` (`û`, `v̂` the column `c` and the row `a` of `Â`), then `Â = û v̂ᵀ` and
`B̂ = Q(v̂, e_c) M̂ P(û, e_a)`. -/
theorem graph_rel (Ah Bh : Fin n → Fin n → R) (h1 : Ah a c = 1)
    (hmin : ∀ i j, Ah i j = Ah i c * Ah a j) (hBu : ∀ j, ∑ l, Bh j l * Ah l c = 0)
    (hvB : ∀ i, ∑ k, Ah a k * Bh k i = 0) :
    (∀ i j, uF a c Ah i * vF a c Ah j = Ah i j) ∧ BF a c Ah Bh = Bh := by
  have hu : uF a c Ah = fun i => Ah i c := by
    funext i; by_cases hi : i = a
    · subst hi; simp [uF, h1]
    · simp [uF, hi]
  have hv : vF a c Ah = fun j => Ah a j := by
    funext j; by_cases hj : j = c
    · subst hj; simp [vF, h1]
    · simp [vF, hj]
  refine ⟨fun i j => by rw [hu, hv, hmin i j], ?_⟩
  have hMu : ∀ j, (MF a c Bh *ᵥ uF a c Ah) j = if j = c then 0 else -Bh j a := by
    intro j
    rw [hu]
    simp only [mulVec, dotProduct, MF]
    by_cases hj : j = c
    · simp [hj]
    · simp only [hj, ne_eq, not_false_eq_true, true_and, if_false, ite_mul, zero_mul]
      rw [sum_ite_ne (f := fun l => Bh j l * Ah l c) a, hBu, h1]
      ring
  have hvM : ∀ i, (vF a c Ah ᵥ* MF a c Bh) i = if i = a then 0 else -Bh c i := by
    intro i
    rw [hv]
    simp only [vecMul, dotProduct, MF]
    by_cases hi : i = a
    · simp [hi]
    · simp only [hi, ne_eq, not_false_eq_true, and_true, if_false, mul_ite, mul_zero]
      rw [sum_ite_ne (f := fun k => Ah a k * Bh k i) c, hvB, h1]
      ring
  have hvMu : vF a c Ah ⬝ᵥ (MF a c Bh *ᵥ uF a c Ah) = Bh c a := by
    simp only [dotProduct, hMu]
    rw [hv]
    simp only [mul_ite, mul_zero, mul_neg]
    have := sum_ite_ne (f := fun k => -(Ah a k * Bh k a)) c
    simp only [ite_not] at this ⊢
    rw [this, Finset.sum_neg_distrib, hvB, h1]
    ring
  ext j i
  rw [BF_apply, hvMu]
  by_cases hj : j = c <;> by_cases hi : i = a
  · subst hj; subst hi; simp [MF, hMu, hvM]
  · subst hj; simp [MF, hi, hvM]
  · subst hi; simp [MF, hj, hMu]
  · simp [MF, hj, hi]

/-- `adj(P(u, e_a)) = u e_aᵀ` when `u_a = 1`: `P(u, e_a) = D U` with `D = 1 - e_a e_aᵀ` and
`U = 1 - x e_aᵀ`, `x = u - e_a`, `x_a = 0`, so `adj U = U⁻¹ = 1 + x e_aᵀ` and
`adj D = e_a e_aᵀ`. -/
theorem adjugate_Pm_single (u : Fin n → R) (hu : u a = 1) :
    (Pm u (Pi.single a 1)).adjugate = vecMulVec u (Pi.single a 1) := by
  set x : Fin n → R := u - Pi.single a 1 with hxdef
  have hx : x a = 0 := by simp [hxdef, hu]
  set D : Matrix (Fin n) (Fin n) R := Matrix.diagonal (fun k => if k = a then 0 else 1) with hD
  set U : Matrix (Fin n) (Fin n) R := 1 - vecMulVec x (Pi.single a 1) with hU
  set U' : Matrix (Fin n) (Fin n) R := 1 + vecMulVec x (Pi.single a 1) with hU'
  have hDU : D * U = Pm u (Pi.single a 1) := by
    rw [Pm_single u hu]
    ext k l
    rw [hD, Matrix.diagonal_mul, hU]
    by_cases hk : k = a
    · subst hk
      by_cases hl : l = k
      · subst hl; simp [vecMulVec_apply, hu]
      · simp [vecMulVec_apply, hu, hl, Matrix.one_apply, Ne.symm hl]
    · simp [vecMulVec_apply, hk, hxdef, Pi.single_apply]
  have hUU' : U * U' = 1 := by
    rw [hU, hU', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      vecMulVec_mul', vecMul_vecMulVec', single_dotProduct, one_mul, hx, zero_smul,
      vecMulVec_zero', add_zero, add_sub_cancel_right]
  have hdetU : U.det = 1 := by
    have : U = 1 + Matrix.replicateCol Unit (-x) * Matrix.replicateRow Unit (Pi.single a (1 : R)) := by
      rw [← vecMulVec_eq, hU, sub_eq_add_neg]
      congr 1
      ext k l; simp [vecMulVec_apply]
    rw [this, det_one_add_replicateCol_mul_replicateRow, single_dotProduct, Pi.neg_apply, hx]
    simp
  have hadjU : U.adjugate = U' := by
    calc U.adjugate = U.adjugate * (U * U') := by rw [hUU', Matrix.mul_one]
      _ = (U.adjugate * U) * U' := by rw [Matrix.mul_assoc]
      _ = U' := by rw [adjugate_mul, hdetU, one_smul, Matrix.one_mul]
  have hadjD : D.adjugate = Matrix.diagonal (Pi.single a 1) := by
    rw [hD, adjugate_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hi : i = a
    · subst hi
      rw [Pi.single_eq_same]
      exact Finset.prod_eq_one fun j hj => by simp [Finset.ne_of_mem_erase hj]
    · rw [Pi.single_eq_of_ne hi]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ a⟩) (by simp)
  rw [← hDU, adjugate_mul_distrib, hadjU, hadjD]
  ext i j
  rw [Matrix.mul_diagonal, hU']
  by_cases hj : j = a
  · subst hj
    by_cases hi : i = j
    · subst hi; simp [vecMulVec_apply, hx, hu]
    · simp [vecMulVec_apply, hi, hxdef, Matrix.one_apply]
  · simp [vecMulVec_apply, hj]

theorem transpose_vecMulVec' (x y : Fin n → R) : (vecMulVec x y)ᵀ = vecMulVec y x := by
  ext i j; simp [vecMulVec_apply, mul_comm]

/-- `adj(Q(v, e_c)) = e_c vᵀ` when `v_c = 1`, by transposition. -/
theorem adjugate_Qm_single (v : Fin n → R) (hv : v c = 1) :
    (Qm v (Pi.single c 1)).adjugate = vecMulVec (Pi.single c 1) v := by
  have h : Qm v (Pi.single c 1) = (Pm v (Pi.single c 1))ᵀ := by
    rw [Qm, Pm, transpose_sub, transpose_smul, transpose_one, transpose_vecMulVec',
      dotProduct_comm]
  rw [h, ← adjugate_transpose, adjugate_Pm_single v hv, transpose_vecMulVec']

/-- `adj(B) = adj(M)_ac u vᵀ` on the slice. -/
theorem adjugate_BF (xA xB : Fin n → Fin n → R) :
    (BF a c xA xB).adjugate =
      (MF a c xB).adjugate a c • vecMulVec (uF a c xA) (vF a c xA) := by
  rw [BF, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_Pm_single _ (uF_self xA),
    adjugate_Qm_single _ (vF_self xA), mul_vecMulVec', vecMulVec_mul', vecMul_vecMulVec',
    single_dotProduct, one_mul, mulVec_single]
  ext i j
  simp [vecMulVec_apply, mul_left_comm]

theorem det_BF (xA xB : Fin n → Fin n → R) : (BF a c xA xB).det = 0 := by
  rw [BF, det_mul, det_mul, det_eq_zero_of_row_eq_zero (A := MF a c xB) c (fun l => by simp [MF])]
  ring

end Mat

section Hom

variable {F : Type*} (wF : F → Wt n)

/-- A polynomial that is `wF`-homogeneous of degree `d` is homogeneous of every degree `d'` equal
to `d`. -/
theorem isWH_congr {φ : MvPolynomial F ℂ} {d d' : Wt n} (h : IsWeightedHomogeneous wF φ d)
    (e : d = d') : IsWeightedHomogeneous wF φ d' :=
  e ▸ h

theorem isWH_zsmul {φ : MvPolynomial F ℂ} {d : Wt n} (h : IsWeightedHomogeneous wF φ d) (k : ℤ) :
    IsWeightedHomogeneous wF (k • φ) d :=
  (mem_weightedHomogeneousSubmodule ℂ wF d _).mp
    (zsmul_mem ((mem_weightedHomogeneousSubmodule ℂ wF d _).mpr h) k)

/-- The difference of two polynomials that are `wF`-homogeneous of degree `d` is `wF`-homogeneous of
degree `d`. -/
theorem isWH_sub {φ ψ : MvPolynomial F ℂ} {d : Wt n} (hφ : IsWeightedHomogeneous wF φ d)
    (hψ : IsWeightedHomogeneous wF ψ d) : IsWeightedHomogeneous wF (φ - ψ) d :=
  (weightedHomogeneousSubmodule ℂ wF d).sub_mem hφ hψ

/-- The negative of a polynomial that is `wF`-homogeneous of degree `d` is `wF`-homogeneous of
degree `d`. -/
theorem isWH_neg {φ : MvPolynomial F ℂ} {d : Wt n} (hφ : IsWeightedHomogeneous wF φ d) :
    IsWeightedHomogeneous wF (-φ) d :=
  (weightedHomogeneousSubmodule ℂ wF d).neg_mem hφ

/-- A determinant is homogeneous when the entry `(k, l)` is homogeneous of degree `r k + s l`. -/
theorem det_isWH (N : Matrix (Fin n) (Fin n) (MvPolynomial F ℂ)) (r s : Fin n → Wt n)
    (h : ∀ k l, IsWeightedHomogeneous wF (N k l) (r k + s l)) :
    IsWeightedHomogeneous wF N.det (∑ k, r k + ∑ l, s l) := by
  rw [det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def]
  refine isWH_zsmul wF (isWH_congr wF (IsWeightedHomogeneous.prod _ _ _
    fun i _ => h (σ i) i) ?_) _
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ r]

/-- The entry `(i, j)` of the adjugate of such a matrix has degree
`∑_{k ≠ j} r k + ∑_{l ≠ i} s l`. -/
theorem adjugate_isWH (N : Matrix (Fin n) (Fin n) (MvPolynomial F ℂ)) (r s : Fin n → Wt n)
    (h : ∀ k l, IsWeightedHomogeneous wF (N k l) (r k + s l)) (i j : Fin n) :
    IsWeightedHomogeneous wF (N.adjugate i j)
      (∑ k ∈ Finset.univ.erase j, r k + ∑ l ∈ Finset.univ.erase i, s l) := by
  rw [adjugate_apply]
  refine isWH_congr wF (det_isWH wF _ (Function.update r j (-s i)) s fun k l => ?_) ?_
  · rw [updateRow_apply]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, Function.update_self]
      by_cases hl : l = i
      · subst hl
        rw [Pi.single_eq_same, neg_add_cancel]
        exact isWeightedHomogeneous_one ℂ wF
      · rw [Pi.single_eq_of_ne hl]
        exact isWeightedHomogeneous_zero ℂ wF _
    · rw [if_neg hk, Function.update_of_ne hk]
      exact h k l
  · rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      ← Finset.add_sum_erase _ s (Finset.mem_univ i)]
    abel

end Hom

/-- The homomorphism `ρ = projW (t_ac) (col_c)`, "modulo `t_ac`". -/
abbrev rhoW (a c : Fin n) : Wt n →+ Wt n := projW (tt a c) (.col c)

theorem rhoW_apply (a c : Fin n) (x : Wt n) : rhoW a c x = x - x (.col c) • tt a c := rfl

theorem tt_col_self (a c : Fin n) : tt a c (.col c) = 1 := by
  simp [tt, row, col, Finsupp.single_apply]

theorem rhoW_tt_self (a c : Fin n) : rhoW a c (tt a c) = 0 := by
  rw [rhoW_apply, tt_col_self, one_smul, sub_self]

/-- If `x = y + k t_ac` for an integer `k`, then `ρ x = ρ y` for the homomorphism `ρ = rhoW a c`
(the reduction modulo `t_ac`). -/
theorem rhoW_eq (a c : Fin n) {x y : Wt n} (k : ℤ) (h : x = y + k • tt a c) :
    rhoW a c x = rhoW a c y := by
  rw [h, map_add, map_zsmul, rhoW_tt_self, smul_zero, add_zero]

section HomGraph

variable {F : Type*} (wF : F → Wt n) {a c : Fin n} {xA xB : Fin n → Fin n → MvPolynomial F ℂ}
  (hA : ∀ i j, IsWeightedHomogeneous wF (xA i j) (rhoW a c (tt i j)))
  (hB : ∀ k l, IsWeightedHomogeneous wF (xB k l) (rhoW a c (bet - tt l k)))
include hA

theorem uF_isWH (i : Fin n) : IsWeightedHomogeneous wF (uF a c xA i) (rhoW a c (tt i c)) := by
  by_cases hi : i = a
  · subst hi
    rw [uF_self, rhoW_tt_self]
    exact isWeightedHomogeneous_one ℂ wF
  · rw [uF, if_neg hi]
    exact hA i c

theorem vF_isWH (j : Fin n) : IsWeightedHomogeneous wF (vF a c xA j) (rhoW a c (tt a j)) := by
  by_cases hj : j = c
  · subst hj
    rw [vF_self, rhoW_tt_self]
    exact isWeightedHomogeneous_one ℂ wF
  · rw [vF, if_neg hj]
    exact hA a j

theorem uv_isWH (i j : Fin n) :
    IsWeightedHomogeneous wF (uF a c xA i * vF a c xA j) (rhoW a c (tt i j)) :=
  isWH_congr wF ((uF_isWH wF hA i).mul (vF_isWH wF hA j)) (by
    rw [← map_add]
    exact rhoW_eq _ _ 1 (by simp only [tt, one_smul]; abel))

omit hA in
include hB in
theorem MF_isWH (k l : Fin n) :
    IsWeightedHomogeneous wF (MF a c xB k l) (rhoW a c (bet - tt l k)) := by
  by_cases h : k ≠ c ∧ l ≠ a
  · rw [MF, if_pos h]; exact hB k l
  · rw [MF, if_neg h]; exact isWeightedHomogeneous_zero ℂ wF _

include hB in
theorem BF_isWH (j i : Fin n) :
    IsWeightedHomogeneous wF (BF a c xA xB j i) (rhoW a c (bet - tt i j)) := by
  rw [BF_apply]
  refine (isWH_sub wF (isWH_sub wF (MF_isWH wF hB j i) ?_) ?_).add ?_
  · split_ifs with hi
    · rw [hi]
      simp only [mulVec, dotProduct]
      refine IsWeightedHomogeneous.sum _ _ _ fun l _ =>
        isWH_congr wF ((MF_isWH wF hB j l).mul (uF_isWH wF hA l)) ?_
      rw [← map_add]
      exact rhoW_eq a c 1 (by simp only [tt, one_smul]; abel)
    · exact isWeightedHomogeneous_zero ℂ wF _
  · split_ifs with hj
    · rw [hj]
      simp only [vecMul, dotProduct]
      refine IsWeightedHomogeneous.sum _ _ _ fun k _ =>
        isWH_congr wF ((vF_isWH wF hA k).mul (MF_isWH wF hB k i)) ?_
      rw [← map_add]
      exact rhoW_eq a c 1 (by simp only [tt, one_smul]; abel)
    · exact isWeightedHomogeneous_zero ℂ wF _
  · split_ifs with hji
    · rw [hji.1, hji.2]
      simp only [mulVec, dotProduct]
      refine IsWeightedHomogeneous.sum _ _ _ fun k _ => isWH_congr wF ((vF_isWH wF hA k).mul
        (IsWeightedHomogeneous.sum _ _ (rhoW a c (bet - tt a k)) fun l _ =>
          isWH_congr wF ((MF_isWH wF hB k l).mul (uF_isWH wF hA l)) ?_)) ?_
      · rw [← map_add]
        exact rhoW_eq a c 1 (by simp only [tt, one_smul]; abel)
      · rw [← map_add]
        exact rhoW_eq a c 1 (by simp only [tt, one_smul]; abel)
    · exact isWeightedHomogeneous_zero ℂ wF _

include hB in
/-- `adj(B)_ac` has the degree `ρ(-hookLp)` of `B_p`. -/
theorem adjBF_isWH :
    IsWeightedHomogeneous wF ((BF a c xA xB).adjugate a c) (rhoW a c (-hookLp n)) := by
  refine isWH_congr wF (adjugate_isWH wF _ (fun j => rhoW a c (bet - col j))
    (fun i => rhoW a c (-row i)) (fun j i => isWH_congr wF (BF_isWH wF hA hB j i) ?_) a c) ?_
  · rw [← map_add]
    congr 1
    simp only [tt]
    abel
  · rw [← map_sum, ← map_sum, ← map_add]
    refine rhoW_eq a c 1 ?_
    rw [one_smul, ← PLem.expo_identity a c]
    abel

end HomGraph

section Slice

variable {σ : Type*} [DecidableEq σ]

/-- The coordinate `z_x` as a variable of the polynomial ring of the free coordinates of the slice
`z_m = 1`, and `0` when `x = m` or `x` is not free. -/
def varOf (m : σ) (fr : σ → Bool) (x : σ) :
    MvPolynomial {y : {y : σ // y ≠ m} // fr y.1 = true} ℂ :=
  if h : x ≠ m ∧ fr x = true then X ⟨⟨x, h.1⟩, h.2⟩ else 0

theorem varOf_isWH (m : σ) (fr : σ → Bool) (w : σ → Wt n) (ρ : Wt n →+ Wt n) (x : σ) :
    IsWeightedHomogeneous (fun y : {y : {y : σ // y ≠ m} // fr y.1 = true} => ρ (w y.1.1))
      (varOf m fr x) (ρ (w x)) := by
  unfold varOf
  split_ifs with h
  · exact isWeightedHomogeneous_X ℂ _ _
  · exact isWeightedHomogeneous_zero ℂ _ _

theorem varOf_free (m : σ) (fr : σ → Bool) (x : σ) (hx : x ≠ m) (h : fr x = true) :
    varOf m fr x = X ⟨⟨x, hx⟩, h⟩ := by
  unfold varOf; rw [dif_pos ⟨hx, h⟩]

/-- The slice ideal is the kernel of the map onto the free coordinates, given a map `G` from the
coordinates to the polynomial ring of the free ones that sends `z_m` to `1`, a free coordinate to
itself and `I` to `0`, and that is inverse to the projection modulo the slice ideal. -/
theorem slice_eq_ker (m : σ) (I : Ideal (MvPolynomial σ ℂ)) (fr : σ → Bool)
    (G : σ → MvPolynomial {y : {y : σ // y ≠ m} // fr y.1 = true} ℂ) (hGm : G m = 1)
    (hGf : ∀ (x : σ) (hx : x ≠ m) (h : fr x = true), G x = X ⟨⟨x, hx⟩, h⟩)
    (hker : ∀ f ∈ I, aeval G f = 0)
    (hrel : ∀ y : σ, Ideal.Quotient.mkₐ ℂ (sliceIdeal m I) (rename Subtype.val (G y)) =
      Ideal.Quotient.mkₐ ℂ (sliceIdeal m I) (sliceMap m (X y))) :
    sliceIdeal m I = RingHom.ker (aeval (R := ℂ) fun x : {y : σ // y ≠ m} =>
      if h : fr x.1 = true then
        (X ⟨x, h⟩ : MvPolynomial {y : {y : σ // y ≠ m} // fr y.1 = true} ℂ)
      else G x.1) := by
  set g := aeval (R := ℂ) fun x : {y : σ // y ≠ m} =>
    if h : fr x.1 = true then
      (X ⟨x, h⟩ : MvPolynomial {y : {y : σ // y ≠ m} // fr y.1 = true} ℂ)
    else G x.1 with hg
  have h1 : g.comp (sliceMap m) = aeval G := by
    apply algHom_ext
    intro y
    rw [AlgHom.comp_apply, sliceMap, aeval_X, aeval_X]
    by_cases hy : y = m
    · subst hy; rw [dif_pos rfl, _root_.map_one, hGm]
    · rw [dif_neg hy, hg, aeval_X]
      split_ifs with hf
      · exact (hGf y hy hf).symm
      · rfl
  apply le_antisymm
  · rw [sliceIdeal, Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] _ => φ f) h1
    simp only [AlgHom.comp_apply] at this
    rw [this, hker f hf]
  · intro f hf
    set π := Ideal.Quotient.mkₐ ℂ (sliceIdeal m I) with hπ
    have h2 : (π.comp (rename Subtype.val)).comp g = π := by
      apply algHom_ext
      intro x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hg, aeval_X]
      split_ifs with hf
      · rw [rename_X]
      · rw [hrel x.1, sliceMap, aeval_X, dif_neg x.2]
    have : π f = 0 := by
      rw [← h2, AlgHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
    rwa [hπ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at this

end Slice

section KSum

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- `Σ_γ 𝒦_γ e^{ρ γ} = Σ_δ (kPush ρ w I δ) e^δ`, by finiteness of the support. -/
theorem kSumAt_eq_kPush (w : σ → Wt n) (hw : IsPositiveGrading w) (ρ : Wt n →+ Wt n)
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I) :
    kSumAt ρ w I = ∑ᶠ δ, (kPush ρ w I δ : SymFrac n) * expW δ := by
  classical
  have hfin := kPoly_support_finite w hw I hI
  set s := hfin.toFinset with hs
  have hkP : ∀ δ, kPush ρ w I δ = ∑ γ ∈ s.filter (fun γ => ρ γ = δ), kPoly w I γ := by
    intro δ
    unfold kPush
    apply finsum_cond_eq_sum_of_cond_iff
    intro γ hγ
    simp [hs, Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support, hγ]
  unfold kSumAt
  rw [finsum_eq_sum_of_support_subset _ (s := s) ?_,
    finsum_eq_sum_of_support_subset _ (s := s.image ρ) ?_]
  · simp_rw [hkP, Int.cast_sum, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := ρ) (t := s.image ρ)
      (fun γ hγ => Finset.mem_image_of_mem ρ hγ)]
    refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun γ hγ => ?_
    rw [(Finset.mem_filter.mp hγ).2]
  · intro δ hδ
    rw [Function.mem_support] at hδ
    by_contra h
    apply hδ
    rw [hkP, Finset.filter_false_of_mem, Finset.sum_empty, Int.cast_zero, zero_mul]
    intro γ hγ hργ
    exact h (hργ ▸ Finset.mem_image_of_mem ρ hγ)
  · intro γ hγ
    rw [Function.mem_support] at hγ
    rw [Finset.mem_coe, hs, Set.Finite.mem_toFinset, Function.mem_support]
    intro h
    apply hγ
    rw [h, Int.cast_zero, zero_mul]

/-- `Σ_δ oneSubProdF(s, v)(δ) e^δ = ∏_{i ∈ s} (1 - e^{v i})`. -/
theorem finsum_oneSubProdF {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → Wt n) :
    ∑ᶠ δ, (oneSubProdF s v δ : SymFrac n) * expW δ = ∏ i ∈ s, (1 - expW (v i)) := by
  classical
  have hone : oneSubProdF s v = altSum v s (fun γ => if γ = 0 then 1 else 0) := by
    funext δ
    unfold oneSubProdF altSum
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    by_cases h : ∑ i ∈ T, v i = δ
    · rw [if_pos h]
      dsimp only
      rw [if_pos (by rw [← h, sub_self])]
    · rw [if_neg h]
      dsimp only
      rw [if_neg]
      intro h'
      exact h (sub_eq_zero.mp h').symm
  have hf : (Function.support (fun γ : Wt n => if γ = 0 then (1 : ℤ) else 0)).Finite :=
    (Set.finite_singleton 0).subset fun γ hγ => by
      by_contra h
      exact hγ (if_neg h)
  obtain ⟨-, h⟩ := finsum_altSum v s _ hf
  rw [hone, h]
  have h1 : ∑ᶠ γ, (((if γ = 0 then (1 : ℤ) else 0 : ℤ)) : SymFrac n) * expW γ = 1 := by
    rw [finsum_eq_single _ 0]
    · simp [expW_zero]
    · intro γ hγ
      simp [hγ]
  rw [h1, mul_one]

/-- If the slice ideal at `z_m` is the kernel of the map onto the graph of a polynomial map
`G`, then `Σ_γ 𝒦_γ e^{ρ γ} = ∏ (1 - e^{ρ w_x})` over the eliminated coordinates `x`
(Lemma 17.1, `kPush_slice`, and `kPoly_ker_graph`). -/
theorem kSumAt_eq_of_graph (w : σ → Wt n) (hw : IsPositiveGrading w) (m : σ)
    (ρ : Wt n →+ Wt n) (hρ : ρ (w m) = 0)
    (hpos : IsPositiveGrading (fun x : {x : σ // x ≠ m} => ρ (w x.1)))
    (I : Ideal (MvPolynomial σ ℂ)) (hI : IsHomogeneousIdeal w I)
    (hnzd : ∀ f, X m * f ∈ I → f ∈ I) (fr : σ → Bool)
    (G : σ → MvPolynomial {y : {y : σ // y ≠ m} // fr y.1 = true} ℂ)
    (hG : ∀ x, IsWeightedHomogeneous
      (fun y : {y : {y : σ // y ≠ m} // fr y.1 = true} => ρ (w y.1.1)) (G x) (ρ (w x)))
    (hJ : sliceIdeal m I = RingHom.ker (aeval (R := ℂ) fun x : {y : σ // y ≠ m} =>
      if h : fr x.1 = true then
        (X ⟨x, h⟩ : MvPolynomial {y : {y : σ // y ≠ m} // fr y.1 = true} ℂ)
      else G x.1)) :
    kSumAt ρ w I =
      ∏ x ∈ Finset.univ.filter (fun x : {y : σ // y ≠ m} => fr x.1 = false),
        (1 - expW (ρ (w x.1))) := by
  rw [kSumAt_eq_kPush w hw ρ I hI, kPush_slice w hw m ρ hρ hpos I hI hnzd, hJ,
    kPoly_ker_graph _ hpos (fun x => fr x.1) (fun x => G x.1) (fun x _ => hG x.1),
    finsum_oneSubProdF]

end KSum

/-- The free coordinates of `𝕍` on the slice `A_ac = 1`: `A_ij` with `(i, j)` in the cross and
`B_ji` with `(i, j)` outside it. -/
def frN (a c : Fin n) : NCoord n → Bool
  | .A i j => decide (i = a) || decide (j = c)
  | .B j i => !(decide (i = a) || decide (j = c))

section Graph

variable {σ : Type*} [DecidableEq σ] (e : NCoord n → σ) (a c : Fin n) (fr : σ → Bool)

/-- The free coordinates, as a type. -/
abbrev Fv := {y : {y : σ // y ≠ e (.A a c)} // fr y.1 = true}

/-- The entries `A_ij`, as free variables or `0`. -/
def xAe : Fin n → Fin n → MvPolynomial (Fv e a c fr) ℂ :=
  fun i j => varOf (e (.A a c)) fr (e (.A i j))

/-- The entries `B_kl`, as free variables or `0`. -/
def xBe : Fin n → Fin n → MvPolynomial (Fv e a c fr) ℂ :=
  fun k l => varOf (e (.A a c)) fr (e (.B k l))

/-- The coordinates of `𝕍` at the generic point of the slice: `A = u vᵀ`,
`B = Q(v, e_c) M P(u, e_a)`. -/
def Ge : NCoord n → MvPolynomial (Fv e a c fr) ℂ
  | .A i j => uF a c (xAe e a c fr) i * vF a c (xAe e a c fr) j
  | .B j i => BF a c (xAe e a c fr) (xBe e a c fr) j i

variable {e a c fr}

theorem Ge_self : Ge e a c fr (.A a c) = 1 := by
  simp only [Ge, uF_self, vF_self, mul_one]

/-- At a free coordinate the generic point is the coordinate itself. -/
theorem Ge_free (hfr : ∀ x, fr (e x) = frN a c x) (x : NCoord n) (hx : e x ≠ e (.A a c))
    (h : fr (e x) = true) :
    Ge e a c fr x = X ⟨⟨e x, hx⟩, h⟩ := by
  have h' := h
  rw [hfr] at h'
  cases x with
  | A i j =>
    simp only [frN, Bool.or_eq_true, decide_eq_true_eq] at h'
    by_cases hi : i = a
    · subst hi
      have hj : j ≠ c := fun hj => hx (by rw [hj])
      simp only [Ge, uF_self, one_mul, vF, if_neg hj, xAe]
      exact varOf_free _ _ _ hx h
    · have hj : j = c := h'.resolve_left hi
      subst hj
      simp only [Ge, vF_self, mul_one, uF, if_neg hi, xAe]
      exact varOf_free _ _ _ hx h
  | B j i =>
    simp only [frN, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
    simp only [Ge]
    rw [BF_free _ _ h'.2 h'.1]
    exact varOf_free _ _ _ hx h

/-- Each coordinate of the generic point has the `ρ`-degree of its weight. -/
theorem Ge_isWH (w : σ → Wt n) (hw : ∀ x, w (e x) = wN x) (x : NCoord n) :
    IsWeightedHomogeneous (fun y : Fv e a c fr => rhoW a c (w y.1.1)) (Ge e a c fr x)
      (rhoW a c (wN x)) := by
  have hA : ∀ i j, IsWeightedHomogeneous (fun y : Fv e a c fr => rhoW a c (w y.1.1))
      (xAe e a c fr i j) (rhoW a c (tt i j)) := fun i j => by
    have := varOf_isWH (e (.A a c)) fr w (rhoW a c) (e (.A i j))
    rwa [hw] at this
  have hB : ∀ k l, IsWeightedHomogeneous (fun y : Fv e a c fr => rhoW a c (w y.1.1))
      (xBe e a c fr k l) (rhoW a c (bet - tt l k)) := fun k l => by
    have := varOf_isWH (e (.A a c)) fr w (rhoW a c) (e (.B k l))
    rwa [hw] at this
  cases x with
  | A i j => exact uv_isWH _ hA i j
  | B j i => exact BF_isWH _ hA hB j i

/-- Modulo the slice ideal, a free variable is the image of its coordinate. -/
theorem kappa_varOf (m : σ) (fr : σ → Bool) (J : Ideal (MvPolynomial {y : σ // y ≠ m} ℂ))
    (x : σ) (hx : x ≠ m) (h : fr x = true) :
    Ideal.Quotient.mkₐ ℂ J (rename Subtype.val (varOf m fr x)) =
      Ideal.Quotient.mkₐ ℂ J (sliceMap m (X x)) := by
  rw [varOf_free m fr x hx h, rename_X, sliceMap, aeval_X, dif_neg hx]

/-- The substitution `z_m ↦ 1` followed by the projection sends `I` to `0`. -/
theorem Phi_mem (m : σ) (I : Ideal (MvPolynomial σ ℂ)) (f : MvPolynomial σ ℂ) (hf : f ∈ I) :
    Ideal.Quotient.mkₐ ℂ (sliceIdeal m I) (sliceMap m f) = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ hf

theorem Phi_self (m : σ) (J : Ideal (MvPolynomial {y : σ // y ≠ m} ℂ)) :
    Ideal.Quotient.mkₐ ℂ J (sliceMap m (X m)) = 1 := by
  rw [sliceMap, aeval_X, dif_pos rfl, _root_.map_one]

/-- Modulo the slice ideal, the generic point of the slice is the projection: `A = u vᵀ` and
`B = Q(v, e_c) M P(u, e_a)` hold for the images of the coordinates, by the minors through
`(a, c)`, `(BA)_jc` and `(AB)_ai`. The second statement is the matrix form for `B`. -/
theorem Ge_rel (hinj : Function.Injective e) (hfr : ∀ x, fr (e x) = frN a c x)
    (I : Ideal (MvPolynomial σ ℂ))
    (hmin : ∀ i j, X (e (.A i j)) * X (e (.A a c)) - X (e (.A i c)) * X (e (.A a j)) ∈ I)
    (hBA : ∀ j, ∑ l, X (e (.B j l)) * X (e (.A l c)) ∈ I)
    (hAB : ∀ i, ∑ k, X (e (.A a k)) * X (e (.B k i)) ∈ I) :
    (∀ x, Ideal.Quotient.mkₐ ℂ (sliceIdeal (e (.A a c)) I)
        (rename Subtype.val (Ge e a c fr x)) =
      Ideal.Quotient.mkₐ ℂ (sliceIdeal (e (.A a c)) I) (sliceMap (e (.A a c)) (X (e x)))) ∧
    ∀ j i, Ideal.Quotient.mkₐ ℂ (sliceIdeal (e (.A a c)) I)
        (rename Subtype.val (BF a c (xAe e a c fr) (xBe e a c fr) j i)) =
      Ideal.Quotient.mkₐ ℂ (sliceIdeal (e (.A a c)) I)
        (sliceMap (e (.A a c)) (X (e (.B j i)))) := by
  set m := e (.A a c) with hm
  set π := Ideal.Quotient.mkₐ ℂ (sliceIdeal m I) with hπ
  have hΦ : ∀ f ∈ I, π (sliceMap m f) = 0 := fun f hf => Phi_mem m I f hf
  have h1 : π (sliceMap m (X (e (.A a c)))) = 1 := Phi_self m _
  have hmin' : ∀ i j, π (sliceMap m (X (e (.A i j)))) =
      π (sliceMap m (X (e (.A i c)))) * π (sliceMap m (X (e (.A a j)))) := by
    intro i j
    have := hΦ _ (hmin i j)
    simp only [map_sub, _root_.map_mul] at this
    rw [h1, mul_one, sub_eq_zero] at this
    exact this
  have hBu : ∀ j,
      ∑ l, π (sliceMap m (X (e (.B j l)))) * π (sliceMap m (X (e (.A l c)))) = 0 := by
    intro j
    have := hΦ _ (hBA j)
    simpa only [map_sum, _root_.map_mul] using this
  have hvB : ∀ i,
      ∑ k, π (sliceMap m (X (e (.A a k)))) * π (sliceMap m (X (e (.B k i)))) = 0 := by
    intro i
    have := hΦ _ (hAB i)
    simpa only [map_sum, _root_.map_mul] using this
  obtain ⟨huv, hBF⟩ := graph_rel (fun i j => π (sliceMap m (X (e (.A i j)))))
    (fun k l => π (sliceMap m (X (e (.B k l))))) h1 hmin' hBu hvB
  set κ : MvPolynomial (Fv e a c fr) ℂ →ₐ[ℂ] _ := π.comp (rename Subtype.val) with hκ
  have hvar : ∀ x : NCoord n, e x ≠ e (.A a c) → frN a c x = true →
      κ (varOf m fr (e x)) = π (sliceMap m (X (e x))) := by
    intro x hx h
    exact kappa_varOf m fr _ (e x) hx (by rw [hfr]; exact h)
  have hA : ∀ i, i ≠ a → κ (xAe e a c fr i c) = π (sliceMap m (X (e (.A i c)))) := by
    intro i hi
    exact hvar _ (fun h => hi (NCoord.A.inj (hinj h)).1) (by simp [frN])
  have hA' : ∀ j, j ≠ c → κ (xAe e a c fr a j) = π (sliceMap m (X (e (.A a j)))) := by
    intro j hj
    exact hvar _ (fun h => hj (NCoord.A.inj (hinj h)).2) (by simp [frN])
  have hB : ∀ k l, k ≠ c → l ≠ a → κ (xBe e a c fr k l) = π (sliceMap m (X (e (.B k l)))) := by
    intro k l hk hl
    exact hvar _ (fun h => nomatch hinj h) (by simp [frN, hk, hl])
  have hBF' : ∀ j i, κ (BF a c (xAe e a c fr) (xBe e a c fr) j i) =
      π (sliceMap m (X (e (.B j i)))) := by
    intro j i
    have := congrFun (congrFun
      (map_BF (a := a) (c := c) κ.toRingHom (xAe e a c fr) (xBe e a c fr)) j) i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at this
    rw [this, BF_congr (xA' := fun i j => π (sliceMap m (X (e (.A i j)))))
      (xB' := fun k l => π (sliceMap m (X (e (.B k l))))) hA hA' hB, hBF]
  refine ⟨fun x => ?_, hBF'⟩
  cases x with
  | A i j =>
    show κ (uF a c (xAe e a c fr) i * vF a c (xAe e a c fr) j) = _
    rw [_root_.map_mul, map_uF, map_vF,
      uF_congr (xA' := fun i j => π (sliceMap m (X (e (.A i j))))) hA,
      vF_congr (xA' := fun i j => π (sliceMap m (X (e (.A i j))))) hA', huv]
  | B j i => exact hBF' j i

end Graph

section Positive

/-- The values on `row_i`, `col_j`, `β` of a homomorphism `Wt n → ℤ` that vanishes on `t_ac` and is
positive on the weights of the other coordinates: `-1` on `row_a`, `0` on `row_i` for `i ≠ a`, `1`
on `col_c`, `2` on `col_j` for `j ≠ c`, and `6` on `β`. -/
def chiVal (a c : Fin n) : GBasis n → ℤ
  | .row i => if i = a then -1 else 0
  | .col j => if j = c then 1 else 2
  | .beta => 6

theorem chi_rhoW (a c : Fin n) (x : Wt n) :
    PLem.chiOf (chiVal a c) (rhoW a c x) = PLem.chiOf (chiVal a c) x := by
  rw [rhoW_apply, map_sub, map_zsmul, PLem.chiOf_tt]
  simp [chiVal]

theorem chi_wP_pos (hn : 2 ≤ n) (a c : Fin n) (x : Coord n) (hx : x ≠ .A a c) :
    0 < PLem.chiOf (chiVal a c) (wP x) := by
  cases x with
  | A i j =>
    simp only [wP, PLem.chiOf_tt, chiVal]
    by_cases hi : i = a
    · subst hi
      have hj : j ≠ c := fun h => hx (by rw [h])
      simp [hj]
    · by_cases hj : j = c <;> simp [hi, hj]
  | B j i =>
    rw [wP, map_sub, PLem.chiOf_bet, PLem.chiOf_tt]
    simp only [chiVal]
    split_ifs <;> norm_num
  | Bp =>
    rw [wP, map_neg, PLem.chiOf_hookLp]
    have h2 : ∑ i : Fin n, (chiVal a c (.row i) + chiVal a c (.col i)) ≤ ∑ _i : Fin n, (2 : ℤ) :=
      Finset.sum_le_sum fun i _ => by simp only [chiVal]; split_ifs <;> norm_num
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h6 : chiVal a c .beta = 6 := rfl
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    rw [h6]
    linarith

end Positive

section VarN

variable (a c : Fin n)

/-- The parameters of `NParam.pt` at the generic point of the slice of `𝒩`. -/
def chiN : NParam.PRing n →ₐ[ℂ] MvPolynomial (Fv (fun x : NCoord n => x) a c (frN a c)) ℂ :=
  aeval fun p => match p with
    | .s => 1
    | .u i => uF a c (xAe (fun x => x) a c (frN a c)) i
    | .v j => vF a c (xAe (fun x => x) a c (frN a c)) j
    | .z i => (Pi.single a 1 : Fin n → MvPolynomial (Fv (fun x : NCoord n => x) a c (frN a c)) ℂ) i
    | .w j => (Pi.single c 1 : Fin n → MvPolynomial (Fv (fun x : NCoord n => x) a c (frN a c)) ℂ) j
    | .M k l => MF a c (xBe (fun x => x) a c (frN a c)) k l

/-- The parametrization `NParam.Phi : ℂ[A, B] → ℂ[s, u, v, z, w, M]` followed by `chiN` is the
evaluation of the coordinates of `𝕍` at the generic point `Ge` of the slice `A_ac = 1` of `𝒩`. -/
theorem chiN_Phi :
    (chiN a c).comp NParam.Phi = aeval (Ge (fun x : NCoord n => x) a c (frN a c)) := by
  apply algHom_ext
  intro x
  rw [AlgHom.comp_apply, NParam.Phi, aeval_X, aeval_X]
  cases x with
  | A i j => simp [NParam.Psi, Ge, chiN]
  | B j i =>
    have hQ : (chiN a c).toRingHom.mapMatrix
        (Qm (fun j => X (NParam.PCoord.v j)) (fun j => X (NParam.PCoord.w j))) =
          Qm (vF a c (xAe (fun x => x) a c (frN a c))) (Pi.single c 1) := by
      have h1 : (⇑(chiN a c).toRingHom ∘ fun j => X (NParam.PCoord.v j)) =
          vF a c (xAe (fun x => x) a c (frN a c)) := by funext j; simp [chiN]
      have h2 : (⇑(chiN a c).toRingHom ∘ fun j => X (NParam.PCoord.w j)) = Pi.single c 1 := by
        funext j; simp [chiN]
      refine Matrix.ext fun j k => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, map_Qm, h1, h2]
    have hM : (chiN a c).toRingHom.mapMatrix (Matrix.of fun k l => X (NParam.PCoord.M k l)) =
        MF a c (xBe (fun x => x) a c (frN a c)) := by
      refine Matrix.ext fun k l => ?_
      simp [chiN]
    have hP : (chiN a c).toRingHom.mapMatrix
        (Pm (fun i => X (NParam.PCoord.u i)) (fun i => X (NParam.PCoord.z i))) =
          Pm (uF a c (xAe (fun x => x) a c (frN a c))) (Pi.single a 1) := by
      have h1 : (⇑(chiN a c).toRingHom ∘ fun i => X (NParam.PCoord.u i)) =
          uF a c (xAe (fun x => x) a c (frN a c)) := by funext j; simp [chiN]
      have h2 : (⇑(chiN a c).toRingHom ∘ fun i => X (NParam.PCoord.z i)) = Pi.single a 1 := by
        funext j; simp [chiN]
      refine Matrix.ext fun l i => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, map_Pm, h1, h2]
    show (chiN a c).toRingHom.mapMatrix (Qm _ _ * Matrix.of _ * Pm _ _) j i = BF a c _ _ j i
    rw [_root_.map_mul, _root_.map_mul, hQ, hM, hP]
    rfl

theorem GN_ker (hn : 1 ≤ n) (f : MvPolynomial (NCoord n) ℂ) (hf : f ∈ Nideal n) :
    aeval (Ge (fun x : NCoord n => x) a c (frN a c)) f = 0 := by
  rw [NParam.Nideal_eq_ker hn, RingHom.mem_ker] at hf
  rw [← chiN_Phi, AlgHom.comp_apply, hf, map_zero]

theorem relN_min (i j k l : Fin n) :
    X (NCoord.A i j) * X (NCoord.A k l) - X (NCoord.A i l) * X (NCoord.A k j) ∈ Nideal n := by
  rw [Nideal, mem_vanishingIdeal_iff]
  intro y hy
  obtain ⟨u, v, huv⟩ := NParam.exists_vecMulVec_of_rank_le_one _ hy.1
  have h1 : ∀ i j, y (NCoord.A i j) = u i * v j := fun i j => congr_fun (congr_fun huv i) j
  simp only [map_sub, _root_.map_mul, aeval_X, h1]
  ring

theorem relN_BA (j l' : Fin n) : ∑ l, X (NCoord.B j l) * X (NCoord.A l l') ∈ Nideal n := by
  rw [Nideal, mem_vanishingIdeal_iff]
  intro y hy
  have := congr_fun (congr_fun hy.2.2.1 j) l'
  simpa [matA, matB, mul_apply] using this

theorem relN_AB (i' i : Fin n) : ∑ k, X (NCoord.A i' k) * X (NCoord.B k i) ∈ Nideal n := by
  rw [Nideal, mem_vanishingIdeal_iff]
  intro y hy
  have := congr_fun (congr_fun hy.2.1 i') i
  simpa [matA, matB, mul_apply] using this

theorem sliceN_eq_ker (hn : 1 ≤ n) :
    sliceIdeal (NCoord.A a c) (Nideal n) = RingHom.ker (aeval (R := ℂ)
      fun x : {y : NCoord n // y ≠ .A a c} =>
        if h : frN a c x.1 = true then
          (X ⟨x, h⟩ : MvPolynomial (Fv (fun x : NCoord n => x) a c (frN a c)) ℂ)
        else Ge (fun x : NCoord n => x) a c (frN a c) x.1) :=
  slice_eq_ker (NCoord.A a c) (Nideal n) (frN a c) _ Ge_self
    (fun x hx h => Ge_free (fun _ => rfl) x hx h) (GN_ker a c hn)
    (Ge_rel (fun _ _ h => h) (fun _ => rfl) (Nideal n) (fun i j => relN_min i j a c)
      (fun j => relN_BA j c) (fun i => relN_AB a i)).1

theorem mem_elimN_iff (m : NCoord n) : m ∈ elimN a c ↔ frN a c m = false := by
  cases m <;> simp [elimN, frN, or_iff_not_imp_left]

theorem kwall_N (hn : 2 ≤ n) :
    kSumAt (projW (tt a c) (.col c)) wN (Nideal n) =
      ∏ m ∈ elimN a c, (1 - expW (projW (tt a c) (.col c) (wN m))) := by
  have hn1 : 1 ≤ n := by omega
  have hpos : IsPositiveGrading (fun x : {x : NCoord n // x ≠ .A a c} => rhoW a c (wN x.1)) :=
    ⟨PLem.chiOf (chiVal a c), fun x => by
      rw [chi_rhoW]
      exact chi_wP_pos hn a c x.1.toCoord (by
        obtain ⟨y, hy⟩ := x
        cases y with
        | A i j => intro h; exact hy (by cases h; rfl)
        | B j i => intro h; cases h)⟩
  have hnzd : ∀ f, X (NCoord.A a c) * f ∈ Nideal n → f ∈ Nideal n := by
    intro f hf
    rcases (Nideal_isPrime hn1).mem_or_mem hf with h | h
    · exfalso
      have := GN_ker a c hn1 _ h
      rw [aeval_X, Ge_self] at this
      exact one_ne_zero this
    · exact h
  rw [kSumAt_eq_of_graph wN wN_positive (.A a c) (rhoW a c) (rhoW_tt_self a c) hpos (Nideal n)
    Nideal_homogeneous hnzd (frN a c) (Ge (fun x : NCoord n => x) a c (frN a c))
    (Ge_isWH wN (fun _ => rfl)) (sliceN_eq_ker a c hn1)]
  have hmap : (Finset.univ.filter (fun x : {y : NCoord n // y ≠ .A a c} =>
      frN a c x.1 = false)).map (Function.Embedding.subtype _) = elimN a c := by
    ext m
    rw [Finset.mem_map, mem_elimN_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro h
      refine ⟨⟨m, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      rintro rfl
      simp [frN] at h
  rw [← hmap, Finset.prod_map]
  rfl

end VarN

section VarP

/-- The free coordinates of `𝕍'` on the slice `A_ac = 1`, those of `frN`. The coordinate `B_p` is
eliminated. -/
def frP (a c : Fin n) : Coord n → Bool
  | .A i j => decide (i = a) || decide (j = c)
  | .B j i => !(decide (i = a) || decide (j = c))
  | .Bp => false

variable (a c : Fin n)

theorem frP_toCoord (x : NCoord n) : frP a c x.toCoord = frN a c x := by
  cases x <;> rfl

theorem toCoord_injective : Function.Injective (NCoord.toCoord (n := n)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [NCoord.toCoord]

theorem Pmap_B (j i : Fin n) : Pmap n (X (Coord.B j i)) = PLem.iotaB n (X (j, i)) := by
  simp [Pmap, PLem.iotaB]

theorem Pmap_A (i j : Fin n) : Pmap n (X (Coord.A i j)) =
    PLem.iotaB n ((Bgen n).adjugate i j) * LaurentPolynomial.T (-1) :=
  PLem.Pmap_polA_apply i j

/-- The polynomial ring of the free coordinates of the slice of `𝒫`. -/
abbrev RP := MvPolynomial (Fv NCoord.toCoord a c (frP a c)) ℂ

/-- The matrix `B` at the generic point of the slice of `𝒫`. -/
def BP : Matrix (Fin n) (Fin n) (RP a c) :=
  BF a c (xAe NCoord.toCoord a c (frP a c)) (xBe NCoord.toCoord a c (frP a c))

/-- `adj(B)_ac` at the generic point: the value of `B_p`. -/
def dP : RP a c := (BP a c).adjugate a c

/-- The coordinates of `𝕍'` at the generic point of the slice of `𝒫`. -/
def GP : Coord n → RP a c
  | .A i j => Ge NCoord.toCoord a c (frP a c) (.A i j)
  | .B j i => Ge NCoord.toCoord a c (frP a c) (.B j i)
  | .Bp => dP a c

theorem dP_eq : dP a c = (MF a c (xBe NCoord.toCoord a c (frP a c))).adjugate a c := by
  rw [dP, BP, adjugate_BF]
  simp [vecMulVec_apply, uF_self, vF_self]

theorem adjugate_BP (i j : Fin n) :
    (BP a c).adjugate i j = dP a c * (uF a c (xAe NCoord.toCoord a c (frP a c)) i *
      vF a c (xAe NCoord.toCoord a c (frP a c)) j) := by
  rw [dP_eq, BP, adjugate_BF]
  simp [vecMulVec_apply]

/-- `adj(B)_ac ≠ 0`: at the point with `B_kl = 1` for `l = s(k)`, `s` the transposition of `a`
and `c`, and all other free coordinates `0`, it is the sign of `s`. -/
theorem dP_ne_zero : dP a c ≠ 0 := by
  rw [dP_eq]
  intro h
  set s := Equiv.swap a c with hs
  let y0 : Fv NCoord.toCoord a c (frP a c) → ℂ := fun y => match y.1.1 with
    | .B k l => if l = s k then 1 else 0
    | _ => 0
  set M0 : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun k l => if k ≠ c ∧ l ≠ a then (if l = s k then 1 else 0) else 0 with hM0
  have hM : (eval y0).mapMatrix (MF a c (xBe NCoord.toCoord a c (frP a c))) = M0 := by
    refine Matrix.ext fun k l => ?_
    show eval y0 (MF a c _ k l) = M0 k l
    simp only [MF, hM0, Matrix.of_apply]
    by_cases hkl : k ≠ c ∧ l ≠ a
    · rw [if_pos hkl, if_pos hkl, xBe, varOf_free _ _ _ (by simp [NCoord.toCoord])
        (by simp [NCoord.toCoord, frP, hkl.1, hkl.2]), eval_X]
      rfl
    · rw [if_neg hkl, if_neg hkl, map_zero]
  have hsk : ∀ k, k ≠ c → s k ≠ a := by
    intro k hk h'
    apply hk
    calc k = s (s k) := (Equiv.swap_apply_self a c k).symm
      _ = s a := by rw [h']
      _ = c := Equiv.swap_apply_left a c
  have hU : M0.updateRow c (Pi.single a 1) = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix s id := by
    refine Matrix.ext fun k l => ?_
    rw [updateRow_apply, submatrix_apply, Matrix.one_apply, id]
    by_cases hk : k = c
    · rw [if_pos hk, hk, hs, Equiv.swap_apply_right, Pi.single_apply]
      by_cases hl : l = a
      · simp [hl]
      · simp [hl, Ne.symm hl]
    · rw [if_neg hk, hM0, Matrix.of_apply]
      by_cases hl : l = a
      · rw [hl]
        simp [hsk k hk]
      · simp [hk, hl, eq_comm]
  have h1 : eval y0 ((MF a c (xBe NCoord.toCoord a c (frP a c))).adjugate a c) = 0 := by
    rw [h, map_zero]
  rw [show eval y0 ((MF a c (xBe NCoord.toCoord a c (frP a c))).adjugate a c) =
      ((eval y0).mapMatrix (MF a c (xBe NCoord.toCoord a c (frP a c))).adjugate) a c from rfl,
    RingHom.map_adjugate, hM, adjugate_apply, hU, det_permute, det_one, mul_one] at h1
  exact Units.ne_zero _ (Int.cast_eq_zero.mp h1)

/-- The fraction field of `RP`. -/
def KP := FractionRing (RP a c)

instance : Field (KP a c) := inferInstanceAs (Field (FractionRing _))

instance : Algebra (RP a c) (KP a c) := inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (RP a c) (KP a c) := inferInstanceAs (IsFractionRing _ (FractionRing _))

/-- `ℂ[B] → K`, `B_ji ↦ B_ji` at the generic point of the slice. -/
def thetaB : BRing n →+* KP a c :=
  (algebraMap (RP a c) (KP a c)).comp (aeval fun p : Fin n × Fin n => BP a c p.1 p.2).toRingHom

theorem thetaB_mapMatrix :
    (thetaB a c).mapMatrix (Bgen n) = (algebraMap (RP a c) (KP a c)).mapMatrix (BP a c) := by
  refine Matrix.ext fun j i => ?_
  simp [thetaB, Bgen]

theorem thetaB_det : thetaB a c (Bgen n).det = 0 := by
  rw [RingHom.map_det, thetaB_mapMatrix, ← RingHom.map_det, BP, det_BF, map_zero]

/-- `ℂ[B]/(det B) → K`. -/
def thetaR : BdetRing n →+* KP a c :=
  Ideal.Quotient.lift _ (thetaB a c) (fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [_root_.map_mul, thetaB_det, mul_zero])

/-- `adj(B)_ac` as a unit of `K`. -/
def dU : (KP a c)ˣ :=
  Units.mk0 (algebraMap (RP a c) (KP a c) (dP a c))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (dP_ne_zero a c))

/-- `(ℂ[B]/(det B))[B_p, B_p⁻¹] → K`, `B_p ↦ adj(B)_ac`. -/
def thetaL : LaurentPolynomial (BdetRing n) →+* KP a c :=
  PLem.laurentLift (thetaR a c) ((Units.coeHom (KP a c)).comp (zpowersHom (KP a c)ˣ (dU a c)))

theorem thetaL_T (k : ℤ) :
    thetaL a c (LaurentPolynomial.T k) = ((dU a c ^ k : (KP a c)ˣ) : KP a c) := by
  rw [thetaL, PLem.laurentLift_T]
  rfl

theorem thetaL_iotaB (x : BRing n) : thetaL a c (PLem.iotaB n x) = thetaB a c x := by
  rw [thetaL, PLem.iotaB, RingHom.comp_apply, PLem.laurentLift_C, thetaR, Ideal.Quotient.lift_mk]

/-- `Pmap` followed by `B ↦ B`, `B_p ↦ adj(B)_ac` (at the generic point of the slice) is the
generic point followed by the inclusion into the fraction field. -/
theorem thetaL_Pmap : (thetaL a c).comp (Pmap n).toRingHom =
    (algebraMap (RP a c) (KP a c)).comp (aeval (GP a c)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.algHom_C,
      LaurentPolynomial.algebraMap_apply, thetaL, PLem.laurentLift_C, thetaR,
      ← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.lift_mk, thetaB]
    rw [AlgHom.commutes]
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    cases x with
    | A i j =>
      have hadj : thetaB a c ((Bgen n).adjugate i j) =
          algebraMap (RP a c) (KP a c) ((BP a c).adjugate i j) := by
        rw [show thetaB a c ((Bgen n).adjugate i j) =
            ((thetaB a c).mapMatrix (Bgen n).adjugate) i j from rfl,
          RingHom.map_adjugate, thetaB_mapMatrix, ← RingHom.map_adjugate]
        rfl
      have hd : algebraMap (RP a c) (KP a c) (dP a c) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (dP_ne_zero a c)
      rw [Pmap_A, _root_.map_mul, thetaL_iotaB, thetaL_T, hadj, adjugate_BP, _root_.map_mul,
        _root_.zpow_neg, zpow_one, Units.val_inv_eq_inv_val, dU, Units.val_mk0, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      rfl
    | B j i =>
      rw [Pmap_B, thetaL_iotaB]
      simp [thetaB, GP, Ge, BP]
    | Bp =>
      have hP : Pmap n (X .Bp) = LaurentPolynomial.T 1 := by simp [Pmap]
      rw [hP, thetaL_T, zpow_one, dU, Units.val_mk0]
      rfl

theorem GP_ker (f : MvPolynomial (Coord n) ℂ) (hf : f ∈ Pideal n) : aeval (GP a c) f = 0 := by
  apply IsFractionRing.injective (RP a c) (KP a c)
  have h := congrArg (fun φ : MvPolynomial (Coord n) ℂ →+* KP a c => φ f) (thetaL_Pmap a c)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [map_zero, ← h, (PLem.mem_Pideal f).mp hf, map_zero]

theorem GP_self : GP a c (.A a c) = 1 := Ge_self

theorem GP_free (x : Coord n) (hx : x ≠ .A a c) (h : frP a c x = true) :
    GP a c x = X ⟨⟨x, hx⟩, h⟩ := by
  cases x with
  | A i j => exact Ge_free (frP_toCoord a c) (.A i j) hx h
  | B j i => exact Ge_free (frP_toCoord a c) (.B j i) hx h
  | Bp => exact absurd h (by simp [frP])

theorem GP_isWH (x : Coord n) :
    IsWeightedHomogeneous (fun y : Fv NCoord.toCoord a c (frP a c) => rhoW a c (wP y.1.1))
      (GP a c x) (rhoW a c (wP x)) := by
  cases x with
  | A i j => exact Ge_isWH wP (fun _ => rfl) (.A i j)
  | B j i => exact Ge_isWH wP (fun _ => rfl) (.B j i)
  | Bp =>
    have hA : ∀ i j, IsWeightedHomogeneous
        (fun y : Fv NCoord.toCoord a c (frP a c) => rhoW a c (wP y.1.1))
        (xAe NCoord.toCoord a c (frP a c) i j) (rhoW a c (tt i j)) := fun i j =>
      varOf_isWH (Coord.A a c) (frP a c) wP (rhoW a c) (Coord.A i j)
    have hB : ∀ k l, IsWeightedHomogeneous
        (fun y : Fv NCoord.toCoord a c (frP a c) => rhoW a c (wP y.1.1))
        (xBe NCoord.toCoord a c (frP a c) k l) (rhoW a c (bet - tt l k)) := fun k l =>
      varOf_isWH (Coord.A a c) (frP a c) wP (rhoW a c) (Coord.B k l)
    exact adjBF_isWH _ hA hB

theorem relP_min (i j k l : Fin n) :
    X (Coord.A i j) * X (Coord.A k l) - X (Coord.A i l) * X (Coord.A k j) ∈ Pideal n := by
  rw [PLem.mem_Pideal, map_sub, _root_.map_mul, _root_.map_mul, Pmap_A, Pmap_A, Pmap_A, Pmap_A]
  linear_combination
    (LaurentPolynomial.T (-1) * LaurentPolynomial.T (-1) : LaurentPolynomial (BdetRing n)) *
      PLem.iotaB_adjugate_minor i j k l

theorem relP_BA (j l' : Fin n) : ∑ l, X (Coord.B j l) * X (Coord.A l l') ∈ Pideal n := by
  rw [PLem.mem_Pideal, map_sum]
  have h : ∀ l, Pmap n (X (Coord.B j l) * X (Coord.A l l')) =
      PLem.iotaB n (Bgen n j l * (Bgen n).adjugate l l') * LaurentPolynomial.T (-1) := by
    intro l
    rw [_root_.map_mul, Pmap_B, Pmap_A, _root_.map_mul, mul_assoc]
    rfl
  simp only [h]
  rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.smul_apply,
    smul_eq_mul, _root_.map_mul, PLem.iotaB_det, zero_mul, zero_mul]

theorem relP_AB (i' i : Fin n) : ∑ k, X (Coord.A i' k) * X (Coord.B k i) ∈ Pideal n := by
  rw [PLem.mem_Pideal, map_sum]
  have h : ∀ k, Pmap n (X (Coord.A i' k) * X (Coord.B k i)) =
      PLem.iotaB n ((Bgen n).adjugate i' k * Bgen n k i) * LaurentPolynomial.T (-1) := by
    intro k
    rw [_root_.map_mul, Pmap_B, Pmap_A, _root_.map_mul]
    exact mul_right_comm (G := LaurentPolynomial (BdetRing n)) _ _ _
  simp only [h]
  rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
    smul_eq_mul, _root_.map_mul, PLem.iotaB_det, zero_mul, zero_mul]

theorem relP_Bp : X Coord.Bp * X (Coord.A a c) - (PLem.polB n).adjugate a c ∈ Pideal n := by
  have hPadj : (Pmap n).toRingHom.mapMatrix (PLem.polB n).adjugate =
      (PLem.iotaB n).mapMatrix (Bgen n).adjugate := by
    rw [RingHom.map_adjugate (R := MvPolynomial (Coord n) ℂ) (S := LaurentPolynomial (BdetRing n))
      (Pmap n).toRingHom, PLem.Pmap_polB, ← RingHom.map_adjugate]
  have e1 : Pmap n ((PLem.polB n).adjugate a c) = PLem.iotaB n ((Bgen n).adjugate a c) :=
    congrFun (congrFun hPadj a) c
  have e2 : Pmap n (X .Bp) = LaurentPolynomial.T 1 := by simp [Pmap]
  rw [PLem.mem_Pideal, map_sub, _root_.map_mul, e1, e2, Pmap_A]
  generalize PLem.iotaB n ((Bgen n).adjugate a c) = b
  rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1) b, mul_assoc, ← LaurentPolynomial.T_add]
  simp

/-- Modulo the slice ideal of `𝒫` at `A_ac = 1`, the generic point `GP` of the slice is the
projection: for every coordinate `y` of `𝕍'`, the image of `GP y` equals the image of `z_y` under
`z_{A_ac} ↦ 1`. -/
theorem GP_rel (y : Coord n) :
    Ideal.Quotient.mkₐ ℂ (sliceIdeal (Coord.A a c) (Pideal n)) (rename Subtype.val (GP a c y)) =
      Ideal.Quotient.mkₐ ℂ (sliceIdeal (Coord.A a c) (Pideal n))
        (sliceMap (Coord.A a c) (X y)) := by
  obtain ⟨hGe, hBF⟩ := Ge_rel (toCoord_injective (n := n)) (frP_toCoord a c) (Pideal n)
    (fun i j => relP_min i j a c) (fun j => relP_BA j c) (fun i => relP_AB a i)
  set π := Ideal.Quotient.mkₐ ℂ (sliceIdeal (Coord.A a c) (Pideal n)) with hπ
  cases y with
  | A i j => exact hGe (.A i j)
  | B j i => exact hGe (.B j i)
  | Bp =>
    set Φ : MvPolynomial (Coord n) ℂ →+* _ := (π.comp (sliceMap (Coord.A a c))).toRingHom with hΦ
    set κ : RP a c →+* _ := (π.comp (rename Subtype.val)).toRingHom with hκ
    have hBmat : κ.mapMatrix (BP a c) = Φ.mapMatrix (PLem.polB n) := by
      refine Matrix.ext fun j i => ?_
      exact hBF j i
    have h1 : π (rename Subtype.val (GP a c .Bp)) = (Φ.mapMatrix (PLem.polB n)).adjugate a c := by
      rw [← hBmat, ← RingHom.map_adjugate]
      rfl
    have h2 := Phi_mem (Coord.A a c) (Pideal n) _ (relP_Bp a c)
    rw [map_sub, map_sub, _root_.map_mul, _root_.map_mul, Phi_self, mul_one, sub_eq_zero] at h2
    rw [h1, h2, ← RingHom.map_adjugate]
    rfl

theorem sliceP_eq_ker :
    sliceIdeal (Coord.A a c) (Pideal n) = RingHom.ker (aeval (R := ℂ)
      fun x : {y : Coord n // y ≠ .A a c} =>
        if h : frP a c x.1 = true then
          (X ⟨x, h⟩ : MvPolynomial (Fv NCoord.toCoord a c (frP a c)) ℂ)
        else GP a c x.1) :=
  slice_eq_ker (Coord.A a c) (Pideal n) (frP a c) (GP a c) (GP_self a c) (GP_free a c)
    (GP_ker a c) (GP_rel a c)

theorem mem_elimP_iff (m : Coord n) : m ∈ elimP a c ↔ frP a c m = false := by
  cases m <;> simp [elimP, frP, or_iff_not_imp_left]

theorem kwall_P (hn : 2 ≤ n) :
    kSumAt (projW (tt a c) (.col c)) wP (Pideal n) =
      ∏ m ∈ elimP a c, (1 - expW (projW (tt a c) (.col c) (wP m))) := by
  have hn1 : 1 ≤ n := by omega
  have hpos : IsPositiveGrading (fun x : {x : Coord n // x ≠ .A a c} => rhoW a c (wP x.1)) :=
    ⟨PLem.chiOf (chiVal a c), fun x => by
      rw [chi_rhoW]
      exact chi_wP_pos hn a c x.1 x.2⟩
  have hnzd : ∀ f, X (Coord.A a c) * f ∈ Pideal n → f ∈ Pideal n := by
    intro f hf
    rcases (Pideal_isPrime hn1).mem_or_mem hf with h | h
    · exfalso
      have := GP_ker a c _ h
      rw [aeval_X, GP_self] at this
      exact one_ne_zero this
    · exact h
  rw [kSumAt_eq_of_graph wP (wP_positive hn) (.A a c) (rhoW a c) (rhoW_tt_self a c) hpos
    (Pideal n) Pideal_homogeneous hnzd (frP a c) (GP a c) (GP_isWH a c) (sliceP_eq_ker a c)]
  have hmap : (Finset.univ.filter (fun x : {y : Coord n // y ≠ .A a c} =>
      frP a c x.1 = false)).map (Function.Embedding.subtype _) = elimP a c := by
    ext m
    rw [Finset.mem_map, mem_elimP_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro h
      refine ⟨⟨m, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      rintro rfl
      simp [frP] at h
  rw [← hmap, Finset.prod_map]
  rfl

end VarP

end KWLattice

/-- **(KW1).** For `n ≥ 2` and every box `(a, c)`: modulo `1 - e^{t_ac}`, `𝒦(𝒩)` is the product
of `1 - e^{w}` over the weights `w` of the coordinates eliminated on the slice `A_ac = 1`. -/
theorem kwall_N_lattice (hn : 2 ≤ n) (a c : Fin n) :
    kSumAt (projW (tt a c) (.col c)) wN (Nideal n) =
      ∏ m ∈ elimN a c, (1 - expW (projW (tt a c) (.col c) (wN m))) :=
  KWLattice.kwall_N a c hn

/-- **(KW2).** For `n ≥ 2` and every box `(a, c)`: modulo `1 - e^{t_ac}`, `𝒦(𝒫)` is the product
of `1 - e^{w}` over the weights `w` of the coordinates eliminated on the slice `A_ac = 1`, `B_p`
among them. -/
theorem kwall_P_lattice (hn : 2 ≤ n) (a c : Fin n) :
    kSumAt (projW (tt a c) (.col c)) wP (Pideal n) =
      ∏ m ∈ elimP a c, (1 - expW (projW (tt a c) (.col c) (wP m))) :=
  KWLattice.kwall_P a c hn

end

end Geo
