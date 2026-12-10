import StanleyConj.GeoVarieties
import StanleyConj.GeoExternal
import StanleyConj.GeoKrullProofs
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lemmas on `𝒩`

Proves that the vanishing ideal `Nideal n` of the variety `𝒩` of `GeoVarieties.lean` is prime and
homogeneous, that `𝒩` is closed, and that `ℂ[A, B]/Nideal n` has Krull dimension at least `n²`.
Hence `𝒩` is irreducible of dimension at least `n²`. These facts are used by the walls of the
`K`-polynomial (`GeoKWalls.lean`).

The proofs use a polynomial parametrization of `𝒩`. For vectors `u, v, z, w` put
`P(u, z) = (z·u) I - u zᵀ` and `Q(v, w) = (v·w) I - w vᵀ`, so that `P(u, z) u = 0` and
`vᵀ Q(v, w) = 0`. For `n ≥ 1`, `𝒩` is the image of the map
`(s, u, v, z, w, M) ↦ (s u vᵀ, Q(v, w) M P(u, z))` (`NParam.pt_mem`, `NParam.exists_pt`). A point
`(A, B)` of `𝒩` is `A = s a bᵀ` with `a, b ≠ 0`, `B a = 0`, `bᵀ B = 0`, with `s = 0` when `A = 0`.
With `a_k ≠ 0`, `b_l ≠ 0`, `z = e_k`, `w = e_l` and `M = B/(a_k b_l)` it is the image of
`(s, a, b, z, w, M)`.

* `Nideal n` is the kernel of the ring map `NParam.Phi` from `ℂ[A, B]` to the polynomial ring of
  the parameters (`NParam.Nideal_eq_ker`), so it is prime.
* `NParam.Phi` respects degrees for the grading `s ↦ 0`, `u_i ↦ row_i`, `v_j ↦ col_j`,
  `z_i ↦ -row_i`, `w_j ↦ -col_j`, `M_kl ↦ β - col_k - row_l` of the parameters, so its kernel is
  homogeneous.
* Consider the `n²` coordinates `A_ij` with `i = 0` or `j = 0` and `B_ij` with `i, j ≠ 0`. Every
  value of them with `A_00 ≠ 0` is attained at a point of `𝒩` (`NParam.exists_point`). Hence they
  are algebraically independent modulo `Nideal n`.
* `𝒩` is the zero set of the `2 × 2` minors of `A`, the entries of `AB` and `BA`, and `det B`.

The irreducibility of `det B` (`irreducible_det`, `GeoDet.lean`) is not used.

**Sources.** `geo_section_draft.tex` (version of 5 December 2026), Lemma `geo:lem:resolution`
(`𝒩` is irreducible of dimension `n²`), which is ours and unpublished. The proof there uses a
resolution of `𝒩` by a vector bundle. The proofs here use the parametrization instead.
-/

open MvPolynomial Matrix

namespace Geo

noncomputable section

variable {n : ℕ}

namespace NParam

/-- A matrix `a bᵀ` has rank at most one. -/
theorem rank_vecMulVec_le (a b : Fin n → ℂ) : (vecMulVec a b).rank ≤ 1 := by
  rw [vecMulVec_eq Unit]
  refine (rank_mul_le_left _ _).trans ?_
  exact (rank_le_card_width _).trans (by simp)

/-- A matrix of rank at most one is `a bᵀ`. -/
theorem exists_vecMulVec_of_rank_le_one (A : Matrix (Fin n) (Fin n) ℂ) (h : A.rank ≤ 1) :
    ∃ a b : Fin n → ℂ, A = vecMulVec a b := by
  rw [Matrix.rank, finrank_le_one_iff] at h
  obtain ⟨v, hv⟩ := h
  have : ∀ j, ∃ c : ℂ, c • (v : Fin n → ℂ) = A *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨c, hc⟩ := hv ⟨A *ᵥ Pi.single j 1, LinearMap.mem_range_self A.mulVecLin _⟩
    exact ⟨c, by rw [← Submodule.coe_smul, hc]⟩
  choose c hc using this
  refine ⟨v, c, ?_⟩
  ext i j
  have := congr_fun (hc j) i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this
  simp [vecMulVec_apply, ← this, mul_comm]

/-- A matrix whose `2 × 2` minors vanish is `a bᵀ`. -/
theorem exists_vecMulVec_of_minors (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i k j l, A i j * A k l - A i l * A k j = 0) :
    ∃ a b : Fin n → ℂ, A = vecMulVec a b := by
  by_cases hA : A = 0
  · exact ⟨0, 0, by rw [hA]; ext; simp [vecMulVec_apply]⟩
  · obtain ⟨k, l, hkl⟩ : ∃ k l, A k l ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hA (by ext i j; exact hc i j)
    refine ⟨fun i => A i l / A k l, fun j => A k j, ?_⟩
    ext i j
    have := h i k j l
    simp only [vecMulVec_apply]
    field_simp
    linear_combination this

section Ring

variable {R : Type*} [CommRing R]

/-- The outer product `a 0ᵀ` with the zero vector is the zero matrix. -/
theorem vecMulVec_zero' (a : Fin n → R) : vecMulVec a (0 : Fin n → R) = 0 := by
  ext; simp [vecMulVec_apply]

theorem zero_vecMulVec' (b : Fin n → R) : vecMulVec (0 : Fin n → R) b = 0 := by
  ext; simp [vecMulVec_apply]

/-- For vectors `a`, `b` and a square matrix `N`, `(a bᵀ) N = a (bᵀ N)`. -/
theorem vecMulVec_mul' (a b : Fin n → R) (N : Matrix (Fin n) (Fin n) R) :
    vecMulVec a b * N = vecMulVec a (b ᵥ* N) := by
  ext i j
  simp [vecMulVec_apply, mul_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- For a square matrix `N` and vectors `a`, `b`, `N (a bᵀ) = (N a) bᵀ`. -/
theorem mul_vecMulVec' (N : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    N * vecMulVec a b = vecMulVec (N *ᵥ a) b := by
  ext i j
  simp [vecMulVec_apply, mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The matrix `P(u, z) = (z·u) I - u zᵀ`. It satisfies `P(u, z) u = 0` (`Pm_mulVec`). -/
def Pm (u z : Fin n → R) : Matrix (Fin n) (Fin n) R := (z ⬝ᵥ u) • 1 - vecMulVec u z

/-- The matrix `Q(v, w) = (v·w) I - w vᵀ`. It satisfies `vᵀ Q(v, w) = 0` (`vecMul_Qm`). -/
def Qm (v w : Fin n → R) : Matrix (Fin n) (Fin n) R := (v ⬝ᵥ w) • 1 - vecMulVec w v

theorem mul_Pm (B : Matrix (Fin n) (Fin n) R) (u z : Fin n → R) :
    B * Pm u z = (z ⬝ᵥ u) • B - vecMulVec (B *ᵥ u) z := by
  rw [Pm, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, mul_vecMulVec']

theorem Qm_mul (B : Matrix (Fin n) (Fin n) R) (v w : Fin n → R) :
    Qm v w * B = (v ⬝ᵥ w) • B - vecMulVec w (v ᵥ* B) := by
  rw [Qm, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, vecMulVec_mul']

theorem vecMulVec_mulVec' (a b x : Fin n → R) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp [vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

/-- For vectors `x`, `a`, `b`, `xᵀ (a bᵀ) = (x·a) bᵀ`. -/
theorem vecMul_vecMulVec' (x a b : Fin n → R) : x ᵥ* vecMulVec a b = (x ⬝ᵥ a) • b := by
  ext i
  simp only [vecMulVec_apply, vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem vecMul_smul_one (v : Fin n → R) (c : R) : v ᵥ* (c • (1 : Matrix (Fin n) (Fin n) R)) =
    c • v := by
  ext i
  simp [vecMul, dotProduct, one_apply, mul_comm]

theorem Pm_mulVec (u z : Fin n → R) : Pm u z *ᵥ u = 0 := by
  rw [Pm, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec', sub_self]

theorem vecMul_Qm (v w : Fin n → R) : v ᵥ* Qm v w = 0 := by
  rw [Qm, vecMul_sub, vecMul_smul_one, vecMul_vecMulVec', dotProduct_comm, sub_self]

/-- A ring homomorphism `f` applied to an entry of `P(u, z)` gives the same entry of
`P(f ∘ u, f ∘ z)`. -/
theorem map_Pm {S : Type*} [CommRing S] (f : R →+* S) (u z : Fin n → R) (l i : Fin n) :
    f (Pm u z l i) = Pm (f ∘ u) (f ∘ z) l i := by
  by_cases h : l = i <;> simp [Pm, dotProduct, map_sum, one_apply, h, vecMulVec_apply]

/-- A ring homomorphism `f` applied to an entry of `Q(v, w)` gives the same entry of
`Q(f ∘ v, f ∘ w)`. -/
theorem map_Qm {S : Type*} [CommRing S] (f : R →+* S) (v w : Fin n → R) (j k : Fin n) :
    f (Qm v w j k) = Qm (f ∘ v) (f ∘ w) j k := by
  by_cases h : j = k <;> simp [Qm, dotProduct, map_sum, one_apply, h, vecMulVec_apply]

end Ring

/-- The parameters `s`, `u_i`, `v_j`, `z_i`, `w_j`, `M_kl` of `𝒩`. -/
inductive PCoord (n : ℕ) where
  | s
  | u (i : Fin n)
  | v (j : Fin n)
  | z (i : Fin n)
  | w (j : Fin n)
  | M (k l : Fin n)

/-- The point of `𝕍` with `A = s u vᵀ` and `B = Q(v, w) M P(u, z)`. -/
def pt (s : ℂ) (u v z w : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : NCoord n → ℂ
  | .A i j => s * u i * v j
  | .B j i => (Qm v w * M * Pm u z) j i

/-- For `n ≥ 1` every point `pt s u v z w M` lies in `𝒩`. -/
theorem pt_mem (hn : 1 ≤ n) (s : ℂ) (u v z w : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    pt s u v z w M ∈ Nset n := by
  have hA : matA (pt s u v z w M) = vecMulVec (s • u) v := by
    ext i j; simp [matA, pt, vecMulVec_apply]
  have hB : matB (pt s u v z w M) = Qm v w * M * Pm u z := by ext j i; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA]; exact rank_vecMulVec_le _ _
  · rw [hA, hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, vecMulVec_mul', vecMul_Qm,
      vecMulVec_zero', Matrix.zero_mul, Matrix.zero_mul]
  · rw [hA, hB, Matrix.mul_assoc, mul_vecMulVec', mulVec_smul, Pm_mulVec, smul_zero,
      zero_vecMulVec', Matrix.mul_zero]
  · rw [hB, det_mul, det_mul]
    have : (Pm u z).det = 0 := by
      by_cases hu : u = 0
      · subst hu
        haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have : Pm (0 : Fin n → ℂ) z = 0 := by ext; simp [Pm, vecMulVec_apply]
        rw [this, det_zero]
      · exact exists_mulVec_eq_zero_iff.mp ⟨u, hu, Pm_mulVec u z⟩
    rw [this, mul_zero]

theorem exists_ne_zero_apply {a : Fin n → ℂ} (ha : a ≠ 0) : ∃ k, a k ≠ 0 := by
  by_contra h
  push_neg at h
  exact ha (funext h)

/-- Every point of `𝒩` is a point `pt s u v z w M`. -/
theorem exists_pt (x : NCoord n → ℂ) (hx : x ∈ Nset n) :
    ∃ s u v z w M, pt (n := n) s u v z w M = x := by
  obtain ⟨hr, hAB, hBA, hdet⟩ := hx
  obtain ⟨s, a, b, hA, ha, hb, hBa, hbB⟩ : ∃ (s : ℂ) (a b : Fin n → ℂ),
      matA x = s • vecMulVec a b ∧ a ≠ 0 ∧ b ≠ 0 ∧ matB x *ᵥ a = 0 ∧ b ᵥ* matB x = 0 := by
    by_cases hA0 : matA x = 0
    · obtain ⟨a, ha, hBa⟩ := exists_mulVec_eq_zero_iff.mpr hdet
      obtain ⟨b, hb, hbB⟩ := exists_vecMul_eq_zero_iff.mpr hdet
      exact ⟨0, a, b, by rw [hA0, zero_smul], ha, hb, hBa, hbB⟩
    · obtain ⟨a, b, hab⟩ := exists_vecMulVec_of_rank_le_one _ hr
      have ha : a ≠ 0 := by rintro rfl; apply hA0; rw [hab]; ext; simp [vecMulVec_apply]
      have hb : b ≠ 0 := by rintro rfl; apply hA0; rw [hab]; ext; simp [vecMulVec_apply]
      obtain ⟨k, hk⟩ := exists_ne_zero_apply ha
      obtain ⟨l, hl⟩ := exists_ne_zero_apply hb
      refine ⟨1, a, b, by rw [one_smul, hab], ha, hb, ?_, ?_⟩
      · rw [hab, mul_vecMulVec'] at hBA
        ext i
        have := congr_fun (congr_fun hBA i) l
        simp only [vecMulVec_apply, Matrix.zero_apply] at this
        simpa [hl] using this
      · rw [hab, vecMulVec_mul'] at hAB
        ext j
        have := congr_fun (congr_fun hAB k) j
        simp only [vecMulVec_apply, Matrix.zero_apply] at this
        simpa [hk] using this
  obtain ⟨k, hk⟩ := exists_ne_zero_apply ha
  obtain ⟨l, hl⟩ := exists_ne_zero_apply hb
  refine ⟨s, a, b, Pi.single k 1, Pi.single l 1, (a k * b l)⁻¹ • matB x, ?_⟩
  have hQBP : Qm b (Pi.single l 1) * ((a k * b l)⁻¹ • matB x) * Pm a (Pi.single k 1) =
      matB x := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, mul_Pm, hBa, zero_vecMulVec',
      sub_zero, Matrix.mul_smul, Qm_mul, hbB, vecMulVec_zero', sub_zero, smul_smul, smul_smul]
    simp only [single_dotProduct, dotProduct_single, one_mul, mul_one]
    rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hk hl), one_smul]
  funext m
  cases m with
  | A i j =>
    have := congr_fun (congr_fun hA i) j
    simp only [matA, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at this
    simp only [pt, this]
    ring
  | B j i =>
    have := congr_fun (congr_fun hQBP j) i
    simpa [pt, matB] using this

/-- The polynomial ring of the parameters. -/
abbrev PRing (n : ℕ) := MvPolynomial (PCoord n) ℂ

/-- The coordinates of the generic point `pt`, as polynomials in the parameters. -/
def Psi : NCoord n → PRing n
  | .A i j => X PCoord.s * X (PCoord.u i) * X (PCoord.v j)
  | .B j i => (Qm (fun j => X (PCoord.v j)) (fun j => X (PCoord.w j)) *
      Matrix.of (fun k l => X (PCoord.M k l)) *
      Pm (fun i => X (PCoord.u i)) (fun i => X (PCoord.z i)) :
        Matrix (Fin n) (Fin n) (PRing n)) j i

/-- The ring map `ℂ[A, B] → ℂ[s, u, v, z, w, M]` of the parametrization. -/
def Phi : MvPolynomial (NCoord n) ℂ →ₐ[ℂ] PRing n := aeval Psi

theorem eval_Psi (y : PCoord n → ℂ) (m : NCoord n) :
    eval y (Psi m) = pt (y .s) (fun i => y (.u i)) (fun j => y (.v j)) (fun i => y (.z i))
      (fun j => y (.w j)) (Matrix.of fun k l => y (.M k l)) m := by
  cases m with
  | A i j => simp [Psi, pt]
  | B j i =>
    simp only [Psi, pt, mul_apply, map_sum, _root_.map_mul, map_Pm, map_Qm]
    simp [Function.comp_def]

theorem eval_Phi (y : PCoord n → ℂ) (f : MvPolynomial (NCoord n) ℂ) :
    eval y (Phi f) = eval (fun m => eval y (Psi m)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [Phi]
  | add p q hp hq => simp [hp, hq]
  | mul_X p m hp => rw [_root_.map_mul, _root_.map_mul, hp, _root_.map_mul]; simp [Phi]

/-- For `n ≥ 1`, `Nideal n` is the kernel of the parametrization. -/
theorem Nideal_eq_ker (hn : 1 ≤ n) : Nideal n = RingHom.ker (Phi (n := n)) := by
  ext f
  simp only [Nideal, mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro hf
    apply MvPolynomial.funext
    intro y
    rw [eval_Phi, map_zero]
    apply hf
    rw [show (fun m => eval y (Psi m)) = _ from funext (eval_Psi y)]
    exact pt_mem hn _ _ _ _ _ _
  · intro hf x hx
    obtain ⟨s, u, v, z, w, M, rfl⟩ := exists_pt x hx
    let y : PCoord n → ℂ := fun p => match p with
      | .s => s | .u i => u i | .v j => v j | .z i => z i | .w j => w j | .M k l => M k l
    have : pt s u v z w M = fun m => eval y (Psi m) := by
      funext m; rw [eval_Psi]; rfl
    rw [this, aeval_eq_eval, ← eval_Phi, hf, map_zero]

/-- The grading of the parameters for which `Phi` respects degrees: `s ↦ 0`, `u_i ↦ row_i`,
`v_j ↦ col_j`, `z_i ↦ -row_i`, `w_j ↦ -col_j`, `M_kl ↦ β - col_k - row_l`. -/
def wPC : PCoord n → Wt n
  | .s => 0
  | .u i => row i
  | .v j => col j
  | .z i => -row i
  | .w j => -col j
  | .M k l => bet - col k - row l

theorem isWH_X (p : PCoord n) : IsWeightedHomogeneous wPC (X p : PRing n) (wPC p) :=
  isWeightedHomogeneous_X ℂ wPC p

/-- The difference of two polynomials in the parameters that are homogeneous of degree `γ` for the
grading `wPC` is homogeneous of degree `γ`. -/
theorem isWH_sub {φ ψ : PRing n} {γ : Wt n} (hφ : IsWeightedHomogeneous wPC φ γ)
    (hψ : IsWeightedHomogeneous wPC ψ γ) : IsWeightedHomogeneous wPC (φ - ψ) γ :=
  (weightedHomogeneousSubmodule ℂ wPC γ).sub_mem hφ hψ

theorem isWH_of_eq {φ : PRing n} {γ δ : Wt n} (h : IsWeightedHomogeneous wPC φ γ) (e : γ = δ) :
    IsWeightedHomogeneous wPC φ δ :=
  e ▸ h

theorem Qm_hom (j k : Fin n) :
    IsWeightedHomogeneous wPC
      (Qm (fun j => X (PCoord.v j)) (fun j => X (PCoord.w j)) j k : PRing n) (col k - col j) := by
  simp only [Qm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, one_apply]
  apply isWH_sub
  · by_cases h : j = k
    · subst h
      simp only [if_true, mul_one, dotProduct]
      refine isWH_of_eq (IsWeightedHomogeneous.sum _ _ 0 fun t _ =>
        isWH_of_eq ((isWH_X _).mul (isWH_X _)) ?_) ?_
      · simp [wPC]
      · simp
    · simp only [h, if_false, mul_zero]
      exact isWeightedHomogeneous_zero ℂ wPC _
  · exact isWH_of_eq ((isWH_X _).mul (isWH_X _)) (by simp only [wPC]; abel)

theorem Pm_hom (l i : Fin n) :
    IsWeightedHomogeneous wPC
      (Pm (fun i => X (PCoord.u i)) (fun i => X (PCoord.z i)) l i : PRing n) (row l - row i) := by
  simp only [Pm, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, one_apply]
  apply isWH_sub
  · by_cases h : l = i
    · subst h
      simp only [if_true, mul_one, dotProduct]
      refine isWH_of_eq (IsWeightedHomogeneous.sum _ _ 0 fun t _ =>
        isWH_of_eq ((isWH_X _).mul (isWH_X _)) ?_) ?_
      · simp [wPC]
      · simp
    · simp only [h, if_false, mul_zero]
      exact isWeightedHomogeneous_zero ℂ wPC _
  · exact isWH_of_eq ((isWH_X _).mul (isWH_X _)) (by simp only [wPC]; abel)

/-- Each coordinate `Psi m` is homogeneous of degree `wN m`. -/
theorem Psi_hom (m : NCoord n) : IsWeightedHomogeneous wPC (Psi m) (wN m) := by
  cases m with
  | A i j =>
    exact isWH_of_eq (((isWH_X _).mul (isWH_X _)).mul (isWH_X _))
      (by simp only [wPC, wN, wP, NCoord.toCoord, tt]; abel)
  | B j i =>
    simp only [Psi, mul_apply, Finset.sum_mul, of_apply]
    refine IsWeightedHomogeneous.sum _ _ _ fun l _ => IsWeightedHomogeneous.sum _ _ _ fun k _ =>
      isWH_of_eq (((Qm_hom j k).mul (isWH_X _)).mul (Pm_hom l i)) ?_
    simp only [wPC, wN, wP, NCoord.toCoord, tt]
    abel

theorem Phi_monomial_hom (d : NCoord n →₀ ℕ) (c : ℂ) :
    IsWeightedHomogeneous wPC (Phi (monomial d c)) (Finsupp.weight wN d) := by
  rw [Phi, aeval_monomial, algebraMap_eq]
  refine isWH_of_eq ((isWeightedHomogeneous_C wPC c).mul
    (IsWeightedHomogeneous.prod d.support (fun m => Psi m ^ d m) (fun m => d m • wN m)
      fun m _ => (Psi_hom m).pow (d m))) ?_
  simp [Finsupp.weight_apply, Finsupp.sum]

/-- `Phi` commutes with taking homogeneous components. -/
theorem Phi_component (γ : Wt n) (f : MvPolynomial (NCoord n) ℂ) :
    weightedHomogeneousComponent wPC γ (Phi f) = Phi (weightedHomogeneousComponent wN γ f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    by_cases h : Finsupp.weight wN d = γ
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_same
        (isWeightedHomogeneous_monomial wN d c h),
        IsWeightedHomogeneous.weightedHomogeneousComponent_same (h ▸ Phi_monomial_hom d c)]
    · rw [IsWeightedHomogeneous.weightedHomogeneousComponent_ne γ
        (isWeightedHomogeneous_monomial wN d c rfl) (Ne.symm h), map_zero,
        IsWeightedHomogeneous.weightedHomogeneousComponent_ne γ (Phi_monomial_hom d c)
          (Ne.symm h)]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The `n²` coordinates `A_ij` with `i = i₀` or `j = i₀`, and `B_ij` with `i, j ≠ i₀`. -/
def sel (i0 : Fin n) (p : Fin n × Fin n) : NCoord n :=
  if p.1 = i0 ∨ p.2 = i0 then .A p.1 p.2 else .B p.1 p.2

/-- Every value of the coordinates `sel i0` with `A_{i₀i₀} ≠ 0` is attained on `𝒩`. -/
theorem exists_point (hn : 1 ≤ n) (i0 : Fin n) (y : Fin n × Fin n → ℂ) (hy : y (i0, i0) ≠ 0) :
    ∃ x ∈ Nset n, ∀ p, x (sel i0 p) = y p := by
  refine ⟨pt (y (i0, i0)) (fun i => y (i, i0) / y (i0, i0)) (fun j => y (i0, j) / y (i0, i0))
    (Pi.single i0 1) (Pi.single i0 1) (Matrix.of fun k l => y (k, l)),
    pt_mem hn _ _ _ _ _ _, ?_⟩
  rintro ⟨i, j⟩
  simp only [sel]
  split_ifs with h
  · simp only [pt]
    rcases h with rfl | rfl
    · field_simp
    · field_simp
  · push_neg at h
    simp only [pt]
    have hQ : ∀ k, Qm (fun j => y (i0, j) / y (i0, i0)) (Pi.single i0 1) i k =
        (1 : Matrix (Fin n) (Fin n) ℂ) i k := by
      intro k
      simp [Qm, dotProduct_single, vecMulVec_apply, Pi.single_eq_of_ne h.1, div_self hy]
    have hP : ∀ l, Pm (fun i => y (i, i0) / y (i0, i0)) (Pi.single i0 1) l j =
        (1 : Matrix (Fin n) (Fin n) ℂ) l j := by
      intro l
      simp [Pm, single_dotProduct, vecMulVec_apply, Pi.single_eq_of_ne h.2, div_self hy]
    simp [mul_apply, hQ, hP, one_apply]

end NParam

open NParam

/-- For `n ≥ 1`, the vanishing ideal `Nideal n` of `𝒩` is prime. Hence `𝒩` is irreducible. -/
theorem Nideal_isPrime (hn : 1 ≤ n) : (Nideal n).IsPrime := by
  rw [Nideal_eq_ker hn]
  exact RingHom.ker_isPrime _

/-- The vanishing ideal `Nideal n` of `𝒩` is homogeneous for the weights `wN` of `𝕍`, so `𝒩` is
stable under the torus. -/
theorem Nideal_homogeneous : IsHomogeneousIdeal (wN (n := n)) (Nideal n) := by
  intro f hf γ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nideal, mem_vanishingIdeal_iff]
    intro x hx
    exfalso
    have := hx.2.2.2
    rw [det_isEmpty] at this
    exact one_ne_zero this
  · rw [Nideal_eq_ker hn, RingHom.mem_ker] at hf ⊢
    rw [← Phi_component, hf, map_zero]

/-- For `n ≥ 1`, the Krull dimension of `ℂ[A, B]/Nideal n`, the dimension of `𝒩`, is at least
`n²`. -/
theorem le_krullDim_Nideal (hn : 1 ≤ n) :
    ((n ^ 2 : ℕ) : WithBot ℕ∞) ≤ krullDim (Nideal n) := by
  let i0 : Fin n := ⟨0, hn⟩
  let e : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (sq n)).trans finProdFinEquiv.symm
  let φ : MvPolynomial (Fin (n ^ 2)) ℂ →ₐ[ℂ] MvPolynomial (NCoord n) ℂ ⧸ Nideal n :=
    (Ideal.Quotient.mkₐ ℂ (Nideal n)).comp (rename (sel i0 ∘ e))
  refine le_krullDim_of_injective (Nideal n) (Nideal_isPrime hn) (n ^ 2) φ ?_
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hmem : rename (sel i0 ∘ e) g ∈ Nideal n := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact hg
  have key : ∀ t : Fin (n ^ 2) → ℂ, t (e.symm (i0, i0)) ≠ 0 → eval t g = 0 := by
    intro t ht
    obtain ⟨x, hx, hxs⟩ := exists_point hn i0 (t ∘ e.symm) ht
    have := (mem_vanishingIdeal_iff.mp hmem) x hx
    have hxt : x ∘ sel i0 ∘ e = t := by
      funext q
      simp [hxs]
    rwa [aeval_eq_eval, eval_rename, hxt] at this
  have h0 : X (e.symm (i0, i0)) * g = 0 := by
    apply MvPolynomial.funext
    intro t
    by_cases ht : t (e.symm (i0, i0)) = 0
    · simp [ht]
    · simp [key t ht]
  exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero _)

/-- `𝒩` is closed: the zero set of its vanishing ideal is `𝒩` itself. -/
theorem zeroLocus_Nideal : zeroLocus ℂ (Nideal n) = Nset n := by
  refine le_antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  rw [mem_zeroLocus_iff] at hx
  have hv : ∀ f : MvPolynomial (NCoord n) ℂ, (∀ y ∈ Nset n, eval y f = 0) → eval x f = 0 :=
    fun f hf => hx f (mem_vanishingIdeal_iff.mpr hf)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_vecMulVec_of_minors (matA x) fun i k j l => by
      have := hv (X (NCoord.A i j) * X (NCoord.A k l) - X (NCoord.A i l) * X (NCoord.A k j)) (by
        intro y hy
        obtain ⟨a, b, hab⟩ := exists_vecMulVec_of_rank_le_one _ hy.1
        have h1 : ∀ i j, y (NCoord.A i j) = a i * b j := fun i j => congr_fun (congr_fun hab i) j
        simp only [map_sub, _root_.map_mul, eval_X, h1]
        ring)
      simpa [matA] using this
    rw [hab]
    exact NParam.rank_vecMulVec_le a b
  · ext i k
    have := hv (∑ j, X (NCoord.A i j) * X (NCoord.B j k)) (by
      intro y hy
      have := congr_fun (congr_fun hy.2.1 i) k
      simpa [matA, matB, mul_apply] using this)
    simpa [matA, matB, mul_apply] using this
  · ext j l
    have := hv (∑ i, X (NCoord.B j i) * X (NCoord.A i l)) (by
      intro y hy
      have := congr_fun (congr_fun hy.2.2.1 j) l
      simpa [matA, matB, mul_apply] using this)
    simpa [matA, matB, mul_apply] using this
  · have hdet : ∀ y : NCoord n → ℂ, eval y (Matrix.det (Matrix.of fun j i =>
        (X (NCoord.B j i) : MvPolynomial (NCoord n) ℂ))) = (matB y).det := by
      intro y
      rw [RingHom.map_det]
      congr 1
      ext j i
      simp [matB]
    have := hv _ (fun y hy => (hdet y).trans hy.2.2.2)
    rwa [hdet] at this

end

end Geo
