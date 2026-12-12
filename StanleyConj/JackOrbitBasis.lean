import StanleyConj.JackOrbitSpace
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Determination by the coefficients in one orbit

F. Knop and S. Sahi, *A recursion and a combinatorial formula for Jack polynomials*,
[arXiv:q-alg/9610016v1](https://arxiv.org/abs/q-alg/9610016v1), Lemma 2.3, p. 4, and Theorems
4.8 and 4.10, pp. 9–11, use the space spanned by rearrangements of a composition. We bound the
dimension after taking the Jack limit by specializing minors of the coefficient matrix. The
bound before specialization follows from F. Knop, *Symmetric and Non-Symmetric Quantum Capelli
Polynomials*, [arXiv:q-alg/9603028v1](https://arxiv.org/abs/q-alg/9603028v1), Corollary 2.6,
p. 4.
-/

noncomputable section
open scoped Classical
open KnopInterp JackLimit MvPolynomial Finset
namespace SymFun.KnopSahi
variable {n : ℕ} {a : Fin n → ℕ}

/-- For orbital coefficient functions sampled at exponents of size `|a|`, every square minor
of order greater than the orbit size vanishes. Knop's Corollary 2.6 gives a factorization
through the orbit over `ℚ(q,t)`. Regularity of the entries lets us specialize its determinant
identity. -/
theorem orbital_det_eq_zero {I : Type} [Fintype I] [DecidableEq I]
    (h : Fintype.card ↥(orbitFin a) < Fintype.card I)
    (b : I → Fin n → ℕ) (hb : ∀ i, size (b i) = size a)
    (f : I → (Fin n → ℕ) → K) (hf : ∀ j, Orbital a (f j)) :
    (Matrix.of fun i j => f j (b i)).det = 0 := by
  choose g hg hr using hf
  let M : Matrix I I jackRegular := Matrix.of fun i j =>
    ⟨coeff (mono (b i)) (g j),isInt_iff_mem.mp (hr j _ (hb i)).1⟩
  -- Only M needs regular entries. The two factors are computed over ℚ(q,t).
  let A : Matrix I ↥(orbitFin a) QQt := Matrix.of fun i u => coeff (mono (b i)) (E macQ macT u.val)
  let B : Matrix ↥(orbitFin a) I QQt := Matrix.of fun u j =>
    eval (bar macQ macT u.val) (g j) / eval (bar macQ macT u.val) (E macQ macT u.val)
  have hm : jackRegular.subtype.mapMatrix M = A * B := by
    ext i j
    change coeff (mono (b i)) (g j) = _
    conv_lhs => rw [eq_sum_E_of_mem_orbitSpace generic_macQ_macT (hg j)]
    rw [coeff_sum, Matrix.mul_apply, ← Finset.sum_attach]
    exact sum_congr rfl fun u _ => by
      simp [A,B, coeff_smul, mul_comm]
  have hz : M.det = 0 := by
    apply jackRegular.subtype_injective
    rw [map_zero, RingHom.map_det, hm]
    by_contra hn
    have hx := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))] at hx
    exact h.not_ge hx
  have he : (Matrix.of fun i j => f j (b i)) = atJack.mapMatrix M := by
    ext i j
    exact (hr j _ (hb i)).2.symm
  rw [he, ← RingHom.map_det, hz, map_zero]

/-- Suppose the orbital functions `gᵢ` have coefficient matrix `c I` on the orbit of `a`, with
`c ≠ 0`. For any orbital `f` and `|b| = |a|`, we have `c f(b) = ∑ᵢ gᵢ(b) f(i)`. This recovers
every coefficient in that degree from the orbit coefficients. -/
theorem orbital_expand_of_diagonal (g : ↥(orbitFin a) → (Fin n → ℕ) → K) (hg : ∀ j, Orbital a (g j))
    {c : K} (hc : c ≠ 0) (hd : ∀ i j : ↥(orbitFin a), g j i.val = if i = j then c else 0)
    {f : (Fin n → ℕ) → K} (hf : Orbital a f)
    {b : Fin n → ℕ} (hb : size b = size a) :
    f b * c = ∑ i : ↥(orbitFin a), g i b * f i.val := by
  let e : ↥(orbitFin a) ⊕ Unit → Fin n → ℕ := Sum.elim Subtype.val (fun _ => b)
  let F : ↥(orbitFin a) ⊕ Unit → (Fin n → ℕ) → K := Sum.elim g (fun _ => f)
  have he : ∀ i, size (e i) = size a := by
    rintro (i|i)
    · exact size_eq_of_inOrbit (mem_orbitFin.mp i.prop)
    · exact hb
  have hF : ∀ i, Orbital a (F i) := by rintro (i|i); exact hg i; exact hf
  have h := orbital_det_eq_zero (by simp) e he F hF
  let B : Matrix ↥(orbitFin a) Unit K := Matrix.of fun i _ => f i.val
  let D : Matrix Unit Unit K := Matrix.of fun _ _ => f b
  let L : Matrix Unit ↥(orbitFin a) K := Matrix.of fun _ i => g i b
  have hm : (Matrix.of fun i j => F j (e i)) =
      Matrix.fromBlocks (c • (1 : Matrix ↥(orbitFin a) ↥(orbitFin a) K)) B L D := by
    ext (i|i) (j|j) <;> simp [Matrix.one_apply, F, e, B, L, D, hd, mul_ite]
  have hu : IsUnit (c • (1 : Matrix ↥(orbitFin a) ↥(orbitFin a) K)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)
  let := hu.invertible
  rw [hm, Matrix.det_fromBlocks₁₁, Matrix.det_smul, Matrix.det_one, mul_one,
    mul_eq_zero, or_iff_right (pow_ne_zero _ hc), Matrix.det_unique] at h
  have hi : ⅟(c • (1 : Matrix ↥(orbitFin a) ↥(orbitFin a) K)) = c⁻¹ • (1 : Matrix ↥(orbitFin a) ↥(orbitFin a) K) := by
    apply invOf_eq_right_inv
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [hi, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, sub_eq_zero, smul_eq_mul] at h
  change f b = c⁻¹ * ∑ i : ↥(orbitFin a), g i b * f i.val at h
  rw [h, mul_comm, mul_inv_cancel_left₀ hc]

end SymFun.KnopSahi
