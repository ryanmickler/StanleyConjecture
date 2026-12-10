import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

/-!
# Matrices that normalize a separating set of diagonal matrices

This file proves that an invertible matrix `g` with `g d = d' g` for a diagonal `d'`, for every
`d` in a set `D` of diagonal matrices whose diagonals separate the coordinates, is a diagonal
matrix times a permutation matrix, and that a matrix that commutes with every element of `D` is
diagonal. For the diagonal matrices of a torus
with pairwise different weights on the coordinates, `D` can be taken to be the image of the torus.
It generalizes `S6.torusNormalizer` (`S6GeomGroup.lean`), the case of all invertible diagonal
`6 × 6` matrices.

**Sources.** `positivity_notes.md` (`stanley/hidden_structure_2/`), §58 (8 December 2026, names
corrected 9 December 2026, refereed, repairs applied), Lemma 58.2: the step "the weights of `S` on
the basis vectors are different, so an element that normalizes `S` permutes the lines of the basis
vectors: it is monomial", and the step "the centralizer of `S_0` in `GL(E)` is `𝔻`, because the
weights are different". The results are ours and unpublished.

* `entry_eq_zero_of_normalizes`: if `g d = d' g` with `d'` diagonal for every `d ∈ D`, a row of `g`
  has at most one nonzero entry.
* `isDiagMulPerm_of_normalizes`: an invertible such `g` is a diagonal matrix with nonzero diagonal
  times a permutation matrix.
* `isDiag_of_commutes`: a matrix that commutes with every `d ∈ D` is diagonal.
-/

namespace UnionCorr

namespace MonSymm

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- For a diagonal matrix `d`, `(g d) k l = g k l · d l l`. -/
theorem mul_isDiag_apply {d : Matrix σ σ ℂ} (hd : d.IsDiag) (g : Matrix σ σ ℂ) (k l : σ) :
    (g * d) k l = g k l * d l l := by
  conv_lhs => rw [← hd.diagonal_diag]
  rw [Matrix.mul_diagonal]
  rfl

/-- For a diagonal matrix `d`, `(d g) k l = d k k · g k l`. -/
theorem isDiag_mul_apply {d : Matrix σ σ ℂ} (hd : d.IsDiag) (g : Matrix σ σ ℂ) (k l : σ) :
    (d * g) k l = d k k * g k l := by
  conv_lhs => rw [← hd.diagonal_diag]
  rw [Matrix.diagonal_mul]
  rfl

/-- **A row of a matrix that normalizes a separating set of diagonal matrices has at most one
nonzero entry.** Let every `d ∈ D` be diagonal, let the diagonals of the elements of `D` separate
the coordinates, and let `g d = d' g` with `d'` diagonal for every `d ∈ D`. If `g k l ≠ 0` and
`l' ≠ l`, then `g k l' = 0`. -/
theorem entry_eq_zero_of_normalizes (D : Set (Matrix σ σ ℂ)) (hD : ∀ d ∈ D, d.IsDiag)
    (hsep : ∀ m m', m ≠ m' → ∃ d ∈ D, d m m ≠ d m' m') (g : Matrix σ σ ℂ)
    (h : ∀ d ∈ D, ∃ d' : Matrix σ σ ℂ, d'.IsDiag ∧ g * d = d' * g) {k l l' : σ}
    (hkl : g k l ≠ 0) (hl : l ≠ l') : g k l' = 0 := by
  by_contra hkl'
  obtain ⟨d, hdD, hd⟩ := hsep l l' hl
  obtain ⟨d', hd', hgd⟩ := h d hdD
  have h1 := congrFun (congrFun hgd k) l
  have h2 := congrFun (congrFun hgd k) l'
  rw [mul_isDiag_apply (hD d hdD), isDiag_mul_apply hd'] at h1 h2
  apply hd
  have h3 : d l l = d' k k := mul_left_cancel₀ hkl (by rw [h1, mul_comm])
  have h4 : d l' l' = d' k k := mul_left_cancel₀ hkl' (by rw [h2, mul_comm])
  rw [h3, h4]

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §58, proof of Lemma 58.2: "The
weights of S on the basis vectors are different, so an element that normalizes S permutes the lines
of the basis vectors: it is monomial."

In TeX: let $g d = d' g$ with $d'$ diagonal. Then $g_{kl} d_{ll} = d'_{kk} g_{kl}$, so two nonzero
entries $g_{kl}, g_{kl'}$ of one row give $d_{ll} = d_{l'l'}$ for every $d \in D$, which the
separation excludes. A row of the invertible $g$ is not zero, so it has exactly one nonzero entry,
in the column $p(k)$. If a column $c$ is no $p(k)$, it is zero, and then $\det g = 0$. So $p$ is
surjective, hence a permutation, and $g = \mathrm{diag}(g_{k,p(k)})_k \cdot P_p$ with
$(P_p)_{kl} = [p(k) = l]$. This is the proof of `S6.torusNormalizer` with the set `D` in place of
the single diagonal matrix with the entries `1, …, 6`. -/
/-- **An invertible matrix that normalizes a separating set of diagonal matrices is monomial**
(Lemma 58.2 of the notes). Let every `d ∈ D` be diagonal, let the diagonals of the elements of `D`
separate the coordinates, let `g` be invertible, and let `g d = d' g` with `d'` diagonal for every
`d ∈ D`. Then `g` is a diagonal matrix with nonzero diagonal `v` times the permutation matrix of a
permutation `p`, whose entry `(k, l)` is `1` if `p k = l` and `0` otherwise. -/
theorem isDiagMulPerm_of_normalizes (D : Set (Matrix σ σ ℂ)) (hD : ∀ d ∈ D, d.IsDiag)
    (hsep : ∀ m m', m ≠ m' → ∃ d ∈ D, d m m ≠ d m' m') (g : Matrix σ σ ℂ) (hg : IsUnit g.det)
    (h : ∀ d ∈ D, ∃ d' : Matrix σ σ ℂ, d'.IsDiag ∧ g * d = d' * g) :
    ∃ (p : Equiv.Perm σ) (v : σ → ℂ), (∀ m, v m ≠ 0) ∧ g = Matrix.diagonal v * p.permMatrix ℂ := by
  have hdet : g.det ≠ 0 := hg.ne_zero
  have hrow : ∀ k, ∃ l, g k l ≠ 0 := by
    intro k
    by_contra hc
    push Not at hc
    exact hdet (Matrix.det_eq_zero_of_row_eq_zero k hc)
  choose p hp using hrow
  have hzero : ∀ k l, l ≠ p k → g k l = 0 := fun k l hl =>
    entry_eq_zero_of_normalizes D hD hsep g h (hp k) (Ne.symm hl)
  have hsurj : Function.Surjective p := by
    intro c
    by_contra hc
    push Not at hc
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero c fun k => hzero k c (hc k).symm)
  let pe : Equiv.Perm σ := Equiv.ofBijective p ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨pe, fun k => g k (p k), hp, ?_⟩
  ext k l
  rw [Matrix.diagonal_mul]
  have hP : pe.permMatrix ℂ k l = if p k = l then 1 else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm, pe]
    rfl
  rw [hP]
  by_cases hkl : p k = l
  · rw [if_pos hkl, mul_one, hkl]
  · rw [if_neg hkl, mul_zero]
    exact hzero k l (Ne.symm hkl)

/- Proof (source). `stanley/hidden_structure_2/positivity_notes.md`, §58, proof of Lemma 58.2: "The
centralizer of S_0 in GL(E) is 𝔻, because the weights are different."

In TeX: for $k \ne l$ choose $d \in D$ with $d_{kk} \ne d_{ll}$. Then
$(g d)_{kl} = g_{kl} d_{ll}$ and $(d g)_{kl} = d_{kk} g_{kl}$, so
$g_{kl} (d_{ll} - d_{kk}) = 0$ and $g_{kl} = 0$. -/
/-- **A matrix that commutes with a separating set of diagonal matrices is diagonal** (the
centralizer step of the proof of Lemma 58.2 of the notes). Let every `d ∈ D` be diagonal, let the
diagonals of the elements of `D` separate the coordinates, and let `g d = d g` for every `d ∈ D`.
Then `g` is diagonal. -/
theorem isDiag_of_commutes (D : Set (Matrix σ σ ℂ)) (hD : ∀ d ∈ D, d.IsDiag)
    (hsep : ∀ m m', m ≠ m' → ∃ d ∈ D, d m m ≠ d m' m') (g : Matrix σ σ ℂ)
    (h : ∀ d ∈ D, g * d = d * g) : g.IsDiag := by
  intro k l hkl
  obtain ⟨d, hdD, hd⟩ := hsep k l hkl
  have h1 := congrFun (congrFun (h d hdD) k) l
  rw [mul_isDiag_apply (hD d hdD), isDiag_mul_apply (hD d hdD)] at h1
  have h2 : g k l * (d l l - d k k) = 0 := by rw [mul_sub, h1, mul_comm, sub_self]
  exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (Ne.symm hd))

end MonSymm

end UnionCorr
