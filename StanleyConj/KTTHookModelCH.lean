import StanleyConj.KTTDefs

/-!
# Three identities for a square matrix

Proves three identities for a complex square matrix `B`: the coefficient of `w` in its
characteristic polynomial, the value of `(χ - χ_0)/w` at `B`, and `adj(B)²`. They are Lemma 3.1 of
`hook_model_algebraic.tex`.

**Sources.** `hook_model_algebraic.tex` (version of 8 December 2026, called the note below, ours,
unpublished and not refereed), Lemma 3.1 (label `lem:matrix`), identities (3.1)--(3.3) (labels
`eq:c01`, `eq:CH1`, `eq:CH2`), proved in Steps 9 and 10 there. They are proved here from Mathlib,
with the Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`) for (3.2).

Let `B` be a complex matrix of size `s` with characteristic polynomial
`χ(w) = det(w - B) = ∑ χ_j w^j`, let `χ^{(1)} = (χ - χ_0)/w` (`Polynomial.divX`) and
`χ^{(2)} = (χ^{(1)} - χ_1)/w`. This file proves

* `charpoly_coeff_one_eq`: `χ_1 = (-1)^{s-1} tr adj(B)`, the part of (3.1) on `χ_1`;
* `aeval_divX_charpoly`: `χ^{(1)}(B) = (-1)^{s-1} adj(B)`, identity (3.2);
* `adjugate_mul_adjugate`: `adj(B)^2 = tr(adj B) adj(B) + (-1)^{s-1} det(B) χ^{(2)}(B)`,
  identity (3.3).

The first two are proved for the matrix `Matrix.mvPolynomialX` of `s^2` independent variables
over `ℂ`, and then for `B` by evaluating the variables at the entries of `B`. The three
statements hold for every `s`, including `s = 0`.
-/

open Matrix Polynomial

namespace UnionCorr.KTT.Hook

noncomputable section

/-- Substituting a matrix in a polynomial commutes with a ring homomorphism applied to the
entries and to the coefficients. -/
private lemma aeval_map_matrix {R S : Type*} [CommRing R] [CommRing S] {s : ℕ} (f : R →+* S)
    (M : Matrix (Fin s) (Fin s) R) (p : R[X]) :
    aeval (M.map f) (p.map f) = (aeval M p).map f := by
  have h := map_aeval_eq_aeval_map (ψ := f.mapMatrix) (φ := f) (S := Matrix (Fin s) (Fin s) R)
    (U := Matrix (Fin s) (Fin s) S) ?_ p M
  · simpa using h.symm
  · ext r i j
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp

/-- `divX` commutes with a ring homomorphism applied to the coefficients. -/
private lemma divX_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (p : R[X]) :
    (p.map f).divX = p.divX.map f := by
  ext n; simp [coeff_divX, coeff_map]

/-- `χ_1 = (-1)^{s-1} tr adj(M)` for an invertible matrix `M` over a field. -/
private lemma charpoly_coeff_one_field {K : Type*} [Field K] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) K) (h : M.det ≠ 0) :
    M.charpoly.coeff 1 = (-1) ^ (s - 1) * M.adjugate.trace := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hfac : charmatrix M = (-M).map C * (1 + (X : K[X]) • (-M⁻¹).map C) := by
    rw [mul_add, mul_one, mul_smul_comm, ← Matrix.map_mul, neg_mul_neg, mul_nonsing_inv _ hu,
      Matrix.map_one _ (map_zero _) (map_one _)]
    refine Matrix.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; simp [sub_eq_neg_add]
    · simp [charmatrix_apply_ne _ _ _ hij, hij]
  rw [charpoly, hfac, det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, coeff_C_mul,
    coeff_det_one_add_X_smul_one, det_neg, trace_neg, inv_def, trace_smul, Ring.inverse_eq_inv',
    Fintype.card_fin, smul_eq_mul]
  rcases s with _ | s
  · simp
  · rw [pow_succ]
    field_simp
    ring_nf
    rw [Nat.add_sub_cancel_left]

/- Proof (source). `hook_model_algebraic.tex`, Step 9 (proof of (3.1)):

The formula of Jacobi, $\frac{d}{dw}\det M(w)=\tr\big(\adj(M(w))\,M'(w)\big)$, for
$M(w)=w-B$ gives $\chi'(w)=\tr\adj(w-B)$, and at $w=0$:
$\chi_1=\tr\adj(-B)=(-1)^{s-1}\tr\adj(B)$.

The Lean proof does not use the formula of Jacobi. Let $G$ be the matrix of $s^2$ independent
variables over $\mathbb C$, $R=\mathbb C[G_{ij}]$, and $K$ the field of fractions of $R$. Over
$K$ the matrix $G$ is invertible (`Matrix.det_mvPolynomialX_ne_zero`) and
$w-G=(-G)\,\big(1+w\,(-G^{-1})\big)$. The coefficient of $w$ in $\det(1+wN)$ is $\tr N$
(`Matrix.coeff_det_one_add_X_smul_one`), so
$\chi_1=\det(-G)\,\tr(-G^{-1})=(-1)^{s+1}\tr\big(\det(G)\,G^{-1}\big)=(-1)^{s-1}\tr\adj(G)$
for $s\ge1$, and both sides are $0$ for $s=0$. The map $R\to K$ is injective and commutes with
$\chi$, $\adj$ and $\tr$, so the identity holds for $G$ over $R$. The evaluation
$R\to\mathbb C$, $G_{ij}\mapsto B_{ij}$, sends $G$ to $B$ and commutes with $\chi$, $\adj$
and $\tr$, so the identity holds for $B$. -/
/-- Jacobi's formula at `w = 0`: the coefficient of `w` in `det(w - B)` is `(-1)^{s-1} tr adj(B)`. -/
theorem charpoly_coeff_one_eq (s : ℕ) (B : Matrix (Fin s) (Fin s) ℂ) :
    B.charpoly.coeff 1 = (-1) ^ (s - 1) * B.adjugate.trace := by
  set G := mvPolynomialX (Fin s) (Fin s) ℂ
  have hG : G.charpoly.coeff 1 = (-1) ^ (s - 1) * G.adjugate.trace := by
    set φ := algebraMap (MvPolynomial (Fin s × Fin s) ℂ)
      (FractionRing (MvPolynomial (Fin s × Fin s) ℂ))
    have hφ : Function.Injective φ := IsFractionRing.injective _ _
    have hadj : G.adjugate.map φ = (G.map φ).adjugate := RingHom.map_adjugate φ G
    have hdet : (G.map φ).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero_iff φ hφ).mpr (det_mvPolynomialX_ne_zero _ _)
    have h := charpoly_coeff_one_field (G.map φ) hdet
    rw [charpoly_map, coeff_map, ← hadj] at h
    apply hφ
    rw [h, _root_.map_mul, map_pow, map_neg, _root_.map_one, AddMonoidHom.map_trace]
  set f := MvPolynomial.eval fun p : Fin s × Fin s => B p.1 p.2
  have hB : G.map f = B := mvPolynomialX_map_eval₂ _ B
  have hadj : G.adjugate.map f = (G.map f).adjugate := RingHom.map_adjugate f G
  rw [← hB, charpoly_map, coeff_map, hG, _root_.map_mul, map_pow, map_neg, _root_.map_one,
    AddMonoidHom.map_trace, ← hadj]

/- Proof (source). `hook_model_algebraic.tex`, Step 10 (proof of (3.2)):

By the theorem of Cayley and Hamilton, $\chi(B)=0$. So
$B\,\chi^{(1)}(B)=\chi(B)-\chi_0=(-1)^{s-1}\det B=B\cdot(-1)^{s-1}\adj(B)$, that is,
$B\,\Delta=0$ for $\Delta:=\chi^{(1)}(B)-(-1)^{s-1}\adj(B)$, and multiplying on the left by
$\adj(B)$: $\det(B)\,\Delta=0$. For the matrix of $s^2$ independent variables, $\det B$ is a
nonzero element of a domain, so $\Delta=0$. Every matrix is the image of that matrix under a
homomorphism of rings, and $\det$, $\adj$ and the $\chi_j$ are polynomials in the entries.

In Lean: the matrix of independent variables is over $\mathbb C$ (the note has $\mathbb Z$),
$\chi(B)=0$ is `Matrix.aeval_self_charpoly`, $\chi=w\,\chi^{(1)}+\chi_0$ is
`Polynomial.divX_mul_X_add`, and $\chi_0=(-1)^s\det B$ is `Matrix.det_eq_sign_charpoly_coeff`.
The step $-(-1)^s=(-1)^{s-1}$ needs $s\ge1$; for $s=0$ any two matrices of size $0$ are equal.
The evaluation of the variables commutes with $\chi$, with $p\mapsto(p-p(0))/w$ (checked
coefficientwise) and with substituting a matrix in a polynomial. -/
/-- `χ^{(1)}(B) = (-1)^{s-1} adj(B)` for `χ^{(1)}(w) = (χ(w) - χ(0))/w`, `χ` the characteristic polynomial. -/
theorem aeval_divX_charpoly (s : ℕ) (B : Matrix (Fin s) (Fin s) ℂ) :
    aeval B B.charpoly.divX = ((-1) ^ (s - 1) : ℂ) • B.adjugate := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Subsingleton.elim _ _
  set G := mvPolynomialX (Fin s) (Fin s) ℂ
  have hsign : ∀ {R : Type} [CommRing R], ((-1 : R) ^ (s - 1)) = -(-1) ^ s := by
    intro R _
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    simp [pow_succ]
  have hG : aeval G G.charpoly.divX = ((-1) ^ (s - 1) : MvPolynomial (Fin s × Fin s) ℂ) •
      G.adjugate := by
    have h0 : (-1) ^ s * G.det = G.charpoly.coeff 0 := by
      rw [det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_mul_neg,
        one_mul, one_pow, one_mul]
    have hX := congrArg (aeval G) (divX_mul_X_add G.charpoly)
    rw [← X_mul, map_add, _root_.map_mul, aeval_X, aeval_C, aeval_self_charpoly, ← h0,
      Algebra.algebraMap_eq_smul_one] at hX
    have h1 : G * aeval G G.charpoly.divX =
        G * (((-1) ^ (s - 1) : MvPolynomial (Fin s × Fin s) ℂ) • G.adjugate) := by
      rw [mul_smul_comm, mul_adjugate, smul_smul, hsign, neg_mul, neg_smul,
        eq_neg_iff_add_eq_zero, hX]
    have h2 := congrArg (G.adjugate * ·) h1
    simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at h2
    exact smul_right_injective _ (det_mvPolynomialX_ne_zero _ _) h2
  set f := MvPolynomial.eval fun p : Fin s × Fin s => B p.1 p.2
  have hB : G.map f = B := mvPolynomialX_map_eval₂ _ B
  have hadj : G.adjugate.map f = (G.map f).adjugate := RingHom.map_adjugate f G
  rw [← hB, charpoly_map, divX_map, aeval_map_matrix, hG, ← hadj]
  ext i j
  simp

/- Proof (source). `hook_model_algebraic.tex`, Step 10 (proof of (3.3)):

With $\chi^{(1)}=\chi_1+w\chi^{(2)}$, (3.2) and (3.1),
$\adj(B)^2=(-1)^{s-1}\adj(B)\,\chi^{(1)}(B)
=(-1)^{s-1}\chi_1\adj(B)+(-1)^{s-1}\adj(B)\,B\,\chi^{(2)}(B)$,
and $\adj(B)\,B=\det B$, $(-1)^{s-1}\chi_1=\tr\adj(B)$.

The Lean proof multiplies $\chi^{(1)}(B)=\chi^{(2)}(B)\,B+\chi_1$ on the right by $\adj(B)$
instead, and uses $B\,\adj(B)=\det B$:
$(-1)^{s-1}\adj(B)^2=\det(B)\,\chi^{(2)}(B)+(-1)^{s-1}\tr\adj(B)\,\adj(B)$, by (3.2) and (3.1).
Multiplying by $(-1)^{s-1}$ gives (3.3). -/
/-- `adj(B)² = tr(adj B) adj(B) + (-1)^{s-1} det(B) χ^{(2)}(B)` for `χ^{(2)}(w) = (χ^{(1)}(w) - χ_1)/w`. -/
theorem adjugate_mul_adjugate (s : ℕ) (B : Matrix (Fin s) (Fin s) ℂ) :
    B.adjugate * B.adjugate = B.adjugate.trace • B.adjugate +
      ((-1) ^ (s - 1) * B.det) • aeval B B.charpoly.divX.divX := by
  have hd := congrArg (aeval B) (divX_mul_X_add B.charpoly.divX)
  rw [map_add, _root_.map_mul, aeval_X, aeval_C, coeff_divX, zero_add, aeval_divX_charpoly,
    charpoly_coeff_one_eq, Algebra.algebraMap_eq_smul_one] at hd
  have h := congrArg (· * B.adjugate) hd
  simp only [add_mul, mul_assoc, mul_adjugate, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one] at h
  have hc : ((-1 : ℂ) ^ (s - 1)) * (-1) ^ (s - 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc B.adjugate * B.adjugate
      = ((-1 : ℂ) ^ (s - 1)) • (((-1 : ℂ) ^ (s - 1)) • (B.adjugate * B.adjugate)) := by
        rw [smul_smul, hc, one_smul]
    _ = _ := by
        rw [← h, smul_add, smul_smul, smul_smul, ← mul_assoc, hc, one_mul, add_comm,
          mul_comm]

end

end UnionCorr.KTT.Hook
