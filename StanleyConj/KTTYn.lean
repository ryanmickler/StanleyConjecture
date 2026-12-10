import StanleyConj.KTTDefs
import StanleyConj.KTTMatrix
import StanleyConj.KTTStrip

/-!
# Identities on `Y_s`: `YMem21`, `YSymm`, `YMemA11`

This file proves three statements of `KTTDefs.lean` about the ideal `Yideal s` of the variety
`Y_s`: the identities (2.1) of `ktt_tangent_cones_note.tex` (`YMem21`), the invariance under the
permutations of rows and columns (`YSymm`), and the identities in blocks at a point with
`A₁₁ ≠ 0` (`YMemA11`). `Yideal s` is the vanishing ideal of `Yset s`, so each membership is
checked at the points `(a_p, A, B, b_p)` with `b_p ≠ 0`, `A = adj(B)/b_p` and
`a_p = -det(B)/b_p²`.

**Sources.** Ours, unpublished: `ktt_tangent_cones_note.tex` (version of 8 December 2026), (2.1),
the symmetry stated after Lemma 2.2, and Lemma 5.1, and `union_correspondence_note.tex` (note of
6 and 7 December 2026, with Appendix F of 9 December), (3.1), which `ktt_tangent_cones_note.tex`
cites for (2.1).
-/

open MvPolynomial Geo

namespace UnionCorr

namespace KTT

/-! ## Evaluation at a point -/

/-- A polynomial lies in `Yideal s` if and only if it vanishes at every point of `Yset s`. -/
theorem mem_Yideal_iff {s : ℕ} (f : MvPolynomial (YCoord s) ℂ) :
    f ∈ Yideal s ↔ ∀ z ∈ Yset s, eval z f = 0 := by
  rw [Yideal, mem_vanishingIdeal_iff]
  exact Iff.rfl

/-- The value at `z` of the variable `A_ij` is the coordinate `A_ij` of `z`. -/
theorem eval_Ab {s : ℕ} (z : YCoord s → ℂ) (i j : Fin s) :
    eval z (Ab s i j) = z (.c (.A i j)) := by
  simp [Ab]

theorem eval_Bb {s : ℕ} (z : YCoord s → ℂ) (j i : Fin s) : eval z (Bb s j i) = matBY z j i := by
  simp [Bb, matBY]

/-- The value at `z` of the variable `a_p` is the coordinate `a_p` of `z`. -/
theorem eval_apV {s : ℕ} (z : YCoord s → ℂ) : eval z (apV s) = z .ap := by
  simp [apV]

/-- The value at `z` of the variable `b_p` is the coordinate `b_p` of `z`. -/
theorem eval_bpV {s : ℕ} (z : YCoord s → ℂ) : eval z (bpV s) = z (.c .Bp) := by
  simp [bpV]

theorem mapMatrix_Bb {s : ℕ} (z : YCoord s → ℂ) : (eval z).mapMatrix (Bb s) = matBY z := by
  ext j i
  simp [Bb, matBY]

/-- The value at `z` of the determinant of the matrix `B` of variables is `det B(z)`. -/
theorem eval_det_Bb {s : ℕ} (z : YCoord s → ℂ) : eval z (Bb s).det = (matBY z).det := by
  rw [RingHom.map_det, mapMatrix_Bb]

/-- The value at `z` of an entry of the adjugate of the matrix `B` of variables is the same entry
of `adj(B(z))`. -/
theorem eval_adj_Bb {s : ℕ} (z : YCoord s → ℂ) (i j : Fin s) :
    eval z ((Bb s).adjugate i j) = (matBY z).adjugate i j := by
  rw [show eval z ((Bb s).adjugate i j) = ((eval z).mapMatrix (Bb s).adjugate) i j from rfl,
    RingHom.map_adjugate, mapMatrix_Bb]

theorem mapMatrix_Bb_succ {t : ℕ} (z : YCoord (t + 1) → ℂ) :
    (eval z).mapMatrix ((Bb (t + 1)).submatrix Fin.succ Fin.succ) =
      (matBY z).submatrix Fin.succ Fin.succ := by
  ext j i
  simp [Bb, matBY]

theorem eval_det_B22 {t : ℕ} (z : YCoord (t + 1) → ℂ) :
    eval z ((Bb (t + 1)).submatrix Fin.succ Fin.succ).det =
      ((matBY z).submatrix Fin.succ Fin.succ).det := by
  rw [RingHom.map_det, mapMatrix_Bb_succ]

theorem eval_adj_B22 {t : ℕ} (z : YCoord (t + 1) → ℂ) (i j : Fin t) :
    eval z (((Bb (t + 1)).submatrix Fin.succ Fin.succ).adjugate i j) =
      ((matBY z).submatrix Fin.succ Fin.succ).adjugate i j := by
  rw [show eval z (((Bb (t + 1)).submatrix Fin.succ Fin.succ).adjugate i j) =
      ((eval z).mapMatrix ((Bb (t + 1)).submatrix Fin.succ Fin.succ).adjugate) i j from rfl,
    RingHom.map_adjugate, mapMatrix_Bb_succ]

/-! ## (2.1) -/

/- Proof (source). `ktt_tangent_cones_note.tex`, the paragraph before (2.1), cites the identities
from `union_correspondence_note.tex`, (3.1), with no proof:

it is the closure of the set of the $(a_p,A,B,b_p)$ with $b_p\ne0$,
$A=\adj(B)/b_p$ and $a_p=-\det(B)/b_p^2$. It is irreducible of dimension $n^2+1$, it
contains $0$, and on it
\begin{equation}\label{eq:Yn}
  b_pA=\adj(B),\qquad AB=BA=-a_pb_p\cdot1,\qquad\det B=-a_pb_p^2
\end{equation}

In TeX: at a point with $b_p \neq 0$, $b_p A = \operatorname{adj}(B)$ and
$a_p b_p^2 = -\det B$ by definition, and
$AB = \operatorname{adj}(B) B / b_p = \det(B)/b_p = -a_p b_p$, the same for $BA$. A polynomial
that vanishes at these points is in the ideal of their closure.

The Lean proof is this one; `Yideal s` is by definition the vanishing ideal of these points. -/
/-- `YMem21` holds: the identities (2.1) of `ktt_tangent_cones_note.tex`, `b_p A = adj(B)`,
`AB = BA = -a_p b_p · 1` and `det B = -a_p b_p²`, hold entrywise modulo `Yideal s`, for every
`s`. -/
theorem yMem21 : YMem21 := by
  intro s
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, ?_⟩
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    rw [map_sub, map_mul, eval_bpV, eval_Ab, eval_adj_Bb, hz.2.1 i j]
    field_simp
    ring
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    have h := congrFun (congrFun (Matrix.adjugate_mul (matBY z)) i) j
    rw [Matrix.mul_apply] at h
    have e : ∑ k, z (.c (.A i k)) * matBY z k j =
        (∑ k, (matBY z).adjugate i k * matBY z k j) / z (.c .Bp) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [hz.2.1 i k]
      ring
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, map_add,
      map_sum, map_mul, eval_Ab, eval_Bb, eval_apV, eval_bpV, smul_eq_mul, e, h, hz.2.2]
    by_cases hij : i = j
    · simp only [hij, if_true, map_one, mul_one]
      field_simp
      ring
    · simp [hij]
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    have h := congrFun (congrFun (Matrix.mul_adjugate (matBY z)) i) j
    rw [Matrix.mul_apply] at h
    have e : ∑ k, matBY z i k * z (.c (.A k j)) =
        (∑ k, matBY z i k * (matBY z).adjugate k j) / z (.c .Bp) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [hz.2.1 k j]
      ring
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, map_add,
      map_sum, map_mul, eval_Ab, eval_Bb, eval_apV, eval_bpV, smul_eq_mul, e, h, hz.2.2]
    by_cases hij : i = j
    · simp only [hij, if_true, map_one, mul_one]
      field_simp
      ring
    · simp [hij]
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    rw [map_add, map_mul, map_pow, eval_det_Bb, eval_apV, eval_bpV, hz.2.2]
    field_simp
    ring

/-! ## The symmetry -/

theorem units_cast_mul_self (u : ℤˣ) : (((u : ℤ) : ℂ)) * (((u : ℤ) : ℂ)) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- The image of `z` under the symmetry of `Y_s`: with `ε = sign π · sign ρ`, the coordinates are
`a_p' = ε a_p`, `A'_ij = A_{ρ(i) π(j)}`, `B'_ji = B_{π(j) ρ(i)}` and `b_p' = ε b_p`. -/
def ySymmPt {s : ℕ} (π ρ : Equiv.Perm (Fin s)) (z : YCoord s → ℂ) : YCoord s → ℂ
  | .ap => (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * z .ap
  | .c (.A i j) => z (.c (.A (ρ i) (π j)))
  | .c (.B j i) => z (.c (.B (π j) (ρ i)))
  | .c .Bp => (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * z (.c .Bp)

theorem eval_ySymmHom {s : ℕ} (π ρ : Equiv.Perm (Fin s)) (z : YCoord s → ℂ)
    (f : MvPolynomial (YCoord s) ℂ) :
    eval z (ySymmHom s π ρ f) = eval (ySymmPt π ρ z) f := by
  have h : (eval z).comp (ySymmHom s π ρ).toRingHom = eval (ySymmPt π ρ z) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro m
      rcases m with _ | (⟨i, j⟩ | ⟨j, i⟩ | _) <;> simp [ySymmHom, ySymmPt]
  exact RingHom.congr_fun h f

theorem sign_symm_trans_perm {s : ℕ} (π ρ : Equiv.Perm (Fin s)) :
    Equiv.Perm.sign (ρ.symm.trans π) = Equiv.Perm.sign π * Equiv.Perm.sign ρ := by
  rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_symm]

theorem ySymmPt_mem {s : ℕ} (π ρ : Equiv.Perm (Fin s)) {z : YCoord s → ℂ} (hz : z ∈ Yset s) :
    ySymmPt π ρ z ∈ Yset s := by
  have hε := units_cast_mul_self (Equiv.Perm.sign π * Equiv.Perm.sign ρ)
  have hε0 : (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hε
    exact zero_ne_one hε
  have hb := hz.1
  have hM : matBY (ySymmPt π ρ z) = (matBY z).submatrix π ρ := by
    ext j i
    simp [matBY, ySymmPt]
  have hbp : ySymmPt π ρ z (.c .Bp) =
      (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * z (.c .Bp) := rfl
  refine ⟨mul_ne_zero hε0 hb, fun i j => ?_, ?_⟩
  · rw [hM, adjugate_submatrix_equiv_equiv, sign_symm_trans_perm, hbp, mul_div_mul_left _ _ hε0]
    exact hz.2.1 _ _
  · have h2 : ((((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * z (.c .Bp)) ^ 2 =
        z (.c .Bp) ^ 2 := by
      rw [mul_pow, pow_two (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ), hε, one_mul]
    rw [hM, det_submatrix_equiv_equiv, sign_symm_trans_perm, hbp, h2]
    show (((Equiv.Perm.sign π * Equiv.Perm.sign ρ : ℤˣ) : ℤ) : ℂ) * z .ap = _
    rw [hz.2.2]
    ring

/- Proof (source). `ktt_tangent_cones_note.tex`, the paragraph after Lemma 2.2, states the
symmetry with no proof:

In \cite{UC} the lemma is stated for the first rows and columns ($\epsilon=1$), and the
other blocks are obtained with the symmetry
$(a_p,A,B,b_p)\mapsto(\epsilon a_p,Q^{-1}AP^{-1},PBQ,\epsilon b_p)$ of $Y_s$ for
permutation matrices $P,Q$ and $\epsilon=\det(PQ)$.

In TeX: let $B' = PBQ$. Then $\det B' = \epsilon \det B$ and
$\operatorname{adj}(B') = \operatorname{adj}(Q)\operatorname{adj}(B)\operatorname{adj}(P)
= \epsilon\, Q^{-1} \operatorname{adj}(B) P^{-1}$. So for $b_p \ne 0$, $A = \operatorname{adj}(B)/b_p$,
$a_p = -\det(B)/b_p^2$, the image $(\epsilon a_p, Q^{-1}AP^{-1}, B', \epsilon b_p)$ has
$Q^{-1}AP^{-1} = \operatorname{adj}(B')/(\epsilon b_p)$ and
$\epsilon a_p = -\det(B')/(\epsilon b_p)^2$. The symmetry maps the dense set that defines $Y_s$
into itself, so its substitution maps the ideal into itself.

The Lean proof computes $\operatorname{adj}(B')$ entry by entry as determinants of $B'$ with one
row replaced, instead of with $\operatorname{adj}(PBQ)$. -/
/-- `YSymm` holds: for permutations `π`, `ρ` of `Fin s`, the substitution `ySymmHom s π ρ` maps
`Yideal s` into itself. -/
theorem ySymm : YSymm := by
  intro s π ρ
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, mem_Yideal_iff]
  intro z hz
  rw [show eval z ((ySymmHom s π ρ) f) = eval (ySymmPt π ρ z) f from eval_ySymmHom π ρ z f]
  exact (mem_Yideal_iff f).1 hf _ (ySymmPt_mem π ρ hz)

/-! ## Lemma 5.1 (i) -/

/- Proof (source). `ktt_tangent_cones_note.tex`, proof of Lemma 5.1:

On $Y_s$ the function $a_pb_p$ is not identically $0$, and $Y_s$ is irreducible, so the
set where $a_pb_p\ne0$ is dense in every nonempty open subset. There $\det B=-a_pb_p^2\ne0$
and, by \eqref{eq:Yn}, $A$ is invertible, $B=-a_pb_pA^{-1}$, and
$\det A=\det(B)^{s-1}/b_p^s=(-1)^{s-1}a_p^{s-1}b_p^{s-2}$.

(i) Suppose moreover $A_{11}\ne0$, and let $\Sigma:=A_{22}-A_{21}A_{12}/A_{11}$, so that
$\det A=A_{11}\det\Sigma$ and the blocks of $A^{-1}$ are
\[
  \Sigma^{-1},\qquad -A_{12}\Sigma^{-1}/A_{11},\qquad-\Sigma^{-1}A_{21}/A_{11},\qquad
  1/A_{11}+A_{12}\Sigma^{-1}A_{21}/A_{11}^2
\]
in the places $22$, $12$, $21$, $11$. So $B_{22}=-a_pb_p\Sigma^{-1}$,
$\det B_{22}=(-a_pb_p)^{s-1}A_{11}/\det A=A_{11}b_p$, and
$\Sigma=-a_pb_pB_{22}^{-1}=-a_p\adj(B_{22})/A_{11}$; the other three blocks of
$B=-a_pb_pA^{-1}$ are the stated ones. After multiplication by powers of $A_{11}$ these
are polynomial identities; they hold on a dense subset of the open set $A_{11}\ne0$ of
$Y_s$, hence on it.

The Lean proof departs from this: it uses no density and no inverse. At a point with $b_p \ne 0$
write $a := \operatorname{adj}(B) = b_p A$ in blocks. Then $a_{11} = \det B_{22}$, which is the
first identity. The identities $aB = \det B$ at the places $12$ and $Ba = \det B$ at $21$ are the
third and the fourth. For the fifth, $a_{12}B_{22}a_{21} = -a_{11}B_{12}a_{21}$ and
$B_{11}a_{11} + B_{12}a_{21} = \det B$ give
$a_{11}^2B_{11} - a_{12}B_{22}a_{21} = a_{11}\det B = -a_pb_p^2\det B_{22}$. The second is
$a_{11}a_{22} - a_{21}a_{12} = \det(B)\operatorname{adj}(B_{22})$ (`adjugate_jacobi_zero`), which
follows from $a_{21}B_{12} + a_{22}B_{22} = \det B$, multiplied on the right by
$\operatorname{adj}(B_{22})$, and $B_{12}\operatorname{adj}(B_{22}) = -a_{12}$, the expansion of
the minors along the first row. -/
/-- `YMemA11` holds: for `s = t + 1 ≥ 2`, with blocks at the index `0`, the identities
`A_11 b_p = det B_22`, `A_11 A_22 = A_21 A_12 - a_p adj(B_22)`, `A_11 B_12 = -A_12 B_22`,
`A_11 B_21 = -B_22 A_21` and `A_11² B_11 = A_12 B_22 A_21 - a_p det B_22` hold modulo
`Yideal s`. -/
theorem yMemA11 : YMemA11 := by
  intro t _
  dsimp only
  refine ⟨?_, fun i j => ?_, fun j => ?_, fun i => ?_, ?_⟩
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    rw [map_sub, map_mul, eval_Ab, eval_bpV, eval_det_B22, hz.2.1, adjugate_zero_zero]
    field_simp
    ring
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    have hJ := adjugate_jacobi_zero (matBY z) i j
    simp only [map_sub, map_mul, eval_Ab, eval_apV, eval_adj_B22, hz.2.1, hz.2.2]
    have e : (matBY z).adjugate 0 0 / z (.c .Bp) * ((matBY z).adjugate i.succ j.succ / z (.c .Bp)) -
        ((matBY z).adjugate i.succ 0 / z (.c .Bp) * ((matBY z).adjugate 0 j.succ / z (.c .Bp)) -
          -(matBY z).det / z (.c .Bp) ^ 2 *
            ((matBY z).submatrix Fin.succ Fin.succ).adjugate i j) =
        ((matBY z).adjugate 0 0 * (matBY z).adjugate i.succ j.succ -
          (matBY z).adjugate i.succ 0 * (matBY z).adjugate 0 j.succ -
          (matBY z).det * ((matBY z).submatrix Fin.succ Fin.succ).adjugate i j) /
            z (.c .Bp) ^ 2 := by
      field_simp
      ring
    rw [e, hJ, sub_self, zero_div]
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    have h := congrFun (congrFun (Matrix.adjugate_mul (matBY z)) 0) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [Matrix.smul_apply, Matrix.one_apply, (Fin.succ_ne_zero j).symm, if_false,
      smul_zero] at h
    simp only [map_add, map_mul, eval_Ab, eval_Bb, Matrix.vecMul, dotProduct, map_sum,
      Matrix.submatrix_apply, hz.2.1, div_mul_eq_mul_div, ← Finset.sum_div, ← add_div, h,
      zero_div]
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    have h := congrFun (congrFun (Matrix.mul_adjugate (matBY z)) i.succ) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
    simp only [Matrix.smul_apply, Matrix.one_apply, Fin.succ_ne_zero i, if_false,
      smul_zero] at h
    simp only [map_add, map_mul, eval_Ab, eval_Bb, Matrix.mulVec, dotProduct, map_sum,
      Matrix.submatrix_apply, hz.2.1, div_mul_eq_mul_div, mul_div_assoc', ← Finset.sum_div,
      ← add_div]
    rw [div_eq_zero_iff]
    left
    linear_combination h
  · rw [mem_Yideal_iff]
    intro z hz
    have hb := hz.1
    have h3 : ∀ l : Fin t, ∑ k : Fin t, (matBY z).adjugate 0 k.succ * matBY z k.succ l.succ =
        -((matBY z).adjugate 0 0 * matBY z 0 l.succ) := by
      intro l
      have h := congrFun (congrFun (Matrix.adjugate_mul (matBY z)) 0) l.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
      simp only [Matrix.smul_apply, Matrix.one_apply, (Fin.succ_ne_zero l).symm, if_false,
        smul_zero] at h
      linear_combination h
    have h0 := congrFun (congrFun (Matrix.mul_adjugate (matBY z)) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ] at h0
    simp only [Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul, mul_one] at h0
    have hS : ∑ k : Fin t, (matBY z).adjugate 0 k.succ *
        ∑ l : Fin t, matBY z k.succ l.succ * (matBY z).adjugate l.succ 0 =
        -((matBY z).adjugate 0 0 * ((matBY z).det - matBY z 0 0 * (matBY z).adjugate 0 0)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, h3]
      rw [← h0]
      simp only [neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    have e : ∑ k : Fin t, (matBY z).adjugate 0 k.succ / z (.c .Bp) *
        ∑ l : Fin t, matBY z k.succ l.succ * ((matBY z).adjugate l.succ 0 / z (.c .Bp)) =
        (∑ k : Fin t, (matBY z).adjugate 0 k.succ *
          ∑ l : Fin t, matBY z k.succ l.succ * (matBY z).adjugate l.succ 0) / z (.c .Bp) ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [map_sub, map_mul, map_pow, eval_Ab, eval_Bb, eval_apV, eval_det_B22,
      Matrix.mulVec, dotProduct, map_sum, Matrix.submatrix_apply, hz.2.1, hz.2.2]
    rw [e, hS, ← adjugate_zero_zero]
    field_simp
    ring

end KTT

end UnionCorr
