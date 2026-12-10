import StanleyConj.MWPairFormProof

/-!
# The one-row Macdonald function: Macdonald VI (4.9)

This file proves Macdonald VI (4.9), p. 323: the Macdonald function of the one-row partition `(r)`
is `P_{(r)} = (q;q)_r / (t;q)_r · g_r`, with `g_r` of VI (2.8) (`SymFun.gFun macQ macT r`).
The theorem `macdonald1995_vi_eq_4_9_one_row_holds` proves the hypothesis
`macdonald1995_vi_eq_4_9_one_row` of `MWPairFormProof.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995),
VI (2.8), (2.11), (4.9) and §2, Example 1.

Proof. Write `λ = (r)` and `c = (t;q)_r / (q;q)_r` (`SymFun.qbinCoef macQ macT r`), which is
`Π_{a<r} b(a, 0)` (`MacBook.prod_macB_eq_qbinCoef`) and is nonzero. By VI §2, Example 1
(`SymFun.macdonald1995_vi_ex_2_1_g_monomial_expansion`), the coefficient of `m_λ` in `g_r` is `c`. Every partition of `r`
is dominated by `(r)`, so `D = P_λ - c⁻¹ g_r` has nonzero `m_μ`-coefficients only for `μ < λ`,
and `D` is a combination of the `P_μ` with `μ < λ` (`SymFun.mem_span_of_monCoeff`). By VI (2.11)
(`SymFun.macForm_gProd_eq_monCoeff`), `⟨g_r, P_μ⟩_{q,t}` is the coefficient of `m_{(r)}` in `P_μ`,
which is `0` for `μ < λ` by the triangularity of `P_μ`. Hence `D` is orthogonal to every `P_μ`
with `μ < λ`, so `⟨D, D⟩_{q,t} = 0` and `D = 0` (`SymFun.macForm_anisotropic`).
-/

open YoungDiagram SymFun MvPolynomial

noncomputable section

namespace MacBook

/-- `1 - t q^i ≠ 0` in `ℚ(q,t)`. -/
theorem one_sub_macT_mul_macQ_pow_ne_zero (i : ℕ) : (1 - macT * macQ ^ i : QQt) ≠ 0 := by
  intro h
  have hp : (1 - X 1 * X 0 ^ i : MvPolynomial (Fin 2) ℚ) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt
    simpa [macQ, macT] using h
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℚ)) hp
  simp at this

/-- `(t;q)_r / (q;q)_r ≠ 0` in `ℚ(q,t)`. -/
theorem qbinCoef_ne_zero (r : ℕ) : qbinCoef macQ macT r ≠ 0 := by
  unfold qbinCoef
  exact Finset.prod_ne_zero_iff.2 fun i _ => div_ne_zero (one_sub_macT_mul_macQ_pow_ne_zero i)
    (sub_ne_zero.2 (macQ_pow_ne_one (Nat.succ_pos i)).symm)

/-- `Π_{a<r} b(a, 0) = (t;q)_r / (q;q)_r`, with `b = macB`. -/
theorem prod_macB_eq_qbinCoef (r : ℕ) :
    ∏ a ∈ Finset.range r, macB (a : ℤ) 0 = qbinCoef macQ macT r := by
  unfold qbinCoef macB
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast]
  ring

/-- The one-row partition `(r)` has size `r`. -/
theorem size_rect_one (r : ℕ) : (rect r 1).size = r := by
  rw [PairForm.size_rect, mul_one]

/-- `g_{(r)}`, the product `Π_i g_{λ_i}(x; q, t)` for `λ = (r)` (`gProd`), equals `g_r(x; q, t)`,
for any field and any `q`, `t`. -/
theorem gProd_rect_one {F : Type*} [Field F] (q t : F) (r : ℕ) :
    gProd q t (rect r 1) = gFun q t r := by
  unfold gProd
  have hl : (rect r 1).length ≤ 1 := length_ofAntitone_le _ _
  rw [Finset.prod_subset (Finset.range_subset_range.2 hl) fun i _ hi => by
    rw [rowLen_eq_zero_of_length_le (not_lt.1 (Finset.mem_range.not.1 hi)), gFun_zero]]
  rw [Finset.prod_range_one, rowLen_rect, if_pos Nat.zero_lt_one]

/-- The coefficient of `m_{(r)}` in `g_r` is `(t;q)_r / (q;q)_r` (Macdonald VI §2, Example 1). -/
theorem monCoeff_gFun_rect_one (r : ℕ) :
    monCoeff (rect r 1).size (rect r 1) (gFun macQ macT r) = qbinCoef macQ macT r := by
  rw [size_rect_one, monCoeff, macdonald1995_vi_ex_2_1_g_monomial_expansion (fun _ hr => macQ_pow_ne_one hr),
    degree_expVec ((length_le_size _).trans (size_rect_one r).le), size_rect_one, if_pos rfl]
  cases r with
  | zero => simp [qbinCoef_zero]
  | succ k =>
    rw [Fin.prod_univ_succ]
    simp only [expVec, Finsupp.coe_equivFunOnFinite_symm, rowLen_rect, Fin.val_zero,
      Fin.val_succ]
    simp [qbinCoef_zero]

/-- The partial sums of a partition are at most its size. -/
theorem sum_range_rowLen_le_size (μ : YoungDiagram) (k : ℕ) :
    ∑ i ∈ Finset.range k, μ.rowLen i ≤ μ.size := by
  rw [← card_cells_filter_fst_lt]
  exact Finset.card_filter_le _ _

/-- Every partition of `r` is dominated by `(r)`. -/
theorem domLE_rect_one {μ : YoungDiagram} {r : ℕ} (hμ : μ.size = r) : μ.DomLE (rect r 1) := by
  refine ⟨by rw [hμ, size_rect_one], fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ' (fun i => (rect r 1).rowLen i)]
    simp only [rowLen_rect, if_pos Nat.zero_lt_one]
    rw [Finset.sum_eq_zero fun i _ => if_neg (by omega), zero_add, ← hμ]
    exact sum_range_rowLen_le_size μ _

end MacBook

open MacBook

/-
Proof (Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., VI (4.9), p. 323, with
(2.9), (2.11), (4.7)).

Let $\lambda=(r)$ and $c=\dfrac{(t;q)_r}{(q;q)_r}$. By VI (2.9), in the form
$g_r=\sum_{\rho\vdash r}z_\rho(q,t)^{-1}p_\rho$ and its monomial expansion, the coefficient of
$m_{(r)}$ in $g_r$ is $c$ (`SymFun.macdonald1995_vi_ex_2_1_g_monomial_expansion`). Put $D=P_{(r)}-c^{-1}g_r$. Every
partition of $r$ is dominated by $(r)$, and the coefficient of $m_{(r)}$ in $D$ is $1-1=0$, so
$D=\sum_{\mu<(r)}d_\mu m_\mu$, hence $D$ is a combination of the $P_\mu$ with $\mu<(r)$
(VI (4.7), triangularity). By VI (2.11), $\langle g_r,f\rangle_{q,t}$ is the coefficient of
$m_{(r)}$ in $f$, so $\langle g_r,P_\mu\rangle_{q,t}=0$ for $\mu<(r)$, and
$\langle P_{(r)},P_\mu\rangle_{q,t}=0$ by VI (4.7). Hence $\langle D,P_\mu\rangle_{q,t}=0$ for
all $\mu<(r)$, so $\langle D,D\rangle_{q,t}=0$ and $D=0$. The book states (4.9) as a consequence
of (4.7) and (2.11) in one line. The Lean proof writes this out, and the last step uses that
$\langle\ ,\ \rangle_{q,t}$ is anisotropic on $\Lambda_{\mathbb Q(q,t)}$
(`SymFun.macForm_anisotropic`) where the book uses that the $P_\mu$ form an orthogonal basis.
-/
/-- Proof of `macdonald1995_vi_eq_4_9_one_row` (Macdonald VI (4.9), p. 323):
`P_{(r)} = (q;q)_r / (t;q)_r · g_r`, where `(q;q)_r / (t;q)_r = Π_{a<r} b(a, 0)^{-1}`. The proof is
the book's: `P_{(r)} - c⁻¹ g_r` is orthogonal to itself, as in the module docstring. -/
theorem macdonald1995_vi_eq_4_9_one_row_holds : macdonald1995_vi_eq_4_9_one_row := by
  intro P hP r
  rw [prod_macB_eq_qbinCoef]
  set lam := rect r 1 with hlam
  have hsize : lam.size = r := size_rect_one r
  set c := qbinCoef macQ macT r with hcdef
  have hc : c ≠ 0 := qbinCoef_ne_zero r
  have hq : ∀ r : ℕ, 0 < r → macQ ^ r ≠ 1 := fun _ hr => macQ_pow_ne_one hr
  have ht : ∀ r : ℕ, 0 < r → macT ^ r ≠ 1 := fun _ hr => macT_pow_ne_one hr
  set G := c⁻¹ • gFun macQ macT r with hG
  have hGhom : SymFun.IsHomogeneous G lam.size := by
    rw [hsize]
    exact (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) r).smul_mem _
      (isHomogeneous_gFun macQ macT r)
  have hGmonic : monCoeff lam.size lam G = 1 := by
    rw [hG, monCoeff_smul, monCoeff_gFun_rect_one, inv_mul_cancel₀ hc]
  set D := P lam - G with hD
  have hDhom : SymFun.IsHomogeneous D lam.size :=
    (weightedHomogeneousSubmodule QQt (fun k : ℕ+ => (k : ℕ)) lam.size).sub_mem
      (hP.homogeneous lam) hGhom
  have hDsupp : ∀ μ : YoungDiagram, μ.length ≤ lam.size → monCoeff lam.size μ D ≠ 0 →
      μ.DomLE lam ∧ μ ≠ lam ∧ μ.domMeasure < lam.domMeasure := by
    intro μ hμ hne
    rw [hD, monCoeff_sub] at hne
    by_cases hμl : μ = lam
    · exfalso
      apply hne
      rw [hμl, hP.monic, hGmonic, sub_self]
    · have hor : monCoeff lam.size μ (P lam) ≠ 0 ∨ monCoeff lam.size μ G ≠ 0 := by
        by_contra h
        push_neg at h
        rw [h.1, h.2, sub_self] at hne
        exact hne rfl
      have hdom : μ.DomLE lam := by
        rcases hor with h | h
        · exact hP.triangular lam μ hμ h
        · exact domLE_rect_one ((size_eq_of_monCoeff_ne_zero hGhom hμ h).trans hsize)
      exact ⟨hdom, hμl, YoungDiagram.domMeasure_lt hdom hμl⟩
  have hspan := mem_span_of_monCoeff hP lam lam.domMeasure D hDhom hDsupp
  have horth : ∀ x ∈ P '' {μ | μ.DomLE lam ∧ μ ≠ lam},
      diagForm (macWeight macQ macT) D x = 0 := by
    rintro _ ⟨μ, ⟨hdom, hne⟩, rfl⟩
    have h1 : diagForm (macWeight macQ macT) (P lam) (P μ) = 0 :=
      hP.orthogonal lam μ (Ne.symm hne)
    have h2 : diagForm (macWeight macQ macT) (gFun macQ macT r) (P μ) = 0 := by
      have h3 := macForm_gProd_eq_monCoeff hq ht lam (P μ)
      rw [hlam, gProd_rect_one, ← hlam] at h3
      rw [← macForm, h3, ← hdom.1]
      by_contra h4
      exact hne (domLE_antisymm hdom
        (hP.triangular μ lam (by rw [hdom.1]; exact length_le_size lam) h4))
    rw [hD, diagForm_sub_left, h1, hG, diagForm_comm, diagForm_smul_right, diagForm_comm, h2,
      mul_zero, sub_zero]
  have hDD : macForm macQ macT D D = 0 := diagForm_eq_zero_of_mem_span _ horth hspan
  exact sub_eq_zero.1 (macForm_anisotropic D hDD)
