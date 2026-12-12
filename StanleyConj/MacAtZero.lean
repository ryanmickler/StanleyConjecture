import StanleyConj.MacAtZeroRes
import StanleyConj.StanleySmoothDefs

/-!
# The Macdonald coefficient `⟨J_μ J_ν, J_λ⟩_{q,t}` at `q = t = 0`

`UnionCorr.StanleySmooth.macAtZero` proves `MacAtZero` (`StanleySmoothDefs.lean`): for a Macdonald
family `Q` over `ℚ(q, t)`, the coefficient `⟨J_μ J_ν, J_λ⟩_{q,t}` is `p / r` with `p, r ∈ ℚ[q, t]`,
`r(0, 0) ≠ 0` and `p(0, 0) = c^λ_{μν} r(0, 0)`, where `c^λ_{μν} = ⟨s_μ s_ν, s_λ⟩` is the
Littlewood–Richardson coefficient (`lrCoeff`). In the language of `MacAtZeroRes.lean` it is
regular at `q = t = 0` with value `c^λ_{μν}` (`MacZero.HasRes`). It is used for the Stanley sums
of `StanleySmoothDefs.lean`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995):
I (4.7), the Hall scalar product `⟨p_ρ, p_σ⟩ = δ_{ρσ} z_ρ`, and I (4.8), the orthonormality of
the `s_λ` (p. 64), III (2.3) (p. 208), VI (4.7) (p. 322), and VI (4.14)(i), (ii) (p. 324).
The proof of regularity at the two-parameter origin is ours.

The proof repeats the argument of the Jack limit (`JackLimitInt.lean`, `MacStanleyC1.lean`) at
the point `q = t = 0`.

* `MacZero.reg_macP`: the `p_ρ`-coefficients of `P_λ(q, t)` are regular at `q = t = 0`. Write
  `P_λ = m_λ + Σ_{μ < λ} u_μ m_μ` (`JackLimit.eq_mQ_add_sum`). Orthogonality to the `m_ν` with
  `ν < λ` gives `G u = -b` with `G_{νμ} = ⟨m_ν, m_μ⟩_{q,t}` and `b_ν = ⟨m_ν, m_λ⟩_{q,t}`
  (`JackLimit.macForm_system`). The Macdonald weights have value `z_ρ`
  (`MacZero.hasRes_macWeight`), so `G` is regular with value the Gram matrix of the `m_μ` for the
  Hall scalar product, whose determinant is nonzero because the Hall scalar product over `ℚ` is
  anisotropic (`MacZero.hallForm_anisotropic`). Cramer's rule (`MacZero.isReg_of_mulVec_eq`)
  shows that the `u_μ` are regular.
* `MacZero.isOrthoTriangular_res`: the values at `q = t = 0` of the `P_λ` satisfy Macdonald
  VI (4.7)(a), (b) for the Hall scalar product.
* `MacZero.isOrthoTriangular_schur`: so do the Schur functions, by the bialternant formula
  (`SchurFacts.isDom_of_coeff_schur`, `SchurFacts.coeff_schur_self`) and Macdonald I (4.8)
  (`SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal`).
* `MacZero.macdonald1995_vi_eq_4_14_i_p_at_origin_eq_schur`: hence `P_λ(x; 0, 0) = s_λ(x)`
  (`SymFun.IsOrthoTriangular.unique`). This is the origin case of Macdonald VI (4.14)(i).
  It also follows from the Hall–Littlewood specializations VI (4.14)(ii) and III (2.3).
* `MacZero.hasRes_macPair`: `⟨J_μ J_ν, J_λ⟩_{q,t} = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_{q,t}`
  (`MacZero.macPair_eq_mul`), each `c_σ = Π_{c ∈ σ} (1 - q^{a(c)} t^{l(c)+1})` has value `1`
  (`MacZero.hasRes_macC`), and `⟨P_μ P_ν, P_λ⟩_{q,t}` has value `⟨s_μ s_ν, s_λ⟩ = c^λ_{μν}`.
-/

open MvPolynomial

noncomputable section

namespace MacZero

/-! ### Coefficients of `m_μ` and the Macdonald scalar product at `q = t = 0` -/

/-- For `f` with regular coefficients, the coefficient of `m_μ` in `f` is regular, and its value
is the coefficient of `m_μ` in `resSym f`. -/
theorem monCoeff_hasRes {f : SymFun QQt} (hf : RegSym f) (N : ℕ) (μ : YoungDiagram) :
    HasRes (SymFun.monCoeff N μ f) (SymFun.monCoeff N μ (resSym f)) := by
  rw [JackLimit.monCoeff_eq_sum (algebraMap ℚ QQt) N μ f (Finset.Subset.refl _),
    JackLimit.monCoeff_eq_sum (RingHom.id ℚ) N μ (resSym f) (support_resSym_subset f)]
  exact hasRes_sum _ fun ρ _ => (hasRes_res (hf ρ)).mul (hasRes_rat _)

/-- For `f`, `g` with regular coefficients, `⟨f, g⟩_{q,t}` is regular, and its value is the Hall
scalar product `⟨resSym f, resSym g⟩`. -/
theorem macForm_hasRes {f g : SymFun QQt} (hf : RegSym f) (hg : RegSym g) :
    HasRes (SymFun.macForm macQ macT f g) (SymFun.hallForm (resSym f) (resSym g)) := by
  rw [SymFun.hallForm, SymFun.diagForm_eq_sum_of_subset _ (support_resSym_subset f),
    SymFun.macForm, SymFun.diagForm]
  exact hasRes_sum _ fun ρ _ =>
    ((hasRes_res (hf ρ)).mul (hasRes_res (hg ρ))).mul (hasRes_macWeight ρ)

theorem regSym_mQ (μ : YoungDiagram) : RegSym (JackLimit.mQ μ) := regSym_map_rat _

/-! ### The Hall scalar product over `ℚ` is anisotropic -/

/-- The Hall scalar product over `ℚ` is anisotropic: `⟨f, f⟩ = Σ_ρ [p_ρ]f² z_ρ` with `z_ρ > 0`. -/
theorem hallForm_anisotropic (f : SymFun ℚ) (h : SymFun.hallForm f f = 0) : f = 0 := by
  unfold SymFun.hallForm SymFun.diagForm at h
  have hnn : ∀ ρ ∈ f.support, 0 ≤ coeff ρ f * coeff ρ f * (PowType.zee ρ : ℚ) := fun ρ _ =>
    mul_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h
  ext ρ
  rw [coeff_zero]
  by_contra hne
  rcases mul_eq_zero.1 (h0 ρ (mem_support_iff.2 hne)) with h1 | h1
  · exact hne (mul_self_eq_zero.1 h1)
  · exact (Nat.cast_ne_zero.2 (JackLimit.zee_pos ρ).ne') h1

/-- The Gram matrix of the Hall scalar product on a family `e_μ` (`μ ∈ S`) whose coefficient of
`m_ν` is `δ_{νμ}` for `ν ∈ S` has nonzero determinant. -/
theorem det_gram_ne_zero {n : ℕ} (S : Finset YoungDiagram) [DecidableEq S]
    (e : YoungDiagram → SymFun ℚ)
    (he1 : ∀ μ ∈ S, SymFun.monCoeff n μ (e μ) = 1)
    (he0 : ∀ μ ∈ S, ∀ ν ∈ S, ν ≠ μ → SymFun.monCoeff n ν (e μ) = 0) :
    (Matrix.of fun ν μ : S => SymFun.hallForm (e ν) (e μ)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hfe : ∀ ν : S, SymFun.hallForm (e ν) (∑ μ : S, v μ • e μ) = 0 := by
    intro ν
    have h := congrFun hv ν
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [SymFun.hallForm, JackLimit.diagForm_sum_smul_right]
    exact Eq.trans (Finset.sum_congr rfl fun μ _ => mul_comm _ _) h
  have hff : SymFun.hallForm (∑ μ : S, v μ • e μ) (∑ μ : S, v μ • e μ) = 0 := by
    have e1 : SymFun.hallForm (∑ μ : S, v μ • e μ) (∑ μ : S, v μ • e μ) =
        ∑ μ : S, v μ * SymFun.diagForm (fun ρ => (ρ.zee : ℚ)) (∑ μ : S, v μ • e μ) (e μ) :=
      JackLimit.diagForm_sum_smul_right _ _ _ _ _
    rw [e1]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [SymFun.diagForm_comm]
    exact mul_eq_zero_of_right _ (hfe μ)
  have hf0 := hallForm_anisotropic _ hff
  apply hv0
  funext ν
  have hc : SymFun.monCoeff n ν (∑ μ : S, v μ • e μ) = v ν := by
    rw [SymFun.monCoeff_sum]
    simp only [SymFun.monCoeff_smul]
    rw [Finset.sum_eq_single ν]
    · rw [he1 ν ν.2, mul_one]
    · intro μ _ hμν
      rw [he0 μ μ.2 ν ν.2 (fun h => hμν (Subtype.ext h).symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ ν) h
  rw [← hc, hf0, SymFun.monCoeff_zero]
  rfl

/-! ### The coefficients of `P_λ(q, t)` are regular at `q = t = 0` -/

/-- Gram matrix of the monomial symmetric functions strictly below λ in dominance order,
for the Macdonald scalar product over ℚ(q,t). -/
def lowerGram (lam : YoungDiagram) : Matrix (JackLimit.below lam) (JackLimit.below lam) QQt :=
  Matrix.of fun ν μ => SymFun.macForm macQ macT (JackLimit.mQ ν) (JackLimit.mQ μ)

/-- Right hand side for the lower coefficients of the monic orthogonal polynomial of shape λ. -/
def lowerRhs (lam : YoungDiagram) (ν : JackLimit.below lam) : QQt :=
  -SymFun.macForm macQ macT (JackLimit.mQ ν) (JackLimit.mQ lam)

/-- The lower Gram matrix has regular entries at the origin. -/
theorem lowerGram_reg (lam : YoungDiagram) (ν μ : JackLimit.below lam) :
    IsReg (lowerGram lam ν μ) :=
  (macForm_hasRes (regSym_mQ ν) (regSym_mQ μ)).isReg

/-- At the origin the lower Gram matrix becomes a nonsingular Hall Gram matrix. -/
theorem lowerGram_res_det_ne_zero (lam : YoungDiagram) [DecidableEq (JackLimit.below lam)] :
    ((lowerGram lam).map res).det ≠ 0 := by
  have hAres : (lowerGram lam).map res =
      Matrix.of fun ν μ : JackLimit.below lam =>
        SymFun.hallForm (resSym (JackLimit.mQ ν)) (resSym (JackLimit.mQ μ)) := by
    ext ν μ
    exact (macForm_hasRes (regSym_mQ ν) (regSym_mQ μ)).res_eq
  rw [hAres]
  refine det_gram_ne_zero (n := lam.size) (JackLimit.below lam)
    (fun μ => resSym (JackLimit.mQ μ)) ?_ ?_
  · intro μ hμ
    rw [← (monCoeff_hasRes (regSym_mQ μ) _ _).res_eq,
      JackLimit.monCoeff_mQ_self (JackLimit.mem_below.1 hμ).1.1, res_one]
  · intro μ hμ ν hν hne
    rw [← (monCoeff_hasRes (regSym_mQ μ) _ _).res_eq,
      JackLimit.monCoeff_mQ_of_ne (JackLimit.mem_below.1 hμ).1.1
        ((YoungDiagram.length_le_size ν).trans (JackLimit.mem_below.1 hν).1.1.le) hne,
      res_zero]

/-- Orthogonality gives the linear system for the lower monomial coefficients of any
Macdonald family in the normalization of Macdonald (1995), VI (4.7). -/
theorem lowerGram_mulVec {P : YoungDiagram → SymFun QQt} (hP : SymFun.IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) :
    (lowerGram lam).mulVec (fun μ => SymFun.monCoeff lam.size μ (P lam)) = lowerRhs lam := by
  funext ν
  have h := JackLimit.macForm_system hP ν.2
  have h' : ∑ μ ∈ JackLimit.below lam, SymFun.monCoeff lam.size μ (P lam) *
      SymFun.macForm macQ macT (JackLimit.mQ ν) (JackLimit.mQ μ) =
        -SymFun.macForm macQ macT (JackLimit.mQ ν) (JackLimit.mQ lam) :=
    eq_neg_of_add_eq_zero_right h
  simp only [lowerGram, lowerRhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← h', ← Finset.sum_coe_sort (JackLimit.below lam)]
  exact Finset.sum_congr rfl fun μ _ => mul_comm _ _

/-- **The coefficients of a Macdonald family are regular at `q = t = 0`.** -/
theorem reg_macP {P : YoungDiagram → SymFun QQt} (hP : SymFun.IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) : RegSym (P lam) := by
  classical
  have hP' : SymFun.IsOrthoTriangular (SymFun.macForm macQ macT) P := hP
  have hc : ∀ ν, IsReg (lowerRhs lam ν) := fun ν =>
    (macForm_hasRes (regSym_mQ ν) (regSym_mQ lam)).isReg.neg
  have key := isReg_of_mulVec_eq _ (lowerGram_reg lam) (lowerGram_res_det_ne_zero lam)
    hc (lowerGram_mulVec hP lam)
  intro ρ
  rw [JackLimit.eq_mQ_add_sum hP' lam, coeff_add, coeff_sum]
  refine (regSym_mQ lam ρ).add (isReg_sum _ fun μ hμ => ?_)
  rw [coeff_smul, smul_eq_mul]
  exact (key ⟨μ, hμ⟩).mul (regSym_mQ μ ρ)

/-! ### `P_λ(x; 0, 0) = s_λ(x)` -/

/-- **The values at `q = t = 0` of a Macdonald family satisfy Macdonald VI (4.7)(a), (b) for the
Hall scalar product.** The coefficient of `m_μ` in the value of `P_λ` is the value of the
coefficient of `m_μ` in `P_λ` (`monCoeff_hasRes`), which gives homogeneity, monicity and
triangularity. Orthogonality is the value of the Macdonald orthogonality (`macForm_hasRes`). -/
theorem isOrthoTriangular_res {P : YoungDiagram → SymFun QQt}
    (hP : SymFun.IsMacdonaldP macQ macT P) :
    SymFun.IsOrthoTriangular SymFun.hallForm (fun lam => resSym (P lam)) := by
  have hP' : SymFun.IsOrthoTriangular (SymFun.macForm macQ macT) P := hP
  have hreg := reg_macP hP
  refine ⟨fun lam => ?_, fun lam => ?_, fun lam μ hμ h => ?_, fun lam μ h => ?_⟩
  · intro d hd
    apply hP'.homogeneous lam
    intro h0
    apply hd
    rw [coeff_resSym, h0, res_zero]
  · show SymFun.monCoeff lam.size lam (resSym (P lam)) = 1
    rw [← (monCoeff_hasRes (hreg lam) _ _).res_eq, hP'.monic lam, res_one]
  · apply hP'.triangular lam μ hμ
    intro h0
    apply h
    rw [← (monCoeff_hasRes (hreg lam) _ _).res_eq, h0, res_zero]
  · show SymFun.hallForm (resSym (P lam)) (resSym (P μ)) = 0
    rw [← (macForm_hasRes (hreg lam) (hreg μ)).res_eq, hP'.orthogonal lam μ h, res_zero]

/-- **The Schur functions satisfy Macdonald VI (4.7)(a), (b) for the Hall scalar product.**
`s_λ` is homogeneous of degree `|λ|` (`SymFun.isHomogeneous_schur`), the coefficient of `x^λ` in
`s_λ(x_1, …, x_N)` is `1` (`SchurFacts.coeff_schur_self`), every monomial `x^μ` of
`s_λ(x_1, …, x_N)` has `μ ≤ λ` (`SchurFacts.isDom_of_coeff_schur`, `SymFun.domLE_of_isDom`), and
the `s_λ` are orthonormal (Macdonald I (4.8), `SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal`). -/
theorem isOrthoTriangular_schur :
    SymFun.IsOrthoTriangular SymFun.hallForm (fun lam => (SymFun.schur lam : SymFun ℚ)) := by
  refine ⟨fun lam => SymFun.isHomogeneous_schur lam, fun lam => ?_, fun lam μ hμ h => ?_,
    fun lam μ h => ?_⟩
  · exact SchurFacts.coeff_schur_self lam (YoungDiagram.length_le_size lam)
  · exact SymFun.domLE_of_isDom (YoungDiagram.length_le_size lam) hμ
      (SchurFacts.isDom_of_coeff_schur lam (YoungDiagram.length_le_size lam) _ h)
  · have e := SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal lam μ
    rwa [if_neg h] at e

/-- **Macdonald's Schur specialization at the origin.** In *Symmetric functions and Hall
polynomials*, 2nd ed. (1995), VI (4.14)(i), p. 324, Macdonald states
`P_λ(x; t, t) = Q_λ(x; t, t) = s_λ(x)`. This theorem gives the `P_λ` identity at `(q, t) = (0, 0)`.
The coefficients are regular there by `reg_macP`. The specialized family and the Schur family
both satisfy the triangularity and orthogonality of VI (4.7) for the Hall scalar product.
The origin identity also follows from the Hall–Littlewood specializations VI (4.14)(ii),
p. 324, and III (2.3), p. 208. -/
theorem macdonald1995_vi_eq_4_14_i_p_at_origin_eq_schur {P : YoungDiagram → SymFun QQt}
    (hP : SymFun.IsMacdonaldP macQ macT P)
    (lam : YoungDiagram) : resSym (P lam) = SymFun.schur lam :=
  congrFun (SymFun.IsOrthoTriangular.unique (w := fun ρ => (ρ.zee : ℚ)) hallForm_anisotropic
    (isOrthoTriangular_res hP) isOrthoTriangular_schur) lam

/-! ### `⟨J_μ J_ν, J_λ⟩_{q,t}` at `q = t = 0` -/

/-- `⟨P_μ P_ν, P_λ⟩_{q,t}` is regular at `q = t = 0` with value `⟨s_μ s_ν, s_λ⟩ = c^λ_{μν}`. -/
theorem hasRes_macForm_macP {Q : YoungDiagram → SymFun QQt}
    (hQ : SymFun.IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram) :
    HasRes (SymFun.macForm macQ macT (Q μ * Q ν) (Q lam)) (lrCoeff μ ν lam) := by
  rw [lrCoeff_eq_hallForm]
  have hreg := reg_macP hQ
  have h := macForm_hasRes ((hreg μ).mul (hreg ν)) (hreg lam)
  rwa [resSym_mul (hreg μ) (hreg ν), macdonald1995_vi_eq_4_14_i_p_at_origin_eq_schur hQ,
    macdonald1995_vi_eq_4_14_i_p_at_origin_eq_schur hQ,
    macdonald1995_vi_eq_4_14_i_p_at_origin_eq_schur hQ] at h

/-- `⟨J_μ J_ν, J_λ⟩_{q,t} = c_μ c_ν c_λ ⟨P_μ P_ν, P_λ⟩_{q,t}`, with `J_σ = c_σ(q,t) P_σ`
(Macdonald VI (8.3)). -/
theorem macPair_eq_mul (Q : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram) :
    SymFun.macPair macQ macT Q μ ν lam = SymFun.macC macQ macT μ * SymFun.macC macQ macT ν *
      SymFun.macC macQ macT lam * SymFun.macForm macQ macT (Q μ * Q ν) (Q lam) := by
  unfold SymFun.macPair SymFun.macJ
  rw [smul_mul_smul_comm, SymFun.macForm_smul_left, SymFun.macForm_smul_right]
  ring

/-- **`⟨J_μ J_ν, J_λ⟩_{q,t}` is regular at `q = t = 0`, with value `c^λ_{μν}`.** The factors
`c_σ(q, t)` have value `1` (`hasRes_macC`), and `⟨P_μ P_ν, P_λ⟩_{q,t}` has value `c^λ_{μν}`
(`hasRes_macForm_macP`). -/
theorem hasRes_macPair {Q : YoungDiagram → SymFun QQt} (hQ : SymFun.IsMacdonaldP macQ macT Q)
    (μ ν lam : YoungDiagram) :
    HasRes (SymFun.macPair macQ macT Q μ ν lam) (lrCoeff μ ν lam) := by
  rw [macPair_eq_mul]
  simpa using (((hasRes_macC μ).mul (hasRes_macC ν)).mul (hasRes_macC lam)).mul
    (hasRes_macForm_macP hQ μ ν lam)

end MacZero

namespace UnionCorr

namespace StanleySmooth

/-- **`MacAtZero`**: for a Macdonald family `Q` over `ℚ(q, t)` and partitions `μ`, `ν`, `λ`,
`⟨J_μ J_ν, J_λ⟩_{q,t} = p / r` with `p, r ∈ ℚ[q, t]`, `r(0, 0) ≠ 0` and
`p(0, 0) = c^λ_{μν} r(0, 0)`. This is `MacZero.hasRes_macPair`. -/
theorem macAtZero : MacAtZero := fun _ hQ μ ν lam => MacZero.hasRes_macPair hQ μ ν lam

end StanleySmooth

end UnionCorr

end
