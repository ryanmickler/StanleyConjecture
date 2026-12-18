import StanleyConj.ZetaLinkTableB
import StanleyConj.ZetaLinkSign

/-!
# `ExtWeightsTable`: formula (E) is the sum of the weights of the hooks of `F_T · O`

This file proves `ExtWeightsTable` of `ZetaLink.lean`. The source is
`stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026, called the
zeta report), Theorem 5.1, Steps 2–4. The second form
(E2) of formula (E) is `formulaE_eq` (`ZetaLinkTableA.lean`), the boxes of `μ` of the types
(A)–(D) are `sum_st_mu_eq` (`ZetaLinkTableB.lean`). This file has the core boxes, the boxes of the
strip, the boxes of `ν`, the observers, and the comparison.

Notation as in `ZetaDefs.lean`: component `a` lies in column `c_a`, in the rows `f_a, …, ℓ_a`.
`u = e^{ε₁}`, `v = e^{ε₂}`, `M a b = u^a v^b`, `Q_X = Σ_{b ∈ X} e^{d(b)}` (`qChar X`) for a set of
boxes `X`, and `conj` inverts `u` and `v`. `F` and `L` are the sets of the first and the last
boxes of the components, `V_0` is the first component, `c_00` its last box and `C = n - 1`.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

namespace Table

open Classical Link

open UnionCorr.Table

open StairTC.WeightsAux (mem_hook21 rowLen_hook21 colLen_hook21)

noncomputable section

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The term `u^{1 + c_i - c_j} v^{f_i - ℓ_j}` of `u Q_F conj(Q_L)`. -/
def Tw (i j : Fin n) : Char :=
  M (1 + (compCol μ lam hn i : ℤ) - compCol μ lam hn j) (firstRow μ lam hn i - lastRow μ lam hn j)

variable {μ lam}

/-! ## `u Q_F conj(Q_L)` and the core boxes -/

theorem qF_qL : M 1 0 * qChar (firstBoxes μ lam hn) * conj (qChar (lastBoxes μ lam hn)) =
    ∑ p : Fin n × Fin n, Tw μ lam hn p.1 p.2 := by
  have hF : qChar (firstBoxes μ lam hn) =
      ∑ a : Fin n, M (compCol μ lam hn a) (firstRow μ lam hn a) := by
    rw [qChar_eq, firstBoxes, Finset.sum_image]
    · refine Finset.sum_congr rfl fun a _ => ?_
      refine M_congr rfl ?_
      simp only
      rw [firstRow_toNat]
      rfl
    · intro a _ b _ h
      exact compCol_inj μ lam hn (Prod.mk.inj h).2
  have hL : qChar (lastBoxes μ lam hn) =
      ∑ a : Fin n, M (compCol μ lam hn a) (lastRow μ lam hn a) := by
    rw [qChar_eq, lastBoxes, Finset.sum_image]
    · refine Finset.sum_congr rfl fun a _ => ?_
      refine M_congr rfl ?_
      have := colLen_lt μ lam hn a
      simp only
      rw [lastRow_toNat]
      unfold lastRow
      omega
    · intro a _ b _ h
      exact compCol_inj μ lam hn (Prod.mk.inj h).2
  rw [hF, hL, conj_sum, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [conj_M, M_mul, M_mul, Tw]
  exact M_congr (by ring) (by ring)

theorem sum_Tw_split (h0 : 0 < n) (T : Fin n → Fin n → Char) :
    ∑ p : Fin n × Fin n, T p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), T p.1 p.2 +
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 ≤ p.1 ∧ (p.1 : ℕ) ≠ 0), T p.1 p.2 +
      T ⟨0, h0⟩ ⟨0, h0⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2),
    add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.1 < p.2) (fun p => (p.1 : ℕ) ≠ 0),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  · have h : Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2 ∧ ¬ (p.1 : ℕ) ≠ 0) =
        {((⟨0, h0⟩ : Fin n), (⟨0, h0⟩ : Fin n))} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff, Fin.lt_def, not_lt]
      omega
    rw [h, Finset.sum_singleton]

theorem lastRow_toNat_inj (hs : KTT.IsVerticalStrip μ lam) {a b : Fin n}
    (h : (lastRow μ lam hn a).toNat = (lastRow μ lam hn b).toNat) : a = b := by
  rw [lastRow_toNat, lastRow_toNat] at h
  have a1 := colLen_lt μ lam hn a
  have a2 := colLen_lt μ lam hn b
  rcases lt_trichotomy a b with h' | h' | h'
  · have := Link.colLen_le_of_lt hn hs h'
    omega
  · exact h'
  · have := Link.colLen_le_of_lt hn hs h'
    omega

theorem firstRow_toNat_inj (hs : KTT.IsVerticalStrip μ lam) {a b : Fin n}
    (h : (firstRow μ lam hn a).toNat = (firstRow μ lam hn b).toNat) : a = b := by
  rw [firstRow_toNat, firstRow_toNat] at h
  have a1 := colLen_lt μ lam hn a
  have a2 := colLen_lt μ lam hn b
  rcases lt_trichotomy a b with h' | h' | h'
  · have := Link.colLen_le_of_lt hn hs h'
    omega
  · exact h'
  · have := Link.colLen_le_of_lt hn hs h'
    omega

/-- The core boxes `a_ji` of `μ` have the weights `-L_b` of the terms `i < j` of
`u Q_F conj(Q_L)`. -/
theorem sum_coreMu (hs : KTT.IsVerticalStrip μ lam) :
    ∑ b ∈ coreMu μ lam hn, stMu μ lam b =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), Tw μ lam hn p.1 p.2 := by
  unfold coreMu
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl ?_
    rintro ⟨i, j⟩ hp
    have hij : i < j := (Finset.mem_filter.1 hp).2
    clear hp
    simp only
    rw [lastRow_toNat]
    have hcj := colLen_lt μ lam hn j
    have hle := Link.colLen_le_of_lt hn hs hij
    have hrow := rowLen_of_skew hs (c := compCol μ lam hn j)
      (r := lam.colLen (compCol μ lam hn j) - 1) (by omega) (by omega)
    have hmem : (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn i) ∈ μ :=
      YoungDiagram.mem_iff_lt_colLen.2 (by omega)
    have hstrip : stripRow μ lam (lam.colLen (compCol μ lam hn j) - 1) :=
      stripRow_of_mem (c := compCol μ lam hn j) (by omega) (by omega)
    have hnot : ¬ stateUMu μ lam
        (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn i) := fun h => h.2 hstrip
    rw [stMu, if_neg hnot, lW_eq μ hmem, hrow.1, Tw]
    refine M_congr (by ring) ?_
    unfold firstRow lastRow
    omega
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [compCol_inj μ lam hn h.2, lastRow_toNat_inj hn hs h.1]

/-- All core boxes `coreLam` of a vertical strip `λ/μ` belong to `λ`: the boxes indexed by the weak
lower triangle, and `c_00`. -/
theorem coreLam_subset (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    coreLam μ lam hn ⊆ lam.cells := by
  intro c hc
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
  rcases (mem_coreLam μ lam hn h0 c).1 hc with ⟨i, j, hji, -, rfl⟩ | rfl
  · have hci := colLen_lt μ lam hn i
    rcases hji.eq_or_lt with rfl | h
    · exact hci
    · have := Link.colLen_le_of_lt hn hs h
      have := colLen_lt μ lam hn j
      show μ.colLen (compCol μ lam hn i) < lam.colLen (compCol μ lam hn j)
      omega
  · have := colLen_lt μ lam hn ⟨0, h0⟩
    show lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1 < lam.colLen (compCol μ lam hn ⟨0, h0⟩)
    omega

/-- The core boxes of `λ` have the weights `U_b` of the terms `j ≤ i`, `i ≠ 0` of
`u Q_F conj(Q_L)`, and `c_00` has the weight `ε₁`. -/
theorem sum_coreLam (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    ∑ b ∈ coreLam μ lam hn, stLam μ lam hn b =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 ≤ p.1 ∧ (p.1 : ℕ) ≠ 0),
        Tw μ lam hn p.1 p.2 + M 1 0 := by
  have hc0 := colLen_lt μ lam hn ⟨0, h0⟩
  unfold coreLam
  rw [dif_pos h0, Finset.sum_union, Finset.sum_image, Finset.sum_singleton]
  · congr 1
    · refine Finset.sum_congr rfl ?_
      rintro ⟨i, j⟩ hp
      obtain ⟨hji, hi⟩ := (Finset.mem_filter.1 hp).2
      clear hp
      simp only at hji hi ⊢
      rw [firstRow_toNat]
      have hci := colLen_lt μ lam hn i
      have hrow := rowLen_of_skew hs (c := compCol μ lam hn i)
        (r := μ.colLen (compCol μ lam hn i)) le_rfl hci
      have hlt : μ.colLen (compCol μ lam hn i) < lam.colLen (compCol μ lam hn j) := by
        rcases hji.eq_or_lt with rfl | h
        · exact hci
        · have := Link.colLen_le_of_lt hn hs h
          have := colLen_lt μ lam hn j
          omega
      have hmem : (μ.colLen (compCol μ lam hn i), compCol μ lam hn j) ∈ lam :=
        YoungDiagram.mem_iff_lt_colLen.2 hlt
      have hstrip : stripRow μ lam (μ.colLen (compCol μ lam hn i)) :=
        stripRow_of_mem (c := compCol μ lam hn i) le_rfl hci
      have hnot : ¬ stateULam μ lam hn (μ.colLen (compCol μ lam hn i), compCol μ lam hn j) := by
        rintro (hU | ⟨h0', -, h2, -⟩)
        · exact hU.2 hstrip
        · rw [firstRow_toNat] at h2
          simp only at h2
          have hlt0 : (⟨0, h0'⟩ : Fin n) < i := by
            rw [Fin.lt_def]
            exact Nat.pos_of_ne_zero hi
          have := Link.colLen_le_of_lt hn hs hlt0
          omega
      rw [stLam, if_neg hnot, uW_eq lam hmem, hrow.2, Tw]
      refine M_congr (by push_cast; ring) ?_
      unfold firstRow lastRow
      ring
    · rw [lastRow_toNat]
      have hrow := rowLen_of_skew hs (c := compCol μ lam hn ⟨0, h0⟩)
        (r := lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1) (by omega) (by omega)
      have hmem : (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1, compCol μ lam hn ⟨0, h0⟩) ∈ lam :=
        YoungDiagram.mem_iff_lt_colLen.2 (by omega)
      have hstrip : stripRow μ lam (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1) :=
        stripRow_of_mem (c := compCol μ lam hn ⟨0, h0⟩) (by omega) (by omega)
      have hnot : ¬ stateULam μ lam hn
          (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1, compCol μ lam hn ⟨0, h0⟩) := by
        rintro (hU | ⟨h0', -, -, h3⟩)
        · exact hU.2 hstrip
        · rw [lastRow_toNat] at h3
          simp only at h3
          omega
      rw [stLam, if_neg hnot, uW_eq lam hmem, hrow.2]
      refine M_congr (by push_cast; ring) ?_
      omega
  · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [compCol_inj μ lam hn h.2, firstRow_toNat_inj hn hs h.1]
  · rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨⟨i, j⟩, hp, heq⟩
    obtain ⟨-, hi⟩ := (Finset.mem_filter.1 hp).2
    clear hp
    simp only [Prod.mk.injEq] at heq hi
    rw [firstRow_toNat, lastRow_toNat] at heq
    have hlt0 : (⟨0, h0⟩ : Fin n) < i := by
      rw [Fin.lt_def]
      exact Nat.pos_of_ne_zero hi
    have := Link.colLen_le_of_lt hn hs hlt0
    have := colLen_lt μ lam hn i
    omega

/-! ## The boxes of the strip -/

/-- The boxes of the strip as boxes of `λ`: `U_b`, and `-L_b` for the boxes of `V_0` other than
`c_00`. -/
theorem sum_stLam_skew (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    ∑ b ∈ lam.cells \ μ.cells, stLam μ lam hn b =
      ∑ c ∈ KTT.stripCols μ lam, ∑ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c),
        M 1 ((r : ℤ) + 1 - lam.colLen c) +
      ∑ r ∈ Finset.Ico (μ.colLen (compCol μ lam hn ⟨0, h0⟩))
          (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1),
        (M 0 ((lam.colLen (compCol μ lam hn ⟨0, h0⟩) : ℤ) - r) -
          M 1 ((r : ℤ) + 1 - lam.colLen (compCol μ lam hn ⟨0, h0⟩))) := by
  have hpt : ∀ c ∈ KTT.stripCols μ lam, ∀ r ∈ Finset.Ico (μ.colLen c) (lam.colLen c),
      stLam μ lam hn (r, c) = M 1 ((r : ℤ) + 1 - lam.colLen c) +
        (if c = compCol μ lam hn ⟨0, h0⟩ ∧ r < lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1 then
          M 0 ((lam.colLen c : ℤ) - r) - M 1 ((r : ℤ) + 1 - lam.colLen c) else 0) := by
    intro c _ r hr
    rw [Finset.mem_Ico] at hr
    have hrow := rowLen_of_skew hs hr.1 hr.2
    have hmem : (r, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 hr.2
    have hstrip : stripRow μ lam r := stripRow_of_mem hr.1 hr.2
    have hiff : stateULam μ lam hn (r, c) ↔
        c = compCol μ lam hn ⟨0, h0⟩ ∧ r < lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1 := by
      constructor
      · rintro (hU | ⟨_, h1, -, h3⟩)
        · exact absurd hstrip hU.2
        · rw [lastRow_toNat] at h3
          exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        refine Or.inr ⟨h0, h1, ?_, ?_⟩
        · rw [firstRow_toNat, ← h1]
          exact hr.1
        · rw [lastRow_toNat]
          exact h3
    by_cases h : c = compCol μ lam hn ⟨0, h0⟩ ∧ r < lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1
    · rw [stLam, if_pos (hiff.2 h), if_pos h, lW_eq lam hmem, hrow.2]
      have e : M ((c : ℤ) + 1 - ((c + 1 : ℕ) : ℤ)) ((lam.colLen c : ℤ) - r) =
          M 0 ((lam.colLen c : ℤ) - r) := M_congr (by push_cast; ring) rfl
      rw [e]
      abel
    · rw [stLam, if_neg (mt hiff.1 h), if_neg h, uW_eq lam hmem, hrow.2, add_zero]
      exact M_congr (by push_cast; ring) rfl
  rw [sum_skew_cols μ lam (fun b => stLam μ lam hn b),
    Finset.sum_congr rfl (fun c hc => Finset.sum_congr rfl (hpt c hc))]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (compCol μ lam hn ⟨0, h0⟩)]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_Ico, true_and]
    omega
  · intro c _ hne
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg (fun h => hne h.1)]
  · intro h
    exact absurd (compCol_mem μ lam hn ⟨0, h0⟩) h

/-- The two sums over `V_0 \ {c_00}`, by exponents: for `f < e` and `K = e - f`,
`Σ_{f ≤ r < e-1} v^{e-r} = Σ_{2 ≤ j ≤ K} v^j` and
`Σ_{f ≤ r < e-1} u v^{r+1-e} = Σ_{1 ≤ l < K} u v^{-l}`. -/
theorem sum_V0 {f e K : ℕ} (hfe : f < e) (hK : K = e - f) :
    ∑ r ∈ Finset.Ico f (e - 1), M 0 ((e : ℤ) - r) = ∑ j ∈ Finset.Ico 2 (K + 1), M 0 (j : ℤ) ∧
    ∑ r ∈ Finset.Ico f (e - 1), M 1 ((r : ℤ) + 1 - e) = ∑ l ∈ Finset.Ico 1 K, M 1 (-(l : ℤ)) := by
  constructor
  · refine Finset.sum_nbij' (fun r => e - r) (fun j => e - j) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico] at hr ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      show e - (e - r) = r
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      show e - (e - j) = j
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      refine M_congr rfl ?_
      show (e : ℤ) - r = ((e - r : ℕ) : ℤ)
      omega
  · refine Finset.sum_nbij' (fun r => e - 1 - r) (fun l => e - 1 - l) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ico] at hr ⊢
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      show e - 1 - (e - 1 - r) = r
      omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      show e - 1 - (e - 1 - j) = j
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      refine M_congr rfl ?_
      show (r : ℤ) + 1 - e = -((e - 1 - r : ℕ) : ℤ)
      omega

/-! ## The boxes of `ν` and the observers -/

theorem uW_hook {k r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ k) :
    ex (uW (hook21 k) (r, 0)) = M 1 ((r : ℤ) - k) := by
  have hmem : (r, 0) ∈ hook21 k :=
    (YoungDiagram.mem_cells _).1 (mem_hook21.2 ⟨h2, by norm_num, Or.inr rfl⟩)
  rw [uW_eq _ hmem, rowLen_hook21, colLen_hook21, if_neg (by omega), if_pos h2, if_pos rfl]
  exact M_congr (by norm_num) (by push_cast; ring)

theorem lW_hook {k r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ k) :
    ex (lW (hook21 k) (r, 0)) = M 0 ((k : ℤ) - r + 1) := by
  have hmem : (r, 0) ∈ hook21 k :=
    (YoungDiagram.mem_cells _).1 (mem_hook21.2 ⟨h2, by norm_num, Or.inr rfl⟩)
  rw [lW_eq _ hmem, rowLen_hook21, colLen_hook21, if_neg (by omega), if_pos h2, if_pos rfl]
  exact M_congr (by norm_num) (by push_cast; ring)

/-- The exterior boxes of `ν`: `u v^{-l}` for the legs `l < |V_0| - 1` and `v^{l+1}` for the legs
`l ≥ |V_0| + n - 3`. -/
theorem sum_nu (k : ℕ) (h3 : 3 ≤ n) (hv : 1 ≤ v0 μ lam hn) (hk : v0 μ lam hn + n ≤ k + 3) :
    ∑ r ∈ nuExt μ lam hn k, (if k - r < v0 μ lam hn - 1 then ex (uW (hook21 k) (r, 0))
        else ex (lW (hook21 k) (r, 0))) =
      ∑ l ∈ Finset.Ico 0 (v0 μ lam hn - 1), M 1 (-(l : ℤ)) +
        ∑ j ∈ Finset.Ico (v0 μ lam hn + n - 2) (k + 1), M 0 (j : ℤ) := by
  rw [Finset.sum_ite]
  congr 1
  · refine Finset.sum_nbij' (fun r => k - r) (fun l => k - l) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr ⊢
      omega
    · intro l hl
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hl ⊢
      omega
    · intro r hr
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc] at hr
      show k - (k - r) = r
      omega
    · intro l hl
      simp only [Finset.mem_Ico] at hl
      show k - (k - l) = l
      omega
    · intro r hr
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc] at hr
      rw [uW_hook hr.1.1.1 hr.1.1.2]
      refine M_congr rfl ?_
      show (r : ℤ) - k = -((k - r : ℕ) : ℤ)
      omega
  · refine Finset.sum_nbij' (fun r => k - r + 1) (fun j => k + 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hr ⊢
      omega
    · intro j hj
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
      omega
    · intro r hr
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc] at hr
      show k + 1 - (k - r + 1) = r
      omega
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      show k - (k + 1 - j) + 1 = j
      omega
    · intro r hr
      simp only [nuExt, Finset.mem_filter, Finset.mem_Icc] at hr
      rw [lW_hook hr.1.1.1 hr.1.1.2]
      refine M_congr rfl ?_
      show (k : ℤ) - r + 1 = ((k - r + 1 : ℕ) : ℤ)
      omega

/-- For `n ≥ 3`, `|V_0| ≥ 1` and `|V_0| + n ≤ k + 3`, the lower-hook weights of the observers
`b_i`, `1 ≤ i ≤ n - 3`, of `ν = (2, 1^k)` sum to `Σ_{i=1}^{n-3} v^{|V_0| + i}`. -/
theorem sum_obs (k : ℕ) (h3 : 3 ≤ n) (hv : 1 ≤ v0 μ lam hn) (hk : v0 μ lam hn + n ≤ k + 3) :
    ∑ i ∈ Finset.Icc 1 (n - 3), ex (lW (hook21 k) (nuBRow μ lam hn k i, 0)) =
      ∑ j ∈ Finset.Ico (v0 μ lam hn + 1) (v0 μ lam hn + n - 2), M 0 (j : ℤ) := by
  refine Finset.sum_nbij' (fun i => v0 μ lam hn + i) (fun j => j - v0 μ lam hn) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
    omega
  · intro i _
    show v0 μ lam hn + i - v0 μ lam hn = i
    omega
  · intro j hj
    rw [Finset.mem_Ico] at hj
    show v0 μ lam hn + (j - v0 μ lam hn) = j
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    have hb : nuBRow μ lam hn k i = k + 1 - v0 μ lam hn - i := rfl
    rw [lW_hook (r := nuBRow μ lam hn k i) (by omega) (by omega)]
    refine M_congr rfl ?_
    show (k : ℤ) - (nuBRow μ lam hn k i : ℕ) + 1 = ((v0 μ lam hn + i : ℕ) : ℤ)
    omega

end

end Table

open Table Link

open UnionCorr.Table

open Classical in
/- Proof (source). `zeta_symmetry_report.md`, "Proof of Theorem 5.1", Steps 2--4 (ll. 500--559).
Step 2 (ll. 500--510), copied:

**Step 2: a second form of (E).** Since (1−u)(1−v) conj(Q_μ) = uv (1 − conj(G)) with
G := (1−v) Σ_{r ≥ 0} v^r u^{μ_r}, and (1−v) Q_W = Σ_i u^{c_i} (v^{r_i} − v^{r_i + k_i}),

    uv Q_W − (1−u)(1−v) Q_W conj(Q_μ) = Σ_i (v^{r_i+k_i} − v^{r_i}) Σ_{r ≥ 0} u^{c_i+1−μ_r} v^{−r},
    u (1−v) Q_W conj(Q_W) = − Σ_{i,j} (v^{r_i+k_i} − v^{r_i}) Σ_{r ∈ V_j} u^{c_i+1−c_j} v^{−r}.

The first is a series in v⁻¹ whose part r ≥ ℓ sums to Σ_{r ∈ V_i} u^{c_i+1} v^{r+1−ℓ}. The second cancels the
strip rows of the first, because μ_r = c_j for r ∈ V_j. So

    (E2)  E_T = u + Σ_{j=1}^{s−2} v^j + ch(T_μ) − u Q_F conj(Q_L)
                + Σ_i [ (v^{r_i+k_i} − v^{r_i}) Σ_{r<ℓ, r not a strip row} u^{c_i+1−μ_r} v^{−r} + Σ_{r ∈ V_i} u^{c_i+1} v^{r+1−ℓ} ].

Step 3 (ll. 512--524) gives the weights of the boxes of the types (A)--(D), and Step 4
(ll. 526--559) compares $\Delta_H$ with $\Delta_E$ in five points; they are not copied here.

Where the Lean proof departs from Steps 3 and 4. It uses the same form (E2) (`formulaE_eq`), with
finite sums only ($r<\ell$, $\ell=\lambda'_0$). The comparison is organized by one identity in
place of the points 3--5 of Step 4. In TeX: for a box $b=(r,c)$ of $\mu$ let $s_\mu(b)$,
$s_\lambda(b)$ be the weights of the table for $b$ as a box of $\mu$ and of $\lambda$, with the
core boxes not removed. Then
\[ s_\mu(b)+s_\lambda(b)-e^{U_b}-e^{-L_b}=
\begin{cases}
[c\in S]\,(v^{\lambda'_c}-v^{\mu'_c})\,u^{c+1-\mu_r}v^{-r}, & r \text{ not a strip row},\\
u^{\mu_r-c}v^{r+1}\,(u\,v^{-\lambda'_c}-v^{-\mu'_c}), & r \text{ a strip row},
\end{cases}\]
($S$ the set of the strip columns; `st_not_stripRow`, `st_stripRow`), which covers the types
(A)--(D) at once. For every column $C$ (`G_eq`, by induction on $C$, with
$v^{-\lambda'_{C+1}}-v^{-\mu'_C}=(1-v^{-1})\sum_{\lambda'_{C+1}\le r<\mu'_C}v^{-r}$ and these
rows being the rows that are not strip rows with $\mu_r=C+1$):
\[ \sum_{c<C}u^{C-c}\,(u\,v^{-\lambda'_c}-v^{-\mu'_c})
 = u^{C+1}v^{-\ell}-u\,v^{-\lambda'_C}
 +(1-v^{-1})\sum_{r<\ell,\ r\text{ not a strip row},\ \mu_r\le C}u^{C+1-\mu_r}v^{-r}. \]
Summing over the rows of $V_i$ ($C=c_i$) with $(1-v^{-1})\sum_{r\in V_i}v^{r+1}=
v^{\lambda'_{c_i}}-v^{\mu'_{c_i}}$ gives (`sum_st_mu_eq`)
\[ \sum_{b\in\mu}(s_\mu(b)+s_\lambda(b))=\operatorname{ch}(T_\mu)
 +\sum_{c\in S}u^c(v^{\lambda'_c}-v^{\mu'_c})\sum_{r\text{ not a strip row}}u^{1-\mu_r}v^{-r}
 +u\,v^{1-\ell}Q_W-\sum_{c\in S}\sum_{r\in V_c}u\,v^{r+1-\lambda'_c}. \]
The core boxes have the weights of the terms of $u\,Q_F\operatorname{conj}(Q_L)$ other than
$(0,0)$, and $c_{00}$ has $\varepsilon_1$ (`sum_coreMu`, `sum_coreLam`, point 2 of Step 4). The
boxes of the strip give $\sum_{c}\sum_{r\in V_c}u\,v^{r+1-\lambda'_c}$ and, on
$V_0\setminus\{c_{00}\}$, $v^{l'}-u\,v^{-l}$ (`sum_stLam_skew`). With the boxes of $\nu$ and the
observers (`sum_nu`, `sum_obs`) the remaining terms are sums of $v^j$ and of $u\,v^{-l}$ over
consecutive intervals. -/
/-- `ExtWeightsTable` (Theorem 5.1, Steps 2–4, of `zeta_symmetry_report.md`): for every L-shaped
triple, formula (E) (`formulaE`) is the sum of the characters `e^w` over the weights `w` of the
hooks of `F_T · O` (`extWeights`). -/
theorem extWeightsTable : ExtWeightsTable := by
  intro μ lam k n hn hL
  obtain ⟨hs, hsize, h3⟩ := hL
  rw [hn] at h3
  have h0 : 0 < n := by omega
  have hc0 := colLen_lt μ lam hn ⟨0, h0⟩
  have hv0 := v0_eq (μ := μ) (lam := lam) hn h0
  have hge := size_ge hn hs h0
  have hv : 1 ≤ v0 μ lam hn := by omega
  have hk : v0 μ lam hn + n ≤ k + 3 := by omega
  -- the sum of the weights
  have hpair : ((({wt2 1 0, wt2 0 1} : Multiset (TBasis →₀ ℤ))).map ex).sum = M 1 0 + M 0 1 := by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
      Multiset.sum_singleton]
    rfl
  have hsum : ((extWeights μ lam hn k).map ex).sum =
      ∑ b ∈ μ.cells \ coreMu μ lam hn, stMu μ lam b +
      ∑ b ∈ lam.cells \ coreLam μ lam hn, stLam μ lam hn b +
      ∑ r ∈ nuExt μ lam hn k, (if k - r < v0 μ lam hn - 1 then ex (uW (hook21 k) (r, 0))
        else ex (lW (hook21 k) (r, 0))) +
      (M 1 0 + M 0 1) +
      ∑ i ∈ Finset.Icc 1 (n - 3), ex (lW (hook21 k) (nuBRow μ lam hn k i, 0)) := by
    unfold extWeights
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, hpair,
      apply_ite ex]
    rfl
  -- the pieces
  have hA1 : ∑ b ∈ μ.cells \ coreMu μ lam hn, stMu μ lam b = ∑ b ∈ μ.cells, stMu μ lam b -
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), Tw μ lam hn p.1 p.2 := by
    rw [Finset.sum_sdiff_eq_sub (coreMu_subset hn hs), sum_coreMu hn hs]
  have hA2 : ∑ b ∈ lam.cells \ coreLam μ lam hn, stLam μ lam hn b =
      ∑ b ∈ μ.cells, stLam μ lam hn b + ∑ b ∈ lam.cells \ μ.cells, stLam μ lam hn b -
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 ≤ p.1 ∧ (p.1 : ℕ) ≠ 0),
        Tw μ lam hn p.1 p.2 + M 1 0) := by
    rw [Finset.sum_sdiff_eq_sub (coreLam_subset hn hs h0), sum_coreLam hn hs h0,
      ← Finset.sum_sdiff (YoungDiagram.cells_subset_iff.2 hs.1)]
    abel
  have hA3 := sum_st_mu_eq hn hs
  rw [Finset.sum_add_distrib] at hA3
  have hA4 := sum_stLam_skew hn hs h0
  rw [Finset.sum_sub_distrib, (sum_V0 hc0 hv0).1, (sum_V0 hc0 hv0).2] at hA4
  have hA5 := sum_nu hn k h3 hv hk
  have hA6 := sum_obs hn k h3 hv hk
  have hA7 := qF_qL (μ := μ) (lam := lam) hn
  rw [sum_Tw_split h0 (Tw μ lam hn)] at hA7
  have hT00 : Tw μ lam hn ⟨0, h0⟩ ⟨0, h0⟩ = M 1 (-((v0 μ lam hn - 1 : ℕ) : ℤ)) := by
    rw [Tw]
    refine M_congr (by ring) ?_
    unfold firstRow lastRow
    omega
  rw [hT00] at hA7
  -- sums over consecutive intervals
  have hu : ∑ l ∈ Finset.Ico 0 (v0 μ lam hn - 1), M 1 (-(l : ℤ)) +
      M 1 (-((v0 μ lam hn - 1 : ℕ) : ℤ)) =
      ∑ l ∈ Finset.Ico 1 (v0 μ lam hn), M 1 (-(l : ℤ)) + M 1 0 := by
    have e1 := Finset.sum_Ico_succ_top (Nat.zero_le (v0 μ lam hn - 1))
      (fun l : ℕ => M 1 (-(l : ℤ)))
    rw [Nat.sub_add_cancel hv] at e1
    have e2 := Finset.sum_eq_sum_Ico_succ_bot (show 0 < v0 μ lam hn from hv)
      (fun l : ℕ => M 1 (-(l : ℤ)))
    rw [← e1, e2, add_comm]
    exact congrArg₂ (· + ·) rfl (M_congr rfl (by simp))
  have hvid : ∑ j ∈ Finset.Ico 2 (v0 μ lam hn + 1), M 0 (j : ℤ) + M 0 1 +
      ∑ j ∈ Finset.Ico (v0 μ lam hn + n - 2) (k + 1), M 0 (j : ℤ) +
      ∑ j ∈ Finset.Ico (v0 μ lam hn + 1) (v0 μ lam hn + n - 2), M 0 (j : ℤ) =
      ∑ j ∈ Finset.Icc 1 k, M 0 1 ^ j := by
    have e0 : ∑ j ∈ Finset.Icc 1 k, M 0 1 ^ j = ∑ j ∈ Finset.Ico 1 (k + 1), M 0 (j : ℤ) := by
      refine Finset.sum_congr ?_ fun j _ => M_pow j
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have e1 := Finset.sum_eq_sum_Ico_succ_bot (show 1 < k + 1 by omega)
      (fun j : ℕ => M 0 (j : ℤ))
    have e2 := Finset.sum_Ico_consecutive (fun j : ℕ => M 0 (j : ℤ))
      (show 2 ≤ v0 μ lam hn + 1 by omega) (show v0 μ lam hn + 1 ≤ k + 1 by omega)
    have e3 := Finset.sum_Ico_consecutive (fun j : ℕ => M 0 (j : ℤ))
      (show v0 μ lam hn + 1 ≤ v0 μ lam hn + n - 2 by omega)
      (show v0 μ lam hn + n - 2 ≤ k + 1 by omega)
    have e4 : M 0 ((1 : ℕ) : ℤ) = M 0 1 := M_congr rfl (by simp)
    rw [e0, e1, ← e2, ← e3, e4]
    abel
  rw [formulaE_eq hn hs k, hsum]
  linear_combination -hA1 - hA2 - hA3 - hA4 - hA5 - hA6 - hA7 - hvid - hu

end Zeta

end UnionCorr
