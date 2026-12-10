import StanleyConj.SchurFacts
import StanleyConj.JackPieri

/-!
# The Pieri rule for `e_r` (Macdonald I (5.17))

Over `ℚ`, `s_μ e_r = Σ_λ s_λ`, the sum over the partitions `λ ⊇ μ` such that `λ/μ` is a vertical
`r`-strip (`SymFun.vStrips μ r`), and `s_{(1^r)} = e_r` (Macdonald I (3.9)). Here `s_λ` is the
Jacobi–Trudi determinant `SymFun.schur λ` and `e_r` is `SymFun.eFun r` (`Injectivity.lean`). The
rule is used for the Schur functions of the KTT files (`GenKTT.lean`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995).

Proof (Macdonald I §5, Remark 1 after (5.17), pp. 73–74). Work in `N = n + 1 ≥ |μ| + r`
variables, with the alternants `a_α = det(x_i^{α_j})` and `δ = (N - 1, …, 1, 0)` of
`SchurFacts.lean`. Expanding `a_α` over permutations and `e_r` over the `r`-element sets of
variables gives
`e_r a_α = Σ_{|S| = r} a_{α + ε_S}` (`esymm_mul_alt`), with `ε_S` the indicator vector of `S`.
For `α = μ + δ`, the term of `S` is `0` unless `μ + ε_S` is a partition, because otherwise two
consecutive columns of the determinant are equal (`alt_eq_zero_of_not_antitone`). The `S` with
`μ + ε_S` a partition are the vertical `r`-strips `λ/μ` with `ℓ(λ) ≤ N` (`sum_vStrips_eq'`, the
statement `PairForm.sum_vStrips_eq` with values in any additive monoid). By the bialternant
formula `a_{λ+δ} = s_λ(x) a_δ` (`macdonald1995_i_eq_3_1_bialternant`),
`s_μ(x) e_r(x) a_δ = Σ_λ s_λ(x) a_δ`. Cancel `a_δ ≠ 0`; both sides are homogeneous of degree
`|μ| + r ≤ N`, so `toPoly N` is injective on them (`toPoly_injective_of_homogeneous`).
-/

open MvPolynomial Finset SymFun

noncomputable section

namespace SchurFacts

variable {N : ℕ}

/-- `Π_{j ∈ S} f_j = Π_j f_j^{ε_S(j)}`. -/
theorem prod_eq_prod_pow_indNat {R : Type*} [CommMonoid R] (S : Finset (Fin N)) (f : Fin N → R) :
    ∏ j ∈ S, f j = ∏ j, f j ^ PairForm.indNat S j := by
  classical
  have h1 : ∏ j ∈ S, f j = ∏ j, (if j ∈ S then f j else 1) := by
    rw [prod_ite_mem, univ_inter]
  rw [h1]
  refine prod_congr rfl fun j _ => ?_
  unfold PairForm.indNat
  split_ifs <;> simp

/-- `e_r(x) a_α = Σ_{|S| = r} a_{α + ε_S}`. -/
theorem esymm_mul_alt (r : ℕ) (α : Fin N → ℕ) :
    esymm (Fin N) ℚ r * alt N α =
      ∑ S ∈ (univ : Finset (Fin N)).powersetCard r, alt N (fun j => α j + PairForm.indNat S j) := by
  classical
  simp only [alt, Matrix.det_apply, Matrix.of_apply]
  rw [mul_sum, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, ← smul_sum]
  congr 1
  rw [esymm, sum_mul]
  have hre : ∑ t ∈ (univ : Finset (Fin N)).powersetCard r,
      (∏ i ∈ t, (X i : MvPolynomial (Fin N) ℚ)) * ∏ j, X (σ j) ^ α j =
      ∑ S ∈ (univ : Finset (Fin N)).powersetCard r,
        (∏ j ∈ S, (X (σ j) : MvPolynomial (Fin N) ℚ)) * ∏ j, X (σ j) ^ α j := by
    refine (sum_nbij' (fun S => S.map σ.toEmbedding) (fun t => t.map σ.symm.toEmbedding)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro S hS
      rw [mem_powersetCard] at hS ⊢
      exact ⟨subset_univ _, by rw [card_map, hS.2]⟩
    · intro t ht
      rw [mem_powersetCard] at ht ⊢
      exact ⟨subset_univ _, by rw [card_map, ht.2]⟩
    · intro S _
      ext j
      simp
    · intro t _
      ext j
      simp
    · intro S _
      rw [prod_map]
      rfl
  rw [hre]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_eq_prod_pow_indNat S, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_add, add_comm]

/-- For `α = μ + δ`, the term of `S` vanishes unless `μ + ε_S` is a partition: two adjacent
columns of the determinant are equal. -/
theorem alt_eq_zero_of_not_antitone {n : ℕ} (μ : YoungDiagram) (S : Finset (Fin (n + 1)))
    (h : ¬ Antitone fun i : Fin (n + 1) => μ.rowLen i + PairForm.indNat S i) :
    alt (n + 1) (fun j => (μ.rowLen j + (n + 1 - 1 - j)) + PairForm.indNat S j) = 0 := by
  rw [Fin.antitone_iff_succ_le] at h
  push_neg at h
  obtain ⟨i, hi⟩ := h
  have hμ := μ.rowLen_anti (i.castSucc : ℕ) (i.succ : ℕ) (by simp)
  have hs1 : PairForm.indNat S i.castSucc ≤ 1 := by
    unfold PairForm.indNat
    split_ifs <;> omega
  have hs2 : PairForm.indNat S i.succ ≤ 1 := by
    unfold PairForm.indNat
    split_ifs <;> omega
  have hlt := i.isLt
  simp only [Fin.coe_castSucc, Fin.val_succ] at hi hμ
  unfold alt
  apply Matrix.det_zero_of_column_eq (Fin.castSucc_lt_succ (i := i)).ne
  intro k
  simp only [Matrix.of_apply, Fin.coe_castSucc, Fin.val_succ]
  congr 1
  omega

/-- `PairForm.sum_vStrips_eq` with values in any additive commutative monoid: the vertical
`k`-strips `λ/μ` with `ℓ(λ) ≤ n` are the `μ + ε_S` with `|S| = k` that are partitions. The proof
is the proof of `PairForm.sum_vStrips_eq`. -/
theorem sum_vStrips_eq' {n : ℕ} {M : Type*} [AddCommMonoid M] (μ : YoungDiagram)
    (hμ : μ.length ≤ n) (k : ℕ) (f : YoungDiagram → M) :
    ∑ lam ∈ (vStrips μ k).filter (fun lam => lam.length ≤ n), f lam =
      ∑ S ∈ (Finset.univ.powersetCard k).filter
        (fun S : Finset (Fin n) => Antitone fun i : Fin n => μ.rowLen i + PairForm.indNat S i),
        f (PairForm.addStrip μ S) := by
  classical
  open PairForm in
  have hmemV : ∀ lam, lam ∈ vStrips μ k ↔
      lam.size = μ.size + k ∧ μ ≤ lam ∧ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1 := by
    intro lam
    unfold vStrips
    rw [Finset.mem_filter]
    exact and_congr (Set.Finite.mem_toFinset _) Iff.rfl
  have hrow : ∀ lam, μ ≤ lam → (∀ i, lam.rowLen i ≤ μ.rowLen i + 1) → ∀ i : Fin n,
      lam.rowLen i = μ.rowLen i +
        PairForm.indNat (Finset.univ.filter fun i : Fin n => lam.rowLen i = μ.rowLen i + 1) i := by
    intro lam h1 h2 i
    have a1 := PairForm.rowLen_le_of_le' h1 i
    have a2 := h2 i
    unfold PairForm.indNat
    by_cases h : lam.rowLen i = μ.rowLen i + 1
    · simp [h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h, if_false]
      omega
  refine Finset.sum_nbij' (fun lam => Finset.univ.filter fun i : Fin n =>
    lam.rowLen i = μ.rowLen i + 1) (PairForm.addStrip μ) ?_ ?_ ?_ ?_ ?_
  · intro lam hlam
    beta_reduce; rw [Finset.mem_filter] at hlam
    obtain ⟨hV', hl⟩ := hlam
    obtain ⟨hs, h1, h2⟩ := (hmemV lam).1 hV'
    have hr := hrow lam h1 h2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · have e1 := PairForm.size_eq_sum_fin hl
      have e2 := PairForm.size_eq_sum_fin (n := n) hμ
      rw [Finset.sum_congr rfl fun i _ => hr i, Finset.sum_add_distrib, ← e2,
        ← PairForm.card_eq_sum_indNat] at e1
      omega
    · intro a b hab
      beta_reduce
      rw [← hr a, ← hr b]
      exact lam.rowLen_anti a b hab
  · intro S hS
    beta_reduce; rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨_, hcard⟩, hanti⟩ := hS
    rw [Finset.mem_filter]
    refine ⟨(hmemV _).2 ⟨?_, ?_, ?_⟩, PairForm.length_addStrip_le μ S⟩
    · rw [PairForm.size_eq_sum_fin (PairForm.length_addStrip_le μ S), Finset.sum_congr rfl
        fun i _ => PairForm.rowLen_addStrip hanti i, Finset.sum_add_distrib,
        ← PairForm.size_eq_sum_fin hμ, ← PairForm.card_eq_sum_indNat, hcard]
    · intro x hx
      obtain ⟨i, j⟩ := x
      have hj : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hx
      have hi : i < n := by
        have : (i, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) hx
        have := YoungDiagram.mem_iff_lt_colLen.1 this
        unfold YoungDiagram.length at hμ
        omega
      show (i, j) ∈ PairForm.addStrip μ S
      rw [YoungDiagram.mem_iff_lt_rowLen]
      have := PairForm.rowLen_addStrip hanti ⟨i, hi⟩
      simp only at this
      omega
    · intro i
      by_cases hi : i < n
      · have := PairForm.rowLen_addStrip hanti ⟨i, hi⟩
        simp only at this
        unfold PairForm.indNat at this
        split_ifs at this <;> omega
      · rw [YoungDiagram.rowLen_eq_zero_of_length_le
          ((PairForm.length_addStrip_le μ S).trans (by omega))]
        omega
  · intro lam hlam
    beta_reduce; rw [Finset.mem_filter] at hlam
    obtain ⟨hV', hl⟩ := hlam
    obtain ⟨_, h1, h2⟩ := (hmemV lam).1 hV'
    have hr := hrow lam h1 h2
    have hanti : Antitone (fun i : Fin n => μ.rowLen i + PairForm.indNat
        (Finset.univ.filter fun i : Fin n => lam.rowLen i = μ.rowLen i + 1) i) := by
      intro a b hab
      beta_reduce
      rw [← hr a, ← hr b]
      exact lam.rowLen_anti a b hab
    refine PairForm.eq_of_rowLen_fin_eq (PairForm.length_addStrip_le μ _) hl fun i => ?_
    rw [PairForm.rowLen_addStrip hanti, ← hr i]
  · intro S hS
    beta_reduce; rw [Finset.mem_filter] at hS
    obtain ⟨_, hanti⟩ := hS
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [PairForm.rowLen_addStrip hanti]
    unfold PairForm.indNat
    split_ifs with h <;> simp [h]
  · intro lam hlam
    beta_reduce; rw [Finset.mem_filter] at hlam
    obtain ⟨hV', hl⟩ := hlam
    obtain ⟨_, h1, h2⟩ := (hmemV lam).1 hV'
    have hr := hrow lam h1 h2
    have hanti : Antitone (fun i : Fin n => μ.rowLen i + PairForm.indNat
        (Finset.univ.filter fun i : Fin n => lam.rowLen i = μ.rowLen i + 1) i) := by
      intro a b hab
      beta_reduce
      rw [← hr a, ← hr b]
      exact lam.rowLen_anti a b hab
    congr 1
    exact (PairForm.eq_of_rowLen_fin_eq (PairForm.length_addStrip_le μ _) hl fun i => by
      rw [PairForm.rowLen_addStrip hanti, ← hr i]).symm

/-- `λ` lies in `vStrips μ r` if and only if `|λ| = |μ| + r`, `μ ⊆ λ`, and every row of `λ` is
at most one box longer than the same row of `μ`, that is, `λ/μ` is a vertical `r`-strip. -/
theorem mem_vStrips_iff (μ lam : YoungDiagram) (r : ℕ) : lam ∈ vStrips μ r ↔
    lam.size = μ.size + r ∧ μ ≤ lam ∧ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1 := by
  classical
  unfold vStrips
  rw [Finset.mem_filter]
  exact and_congr (Set.Finite.mem_toFinset _) Iff.rfl

/-- The Pieri rule in `n + 1 ≥ |μ| + r` variables, multiplied by `a_δ`. -/
theorem pieri_toPoly_mul_alt (μ : YoungDiagram) (r n : ℕ) (hN : μ.size + r ≤ n + 1) :
    toPoly (n + 1) (schur μ * eFun r : SymFun ℚ) * alt (n + 1) (fun j => n + 1 - 1 - j) =
      toPoly (n + 1) (∑ lam ∈ vStrips μ r, (schur lam : SymFun ℚ)) *
        alt (n + 1) (fun j => n + 1 - 1 - j) := by
  classical
  have hμ : μ.length ≤ n + 1 := (YoungDiagram.length_le_size μ).trans (by omega)
  have hfilt : (vStrips μ r).filter (fun lam => lam.length ≤ n + 1) = vStrips μ r := by
    refine Finset.filter_true_of_mem fun lam hlam => ?_
    have := ((mem_vStrips_iff μ lam r).1 hlam).1
    exact (YoungDiagram.length_le_size lam).trans (by omega)
  rw [map_mul, toPoly_eFun, mul_comm (toPoly (n + 1) (schur μ)), mul_assoc, ← macdonald1995_i_eq_3_1_bialternant μ hμ,
    esymm_mul_alt, ← sum_filter_add_sum_filter_not _
      (fun S : Finset (Fin (n + 1)) => Antitone fun i : Fin (n + 1) =>
        μ.rowLen i + PairForm.indNat S i),
    sum_eq_zero (s := filter (fun S : Finset (Fin (n + 1)) => ¬ Antitone fun i : Fin (n + 1) =>
        μ.rowLen i + PairForm.indNat S i) _) (fun S hS => alt_eq_zero_of_not_antitone μ S
        (mem_filter.1 hS).2), add_zero, map_sum, sum_mul, ← hfilt,
    sum_vStrips_eq' μ hμ r (fun lam => toPoly (n + 1) (schur lam : SymFun ℚ) *
      alt (n + 1) (fun j => n + 1 - 1 - j))]
  refine sum_congr rfl fun S hS => ?_
  have hanti := (mem_filter.1 hS).2
  rw [← macdonald1995_i_eq_3_1_bialternant _ (PairForm.length_addStrip_le μ S)]
  congr 1
  funext j
  rw [PairForm.rowLen_addStrip hanti]
  ring

/-- **The Pieri rule** (Macdonald I (5.17)): `s_μ e_r = Σ_λ s_λ` over the partitions `λ` such
that `λ/μ` is a vertical `r`-strip. The printed statement. Proved by Macdonald's direct proof with
alternants (I §5, Remark 1), from `pieri_toPoly_mul_alt` by cancelling `a_δ`. -/
theorem macdonald1995_i_eq_5_17_schur_pieri_e (μ : YoungDiagram) (r : ℕ) :
    (schur μ * eFun r : SymFun ℚ) = ∑ lam ∈ vStrips μ r, schur lam := by
  have hdeg : μ.size + r ≤ μ.size + r + 1 := Nat.le_succ _
  have h := pieri_toPoly_mul_alt μ r (μ.size + r) hdeg
  have hne : alt (μ.size + r + 1) (fun j => μ.size + r + 1 - 1 - j) ≠ 0 := by
    intro h0
    have h1 := coeff_alt_self (N := μ.size + r + 1) (α := fun j => μ.size + r + 1 - 1 - j)
      (fun a b hab => Fin.ext (by simp only at hab; have := a.isLt; have := b.isLt; omega))
    rw [h0, coeff_zero] at h1
    exact zero_ne_one h1
  have h2 := mul_right_cancel₀ hne h
  refine toPoly_injective_of_homogeneous hdeg ?_ ?_ h2
  · exact (isHomogeneous_schur μ).mul (isHomogeneous_eFun r)
  · refine IsWeightedHomogeneous.sum _ _ _ fun lam hlam => ?_
    have := ((mem_vStrips_iff μ lam r).1 hlam).1
    rw [← this]
    exact isHomogeneous_schur lam

theorem vStrips_bot (r : ℕ) : vStrips (⊥ : YoungDiagram) r = {YoungDiagram.rect 1 r} := by
  ext lam
  rw [mem_vStrips_iff, Finset.mem_singleton]
  simp only [rowLen_bot, zero_add]
  have hsize : ∀ m, (YoungDiagram.rect 1 m).size = m := fun m => by
    rw [PairForm.size_rect, one_mul]
  have hbot : (⊥ : YoungDiagram).size = 0 := by
    rw [YoungDiagram.size_eq_sum_rowLen ⊥, length_bot, Finset.sum_range_zero]
  constructor
  · rintro ⟨hs, _, hle⟩
    rw [eq_rect_one_of_rowLen_zero_le_one (hle 0)] at hs ⊢
    rw [hsize, hbot, zero_add] at hs
    rw [hs]
  · rintro rfl
    refine ⟨by rw [hsize, hbot, zero_add], bot_le, fun i => ?_⟩
    rw [YoungDiagram.rowLen_rect]
    split_ifs <;> omega

/-- The Schur function of the column `(1^r)` is `e_r` (Macdonald I (3.9), second formula, p. 42).
The printed statement. Proved as the case `μ = ∅` of
`macdonald1995_i_eq_5_17_schur_pieri_e`. -/
theorem macdonald1995_i_eq_3_9_schur_column_eq_e (r : ℕ) :
    (schur (YoungDiagram.rect 1 r) : SymFun ℚ) = eFun r := by
  have h := macdonald1995_i_eq_5_17_schur_pieri_e ⊥ r
  rw [schur_bot, one_mul, vStrips_bot, sum_singleton] at h
  exact h.symm

/-- **The Pieri rule for a column** (Macdonald I (5.17) with I (3.9)): `s_μ s_{(1^r)} = Σ_λ s_λ`
over the partitions `λ` such that `λ/μ` is a vertical `r`-strip. This is (5.17) with `e_r`
replaced by `s_{(1^r)}`, by `macdonald1995_i_eq_3_9_schur_column_eq_e`. -/
theorem macdonald1995_i_eq_5_17_schur_pieri_column (μ : YoungDiagram) (r : ℕ) :
    (schur μ * schur (YoungDiagram.rect 1 r) : SymFun ℚ) =
      ∑ lam ∈ vStrips μ r, schur lam := by
  rw [macdonald1995_i_eq_3_9_schur_column_eq_e, macdonald1995_i_eq_5_17_schur_pieri_e]

end SchurFacts
