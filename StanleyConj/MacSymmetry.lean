import StanleyConj.MacEigenAll
import StanleyConj.MacNondeg

/-!
# Macdonald VI (6.6) and (6.7): the symmetry and the Pieri formula for `e_r`

This file proves Macdonald's symmetry of the values of `P_λ` at the points `u_μ` and the Pieri
formula for the product of `P_σ` with `e_r` in `n` variables. They are used in `MacVPieri.lean` for
the vertical Pieri formula. Notation: `u_μ(f) = f(q^{μ_1} t^{n-1}, …, q^{μ_n})` (`MacPieri.uPt`),
`U μ λ = u_μ(P_λ)` and `Nv λ = u_0(P_λ)`.
* `MacPieri.macdonald1995_vi_eq_6_6_symmetry`: `u_0(P_μ) ≠ 0` and
  `u_λ(P_μ) u_0(P_λ) = u_μ(P_λ) u_0(P_μ)` (VI (6.6)).
* `MacPieri.macdonald1995_vi_eq_6_7_pieri_formula_e`:
  `e_r P_σ = Σ_ν (u_0(P_σ) B_{ν/σ} / u_0(P_ν)) P_ν` (VI (6.7)), the sum over the `ν = σ + ε_I`,
  `|I| = r`, that are partitions, with
  `B_{ν/σ} = A_I(u_σ)` (VI (6.4)).
The proof is the simultaneous induction of the book, pp. 332–334 (`MacPieri.step`).

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.3),
(6.4), (6.5), (6.6), (6.7), (6.8), pp. 331–334.
-/

open Finset MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacPieri

open PairForm (rowVec indNat indInt addStrip)

variable {n : ℕ}

/-- `μ + ε_I` is a partition. -/
def Anti (μ : YoungDiagram) (I : Finset (Fin n)) : Prop :=
  Antitone fun i : Fin n => μ.rowLen i + indNat I i

/-- The sets `I` with `|I| = r` such that `μ + ε_I` is a partition. -/
def strips (n r : ℕ) (μ : YoungDiagram) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard r).filter
    (fun S : Finset (Fin n) => Antitone fun i : Fin n => μ.rowLen i + indNat S i)

/-- `I ∈ strips n r μ` if and only if `|I| = r` and `μ + ε_I` is a partition. -/
theorem mem_strips {r : ℕ} {μ : YoungDiagram} {I : Finset (Fin n)} :
    I ∈ strips n r μ ↔ I.card = r ∧ Anti μ I := by
  simp [strips, Anti, mem_powersetCard]

theorem rowVec_addStrip {μ : YoungDiagram} {I : Finset (Fin n)} (h : Anti μ I) :
    rowVec n (addStrip μ I) = rowVec n μ + indInt I := by
  funext i
  simp only [rowVec, Pi.add_apply, PairForm.rowLen_addStrip h i, indNat, indInt]
  split_ifs <;> simp

/-- If `ℓ(μ) ≤ n` and `μ + ε_I` is a partition, then `|μ + ε_I| = |μ| + |I|`. -/
theorem size_addStrip {μ : YoungDiagram} (hμ : μ.length ≤ n) {I : Finset (Fin n)}
    (h : Anti μ I) : (addStrip μ I).size = μ.size + I.card := by
  rw [PairForm.size_eq_sum_fin (PairForm.length_addStrip_le μ I),
    sum_congr rfl fun i _ => PairForm.rowLen_addStrip h i, sum_add_distrib,
    ← PairForm.size_eq_sum_fin hμ, ← PairForm.card_eq_sum_indNat]

/-- If `μ + ε_I` and `μ + ε_{I'}` are partitions and are equal, then `I = I'`. -/
theorem addStrip_inj {μ : YoungDiagram} {I I' : Finset (Fin n)} (h : Anti μ I) (h' : Anti μ I')
    (heq : addStrip μ I = addStrip μ I') : I = I' := by
  ext i
  have h1 := PairForm.rowLen_addStrip h i
  have h2 := PairForm.rowLen_addStrip h' i
  rw [heq, h2] at h1
  simp only [indNat] at h1
  by_cases hi : i ∈ I <;> by_cases hi' : i ∈ I' <;> simp [hi, hi'] at h1 ⊢

/-! ### VI (6.3) -/

/-- **Macdonald VI (6.3), p. 332, the direction "only if".** If `μ + ε_I` is not a partition
(`¬ Anti μ I`), then `A_I(u_μ) = Aco I (rowVec n μ) = 0`. The book states the equivalence
`u_μ(A_I) ≠ 0 ⟺ μ + ε_I` is a partition. The Lean statement is the implication from left to right,
contraposed. -/
theorem macdonald1995_vi_eq_6_3_eval_a_eq_zero_of_not_partition {μ : YoungDiagram} {I : Finset (Fin n)} (h : ¬ Anti μ I) :
    Aco I (rowVec n μ) = 0 := by
  have h1 : ∃ j k : Fin n, (k : ℕ) = j + 1 ∧
      μ.rowLen j + indNat I j < μ.rowLen k + indNat I k := by
    by_contra hno
    push_neg at hno
    exact h (PairForm.antitone_of_succ_le _ hno)
  obtain ⟨j, k, hjk, hlt⟩ := h1
  have hμ := μ.rowLen_anti j k (by omega)
  have hk : k ∈ I := by
    by_contra hk
    simp only [indNat, hk, if_false] at hlt
    split_ifs at hlt <;> omega
  have hj : j ∉ I := by
    intro hj
    simp only [indNat, hj, hk, if_true] at hlt
    omega
  have hrow : μ.rowLen j = μ.rowLen k := by
    simp only [indNat, hj, hk, if_true, if_false] at hlt
    omega
  rw [Aco_eq, Aprod, prod_eq_zero hk, mul_zero]
  refine prod_eq_zero (mem_compl.2 hj) ?_
  unfold cc
  have : macT * uPt (rowVec n μ) k - uPt (rowVec n μ) j = 0 := by
    unfold uPt rowVec
    rw [hrow, show n - 1 - (j : ℕ) = (n - 1 - (k : ℕ)) + 1 by have := k.2; omega, pow_succ]
    ring
  rw [this, zero_div]

/-- **Macdonald VI (6.3), p. 332, the direction "if".** If `μ + ε_I` is a partition (`Anti μ I`),
then `A_I(u_μ) = Aco I (rowVec n μ) ≠ 0`. The book states the equivalence
`u_μ(A_I) ≠ 0 ⟺ μ + ε_I` is a partition. The Lean statement is the implication from right to left. -/
theorem macdonald1995_vi_eq_6_3_eval_a_ne_zero_of_partition {μ : YoungDiagram} {I : Finset (Fin n)} (h : Anti μ I) :
    Aco I (rowVec n μ) ≠ 0 := by
  rw [Aco_eq]
  refine mul_ne_zero (pow_ne_zero _ macT_ne_zero) (prod_ne_zero_iff.2 fun i hi =>
    prod_ne_zero_iff.2 fun j hj => ?_)
  have hj' := mem_compl.1 hj
  have hij : i ≠ j := fun h => hj' (h ▸ hi)
  refine div_ne_zero (sub_ne_zero.2 ?_) (sub_ne_zero.2 fun h => hij (uPt_injective _ h))
  have := uPt_mul_ne (rowVec n μ) i j 0 1 (by
    by_cases hji : (j : ℕ) + 1 = i
    · left
      have hle : j ≤ i := by rw [Fin.le_def]; omega
      have h1 := h hle
      simp only [indNat, hi, hj', if_true, if_false] at h1
      simp only [rowVec]
      omega
    · right
      omega)
  simpa using this

/-! ### The values `u_μ(P_λ)` and VI (6.5) -/

/-- `u_μ(P_λ)`. -/
def U (P : YoungDiagram → SymFun QQt) (n : ℕ) (μ lam : YoungDiagram) : QQt :=
  eval (uPt (rowVec n μ)) (toPoly n (P lam))

/-- `u_0(P_λ) = P_λ(t^{n-1}, …, t, 1)`. -/
def Nv (P : YoungDiagram → SymFun QQt) (n : ℕ) (lam : YoungDiagram) : QQt := U P n ⊥ lam

theorem eigR_eq_eval (r : ℕ) (lam : YoungDiagram) :
    eigR n r lam = eval (uPt (rowVec n lam)) (esymm (Fin n) QQt r) := by
  simp only [eigR, esymm, map_sum, map_prod, eval_X, uPt, rowVec, zpow_natCast]

variable {P : YoungDiagram → SymFun QQt}

/-- **Macdonald VI (6.5), p. 332.** For a Macdonald family `P`, `ℓ(λ) ≤ n`, a partition `μ` and `r`,
`e_r(u_λ) · u_μ(P_λ) = Σ_I A_I(u_μ) · u_{μ+ε_I}(P_λ)`, the sum over the sets `I` in `strips n r μ`
(`|I| = r` and `μ + ε_I` a partition). Here `e_r(u_λ) = eigR n r lam`,
`u_μ(P_λ) = U P n μ lam` and `u_{μ+ε_I}(P_λ) = U P n (addStrip μ I) lam`. The book sums over the
`ν` with `ν - μ` a vertical `r`-strip, with `B_{ν/μ} = u_μ(A_I)`, and the Lean sum is over the
`I`. -/
theorem macdonald1995_vi_eq_6_5_eval_pieri_identity (hP : IsMacdonaldP macQ macT P) {lam : YoungDiagram} (hlam : lam.length ≤ n)
    (μ : YoungDiagram) (r : ℕ) :
    eigR n r lam * U P n μ lam =
      ∑ I ∈ strips n r μ, Aco I (rowVec n μ) * U P n (addStrip μ I) lam := by
  classical
  have h := congrArg (eval (uPt (rowVec n μ))) (macdonald1995_vi_eq_4_15_dr_eigenvalue hP hlam r)
  rw [eval_uPt_macD (toPoly_isSymmetric n _), smul_eq_C_mul, map_mul, eval_C] at h
  rw [U, ← h, strips, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  split_ifs with hI
  · rw [U, rowVec_addStrip hI]
  · rw [macdonald1995_vi_eq_6_3_eval_a_eq_zero_of_not_partition hI, zero_mul]

/-- For a Macdonald family `P`, the polynomial `P_∅(x_1, …, x_n)` is `1`. -/
theorem toPoly_P_bot (hP : IsMacdonaldP macQ macT P) : toPoly n (P ⊥) = 1 := by
  have hhom : (toPoly n (P ⊥)).IsHomogeneous 0 := isHomogeneous_toPoly n (hP.homogeneous ⊥)
  have h1 : coeff (0 : Fin n →₀ ℕ) (toPoly n (P ⊥)) = 1 := by
    have h := coeff_toPoly_P_self hP (n := n) (σ := ⊥)
      (by show (⊥ : YoungDiagram).colLen 0 ≤ n
          have : (⊥ : YoungDiagram).colLen 0 = 0 := by
            by_contra hne
            exact YoungDiagram.notMem_bot _ (mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
          omega)
    have h0 : expVec ⊥ n = 0 := by
      ext i
      simp only [expVec, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_zero,
        Pi.zero_apply]
      by_contra hne
      exact YoungDiagram.notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))
    rwa [h0] at h
  ext d
  by_cases hd : d = 0
  · rw [hd, h1, coeff_one, if_pos rfl]
  · rw [coeff_one, if_neg (Ne.symm hd)]
    apply hhom.coeff_eq_zero
    intro h0
    apply hd
    ext i
    have : d.degree = 0 := h0
    rw [Finsupp.degree_eq_zero_iff] at this
    rw [this]

theorem rowVec_bot : rowVec n ⊥ = 0 := by
  funext i
  simp only [rowVec, Pi.zero_apply, Nat.cast_eq_zero]
  by_contra hne
  exact YoungDiagram.notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))

/-! ### Dominance for strips -/

/-- The indicator vector of the first `r` indices `{i < r}` has entry `1` at `i < r` and `0`
otherwise. -/
theorem indNat_initSeg (r : ℕ) (i : Fin n) : indNat (initSeg n r) i = if (i : ℕ) < r then 1 else 0 := by
  simp [indNat, initSeg]

theorem isDom_indNat {I : Finset (Fin n)} {r : ℕ} (hI : I.card = r) (hr : r ≤ n) :
    IsDom (fun i => indNat I i) (fun i => indNat (initSeg n r) i) := by
  classical
  have hsum : ∀ J : Finset (Fin n), ∀ S : Finset (Fin n), ∑ i ∈ S, indNat J i = (S ∩ J).card := by
    intro J S
    simp only [indNat]
    rw [sum_boole, filter_mem_eq_inter]
    simp
  refine ⟨?_, fun S => ?_⟩
  · rw [hsum, hsum, univ_inter, univ_inter, hI, card_initSeg hr]
  · rw [hsum, hsum]
    have hSn : S.card ≤ n := (card_le_univ S).trans_eq (Fintype.card_fin n)
    have hinter : initSeg n S.card ∩ initSeg n r = initSeg n (min S.card r) := by
      ext i
      simp [initSeg]
    rw [hinter, card_initSeg (le_trans (min_le_left _ _) hSn)]
    exact le_min (card_le_card inter_subset_left) (hI ▸ card_le_card inter_subset_right)

/-- For every partition `σ` and every `r`, adding `1` to the rows `i < min(r, n)` of `σ` gives a
partition (`σ + (1^r)` when `r ≤ n`). -/
theorem anti_initSeg (σ : YoungDiagram) (r : ℕ) : Anti σ (initSeg n r) := by
  intro a b hab
  simp only [indNat_initSeg]
  have h1 := σ.rowLen_anti a b hab
  have h2 : (a : ℕ) ≤ b := hab
  split_ifs <;> omega

theorem isDom_expVec_self (σ : YoungDiagram) : IsDom (expVec σ n) (expVec σ n) := by
  have := isDom_comp_perm_self (expVec_antitone (n := n) σ) 1
  simpa using this

/-- `σ + ε_I ≤ σ + (1^r)` in dominance order. -/
theorem isDom_addStrip {σ : YoungDiagram} {r : ℕ} (hr : r ≤ n) {I : Finset (Fin n)}
    (hI : I ∈ strips n r σ) :
    IsDom (expVec (addStrip σ I) n) (expVec (addStrip σ (initSeg n r)) n) := by
  obtain ⟨hc, ha⟩ := mem_strips.1 hI
  have h := (isDom_expVec_self (n := n) σ).add (isDom_indNat hc hr)
  convert h using 1
  · funext i
    simp [expVec, PairForm.rowLen_addStrip ha i]
  · funext i
    simp [expVec, PairForm.rowLen_addStrip (anti_initSeg σ r) i]

/-- For `r ≤ n` and `I ∈ strips n r σ`, `σ + ε_I ≤ σ + (1^r)` in dominance order of partitions. -/
theorem addStrip_domLE {σ : YoungDiagram} {r : ℕ} (hr : r ≤ n) {I : Finset (Fin n)}
    (hI : I ∈ strips n r σ) : (addStrip σ I).DomLE (addStrip σ (initSeg n r)) :=
  domLE_of_isDom (PairForm.length_addStrip_le σ _) (PairForm.length_addStrip_le σ _)
    (isDom_addStrip hr hI)

theorem isDom_of_domLE {τ σ : YoungDiagram} (hτ : τ.length ≤ n) (hσ : σ.length ≤ n)
    (h : τ.DomLE σ) : IsDom (expVec τ n) (expVec σ n) := by
  refine isDom_of_antitone (expVec_antitone τ) ?_ fun k hk => ?_
  · have h1 := PairForm.size_eq_sum_fin hτ
    have h2 := PairForm.size_eq_sum_fin hσ
    simp only [expVec_apply']
    rw [← h1, ← h2, h.1]
  · simp only [expVec_apply']
    rw [sum_initSeg hk (fun i => τ.rowLen i), sum_initSeg hk (fun i => σ.rowLen i)]
    exact h.2 k

/-- Every monomial `x^b` of `P_σ(x_1, …, x_n)` has `IsDom b σ`. -/
theorem isDom_of_coeff_toPoly_P (hP : IsMacdonaldP macQ macT P) {σ : YoungDiagram}
    (hσ : σ.length ≤ n) {b : Fin n →₀ ℕ} (hb : coeff b (toPoly n (P σ)) ≠ 0) :
    IsDom b (expVec σ n) := by
  obtain ⟨τ, s, hτ, rfl⟩ := exists_sort b
  rw [coeff_mapDomain_of_isSymmetric (toPoly_isSymmetric n _)] at hb
  have hdom := isDom_of_domLE hτ hσ (domLE_of_coeff_toPoly_P_ne_zero hP hτ hb)
  have := hdom.comp_perm s.symm
  convert this using 1
  funext i
  simp [Finsupp.mapDomain_equiv_apply]

/-- Every monomial `x^a` of `e_r(x_1, …, x_n)` has `IsDom a (1^r)`. -/
theorem isDom_of_coeff_esymm {r : ℕ} (hr : r ≤ n) {a : Fin n →₀ ℕ}
    (ha : coeff a (esymm (Fin n) QQt r) ≠ 0) :
    IsDom a (fun i => indNat (initSeg n r) i) := by
  obtain ⟨t, ht, rfl⟩ := coeff_esymm_ne_zero ha
  convert isDom_indNat ht hr using 1
  funext i
  rw [sum_single_apply]
  rfl

theorem expVec_addStrip_initSeg (σ : YoungDiagram) (r : ℕ) (i : Fin n) :
    expVec (addStrip σ (initSeg n r)) n i = expVec σ n i + indNat (initSeg n r) i := by
  simp [expVec, PairForm.rowLen_addStrip (anti_initSeg σ r) i]

/-- The monomials of `e_r P_σ` are dominated by `σ + (1^r)`. -/
theorem domLE_of_coeff_esymm_mul (hP : IsMacdonaldP macQ macT P) {σ : YoungDiagram}
    (hσ : σ.length ≤ n) {r : ℕ} (hr : r ≤ n) {ρ : YoungDiagram} (hρ : ρ.length ≤ n)
    (h : coeff (expVec ρ n) (esymm (Fin n) QQt r * toPoly n (P σ)) ≠ 0) :
    ρ.DomLE (addStrip σ (initSeg n r)) := by
  classical
  rw [coeff_mul] at h
  obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have ha := isDom_of_coeff_esymm hr (left_ne_zero_of_mul hne)
  have hb := isDom_of_coeff_toPoly_P hP hσ (right_ne_zero_of_mul hne)
  refine domLE_of_isDom (PairForm.length_addStrip_le σ _) hρ ?_
  have h1 := hb.add ha
  convert h1 using 1
  · funext i
    have := DFunLike.congr_fun hab i
    simp only [Finsupp.add_apply] at this
    simp only [Pi.add_apply]
    omega
  · funext i
    simp only [Pi.add_apply]
    exact expVec_addStrip_initSeg σ r i

/-- The coefficient of `x^{σ + (1^r)}` in `e_r P_σ` is `1`. -/
theorem coeff_esymm_mul_self (hP : IsMacdonaldP macQ macT P) {σ : YoungDiagram}
    (hσ : σ.length ≤ n) {r : ℕ} (hr : r ≤ n) :
    coeff (expVec (addStrip σ (initSeg n r)) n) (esymm (Fin n) QQt r * toPoly n (P σ)) = 1 := by
  classical
  have hmem : (indicVec n r, expVec σ n) ∈
      Finset.HasAntidiagonal.antidiagonal (expVec (addStrip σ (initSeg n r)) n) := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    rw [Finsupp.add_apply, expVec_addStrip_initSeg, indicVec, sum_single_apply, add_comm]
    rfl
  rw [coeff_mul, sum_eq_single_of_mem _ hmem]
  · rw [coeff_esymm_indicVec hr, coeff_toPoly_P_self hP hσ, mul_one]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra hprod
    have ha := isDom_of_coeff_esymm hr (left_ne_zero_of_mul hprod)
    have hb := isDom_of_coeff_toPoly_P hP hσ (right_ne_zero_of_mul hprod)
    have h1 := eq_of_isDom_of_add_eq ha hb (fun i => by
      have := DFunLike.congr_fun hab i
      simp only [Finsupp.add_apply] at this
      rw [this, expVec_addStrip_initSeg])
    apply hne
    have e1 : a = indicVec n r := DFunLike.ext _ _ fun i => by
      have := congrFun h1.1 i
      rw [indicVec, sum_single_apply]
      exact this
    have e2 : b = expVec σ n := DFunLike.coe_injective h1.2
    rw [e1, e2]

/-! ### VI (6.8) in the form used -/

/-- A symmetric polynomial `g` in `n` variables whose monomials `x^ρ` all have `ρ ≤ μ` in dominance
order, and which vanishes at `u_π` for every `π ≤ μ` with `ℓ(π) ≤ n`, is `0`. This is the use of
Macdonald VI (6.8) in the proof of (6.6), (6.7): the book replaces `P_ν` by `m_ν` in the determinant
(p. 334), and here `g` is expanded in the `m_ρ` and `coeff_eq_zero_of_eval_msymmPoly` is used. -/
theorem eq_zero_of_eval_eq_zero {μ : YoungDiagram} {g : MvPolynomial (Fin n) QQt}
    (hsym : g.IsSymmetric)
    (hsupp : ∀ ρ : YoungDiagram, ρ.length ≤ n → coeff (expVec ρ n) g ≠ 0 → ρ.DomLE μ)
    (hvan : ∀ π : YoungDiagram, π.length ≤ n → π.DomLE μ → eval (uPt (rowVec n π)) g = 0) :
    g = 0 := by
  classical
  set T := (partitionsOf μ.size).filter (fun τ => τ.length ≤ n ∧ τ.DomLE μ) with hT
  have hTlen : ∀ τ ∈ T, τ.length ≤ n := fun τ hτ => (mem_filter.1 hτ).2.1
  have heq := eq_sum_msymmPoly hsym T hTlen fun τ hτ hne => by
    rw [hT, mem_filter, PairForm.mem_partitionsOf]
    exact ⟨(hsupp τ hτ hne).1, hτ, hsupp τ hτ hne⟩
  have hc := coeff_eq_zero_of_eval_msymmPoly T hTlen (fun τ => coeff (expVec τ n) g)
    (fun π hπ => by
      have h1 := hvan π (hTlen π hπ) (mem_filter.1 hπ).2.2
      rw [heq, map_sum] at h1
      rw [← h1]
      exact sum_congr rfl fun ρ _ => by rw [smul_eq_C_mul, map_mul, eval_C])
  rw [heq]
  exact sum_eq_zero fun τ hτ => by
    have h0 : coeff (expVec τ n) g = 0 := hc τ hτ
    rw [h0, zero_smul]

/-! ### The induction step -/

/-- VI (6.6) for the pairs `(λ, μ)`, `ℓ(λ) ≤ n`, with `u_0(P_μ) ≠ 0`. -/
def Claim (P : YoungDiagram → SymFun QQt) (n : ℕ) (μ : YoungDiagram) : Prop :=
  Nv P n μ ≠ 0 ∧ ∀ lam : YoungDiagram, lam.length ≤ n →
    U P n lam μ * Nv P n lam = U P n μ lam * Nv P n μ

/-- VI (6.7) for `(σ, r)`. -/
def PieriAt (P : YoungDiagram → SymFun QQt) (n : ℕ) (σ : YoungDiagram) (r : ℕ) : Prop :=
  esymm (Fin n) QQt r * toPoly n (P σ) =
    ∑ I ∈ strips n r σ, (Nv P n σ * Aco I (rowVec n σ) / Nv P n (addStrip σ I)) •
      toPoly n (P (addStrip σ I))

theorem isSymmetric_sum_smul {ι : Type*} (s : Finset ι) (c : ι → QQt)
    (f : ι → MvPolynomial (Fin n) QQt) (hf : ∀ i ∈ s, (f i).IsSymmetric) :
    (∑ i ∈ s, c i • f i).IsSymmetric :=
  Finset.sum_induction _ MvPolynomial.IsSymmetric (fun _ _ => IsSymmetric.add) IsSymmetric.zero
    fun i hi => (hf i hi).smul _

/-
Proof (Macdonald VI (6.6), (6.7), pp. 332--334). The proof in TeX, with the points where the Lean
proof departs from the book, is in the comment above `macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds` (`MacVPieri.lean`),
paragraph "(6.6), (6.7)". In the notation there, with $\mu=\sigma+(1^r)$,
$N(\lambda)=u_0(P_\lambda)$ and
$\Phi(\pi)=\dfrac{u_\pi(e_r)u_\pi(P_\sigma)}{N(\sigma)}-\sum_{\nu<\mu}B_{\nu/\sigma}
\dfrac{u_\pi(P_\nu)}{N(\nu)}$, the steps of the Lean proof are:
`h65`: (6.5) for $\sigma$; `hstar`: $\Phi(\pi)N(\pi)=B_{\mu/\sigma}u_\mu(P_\pi)$ for all $\pi$;
`hstar2`: $\Phi(\pi)=B_{\mu/\sigma}u_\pi(P_\mu)/N(\mu)$ for $\pi\le\mu$; `hNμ`: $N(\mu)\ne0$;
`hPieri`: (6.7) for $(\sigma,r)$ by (6.8); and the last lines: (6.6) for $(\lambda,\mu)$.
-/
/-- **The induction step of VI (6.6), (6.7)**, pp. 332–334. Let `P` be a Macdonald family,
`ℓ(σ) ≤ n`, `r ≤ n` and `μ = σ + (1^r)`. Suppose that (6.6) with `u_0(P_π) ≠ 0` (`Claim`) holds
at `σ`, at every `σ + ε_I` with `I ∈ strips n r σ` and `I ≠ {0, …, r-1}`, and at every partition
`π ≠ μ` with `ℓ(π) ≤ n` and `π ≤ μ` in dominance order. Then `Claim` holds at `μ`, and (6.7)
holds at `(σ, r)` (`PieriAt`). -/
theorem step (hP : IsMacdonaldP macQ macT P) {σ : YoungDiagram} (hσ : σ.length ≤ n) {r : ℕ}
    (hr : r ≤ n) (hCσ : Claim P n σ)
    (hCν : ∀ I ∈ strips n r σ, I ≠ initSeg n r → Claim P n (addStrip σ I))
    (hCπ : ∀ π : YoungDiagram, π.length ≤ n → π.DomLE (addStrip σ (initSeg n r)) →
      π ≠ addStrip σ (initSeg n r) → Claim P n π) :
    Claim P n (addStrip σ (initSeg n r)) ∧ PieriAt P n σ r := by
  classical
  set I0 := initSeg n r with hI0
  set μ := addStrip σ I0 with hμ
  set S := strips n r σ with hS
  have hI0S : I0 ∈ S := mem_strips.2 ⟨card_initSeg hr, anti_initSeg σ r⟩
  have hμlen : μ.length ≤ n := PairForm.length_addStrip_le σ I0
  set B : Finset (Fin n) → QQt := fun I => Aco I (rowVec n σ) with hB
  have hB0 : B I0 ≠ 0 := macdonald1995_vi_eq_6_3_eval_a_ne_zero_of_partition (anti_initSeg σ r)
  have hNσ := hCσ.1
  have hNν : ∀ I ∈ S.erase I0, Nv P n (addStrip σ I) ≠ 0 := fun I hI =>
    (hCν I (mem_erase.1 hI).2 (mem_erase.1 hI).1).1
  -- VI (6.5) for `σ`, split at `I0`
  have h65 : ∀ lam : YoungDiagram, lam.length ≤ n → eigR n r lam * U P n σ lam =
      B I0 * U P n μ lam + ∑ I ∈ S.erase I0, B I * U P n (addStrip σ I) lam := by
    intro lam hlam
    rw [macdonald1995_vi_eq_6_5_eval_pieri_identity hP hlam σ r, ← add_sum_erase _ _ hI0S]
  -- the function `Φ`
  set Φ : YoungDiagram → QQt := fun π => eigR n r π * U P n π σ / Nv P n σ -
    ∑ I ∈ S.erase I0, B I * U P n π (addStrip σ I) / Nv P n (addStrip σ I) with hΦ
  have hstar : ∀ π : YoungDiagram, π.length ≤ n → Φ π * Nv P n π = B I0 * U P n μ π := by
    intro π hπ
    have h1 := h65 π hπ
    have h2 := hCσ.2 π hπ
    have h3 : ∑ I ∈ S.erase I0, B I * U P n π (addStrip σ I) / Nv P n (addStrip σ I) *
        Nv P n π = ∑ I ∈ S.erase I0, B I * U P n (addStrip σ I) π := by
      refine sum_congr rfl fun I hI => ?_
      have h4 := (hCν I (mem_erase.1 hI).2 (mem_erase.1 hI).1).2 π hπ
      have h5 := hNν I hI
      field_simp
      linear_combination B I * h4
    rw [hΦ]
    simp only
    rw [sub_mul, sum_mul, h3]
    have h6 : eigR n r π * U P n π σ / Nv P n σ * Nv P n π = eigR n r π * U P n σ π := by
      field_simp
      linear_combination eigR n r π * h2
    rw [h6, h1]
    ring
  have hstar2 : Nv P n μ ≠ 0 → ∀ π : YoungDiagram, π.length ≤ n → π.DomLE μ →
      Φ π = B I0 * U P n π μ / Nv P n μ := by
    intro hNμ π hπ hdom
    rw [eq_div_iff hNμ]
    by_cases hπμ : π = μ
    · rw [hπμ]
      exact hstar μ hμlen
    · have hC := hCπ π hπ hdom hπμ
      have h1 := hstar π hπ
      have h2 := hC.2 μ hμlen
      apply mul_right_cancel₀ hC.1
      linear_combination Nv P n μ * h1 + B I0 * h2
  -- `u_0(P_μ) ≠ 0`
  have hNμ : Nv P n μ ≠ 0 := by
    intro h0
    have hvan : ∀ π : YoungDiagram, π.length ≤ n → π.DomLE μ →
        eval (uPt (rowVec n π)) (toPoly n (P μ)) = 0 := by
      intro π hπ hdom
      show U P n π μ = 0
      by_cases hπμ : π = μ
      · have h1 := hstar μ hμlen
        rw [h0, mul_zero] at h1
        rw [hπμ]
        exact (mul_eq_zero.1 h1.symm).resolve_left hB0
      · have hC := hCπ π hπ hdom hπμ
        have h2 := hC.2 μ hμlen
        rw [h0, mul_zero] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_right hC.1
    have hz := eq_zero_of_eval_eq_zero (μ := μ) (toPoly_isSymmetric n (P μ))
      (fun ρ hρ hne => domLE_of_coeff_toPoly_P_ne_zero hP hρ hne) hvan
    have h1 := coeff_toPoly_P_self hP hμlen
    rw [hz, coeff_zero] at h1
    exact zero_ne_one h1
  -- VI (6.7) for `(σ, r)`
  have hνdom : ∀ I ∈ S, (addStrip σ I).DomLE μ := fun I hI => addStrip_domLE hr hI
  have hPieri : PieriAt P n σ r := by
    unfold PieriAt
    rw [← sub_eq_zero]
    refine eq_zero_of_eval_eq_zero (μ := μ) ?_ ?_ ?_
    · exact ((esymm_isSymmetric (Fin n) QQt r).mul (toPoly_isSymmetric n _)).sub
        (isSymmetric_sum_smul _ _ _ fun I _ => toPoly_isSymmetric n _)
    · intro ρ hρ hne
      rw [coeff_sub] at hne
      by_cases h1 : coeff (expVec ρ n) (esymm (Fin n) QQt r * toPoly n (P σ)) = 0
      · rw [h1, zero_sub, neg_ne_zero, coeff_sum] at hne
        obtain ⟨I, hI, hne'⟩ := exists_ne_zero_of_sum_ne_zero hne
        rw [coeff_smul, smul_eq_mul] at hne'
        exact (domLE_of_coeff_toPoly_P_ne_zero hP hρ (right_ne_zero_of_mul hne')).trans
          (hνdom I hI)
      · exact domLE_of_coeff_esymm_mul hP hσ hr hρ h1
    · intro π hπ hdom
      rw [map_sub, map_mul, ← eigR_eq_eval, map_sum, sub_eq_zero]
      have h1 := hstar2 hNμ π hπ hdom
      have h2 : ∑ I ∈ S, eval (uPt (rowVec n π))
          ((Nv P n σ * Aco I (rowVec n σ) / Nv P n (addStrip σ I)) •
            toPoly n (P (addStrip σ I))) =
          Nv P n σ * (B I0 * U P n π μ / Nv P n μ) + Nv P n σ * ∑ I ∈ S.erase I0,
            B I * U P n π (addStrip σ I) / Nv P n (addStrip σ I) := by
        rw [← add_sum_erase _ _ hI0S, mul_sum]
        congr 1
        · rw [smul_eq_C_mul, map_mul, eval_C]
          show _ * U P n π μ = _
          ring
        · refine sum_congr rfl fun I _ => ?_
          rw [smul_eq_C_mul, map_mul, eval_C]
          show _ * U P n π (addStrip σ I) = _
          ring
      have h3 : Nv P n σ * Φ π = eigR n r π * U P n π σ - Nv P n σ * ∑ I ∈ S.erase I0,
          B I * U P n π (addStrip σ I) / Nv P n (addStrip σ I) := by
        simp only [hΦ]
        rw [mul_sub, mul_div_assoc', mul_div_cancel_left₀ _ hNσ]
      rw [h2, ← h1, h3]
      show eigR n r π * U P n π σ = _
      ring
  refine ⟨⟨hNμ, fun lam hlam => ?_⟩, hPieri⟩
  have h1 := congrArg (eval (uPt (rowVec n lam))) hPieri
  rw [map_mul, ← eigR_eq_eval, map_sum, ← add_sum_erase _ _ hI0S, smul_eq_C_mul, map_mul,
    eval_C] at h1
  set R := ∑ I ∈ S.erase I0, eval (uPt (rowVec n lam))
    ((Nv P n σ * Aco I (rowVec n σ) / Nv P n (addStrip σ I)) • toPoly n (P (addStrip σ I)))
    with hR
  set c0 := Nv P n σ * Aco I0 (rowVec n σ) / Nv P n (addStrip σ I0) with hc0
  have h1' : eigR n r lam * U P n lam σ = c0 * U P n lam μ + R := h1
  have hc0' : c0 * Nv P n μ = Nv P n σ * B I0 := div_mul_cancel₀ _ hNμ
  have h2 := h65 lam hlam
  have h3 := hCσ.2 lam hlam
  have h4 : R * Nv P n lam = Nv P n σ * ∑ I ∈ S.erase I0, B I * U P n (addStrip σ I) lam := by
    rw [hR, sum_mul, mul_sum]
    refine sum_congr rfl fun I hI => ?_
    have h5 := (hCν I (mem_erase.1 hI).2 (mem_erase.1 hI).1).2 lam hlam
    have h6 := hNν I hI
    rw [smul_eq_C_mul, map_mul, eval_C]
    show _ * U P n lam (addStrip σ I) * _ = _
    field_simp
    linear_combination Aco I (rowVec n σ) * h5
  apply mul_left_cancel₀ (mul_ne_zero hNσ hB0)
  linear_combination (-(Nv P n lam * Nv P n μ)) * h1' + (eigR n r lam * Nv P n μ) * h3 +
    (Nv P n μ * Nv P n σ) * h2 - (U P n lam μ * Nv P n lam) * hc0' - Nv P n μ * h4

end MacPieri

end
