import StanleyConj.MacSymmetry

/-!
# The vertical Pieri formula, Macdonald VI (6.24)(iv) with (6.13)

`macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds : macdonald1995_vi_eq_6_24_iv_vertical_pieri`.

* `MacPieri.macdonald1995_vi_eq_6_6_symmetry`, `MacPieri.macdonald1995_vi_eq_6_7_pieri_formula_e`: VI (6.6) and (6.7), by the induction of the book.
* `MacPieri.macdonald1995_vi_eq_6_10_u0_add_first_column`: VI (6.10), `u_0(P_{σ + (1^r)}) = B_{σ+(1^r)/σ} u_0(P_σ)`.
* `MacPieri.macdonald1995_vi_eq_6_11_principal_specialization`: VI (6.11), `u_0(P_λ) = t^{n(λ)} Π_{i<j} (t^{j-i+1}; q)_{λ_i-λ_j} /
  (t^{j-i}; q)_{λ_i-λ_j}`.
* `MacPieri.macdonald1995_vi_eq_6_13_vertical_pieri_coeff`: VI (6.9) and (6.13), `B_{ν/μ} u_0(P_μ) / u_0(P_ν) = ψ'_{ν/μ}`.

**Sources.** I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995), VI (6.6),
(6.7), pp. 332–334, (6.9), (6.10), p. 334, (6.11), p. 335, (6.13), p. 336, and (6.24)(iv), p. 340.
-/

open Finset MvPolynomial SymFun YoungDiagram

noncomputable section

namespace MacPieri

open PairForm (rowVec indNat indInt addStrip)

variable {n : ℕ} {P : YoungDiagram → SymFun QQt}

/-! ### The induction -/

/-- Every row of the empty partition has length `0`. -/
theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  by_contra hne
  exact YoungDiagram.notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))

theorem rowLen_zero_pos {μ : YoungDiagram} (h : μ ≠ ⊥) : 0 < μ.rowLen 0 := by
  by_contra h0
  apply h
  ext ⟨i, j⟩
  show (i, j) ∈ μ ↔ (i, j) ∈ (⊥ : YoungDiagram)
  constructor
  · intro hm
    have := mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le i) le_rfl hm)
    omega
  · intro hm
    exact absurd hm (YoungDiagram.notMem_bot _)

/-- A nonempty partition with at most `n` rows is `σ + (1^r)` for the length `r` of its last
column. -/
theorem exists_decomp {μ : YoungDiagram} (hμ : μ.length ≤ n) (h : μ ≠ ⊥) :
    ∃ (r : ℕ) (σ : YoungDiagram), 1 ≤ r ∧ r ≤ n ∧ σ.length ≤ n ∧
      addStrip σ (initSeg n r) = μ := by
  classical
  have hm := rowLen_zero_pos h
  set m := μ.rowLen 0 with hmdef
  set r := μ.colLen (m - 1) with hr
  have hrow : ∀ i : ℕ, i < r ↔ μ.rowLen i = m := by
    intro i
    rw [hr, ← mem_iff_lt_colLen, mem_iff_lt_rowLen]
    have := μ.rowLen_anti 0 i (Nat.zero_le i)
    omega
  have hr1 : 1 ≤ r := (hrow 0).2 rfl
  have hrn : r ≤ n := le_trans (μ.colLen_anti 0 (m - 1) (Nat.zero_le _)) hμ
  set d : Fin n → ℕ := fun i => μ.rowLen i - if (i : ℕ) < r then 1 else 0 with hd
  have hanti : Antitone d := by
    intro a b hab
    simp only [hd]
    have h1 := μ.rowLen_anti a b hab
    have h2 : (a : ℕ) ≤ b := hab
    have ha := hrow a
    have hb := hrow b
    have hbm := μ.rowLen_anti 0 b (Nat.zero_le _)
    split_ifs <;> omega
  refine ⟨r, ofAntitone d hanti, hr1, hrn, length_ofAntitone_le d hanti, ?_⟩
  have hA := anti_initSeg (n := n) (ofAntitone d hanti) r
  refine PairForm.eq_of_rowLen_fin_eq (PairForm.length_addStrip_le _ _) hμ fun i => ?_
  rw [PairForm.rowLen_addStrip hA i, rowLen_ofAntitone, indNat_initSeg]
  simp only [hd]
  have := hrow i
  split_ifs <;> omega

theorem claim_bot (hP : IsMacdonaldP macQ macT P) : Claim P n ⊥ := by
  have h1 : ∀ μ : YoungDiagram, U P n μ ⊥ = 1 := fun μ => by rw [U, toPoly_P_bot hP, map_one]
  refine ⟨by rw [Nv, h1]; exact one_ne_zero, fun lam _ => ?_⟩
  simp only [Nv, h1, one_mul, mul_one]

/-- **Macdonald VI (6.6) (Symmetry), p. 332.** For a Macdonald family `P` and every partition `μ`
with `ℓ(μ) ≤ n`, `u_0(P_μ) ≠ 0` and `u_λ(P_μ) u_0(P_λ) = u_μ(P_λ) u_0(P_μ)` for every partition `λ`
with `ℓ(λ) ≤ n` (`Claim P n μ`). The book states `u_λ(P̃_μ) = u_μ(P̃_λ)` with
`P̃_λ = P_λ / u_0(P_λ)`, after observing that `u_0(P_λ) ≠ 0`. The Lean statement clears the
denominators and adds `u_0(P_μ) ≠ 0`. Proof: by induction together with (6.7) (`MacPieri.step`). -/
theorem macdonald1995_vi_eq_6_6_symmetry (hP : IsMacdonaldP macQ macT P) :
    ∀ μ : YoungDiagram, μ.length ≤ n → Claim P n μ := by
  suffices key : ∀ d k : ℕ, ∀ μ : YoungDiagram, μ.size = d → μ.domMeasure = k → μ.length ≤ n →
      Claim P n μ from fun μ hμ => key _ _ μ rfl rfl hμ
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro μ hd hk hμ
      by_cases hbot : μ = ⊥
      · rw [hbot]; exact claim_bot hP
      obtain ⟨r, σ, hr1, hrn, hσ, rfl⟩ := exists_decomp hμ hbot
      have hsz : (addStrip σ (initSeg n r)).size = σ.size + r := by
        rw [size_addStrip hσ (anti_initSeg σ r), card_initSeg hrn]
      refine (step hP hσ hrn ?_ ?_ ?_).1
      · exact ihd σ.size (by omega) _ σ rfl rfl hσ
      · intro I hI hne
        have hdom := addStrip_domLE hrn hI
        have hne' : addStrip σ I ≠ addStrip σ (initSeg n r) := fun h =>
          hne (addStrip_inj (mem_strips.1 hI).2 (anti_initSeg σ r) h)
        exact ihk _ (by rw [← hk]; exact domMeasure_lt hdom hne') _ (by rw [hdom.1, hd]) rfl
          (PairForm.length_addStrip_le σ I)
      · intro π hπ hdom hne
        exact ihk _ (by rw [← hk]; exact domMeasure_lt hdom hne) _ (by rw [hdom.1, hd]) rfl hπ

/-- **Macdonald VI (6.7) (Pieri formula), p. 332.** For a Macdonald family `P`, `ℓ(σ) ≤ n` and
`r ≤ n`, in `n` variables `e_r P_σ = Σ_I (u_0(P_σ) A_I(u_σ) / u_0(P_{σ+ε_I})) P_{σ+ε_I}`, the sum
over the `I` in `strips n r σ` (`|I| = r` and `σ + ε_I` a partition). Here `u_0(P_λ) = Nv P n lam`
and `A_I(u_σ) = Aco I (rowVec n σ)`. This is `PieriAt P n σ r`. The book states
`P̃_σ e_r = Σ_ν B_{ν/σ} P̃_ν` with `P̃_λ = P_λ / u_0(P_λ)`, and the Lean statement writes the
`u_0` factors out. -/
theorem macdonald1995_vi_eq_6_7_pieri_formula_e (hP : IsMacdonaldP macQ macT P) {σ : YoungDiagram} (hσ : σ.length ≤ n)
    {r : ℕ} (hr : r ≤ n) : PieriAt P n σ r :=
  (step hP hσ hr (macdonald1995_vi_eq_6_6_symmetry hP σ hσ)
    (fun I _ _ => macdonald1995_vi_eq_6_6_symmetry hP _ (PairForm.length_addStrip_le σ I))
    (fun π hπ _ _ => macdonald1995_vi_eq_6_6_symmetry hP π hπ)).2

/-- **Macdonald VI (6.10), p. 334.** For a Macdonald family `P`, `ℓ(σ) ≤ n` and `r ≤ n`,
`u_0(P_{σ+(1^r)}) = u_0(P_σ) · A_I(u_σ)` with `I = initSeg n r`, the first `r` indices; here
`σ + (1^r) = addStrip σ (initSeg n r)`. The book writes `u_0(P_λ) = B_{λ/μ} u_0(P_μ)` for
`λ = μ + (1^r)`. -/
theorem macdonald1995_vi_eq_6_10_u0_add_first_column (hP : IsMacdonaldP macQ macT P) {σ : YoungDiagram}
    (hσ : σ.length ≤ n) {r : ℕ} (hr : r ≤ n) :
    Nv P n (addStrip σ (initSeg n r)) = Nv P n σ * Aco (initSeg n r) (rowVec n σ) := by
  classical
  have hμlen := PairForm.length_addStrip_le σ (initSeg n r)
  have hNμ := (macdonald1995_vi_eq_6_6_symmetry hP _ hμlen).1
  have hI0 : initSeg n r ∈ strips n r σ := mem_strips.2 ⟨card_initSeg hr, anti_initSeg σ r⟩
  have h := congrArg (coeff (expVec (addStrip σ (initSeg n r)) n)) (macdonald1995_vi_eq_6_7_pieri_formula_e hP hσ hr)
  rw [coeff_esymm_mul_self hP hσ hr, coeff_sum, sum_eq_single_of_mem _ hI0] at h
  · rw [coeff_smul, coeff_toPoly_P_self hP hμlen, smul_eq_mul, mul_one, eq_div_iff hNμ] at h
    linear_combination h
  · intro I hI hne
    rw [coeff_smul, coeff_toPoly_P_eq_zero hP hμlen (fun hdom => hne
      (addStrip_inj (mem_strips.1 hI).2 (anti_initSeg σ r)
        (domLE_antisymm (addStrip_domLE hr hI) hdom))), smul_zero]

/-! ### VI (6.11) and (6.13) -/

/-- `(t^{d+1}; q)_m / (t^d; q)_m`. -/
def poc (d m : ℕ) : QQt :=
  ∏ k ∈ range m, (1 - macQ ^ k * macT ^ (d + 1)) / (1 - macQ ^ k * macT ^ d)

theorem poc_succ (d m : ℕ) : poc d (m + 1) =
    poc d m * ((1 - macQ ^ m * macT ^ (d + 1)) / (1 - macQ ^ m * macT ^ d)) := by
  unfold poc
  rw [prod_range_succ]

/-- The right side of VI (6.11): `t^{n(λ)} Π_{i<j} (t^{j-i+1}; q)_{λ_i-λ_j} /
(t^{j-i}; q)_{λ_i-λ_j}`. -/
def Nf (n : ℕ) (lam : YoungDiagram) : QQt :=
  ∏ i : Fin n, ∏ j ∈ Ioi i,
    macT ^ lam.rowLen j * poc ((j : ℕ) - i) (lam.rowLen i - lam.rowLen j)

theorem macB_nat (a l : ℕ) :
    macB (a : ℤ) l = (1 - macQ ^ a * macT ^ (l + 1)) / (1 - macQ ^ (a + 1) * macT ^ l) := by
  unfold macB
  rw [show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, zpow_natCast]

theorem PsiSet_eq_prod (I : Finset (Fin n)) (β : Fin n → ℤ) :
    PairForm.PsiSet I β = ∏ i : Fin n, ∏ j ∈ Ioi i,
      if i ∉ I ∧ j ∈ I then PairForm.Gfac 0 0 i j β else 1 := by
  classical
  symm
  rw [Finset.prod_comm' (s' := fun j : Fin n => Iio j) (t' := univ) (h := by intro i j; simp)]
  have h1 : ∀ j : Fin n, ∏ i ∈ Iio j, (if i ∉ I ∧ j ∈ I then PairForm.Gfac 0 0 i j β else 1) =
      if j ∈ I then ∏ i ∈ univ.filter (fun i => i < j ∧ i ∉ I), PairForm.Gfac 0 0 i j β
      else 1 := by
    intro j
    by_cases hj : j ∈ I
    · simp only [hj, and_true, if_true]
      rw [← prod_filter]
      congr 1
      ext i
      simp
    · simp [hj]
  rw [prod_congr rfl fun j _ => h1 j, prod_ite_mem, univ_inter]
  rfl

theorem Aco_eq_prod (I : Finset (Fin n)) (β : Fin n → ℤ) :
    Aco I β = ∏ i : Fin n, ∏ j ∈ Ioi i,
      (scl macT I (uPt β) i - scl macT I (uPt β) j) / (uPt β i - uPt β j) := by
  unfold Aco vand
  rw [← prod_div_distrib]
  exact prod_congr rfl fun i _ => by rw [← prod_div_distrib]

/-- The identity of VI (6.11), (6.13) for one pair of rows `i < j`. -/
theorem pair_identity {μ : YoungDiagram} {I : Finset (Fin n)} (h : Anti μ I) {i j : Fin n}
    (hij : i < j) :
    (scl macT I (uPt (rowVec n μ)) i - scl macT I (uPt (rowVec n μ)) j) /
        (uPt (rowVec n μ) i - uPt (rowVec n μ) j) *
        (macT ^ μ.rowLen j * poc ((j : ℕ) - i) (μ.rowLen i - μ.rowLen j)) =
      (if i ∉ I ∧ j ∈ I then PairForm.Gfac 0 0 i j (rowVec n μ) else 1) *
        (macT ^ (addStrip μ I).rowLen j *
          poc ((j : ℕ) - i) ((addStrip μ I).rowLen i - (addStrip μ I).rowLen j)) := by
  have hμ := μ.rowLen_anti i j hij.le
  have hanti : μ.rowLen j + indNat I j ≤ μ.rowLen i + indNat I i := h hij.le
  have hijn : (i : ℕ) < j := hij
  obtain ⟨e, he⟩ : ∃ e, (j : ℕ) - i = e + 1 := ⟨(j : ℕ) - i - 1, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a, μ.rowLen i = μ.rowLen j + a := ⟨μ.rowLen i - μ.rowLen j, by omega⟩
  have hX0 : uPt (rowVec n μ) j ≠ 0 := uPt_ne_zero _ _
  have hz : uPt (rowVec n μ) i = uPt (rowVec n μ) j * (macQ ^ a * macT ^ (e + 1)) := by
    rw [uPt_eq_mul (rowVec n μ) i j]
    have e1 : rowVec n μ i - rowVec n μ j = ((a : ℕ) : ℤ) := by
      simp only [rowVec]
      omega
    have e2 : (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) = ((e + 1 : ℕ) : ℤ) := by omega
    rw [e1, e2, zpow_natCast, zpow_natCast]
  have hz1 : (1 - macQ ^ a * macT ^ (e + 1) : QQt) ≠ 0 :=
    one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero e))
  rw [PairForm.rowLen_addStrip h i, PairForm.rowLen_addStrip h j, he]
  simp only [scl]
  rw [hz]
  generalize uPt (rowVec n μ) j = X at hX0 ⊢
  have hden : X * (macQ ^ a * macT ^ (e + 1)) - X ≠ 0 := by
    rw [show X * (macQ ^ a * macT ^ (e + 1)) - X = -(X * (1 - macQ ^ a * macT ^ (e + 1))) by
      ring]
    exact neg_ne_zero.2 (mul_ne_zero hX0 hz1)
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I
  · simp only [hi, hj, if_true, indNat, not_true_eq_false, false_and, if_false, one_mul]
    rw [ha, show μ.rowLen j + a + 1 - (μ.rowLen j + 1) = a by omega,
      show μ.rowLen j + a - μ.rowLen j = a by omega, ← mul_sub, mul_div_cancel_right₀ _ hden,
      pow_succ]
    ring
  · simp only [hi, hj, if_true, if_false, indNat, not_true_eq_false, false_and, one_mul,
      add_zero]
    rw [ha, show μ.rowLen j + a + 1 - μ.rowLen j = a + 1 by omega,
      show μ.rowLen j + a - μ.rowLen j = a by omega, poc_succ]
    have hr : (macT * (X * (macQ ^ a * macT ^ (e + 1))) - X) /
        (X * (macQ ^ a * macT ^ (e + 1)) - X) =
        (1 - macQ ^ a * macT ^ (e + 1 + 1)) / (1 - macQ ^ a * macT ^ (e + 1)) := by
      rw [div_eq_div_iff hden hz1]
      ring
    rw [hr]
    ring
  · have ha1 : 1 ≤ a := by
      simp only [indNat, hi, hj, if_true, if_false] at hanti
      omega
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [hi, hj, if_true, if_false, indNat, not_false_eq_true, and_self, add_zero]
    rw [ha, show μ.rowLen j + (a' + 1) - (μ.rowLen j + 1) = a' by omega,
      show μ.rowLen j + (a' + 1) - μ.rowLen j = a' + 1 by omega, poc_succ]
    unfold PairForm.Gfac
    have e6 : rowVec n μ i - rowVec n μ j + 0 - 0 - 1 = ((a' : ℕ) : ℤ) := by
      simp only [rowVec]
      omega
    have e7 : rowVec n μ i - rowVec n μ j - 0 - 1 = ((a' : ℕ) : ℤ) := by
      simp only [rowVec]
      omega
    rw [e6, e7, he, Nat.add_sub_cancel, macB_nat, macB_nat, inv_div]
    have n1 : (1 - macQ ^ a' * macT ^ (e + 1) : QQt) ≠ 0 :=
      one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero e))
    have n2 : (1 - macQ ^ (a' + 1) * macT ^ (e + 1) : QQt) ≠ 0 :=
      one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero e))
    have n3 : (1 - macQ ^ (a' + 1) * macT ^ e : QQt) ≠ 0 :=
      one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero a'))
    have hr : (X * (macQ ^ (a' + 1) * macT ^ (e + 1)) - macT * X) /
        (X * (macQ ^ (a' + 1) * macT ^ (e + 1)) - X) =
        macT * (1 - macQ ^ (a' + 1) * macT ^ e) / (1 - macQ ^ (a' + 1) * macT ^ (e + 1)) := by
      rw [div_eq_div_iff hden n2]
      ring
    rw [hr, pow_succ macT (μ.rowLen j)]
    field_simp
  · simp only [hi, hj, if_false, indNat, false_and, one_mul, add_zero]
    rw [div_self hden]
    simp

/-- `B_{ν/μ} · (6.11)(μ) = ψ'_{ν/μ} · (6.11)(ν)` for `ν = μ + ε_I`. -/
theorem Aco_mul_Nf {μ : YoungDiagram} {I : Finset (Fin n)} (h : Anti μ I) :
    Aco I (rowVec n μ) * Nf n μ = PairForm.PsiSet I (rowVec n μ) * Nf n (addStrip μ I) := by
  rw [Aco_eq_prod, PsiSet_eq_prod, Nf, Nf, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun j hj => pair_identity h (mem_Ioi.1 hj)

theorem Nf_bot : Nf n ⊥ = 1 := by
  unfold Nf
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
  rw [rowLen_bot, rowLen_bot, pow_zero, one_mul]
  rfl

theorem PsiSet_initSeg (r : ℕ) (β : Fin n → ℤ) : PairForm.PsiSet (initSeg n r) β = 1 := by
  unfold PairForm.PsiSet
  refine prod_eq_one fun k hk => prod_eq_one fun j hj => ?_
  exfalso
  simp only [initSeg, mem_filter, mem_univ, true_and] at hk hj
  have : (j : ℕ) < k := hj.1
  omega

/-- **Macdonald VI (6.11), p. 335.** For a Macdonald family `P` and `ℓ(λ) ≤ n`, `u_0(P_λ) = Nf n λ`,
that is `t^{n(λ)} Π_{i<j} (t^{j-i+1}; q)_{λ_i-λ_j} / (t^{j-i}; q)_{λ_i-λ_j}`. The book states
`u_0(P_λ) = P_λ(1, t, …, t^{n-1}; q, t) = t^{n(λ)} u_λ(Δ⁺) / u_0(Δ⁺)`, and the Lean statement is the
right side with `u_λ(Δ⁺) / u_0(Δ⁺)` written as the product. -/
theorem macdonald1995_vi_eq_6_11_principal_specialization (hP : IsMacdonaldP macQ macT P) :
    ∀ lam : YoungDiagram, lam.length ≤ n → Nv P n lam = Nf n lam := by
  suffices key : ∀ d : ℕ, ∀ lam : YoungDiagram, lam.size = d → lam.length ≤ n →
      Nv P n lam = Nf n lam from fun lam hlam => key _ lam rfl hlam
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro lam hd hlam
    by_cases hbot : lam = ⊥
    · rw [hbot, Nf_bot, Nv, U, toPoly_P_bot hP, map_one]
    obtain ⟨r, σ, hr1, hrn, hσ, rfl⟩ := exists_decomp hlam hbot
    have hsz : (addStrip σ (initSeg n r)).size = σ.size + r := by
      rw [size_addStrip hσ (anti_initSeg σ r), card_initSeg hrn]
    rw [macdonald1995_vi_eq_6_10_u0_add_first_column hP hσ hrn, ih σ.size (by omega) σ rfl hσ, mul_comm,
      Aco_mul_Nf (anti_initSeg σ r), PsiSet_initSeg, one_mul]

/-- **Macdonald VI (6.13), p. 336, with (6.9), p. 334.** For a Macdonald family `P`, `ℓ(μ) ≤ n` and
`I` with `μ + ε_I` a partition, `u_0(P_μ) A_I(u_μ) / u_0(P_{μ+ε_I}) = ψ'_{(μ+ε_I)/μ}`, with
`ψ'_{λ/μ} = vPieriCoeff μ lam`. The book defines `ψ'_{λ/μ} = B_{λ/μ} u_0(P_μ) / u_0(P_λ)` in (6.9)
and evaluates it as a product in (6.13). The Lean statement is the evaluation. -/
theorem macdonald1995_vi_eq_6_13_vertical_pieri_coeff (hP : IsMacdonaldP macQ macT P) {μ : YoungDiagram} (hμ : μ.length ≤ n)
    {I : Finset (Fin n)} (h : Anti μ I) :
    Nv P n μ * Aco I (rowVec n μ) / Nv P n (addStrip μ I) = vPieriCoeff μ (addStrip μ I) := by
  have hν := PairForm.length_addStrip_le μ I
  have hN := (macdonald1995_vi_eq_6_6_symmetry hP _ hν).1
  rw [← PairForm.PsiSet_rowVec_eq μ (addStrip μ I) hν I (PairForm.rowLen_addStrip h),
    div_eq_iff hN, macdonald1995_vi_eq_6_11_principal_specialization hP μ hμ, macdonald1995_vi_eq_6_11_principal_specialization hP _ hν, mul_comm, Aco_mul_Nf h]

end MacPieri

/-
Proof (Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed., VI §6, pp. 331--336:
(6.1)--(6.13), and (6.24)(iv), p. 340).

Fix $n$ and write $u_\beta$ for the point $(q^{\beta_1}t^{n-1},\dots,q^{\beta_n})$,
$\beta\in\mathbb Z^n$; for a partition $\mu$ of length $\le n$ this is the homomorphism $u_\mu$
of the book.

(6.1) $D_n^rP_\lambda=u_\lambda(e_r)P_\lambda$ for $\ell(\lambda)\le n$ (`macdonald1995_vi_eq_4_15_dr_eigenvalue`). The
book takes this from VI (4.15). Here it is derived from VI (4.15) for $r=1$ and the commutation
$D_n^1D_n^r=D_n^rD_n^1$ (`macD_one_comm`); see `MacEigenAll.lean`.

(6.2)--(6.5) With $A_I=a_\delta^{-1}\,T_{t,x_I}a_\delta$ (VI (3.4)$_r$),
\[ u_\lambda(e_r)\,u_\mu(P_\lambda)=\sum_{|I|=r}u_\mu(A_I)\,u_{\mu+\varepsilon_I}(P_\lambda),
   \qquad u_\mu(A_I)=\prod_{i<j}\frac{q^{\mu_i}t^{n-i+\theta_i}-q^{\mu_j}t^{n-j+\theta_j}}
   {q^{\mu_i}t^{n-i}-q^{\mu_j}t^{n-j}} , \]
and $u_\mu(A_I)\ne0$ exactly when $\mu+\varepsilon_I$ is a partition (6.3)
(`eval_uPt_macD`, `macdonald1995_vi_eq_6_3_eval_a_eq_zero_of_not_partition`, `macdonald1995_vi_eq_6_3_eval_a_ne_zero_of_partition`, `macdonald1995_vi_eq_6_5_eval_pieri_identity`). Write
$B_{\nu/\mu}=u_\mu(A_I)$ for $\nu=\mu+\varepsilon_I$ (6.4).

(6.6), (6.7) by simultaneous induction (`step`, `macdonald1995_vi_eq_6_6_symmetry`, `macdonald1995_vi_eq_6_7_pieri_formula_e`). The book divides by
$u_0(P_\lambda)$ from the start, using that $u_0(P_\lambda)\ne0$ because it specializes to a
Schur function at $q=t$. The Lean proof does not use this specialization: the statement proved
by induction on $\mu$ (first on $|\mu|$, then along the dominance order) is
\[ u_0(P_\mu)\ne0\quad\text{and}\quad u_\lambda(P_\mu)\,u_0(P_\lambda)=u_\mu(P_\lambda)\,u_0(P_\mu)
   \ \text{ for all }\lambda , \]
and $u_0(P_\mu)\ne0$ is obtained inside the step from (6.8). For $\mu=0$, $P_0=1$. For
$\mu\ne0$ let $r$ be the length of the last column of $\mu$ (so $\mu_r>\mu_{r+1}$) and
$\sigma=\mu-(1^r)$, as in the book. By (6.5) for $\sigma$ and the induction hypothesis for
$\sigma$ and for the $\nu<\mu$, for every $\pi$,
\[ \Bigl(\frac{u_\pi(e_rP_\sigma)}{u_0(P_\sigma)}-\sum_{\nu<\mu}B_{\nu/\sigma}
   \frac{u_\pi(P_\nu)}{u_0(P_\nu)}\Bigr)u_0(P_\pi)=B_{\mu/\sigma}\,u_\mu(P_\pi)
   \qquad\text{(book: (2), (3))} . \]
If $u_0(P_\mu)=0$, the induction hypothesis for the $\pi<\mu$ and this identity at $\pi=\mu$
give $u_\pi(P_\mu)=0$ for all $\pi\le\mu$, so $P_\mu=0$ by (6.8), which is false. Hence
$u_0(P_\mu)\ne0$, and the polynomial
$g=e_rP_\sigma/u_0(P_\sigma)-\sum_{\nu\le\mu}B_{\nu/\sigma}P_\nu/u_0(P_\nu)$ vanishes at $u_\pi$
for all $\pi\le\mu$. Its monomials are dominated by $\mu$ (`domLE_of_coeff_esymm_mul`), so $g=0$
by (6.8): this is (6.7) for $(\sigma,r)$, the book's (5). Applying $u_\lambda$ to it and comparing
with (6.5) gives (6.6) for $(\lambda,\mu)$ (book: (6)--(8)).

(6.8) $\det(u_\pi(m_\nu))\ne0$ (`macdonald1995_vi_eq_6_8_det_monomial_eval_ne_zero`, `coeff_eq_zero_of_eval_msymmPoly`): as a
polynomial in $q$, $t$ the coefficient of $q^{\sum_\nu\langle\nu,\nu\rangle}
t^{\sum_\nu\langle\nu,\delta\rangle}$ in the determinant is $1$. The power of $t$ is maximal only
for the monomial $x^\nu$ of each $m_\nu$, and then
$\sum_\nu\langle\nu,w\nu\rangle<\sum_\nu\langle\nu,\nu\rangle$ for a permutation $w\ne1$
(VI §6, Example 1).

(6.9), (6.10) The coefficient of $x^{\sigma+(1^r)}$ in $e_rP_\sigma$ is $1$
(`coeff_esymm_mul_self`), so $u_0(P_{\sigma+(1^r)})=B_{\sigma+(1^r)/\sigma}u_0(P_\sigma)$
(`macdonald1995_vi_eq_6_10_u0_add_first_column`), and $\psi'_{\nu/\mu}=B_{\nu/\mu}u_0(P_\mu)/u_0(P_\nu)$.

(6.11) $u_0(P_\lambda)=t^{n(\lambda)}\prod_{i<j}(t^{j-i+1};q)_{\lambda_i-\lambda_j}/
(t^{j-i};q)_{\lambda_i-\lambda_j}$ (`macdonald1995_vi_eq_6_11_principal_specialization`), by induction from (6.10). The book removes the
first column. The Lean proof removes the last column, with the same decomposition as in the
induction above.

(6.13) For $\nu=\mu+\varepsilon_I$ a partition,
$B_{\nu/\mu}\cdot(6.11)(\mu)=\psi'_{\nu/\mu}\cdot(6.11)(\nu)$ with $\psi'$ the product (6.13)
(`Aco_mul_Nf`, `macdonald1995_vi_eq_6_13_vertical_pieri_coeff`). The book compares the two sides through the additive map $L$ of
(6.12). Here the identity is checked for each pair of rows $i<j$ (`pair_identity`): with
$a=\mu_i-\mu_j$, $d=j-i$, the four cases of $(\theta_i,\theta_j)$ give the factors $t$,
$\frac{1-q^at^{d+1}}{1-q^at^d}$, $1$ and, for $(0,1)$,
$\frac{(1-q^at^{d-1})(1-q^{a-1}t^{d+1})}{(1-q^at^d)(1-q^{a-1}t^d)}$.

(6.24)(iv) For a partition $\mu$ and $r\ge1$ take $n=|\mu|+r$. Every vertical $r$-strip
$\lambda/\mu$ has $\ell(\lambda)\le n$, the restriction to $n$ variables is injective in degree
$n$, and (6.7) with (6.9), (6.13) is the statement.
-/
/-- **The vertical Pieri formula**, Macdonald VI (6.24)(iv) with the coefficient (6.13), that is
`macdonald1995_vi_eq_6_24_iv_vertical_pieri`. For a Macdonald family `P`, a partition `μ` and `r ≥ 1`,
`P_μ e_r = Σ_λ ψ'_{λ/μ} P_λ`, the sum over the `λ ⊇ μ` with `λ/μ` a vertical `r`-strip
(`vStrips μ r`), with `ψ'_{λ/μ} = vPieriCoeff μ lam`. -/
theorem macdonald1995_vi_eq_6_24_iv_vertical_pieri_holds : macdonald1995_vi_eq_6_24_iv_vertical_pieri := by
  classical
  intro P hP μ r _
  set n := μ.size + r with hn
  have hμlen : μ.length ≤ n := (length_le_size μ).trans (Nat.le_add_right _ _)
  have hsize : ∀ lam ∈ vStrips μ r, lam.size = n := by
    intro lam hlam
    rw [vStrips, mem_filter, PairForm.mem_partitionsOf] at hlam
    exact hlam.1
  refine toPoly_injective_of_homogeneous (N := n) (n := n) le_rfl
    (IsWeightedHomogeneous.mul (hP.homogeneous μ) (isHomogeneous_eFun r)) ?_ ?_
  · exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun lam hlam =>
      Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2
        (by have := hP.homogeneous lam; rwa [hsize lam hlam] at this)))
  · have hpieri := MacPieri.macdonald1995_vi_eq_6_7_pieri_formula_e hP hμlen (Nat.le_add_left r μ.size)
    unfold MacPieri.PieriAt at hpieri
    rw [map_mul, toPoly_eFun, mul_comm, hpieri, map_sum]
    ext d
    rw [coeff_sum, coeff_sum]
    simp only [map_smul, coeff_smul, smul_eq_mul]
    have hs := PairForm.sum_vStrips_eq μ hμlen r
      (fun lam => vPieriCoeff μ lam * coeff d (toPoly n (P lam)))
    have hfilt : (vStrips μ r).filter (fun lam => lam.length ≤ n) = vStrips μ r :=
      filter_true_of_mem fun lam hlam => (length_le_size lam).trans (hsize lam hlam).le
    rw [hfilt] at hs
    rw [hs]
    refine sum_congr rfl fun I hI => ?_
    rw [MacPieri.macdonald1995_vi_eq_6_13_vertical_pieri_coeff hP hμlen (MacPieri.mem_strips.1 hI).2]

end
