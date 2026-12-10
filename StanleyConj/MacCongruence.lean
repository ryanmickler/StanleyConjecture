import StanleyConj.MacCongruenceDefs
import StanleyConj.WeightZero

/-!
# The Macdonald pivot congruences

Proves the elementary lemmas of the pivot congruences of the Macdonald Littlewood–Richardson
coefficients, from §3 of Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*,
arXiv:2606.17822v3 (`congruences/congruences.tex`), with the numbering of that version. Rows are
numbered from `0`. The definitions are in `StanleyConj/MacCongruenceDefs.lean`.

**Sources.** R. Mickler, arXiv:2606.17822v3, which is ours and published: Lemma 5, Lemma 6,
Lemma 7, equation (11), Proposition 5, Proposition 6, Proposition 7, Theorem 2 and Theorem 3. The
numbers are those of a build of `congruences.tex` of 7 December 2026. The results of Knop and
Okounkov that the paper uses are in `MacExtraVanishing.lean`.

Proved here:
* Lemmas 5 and 6 (`mickler_2606_17822v3_lem_5_and_6_pivot_shifted_eval_cong`): `F(q^λ) ≡ F(q^λ') (mod h)` for every `F` with
  coefficients in `ℚ[q^±, t^±]`.
* Lemma 7 (`mickler_2606_17822v3_lem_7_n_pivot`, `mickler_2606_17822v3_lem_7_n_conjugate_pivot`) and equation (11) (`mickler_2606_17822v3_eq_11_u_factor_pivot`,
  `mickler_2606_17822v3_eq_11_u_ratio_cong`).
* The shared hook `h = h^L_λ(p) = h^U_λ'(p)`, the lower hook of `λ` and the upper hook of `λ'`
  at the pivot `p` (`pivotHook_eq_macLower`, `pivotHook_eq_macUpper`).
* `d^λ_{μν} = d^λ_{νμ}` (`shiftedLR_symm`). That `d^λ_{μν} = 0` unless `μ ⊆ λ`
  (`shiftedLR_eq_zero_of_not_le`) is in `MacExtraVanishing.lean`, with Okounkov's extra vanishing
  (`okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing`), both proved.

Proposition 5, Proposition 7 and Theorem 2 are in `MacCongruenceMain.lean`. The Laurent statements
they use are proved in `MacShiftLaurent.lean` (Theorem 3) and `MacSkewDuality.lean`
(`macJ_isLaurent` and Proposition 6). Okounkov's extra vanishing (`MacExtraVanishing.lean`) is
not needed for Theorem 2.
-/

open MvPolynomial SymFun

noncomputable section

namespace MacCongruence

/-! ## Membership in `ℚ[q^±, t^±]` -/

/-- The element `q` of `ℚ(q,t)` lies in the Laurent polynomial ring `ℚ[q^±, t^±]`. -/
theorem macQ_mem : macQ ∈ laurentQt :=
  @Algebra.subset_adjoin ℚ QQt _ _ OreLocalization.instAlgebra _ macQ (by simp)

/-- The element `q⁻¹` of `ℚ(q,t)` lies in the Laurent polynomial ring `ℚ[q^±, t^±]`. -/
theorem macQ_inv_mem : macQ⁻¹ ∈ laurentQt :=
  @Algebra.subset_adjoin ℚ QQt _ _ OreLocalization.instAlgebra _ macQ⁻¹ (by simp)

/-- The element `t` of `ℚ(q,t)` lies in the Laurent polynomial ring `ℚ[q^±, t^±]`. -/
theorem macT_mem : macT ∈ laurentQt :=
  @Algebra.subset_adjoin ℚ QQt _ _ OreLocalization.instAlgebra _ macT (by simp)

/-- The element `t⁻¹` of `ℚ(q,t)` lies in the Laurent polynomial ring `ℚ[q^±, t^±]`. -/
theorem macT_inv_mem : macT⁻¹ ∈ laurentQt :=
  @Algebra.subset_adjoin ℚ QQt _ _ OreLocalization.instAlgebra _ macT⁻¹ (by simp)

/-- If `x` and `x⁻¹` lie in `ℚ[q^±, t^±]`, so does every integer power of `x`. -/
theorem zpow_mem_of_mem {x : QQt} (hx : x ∈ laurentQt) (hx' : x⁻¹ ∈ laurentQt) (n : ℤ) :
    x ^ n ∈ laurentQt := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]
    exact pow_mem hx m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem hx' m

/-- `q^n ∈ ℚ[q^±, t^±]` for every natural `n`. -/
theorem macQ_pow_mem (n : ℕ) : macQ ^ n ∈ laurentQt := pow_mem macQ_mem n

/-- `t^n ∈ ℚ[q^±, t^±]` for every natural `n`. -/
theorem macT_pow_mem (n : ℕ) : macT ^ n ∈ laurentQt := pow_mem macT_mem n

/-- `q^{-n} ∈ ℚ[q^±, t^±]` for every natural `n`. -/
theorem macQ_inv_pow_mem (n : ℕ) : macQ⁻¹ ^ n ∈ laurentQt := pow_mem macQ_inv_mem n

/-- `t^{-n} ∈ ℚ[q^±, t^±]` for every natural `n`. -/
theorem macT_inv_pow_mem (n : ℕ) : macT⁻¹ ^ n ∈ laurentQt := pow_mem macT_inv_mem n

/-- `q^n ∈ ℚ[q^±, t^±]` for every integer `n`. -/
theorem macQ_zpow_mem (n : ℤ) : macQ ^ n ∈ laurentQt := zpow_mem_of_mem macQ_mem macQ_inv_mem n

/-- `t^n ∈ ℚ[q^±, t^±]` for every integer `n`. -/
theorem macT_zpow_mem (n : ℤ) : macT ^ n ∈ laurentQt := zpow_mem_of_mem macT_mem macT_inv_mem n

/-! ## Congruences modulo `h` in `ℚ[q^±, t^±]` -/

namespace LaurentCong

variable {h x y z x' y' : QQt}

/-- `x ≡ x (mod h)`. -/
theorem refl (h x : QQt) : LaurentCong h x x := ⟨0, zero_mem _, by ring⟩

theorem of_eq (e : x = y) : LaurentCong h x y := e ▸ refl h x

/-- If `x ≡ y (mod h)`, then `y ≡ x (mod h)`. -/
theorem symm (H : LaurentCong h x y) : LaurentCong h y x := by
  obtain ⟨c, hc, e⟩ := H
  exact ⟨-c, neg_mem hc, by linear_combination -e⟩

/-- If `x ≡ y` and `y ≡ z (mod h)`, then `x ≡ z (mod h)`. -/
theorem trans (H₁ : LaurentCong h x y) (H₂ : LaurentCong h y z) : LaurentCong h x z := by
  obtain ⟨c, hc, e⟩ := H₁
  obtain ⟨d, hd, f⟩ := H₂
  exact ⟨c + d, add_mem hc hd, by linear_combination e + f⟩

/-- If `x ≡ y` and `x' ≡ y' (mod h)`, then `x + x' ≡ y + y' (mod h)`. -/
theorem add (H₁ : LaurentCong h x y) (H₂ : LaurentCong h x' y') :
    LaurentCong h (x + x') (y + y') := by
  obtain ⟨c, hc, e⟩ := H₁
  obtain ⟨d, hd, f⟩ := H₂
  exact ⟨c + d, add_mem hc hd, by linear_combination e + f⟩

/-- If `x ≡ y (mod h)` and `c ∈ ℚ[q^±, t^±]`, then `c x ≡ c y (mod h)`. -/
theorem mul_left {c : QQt} (hc : c ∈ laurentQt) (H : LaurentCong h x y) :
    LaurentCong h (c * x) (c * y) := by
  obtain ⟨d, hd, e⟩ := H
  exact ⟨c * d, mul_mem hc hd, by linear_combination c * e⟩

/-- If `x ≡ y` and `x' ≡ y' (mod h)` with `x, y' ∈ ℚ[q^±, t^±]`, then
`x x' ≡ y y' (mod h)`. -/
theorem mul (H₁ : LaurentCong h x y) (H₂ : LaurentCong h x' y') (hx : x ∈ laurentQt)
    (hy' : y' ∈ laurentQt) : LaurentCong h (x * x') (y * y') := by
  obtain ⟨c, hc, e⟩ := H₁
  obtain ⟨d, hd, f⟩ := H₂
  exact ⟨x * d + c * y', add_mem (mul_mem hx hd) (mul_mem hc hy'),
    by linear_combination x * f + y' * e⟩

/-- If `f i ≡ g i (mod h)` for every `i ∈ s`, then `Σ_{i ∈ s} f i ≡ Σ_{i ∈ s} g i (mod h)`. -/
theorem sum {ι : Type*} (s : Finset ι) {f g : ι → QQt} (H : ∀ i ∈ s, LaurentCong h (f i) (g i)) :
    LaurentCong h (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl h 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (H i (Finset.mem_insert_self i s)).add
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

/-- If `f i ≡ g i (mod h)` with `f i, g i ∈ ℚ[q^±, t^±]` for every `i ∈ s`, then
`Π_{i ∈ s} f i ≡ Π_{i ∈ s} g i (mod h)`. -/
theorem prod {ι : Type*} (s : Finset ι) {f g : ι → QQt} (H : ∀ i ∈ s, LaurentCong h (f i) (g i))
    (hf : ∀ i ∈ s, f i ∈ laurentQt) (hg : ∀ i ∈ s, g i ∈ laurentQt) :
    LaurentCong h (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl h 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (H i (Finset.mem_insert_self i s)).mul
      (ih (fun j hj => H j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hg j (Finset.mem_insert_of_mem hj)))
      (hf i (Finset.mem_insert_self i s))
      (prod_mem fun j hj => hg j (Finset.mem_insert_of_mem hj))

/-- If `x ≡ y (mod h)` with `x, y ∈ ℚ[q^±, t^±]`, then `x^n ≡ y^n (mod h)`. -/
theorem pow (H : LaurentCong h x y) (hx : x ∈ laurentQt) (hy : y ∈ laurentQt) (n : ℕ) :
    LaurentCong h (x ^ n) (y ^ n) := by
  induction n with
  | zero => simpa using refl h 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul H (pow_mem hx n) hy

end LaurentCong

/-! ## Laurent symmetric functions and their evaluations -/

/-- If all coefficients of `f` and of `g` lie in `ℚ[q^±, t^±]`, so do those of `f g`. -/
theorem IsLaurentSF.mul {f g : SymFun QQt} (hf : IsLaurentSF f) (hg : IsLaurentSF g) :
    IsLaurentSF (f * g) := fun ρ => by
  rw [coeff_mul]
  exact sum_mem fun x _ => mul_mem (hf _) (hg _)

/-- If `F` has coefficients in `ℚ[q^±, t^±]` and every `x_k ∈ ℚ[q^±, t^±]`, then
`F(x) ∈ ℚ[q^±, t^±]`, the variable `k` of `F` standing for `x_k`. -/
theorem aeval_mem {x : ℕ+ → QQt} (hx : ∀ k, x k ∈ laurentQt) {F : SymFun QQt}
    (hF : IsLaurentSF F) : aeval x F ∈ laurentQt := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (by simpa using hF d) (prod_mem fun i _ => pow_mem (hx i) _)

/-- If `x_k ≡ y_k (mod h)` for every `k`, then `F(x) ≡ F(y) (mod h)` for every `F` with
coefficients in `ℚ[q^±, t^±]`. -/
theorem aeval_cong {x y : ℕ+ → QQt} {h : QQt} (hx : ∀ k, x k ∈ laurentQt)
    (hy : ∀ k, y k ∈ laurentQt) (hxy : ∀ k, LaurentCong h (x k) (y k)) {F : SymFun QQt}
    (hF : IsLaurentSF F) : LaurentCong h (aeval x F) (aeval y F) := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq]
  refine LaurentCong.sum _ fun d _ => LaurentCong.mul_left (by simpa using hF d) ?_
  exact LaurentCong.prod _ (fun i _ => (hxy i).pow (hx i) (hy i) _)
    (fun i _ => pow_mem (hx i) _) (fun i _ => pow_mem (hy i) _)

theorem shiftedPowerSumAt_mem (lam : YoungDiagram) (k : ℕ+) :
    shiftedPowerSumAt lam k ∈ laurentQt :=
  sum_mem fun _ _ => mul_mem (macT_zpow_mem _) (sub_mem (macQ_pow_mem _) (one_mem _))

/-- `F(q^λ) ∈ ℚ[q^±, t^±]` for every `F ∈ Λ*_{[q±,t±]}`. -/
theorem shiftedEval_mem_laurent {F : SymFun QQt} (hF : IsLaurentSF F) (lam : YoungDiagram) :
    shiftedEval lam F ∈ laurentQt :=
  aeval_mem (shiftedPowerSumAt_mem lam) hF

/-! ## Sums over the rows of a partition -/

/-- `μ_i = 0` for every row `i ≥ ℓ(μ)`. -/
theorem rowLen_eq_zero_of_length_le {μ : YoungDiagram} {i : ℕ} (h : μ.length ≤ i) :
    μ.rowLen i = 0 := by
  by_contra hne
  have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  rw [YoungDiagram.mem_iff_lt_colLen] at hmem
  simp only [YoungDiagram.length] at h
  omega

/-- If `(i, j)` is a cell of `μ`, then `i < ℓ(μ)`. -/
theorem lt_length_of_mem {μ : YoungDiagram} {i j : ℕ} (h : (i, j) ∈ μ) : i < μ.length :=
  YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le j) h)

theorem lt_length_of_rowLen_pos {μ : YoungDiagram} {i : ℕ} (h : 0 < μ.rowLen i) : i < μ.length :=
  lt_length_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr h)

/-- A sum over the rows `i < ℓ(μ)` equals the sum over the rows `i < N` for `N ≥ ℓ(μ)`, when
the summand vanishes on empty rows. -/
theorem sum_range_length_eq {R : Type*} [AddCommMonoid R] (μ : YoungDiagram)
    (g : ℕ → ℕ → R) (hg : ∀ i, g i 0 = 0) {N : ℕ} (hN : μ.length ≤ N) :
    ∑ i ∈ Finset.range μ.length, g i (μ.rowLen i) = ∑ i ∈ Finset.range N, g i (μ.rowLen i) := by
  apply Finset.sum_subset (Finset.range_subset_range.mpr hN)
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  rw [rowLen_eq_zero_of_length_le hi, hg]

/-- `Σ_{c ∈ μ} f(c) = Σ_{i < ℓ(μ)} Σ_{j < μ_i} f(i, j)`. -/
theorem sum_cells {R : Type*} [AddCommMonoid R] (μ : YoungDiagram) (f : ℕ × ℕ → R) :
    ∑ c ∈ μ.cells, f c =
      ∑ i ∈ Finset.range μ.length, ∑ j ∈ Finset.range (μ.rowLen i), f (i, j) :=
  Finset.sum_finset_product _ _ _ fun p => by
    rw [YoungDiagram.mem_cells, Finset.mem_range, Finset.mem_range]
    exact ⟨fun hc => ⟨lt_length_of_mem hc, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩,
      fun hc => YoungDiagram.mem_iff_lt_rowLen.mpr hc.2⟩

/-! ## Pivot moves -/

namespace PivotMove

variable {lam lam' : YoungDiagram} {a b : ℕ}

theorem rowLen_b_add_two_le (hp : PivotMove lam lam' a b) : lam.rowLen b + 2 ≤ lam.rowLen a := by
  have := lam'.rowLen_anti a b hp.lt.le
  have h1 := hp.row_a
  have h2 := hp.row_b
  omega

theorem rowLen_a_eq (hp : PivotMove lam lam' a b) :
    lam.rowLen a = lam.rowLen b + pivotA lam a b + 1 := by
  have := hp.rowLen_b_add_two_le
  unfold pivotA
  omega

theorem rowLen'_a_eq (hp : PivotMove lam lam' a b) :
    lam'.rowLen a = lam.rowLen b + pivotA lam a b := by
  have := hp.rowLen_a_eq
  have := hp.row_a
  omega

theorem b_lt_length' (hp : PivotMove lam lam' a b) : b < lam'.length :=
  lt_length_of_rowLen_pos (by rw [hp.row_b]; omega)

/-- For a summand vanishing on empty rows, the row sums for `λ'` and `λ` differ only in the
rows `a` and `b`. -/
theorem sum_sub {R : Type*} [AddCommGroup R] (hp : PivotMove lam lam' a b) (g : ℕ → ℕ → R)
    (hg : ∀ i, g i 0 = 0) :
    ∑ i ∈ Finset.range lam'.length, g i (lam'.rowLen i) -
        ∑ i ∈ Finset.range lam.length, g i (lam.rowLen i) =
      (g a (lam'.rowLen a) - g a (lam.rowLen a)) + (g b (lam'.rowLen b) - g b (lam.rowLen b)) := by
  rw [sum_range_length_eq lam' g hg (Nat.le_add_left lam'.length lam.length),
    sum_range_length_eq lam g hg (Nat.le_add_right lam.length lam'.length),
    ← Finset.sum_sub_distrib]
  have hb := hp.b_lt_length'
  have hab := hp.lt
  refine Finset.sum_eq_add a b hab.ne (fun c _ hc => ?_) (fun ha => ?_) (fun hb' => ?_)
  · rw [hp.other c hc.1 hc.2, sub_self]
  · exact absurd (Finset.mem_range.mpr (by omega)) ha
  · exact absurd (Finset.mem_range.mpr (by omega)) hb'

end PivotMove

/-! ## Lemmas 5 and 6: evaluations at a pivot -/

/-- `p°_k(q^λ) ≡ p°_k(q^λ') (mod h)`. With `Y_i(λ) = q^{λ_i} t^{-i}` and `u = q^A t^B = 1 - h`,
`Y_a(λ) = u Y_b(λ')` and `Y_a(λ') = u Y_b(λ)` (Lemma 5), so that
`p°_k(q^λ') - p°_k(q^λ) = (q^k - 1) q^{k λ_b} t^{-k b} (1 - u^k)`. -/
theorem pivot_powerSum_cong {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b)
    (k : ℕ+) :
    LaurentCong (pivotHook lam a b) (shiftedPowerSumAt lam k) (shiftedPowerSumAt lam' k) := by
  set g : ℕ → ℕ → QQt := fun i r => macT ^ (-((k : ℕ) * i : ℤ)) * (macQ ^ ((k : ℕ) * r) - 1)
    with hg_def
  have hg : ∀ i, g i 0 = 0 := fun i => by simp [g]
  have hsum := hp.sum_sub g hg
  have ha := hp.rowLen_a_eq
  have ha' := hp.rowLen'_a_eq
  have hb := hp.row_b
  obtain ⟨B, rfl⟩ : ∃ B, b = a + B := ⟨b - a, by have := hp.lt; omega⟩
  set A := pivotA lam a (a + B)
  set r := lam.rowLen (a + B)
  set K : ℕ := (k : ℕ)
  set u : QQt := macQ ^ A * macT ^ B
  set T : QQt := macT ^ (-((K : ℤ) * ((a + B : ℕ) : ℤ)))
  have hT : macT ^ (-((K : ℤ) * (a : ℤ))) = T * macT ^ (K * B) := by
    rw [← zpow_natCast, ← zpow_add₀ macT_ne_zero]
    congr 1
    push_cast
    ring
  have hG := geom_sum_mul u K
  have hh : pivotHook lam a (a + B) = 1 - u := by
    simp only [pivotHook, Nat.add_sub_cancel_left, u, A]
  refine LaurentCong.symm ⟨(macQ ^ K - 1) * macQ ^ (K * r) * T * ∑ j ∈ Finset.range K, u ^ j,
    mul_mem (mul_mem (mul_mem (sub_mem (macQ_pow_mem _) (one_mem _)) (macQ_pow_mem _))
      (macT_zpow_mem _)) (sum_mem fun j _ => pow_mem (mul_mem (macQ_pow_mem _) (macT_pow_mem _)) j),
    ?_⟩
  change ∑ i ∈ Finset.range lam'.length, g i (lam'.rowLen i) -
      ∑ i ∈ Finset.range lam.length, g i (lam.rowLen i) = _
  rw [hsum, hh, ha, ha', hb]
  simp only [g]
  rw [hT]
  linear_combination ((macQ ^ K - 1) * macQ ^ (K * r) * T) * hG

/-- **Lemmas 5 and 6 of congruences.tex.** For a pivot `λ ∼_p λ'` with shared hook `h` and every
`F ∈ Λ*_{[q±,t±]}`, `F(q^λ) ≡ F(q^λ') (mod h)`. -/
theorem mickler_2606_17822v3_lem_5_and_6_pivot_shifted_eval_cong {F : SymFun QQt} {lam lam' : YoungDiagram} {a b : ℕ}
    (hF : IsLaurentSF F) (hp : PivotMove lam lam' a b) :
    LaurentCong (pivotHook lam a b) (shiftedEval lam F) (shiftedEval lam' F) :=
  aeval_cong (shiftedPowerSumAt_mem lam) (shiftedPowerSumAt_mem lam') (pivot_powerSum_cong hp) hF

/-! ## Lemma 7: `n(λ)` and `n(λ')` at a pivot -/

/-- `n(μ) = Σ_{(i,j) ∈ μ} i`. -/
theorem nPart_eq_sum_cells (μ : YoungDiagram) : nPart μ = ∑ c ∈ μ.cells, c.1 := by
  rw [sum_cells μ Prod.fst]
  unfold nPart
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- `n(μ') = Σ_{i} binom(μ_i, 2)`, where `μ'` is the conjugate partition. -/
theorem nPart_transpose (μ : YoungDiagram) :
    nPart μ.transpose = ∑ i ∈ Finset.range μ.length, (μ.rowLen i).choose 2 := by
  rw [nPart_eq_sum_cells]
  have hswap : ∑ c ∈ μ.transpose.cells, c.1 = ∑ c ∈ μ.cells, c.2 :=
    Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (fun c => by simp) (fun c _ => rfl)
  rw [hswap, sum_cells μ Prod.snd]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.choose_two_right, ← Finset.sum_range_id]

/-- `|λ'| = |λ|` for a pivot `λ ∼_p λ'`. -/
theorem size_pivot {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    lam'.size = lam.size := by
  have h : ((∑ i ∈ Finset.range lam'.length, lam'.rowLen i : ℕ) : ℤ) -
      ((∑ i ∈ Finset.range lam.length, lam.rowLen i : ℕ) : ℤ) =
      (((lam'.rowLen a : ℕ) : ℤ) - lam.rowLen a) + ((lam'.rowLen b : ℤ) - lam.rowLen b) := by
    push_cast
    exact hp.sum_sub (fun _ r => (r : ℤ)) (fun _ => by simp)
  rw [YoungDiagram.size_eq_sum_rowLen, YoungDiagram.size_eq_sum_rowLen]
  have := hp.row_a
  have := hp.row_b
  omega

/-- **Lemma 7 of congruences.tex, first part.** `n(λ') = n(λ) + B` with `B = b - a`. -/
theorem mickler_2606_17822v3_lem_7_n_pivot {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    nPart lam' = nPart lam + (b - a) := by
  have h : ((nPart lam' : ℕ) : ℤ) - ((nPart lam : ℕ) : ℤ) =
      (((a * lam'.rowLen a : ℕ) : ℤ) - ((a * lam.rowLen a : ℕ) : ℤ)) +
        (((b * lam'.rowLen b : ℕ) : ℤ) - ((b * lam.rowLen b : ℕ) : ℤ)) := by
    unfold nPart
    push_cast
    exact hp.sum_sub (fun i r => (i : ℤ) * (r : ℤ)) (fun _ => by simp)
  rw [← hp.row_a, hp.row_b] at h
  push_cast at h
  have hab := hp.lt
  have h' : ((nPart lam' : ℕ) : ℤ) = nPart lam + b - a := by linear_combination h
  omega

/-- **Lemma 7 of congruences.tex, second part.** `n((λ')ᵀ) + A = n(λᵀ)`, where `ᵀ` denotes the
conjugate partition and `A = λ_a - λ_b - 1`. -/
theorem mickler_2606_17822v3_lem_7_n_conjugate_pivot {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    nPart lam'.transpose + pivotA lam a b = nPart lam.transpose := by
  have h : ((∑ i ∈ Finset.range lam'.length, (lam'.rowLen i).choose 2 : ℕ) : ℤ) -
      ((∑ i ∈ Finset.range lam.length, (lam.rowLen i).choose 2 : ℕ) : ℤ) =
      ((((lam'.rowLen a).choose 2 : ℕ) : ℤ) - (((lam.rowLen a).choose 2 : ℕ) : ℤ)) +
        ((((lam'.rowLen b).choose 2 : ℕ) : ℤ) - (((lam.rowLen b).choose 2 : ℕ) : ℤ)) := by
    push_cast
    exact hp.sum_sub (fun _ r => ((r.choose 2 : ℕ) : ℤ)) (fun _ => by simp)
  have e1 : (lam.rowLen a).choose 2 = (lam'.rowLen a).choose 2 + lam'.rowLen a := by
    rw [← hp.row_a, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have e2 : (lam'.rowLen b).choose 2 = (lam.rowLen b).choose 2 + lam.rowLen b := by
    rw [hp.row_b, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have eA := hp.rowLen'_a_eq
  rw [e1, e2, Nat.cast_add, Nat.cast_add] at h
  rw [nPart_transpose, nPart_transpose]
  omega

/-! ## Equation (11): the factor `u_λ` at a pivot -/

/-- `u_λ = (-1)^{|λ|} q^{n(λ')} t^{-2 n(λ)}` is nonzero. -/
theorem uFactor_ne_zero (lam : YoungDiagram) : uFactor lam ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ macQ_ne_zero)) (zpow_ne_zero _ macT_ne_zero)

theorem uFactor_mem (lam : YoungDiagram) : uFactor lam ∈ laurentQt :=
  mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (macQ_pow_mem _)) (macT_zpow_mem _)

/-- `u_λ⁻¹ ∈ ℚ[q^±, t^±]`. -/
theorem uFactor_inv_mem (lam : YoungDiagram) : (uFactor lam)⁻¹ ∈ laurentQt := by
  unfold uFactor
  rw [mul_inv, mul_inv, ← inv_pow, ← inv_pow, inv_neg, inv_one, ← zpow_neg]
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (macQ_inv_pow_mem _)) (macT_zpow_mem _)

/-- **Equation (11) of congruences.tex, first part.** `u_λ' = u_λ q^{-A} t^{-2B}`. -/
theorem mickler_2606_17822v3_eq_11_u_factor_pivot {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    uFactor lam' =
      uFactor lam * macQ ^ (-(pivotA lam a b : ℤ)) * macT ^ (-2 * ((b - a : ℕ) : ℤ)) := by
  unfold uFactor
  rw [size_pivot hp, mickler_2606_17822v3_lem_7_n_pivot hp, ← mickler_2606_17822v3_lem_7_n_conjugate_pivot hp, pow_add, Nat.cast_add, mul_add,
    zpow_add₀ macT_ne_zero, zpow_neg, zpow_natCast]
  have hq : macQ ^ pivotA lam a b * (macQ ^ pivotA lam a b)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ macQ_ne_zero)
  linear_combination (-((-1) ^ lam.size * macQ ^ nPart lam'.transpose *
    macT ^ (-2 * (nPart lam : ℤ)) * macT ^ (-2 * ((b - a : ℕ) : ℤ)))) * hq

/-- **Equation (11) of congruences.tex, second part.** `q^{-A} t^{-2B} ≡ t^{-B} (mod h)`. -/
theorem mickler_2606_17822v3_eq_11_u_ratio_cong {lam lam' : YoungDiagram} {a b : ℕ} (_hp : PivotMove lam lam' a b) :
    LaurentCong (pivotHook lam a b)
      (macQ ^ (-(pivotA lam a b : ℤ)) * macT ^ (-2 * ((b - a : ℕ) : ℤ)))
      (macT ^ (-((b - a : ℕ) : ℤ))) := by
  refine ⟨macQ ^ (-(pivotA lam a b : ℤ)) * macT ^ (-2 * ((b - a : ℕ) : ℤ)),
    mul_mem (macQ_zpow_mem _) (macT_zpow_mem _), ?_⟩
  have e2 : (-2 * ((b - a : ℕ) : ℤ)) = -((2 * (b - a) : ℕ) : ℤ) := by push_cast; ring
  rw [pivotHook, e2, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero (pivotA lam a b) macQ_ne_zero, macT_ne_zero]
  ring

/-! ## The shared hook -/

/-- Column `λ_b` of `λ` has length `b`. -/
theorem colLen_pivot {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    lam.colLen (lam.rowLen b) = b := by
  have H : ∀ i, i < lam.colLen (lam.rowLen b) ↔ i < b := fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    constructor
    · intro hi
      by_contra hbi
      have := lam.rowLen_anti b i (not_lt.mp hbi)
      omega
    · intro hi
      have h1 := lam'.rowLen_anti i b hi.le
      have h2 := hp.row_b
      by_cases hia : i = a
      · subst hia
        have := hp.row_a
        omega
      · rw [hp.other i hia hi.ne] at h1
        omega
  rcases Nat.lt_trichotomy (lam.colLen (lam.rowLen b)) b with h | h | h
  · exact absurd ((H _).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((H b).mp h) (lt_irrefl _)

/-- Column `λ_b` of `λ'` has length `b + 1`. -/
theorem colLen_pivot' {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    lam'.colLen (lam.rowLen b) = b + 1 := by
  have H : ∀ i, i < lam'.colLen (lam.rowLen b) ↔ i < b + 1 := fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    constructor
    · intro hi
      by_contra hbi
      have hbi' : b < i := by omega
      have h1 := lam.rowLen_anti b i hbi'.le
      rw [hp.other i (by have := hp.lt; omega) hbi'.ne'] at hi
      omega
    · intro hi
      have h1 := lam'.rowLen_anti i b (by omega)
      have h2 := hp.row_b
      omega
  rcases Nat.lt_trichotomy (lam'.colLen (lam.rowLen b)) (b + 1) with h | h | h
  · exact absurd ((H _).mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((H (b + 1)).mp h) (lt_irrefl _)

/-- The shared hook is the lower hook of `λ` at the pivot `p = (a, λ_b)`:
`h = h^L_λ(p) = 1 - q^{a_λ(p)} t^{l_λ(p) + 1}`. -/
theorem pivotHook_eq_macLower {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    pivotHook lam a b = macLower macQ macT lam (a, lam.rowLen b) := by
  have hab := hp.lt
  simp only [pivotHook, macLower, YoungDiagram.arm, YoungDiagram.leg, pivotA]
  rw [colLen_pivot hp, show b - a - 1 + 1 = b - a by omega]

/-- The shared hook is the upper hook of `λ'` at the pivot `p = (a, λ_b)`:
`h = h^U_λ'(p) = 1 - q^{a_λ'(p) + 1} t^{l_λ'(p)}`. -/
theorem pivotHook_eq_macUpper {lam lam' : YoungDiagram} {a b : ℕ} (hp : PivotMove lam lam' a b) :
    pivotHook lam a b = macUpper macQ macT lam' (a, lam.rowLen b) := by
  have hab := hp.lt
  have h1 := hp.rowLen'_a_eq
  have h2 := hp.rowLen_a_eq
  have h3 := hp.rowLen_b_add_two_le
  simp only [pivotHook, macUpper, YoungDiagram.arm, YoungDiagram.leg, pivotA]
  rw [colLen_pivot' hp, show b + 1 - a - 1 = b - a by omega,
    show lam'.rowLen a - lam.rowLen b - 1 + 1 = lam.rowLen a - lam.rowLen b - 1 by omega]

/-! ## Finite sets of partitions -/

theorem rowLen_le_size (μ : YoungDiagram) (i : ℕ) : μ.rowLen i ≤ μ.size := by
  rw [μ.rowLen_eq_card]
  exact Finset.card_filter_le _ _

theorem colLen_le_size (μ : YoungDiagram) (j : ℕ) : μ.colLen j ≤ μ.size := by
  rw [μ.colLen_eq_card]
  exact Finset.card_filter_le _ _

/-- There are finitely many partitions of size at most `n`. -/
theorem exists_finset_size_le (n : ℕ) :
    ∃ s : Finset YoungDiagram, ∀ lam, lam ∈ s ↔ lam.size ≤ n := by
  have hfin : {lam : YoungDiagram | lam.size ≤ n}.Finite := by
    refine Set.Finite.subset (((Finset.range n ×ˢ Finset.range n).powerset.finite_toSet).preimage
      (f := YoungDiagram.cells) fun x _ y _ hxy => YoungDiagram.ext hxy) ?_
    intro lam hlam
    rw [Set.mem_setOf_eq] at hlam
    rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
    intro c hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hc' : (c.1, c.2) ∈ lam := hc
    have h1 := YoungDiagram.mem_iff_lt_colLen.mp hc'
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hc'
    have h3 := colLen_le_size lam c.2
    have h4 := rowLen_le_size lam c.1
    exact ⟨by omega, by omega⟩
  exact ⟨hfin.toFinset, fun lam => hfin.mem_toFinset⟩

/-- The partitions of size at most `n`. -/
def sizeLE (n : ℕ) : Finset YoungDiagram := (exists_finset_size_le n).choose

/-- `λ ∈ sizeLE n` if and only if `|λ| ≤ n`. -/
theorem mem_sizeLE {n : ℕ} {lam : YoungDiagram} : lam ∈ sizeLE n ↔ lam.size ≤ n :=
  (exists_finset_size_le n).choose_spec lam

/-- The partitions of size `m`. -/
def sizeEq (m : ℕ) : Finset YoungDiagram := (sizeLE m).filter fun lam => lam.size = m

/-- `λ ∈ sizeEq m` if and only if `|λ| = m`. -/
theorem mem_sizeEq {m : ℕ} {lam : YoungDiagram} : lam ∈ sizeEq m ↔ lam.size = m := by
  rw [sizeEq, Finset.mem_filter, mem_sizeLE]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-! ## Evaluations of combinations of the `J#_ρ` -/

/-- `j_λ(q,t) = Π_{c ∈ λ} h^U_λ(c) h^L_λ(c)` is nonzero in `ℚ(q,t)`. -/
theorem macNorm_ne_zero (lam : YoungDiagram) : macNorm macQ macT lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ =>
    mul_ne_zero (one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _)))
      (one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero _)))

/-- `J#_κ(q^κ) = u_κ j_κ ≠ 0`. -/
theorem uFactor_mul_macNorm_ne_zero (lam : YoungDiagram) :
    uFactor lam * macNorm macQ macT lam ≠ 0 :=
  mul_ne_zero (uFactor_ne_zero lam) (macNorm_ne_zero lam)

/-- For a finite set `s` of partitions of size at least `|κ|` with `κ ∈ s`, the value of
`Σ_{ρ ∈ s} c_ρ J#_ρ` at `q^κ` is `c_κ u_κ j_κ`. -/
theorem shiftedEval_sum_smul_of_mem {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {κ : YoungDiagram} {s : Finset YoungDiagram} (c : YoungDiagram → QQt)
    (hs : ∀ ρ ∈ s, κ.size ≤ ρ.size) (hκ : κ ∈ s) :
    shiftedEval κ (∑ ρ ∈ s, c ρ • Js ρ) = c κ * (uFactor κ * macNorm macQ macT κ) := by
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  rw [Finset.sum_eq_single κ (fun ρ hρ hne => by rw [hJs.vanish ρ κ (Ne.symm hne) (hs ρ hρ),
    mul_zero]) (fun h => absurd hκ h), hJs.diag]

/-- For a finite set `s` of partitions of size at least `|κ|` with `κ ∉ s`, the value of
`Σ_{ρ ∈ s} c_ρ J#_ρ` at `q^κ` is `0`. -/
theorem shiftedEval_sum_smul_of_not_mem {Js : YoungDiagram → SymFun QQt}
    (hJs : IsShiftedMacJ Js) {κ : YoungDiagram} {s : Finset YoungDiagram} (c : YoungDiagram → QQt)
    (hs : ∀ ρ ∈ s, κ.size ≤ ρ.size) (hκ : κ ∉ s) :
    shiftedEval κ (∑ ρ ∈ s, c ρ • Js ρ) = 0 := by
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul]
  exact Finset.sum_eq_zero fun ρ hρ => by
    rw [hJs.vanish ρ κ (fun h => hκ (h ▸ hρ)) (hs ρ hρ), mul_zero]

/-- The `J#_ρ` are linearly independent: if `Σ_{ρ ∈ s} c_ρ J#_ρ = 0`, then `c_κ = 0` for every
`κ ∈ s`. The proof evaluates at `q^κ` in order of increasing `|κ|`. -/
theorem coeff_eq_zero_of_sum_eq_zero {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    (s : Finset YoungDiagram) (c : YoungDiagram → QQt) (h : ∑ ρ ∈ s, c ρ • Js ρ = 0) :
    ∀ κ ∈ s, c κ = 0 := by
  suffices H : ∀ n, ∀ κ ∈ s, κ.size = n → c κ = 0 from fun κ hκ => H _ κ hκ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro κ hκ hn
    have e := congrArg (shiftedEval κ) h
    rw [map_zero, map_sum, Finset.sum_eq_single κ] at e
    · rw [map_smul, hJs.diag, smul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_right (uFactor_mul_macNorm_ne_zero κ)
    · intro ρ hρ hne
      rw [map_smul, smul_eq_mul]
      rcases le_or_gt κ.size ρ.size with hle | hlt
      · rw [hJs.vanish ρ κ (Ne.symm hne) hle, mul_zero]
      · rw [ih ρ.size (hn ▸ hlt) ρ hρ rfl, zero_mul]
    · intro h'
      exact absurd hκ h'

/-- For a family `J#` of integral shifted Macdonald functions and the coefficients `d^λ_{μν}` of
`J#_λ` in `J#_μ J#_ν`, `d^λ_{μν} = d^λ_{νμ}`. -/
theorem shiftedLR_symm {Js : YoungDiagram → SymFun QQt} (hJs : IsShiftedMacJ Js)
    {d : YoungDiagram → YoungDiagram → YoungDiagram → QQt} (hd : IsShiftedLR Js d)
    (μ ν lam : YoungDiagram) : d μ ν lam = d ν μ lam := by
  by_cases hl : lam.size ≤ μ.size + ν.size
  · have h1 := hd.expand μ ν (sizeLE (μ.size + ν.size)) fun _ => mem_sizeLE
    have h2 := hd.expand ν μ (sizeLE (μ.size + ν.size)) fun _ => by rw [mem_sizeLE, add_comm]
    have h3 : ∑ ρ ∈ sizeLE (μ.size + ν.size), (d μ ν ρ - d ν μ ρ) • Js ρ = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ← h1, ← h2, mul_comm, sub_self]
    exact sub_eq_zero.mp (coeff_eq_zero_of_sum_eq_zero hJs _ _ h3 lam (mem_sizeLE.mpr hl))
  · rw [hd.support μ ν lam (by omega), hd.support ν μ lam (by omega)]

/- Okounkov's extra vanishing `okounkov_q_alg_9605013v2_prop_4_6_extra_vanishing` and its consequence
`shiftedLR_eq_zero_of_not_le` are proved in `MacExtraVanishing.lean`, which uses
Knop's operators of `KnopInterp.lean`, a file after this one in the import order. -/

end MacCongruence
