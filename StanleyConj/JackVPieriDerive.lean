import StanleyConj.JackStanleyPieriProof
import StanleyConj.JackStanleyDualityProof
import StanleyConj.JackLimitMain

/-!
# The vertical Pieri rule for Jack functions from Stanley's horizontal rule and duality

This file derives the vertical Pieri formula `P_μ e_r = Σ_λ ψ'_{λ/μ}(α) P_λ` for Jack functions
(`knop_sahi1996_thm_6_3_jack_vertical_pieri`) from two results of Stanley. This is a second proof,
independent of the residue proof in `JackLimitMain.lean`. The two inputs are stated in
`JackStanleyCited.lean` and proved in `JackStanleyPieriProof.lean` and
`JackStanleyDualityProof.lean`: the Pieri rule for `J_{(r)}`
(`SymFun.stanley1989_thm_6_1_jack_pieri_one_row_holds`, Stanley (1989), Theorem 6.1 with
Proposition 5.3) and the duality (`SymFun.stanley1989_cor_3_5_jack_duality_holds`, Stanley (1989),
Corollary 3.5).

**Sources.**
* R. P. Stanley, Adv. Math. 77 (1989), 76–115: Theorem 6.1, p. 98, Proposition 5.3, p. 92,
  Corollary 3.5, p. 86.
* F. Knop, S. Sahi, IMRN 1996, no. 10, 473–486: Theorem 6.3, p. 484 (the formula derived).
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (6.24)(iv),
  pp. 340–341.

* `SymFun.dualMap` is the ring endomorphism of `SymFun ℚ(α)` that applies `α ↦ 1/α` to the
  coefficients and sends `p_k` to `(−α)^{k−1} p_k`. Its `p_ρ`-coefficient is
  `(−α)^{|ρ|−ℓ(ρ)}` times the image of the `p_ρ`-coefficient under `α ↦ 1/α`
  (`SymFun.coeff_dualMap`), so Stanley's duality says `dualMap J_{λ'} = J_λ`
  (`SymFun.dualMap_jackJ_transpose`).
* For `f` homogeneous of degree `d`, `⟨dualMap f, dualMap g⟩_α = α^{2d} ι⟨f, g⟩_α` with `ι` the
  automorphism `α ↦ 1/α` (`SymFun.jackForm_dualMap`).
* `SymFun.jackPair_rect_one`: the Pieri rule for `⟨J_μ J_{(1^r)}, J_λ⟩_α`, the transpose of
  Stanley's diagram with the two hook states exchanged: for `λ/μ` a vertical `r`-strip it is
  `Π_{b ∈ μ} X(b) Π_{b ∈ (1^r)} h_*^{(1^r)}(b) Π_{b ∈ λ} Y(b)` with `X(b) = h_*^μ(b)` and
  `Y(b) = h^*_λ(b)` if the row of `b` meets `λ/μ`, and `X(b) = h^*_μ(b)`, `Y(b) = h_*^λ(b)`
  otherwise; it is `0` for the other `λ`.
* `SymFun.jackPair_rect_one_eq_vPieri`: on a vertical strip this value is
  `c_{(1^r)}(α) c_μ(α) c'_λ(α) ψ'_{λ/μ}(α)`, with `c_λ(α)` the product of the lower hooks of `λ`
  (`jackC`), `c'_λ(α)` the product of the upper hooks (`jackCU`), and `ψ'_{λ/μ}(α)` the
  coefficient of Macdonald VI (6.24)(iv) at the Jack limit (`jackVPieriCoeff`).
* `knop_sahi1996_thm_6_3_jack_vertical_pieri_of_stanley_pieri : knop_sahi1996_thm_6_3_jack_vertical_pieri`, from the expansion of `P_μ e_r` in the
  `P_λ` of degree `|μ| + r` and the orthogonality of the `P_λ`.
-/

open YoungDiagram MvPolynomial

noncomputable section

namespace SymFun

/-! ### Power types -/

namespace VDerive

/-- For a power type `ρ` (a partition indexing `p_ρ`), the length `ℓ(ρ)` is at most the size
`|ρ|`. -/
theorem powLength_le_powSize (ρ : PowType) : ρ.length ≤ ρ.size := by
  unfold PowType.length PowType.size Finsupp.sum
  exact Finset.sum_le_sum fun k _ => Nat.le_mul_of_pos_left _ k.pos

/-- `Σ_k (k − 1) ρ(k) + ℓ(ρ) = |ρ|`. -/
theorem sum_pred_mul_add_length (ρ : PowType) :
    (ρ.sum fun k m => ((k : ℕ) - 1) * m) + ρ.length = ρ.size := by
  unfold PowType.length PowType.size Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show ((k : ℕ) - 1) * ρ k + ρ k = (k : ℕ) * ρ k
  obtain ⟨n, hn⟩ : ∃ n, (k : ℕ) = n + 1 := ⟨(k : ℕ) - 1, by have := k.pos; omega⟩
  rw [hn, Nat.add_sub_cancel]
  ring

/-- A nonzero coefficient of a homogeneous `f` of degree `n` sits at a `ρ` with `|ρ| = n`. -/
theorem size_of_coeff_ne_zero {f : SymFun (RatFunc ℚ)} {n : ℕ} (hf : IsHomogeneous f n)
    {ρ : PowType} (h : coeff ρ f ≠ 0) : ρ.size = n := by
  have e : PowType.size ρ = Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ := by
    simp only [PowType.size, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [e]
  exact hf h

/-- The image of a monomial under `p_k ↦ a_k p_k`. -/
theorem aeval_scale_monomial (a : ℕ+ → RatFunc ℚ) (ρ : PowType) (c : RatFunc ℚ) :
    MvPolynomial.aeval (fun k : ℕ+ => C (a k) * X k) (monomial ρ c : SymFun (RatFunc ℚ)) =
      monomial ρ (c * ρ.prod fun k m => a k ^ m) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
  rw [map_finsuppProd]

/-- The `p_ρ`-coefficient of the image of `g` under `p_k ↦ a_k p_k`. -/
theorem coeff_aeval_scale (a : ℕ+ → RatFunc ℚ) (g : SymFun (RatFunc ℚ)) (ρ : PowType) :
    coeff ρ (MvPolynomial.aeval (fun k : ℕ+ => C (a k) * X k) g) =
      coeff ρ g * ρ.prod fun k m => a k ^ m := by
  classical
  conv_lhs => rw [g.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aeval_scale_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, zero_mul]

/-- `a + b α ≠ 0` in `ℚ(α)` for natural numbers `a`, `b`, not both `0`. -/
theorem natCast_add_natCast_mul_X_ne_zero (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) ≠ 0 := by
  have e : ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((a : Polynomial ℚ) + (b : Polynomial ℚ) * Polynomial.X) := by
    simp [RatFunc.algebraMap_X]
  rw [e]
  intro h0
  have h1 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  have c0 := congrArg (Polynomial.coeff · 0) h1
  have c1 := congrArg (Polynomial.coeff · 1) h1
  simp at c0 c1
  omega

/-- The upper hook `h^*_λ(s) = l_λ(s) + (a_λ(s) + 1) α` is nonzero in `ℚ(α)`. -/
theorem jackUpper_ne_zero (lam : YoungDiagram) (s : ℕ × ℕ) :
    jackUpper jackAlpha lam s ≠ 0 := by
  have h := natCast_add_natCast_mul_X_ne_zero (lam.leg s) (lam.arm s + 1)
    (Or.inr (Nat.succ_ne_zero _))
  unfold jackUpper
  push_cast at h
  exact h

/-- The lower hook `h_*^λ(s) = l_λ(s) + 1 + a_λ(s) α` is nonzero in `ℚ(α)`. -/
theorem jackLower_ne_zero (lam : YoungDiagram) (s : ℕ × ℕ) :
    jackLower jackAlpha lam s ≠ 0 := by
  have h := natCast_add_natCast_mul_X_ne_zero (lam.leg s + 1) (lam.arm s)
    (Or.inl (Nat.succ_ne_zero _))
  unfold jackLower
  push_cast at h
  exact h

/-- The product of the lower hooks `c_λ(α)` is nonzero in `ℚ(α)`. -/
theorem jackC_ne_zero (lam : YoungDiagram) : jackC jackAlpha lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun s _ => jackLower_ne_zero lam s

theorem jackCU_ne_zero (lam : YoungDiagram) : jackCU jackAlpha lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun s _ => jackUpper_ne_zero lam s

theorem diagForm_sum_right {ι : Type*} (w : PowType → RatFunc ℚ) (f : SymFun (RatFunc ℚ))
    (s : Finset ι) (g : ι → SymFun (RatFunc ℚ)) :
    diagForm w f (∑ i ∈ s, g i) = ∑ i ∈ s, diagForm w f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diagForm]
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, diagForm_add_right, ih]

theorem isHomogeneous_jackJ {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (κ : YoungDiagram) :
    IsHomogeneous (jackJ jackAlpha P κ) κ.size := by
  unfold jackJ
  exact (weightedHomogeneousSubmodule (RatFunc ℚ) (fun k : ℕ+ => (k : ℕ)) κ.size).smul_mem _
    (hP.homogeneous κ)

end VDerive

/-! ### Stanley's duality as a ring homomorphism -/

/-- The ring endomorphism of Stanley's duality (Stanley (1989), Corollary 3.5): `α ↦ 1/α` on the
coefficients, followed by `p_k ↦ (−α)^{k−1} p_k`. It is the map `DualityProof.dmap` of
`JackStanleyDualityProof.lean`. -/
def dualMap : SymFun (RatFunc ℚ) →+* SymFun (RatFunc ℚ) :=
  (MvPolynomial.aeval fun k : ℕ+ => C ((-jackAlpha) ^ ((k : ℕ) - 1)) * X k :
      SymFun (RatFunc ℚ) →ₐ[RatFunc ℚ] SymFun (RatFunc ℚ)).toRingHom.comp
    (MvPolynomial.map invAlpha)

/-- The `p_ρ`-coefficient of `dualMap f` is `(−α)^{|ρ|−ℓ(ρ)}` times the `p_ρ`-coefficient of `f`
with `α` replaced by `1/α`. -/
theorem coeff_dualMap (f : SymFun (RatFunc ℚ)) (ρ : PowType) :
    coeff ρ (dualMap f) = (-jackAlpha) ^ (ρ.size - ρ.length) * invAlpha (coeff ρ f) := by
  have h1 : dualMap f = MvPolynomial.aeval
      (fun k : ℕ+ => C ((-jackAlpha) ^ ((k : ℕ) - 1)) * X k) (MvPolynomial.map invAlpha f) := rfl
  rw [h1, VDerive.coeff_aeval_scale, coeff_map, mul_comm]
  congr 1
  have h2 := VDerive.sum_pred_mul_add_length ρ
  rw [show ρ.size - ρ.length = ρ.sum fun k m => ((k : ℕ) - 1) * m by omega]
  unfold Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun k _ => (pow_mul _ _ _).symm

/-- `⟨dualMap f, dualMap g⟩_α = α^{2d} ι⟨f, g⟩_α` when every `p_ρ` in `f` has `|ρ| = d`, with `ι`
the automorphism `α ↦ 1/α`. -/
theorem jackForm_dualMap {f g : SymFun (RatFunc ℚ)} {d : ℕ}
    (hf : ∀ ρ ∈ f.support, PowType.size ρ = d) :
    jackForm jackAlpha (dualMap f) (dualMap g) =
      jackAlpha ^ (2 * d) * invAlpha (jackForm jackAlpha f g) := by
  have hsub : (dualMap f).support ⊆ f.support := by
    intro ρ hρ
    rw [mem_support_iff] at hρ ⊢
    intro h0
    apply hρ
    rw [coeff_dualMap, h0, map_zero, mul_zero]
  rw [jackForm, diagForm_eq_sum_of_subset _ hsub, jackForm, diagForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [coeff_dualMap, coeff_dualMap, jackWeight, map_mul, map_mul, map_mul,
    map_natCast, map_pow, invAlpha_X]
  have hd := hf ρ hρ
  have hl := VDerive.powLength_le_powSize ρ
  obtain ⟨e, hρe⟩ : ∃ e, ρ.size = e + ρ.length := ⟨ρ.size - ρ.length, by omega⟩
  rw [← hd, hρe, Nat.add_sub_cancel, neg_pow]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rcases neg_one_pow_eq_or (RatFunc ℚ) e with h | h <;>
  · rw [h]
    simp only [inv_pow]
    field_simp
    ring

/-- Stanley's duality in the form `dualMap J_{κ'} = J_κ`, Stanley (1989), Corollary 3.5 (p. 86) for
`κ'`. Proof: `SymFun.stanley1989_cor_3_5_jack_duality_holds` (`JackStanleyDualityProof.lean`). -/
theorem dualMap_jackJ_transpose {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (κ : YoungDiagram) :
    dualMap (jackJ jackAlpha P κ.transpose) = jackJ jackAlpha P κ := by
  ext ρ
  have hD := stanley1989_cor_3_5_jack_duality_holds P hP κ.transpose ρ
  rw [transpose_transpose, size_transpose] at hD
  rw [coeff_dualMap, hD]
  by_cases h : coeff ρ (jackJ jackAlpha P κ.transpose) = 0
  · rw [h, map_zero, mul_zero, mul_zero]
  · rw [VDerive.size_of_coeff_ne_zero (VDerive.isHomogeneous_jackJ hP _) h, size_transpose]

/-- `⟨J_μ J_{(1^r)}, J_λ⟩_α = α^{2(|μ|+r)} ι⟨J_{μ'} J_{(r)}, J_{λ'}⟩_α`, with `ι` the automorphism
`α ↦ 1/α`. -/
theorem jackPair_rect_one_eq_invAlpha {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (μ lam : YoungDiagram) (r : ℕ) :
    jackPair jackAlpha P μ (rect 1 r) lam =
      jackAlpha ^ (2 * (μ.size + r)) *
        invAlpha (jackPair jackAlpha P μ.transpose (rect r 1) lam.transpose) := by
  unfold jackPair
  rw [← dualMap_jackJ_transpose hP μ, ← dualMap_jackJ_transpose hP (rect 1 r),
    ← dualMap_jackJ_transpose hP lam, ← map_mul, PairForm.transpose_rect]
  apply jackForm_dualMap
  intro ρ hρ
  have h1 := VDerive.isHomogeneous_jackJ hP μ.transpose
  have h2 := VDerive.isHomogeneous_jackJ hP (rect r 1)
  rw [size_transpose] at h1
  rw [PairForm.size_rect, mul_one] at h2
  exact VDerive.size_of_coeff_ne_zero (h1.mul h2) (mem_support_iff.1 hρ)

/-! ### Transposition of the diagram -/

/-- The row `i` meets `λ/μ`. -/
def RowMeets (μ lam : YoungDiagram) (i : ℕ) : Prop := ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.1 = i

namespace VDerive

theorem colMeets_transpose_iff (μ lam : YoungDiagram) (i : ℕ) :
    ColMeets μ.transpose lam.transpose i ↔ RowMeets μ lam i := by
  constructor
  · rintro ⟨c, hc, hcμ, rfl⟩
    refine ⟨c.swap, ?_, ?_, rfl⟩
    · simpa [mem_transpose] using hc
    · simpa [mem_transpose] using hcμ
  · rintro ⟨c, hc, hcμ, rfl⟩
    refine ⟨c.swap, ?_, ?_, rfl⟩
    · simpa [mem_transpose] using hc
    · simpa [mem_transpose] using hcμ

/-- The arm of the cell `(j, i)` in the conjugate `κ'` is the leg of the cell `(i, j)` in `κ`. -/
theorem arm_transpose_swap (κ : YoungDiagram) (s : ℕ × ℕ) :
    κ.transpose.arm s.swap = κ.leg s := by
  simp [arm, leg, rowLen_transpose]

/-- The leg of the cell `(j, i)` in the conjugate `κ'` is the arm of the cell `(i, j)` in `κ`. -/
theorem leg_transpose_swap (κ : YoungDiagram) (s : ℕ × ℕ) :
    κ.transpose.leg s.swap = κ.arm s := by
  simp [arm, leg, colLen_transpose]

/-- `α ι(h^*_{κ'}(s')) = h_*^κ(s)`, with `ι` the automorphism `α ↦ 1/α`, `κ'` the conjugate of `κ`
and `s'` the transposed cell. -/
theorem alpha_mul_invAlpha_jackUpper (κ : YoungDiagram) (s : ℕ × ℕ) :
    jackAlpha * invAlpha (jackUpper jackAlpha κ.transpose s.swap) = jackLower jackAlpha κ s := by
  rw [jackUpper, jackLower, arm_transpose_swap, leg_transpose_swap]
  simp only [map_add, map_mul, map_natCast, map_one, invAlpha_X]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  field_simp
  ring

theorem alpha_mul_invAlpha_jackLower (κ : YoungDiagram) (s : ℕ × ℕ) :
    jackAlpha * invAlpha (jackLower jackAlpha κ.transpose s.swap) = jackUpper jackAlpha κ s := by
  rw [jackUpper, jackLower, arm_transpose_swap, leg_transpose_swap]
  simp only [map_add, map_mul, map_natCast, map_one, invAlpha_X]
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  field_simp
  ring

theorem prod_transpose_cells (κ : YoungDiagram) (H : ℕ × ℕ → RatFunc ℚ) :
    ∏ b ∈ κ.transpose.cells, H b = ∏ s ∈ κ.cells, H s.swap := by
  refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simpa [mem_transpose] using hb
  · intro s hs
    simpa [mem_transpose] using hs
  · intro b _
    exact Prod.swap_swap b
  · intro s _
    exact Prod.swap_swap s
  · intro b _
    rw [Prod.swap_swap]

/-- `α^{|κ|} ι(Π_{b ∈ κ'} G(b)) = Π_{s ∈ κ} α ι(G(s'))`, with `s'` the transposed cell. -/
theorem pow_mul_invAlpha_prod_transpose (κ : YoungDiagram) (G : ℕ × ℕ → RatFunc ℚ) :
    jackAlpha ^ κ.size * invAlpha (∏ b ∈ κ.transpose.cells, G b) =
      ∏ s ∈ κ.cells, jackAlpha * invAlpha (G s.swap) := by
  rw [map_prod, prod_transpose_cells, Finset.prod_mul_distrib, Finset.prod_const]
  rfl

/-- `λ'/μ'` is a horizontal `r`-strip if and only if `λ/μ` is a vertical `r`-strip. -/
theorem transpose_mem_hStrips_iff (μ lam : YoungDiagram) (r : ℕ) :
    lam.transpose ∈ hStrips μ.transpose r ↔ lam ∈ vStrips μ r := by
  have hP : ∀ (κ : YoungDiagram) (d : ℕ), κ ∈ partitionsOf d ↔ κ.size = d := fun κ d =>
    Set.Finite.mem_toFinset _
  simp only [hStrips, vStrips, Finset.mem_filter, hP, size_transpose, transpose_le_iff]
  have key1 : (∀ i, lam.transpose.rowLen (i + 1) ≤ μ.transpose.rowLen i) ↔
      ∀ j i, (j, i + 1) ∈ lam → (j, i) ∈ μ := by
    simp only [rowLen_transpose, mem_iff_lt_colLen]
    constructor
    · intro h j i hj
      exact lt_of_lt_of_le hj (h i)
    · intro h i
      by_contra hlt
      push_neg at hlt
      exact lt_irrefl _ (h _ i hlt)
  have key2 : (∀ i, lam.rowLen i ≤ μ.rowLen i + 1) ↔
      ∀ j i, (j, i + 1) ∈ lam → (j, i) ∈ μ := by
    simp only [mem_iff_lt_rowLen]
    constructor
    · intro h j i hj
      have := h j
      omega
    · intro h j
      by_contra hlt
      push_neg at hlt
      have := h j (μ.rowLen j) (by omega)
      omega
  rw [key1, key2]

end VDerive

open Classical in
/-- **The Pieri rule for `J_{(1^r)}`**, from Stanley's rule for `J_{(r)}` (Stanley (1989),
Theorem 6.1) and Stanley's duality (Corollary 3.5):
`⟨J_μ J_{(1^r)}, J_λ⟩_α = Π_{b ∈ μ} X(b) Π_{b ∈ (1^r)} h_*^{(1^r)}(b) Π_{b ∈ λ} Y(b)` if `λ/μ` is a
vertical `r`-strip, and `0` otherwise, with `X(b) = h_*^μ(b)`, `Y(b) = h^*_λ(b)` if the row of `b`
meets `λ/μ`, and `X(b) = h^*_μ(b)`, `Y(b) = h_*^λ(b)` otherwise. -/
theorem jackPair_rect_one {P : YoungDiagram → SymFun (RatFunc ℚ)} (hP : IsJackP jackAlpha P)
    (μ lam : YoungDiagram) (r : ℕ) :
    jackPair jackAlpha P μ (rect 1 r) lam =
      if lam ∈ vStrips μ r then
        (∏ b ∈ μ.cells,
            if RowMeets μ lam b.1 then jackLower jackAlpha μ b else jackUpper jackAlpha μ b) *
          (∏ b ∈ (rect 1 r).cells, jackLower jackAlpha (rect 1 r) b) *
          ∏ b ∈ lam.cells,
            if RowMeets μ lam b.1 then jackUpper jackAlpha lam b else jackLower jackAlpha lam b
      else 0 := by
  rw [jackPair_rect_one_eq_invAlpha hP, stanley1989_thm_6_1_jack_pieri_one_row_holds P hP]
  by_cases hv : lam ∈ vStrips μ r
  · have hh : lam.transpose ∈ hStrips μ.transpose r :=
      (VDerive.transpose_mem_hStrips_iff μ lam r).2 hv
    rw [if_pos hh, if_pos hv]
    have hsize : lam.size = μ.size + r := by
      have hmem : lam ∈ partitionsOf (μ.size + r) ↔ lam.size = μ.size + r :=
        Set.Finite.mem_toFinset _
      exact hmem.1 (Finset.mem_filter.1 hv).1
    have hr : (rect 1 r).size = r := by rw [PairForm.size_rect, one_mul]
    have h2 : 2 * (μ.size + r) = μ.size + (rect 1 r).size + lam.size := by omega
    rw [h2, pow_add, pow_add, map_mul, map_mul, ← PairForm.transpose_rect 1 r]
    have eA := VDerive.pow_mul_invAlpha_prod_transpose μ
      (fun b => if ColMeets μ.transpose lam.transpose b.2 then
        jackUpper jackAlpha μ.transpose b else jackLower jackAlpha μ.transpose b)
    have eB := VDerive.pow_mul_invAlpha_prod_transpose (rect 1 r)
      (fun b => jackUpper jackAlpha (rect 1 r).transpose b)
    have eC := VDerive.pow_mul_invAlpha_prod_transpose lam
      (fun b => if ColMeets μ.transpose lam.transpose b.2 then
        jackLower jackAlpha lam.transpose b else jackUpper jackAlpha lam.transpose b)
    calc _ = (jackAlpha ^ μ.size * invAlpha (∏ b ∈ μ.transpose.cells,
            if ColMeets μ.transpose lam.transpose b.2 then
              jackUpper jackAlpha μ.transpose b else jackLower jackAlpha μ.transpose b)) *
          (jackAlpha ^ (rect 1 r).size * invAlpha (∏ b ∈ (rect 1 r).transpose.cells,
            jackUpper jackAlpha (rect 1 r).transpose b)) *
          (jackAlpha ^ lam.size * invAlpha (∏ b ∈ lam.transpose.cells,
            if ColMeets μ.transpose lam.transpose b.2 then
              jackLower jackAlpha lam.transpose b else jackUpper jackAlpha lam.transpose b)) := by
          ring
      _ = _ := by
          rw [eA, eB, eC]
          congr 1
          congr 1
          · refine Finset.prod_congr rfl fun s _ => ?_
            simp only [Prod.snd_swap]
            by_cases hR : RowMeets μ lam s.1
            · rw [if_pos ((VDerive.colMeets_transpose_iff μ lam s.1).2 hR), if_pos hR,
                VDerive.alpha_mul_invAlpha_jackUpper]
            · rw [if_neg (mt (VDerive.colMeets_transpose_iff μ lam s.1).1 hR), if_neg hR,
                VDerive.alpha_mul_invAlpha_jackLower]
          · exact Finset.prod_congr rfl fun s _ => VDerive.alpha_mul_invAlpha_jackUpper _ s
          · refine Finset.prod_congr rfl fun s _ => ?_
            simp only [Prod.snd_swap]
            by_cases hR : RowMeets μ lam s.1
            · rw [if_pos ((VDerive.colMeets_transpose_iff μ lam s.1).2 hR), if_pos hR,
                VDerive.alpha_mul_invAlpha_jackLower]
            · rw [if_neg (mt (VDerive.colMeets_transpose_iff μ lam s.1).1 hR), if_neg hR,
                VDerive.alpha_mul_invAlpha_jackUpper]
  · have hh : lam.transpose ∉ hStrips μ.transpose r :=
      mt (VDerive.transpose_mem_hStrips_iff μ lam r).1 hv
    rw [if_neg hh, if_neg hv, map_zero, mul_zero]

/-! ### Comparison with `ψ'_{λ/μ}` -/

namespace VDerive

theorem rowLen_eq_of_not_rowMeets {μ lam : YoungDiagram} (hle : μ ≤ lam) {i : ℕ}
    (h : ¬ RowMeets μ lam i) : μ.rowLen i = lam.rowLen i := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push_neg at hlt
    have hm : (i, lam.rowLen i) ∈ μ := mem_iff_lt_rowLen.2 hlt
    have hl : (i, lam.rowLen i) ∈ lam := hle hm
    exact lt_irrefl _ (mem_iff_lt_rowLen.1 hl)
  · by_contra hlt
    push_neg at hlt
    refine h ⟨(i, μ.rowLen i), ?_, ?_, rfl⟩
    · rw [mem_cells]
      exact mem_iff_lt_rowLen.2 hlt
    · rw [mem_cells, mem_iff_lt_rowLen]
      exact lt_irrefl _

theorem colLen_eq_of_not_colMeets {μ lam : YoungDiagram} (hle : μ ≤ lam) {j : ℕ}
    (h : ¬ ColMeets μ lam j) : μ.colLen j = lam.colLen j := by
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push_neg at hlt
    have hm : (lam.colLen j, j) ∈ μ := mem_iff_lt_colLen.2 hlt
    have hl : (lam.colLen j, j) ∈ lam := hle hm
    exact lt_irrefl _ (mem_iff_lt_colLen.1 hl)
  · by_contra hlt
    push_neg at hlt
    refine h ⟨(μ.colLen j, j), ?_, ?_, rfl⟩
    · rw [mem_cells]
      exact mem_iff_lt_colLen.2 hlt
    · rw [mem_cells, mem_iff_lt_colLen]
      exact lt_irrefl _

end VDerive

open Classical in
/-- On `μ ⊆ λ` the diagram of `jackPair_rect_one` equals `c_{(1^r)}(α) c_μ(α) c'_λ(α) ψ'_{λ/μ}(α)`.
The two diagrams differ only at the boxes `s ∈ μ` whose row and column both miss `λ/μ`, where
the arm and the leg of `s` are the same in `μ` and in `λ`. -/
theorem jackPair_rect_one_eq_vPieri (μ lam : YoungDiagram) (r : ℕ) (hle : μ ≤ lam) :
    (∏ b ∈ μ.cells,
        if RowMeets μ lam b.1 then jackLower jackAlpha μ b else jackUpper jackAlpha μ b) *
      (∏ b ∈ (rect 1 r).cells, jackLower jackAlpha (rect 1 r) b) *
      (∏ b ∈ lam.cells,
        if RowMeets μ lam b.1 then jackUpper jackAlpha lam b else jackLower jackAlpha lam b) =
      jackC jackAlpha (rect 1 r) *
        (jackC jackAlpha μ * jackCU jackAlpha lam * jackVPieriCoeff jackAlpha μ lam) := by
  rw [jackC_mul_jackCU_mul_vPieri μ lam hle, jackC]
  have hsub : μ.cells ⊆ lam.cells := cells_subset_iff.2 hle
  rw [← Finset.prod_sdiff hsub, ← Finset.prod_sdiff hsub (f := fun s =>
    if s ∈ colNotRow μ lam then jackLower jackAlpha lam s else jackUpper jackAlpha lam s)]
  have hD : ∏ s ∈ lam.cells \ μ.cells,
      (if RowMeets μ lam s.1 then jackUpper jackAlpha lam s else jackLower jackAlpha lam s) =
      ∏ s ∈ lam.cells \ μ.cells,
      (if s ∈ colNotRow μ lam then jackLower jackAlpha lam s else jackUpper jackAlpha lam s) := by
    refine Finset.prod_congr rfl fun s hs => ?_
    obtain ⟨hsl, hsμ⟩ := Finset.mem_sdiff.1 hs
    have hR : RowMeets μ lam s.1 := ⟨s, hsl, hsμ, rfl⟩
    have hC : s ∉ colNotRow μ lam := fun h => ((Finset.mem_filter.1 h).2.2) hR
    rw [if_pos hR, if_neg hC]
  have hM : ∏ s ∈ μ.cells,
      ((if RowMeets μ lam s.1 then jackLower jackAlpha μ s else jackUpper jackAlpha μ s) *
        (if RowMeets μ lam s.1 then jackUpper jackAlpha lam s else jackLower jackAlpha lam s)) =
      ∏ s ∈ μ.cells,
      ((if s ∈ colNotRow μ lam then jackUpper jackAlpha μ s else jackLower jackAlpha μ s) *
        (if s ∈ colNotRow μ lam then jackLower jackAlpha lam s
          else jackUpper jackAlpha lam s)) := by
    refine Finset.prod_congr rfl fun s hs => ?_
    have hsl : s ∈ lam.cells := hsub hs
    by_cases hR : RowMeets μ lam s.1
    · have hC : s ∉ colNotRow μ lam := fun h => ((Finset.mem_filter.1 h).2.2) hR
      rw [if_pos hR, if_pos hR, if_neg hC, if_neg hC]
    · by_cases hc : ColMeets μ lam s.2
      · have hC : s ∈ colNotRow μ lam := Finset.mem_filter.2 ⟨hsl, hc, hR⟩
        rw [if_neg hR, if_neg hR, if_pos hC, if_pos hC]
      · have hC : s ∉ colNotRow μ lam := fun h => hc (Finset.mem_filter.1 h).2.1
        rw [if_neg hR, if_neg hR, if_neg hC, if_neg hC]
        have harm : μ.arm s = lam.arm s := by
          rw [arm, arm, VDerive.rowLen_eq_of_not_rowMeets hle hR]
        have hleg : μ.leg s = lam.leg s := by
          rw [leg, leg, VDerive.colLen_eq_of_not_colMeets hle hc]
        rw [jackUpper, jackLower, jackUpper, jackLower, harm, hleg]
        ring
  rw [Finset.prod_mul_distrib] at hM hM
  rw [hD]
  calc _ = (∏ b ∈ rect 1 r |>.cells, jackLower jackAlpha (rect 1 r) b) *
        (∏ s ∈ lam.cells \ μ.cells,
          (if s ∈ colNotRow μ lam then jackLower jackAlpha lam s else jackUpper jackAlpha lam s)) *
        ((∏ s ∈ μ.cells,
          (if RowMeets μ lam s.1 then jackLower jackAlpha μ s else jackUpper jackAlpha μ s)) *
        ∏ s ∈ μ.cells,
          (if RowMeets μ lam s.1 then jackUpper jackAlpha lam s
            else jackLower jackAlpha lam s)) := by ring
    _ = _ := by rw [hM]; ring

/-! ### The vertical Pieri formula -/

namespace VDerive

/-- `⟨J_μ J_{(1^r)}, J_λ⟩_α = c_μ(α) c_{(1^r)}(α) c_λ(α) ⟨P_μ e_r, P_λ⟩_α`. -/
theorem jackPair_rect_one_eq_mul {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (μ lam : YoungDiagram) (r : ℕ) :
    jackPair jackAlpha P μ (rect 1 r) lam =
      jackC jackAlpha μ * jackC jackAlpha (rect 1 r) * jackC jackAlpha lam *
        jackForm jackAlpha (P μ * eFun r) (P lam) := by
  simp only [jackPair, jackJ, jackForm]
  rw [macdonald1995_vi_sec_10_jack_p_one_column_eq_e hP r, smul_mul_assoc, mul_smul_comm, smul_smul,
    diagForm_smul_right, diagForm_comm, diagForm_smul_right, diagForm_comm]
  ring

end VDerive

end SymFun

open SymFun in
/-- Proof of `knop_sahi1996_thm_6_3_jack_vertical_pieri` (`JackPieri.lean`), the vertical Pieri
formula `P_μ e_r = Σ_λ ψ'_{λ/μ}(α) P_λ`, from Stanley's Pieri rule (Theorem 6.1) and duality
(Corollary 3.5) instead of the Jack limit. -/
theorem knop_sahi1996_thm_6_3_jack_vertical_pieri_of_stanley_pieri : knop_sahi1996_thm_6_3_jack_vertical_pieri := by
  intro P hP μ r _
  classical
  haveI : CharZero (RatFunc ℚ) := algebraRat.charZero _
  set d := μ.size + r with hd
  have hf : SymFun.IsHomogeneous (P μ * eFun r) d :=
    (hP.homogeneous μ).mul (isHomogeneous_eFun r)
  obtain ⟨c, hc⟩ := exists_eq_sum_of_triangular (d := d) P
    (fun σ hσ => hσ ▸ hP.homogeneous σ) (fun σ hσ => hσ ▸ hP.monic σ)
    (fun σ ν hσ hν hne => hP.triangular σ ν (hσ ▸ hν) (hσ ▸ hne)) hf
  -- the coefficient `c λ` from the orthogonality of the `P_λ`
  have hcoef : ∀ lam ∈ partitionsOf d,
      jackForm jackAlpha (P μ * eFun r) (P lam) = c lam * jackForm jackAlpha (P lam) (P lam) := by
    intro lam hlam
    rw [jackForm, diagForm_comm, ← jackForm, hc, jackForm, VDerive.diagForm_sum_right,
      Finset.sum_eq_single lam]
    · rw [diagForm_smul_right]
      rfl
    · intro σ _ hσ
      rw [diagForm_smul_right]
      have := hP.orthogonal lam σ (Ne.symm hσ)
      rw [jackForm] at this
      rw [this, mul_zero]
    · intro h
      exact absurd hlam h
  have hN : ∀ lam, jackForm jackAlpha (P lam) (P lam) ≠ 0 := fun lam => by
    rw [jackForm_P_self hP]
    exact div_ne_zero (VDerive.jackCU_ne_zero lam) (VDerive.jackC_ne_zero lam)
  have hval : ∀ lam ∈ partitionsOf d,
      c lam = if lam ∈ vStrips μ r then jackVPieriCoeff jackAlpha μ lam else 0 := by
    intro lam hlam
    have h1 := hcoef lam hlam
    have h2 := VDerive.jackPair_rect_one_eq_mul hP μ lam r
    rw [jackPair_rect_one hP] at h2
    have hcμ := VDerive.jackC_ne_zero μ
    have hcr := VDerive.jackC_ne_zero (rect 1 r)
    have hcl := VDerive.jackC_ne_zero lam
    split_ifs at h2 ⊢ with hv
    · have hle : μ ≤ lam := (Finset.mem_filter.1 hv).2.1
      rw [jackPair_rect_one_eq_vPieri μ lam r hle, h1] at h2
      rw [jackForm_P_self hP] at h2
      have hcu := VDerive.jackCU_ne_zero lam
      have h3 : jackC jackAlpha μ * jackC jackAlpha (rect 1 r) * jackC jackAlpha lam *
          (c lam * (jackCU jackAlpha lam / jackC jackAlpha lam)) =
          jackC jackAlpha μ * jackC jackAlpha (rect 1 r) * jackCU jackAlpha lam * c lam := by
        field_simp
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hcμ hcr) hcu)
      rw [← h3, ← h2]
      ring
    · rw [h1] at h2
      have h3 : c lam * jackForm jackAlpha (P lam) (P lam) = 0 := by
        have := h2.symm
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (mul_ne_zero (mul_ne_zero hcμ hcr) hcl)
        · exact h
      exact (mul_eq_zero.1 h3).resolve_right (hN lam)
  rw [hc, vStrips, Finset.sum_filter]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  rw [hval lam hlam]
  have hiff : lam ∈ vStrips μ r ↔ (μ ≤ lam ∧ ∀ i, lam.rowLen i ≤ μ.rowLen i + 1) := by
    rw [vStrips, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hlam, h⟩⟩
  by_cases hv : lam ∈ vStrips μ r
  · rw [if_pos hv, if_pos (hiff.1 hv)]
  · rw [if_neg hv, if_neg (mt hiff.2 hv), zero_smul]

end
