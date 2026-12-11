import StanleyConj.Jack
import StanleyConj.MWPairFormProof

/-!
# The vertical Pieri formula for Jack symmetric functions

For `μ ⊆ λ` with `λ/μ` a vertical strip, Macdonald's coefficient `ψ'_{λ/μ}` (VI (6.24)(iv)) at the
Jack limit is `ψ'_{λ/μ}(α) = Π_{s ∈ C_{λ/μ} - R_{λ/μ}} b_λ(s) / b_μ(s)`, where `C_{λ/μ}` (resp.
`R_{λ/μ}`) is the union of the columns (resp. rows) that meet `λ/μ`, and
`b_σ(s) = (α a_σ(s) + l_σ(s) + 1) / (α a_σ(s) + l_σ(s) + α)` for `s ∈ σ`, `b_σ(s) = 1` otherwise
(Macdonald VI (10.10)). In the notation of `Jack.lean`, `b_σ(s) = h_*^σ(s) / h^*_σ(s)`, the lower
hook over the upper hook.

* `SymFun.jackBox α σ s` is `b_σ(s)`; `SymFun.colNotRow μ λ` is `C_{λ/μ} - R_{λ/μ}`;
  `SymFun.jackVPieriCoeff α μ λ` is `ψ'_{λ/μ}(α)`; `SymFun.jackCU α λ` is `c'_λ(α)`, the product of
  the upper hooks (Macdonald VI (10.21)).
* `knop_sahi1996_thm_6_3_jack_vertical_pieri` is the vertical Pieri formula
  `P_μ e_r = Σ_λ ψ'_{λ/μ}(α) P_λ`, the sum over the `λ ⊇ μ` with `λ/μ` a vertical `r`-strip.
  It is the Jack case of Macdonald VI (6.24)(iv), and Knop and Sahi, Theorem 6.3, state it.
  It is proved as `knop_sahi1996_thm_6_3_jack_vertical_pieri_holds` in `JackLimitMain.lean`, as the
  residue of Macdonald's at the Jack limit. A second proof, from
  Stanley's horizontal Pieri rule and Stanley's duality (both proved, in
  `JackStanleyPieriProof.lean` and `JackStanleyDualityProof.lean`), is
  `knop_sahi1996_thm_6_3_jack_vertical_pieri_of_stanley_pieri` in `JackVPieriDerive.lean`.

General lemmas (no hypothesis on `ν`):
* `SymFun.macdonald1995_vi_sec_10_jack_p_one_column_eq_e`: `P_{(1^r)} = e_r` (Macdonald VI §10,
  p. 380).
* `SymFun.jackForm_P_self` (in `JackLimitMain.lean`): `⟨P_λ, P_λ⟩_α = c'_λ(α) / c_λ(α)`.
* `SymFun.jackForm_mul_eFun`: from `knop_sahi1996_thm_6_3_jack_vertical_pieri`,
  `⟨P_μ e_r, P_λ⟩_α = ψ'_{λ/μ}(α) ⟨P_λ, P_λ⟩_α` if `λ/μ` is a vertical `r`-strip, and `0` otherwise.
* `SymFun.jackC_mul_jackCU_mul_vPieri`: the value of `⟨J_μ e_r, J_λ⟩_α` as the value of a Stanley
  diagram, as in staircase.tex, Theorem 3.3.

**Sources.**
* I. G. Macdonald, *Symmetric functions and Hall polynomials*, 2nd ed. (1995): VI (6.24)(iv),
  pp. 340–341, VI (10.10), p. 379, VI §10, p. 380 (`P_{(1^r)} = e_r`), VI (10.21), p. 381.
* F. Knop, S. Sahi, IMRN 1996, no. 10, 473–486: Theorem 6.3, p. 484.
* staircase.tex (file of 5 December 2026), Theorem 3.3, which states Macdonald's rule together with
  the Stanley diagram of the value of `g_T`.
-/

open YoungDiagram

noncomputable section

namespace SymFun

variable {F : Type*} [Field F]

/-- `b_σ(s)` of Macdonald VI (10.10) (p. 379): the lower hook over the upper hook for `s ∈ σ`, and
`1` for `s ∉ σ`. -/
def jackBox (α : F) (σ : YoungDiagram) (s : ℕ × ℕ) : F :=
  if s ∈ σ.cells then jackLower α σ s / jackUpper α σ s else 1

/-- `C_{λ/μ} - R_{λ/μ}` of Macdonald VI (6.24): the cells of `λ` in a column that meets `λ/μ` and a
row that does not meet `λ/μ`. -/
def colNotRow (μ lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  lam.cells.filter fun s => (∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.2 = s.2) ∧
    ¬ ∃ c ∈ lam.cells, c ∉ μ.cells ∧ c.1 = s.1

/-- `ψ'_{λ/μ}(α)`: Macdonald VI (6.24)(iv) at the Jack limit (VI (10.10)), the product of
`b_λ(s) / b_μ(s)` over `C_{λ/μ} - R_{λ/μ}`. -/
def jackVPieriCoeff (α : F) (μ lam : YoungDiagram) : F :=
  ∏ s ∈ colNotRow μ lam, jackBox α lam s / jackBox α μ s

/-- `c'_λ(α) = Π_{c ∈ λ} (l(c) + (a(c) + 1) α)`, the product of the upper hooks (Macdonald
VI (10.21)). -/
def jackCU (α : F) (lam : YoungDiagram) : F := ∏ c ∈ lam.cells, jackUpper α lam c

end SymFun

/-- **The vertical Pieri formula for Jack symmetric functions**: for `r ≥ 1`,
`P_μ e_r = Σ_λ ψ'_{λ/μ}(α) P_λ`, the sum over the `λ ⊇ μ` with `λ/μ` a vertical `r`-strip
(`SymFun.vStrips μ r`). The Jack case of Macdonald VI (6.24)(iv) (pp. 340–341), with `b` of VI
(10.10). Knop and Sahi, Theorem 6.3 (p. 484), state it for Jack polynomials in `n` variables. -/
def knop_sahi1996_thm_6_3_jack_vertical_pieri : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), SymFun.IsJackP jackAlpha P →
  ∀ (μ : YoungDiagram) (r : ℕ), 1 ≤ r →
    P μ * SymFun.eFun r = ∑ lam ∈ SymFun.vStrips μ r, SymFun.jackVPieriCoeff jackAlpha μ lam • P lam

namespace SymFun

variable {F : Type*} [Field F]

/-! ### Helpers -/

section Helpers

open MvPolynomial

/-- The cells of the column `(1^n)` are the `(i, 0)` with `i < n`. -/
theorem mem_rect_one_iff (n : ℕ) (c : ℕ × ℕ) : c ∈ rect 1 n ↔ c.1 < n ∧ c.2 = 0 := by
  rw [show c = (c.1, c.2) from rfl, mem_iff_lt_rowLen, rowLen_rect]
  split_ifs with h <;> simp [h]

/-- The column `(1^n)` has `n` cells in column `0`. -/
theorem colLen_zero_rect_one (n : ℕ) : (rect 1 n).colLen 0 = n := by
  rw [← rowLen_transpose, PairForm.transpose_rect, rowLen_rect, if_pos Nat.one_pos]

/-- A partition whose first row has length at most `1` is the column `(1^ℓ)`. -/
theorem eq_rect_one_of_rowLen_zero_le_one {μ : YoungDiagram} (h : μ.rowLen 0 ≤ 1) :
    μ = rect 1 μ.length := by
  ext ⟨i, j⟩
  show (i, j) ∈ μ ↔ (i, j) ∈ rect 1 μ.length
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, rowLen_rect]
  have hle : μ.rowLen i ≤ 1 := (μ.rowLen_anti 0 i (Nat.zero_le i)).trans h
  have hpos : 0 < μ.rowLen i ↔ i < μ.length := by
    rw [← mem_iff_lt_rowLen, YoungDiagram.length, mem_iff_lt_colLen]
  split_ifs with hi
  · have := hpos.2 hi
    omega
  · have : ¬ 0 < μ.rowLen i := fun h' => hi (hpos.1 h')
    omega

/-- In `N` variables, `e_N(x_1, …, x_N) = x_1 ⋯ x_N`. -/
theorem esymm_card_eq_monomial (N : ℕ) :
    esymm (Fin N) F N = monomial (∑ i : Fin N, Finsupp.single i 1) 1 := by
  rw [esymm_eq_sum_monomial]
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  rw [Finset.card_fin] at h
  rw [h, Finset.sum_singleton]

/-- In characteristic `p > 0`, every monomial of `toPoly p f`, for `f` homogeneous of degree `p`,
has an exponent at least `2`: `p_k` with `k ≥ 2` has only such monomials, and
`p_1^p = x_1^p + ⋯ + x_p^p`. -/
theorem toPoly_support_sq {p : ℕ} (hp : p.Prime) [CharP F p] {f : SymFun F}
    (hf : IsHomogeneous f p) : ∀ e ∈ (toPoly p f).support, ∃ i, 2 ≤ e i := by
  classical
  let Q : MvPolynomial (Fin p) F → Prop := fun g => ∀ e ∈ g.support, ∃ i, 2 ≤ e i
  have hadd : ∀ a b, Q a → Q b → Q (a + b) := fun a b ha hb e he => by
    rcases Finset.mem_union.1 (support_add he) with h | h
    · exact ha e h
    · exact hb e h
  have hzero : Q 0 := fun e he => by simp at he
  have hmul : ∀ a b, Q a → Q (a * b) := fun a b ha e he => by
    obtain ⟨y, hy, z, _, rfl⟩ := Finset.mem_add.1 (support_mul a b he)
    obtain ⟨i, hi⟩ := ha y hy
    exact ⟨i, by rw [Finsupp.add_apply]; omega⟩
  have hsum : ∀ (s : Finset (Fin p)) (g : Fin p → MvPolynomial (Fin p) F),
      (∀ i ∈ s, Q (g i)) → Q (∑ i ∈ s, g i) := fun s g hg =>
    Finset.sum_induction g Q hadd hzero hg
  have hXpow : ∀ (i : Fin p) (k : ℕ), 2 ≤ k → Q ((X i : MvPolynomial (Fin p) F) ^ k) := by
    intro i k hk e he
    rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at he
    subst he
    exact ⟨i, by rw [Finsupp.single_eq_same]; exact hk⟩
  have hpsum : ∀ k : ℕ, 2 ≤ k → Q (psum (Fin p) F k) := fun k hk =>
    hsum _ _ fun i _ => hXpow i k hk
  have hpow : ∀ (a : MvPolynomial (Fin p) F) (n : ℕ), 0 < n → Q a → Q (a ^ n) := by
    intro a n hn ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
    rw [zero_add, pow_succ']
    exact hmul _ _ ha
  rw [f.as_sum, map_sum]
  refine Finset.sum_induction _ Q hadd hzero fun ρ hρ => ?_
  have hw : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = p := hf (mem_support_iff.1 hρ)
  rw [toPoly, aeval_monomial, mul_comm]
  refine hmul _ _ ?_
  by_cases hbig : ∃ k ∈ ρ.support, 2 ≤ (k : ℕ)
  · obtain ⟨k, hk, hk2⟩ := hbig
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hk]
    exact hmul _ _ (hpow _ _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hk)) (hpsum _ hk2))
  · push_neg at hbig
    have hsub : ρ.support ⊆ {1} := by
      intro k hk
      rw [Finset.mem_singleton]
      exact PNat.coe_eq_one_iff.1 (le_antisymm (Nat.lt_succ_iff.1 (hbig k hk)) k.pos)
    have hw' : Finsupp.weight (fun k : ℕ+ => (k : ℕ)) ρ = ρ 1 := by
      rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]
      simp
    haveI : CharP (MvPolynomial (Fin p) F) p :=
      charP_of_injective_algebraMap
        (by rw [MvPolynomial.algebraMap_eq]; exact MvPolynomial.C_injective _ _) p
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _), Finset.prod_singleton,
      ← hw', hw, PNat.one_coe, psum, sum_pow_char]
    exact hsum _ _ fun i _ => by
      rw [pow_one]
      exact hXpow i p hp.two_le

/-- A family with `IsOrthoTriangular` exists only in characteristic `0`: in characteristic
`p > 0` the coefficient of `x_1 ⋯ x_p` in `toPoly p f` is `0` for every homogeneous `f` of
degree `p` (`toPoly_support_sq`), so `P_{(1^p)}` is not monic. -/
theorem IsOrthoTriangular.charZero {form : SymFun F → SymFun F → F}
    {P : YoungDiagram → SymFun F} (hP : IsOrthoTriangular form P) : CharZero F := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · exfalso
    have hsize : (rect 1 p).size = p := by rw [PairForm.size_rect, one_mul]
    have hm := hP.monic (rect 1 p)
    have hhom := hP.homogeneous (rect 1 p)
    rw [hsize] at hm hhom
    obtain ⟨i, hi⟩ := toPoly_support_sq hprime hhom (expVec (rect 1 p) p) (by
        rw [mem_support_iff]
        change monCoeff p (rect 1 p) (P (rect 1 p)) ≠ 0
        rw [hm]
        exact one_ne_zero)
    simp [expVec, rowLen_rect, i.isLt] at hi
  · exact CharP.charP_to_charZero F

/-- `a + b α ≠ 0` in `ℚ(α)` for natural numbers `a`, `b`, not both `0`. -/
theorem natCast_add_natCast_mul_alpha_ne_zero (a b : ℕ) (h : a ≠ 0 ∨ b ≠ 0) :
    ((a : RatFunc ℚ) + (b : RatFunc ℚ) * jackAlpha) ≠ 0 := by
  have e : ((a : RatFunc ℚ) + (b : RatFunc ℚ) * RatFunc.X) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        ((a : Polynomial ℚ) + (b : Polynomial ℚ) * Polynomial.X) := by
    simp [RatFunc.algebraMap_X]
  rw [jackAlpha, e]
  intro h0
  have h1 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 h0
  have c0 := congrArg (Polynomial.coeff · 0) h1
  have c1 := congrArg (Polynomial.coeff · 1) h1
  simp at c0 c1
  omega

/-- The upper hook `h^*_λ(s)` is a nonzero element of `ℚ(α)`. -/
theorem jackUpper_alpha_ne_zero (lam : YoungDiagram) (s : ℕ × ℕ) :
    jackUpper jackAlpha lam s ≠ 0 := by
  have h := natCast_add_natCast_mul_alpha_ne_zero (lam.leg s) (lam.arm s + 1)
    (Or.inr (Nat.succ_ne_zero _))
  unfold jackUpper
  push_cast at h
  exact h

/-- The lower hook `h_*^λ(s)` is a nonzero element of `ℚ(α)`. -/
theorem jackLower_alpha_ne_zero (lam : YoungDiagram) (s : ℕ × ℕ) :
    jackLower jackAlpha lam s ≠ 0 := by
  have h := natCast_add_natCast_mul_alpha_ne_zero (lam.leg s + 1) (lam.arm s)
    (Or.inl (Nat.succ_ne_zero _))
  unfold jackLower
  push_cast at h
  exact h

/-- The product of the lower hooks `c_λ(α) = Π_{c ∈ λ} (a(c) α + l(c) + 1)` is nonzero in
`ℚ(α)`. -/
theorem jackC_alpha_ne_zero (lam : YoungDiagram) : jackC jackAlpha lam ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun s _ => jackLower_alpha_ne_zero lam s

/-- A cell of `C_{λ/μ} - R_{λ/μ}` is a cell of `λ` and of `μ`: its row does not meet `λ/μ`. -/
theorem mem_of_mem_colNotRow {μ lam : YoungDiagram} {s : ℕ × ℕ} (hs : s ∈ colNotRow μ lam) :
    s ∈ μ.cells ∧ s ∈ lam.cells := by
  rw [colNotRow, Finset.mem_filter] at hs
  obtain ⟨hlam, _, hrow⟩ := hs
  refine ⟨?_, hlam⟩
  by_contra hμ
  exact hrow ⟨s, hlam, hμ, rfl⟩

end Helpers

/-- For every family satisfying `IsOrthoTriangular`, the column `(1^r)` indexes `e_r`. It is
the least partition of `r` in dominance order, so monic triangularity gives
`P_{(1^r)} = m_{(1^r)} = e_r`.

This extends the argument for Macdonald polynomials in I. G. Macdonald, [*Symmetric Functions
and Hall Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed.
(1995), VI (4.8), p. 323, to an arbitrary form. -/
theorem IsOrthoTriangular.one_column_eq_e {form : SymFun F → SymFun F → F} {P : YoungDiagram → SymFun F}
    (hP : IsOrthoTriangular form P) (r : ℕ) : P (rect 1 r) = eFun r := by
  haveI : CharZero F := IsOrthoTriangular.charZero hP
  classical
  have hsize : (rect 1 r).size = r := by rw [PairForm.size_rect, one_mul]
  have hlen : (rect 1 r).length ≤ r := by
    have := YoungDiagram.length_le_size (rect 1 r)
    rwa [hsize] at this
  have hhomP := hP.homogeneous (rect 1 r)
  rw [hsize] at hhomP
  have hsub : IsHomogeneous (P (rect 1 r) - eFun r) r :=
    (MvPolynomial.weightedHomogeneousSubmodule F (fun k : ℕ+ => (k : ℕ)) r).sub_mem hhomP
      (isHomogeneous_eFun r)
  refine sub_eq_zero.1 (eq_zero_of_monCoeff hsub fun μ hμ => ?_)
  have hall : expVec (rect 1 r) r = ∑ i : Fin r, Finsupp.single i 1 := by
    ext i
    simp [expVec, rowLen_rect, i.isLt, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have he : monCoeff r μ (eFun r : SymFun F) = if μ = rect 1 r then 1 else 0 := by
    rw [monCoeff, toPoly_eFun, esymm_card_eq_monomial, MvPolynomial.coeff_monomial, ← hall]
    by_cases h : μ = rect 1 r
    · rw [if_pos (by rw [h]), if_pos h]
    · rw [if_neg (fun h' => h (expVec_injOn hμ hlen h'.symm)), if_neg h]
  have hPc : monCoeff r μ (P (rect 1 r)) = if μ = rect 1 r then 1 else 0 := by
    by_cases h : μ = rect 1 r
    · rw [if_pos h, h]
      have := hP.monic (rect 1 r)
      rwa [hsize] at this
    · rw [if_neg h]
      by_contra hne
      have hdom := hP.triangular (rect 1 r) μ (by rw [hsize]; exact hμ)
        (by rw [hsize]; exact hne)
      have h0 := hdom.2 1
      simp only [Finset.sum_range_one, rowLen_rect] at h0
      have h1 : μ.rowLen 0 ≤ 1 := by split_ifs at h0 <;> omega
      have hμeq := eq_rect_one_of_rowLen_zero_le_one h1
      have hs := congrArg YoungDiagram.size hμeq
      rw [PairForm.size_rect, one_mul, hdom.1, hsize] at hs
      exact h (hμeq.trans (by rw [← hs]))
  rw [monCoeff_sub, he, hPc, sub_self]

/-- For every `IsJackP α P` and every `r`, the Jack polynomial `P_{(1^r)}` equals `e_r`. I. G.
Macdonald, [*Symmetric Functions and Hall
Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf), 2nd ed. (1995), VI
§10, p. 380, gives this unnumbered identity. It follows here by applying
`IsOrthoTriangular.one_column_eq_e` to the Jack scalar product. -/
theorem macdonald1995_vi_sec_10_jack_p_one_column_eq_e {α : F} {P : YoungDiagram → SymFun F} (hP : IsJackP α P) (r : ℕ) :
    P (rect 1 r) = eFun r :=
  IsOrthoTriangular.one_column_eq_e hP r

/-- **The vertical Pieri coefficient as a Stanley diagram**: for `μ ⊆ λ`,
`c_μ(α) c'_λ(α) ψ'_{λ/μ}(α) = Π_{s ∈ μ} X(s) Π_{s ∈ λ} Y(s)`, with `X(s) = h^*_μ(s)` (upper) and
`Y(s) = h_*^λ(s)` (lower) for `s ∈ C_{λ/μ} - R_{λ/μ}`, and `X(s) = h_*^μ(s)`, `Y(s) = h^*_λ(s)`
otherwise. For a vertical strip this is `⟨J_μ e_r, J_λ⟩_α` (`jackForm_mul_eFun`, `jackForm_P_self`).
It is the identity in the proof of staircase.tex, Theorem 3.3. -/
theorem jackC_mul_jackCU_mul_vPieri (μ lam : YoungDiagram) (hle : μ ≤ lam) :
    jackC jackAlpha μ * jackCU jackAlpha lam * jackVPieriCoeff jackAlpha μ lam =
      (∏ s ∈ μ.cells,
          if s ∈ colNotRow μ lam then jackUpper jackAlpha μ s else jackLower jackAlpha μ s) *
        ∏ s ∈ lam.cells,
          if s ∈ colNotRow μ lam then jackLower jackAlpha lam s else jackUpper jackAlpha lam s := by
  -- `μ ≤ λ` is not used: a cell of `colNotRow μ λ` lies in `μ` (`mem_of_mem_colNotRow`).
  have _ : μ ≤ lam := hle
  classical
  set X := colNotRow μ lam with hX
  have hXμ : μ.cells.filter (· ∈ X) = X := by
    ext s
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_of_mem_colNotRow h).1, h⟩⟩
  have hXlam : lam.cells.filter (· ∈ X) = X := by
    ext s
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_of_mem_colNotRow h).2, h⟩⟩
  rw [Finset.prod_ite, Finset.prod_ite, hXμ, hXlam, jackC, jackCU,
    ← Finset.prod_filter_mul_prod_filter_not μ.cells (· ∈ X),
    ← Finset.prod_filter_mul_prod_filter_not lam.cells (· ∈ X), hXμ, hXlam, jackVPieriCoeff]
  have key : (∏ s ∈ X, jackLower jackAlpha μ s) * (∏ s ∈ X, jackUpper jackAlpha lam s) *
      ∏ s ∈ X, jackBox jackAlpha lam s / jackBox jackAlpha μ s =
      (∏ s ∈ X, jackUpper jackAlpha μ s) * ∏ s ∈ X, jackLower jackAlpha lam s := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs => ?_
    obtain ⟨hsμ, hslam⟩ := mem_of_mem_colNotRow hs
    rw [jackBox, if_pos hslam, jackBox, if_pos hsμ]
    have h1 := jackUpper_alpha_ne_zero μ s
    have h2 := jackLower_alpha_ne_zero μ s
    have h3 := jackUpper_alpha_ne_zero lam s
    field_simp
  linear_combination
    (∏ s ∈ μ.cells.filter (fun s => ¬ s ∈ X), jackLower jackAlpha μ s) *
      (∏ s ∈ lam.cells.filter (fun s => ¬ s ∈ X), jackUpper jackAlpha lam s) * key

open Classical in
/-- Assume the vertical Pieri formula `knop_sahi1996_thm_6_3_jack_vertical_pieri`. For a Jack family `P` over `ℚ(α)` and
`r ≥ 1`, `⟨P_μ e_r, P_λ⟩_α = ψ'_{λ/μ}(α) ⟨P_λ, P_λ⟩_α` if `λ/μ` is a vertical `r`-strip, and `0`
otherwise. -/
theorem jackForm_mul_eFun (hPi : knop_sahi1996_thm_6_3_jack_vertical_pieri) {P : YoungDiagram → SymFun (RatFunc ℚ)}
    (hP : IsJackP jackAlpha P) (μ lam : YoungDiagram) (r : ℕ) (hr : 1 ≤ r) :
    jackForm jackAlpha (P μ * eFun r) (P lam) =
      if lam ∈ vStrips μ r then
        jackVPieriCoeff jackAlpha μ lam * jackForm jackAlpha (P lam) (P lam)
      else 0 := by
  have horth : ∀ κ, κ ≠ lam → diagForm (jackWeight jackAlpha) (P κ) (P lam) = 0 :=
    fun κ hκ => hP.orthogonal κ lam hκ
  rw [hPi P hP μ r hr]
  unfold jackForm
  rw [diagForm_sum_smul_left]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem lam h fun κ _ hκ => by rw [horth κ hκ, mul_zero]
  · exact Finset.sum_eq_zero fun κ hκ => by rw [horth κ (fun h' => h (h' ▸ hκ)), mul_zero]

end SymFun

end
