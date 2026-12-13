import StanleyConj.S6Wedge
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Standard monomials on the affine cone over Gr(3,6)

Use the three-subsets and increasing triples from `UnionCorr.S6`. The variable
at a triple is the minor itself, without the signs used on the matrix chart.
Lexicographic order on the entries of the generic matrix distinguishes products
of minors whose triples form a chain. This gives independence in every degree.
-/

noncomputable section

open MvPolynomial Geo UnionCorr.S6 MonomialOrder
open scoped MonomialOrder

namespace Gr36

/-- The twenty coordinates, indexed as in `UnionCorr.S6.plSet`. -/
abbrev Col := UnionCorr.YCoord 3

/-- Polynomial ring on the twenty unsigned Plücker coordinates over ℂ. -/
abbrev R := MvPolynomial Col ℂ

/-- Plücker exponents. -/
abbrev Exp := Col →₀ ℕ

/-- Matrix entries are ordered by vector first and then by label. -/
abbrev Entry := Fin 3 ×ₗ Fin 6

/-- Polynomial ring on the entries of three generic vectors in ℂ⁶. -/
abbrev S := MvPolynomial Entry ℂ

/-- Product of three entries, one from each vector. -/
def term (a b c : Fin 6) : S :=
  X (toLex (0, a)) * X (toLex (1, b)) * X (toLex (2, c))

/-- Determinant with the three selected labels in the given order. -/
def bracket (a b c : Fin 6) : S :=
  term a b c - term a c b - term b a c + term b c a + term c a b - term c b a

/-- The increasing minor indexed by a Plücker coordinate. -/
def minor (i : Col) : S := bracket (plT i 0) (plT i 1) (plT i 2)

/-- Pullback along the map from triples of vectors to their exterior product. -/
def pull : R →ₐ[ℂ] S := aeval minor

/-- The defining ideal of the cone, given by the generic parametrization. -/
def coneIdeal : Ideal R := RingHom.ker pull

/-- The diagonal exponent of the product of entries at labels a, b, c. -/
def diagExp (a b c : Fin 6) : Entry →₀ ℕ :=
  Finsupp.single (toLex (0, a)) 1 + Finsupp.single (toLex (1, b)) 1 +
    Finsupp.single (toLex (2, c)) 1

/-- The diagonal exponent of the minor at i. -/
def diagCol (i : Col) := diagExp (plT i 0) (plT i 1) (plT i 2)

/-- The three row multiplicity functions of a tableau. -/
def rows : Exp →+ (Entry →₀ ℕ) := Finsupp.weight diagCol

/-- Standard monomials have pairwise comparable columns. -/
def Standard (d : Exp) : Prop :=
  ∀ i ∈ d.support, ∀ j ∈ d.support, plT i ≤ plT j ∨ plT j ≤ plT i

/-- The sum of the three labels orders comparable columns. -/
def height (i : Col) : ℕ := (plT i 0).val + (plT i 1).val + (plT i 2).val

/-- The labels seen in a row of the diagonal are exactly those occurring in that
position in a column of the tableau. -/
theorem rows_pos (d : Exp) (r : Fin 3) (a : Fin 6) :
    0 < rows d (toLex (r, a)) ↔ ∃ i ∈ d.support, plT i r = a := by
  have hd (i : Col) : diagCol i (toLex (r, a)) = if plT i r = a then 1 else 0 := by
    fin_cases r <;> simp [diagCol, diagExp, Finsupp.single_apply]
  rw [rows, Finsupp.weight_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  have hi' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  rw [Finsupp.smul_apply, hd]
  split <;> simp_all only [smul_eq_mul, mul_one, mul_zero, lt_self_iff_false]

/-- A nonempty chain has a column whose entries are the minima in all three rows. -/
theorem Standard.first {d : Exp} (hd : Standard d) (hne : d ≠ 0) :
    ∃ i ∈ d.support, ∀ j ∈ d.support, plT i ≤ plT j := by
  obtain ⟨i, hi, h⟩ := d.support.exists_min_image height
    (Finsupp.support_nonempty_iff.mpr hne)
  refine ⟨i, hi, fun j hj => ?_⟩
  rcases hd i hi j hj with hle | hle
  · exact hle
  have hh := h j hj
  unfold height at hh
  have h0 : plT j 0 ≤ plT i 0 := hle 0
  have h1 : plT j 1 ≤ plT i 1 := hle 1
  have h2 : plT j 2 ≤ plT i 2 := hle 2
  intro r
  fin_cases r
  · change plT i 0 ≤ plT j 0
    omega
  · change plT i 1 ≤ plT j 1
    omega
  · change plT i 2 ≤ plT j 2
    omega

/-- A divisor of a standard monomial is standard. -/
theorem Standard.of_le {d e : Exp} (hd : Standard d) (h : e ≤ d) : Standard e :=
  fun i hi j hj => hd i (Finsupp.support_mono h hi) j (Finsupp.support_mono h hj)

/-- Equal row multiplicities give equal least columns of two nonempty chains. -/
private theorem first_eq {d e : Exp} (heq : rows d = rows e)
    {i j : Col} (hi : i ∈ d.support) (hj : j ∈ e.support)
    (hd : ∀ k ∈ d.support, plT i ≤ plT k) (he : ∀ k ∈ e.support, plT j ≤ plT k) :
    i = j := by
  have h : plT i = plT j := by
    funext r
    apply le_antisymm
    · have hp := (rows_pos e r _).mpr ⟨j, hj, rfl⟩
      rw [← heq, rows_pos] at hp
      obtain ⟨k, hk, hk'⟩ := hp
      exact (hd k hk r).trans_eq hk'
    · have hp := (rows_pos d r _).mpr ⟨i, hi, rfl⟩
      rw [heq, rows_pos] at hp
      obtain ⟨k, hk, hk'⟩ := hp
      exact (he k hk r).trans_eq hk'
  apply plSet_injective
  rw [(plSet_eq i).1, (plSet_eq j).1, h]

/-- Each standard tableau is recovered by removing the least column and
subtracting its three entries from the row multiplicities. -/
theorem Standard.eq_of_rows_eq {d e : Exp} (hd : Standard d) (he : Standard e)
    (heq : rows d = rows e) : d = e := by
  by_cases hd0 : d = 0
  · subst d
    by_contra h
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr (Ne.symm h)
    have hp := (rows_pos e 0 _).mpr ⟨i, hi, rfl⟩
    simp [← heq] at hp
  obtain ⟨i, hi, hmin⟩ := hd.first hd0
  have hp := (rows_pos d 0 _).mpr ⟨i, hi, rfl⟩
  rw [heq, rows_pos] at hp
  obtain ⟨k, hk, _⟩ := hp
  obtain ⟨j, hj, hmin'⟩ := he.first (Finsupp.support_nonempty_iff.mp ⟨k, hk⟩)
  obtain rfl := first_eq heq hi hj hmin hmin'
  have hi' : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  have hj' : Finsupp.single i 1 ≤ e :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  have hsub : rows (d - Finsupp.single i 1) = rows (e - Finsupp.single i 1) := by
    apply add_right_cancel (b := rows (Finsupp.single i 1))
    rw [← map_add, ← map_add, tsub_add_cancel_of_le hi', tsub_add_cancel_of_le hj', heq]
  have hrec := Standard.eq_of_rows_eq (hd.of_le tsub_le_self) (he.of_le tsub_le_self) hsub
  exact (tsub_add_cancel_of_le hi').symm.trans
    ((congrArg (· + Finsupp.single i 1) hrec).trans (tsub_add_cancel_of_le hj'))
termination_by Finsupp.degree d
decreasing_by
  have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hi')
  rw [map_add, Finsupp.degree_single] at hdeg
  omega

/-- Each term has the indicated exponent in the matrix variables. -/
private theorem degree_term (a b c : Fin 6) : lex.degree (term a b c) = diagExp a b c := by
  simp only [term, diagExp, degree_mul (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _),
    degree_mul (X_ne_zero _) (X_ne_zero _), degree_X]

/-- Reading diagonal exponents in lexicographic order reads the three labels
in the order of the vectors. -/
private theorem diag_lt {a b c d e f : Fin 6} (h : a < d ∨ a = d ∧ b < e) :
    diagExp d e f ≺[lex] diagExp a b c := by
  rw [lex_lt_iff]
  change Finsupp.Lex (· < ·) (· < ·) (diagExp d e f) (diagExp a b c)
  rw [Finsupp.lex_def]
  rcases h with h | ⟨rfl, h⟩
  · refine ⟨toLex (0, a), ?_, ?_⟩
    · intro j hj
      obtain ⟨r, s, rfl⟩ : ∃ r s, j = toLex (r, s) := ⟨(ofLex j).1, (ofLex j).2, rfl⟩
      simp only [Prod.Lex.toLex_lt_toLex] at hj
      simp only [diagExp, Finsupp.add_apply, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      split_ifs <;> omega
    · simp [diagExp, h.ne]
  · refine ⟨toLex (1, b), ?_, ?_⟩
    · intro j hj
      obtain ⟨r, s, rfl⟩ : ∃ r s, j = toLex (r, s) := ⟨(ofLex j).1, (ofLex j).2, rfl⟩
      simp only [Prod.Lex.toLex_lt_toLex] at hj
      simp only [diagExp, Finsupp.add_apply, Finsupp.single_apply, EmbeddingLike.apply_eq_iff_eq,
        Prod.mk.injEq]
      split_ifs <;> omega
    · simp [diagExp, h.ne]

/-- The initial monomial of an increasing minor is its diagonal. -/
theorem degree_minor (i : Col) : lex.degree (minor i) = diagCol i := by
  obtain ⟨_, hab, hbc⟩ := plSet_eq i
  have hac := hab.trans hbc
  unfold minor bracket diagCol
  rw [degree_sub_of_lt, degree_add_of_lt, degree_add_of_lt, degree_sub_of_lt,
      degree_sub_of_lt, degree_term]
  all_goals
    repeat' first | rw [degree_add_of_lt] | rw [degree_sub_of_lt]
  all_goals
    simp only [degree_term]
    apply diag_lt
    first | exact Or.inl hab | exact Or.inl hac | exact Or.inr ⟨rfl, hbc⟩

/-- No maximal minor of the generic matrix vanishes. -/
theorem minor_ne_zero (i : Col) : minor i ≠ 0 := by
  apply ne_zero_of_degree_ne_zero (m := lex)
  rw [degree_minor]
  intro h
  have h' := DFunLike.congr_fun h (toLex (0, plT i 0))
  simp [diagCol, diagExp] at h'

/-- A nonzero monomial pulls back to a nonzero product with the expected
diagonal exponent, also for nonstandard products. -/
theorem pull_monomial (d : Exp) {c : ℂ} (hc : c ≠ 0) :
    pull (monomial d c) ≠ 0 ∧ lex.degree (pull (monomial d c)) = rows d := by
  rw [pull, aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hp (i : Col) (_ : i ∈ d.support) : minor i ^ d i ≠ 0 :=
    pow_ne_zero _ (minor_ne_zero i)
  have h := Finset.prod_ne_zero_iff.mpr hp
  refine ⟨mul_ne_zero (C_ne_zero.mpr hc) h, ?_⟩
  rw [degree_mul (C_ne_zero.mpr hc) h, degree_C, zero_add, degree_prod hp]
  simp only [degree_pow, degree_minor, rows, Finsupp.weight_apply, Finsupp.sum]

/-- Standard products of maximal minors are linearly independent. The largest
diagonal in any putative relation has a unique contribution. -/
theorem standard_independent {p : R} (hs : ∀ d ∈ p.support, Standard d)
    (h : pull p = 0) : p = 0 := by
  by_contra hp
  obtain ⟨d, hd, hmax⟩ := p.support.exists_max_image (fun e => lex.toSyn (rows e))
    (support_nonempty.mpr hp)
  have hh := congrArg (coeff (rows d)) h
  rw [as_sum p, map_sum, coeff_sum, Finset.sum_eq_single_of_mem d hd, coeff_zero] at hh
  · obtain ⟨hne, heq⟩ := pull_monomial d (mem_support_iff.mp hd)
    apply (coeff_degree_ne_zero_iff (m := lex)).mpr hne
    rwa [heq]
  · intro e he hne
    apply coeff_eq_zero_of_lt (m := lex)
    rw [(pull_monomial e (mem_support_iff.mp he)).2]
    apply lt_of_le_of_ne (hmax e he)
    intro heq
    exact hne ((hs e he).eq_of_rows_eq (hs d hd) (lex.toSyn.injective heq))

/-- Evaluation of the generic minor agrees with the project's exterior
product at the corresponding three-subset. -/
theorem eval_minor (z : Entry → ℂ) (i : Col) :
    eval z (minor i) = wedge3 (fun r a => z (toLex (r, a))) (plSet i) := by
  rw [wedge3_plSet]
  refine Eq.trans ?_ (Matrix.det_fin_three _).symm
  simp only [minor, bracket, term, map_sub, map_add, map_mul, eval_X]
  ring

/-- The parametrization ideal is exactly the vanishing ideal of all
decomposable three-vectors, with unsigned Plücker coordinates. -/
theorem mem_coneIdeal_iff (p : R) :
    p ∈ coneIdeal ↔ ∀ v : Fin 3 → Fin 6 → ℂ,
      eval (fun i => wedge3 v (plSet i)) p = 0 := by
  have h (z : Entry → ℂ) :
      (eval z).comp pull.toRingHom =
        eval (fun i => wedge3 (fun r a => z (toLex (r, a))) (plSet i)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [pull, algebraMap_eq]
    · intro i
      simp [pull, eval_minor]
  change pull p = 0 ↔ _
  rw [MvPolynomial.funext_iff]
  simp only [map_zero]
  constructor
  · intro he v
    specialize he (fun e => v (ofLex e).1 (ofLex e).2)
    change ((eval (fun e => v (ofLex e).1 (ofLex e).2)).comp pull.toRingHom) p = 0 at he
    rw [h] at he
    exact he
  · intro he z
    change (eval z).comp pull.toRingHom p = 0
    rw [h]
    exact he _

end Gr36
