import StanleyConj.S6Wedge
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Standard monomials on the affine cone over Gr(3,6)

This module defines the polynomial ring in the twenty Plücker coordinates and the ideal of the
affine cone over the Grassmannian Gr(3,6), and proves that standard monomials are linearly
independent modulo that ideal. It is the first step of the free resolution of the cone in
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2. Together with the
straightening rules of `S6Gr36Quadrics`, independence shows in `S6Gr36Presentation` that 35
quadrics generate the ideal.

**Objects and notation.**
* A *label* is an element of {0, …, 5}, the index of a basis vector of ℂ⁶. A 3-subset
  J ⊆ {0, …, 5} is written as an increasing triple a < b < c of labels.
* `Gr36.Col` is the type `UnionCorr.YCoord 3` of the twenty coordinates a_p, A_ij, B_ji, b_p of
  the matrix chart in `UnionGerm.lean`. The map `UnionCorr.S6.plSet` labels each coordinate by a
  3-subset, bijectively, and `UnionCorr.S6.plT` lists that subset in increasing order.
* `Gr36.R` is the polynomial ring over ℂ in twenty variables p_J, one for each coordinate.
* `Gr36.S` is the polynomial ring over ℂ in the eighteen entries x_{r,a} of three generic vectors
  v_0, v_1, v_2 of ℂ⁶, where r ∈ {0, 1, 2} is the vector and a the label. The entries are ordered
  first by r and then by a (`Gr36.Entry`). S has the lexicographic monomial order
  `MonomialOrder.lex`, in which x_{r,a} is larger than x_{r',a'} when (r, a) precedes (r', a').
* The minor Δ_J (`Gr36.minor J`) is the minor of the 3 × 6 matrix with rows v_0, v_1, v_2 in the
  columns of J, taken in increasing order. It is the unsigned Plücker coordinate: the signs used
  on the matrix chart are not applied.
* The ℂ-algebra map φ : R → S (`Gr36.pull`) sends p_J to Δ_J. Its kernel, the cone ideal I
  (`Gr36.coneIdeal`), is the ideal of the affine cone over Gr(3,6) in unsigned Plücker
  coordinates.
* A monomial ∏ p_J^{d_J} is read as a tableau in French notation with one column for each
  factor p_J, holding the labels of J increasing upwards. Row 0, at the bottom, holds the
  smallest label of each column, row 1 the middle one and row 2 the largest. Rows are counted
  upwards from 0, as in `Gr36.Entry`. The monomial is *standard* (`Gr36.Standard`)
  when any two of its triples are comparable in the componentwise order. The *row counts* ρ(d)
  (`Gr36.rows d`) of the monomial with exponent d record, for each row r and label a, the number
  of columns whose entry in row r is a.

**Main results.**
* `Gr36.degree_minor`: the leading monomial of the minor of a < b < c is the diagonal
  x_{0,a} x_{1,b} x_{2,c}.
* `Gr36.Standard.eq_of_rows_eq`: a standard monomial is determined by its row counts.
* `Gr36.standard_independent`: a polynomial supported on standard monomials whose image under φ
  is zero is itself zero.
* `Gr36.mem_coneIdeal_iff`: I is the vanishing ideal of the decomposable vectors v_0 ∧ v_1 ∧ v_2
  in unsigned Plücker coordinates.

`UnionCorr.S6.yPlucker` (`S6Plucker.lean`) describes the zero set of the ideal
`UnionCorr.Yideal 3` as the set of points whose signed coordinates ε_m z_m form a decomposable
vector. No statement in these modules compares I with `UnionCorr.Yideal 3`.

For the triple T = ((2,1),(2,1);(3,2,1)), the written argument in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §6, identifies the tangent cone
TC_T of the union correspondence, up to a factor of affine space, with this cone.

**Sources.** `plucker_resolution.md`, §2, first paragraph, and
`notes/inprogress/macdonald_flow_polytope/plucker_resolution_record.md`, §1 "Presentation and the
Schreyer criterion". The proofs use no external input.
-/

noncomputable section

open MvPolynomial Geo UnionCorr.S6 MonomialOrder
open scoped MonomialOrder

namespace Gr36

/-- The twenty Plücker coordinates: the coordinates of the matrix chart, each labelled by a
3-subset of {0, …, 5} through `UnionCorr.S6.plSet`. -/
abbrev Col := UnionCorr.YCoord 3

/-- The polynomial ring R over ℂ with one variable p_J for each of the twenty Plücker
coordinates. The map φ sends p_J to the unsigned minor Δ_J. -/
abbrev R := MvPolynomial Col ℂ

/-- Exponent vectors of monomials in R: one natural number for each Plücker coordinate. -/
abbrev Exp := Col →₀ ℕ

/-- Indices (r, a) of the entries of three vectors in ℂ⁶, where r ∈ {0, 1, 2} is the vector and
a ∈ {0, …, 5} the label, ordered lexicographically: first by r, then by a. -/
abbrev Entry := Fin 3 ×ₗ Fin 6

/-- The polynomial ring S over ℂ in the eighteen entries x_{r,a} of three generic vectors
v_0, v_1, v_2 of ℂ⁶. -/
abbrev S := MvPolynomial Entry ℂ

/-- The product x_{0,a} x_{1,b} x_{2,c} of one entry from each vector. -/
def term (a b c : Fin 6) : S :=
  X (toLex (0, a)) * X (toLex (1, b)) * X (toLex (2, c))

/-- The determinant of the 3 × 3 matrix whose entry in row r and column k is x_{r,c_k}, where
(c_0, c_1, c_2) = (a, b, c), written as a signed sum of six products x_{0,·} x_{1,·} x_{2,·}
(`Gr36.term`). The columns are taken in the given order, so the sign depends on the order of
a, b, c. -/
def bracket (a b c : Fin 6) : S :=
  term a b c - term a c b - term b a c + term b c a + term c a b - term c b a

/-- The minor Δ_J of the 3 × 6 matrix with rows v_0, v_1, v_2 in the columns of the 3-subset J
of the coordinate i, taken in increasing order. This is the unsigned Plücker coordinate of
v_0 ∧ v_1 ∧ v_2. -/
def minor (i : Col) : S := bracket (plT i 0) (plT i 1) (plT i 2)

/-- The ℂ-algebra map φ : R → S sending each variable p_J to its minor Δ_J. It is the pullback
of functions along (v_0, v_1, v_2) ↦ v_0 ∧ v_1 ∧ v_2, in unsigned Plücker coordinates. -/
def pull : R →ₐ[ℂ] S := aeval minor

/-- The cone ideal I: the ideal of the affine cone over Gr(3,6) in unsigned Plücker coordinates,
defined as the kernel of φ. `Gr36.mem_coneIdeal_iff` identifies it with the vanishing ideal of the
decomposable vectors, and `Gr36.range_first` with the ideal of the 35 quadrics. -/
def coneIdeal : Ideal R := RingHom.ker pull

/-- The exponent in S of the product x_{0,a} x_{1,b} x_{2,c}. -/
def diagExp (a b c : Fin 6) : Entry →₀ ℕ :=
  Finsupp.single (toLex (0, a)) 1 + Finsupp.single (toLex (1, b)) 1 +
    Finsupp.single (toLex (2, c)) 1

/-- The exponent δ_i of the diagonal product x_{0,a} x_{1,b} x_{2,c} of the coordinate i with
increasing triple a < b < c. By `Gr36.degree_minor` it is the leading exponent of its minor. -/
def diagCol (i : Col) := diagExp (plT i 0) (plT i 1) (plT i 2)

/-- The row counts ρ(d) of a monomial: the additive map sending the exponent d of ∏ p_J^{d_J} to
Σ_J d_J · δ_J, where δ_J is the diagonal exponent of J (`Gr36.diagCol`). Its value at (r, a) is
the number of columns of the tableau, counted with multiplicity, whose entry in row r is the
label a. -/
def rows : Exp →+ (Entry →₀ ℕ) := Finsupp.weight diagCol

/-- A monomial of R is standard when any two triples in its support are comparable in the
componentwise order, so that its triples form a chain. -/
def Standard (d : Exp) : Prop :=
  ∀ i ∈ d.support, ∀ j ∈ d.support, plT i ≤ plT j ∨ plT j ≤ plT i

/-- The sum a + b + c of the labels of the triple a < b < c of a coordinate. Within a chain, a
triple of least height is componentwise at most all the others (`Gr36.Standard.first`). -/
def height (i : Col) : ℕ := (plT i 0).val + (plT i 1).val + (plT i 2).val

/-- The row count of a monomial at (r, a) is positive if and only if some triple in its support
has a as its entry in row r. -/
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

/-- A nonzero standard monomial has a triple in its support that is componentwise at most every
triple in its support. The proof takes a triple of least height. -/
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

/-- Every divisor of a standard monomial is standard. -/
theorem Standard.of_le {d e : Exp} (hd : Standard d) (h : e ≤ d) : Standard e :=
  fun i hi j hj => hd i (Finsupp.support_mono h hi) j (Finsupp.support_mono h hj)

/-- If two monomials have equal row counts, and i and j are componentwise least triples of their
respective supports, then i = j. The entry of the least triple in row r is the least label
counted in row r. -/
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

/-- Two standard monomials with equal row counts are equal. The row counts determine the least
triple; removing it from both monomials gives standard monomials of smaller degree with equal
row counts, and the proof proceeds by induction on the degree. -/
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

/-- The leading exponent of the monomial x_{0,a} x_{1,b} x_{2,c} is its exponent
(`Gr36.diagExp a b c`). -/
private theorem degree_term (a b c : Fin 6) : lex.degree (term a b c) = diagExp a b c := by
  simp only [term, diagExp, degree_mul (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) (X_ne_zero _),
    degree_mul (X_ne_zero _) (X_ne_zero _), degree_X]

/-- In the lexicographic order of S, the diagonal exponent of (d, e, f) is smaller than that of
(a, b, c) when a < d, or when a = d and b < e. The order first compares the label in vector 0,
the smaller label giving the larger monomial, and then the label in vector 1. -/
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

/-- For a coordinate i with triple a < b < c, the leading exponent of the minor of i in the
lexicographic order of S is that of the diagonal product x_{0,a} x_{1,b} x_{2,c}. -/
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

/-- Each of the twenty minors is a nonzero polynomial. -/
theorem minor_ne_zero (i : Col) : minor i ≠ 0 := by
  apply ne_zero_of_degree_ne_zero (m := lex)
  rw [degree_minor]
  intro h
  have h' := DFunLike.congr_fun h (toLex (0, plT i 0))
  simp [diagCol, diagExp] at h'

/-- For every monomial c · p^d of R with c ≠ 0, standard or not, its image under φ is nonzero
and its leading exponent in S is the row count vector ρ(d). -/
theorem pull_monomial (d : Exp) {c : ℂ} (hc : c ≠ 0) :
    pull (monomial d c) ≠ 0 ∧ lex.degree (pull (monomial d c)) = rows d := by
  rw [pull, aeval_monomial, algebraMap_eq, Finsupp.prod]
  have hp (i : Col) (_ : i ∈ d.support) : minor i ^ d i ≠ 0 :=
    pow_ne_zero _ (minor_ne_zero i)
  have h := Finset.prod_ne_zero_iff.mpr hp
  refine ⟨mul_ne_zero (C_ne_zero.mpr hc) h, ?_⟩
  rw [degree_mul (C_ne_zero.mpr hc) h, degree_C, zero_add, degree_prod hp]
  simp only [degree_pow, degree_minor, rows, Finsupp.weight_apply, Finsupp.sum]

/-- Standard monomials are linearly independent modulo the cone ideal: a polynomial of R whose
monomials are all standard and whose image under φ is zero is zero. In a nonzero such
polynomial, take the monomial d whose row counts ρ(d) are largest. By
`Gr36.Standard.eq_of_rows_eq` it is the only monomial whose image has that leading exponent, so
the image is nonzero. With straightening this identifies the cone ideal with the ideal of the
35 quadrics (`Gr36.range_first`). -/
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

/-- Evaluating the minor of i at a point z of ℂ¹⁸ gives the coordinate of v_0 ∧ v_1 ∧ v_2
(`UnionCorr.S6.wedge3`) at the 3-subset of i, where v_r = (z_{r,a})_a. -/
theorem eval_minor (z : Entry → ℂ) (i : Col) :
    eval z (minor i) = wedge3 (fun r a => z (toLex (r, a))) (plSet i) := by
  rw [wedge3_plSet]
  refine Eq.trans ?_ (Matrix.det_fin_three _).symm
  simp only [minor, bracket, term, map_sub, map_add, map_mul, eval_X]
  ring

/-- A polynomial p of R lies in the cone ideal I if and only if it vanishes at every
decomposable vector: for all vectors v_0, v_1, v_2 of ℂ⁶, p vanishes at the point whose
J-coordinate is the coordinate of v_0 ∧ v_1 ∧ v_2 at J (`UnionCorr.S6.wedge3`). The coordinates
are unsigned Plücker coordinates. -/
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
