import StanleyConj.ShiftedMolevProof
import StanleyConj.SchurComparison
import StanleyConj.Injectivity

/-!
# Molev's double Littlewood–Richardson rule

This module contains the combinatorial part of the proof of
`ShiftedJack.Molev.molev_0704_0065v3_thm_2_1_double_lr`. The coefficients `c^λ_{μν}(a, b)` and their
recurrence are in `ShiftedMolevProof.lean`, whose notation we keep. The main results are the
following.

* `unboundedLR_eq_doubleLRCoeff`: for the sequence `a` of independent variables, `c^λ_{μν}(a, b)` is
  the sum `unboundedLR a b n μ ν λ` over barred reverse tableaux of shape `μ`. This is Lemma 2.4 of
  Molev.
* `unboundedLR_eq_sum_valid`: for `b = a` only the tableaux bounded by `λ` contribute. The sum is
  then the one in (2.2) of Molev, which defines `doubleLR`.
* `unboundedLR_symm_int`: for `b = a` the sum is symmetric in `μ` and `ν`.
* `unboundedLR_zero_eq_lrCoeff`: for `a = b = 0` and `|λ| = |μ| + |ν|` the sum is the
  Littlewood–Richardson coefficient of Schur functions.

**Source.** A. I. Molev, *Littlewood–Richardson polynomials*, J. Algebra 321 (2009),
[arXiv:0704.0065v3](https://arxiv.org/pdf/0704.0065v3#page=9), §2, Lemmas 2.4, 2.6 and
2.7, pp. 9–13.

**Difference from the source.** Molev proves Lemma 2.4 by the method of Molev and Sagan
(arXiv:q-alg/9707028v1, Propositions 3.5 and 3.6, p. 10). They show that the sum satisfies the
recurrence (2.5) by means of a bijection on barred tableaux. We prove the same recurrence with
operators on diagrams and a determinant, as follows.

## Proof of Lemma 2.4

An operator is a function `A(ν, λ)` of two diagrams, which is the coefficient of `λ` in the image of
`ν`. The operators here vanish unless `ν ⊆ λ`. The composition `opComp A B` applies `B` first.

1. **Operators for one box.** Let `P = D + E`, where `D` multiplies `ν` by `|a_ν|` and `E` adds a
   box in all possible ways. The recurrence (2.5) for `c^λ_{μν}` says that the operator
   `(ν, λ) ↦ c^λ_{μν}(a, b)` commutes with `P`. For a row `t` and a scalar `β` let `L_{t,β}` be the
   operator that multiplies `ν` by `a_{t+1-ν_t} - β` and adds to this the diagram with one more box
   in row `t`. Let `R_k` be the operator that adds a box to each of the rows `k - 1` and `k` if they
   have the same length, and is zero otherwise. Then `[P, L_{t,β}] = R_{t+1} - R_t`
   (`opComm_opP_opL`) and `L_{k,β} R_k = R_k L_{k-1,β}` (`opL_comp_opR`).
2. **Operators for one column.** A column of a barred tableau with set of entries `S` gives the
   operator `colWeight a b n S`, a product of operators `L_{t,β}` over `t ∈ S`
   (`colWeight_insert_gt`). Let `C_h(b)` be the sum over all `S` with `h` elements, `colOp a b n h`.
   The relations of step 1 and induction on `h` show that `C_h(b)` commutes with `P`
   (`opComm_opP_colOp`). Its diagonal entries are `s_{(1^h)}(a_ν‖b)` (`colOp_self`). By the
   recurrence it is the operator of multiplication by `s_{(1^h)}(x‖b)` in the basis of the
   polynomials `s_ν(x‖a)` (`colOp_eq_doubleLRCoeff`). Hence any two of these operators commute
   (`colOp_comm`). The same holds for the sums over the sets `S` contained in the first `m` rows
   (`colOpBound_comm`).
3. **A determinant of column operators.** Let `m = μ_0`, and let `μ'_i` be the length of column `i`
   of `μ`. The operator `detColOp a b n μ` is the determinant of the matrix with entries
   `C_{μ'_i + j - i}` for `0 ≤ i, j < m`, where the parameters `b` in column `j` are shifted by
   `-j`. It commutes with `P` by step 2 (`opComm_opP_detColOp`).
4. **Cancellation (`detColOp_eq_unboundedLR`).** The expansion of the determinant is a sum over
   pairs `(σ, S)` of a permutation and a sequence of column sets `S_0, …, S_{m-1}`. Call the pair
   noncrossing if, for all `x` and `j`, the set `S_{j+1}` has at most as many elements `≥ x` as
   `S_j`. The noncrossing pairs have `σ = 1` and correspond to the reverse tableaux of shape `μ`.
   Their sum is `unboundedLR`. For any other pair take the largest `x` for which the condition
   fails, and then the smallest `j`. We group the pairs with the same `σ`, `x`, `j`, the same
   elements `≥ x` in the columns `j` and `j + 1`, and the same remaining columns. The sum over a
   group contains a product of two operators of step 2 for the rows below `x`. They commute, and
   replacing `σ` by `σ (j j+1)` exchanges them and changes the sign. The groups therefore cancel in
   pairs.
5. **Conclusion (`unboundedLR_eq_doubleLRCoeff`).** By steps 3 and 4 the sum `unboundedLR` satisfies
   the recurrence for `c^λ_{μν}(a, b)`. Its value for `λ = ν` is `s_μ(a_ν‖b)` (`unboundedLR_self`).
   Induction on `|λ| - |ν|` completes the proof.

## Specialization

For `b = a` the symmetry of `c^λ_{μν}(a, a)` in `μ` and `ν` is the commutativity of the product. The
sum `unboundedLR` is a polynomial in the parameters, and the identity holds for every integer
sequence. A tableau that is not bounded by `λ` has a factor equal to zero (`unbounded_reach`), which
is the argument of Lemmas 2.6 and 2.7 of Molev. For `a = b = 0` the double Schur polynomials are the
Schur polynomials (`facSchurTab_zero_eq_toPoly_schur`).
-/

noncomputable section

open YoungDiagram Finset MvPolynomial
open scoped Classical

namespace ShiftedJack.Molev.Proof

/-! ### Operators on diagrams -/

/-- The set of diagrams `ρ` with `ν ⊆ ρ ⊆ lam`. -/
def midDiags (ν lam : YoungDiagram) : Finset YoungDiagram :=
  (Finset.powerset lam.cells).image (fun (s : Finset (ℕ × ℕ)) =>
    if h : IsLowerSet (s : Set (ℕ × ℕ)) then ⟨s, h⟩ else ⊥)
    |>.filter (fun ρ => ν ≤ ρ ∧ ρ ≤ lam)

/-- The elements of `midDiags ν lam` are the diagrams between `ν` and `lam`. -/
theorem mem_midDiags {ν ρ lam : YoungDiagram} :
    ρ ∈ midDiags ν lam ↔ ν ≤ ρ ∧ ρ ≤ lam := by
  simp only [midDiags, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩
    refine ⟨⟨ρ.cells, fun c hc => h2 hc, ?_⟩, h1, h2⟩
    simp [ρ.isLowerSet]

/-- A diagram contained in `lam` has at most as many rows as `lam`. -/
theorem length_le_of_le {ρ lam : YoungDiagram} (h : ρ ≤ lam) : ρ.length ≤ lam.length := by
  by_contra hlt
  push Not at hlt
  have hmem : (lam.length, 0) ∈ ρ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  have hmem' : (lam.length, 0) ∈ lam := h hmem
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp hmem')

/-- If `ρ` is contained in `lam`, every row of `ρ` is at most as long as that of `lam`. -/
theorem rowLen_le_of_le {ρ lam : YoungDiagram} (h : ρ ≤ lam) (i : ℕ) :
    ρ.rowLen i ≤ lam.rowLen i := by
  by_contra hlt
  push Not at hlt
  have hmem : (i, lam.rowLen i) ∈ ρ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (h hmem))

/-- The size of a diagram with at most `n` rows is the sum of its first `n` row lengths. -/
theorem size_eq_sum_rowLen_of_length_le {ρ : YoungDiagram} {n : ℕ} (h : ρ.length ≤ n) :
    ρ.size = ∑ i ∈ Finset.range n, ρ.rowLen i :=
  (YoungDiagram.sum_range_rowLen_of_length_le h).symm

/-- The operator `A` vanishes at `(ν, lam)` unless `ν` is contained in `lam`. -/
def IsUpperTri {K : Type*} [Zero K] (A : YoungDiagram → YoungDiagram → K) : Prop :=
  ∀ ν lam, ¬ ν ≤ lam → A ν lam = 0

/-- The composition `(A B)(ν, λ) = ∑_{ν ⊆ ρ ⊆ λ} A(ρ, λ) B(ν, ρ)` of two operators, with `B` applied
first. -/
def opComp {K : Type*} [CommRing K] (A B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) : K :=
  ∑ ρ ∈ midDiags ν lam, A ρ lam * B ν ρ

/-- The identity operator. -/
def opId {K : Type*} [CommRing K] (ν lam : YoungDiagram) : K :=
  if ν = lam then 1 else 0

/-- The commutator `[A, B] = A B - B A`. -/
def opComm {K : Type*} [CommRing K] (A B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) : K :=
  opComp A B ν lam - opComp B A ν lam

/-- The identity operator vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opId {K : Type*} [CommRing K] : IsUpperTri (opId (K := K)) := by
  intro ν lam hnot
  simp only [opId]
  rw [ite_eq_right_iff]
  intro h; exact (hnot (h ▸ le_rfl)).elim

/-- A composition of operators vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opComp {K : Type*} [CommRing K] {A B : YoungDiagram → YoungDiagram → K} :
    IsUpperTri (opComp A B) := by
  intro ν lam hnot
  unfold opComp
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  have ⟨h1, h2⟩ := mem_midDiags.mp hρ
  exact (hnot (le_trans h1 h2)).elim

/-- The sum of two operators that vanish unless `ν ⊆ λ` has the same property. -/
theorem isUpperTri_add {K : Type*} [CommRing K] {A B : YoungDiagram → YoungDiagram → K}
    (hA : IsUpperTri A) (hB : IsUpperTri B) : IsUpperTri (fun ν lam => A ν lam + B ν lam) := by
  intro ν lam h; simp [hA ν lam h, hB ν lam h]

/-- A finite sum of operators that vanish unless `ν ⊆ λ` has the same property. -/
theorem isUpperTri_sum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → YoungDiagram → YoungDiagram → K) (hf : ∀ i ∈ s, IsUpperTri (f i)) :
    IsUpperTri (fun ν lam => ∑ i ∈ s, f i ν lam) := by
  intro ν lam h
  exact Finset.sum_eq_zero fun i hi => hf i hi ν lam h

/-- The composition `0 B` is zero. -/
theorem opComp_zero_left {K : Type*} [CommRing K] (B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) : opComp (fun _ _ => (0 : K)) B ν lam = 0 := by
  simp [opComp]

/-- The composition `A 0` is zero. -/
theorem opComp_zero_right {K : Type*} [CommRing K] (A : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) : opComp A (fun _ _ => (0 : K)) ν lam = 0 := by
  simp [opComp]

/-- Composition is additive in the first operator. -/
theorem opComp_add_left {K : Type*} [CommRing K] (A₁ A₂ B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp (fun x y => A₁ x y + A₂ x y) B ν lam = opComp A₁ B ν lam + opComp A₂ B ν lam := by
  simp only [opComp, add_mul, Finset.sum_add_distrib]

/-- Composition is additive in the second operator. -/
theorem opComp_add_right {K : Type*} [CommRing K] (A B₁ B₂ : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp A (fun x y => B₁ x y + B₂ x y) ν lam = opComp A B₁ ν lam + opComp A B₂ ν lam := by
  simp only [opComp, mul_add, Finset.sum_add_distrib]

/-- Composition respects differences in the first operator. -/
theorem opComp_sub_left {K : Type*} [CommRing K] (A₁ A₂ B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp (fun x y => A₁ x y - A₂ x y) B ν lam = opComp A₁ B ν lam - opComp A₂ B ν lam := by
  simp only [opComp, sub_mul, Finset.sum_sub_distrib]

/-- Composition respects differences in the second operator. -/
theorem opComp_sub_right {K : Type*} [CommRing K] (A B₁ B₂ : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp A (fun x y => B₁ x y - B₂ x y) ν lam = opComp A B₁ ν lam - opComp A B₂ ν lam := by
  simp only [opComp, mul_sub, Finset.sum_sub_distrib]

/-- Composition respects finite sums in the first operator. -/
theorem opComp_sum_left {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (f : ι → YoungDiagram → YoungDiagram → K) (B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp (fun x y => ∑ i ∈ s, f i x y) B ν lam = ∑ i ∈ s, opComp (f i) B ν lam := by
  simp only [opComp, Finset.sum_mul]
  exact Finset.sum_comm

/-- Composition respects finite sums in the second operator. -/
theorem opComp_sum_right {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι)
    (A : YoungDiagram → YoungDiagram → K) (g : ι → YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp A (fun x y => ∑ i ∈ s, g i x y) ν lam = ∑ i ∈ s, opComp A (g i) ν lam := by
  simp only [opComp, Finset.mul_sum]
  exact Finset.sum_comm

/-- The identity operator is a left unit for the operators that vanish unless `ν ⊆ λ`. -/
theorem opComp_id_left {K : Type*} [CommRing K] {A : YoungDiagram → YoungDiagram → K}
    (hA : IsUpperTri A) (ν lam : YoungDiagram) : opComp opId A ν lam = A ν lam := by
  by_cases hle : ν ≤ lam
  · unfold opComp
    rw [Finset.sum_eq_single lam]
    · simp [opId]
    · intro ρ _ hne; simp [opId, hne]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hle, le_rfl⟩)).elim
  · rw [isUpperTri_opComp ν lam hle, hA ν lam hle]

/-- The identity operator is a right unit for the operators that vanish unless `ν ⊆ λ`. -/
theorem opComp_id_right {K : Type*} [CommRing K] {A : YoungDiagram → YoungDiagram → K}
    (hA : IsUpperTri A) (ν lam : YoungDiagram) : opComp A opId ν lam = A ν lam := by
  by_cases hle : ν ≤ lam
  · unfold opComp
    rw [Finset.sum_eq_single ν]
    · simp [opId]
    · intro ρ _ hne; simp [opId, Ne.symm hne]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨le_rfl, hle⟩)).elim
  · rw [isUpperTri_opComp ν lam hle, hA ν lam hle]

/-- Composition of operators is associative. -/
theorem opComp_assoc {K : Type*} [CommRing K] (A B C : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComp (opComp A B) C ν lam = opComp A (opComp B C) ν lam := by
  simp only [opComp, Finset.sum_mul, Finset.mul_sum]
  -- Both sides sum `A ρ₂ lam * B ρ₁ ρ₂ * C ν ρ₁` over `ν ≤ ρ₁ ≤ ρ₂ ≤ lam`.
  have hL : (∑ ρ₁ ∈ midDiags ν lam, ∑ ρ₂ ∈ midDiags ρ₁ lam, A ρ₂ lam * B ρ₁ ρ₂ * C ν ρ₁) =
      ∑ ρ₁ ∈ midDiags ν lam, ∑ ρ₂ ∈ midDiags ν lam,
        if ρ₁ ≤ ρ₂ then A ρ₂ lam * B ρ₁ ρ₂ * C ν ρ₁ else 0 := by
    refine Finset.sum_congr rfl fun ρ₁ hρ₁ => ?_
    have ⟨h1, _⟩ := mem_midDiags.mp hρ₁
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ρ₂
    simp only [Finset.mem_filter, mem_midDiags]
    exact ⟨fun ⟨h12, h2⟩ => ⟨⟨le_trans h1 h12, h2⟩, h12⟩, fun ⟨⟨_, h2⟩, h12⟩ => ⟨h12, h2⟩⟩
  have hR : (∑ ρ₂ ∈ midDiags ν lam, ∑ ρ₁ ∈ midDiags ν ρ₂, A ρ₂ lam * (B ρ₁ ρ₂ * C ν ρ₁)) =
      ∑ ρ₂ ∈ midDiags ν lam, ∑ ρ₁ ∈ midDiags ν lam,
        if ρ₁ ≤ ρ₂ then A ρ₂ lam * B ρ₁ ρ₂ * C ν ρ₁ else 0 := by
    refine Finset.sum_congr rfl fun ρ₂ hρ₂ => ?_
    have ⟨_, h2⟩ := mem_midDiags.mp hρ₂
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => by ring)
    ext ρ₁
    simp only [Finset.mem_filter, mem_midDiags]
    exact ⟨fun ⟨h1, h12⟩ => ⟨⟨h1, le_trans h12 h2⟩, h12⟩, fun ⟨⟨h1, _⟩, h12⟩ => ⟨h1, h12⟩⟩
  rw [hL, hR, Finset.sum_comm]

/-- The Leibniz rule `[X, A B] = [X, A] B + A [X, B]`. -/
theorem opComm_comp {K : Type*} [CommRing K] (X A B : YoungDiagram → YoungDiagram → K)
    (ν lam : YoungDiagram) :
    opComm X (opComp A B) ν lam =
      opComp (opComm X A) B ν lam + opComp A (opComm X B) ν lam := by
  unfold opComm
  rw [opComp_sub_left, opComp_sub_right, opComp_assoc, opComp_assoc, opComp_assoc]
  ring

/-- Every operator that vanishes unless `ν ⊆ λ` commutes with the identity operator. -/
theorem opComm_id {K : Type*} [CommRing K] {X : YoungDiagram → YoungDiagram → K}
    (hX : IsUpperTri X) (ν lam : YoungDiagram) : opComm X opId ν lam = 0 := by
  simp [opComm, opComp_id_left hX, opComp_id_right hX]

/-- The diagonal operator `D`, which multiplies `ν` by `|a_ν|`. -/
def opD {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (ν lam : YoungDiagram) : K :=
  if ν = lam then nodeSum a n ν else 0

/-- The operator `E`, which sends `ν` to the sum of the diagrams with at most `n` rows obtained from
`ν` by adding a box. -/
def opE {K : Type*} [CommRing K] (n : ℕ) (ν lam : YoungDiagram) : K :=
  if lam ∈ addBoxSet n ν then 1 else 0

/-- The operator `P = D + E`. By `facSchurTab_pieri` it is multiplication by `x_0 + … + x_{n-1}` in
the basis of the double Schur polynomials `s_ν(x‖a)`. -/
def opP {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (ν lam : YoungDiagram) : K :=
  opD a n ν lam + opE n ν lam

/-- The operator `D` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opD {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) :
    IsUpperTri (opD a n) := by
  intro ν lam h
  simp only [opD]
  rw [ite_eq_right_iff]
  intro heq; exact (h (heq ▸ le_rfl)).elim

/-- The operator `E` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opE {K : Type*} [CommRing K] (n : ℕ) :
    IsUpperTri (opE (K := K) n) := by
  intro ν lam h
  simp only [opE]
  rw [ite_eq_right_iff]
  intro hmem
  -- From `addBoxSet n ν`, `lam` is `addRowBox ν k _` which satisfies `ν ≤ lam`.
  unfold addBoxSet at hmem
  rw [Finset.mem_image] at hmem
  obtain ⟨k, _, rfl⟩ := hmem
  exact (h (fun c hc => by
    rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
    rw [addRowBox_rowLen]; split_ifs with h1
    · rw [h1] at hc; omega
    · exact hc)).elim

/-- The operator `P` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opP {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) :
    IsUpperTri (opP a n) :=
  isUpperTri_add (isUpperTri_opD a n) (isUpperTri_opE n)

/-- The operator `L_{t,β}` of a tableau entry `t`. It sends `ν` to `(a_{t+1-ν_t} - β) ν` plus the
diagram obtained from `ν` by adding a box in row `t`, if there is one. The first term is the weight
of an unbarred entry, and the second belongs to a barred entry. -/
def opL {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (t : Fin n) (β : K)
    (ν lam : YoungDiagram) : K :=
  if lam = ν then a ((t.val : ℤ) + 1 - (ν.rowLen t.val : ℤ)) - β
  else if ν ≤ lam ∧ lam.size = ν.size + 1 ∧ lam.rowLen t.val = ν.rowLen t.val + 1 then 1
  else 0

/-- The operator `L_{t,β}` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opL {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (t : Fin n) (β : K) :
    IsUpperTri (opL a n t β) := by
  intro ν lam h
  simp only [opL]
  split_ifs with h1 h2
  · exact (h (h1 ▸ le_rfl)).elim
  · exact (h h2.1).elim
  · rfl

/-- The operator `R_k`. For `0 < k < n` and `ν_{k-1} = ν_k` it adds one box to each of the rows
`k - 1` and `k` of `ν`. In all other cases it is zero. -/
def opR {K : Type*} [CommRing K] (n k : ℕ) (ν lam : YoungDiagram) : K :=
  if 0 < k ∧ k < n ∧ ν.rowLen (k - 1) = ν.rowLen k ∧ ν ≤ lam ∧ lam.size = ν.size + 2 ∧
     lam.rowLen (k - 1) = ν.rowLen (k - 1) + 1 ∧ lam.rowLen k = ν.rowLen k + 1 then 1
  else 0

/-- The operator `R_k` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opR {K : Type*} [CommRing K] (n k : ℕ) :
    IsUpperTri (opR (K := K) n k) := by
  intro ν lam h
  simp only [opR]
  rw [ite_eq_right_iff]
  intro hc; exact (h hc.2.2.2.1).elim

/-- The operator `R_0` is zero. -/
theorem opR_zero {K : Type*} [CommRing K] (n : ℕ) (ν lam : YoungDiagram) :
    opR (K := K) n 0 ν lam = 0 := by
  simp [opR]

/-- The operator `R_n` is zero. -/
theorem opR_self {K : Type*} [CommRing K] (n : ℕ) (ν lam : YoungDiagram) :
    opR (K := K) n n ν lam = 0 := by
  simp [opR]

/-- If `lam` contains `ν`, has one box more, and is longer in row `t`, then it agrees with `ν` in
all other rows. -/
theorem rowLen_eq_of_size_succ {ν lam : YoungDiagram} (hle : ν ≤ lam)
    (hsz : lam.size = ν.size + 1) {t : ℕ} (ht : lam.rowLen t = ν.rowLen t + 1) :
    ∀ r, r ≠ t → lam.rowLen r = ν.rowLen r := by
  intro r hr
  let m := max (lam.length) (max r t + 1)
  have hlam_m : lam.length ≤ m := le_max_left _ _
  have hν_m : ν.length ≤ m := (length_le_of_le hle).trans hlam_m
  have hsum : ∑ i ∈ Finset.range m, (lam.rowLen i - ν.rowLen i) = 1 := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => rowLen_le_of_le hle i),
      ← size_eq_sum_rowLen_of_length_le hlam_m, ← size_eq_sum_rowLen_of_length_le hν_m]
    omega
  have ht_mem : t ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hr_mem : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsub : (lam.rowLen t - ν.rowLen t) + (lam.rowLen r - ν.rowLen r) ≤ 1 := by
    rw [← hsum]
    have h1 := Finset.single_le_sum (f := fun i => lam.rowLen i - ν.rowLen i)
      (fun _ _ => Nat.zero_le _) hr_mem
    have h2 : ∑ i ∈ ({t, r} : Finset ℕ), (lam.rowLen i - ν.rowLen i) ≤
        ∑ i ∈ Finset.range m, (lam.rowLen i - ν.rowLen i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (Ne.symm hr)] at h2
    exact h2
  have hle_r := rowLen_le_of_le hle r
  omega

/-- If `lam` contains `ν`, has two boxes more, and is longer by one in each of two rows, then it
agrees with `ν` in all other rows. -/
theorem rowLen_eq_of_size_add_two {ν lam : YoungDiagram} (hle : ν ≤ lam)
    (hsz : lam.size = ν.size + 2) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    (ht₁ : lam.rowLen t₁ = ν.rowLen t₁ + 1) (ht₂ : lam.rowLen t₂ = ν.rowLen t₂ + 1) :
    ∀ r, r ≠ t₁ → r ≠ t₂ → lam.rowLen r = ν.rowLen r := by
  intro r hr₁ hr₂
  let m := max lam.length (max r (max t₁ t₂) + 1)
  have hlam_m : lam.length ≤ m := le_max_left _ _
  have hν_m : ν.length ≤ m := (length_le_of_le hle).trans hlam_m
  have hsum : ∑ i ∈ Finset.range m, (lam.rowLen i - ν.rowLen i) = 2 := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => rowLen_le_of_le hle i),
      ← size_eq_sum_rowLen_of_length_le hlam_m, ← size_eq_sum_rowLen_of_length_le hν_m]
    omega
  have hsub : ∑ i ∈ ({t₁, t₂, r} : Finset ℕ), (lam.rowLen i - ν.rowLen i) ≤ 2 := by
    rw [← hsum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have h1 : t₁ ∉ ({t₂, r} : Finset ℕ) := by simp [hne, Ne.symm hr₁]
  have h2 : t₂ ∉ ({r} : Finset ℕ) := by simp [Ne.symm hr₂]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hsub
  have hle_r := rowLen_le_of_le hle r
  omega

/-- If `lam` contains `ν`, has one box more, and is longer in row `t`, then `lam` is obtained from
`ν` by adding a box in row `t`. -/
theorem eq_addRowBox_of_size_succ {ν lam : YoungDiagram} (hle : ν ≤ lam)
    (hsz : lam.size = ν.size + 1) {t : ℕ} (ht : lam.rowLen t = ν.rowLen t + 1) :
    ∃ hleg : t = 0 ∨ ν.rowLen t < ν.rowLen (t - 1), lam = addRowBox ν t hleg := by
  have hleg : t = 0 ∨ ν.rowLen t < ν.rowLen (t - 1) := by
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · right
      have hanti := lam.rowLen_anti (t - 1) t (by omega)
      have hprev := rowLen_eq_of_size_succ hle hsz ht (t - 1) (by omega)
      omega
  refine ⟨hleg, ?_⟩
  apply YoungDiagram.ext; ext ⟨r, c⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, addRowBox_rowLen]
  split_ifs with hr
  · subst hr; rw [ht]
  · rw [rowLen_eq_of_size_succ hle hsz ht r hr]

/-- The composition `D A` multiplies `A(ν, λ)` by `|a_λ|`. -/
theorem opComp_opD_left {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ)
    {A : YoungDiagram → YoungDiagram → K} (hA : IsUpperTri A) (ν lam : YoungDiagram) :
    opComp (opD a n) A ν lam = nodeSum a n lam * A ν lam := by
  by_cases hle : ν ≤ lam
  · unfold opComp
    rw [Finset.sum_eq_single lam]
    · simp [opD]
    · intro ρ _ hne; simp [opD, hne]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hle, le_rfl⟩)).elim
  · rw [isUpperTri_opComp ν lam hle, hA ν lam hle, mul_zero]

/-- The composition `A D` multiplies `A(ν, λ)` by `|a_ν|`. -/
theorem opComp_opD_right {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ)
    {A : YoungDiagram → YoungDiagram → K} (hA : IsUpperTri A) (ν lam : YoungDiagram) :
    opComp A (opD a n) ν lam = A ν lam * nodeSum a n ν := by
  by_cases hle : ν ≤ lam
  · unfold opComp
    rw [Finset.sum_eq_single ν]
    · simp [opD]
    · intro ρ _ hne; simp [opD, Ne.symm hne]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨le_rfl, hle⟩)).elim
  · rw [isUpperTri_opComp ν lam hle, hA ν lam hle, zero_mul]

/-- **First relation for one box.** On diagrams with at most `n` rows,
`[P, L_{t,β}] = R_{t+1} - R_t`. -/
theorem opComm_opP_opL {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) (t : Fin n) (β : K)
    {ν lam : YoungDiagram} (hν : ν.length ≤ n) (hlam : lam.length ≤ n) :
    opComm (opP a n) (opL a n t β) ν lam = opR n (t.val + 1) ν lam - opR n t.val ν lam := by
  -- Split `opComm (opD + opE) L = opComm opD L + opComm opE L`.
  have hsplit : opComm (opP a n) (opL a n t β) ν lam =
      (nodeSum a n lam - nodeSum a n ν) * opL a n t β ν lam +
      (opComp (opE n) (opL a n t β) ν lam - opComp (opL a n t β) (opE n) ν lam) := by
    unfold opComm opP
    rw [opComp_add_left, opComp_add_right,
      opComp_opD_left a n (isUpperTri_opL a n t β),
      opComp_opD_right a n (isUpperTri_opL a n t β)]
    ring
  rw [hsplit]
  by_cases hle : ν ≤ lam
  swap
  · rw [isUpperTri_opL a n t β ν lam hle, isUpperTri_opComp ν lam hle, isUpperTri_opComp ν lam hle,
      isUpperTri_opR n (t.val + 1) ν lam hle, isUpperTri_opR n t.val ν lam hle]
    ring
  -- The value of `opE n x y` for `x.length ≤ n` and `y.length ≤ n`.
  have hE_iff : ∀ x y : YoungDiagram, x.length ≤ n → y.length ≤ n →
      (y ∈ addBoxSet n x ↔ x ≤ y ∧ y.size = x.size + 1) := by
    intro x y hx hy
    rw [mem_addBoxSet_iff hx]
    exact ⟨fun h => ⟨h.1, h.2.1.symm⟩, fun h => ⟨h.1, h.2.symm, hy⟩⟩
  have hsz_le : ν.size ≤ lam.size := Finset.card_le_card hle
  -- Cases according to `lam.size - ν.size`.
  rcases (show lam.size = ν.size ∨ lam.size = ν.size + 1 ∨ lam.size = ν.size + 2 ∨
      ν.size + 3 ≤ lam.size by omega) with h0 | h1 | h2 | h3
  · -- Case `lam.size = ν.size`, so `lam = ν`.
    have heq : lam = ν := YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle (by
      unfold YoungDiagram.size at h0; omega)).symm
    subst heq
    have hEL : opComp (opE n) (opL a n t β) lam lam = 0 := by
      unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
      have ⟨h1, h2⟩ := mem_midDiags.mp hρ
      have hρeq : ρ = lam := le_antisymm h2 h1
      rw [hρeq]
      simp only [opE, hE_iff lam lam hlam hlam, show ¬ lam.size = lam.size + 1 by omega,
        and_false, ↓reduceIte, zero_mul]
    have hLE : opComp (opL a n t β) (opE n) lam lam = 0 := by
      unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
      have ⟨h1, h2⟩ := mem_midDiags.mp hρ
      have hρeq : ρ = lam := le_antisymm h2 h1
      rw [hρeq]
      simp only [opE, hE_iff lam lam hlam hlam, show ¬ lam.size = lam.size + 1 by omega,
        and_false, ↓reduceIte, mul_zero]
    rw [hEL, hLE]
    simp [opR]
  · -- Case `lam.size = ν.size + 1`.
    have hR1 : opR (K := K) n (t.val + 1) ν lam = 0 := by simp [opR, show ¬ lam.size = ν.size + 2 by omega]
    have hR0 : opR (K := K) n t.val ν lam = 0 := by simp [opR, show ¬ lam.size = ν.size + 2 by omega]
    rw [hR1, hR0, sub_zero]
    -- Every `ρ ∈ midDiags ν lam` has `ρ = ν` or `ρ = lam`.
    have hmid_eq : ∀ ρ ∈ midDiags ν lam, ρ = ν ∨ ρ = lam := by
      intro ρ hρ
      have ⟨ha, hb⟩ := mem_midDiags.mp hρ
      have hca : ν.size ≤ ρ.size := Finset.card_le_card ha
      have hcb : ρ.size ≤ lam.size := Finset.card_le_card hb
      rcases (show ρ.size = ν.size ∨ ρ.size = lam.size by omega) with h | h
      · left; exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le ha (by unfold YoungDiagram.size at h; omega)).symm
      · right; exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hb (by unfold YoungDiagram.size at h; omega))
    have hne : ν ≠ lam := fun h => by rw [h] at h1; omega
    have hEL : opComp (opE n) (opL a n t β) ν lam = opL a n t β ν ν := by
      unfold opComp
      rw [Finset.sum_eq_single ν]
      · simp [opE, hE_iff ν lam hν hlam, hle, h1]
      · intro ρ hρ hρne
        rcases hmid_eq ρ hρ with h | h
        · exact (hρne h).elim
        · rw [h]; simp [opE, hE_iff lam lam hlam hlam]
      · intro hnot; exact (hnot (mem_midDiags.mpr ⟨le_rfl, hle⟩)).elim
    have hLE : opComp (opL a n t β) (opE n) ν lam = opL a n t β lam lam := by
      unfold opComp
      rw [Finset.sum_eq_single lam]
      · simp [opE, hE_iff ν lam hν hlam, hle, h1]
      · intro ρ hρ hρne
        rcases hmid_eq ρ hρ with h | h
        · rw [h]; simp [opE, hE_iff ν ν hν hν]
        · exact (hρne h).elim
      · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hle, le_rfl⟩)).elim
    rw [hEL, hLE]
    by_cases ht : lam.rowLen t.val = ν.rowLen t.val + 1
    · -- Box added in row `t`.
      have hL_val : opL a n t β ν lam = 1 := by simp [opL, Ne.symm hne, hle, h1, ht]
      have hns : nodeSum a n lam - nodeSum a n ν =
          a ((t.val : ℤ) + 1 - (lam.rowLen t.val : ℤ)) -
          a ((t.val : ℤ) + 1 - (ν.rowLen t.val : ℤ)) := by
        simp only [nodeSum, ← Finset.sum_sub_distrib, nodeA]
        rw [Finset.sum_eq_single t]
        · intro i _ hi
          have hri := rowLen_eq_of_size_succ hle h1 ht i.val (fun h => hi (Fin.ext h))
          rw [hri, sub_self]
        · intro h; exact (h (mem_univ t)).elim
      rw [hL_val, mul_one, hns]
      simp only [opL, ↓reduceIte]
      ring
    · -- Box added in some row `s ≠ t`, so `lam.rowLen t = ν.rowLen t` and `opL ν lam = 0`.
      have hL_val : opL a n t β ν lam = 0 := by simp [opL, Ne.symm hne, ht]
      -- First `lam.rowLen t = ν.rowLen t`.
      have hrt : lam.rowLen t.val = ν.rowLen t.val := by
        have hle_t := rowLen_le_of_le hle t.val
        have hle_sum : lam.rowLen t.val - ν.rowLen t.val ≤ 1 := by
          have := Finset.single_le_sum (f := fun i => lam.rowLen i - ν.rowLen i)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr t.isLt)
          rw [Finset.sum_tsub_distrib _ (fun i _ => rowLen_le_of_le hle i),
            ← size_eq_sum_rowLen_of_length_le hlam, ← size_eq_sum_rowLen_of_length_le hν] at this
          omega
        omega
      rw [hL_val, mul_zero, zero_add]
      simp only [opL, ↓reduceIte, hrt, sub_self]
  · -- Case `lam.size = ν.size + 2`.
    have hL0 : opL a n t β ν lam = 0 := by
      simp only [opL]
      split_ifs with h1' h2'
      · rw [h1'] at h2; omega
      · omega
      · rfl
    rw [hL0, mul_zero, zero_add]
    -- In `opComp (opE n) (opL a n t β) ν lam` only the diagram `ρ` with `ρ.size = ν.size + 1` and
    -- `ρ.rowLen t = ν.rowLen t + 1` contributes, with value `1`. In
    -- `opComp (opL a n t β) (opE n) ν lam` only the diagram `ρ` with `ρ.size = ν.size + 1` and
    -- `lam.rowLen t = ρ.rowLen t + 1` contributes.
    have hEL : opComp (opE n) (opL a n t β) ν lam =
        if ∃ ρ ∈ midDiags ν lam, ρ.size = ν.size + 1 ∧ ρ.rowLen t.val = ν.rowLen t.val + 1
        then 1 else 0 := by
      unfold opComp
      split_ifs with hex
      · obtain ⟨ρ₀, hρ₀_mem, hρ₀_sz, hρ₀_t⟩ := hex
        have ⟨hρ₀_1, hρ₀_2⟩ := mem_midDiags.mp hρ₀_mem
        have hρ₀_len : ρ₀.length ≤ n := (length_le_of_le hρ₀_2).trans hlam
        rw [Finset.sum_eq_single ρ₀]
        · have hne' : ρ₀ ≠ ν := fun h => by rw [h] at hρ₀_sz; omega
          simp [opE, hE_iff ρ₀ lam hρ₀_len hlam, hρ₀_2, show lam.size = ρ₀.size + 1 by omega,
            opL, hne', hρ₀_1, hρ₀_sz, hρ₀_t]
        · intro ρ hρ hρne
          have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
          have hρ_len : ρ.length ≤ n := (length_le_of_le hρ2).trans hlam
          by_cases hsz' : ρ.size = ν.size + 1
          · by_cases ht' : ρ.rowLen t.val = ν.rowLen t.val + 1
            · obtain ⟨hl1, he1⟩ := eq_addRowBox_of_size_succ hρ₀_1 hρ₀_sz hρ₀_t
              obtain ⟨hl2, he2⟩ := eq_addRowBox_of_size_succ hρ1 hsz' ht'
              exact (hρne (by rw [he2, he1])).elim
            · have hne' : ρ ≠ ν := fun h => by rw [h] at hsz'; omega
              simp [opL, hne', ht']
          · simp [opE, hE_iff ρ lam hρ_len hlam, show ¬ lam.size = ρ.size + 1 by omega]
        · intro h; exact (h hρ₀_mem).elim
      · refine Finset.sum_eq_zero fun ρ hρ => ?_
        have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
        have hρ_len : ρ.length ≤ n := (length_le_of_le hρ2).trans hlam
        by_cases hsz' : ρ.size = ν.size + 1
        · have hne' : ρ ≠ ν := fun h => by rw [h] at hsz'; omega
          have hnt : ¬ ρ.rowLen t.val = ν.rowLen t.val + 1 := fun ht' => hex ⟨ρ, hρ, hsz', ht'⟩
          simp [opL, hne', hnt]
        · simp [opE, hE_iff ρ lam hρ_len hlam, show ¬ lam.size = ρ.size + 1 by omega]
    have hLE : opComp (opL a n t β) (opE n) ν lam =
        if ∃ ρ ∈ midDiags ν lam, ρ.size = ν.size + 1 ∧ lam.rowLen t.val = ρ.rowLen t.val + 1
        then 1 else 0 := by
      unfold opComp
      split_ifs with hex
      · obtain ⟨ρ₀, hρ₀_mem, hρ₀_sz, hρ₀_t⟩ := hex
        have ⟨hρ₀_1, hρ₀_2⟩ := mem_midDiags.mp hρ₀_mem
        have hρ₀_len : ρ₀.length ≤ n := (length_le_of_le hρ₀_2).trans hlam
        rw [Finset.sum_eq_single ρ₀]
        · have hne' : lam ≠ ρ₀ := fun h => by rw [h] at h2; omega
          simp [opE, hE_iff ν ρ₀ hν hρ₀_len, hρ₀_1, hρ₀_sz,
            opL, hne', hρ₀_2, show lam.size = ρ₀.size + 1 by omega, hρ₀_t]
        · intro ρ hρ hρne
          have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
          have hρ_len : ρ.length ≤ n := (length_le_of_le hρ2).trans hlam
          by_cases hsz' : ρ.size = ν.size + 1
          · by_cases ht' : lam.rowLen t.val = ρ.rowLen t.val + 1
            · -- `ρ` and `ρ₀` both have `lam = ρ + box_t`, so `ρ = ρ₀`.
              have heq : ρ = ρ₀ := by
                apply YoungDiagram.ext; ext ⟨r, c⟩
                simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
                by_cases hr : r = t.val
                · subst hr; omega
                · have h1' := rowLen_eq_of_size_succ hρ2 (by omega) ht' r hr
                  have h2' := rowLen_eq_of_size_succ hρ₀_2 (by omega) hρ₀_t r hr
                  omega
              exact (hρne heq).elim
            · have hne' : lam ≠ ρ := fun h => by rw [h] at h2; omega
              simp [opL, hne', ht']
          · simp [opE, hE_iff ν ρ hν hρ_len, hsz']
        · intro h; exact (h hρ₀_mem).elim
      · refine Finset.sum_eq_zero fun ρ hρ => ?_
        have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
        have hρ_len : ρ.length ≤ n := (length_le_of_le hρ2).trans hlam
        by_cases hsz' : ρ.size = ν.size + 1
        · have hne' : lam ≠ ρ := fun h => by rw [h] at h2; omega
          have hnt : ¬ lam.rowLen t.val = ρ.rowLen t.val + 1 := fun ht' => hex ⟨ρ, hρ, hsz', ht'⟩
          simp [opL, hne', hnt]
        · simp [opE, hE_iff ν ρ hν hρ_len, hsz']
    rw [hEL, hLE]
    -- `P₁` says that the box in row `t` can be added first, `P₂` that it can be added second.
    set P₁ := ∃ ρ ∈ midDiags ν lam, ρ.size = ν.size + 1 ∧ ρ.rowLen t.val = ν.rowLen t.val + 1
    set P₂ := ∃ ρ ∈ midDiags ν lam, ρ.size = ν.size + 1 ∧ lam.rowLen t.val = ρ.rowLen t.val + 1
    -- `P₁` holds iff `lam.rowLen t ≥ ν.rowLen t + 1` and `t = 0 ∨ ν.rowLen t < ν.rowLen (t - 1)`.
    have hP1 : P₁ ↔ ν.rowLen t.val + 1 ≤ lam.rowLen t.val ∧
        (t.val = 0 ∨ ν.rowLen t.val < ν.rowLen (t.val - 1)) := by
      constructor
      · rintro ⟨ρ, hρ, hsz', ht'⟩
        have ⟨h1', h2'⟩ := mem_midDiags.mp hρ
        have hrt := rowLen_le_of_le h2' t.val
        obtain ⟨hleg, _⟩ := eq_addRowBox_of_size_succ h1' hsz' ht'
        exact ⟨by omega, hleg⟩
      · rintro ⟨hrt, hleg⟩
        let ρ := addRowBox ν t.val hleg
        have hρ_le1 : ν ≤ ρ := fun c hc => by
          rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
          rw [addRowBox_rowLen]; split_ifs with h
          · rw [h] at hc; omega
          · exact hc
        have hρ_le2 : ρ ≤ lam := fun c hc => by
          rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
          rw [addRowBox_rowLen] at hc
          split_ifs at hc with h
          · rw [h]; omega
          · exact lt_of_lt_of_le hc (rowLen_le_of_le hle c.1)
        have hρ_sz : ρ.size = ν.size + 1 := by
          have hρ_len : ρ.length ≤ n := (length_le_of_le hρ_le2).trans hlam
          rw [size_eq_sum_rowLen_of_length_le hρ_len, size_eq_sum_rowLen_of_length_le hν]
          have hdiff : ∑ r ∈ Finset.range n, (ρ.rowLen r - ν.rowLen r) = 1 := by
            rw [Finset.sum_eq_single t.val]
            · simp [ρ, addRowBox_rowLen]
            · intro r _ hr; simp [ρ, addRowBox_rowLen, hr]
            · intro h; exact (h (Finset.mem_range.mpr t.isLt)).elim
          rw [Finset.sum_tsub_distrib _ (fun r _ => rowLen_le_of_le hρ_le1 r)] at hdiff
          have hsum_le : ∑ r ∈ Finset.range n, ν.rowLen r ≤ ∑ r ∈ Finset.range n, ρ.rowLen r :=
            Finset.sum_le_sum fun r _ => rowLen_le_of_le hρ_le1 r
          omega
        refine ⟨ρ, mem_midDiags.mpr ⟨hρ_le1, hρ_le2⟩, hρ_sz, ?_⟩
        simp [ρ, addRowBox_rowLen]
    -- `P₂` holds iff `lam.rowLen t ≥ ν.rowLen t + 1` and `lam.rowLen (t + 1) < lam.rowLen t`.
    have hP2 : P₂ ↔ ν.rowLen t.val + 1 ≤ lam.rowLen t.val ∧
        lam.rowLen (t.val + 1) < lam.rowLen t.val := by
      constructor
      · rintro ⟨ρ, hρ, hsz', ht'⟩
        have ⟨h1', h2'⟩ := mem_midDiags.mp hρ
        have hrt := rowLen_le_of_le h1' t.val
        have hanti := ρ.rowLen_anti t.val (t.val + 1) (by omega)
        have hnext := rowLen_eq_of_size_succ h2' (by omega) ht' (t.val + 1) (by omega)
        exact ⟨by omega, by omega⟩
      · rintro ⟨hrt, hdrop⟩
        -- Build `ρ` by removing `(t, lam.rowLen t - 1)` from `lam`.
        let cell : ℕ × ℕ := (t.val, lam.rowLen t.val - 1)
        have hcell_mem : cell ∈ lam.cells :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have hlow : IsLowerSet ((lam.cells.erase cell : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
          intro x y hyx hx
          simp only [Finset.mem_coe, Finset.mem_erase] at hx ⊢
          refine ⟨fun hy => ?_, lam.isLowerSet hyx hx.2⟩
          subst hy
          have h1' : t.val ≤ x.1 := hyx.1
          have h2' : lam.rowLen t.val - 1 ≤ x.2 := hyx.2
          have hx_row : x.2 < lam.rowLen x.1 := YoungDiagram.mem_iff_lt_rowLen.mp hx.2
          by_cases heq1 : x.1 = t.val
          · have : x.2 = lam.rowLen t.val - 1 := by rw [heq1] at hx_row; omega
            exact hx.1 (Prod.ext heq1 this)
          · have hanti := lam.rowLen_anti (t.val + 1) x.1 (by omega)
            omega
        let ρ : YoungDiagram := ⟨lam.cells.erase cell, hlow⟩
        have hρ_row : ∀ r, ρ.rowLen r = if r = t.val then lam.rowLen t.val - 1 else lam.rowLen r := by
          intro r
          apply le_antisymm
          · by_contra hgt; push Not at hgt
            have hmem : (r, if r = t.val then lam.rowLen t.val - 1 else lam.rowLen r) ∈ ρ :=
              YoungDiagram.mem_iff_lt_rowLen.mpr hgt
            change _ ∈ lam.cells.erase cell at hmem
            rw [Finset.mem_erase] at hmem
            split_ifs at hmem with hr
            · exact hmem.1 (Prod.ext hr rfl)
            · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hmem.2)
          · by_cases hpos : (if r = t.val then lam.rowLen t.val - 1 else lam.rowLen r) = 0
            · rw [hpos]; exact Nat.zero_le _
            · have hmem : (r, (if r = t.val then lam.rowLen t.val - 1 else lam.rowLen r) - 1) ∈ ρ := by
                change _ ∈ lam.cells.erase cell
                rw [Finset.mem_erase]
                refine ⟨fun h => ?_, YoungDiagram.mem_iff_lt_rowLen.mpr ?_⟩
                · have h1' : r = t.val := (Prod.mk.inj h).1
                  have h2' : (if r = t.val then lam.rowLen t.val - 1 else lam.rowLen r) - 1 = lam.rowLen t.val - 1 :=
                    (Prod.mk.inj h).2
                  subst h1'; simp at h2' hpos; omega
                · split_ifs at hpos ⊢ with hr
                  · rw [hr]; omega
                  · omega
              have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
              omega
        refine ⟨ρ, mem_midDiags.mpr ⟨?_, ?_⟩, ?_, ?_⟩
        · intro c hc; rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
          rw [hρ_row c.1]
          split_ifs with hr
          · rw [hr] at hc; omega
          · exact lt_of_lt_of_le hc (rowLen_le_of_le hle c.1)
        · intro c hc; exact (Finset.mem_erase.mp hc).2
        · change (lam.cells.erase cell).card = ν.size + 1
          rw [Finset.card_erase_of_mem hcell_mem]
          change lam.cells.card = ν.size + 2 at h2; omega
        · rw [hρ_row t.val, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]; omega
    -- `P₁ ∧ ¬ P₂` holds iff `opR n (t + 1) ν lam = 1`, and `¬ P₁ ∧ P₂` iff `opR n t ν lam = 1`.
    have hR_succ : (P₁ ∧ ¬ P₂) ↔
        (0 < t.val + 1 ∧ t.val + 1 < n ∧ ν.rowLen t.val = ν.rowLen (t.val + 1) ∧
          ν ≤ lam ∧ lam.size = ν.size + 2 ∧
          lam.rowLen t.val = ν.rowLen t.val + 1 ∧ lam.rowLen (t.val + 1) = ν.rowLen (t.val + 1) + 1) := by
      rw [hP1, hP2]
      constructor
      · rintro ⟨⟨hrt, hleg⟩, hnot2⟩
        have hdrop : ¬ lam.rowLen (t.val + 1) < lam.rowLen t.val := fun h => hnot2 ⟨hrt, h⟩
        have hanti_lam := lam.rowLen_anti t.val (t.val + 1) (by omega)
        have heq_lam : lam.rowLen (t.val + 1) = lam.rowLen t.val := by omega
        -- Since `lam.rowLen t ≥ ν.rowLen t + 1` and `lam.rowLen (t+1) = lam.rowLen t`,
        -- we have `(lam t - ν t) + (lam (t+1) - ν (t+1)) ≥ 1 + 1 = 2` (since `ν (t+1) ≤ ν t`).
        have hanti_ν := ν.rowLen_anti t.val (t.val + 1) (by omega)
        have hsum_le : (lam.rowLen t.val - ν.rowLen t.val) +
            (lam.rowLen (t.val + 1) - ν.rowLen (t.val + 1)) ≤ 2 := by
          let m := max lam.length (t.val + 2)
          have hlam_m : lam.length ≤ m := le_max_left _ _
          have hν_m : ν.length ≤ m := (length_le_of_le hle).trans hlam_m
          have htot : ∑ i ∈ Finset.range m, (lam.rowLen i - ν.rowLen i) = 2 := by
            rw [Finset.sum_tsub_distrib _ (fun i _ => rowLen_le_of_le hle i),
              ← size_eq_sum_rowLen_of_length_le hlam_m, ← size_eq_sum_rowLen_of_length_le hν_m]
            omega
          rw [← htot]
          have hsub : ∑ i ∈ ({t.val, t.val + 1} : Finset ℕ), (lam.rowLen i - ν.rowLen i) ≤
              ∑ i ∈ Finset.range m, (lam.rowLen i - ν.rowLen i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
              (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (by omega)] at hsub
          exact hsub
        have hlt_n : t.val + 1 < n := by
          by_contra hge; push Not at hge
          have h0' : lam.rowLen (t.val + 1) = 0 :=
            YoungDiagram.rowLen_eq_zero_of_length_le (hlam.trans hge)
          omega
        exact ⟨by omega, hlt_n, by omega, hle, h2, by omega, by omega⟩
      · rintro ⟨_, _, hνeq, _, _, hlt1, hlt2⟩
        refine ⟨⟨by omega, ?_⟩, fun ⟨_, hdrop⟩ => by omega⟩
        by_cases ht0 : t.val = 0
        · exact Or.inl ht0
        · right
          have hprev := rowLen_eq_of_size_add_two hle h2 (by omega : t.val ≠ t.val + 1) hlt1 hlt2
            (t.val - 1) (by omega) (by omega)
          have hanti_lam := lam.rowLen_anti (t.val - 1) t.val (by omega)
          omega
    have hR_curr : (¬ P₁ ∧ P₂) ↔
        (0 < t.val ∧ t.val < n ∧ ν.rowLen (t.val - 1) = ν.rowLen t.val ∧
          ν ≤ lam ∧ lam.size = ν.size + 2 ∧
          lam.rowLen (t.val - 1) = ν.rowLen (t.val - 1) + 1 ∧ lam.rowLen t.val = ν.rowLen t.val + 1) := by
      rw [hP1, hP2]
      constructor
      · rintro ⟨hnot1, ⟨hrt, hdrop⟩⟩
        have ht0 : 0 < t.val := by
          by_contra h0; push Not at h0
          exact hnot1 ⟨hrt, Or.inl (by omega)⟩
        have hanti_ν := ν.rowLen_anti (t.val - 1) t.val (by omega)
        have hνeq : ν.rowLen (t.val - 1) = ν.rowLen t.val := by
          by_contra hne'; exact hnot1 ⟨hrt, Or.inr (by omega)⟩
        have hanti_lam := lam.rowLen_anti (t.val - 1) t.val (by omega)
        have hsum_le : (lam.rowLen (t.val - 1) - ν.rowLen (t.val - 1)) +
            (lam.rowLen t.val - ν.rowLen t.val) ≤ 2 := by
          have htot : ∑ i ∈ Finset.range n, (lam.rowLen i - ν.rowLen i) = 2 := by
            rw [Finset.sum_tsub_distrib _ (fun i _ => rowLen_le_of_le hle i),
              ← size_eq_sum_rowLen_of_length_le hlam, ← size_eq_sum_rowLen_of_length_le hν]
            omega
          rw [← htot]
          have hsub : ∑ i ∈ ({t.val - 1, t.val} : Finset ℕ), (lam.rowLen i - ν.rowLen i) ≤
              ∑ i ∈ Finset.range n, (lam.rowLen i - ν.rowLen i) :=
            Finset.sum_le_sum_of_subset_of_nonneg (by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by have := t.isLt; omega))
              (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_pair (by omega)] at hsub
          exact hsub
        exact ⟨ht0, t.isLt, hνeq, hle, h2, by omega, by omega⟩
      · rintro ⟨ht0, _, hνeq, _, _, hlt1, hlt2⟩
        refine ⟨fun ⟨_, hleg⟩ => by rcases hleg with h | h <;> omega, ⟨by omega, ?_⟩⟩
        have hnext := rowLen_eq_of_size_add_two hle h2 (by omega : t.val - 1 ≠ t.val) hlt1 hlt2
          (t.val + 1) (by omega) (by omega)
        have hanti_ν := ν.rowLen_anti t.val (t.val + 1) (by omega)
        omega
    -- Rewrite `opR` using `hR_succ` and `hR_curr`.
    have hRs_val : opR (K := K) n (t.val + 1) ν lam = if P₁ ∧ ¬ P₂ then 1 else 0 := by
      simp only [opR, Nat.add_sub_cancel, hR_succ]
    have hRc_val : opR (K := K) n t.val ν lam = if ¬ P₁ ∧ P₂ then 1 else 0 := by
      simp only [opR, hR_curr]
    rw [hRs_val, hRc_val]
    change (if P₁ then (1 : K) else 0) - (if P₂ then 1 else 0) =
      (if P₁ ∧ ¬ P₂ then 1 else 0) - (if ¬ P₁ ∧ P₂ then 1 else 0)
    by_cases hp1 : P₁ <;> by_cases hp2 : P₂ <;> simp [hp1, hp2]
  · -- Case `lam.size ≥ ν.size + 3`: every term is `0`.
    have hR1 : opR (K := K) n (t.val + 1) ν lam = 0 := by simp [opR, show ¬ lam.size = ν.size + 2 by omega]
    have hR0 : opR (K := K) n t.val ν lam = 0 := by simp [opR, show ¬ lam.size = ν.size + 2 by omega]
    have hL0 : opL a n t β ν lam = 0 := by
      simp only [opL]; split_ifs with h1' h2'
      · rw [h1'] at h3; omega
      · omega
      · rfl
    have hEL : opComp (opE n) (opL a n t β) ν lam = 0 := by
      unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
      have ⟨_, h2'⟩ := mem_midDiags.mp hρ
      have hρ_len : ρ.length ≤ n := (length_le_of_le h2').trans hlam
      by_cases hsz' : lam.size = ρ.size + 1
      · simp only [opL]; split_ifs with ha hb
        · rw [ha] at hsz'; omega
        · omega
        · rw [mul_zero]
      · simp [opE, hE_iff ρ lam hρ_len hlam, hsz']
    have hLE : opComp (opL a n t β) (opE n) ν lam = 0 := by
      unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
      have ⟨_, h2'⟩ := mem_midDiags.mp hρ
      have hρ_len : ρ.length ≤ n := (length_le_of_le h2').trans hlam
      by_cases hsz' : ρ.size = ν.size + 1
      · simp only [opL]; split_ifs with ha hb
        · rw [ha] at h3; omega
        · omega
        · rw [zero_mul]
      · simp [opE, hE_iff ν ρ hν hρ_len, hsz']
    rw [hL0, hEL, hLE, hR1, hR0]; ring

/-- **Second relation for one box.** For `0 < k < n`, `L_{k,β} R_k = R_k L_{k-1,β}`. -/
theorem opL_comp_opR {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (β : K) (ν lam : YoungDiagram) :
    opComp (opL a n ⟨k, hkn⟩ β) (opR n k) ν lam =
      opComp (opR n k) (opL a n ⟨k - 1, by omega⟩ β) ν lam := by
  -- Left side: if `opR n k ν ρ ≠ 0`, the rows `k - 1` and `k` of `ρ` have the same length, so no
  -- box can be added to row `k` of `ρ`. Only `ρ = lam` contributes, with the factor
  -- `a (k + 1 - lam.rowLen k) - β`. Right side: `ρ = ν` contributes
  -- `(a (k - ν.rowLen (k - 1)) - β) * opR n k ν lam`. If `ρ` has one more box in row `k - 1`, this
  -- row is longer than row `k`, so `opR n k ρ lam = 0`.
  have hLHS : opComp (opL a n ⟨k, hkn⟩ β) (opR n k) ν lam =
      (a ((k : ℤ) + 1 - (lam.rowLen k : ℤ)) - β) * opR n k ν lam := by
    by_cases hle : ν ≤ lam
    swap
    · rw [isUpperTri_opComp ν lam hle, isUpperTri_opR n k ν lam hle, mul_zero]
    unfold opComp
    rw [Finset.sum_eq_single lam]
    · simp [opL]
    · intro ρ hρ hρne
      by_cases hR : opR (K := K) n k ν ρ = 0
      · rw [hR, mul_zero]
      · have hcond : 0 < k ∧ k < n ∧ ν.rowLen (k - 1) = ν.rowLen k ∧ ν ≤ ρ ∧ ρ.size = ν.size + 2 ∧
            ρ.rowLen (k - 1) = ν.rowLen (k - 1) + 1 ∧ ρ.rowLen k = ν.rowLen k + 1 := by
          by_contra hn; exact hR (by simp [opR, hn])
        obtain ⟨_, _, hνeq, _, _, hρ1, hρ2⟩ := hcond
        have hL0 : opL a n ⟨k, hkn⟩ β ρ lam = 0 := by
          simp only [opL, Ne.symm hρne, ↓reduceIte]
          rw [ite_eq_right_iff]
          rintro ⟨h1, h2, h3⟩
          have hprev := rowLen_eq_of_size_succ h1 h2 h3 (k - 1) (by omega)
          have hanti := lam.rowLen_anti (k - 1) k (by omega)
          omega
        rw [hL0, zero_mul]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hle, le_rfl⟩)).elim
  have hRHS : opComp (opR n k) (opL a n ⟨k - 1, by omega⟩ β) ν lam =
      opR n k ν lam * (a (((k - 1 : ℕ) : ℤ) + 1 - (ν.rowLen (k - 1) : ℤ)) - β) := by
    by_cases hle : ν ≤ lam
    swap
    · rw [isUpperTri_opComp ν lam hle, isUpperTri_opR n k ν lam hle, zero_mul]
    unfold opComp
    rw [Finset.sum_eq_single ν]
    · simp [opL]
    · intro ρ hρ hρne
      by_cases hL : opL a n ⟨k - 1, by omega⟩ β ν ρ = 0
      · rw [hL, mul_zero]
      · have hcond : ν ≤ ρ ∧ ρ.size = ν.size + 1 ∧ ρ.rowLen (k - 1) = ν.rowLen (k - 1) + 1 := by
          by_contra hn; exact hL (by simp [opL, hρne, hn])
        obtain ⟨h1, h2, h3⟩ := hcond
        have hnext := rowLen_eq_of_size_succ h1 h2 h3 k (by omega)
        have hanti := ν.rowLen_anti (k - 1) k (by omega)
        have hR0 : opR (K := K) n k ρ lam = 0 := by
          simp only [opR]
          rw [ite_eq_right_iff]
          intro hc; omega
        rw [hR0, zero_mul]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨le_rfl, hle⟩)).elim
  rw [hLHS, hRHS]
  by_cases hR : opR (K := K) n k ν lam = 0
  · rw [hR, mul_zero, zero_mul]
  · have hcond : 0 < k ∧ k < n ∧ ν.rowLen (k - 1) = ν.rowLen k ∧ ν ≤ lam ∧ lam.size = ν.size + 2 ∧
        lam.rowLen (k - 1) = ν.rowLen (k - 1) + 1 ∧ lam.rowLen k = ν.rowLen k + 1 := by
      by_contra hn; exact hR (by simp [opR, hn])
    obtain ⟨_, _, hνeq, _, _, _, hlamk⟩ := hcond
    have harg : (k : ℤ) + 1 - (lam.rowLen k : ℤ) =
        ((k - 1 : ℕ) : ℤ) + 1 - (ν.rowLen (k - 1) : ℤ) := by omega
    rw [harg, mul_comm]

/-! ### Operators for one column -/

/-- The diagram `lam` contains `ν`, each row is longer by at most one box, and the rows that are
longer have their index in `S`. -/
def IsVStripOn (n : ℕ) (S : Finset (Fin n)) (ν lam : YoungDiagram) : Prop :=
  ν ≤ lam ∧ (∀ r : ℕ, lam.rowLen r ≤ ν.rowLen r + 1) ∧
    ∀ r : ℕ, ν.rowLen r < lam.rowLen r → ∃ hr : r < n, ⟨r, hr⟩ ∈ S

/-- The operator of a tableau column with set of entries `S`. If `lam` is obtained from `ν` by
adding boxes in some of the rows `t ∈ S`, at most one in each, its value is the product of
`a_{t+1-ν_t} - b_{t+1+r_t}` over the remaining `t ∈ S`, where `r_t` is the number of elements of `S`
greater than `t`. Otherwise it is zero. The entries `t` whose row becomes longer are the barred
ones, and `r_t` is the row of the column in which `t` occurs. -/
def colWeight {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (S : Finset (Fin n))
    (ν lam : YoungDiagram) : K :=
  if IsVStripOn n S ν lam then
    ∏ t ∈ S.filter (fun t => lam.rowLen t.val = ν.rowLen t.val),
      (a ((t.val : ℤ) + 1 - (ν.rowLen t.val : ℤ)) -
        b ((t.val : ℤ) + 1 + ((S.filter (fun u => t < u)).card : ℤ)))
  else 0

/-- The operator `colWeight a b n S` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_colWeight {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (S : Finset (Fin n)) :
    IsUpperTri (colWeight a b n S) := by
  intro ν lam h
  simp only [colWeight]
  rw [ite_eq_right_iff]
  intro hv; exact (h hv.1).elim

/-- The operator of the empty column is the identity. -/
theorem colWeight_empty {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (ν lam : YoungDiagram) :
    colWeight a b n ∅ ν lam = opId ν lam := by
  simp only [colWeight, opId, Finset.filter_empty, Finset.prod_empty]
  by_cases heq : ν = lam
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h => (h ⟨le_rfl, fun _ => by omega, fun _ hlt => (lt_irrefl _ hlt).elim⟩).elim),
      ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  · rw [ite_eq_right_iff.mpr (fun hv => by
      exfalso; apply heq; apply YoungDiagram.ext; ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      have h1 := rowLen_le_of_le hv.1 r
      have h2 : ¬ ν.rowLen r < lam.rowLen r := fun hlt => by
        obtain ⟨_, hm⟩ := hv.2.2 r hlt; simp at hm
      omega),
      ite_eq_right_iff.mpr (fun h => (heq h).elim)]

/-- Let `t` be greater than all elements of `S`. The operator of the column `S ∪ {t}` is `L_{t,β}`
with `β = b_{t+1}`, composed with the operator of `S` for the parameters `b` shifted by one. -/
theorem colWeight_insert_gt {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ)
    {t : Fin n} {S : Finset (Fin n)} (hS : ∀ u ∈ S, u < t)
    {ν lam : YoungDiagram} :
    colWeight a b n (insert t S) ν lam =
      opComp (opL a n t (b ((t.val : ℤ) + 1))) (colWeight a (fun k => b (k + 1)) n S) ν lam := by
  have ht_not : t ∉ S := fun hm => lt_irrefl t (hS t hm)
  -- Only one diagram `ρ` contributes to the right side. It agrees with `ν` in row `t` and with
  -- `lam` in all other rows.
  by_cases hv : IsVStripOn n (insert t S) ν lam
  · -- Construct this diagram `ρ₀`.
    have hlow : IsLowerSet ((lam.cells.filter (fun c => c.1 ≠ t.val ∨ c.2 < ν.rowLen t.val) :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro x y hyx hx
      simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      refine ⟨lam.isLowerSet hyx hx.1, ?_⟩
      by_cases hy1 : y.1 = t.val
      · right
        by_cases hx1 : x.1 = t.val
        · rcases hx.2 with h | h
          · exact (h hx1).elim
          · exact lt_of_le_of_lt hyx.2 h
        · -- `y.1 = t < x.1`. All elements of `S` are `< t`, so `lam.rowLen x.1 = ν.rowLen x.1`.
          have hx_gt : t.val < x.1 := by have := hyx.1; omega
          have hlam_eq : lam.rowLen x.1 = ν.rowLen x.1 := by
            have h1 := rowLen_le_of_le hv.1 x.1
            by_contra hne
            obtain ⟨hxlt, hxm⟩ := hv.2.2 x.1 (by omega)
            rw [Finset.mem_insert] at hxm
            rcases hxm with h | h
            · have := congrArg Fin.val h; dsimp at this; omega
            · have := hS _ h; change x.1 < t.val at this; omega
          have hx_lt := YoungDiagram.mem_iff_lt_rowLen.mp hx.1
          have hanti := ν.rowLen_anti t.val x.1 (by omega)
          have hy2 := hyx.2
          omega
      · exact Or.inl hy1
    let ρ₀ : YoungDiagram := ⟨lam.cells.filter (fun c => c.1 ≠ t.val ∨ c.2 < ν.rowLen t.val), hlow⟩
    have hρ₀_row : ∀ r, ρ₀.rowLen r = if r = t.val then ν.rowLen t.val else lam.rowLen r := by
      intro r
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hmem : (r, if r = t.val then ν.rowLen t.val else lam.rowLen r) ∈ ρ₀ :=
          YoungDiagram.mem_iff_lt_rowLen.mpr hgt
        change _ ∈ lam.cells.filter _ at hmem
        rw [Finset.mem_filter] at hmem
        split_ifs at hmem with hr
        · rcases hmem.2 with h | h
          · exact h hr
          · exact lt_irrefl _ h
        · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hmem.1)
      · by_cases hpos : (if r = t.val then ν.rowLen t.val else lam.rowLen r) = 0
        · rw [hpos]; exact Nat.zero_le _
        · have hmem : (r, (if r = t.val then ν.rowLen t.val else lam.rowLen r) - 1) ∈ ρ₀ := by
            change _ ∈ lam.cells.filter _
            rw [Finset.mem_filter]
            refine ⟨YoungDiagram.mem_iff_lt_rowLen.mpr ?_, ?_⟩
            · split_ifs at hpos ⊢ with hr
              · have := rowLen_le_of_le hv.1 t.val; rw [hr]; omega
              · omega
            · split_ifs at hpos ⊢ with hr
              · right; omega
              · left; exact hr
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          omega
    have hρ₀_le1 : ν ≤ ρ₀ := by
      intro c hc; rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
      rw [hρ₀_row c.1]; split_ifs with hr
      · rw [hr] at hc; exact hc
      · exact lt_of_lt_of_le hc (rowLen_le_of_le hv.1 c.1)
    have hρ₀_le2 : ρ₀ ≤ lam := fun c hc => (Finset.mem_filter.mp hc).1
    have hρ₀_vstrip : IsVStripOn n S ν ρ₀ := by
      refine ⟨hρ₀_le1, fun r => ?_, fun r hlt => ?_⟩
      · rw [hρ₀_row r]; split_ifs with hr
        · rw [hr]; omega
        · exact hv.2.1 r
      · rw [hρ₀_row r] at hlt
        split_ifs at hlt with hr
        · rw [hr] at hlt; exact (lt_irrefl _ hlt).elim
        · obtain ⟨hrn, hm⟩ := hv.2.2 r hlt
          rw [Finset.mem_insert] at hm
          rcases hm with heq | hm
          · exact (hr (congrArg Fin.val heq)).elim
          · exact ⟨hrn, hm⟩
    -- The sum on the right side has the single term `ρ = ρ₀`.
    unfold opComp
    rw [Finset.sum_eq_single ρ₀]
    · -- Evaluate at `ρ = ρ₀`.
      have hcard_u : ∀ u ∈ S,
          ((insert t S).filter (fun w => u < w)).card = (S.filter (fun w => u < w)).card + 1 := by
        intro u hu
        rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h => (h (hS u hu)).elim),
          Finset.card_insert_of_notMem (by simp [ht_not])]
      have hcard_t : ((insert t S).filter (fun w => t < w)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact lt_irrefl _
        · exact not_lt.mpr (le_of_lt (hS u hu))
      have hfilt_eq : S.filter (fun u => ρ₀.rowLen u.val = ν.rowLen u.val) =
          S.filter (fun u => lam.rowLen u.val = ν.rowLen u.val) := by
        refine Finset.filter_congr fun u hu => ?_
        have hne : u.val ≠ t.val := fun h => lt_irrefl t (Fin.ext h ▸ hS u hu)
        rw [hρ₀_row u.val, ite_eq_right_iff.mpr (fun h => (hne h).elim)]
      have hS_prod : colWeight a (fun k => b (k + 1)) n S ν ρ₀ =
          ∏ u ∈ S.filter (fun u => lam.rowLen u.val = ν.rowLen u.val),
            (a ((u.val : ℤ) + 1 - (ν.rowLen u.val : ℤ)) -
              b ((u.val : ℤ) + 1 + (((insert t S).filter (fun w => u < w)).card : ℤ))) := by
        rw [colWeight, ite_eq_left_iff.mpr (fun h => (h hρ₀_vstrip).elim), hfilt_eq]
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [hcard_u u (Finset.mem_filter.mp hu).1]
        have harg : (u.val : ℤ) + 1 + ((S.filter (fun w => u < w)).card : ℤ) + 1 =
            (u.val : ℤ) + 1 + (((S.filter (fun w => u < w)).card + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rw [harg]
      rw [colWeight, ite_eq_left_iff.mpr (fun h => (h hv).elim), hS_prod]
      by_cases hteq : lam.rowLen t.val = ν.rowLen t.val
      · -- `t` is unbarred and `lam = ρ₀`.
        have hlam_eq : lam = ρ₀ := by
          apply YoungDiagram.ext; ext ⟨r, c⟩
          simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hρ₀_row]
          split_ifs with hr
          · subst hr; rw [hteq]
          · rfl
        rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h => (h hteq).elim),
          Finset.prod_insert (by simp [ht_not]), hcard_t, Nat.cast_zero, add_zero]
        simp only [opL, hlam_eq, ↓reduceIte, hρ₀_row t.val]
      · -- `t` is barred and `lam.rowLen t = ν.rowLen t + 1`.
        have hlt1 := rowLen_le_of_le hv.1 t.val
        have hlt2 := hv.2.1 t.val
        have ht_succ : lam.rowLen t.val = ν.rowLen t.val + 1 := by omega
        have hne_lam : lam ≠ ρ₀ := fun h => by
          have := congrArg (fun d => d.rowLen t.val) h
          rw [hρ₀_row t.val] at this; simp at this; omega
        have hsz_lam : lam.size = ρ₀.size + 1 := by
          let m := max lam.length (t.val + 1)
          have hlam_m : lam.length ≤ m := le_max_left _ _
          have hρ_m : ρ₀.length ≤ m := (length_le_of_le hρ₀_le2).trans hlam_m
          rw [size_eq_sum_rowLen_of_length_le hlam_m, size_eq_sum_rowLen_of_length_le hρ_m]
          have hdiff : ∑ r ∈ Finset.range m, (lam.rowLen r - ρ₀.rowLen r) = 1 := by
            rw [Finset.sum_eq_single t.val]
            · rw [hρ₀_row t.val]; simp [ht_succ]
            · intro r _ hr; rw [hρ₀_row r, ite_eq_right_iff.mpr (fun h => (hr h).elim), Nat.sub_self]
            · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
          rw [Finset.sum_tsub_distrib _ (fun r _ => rowLen_le_of_le hρ₀_le2 r)] at hdiff
          have hsum_le : ∑ r ∈ Finset.range m, ρ₀.rowLen r ≤ ∑ r ∈ Finset.range m, lam.rowLen r :=
            Finset.sum_le_sum fun r _ => rowLen_le_of_le hρ₀_le2 r
          omega
        have hL1 : opL a n t (b ((t.val : ℤ) + 1)) ρ₀ lam = 1 := by
          simp only [opL, hne_lam, ↓reduceIte, hρ₀_row t.val]
          rw [ite_eq_left_iff.mpr (fun h => (h ⟨hρ₀_le2, hsz_lam, ht_succ⟩).elim)]
        rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h => (hteq h).elim), hL1, one_mul]
    · -- Any `ρ ≠ ρ₀` in `midDiags ν lam` contributes `0`.
      intro ρ hρ hρne
      by_cases hvρ : IsVStripOn n S ν ρ
      swap
      · simp [colWeight, hvρ]
      by_cases hL : opL a n t (b ((t.val : ℤ) + 1)) ρ lam = 0
      · rw [hL, zero_mul]
      · -- Both factors nonzero force `ρ = ρ₀`.
        exfalso; apply hρne
        -- First `ρ.rowLen t = ν.rowLen t` since `t ∉ S` and `IsVStripOn n S ν ρ`.
        have hρt : ρ.rowLen t.val = ν.rowLen t.val := by
          have h1 := rowLen_le_of_le hvρ.1 t.val
          by_contra hne
          obtain ⟨_, hm⟩ := hvρ.2.2 t.val (by omega)
          exact ht_not (by convert hm)
        -- Second, for `r ≠ t`, `ρ.rowLen r = lam.rowLen r` from `opL ≠ 0`.
        have hρr : ∀ r, r ≠ t.val → ρ.rowLen r = lam.rowLen r := by
          intro r hr
          simp only [opL] at hL
          split_ifs at hL with h1 h2
          · rw [h1]
          · exact (rowLen_eq_of_size_succ h2.1 h2.2.1 h2.2.2 r hr).symm
          · exact (hL rfl).elim
        apply YoungDiagram.ext; ext ⟨r, c⟩
        simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hρ₀_row]
        split_ifs with hr
        · subst hr; rw [hρt]
        · rw [hρr r hr]
    · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hρ₀_le1, hρ₀_le2⟩)).elim
  · -- `¬ IsVStripOn n (insert t S) ν lam`: LHS is `0` and every RHS term is `0`.
    rw [colWeight, ite_eq_right_iff.mpr (fun h => (hv h).elim)]
    symm; unfold opComp
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    by_cases hvρ : IsVStripOn n S ν ρ
    swap
    · simp [colWeight, hvρ]
    by_cases hL : opL a n t (b ((t.val : ℤ) + 1)) ρ lam = 0
    · rw [hL, zero_mul]
    · exfalso; apply hv
      simp only [opL] at hL
      split_ifs at hL with h1 h2
      · subst h1
        exact ⟨hvρ.1, hvρ.2.1, fun r hlt =>
          let ⟨hrn, hm⟩ := hvρ.2.2 r hlt
          ⟨hrn, Finset.mem_insert_of_mem hm⟩⟩
      · obtain ⟨hρlam, hsz', ht'⟩ := h2
        refine ⟨le_trans hvρ.1 hρlam, fun r => ?_, fun r hlt => ?_⟩
        · by_cases hr : r = t.val
          · subst hr
            have hρt : ρ.rowLen t.val = ν.rowLen t.val := by
              have h1' := rowLen_le_of_le hvρ.1 t.val
              by_contra hne
              obtain ⟨_, hm⟩ := hvρ.2.2 t.val (by omega)
              exact ht_not (by convert hm)
            omega
          · rw [rowLen_eq_of_size_succ hρlam hsz' ht' r hr]
            exact hvρ.2.1 r
        · by_cases hr : r = t.val
          · subst hr; exact ⟨t.isLt, Finset.mem_insert_self t S⟩
          · rw [rowLen_eq_of_size_succ hρlam hsz' ht' r hr] at hlt
            obtain ⟨hrn, hm⟩ := hvρ.2.2 r hlt
            exact ⟨hrn, Finset.mem_insert_of_mem hm⟩
      · exact (hL rfl).elim

/-- The sum of the operators `colWeight a b n S` over the sets `S` of `h` rows with index less than
`m`. -/
def colOpBound {K : Type*} [CommRing K] (a b : ℤ → K) (n h m : ℕ)
    (ν lam : YoungDiagram) : K :=
  ∑ S ∈ ((Finset.univ : Finset (Fin n)).filter (fun u => u.val < m)).powersetCard h,
    colWeight a b n S ν lam

/-- The operator `C_h(b)`, the sum of the operators `colWeight a b n S` over all sets `S` of `h`
elements of `{0, …, n - 1}`. -/
def colOp {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ)
    (ν lam : YoungDiagram) : K :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h, colWeight a b n S ν lam

/-- The operator `C_h(b)` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_colOp {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ) :
    IsUpperTri (colOp a b n h) :=
  isUpperTri_sum _ _ fun S _ => isUpperTri_colWeight a b n S

/-- For `m = n` the operator `colOpBound a b n h m` is `C_h(b)`. -/
theorem colOpBound_eq_colOp {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ) :
    colOpBound a b n h n = colOp a b n h := by
  funext ν lam
  unfold colOpBound colOp
  congr 2
  ext u; simp

/-- For `h = 0` the operator `colOpBound a b n h m` is the identity. -/
theorem colOpBound_zero_h {K : Type*} [CommRing K] (a b : ℤ → K) (n m : ℕ)
    (ν lam : YoungDiagram) : colOpBound a b n 0 m ν lam = opId ν lam := by
  simp [colOpBound, colWeight_empty]

/-- For `m = 0` and positive `h` the operator `colOpBound a b n h m` is zero. -/
theorem colOpBound_succ_zero {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ)
    (ν lam : YoungDiagram) : colOpBound a b n (h + 1) 0 ν lam = 0 := by
  unfold colOpBound
  have h0 : (Finset.univ : Finset (Fin n)).filter (fun u => u.val < 0) = ∅ := by
    ext u; simp
  rw [h0, Finset.powersetCard_eq_empty.mpr (by simp)]
  simp

/-- A set `S` of `h + 1` rows with index less than `m + 1` either does not contain `m`, or consists
of `m` and `h` rows with index less than `m`. This gives a recursion for `colOpBound`. -/
theorem colOpBound_succ_m {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ)
    {m : ℕ} (hm : m < n) (ν lam : YoungDiagram) :
    colOpBound a b n (h + 1) (m + 1) ν lam =
      colOpBound a b n (h + 1) m ν lam +
      opComp (opL a n ⟨m, hm⟩ (b ((m : ℤ) + 1))) (colOpBound a (fun k => b (k + 1)) n h m) ν lam := by
  let A : Finset (Fin n) := Finset.univ.filter (fun u => u.val < m)
  let t : Fin n := ⟨m, hm⟩
  have ht_not : t ∉ A := by simp [A, t]
  have hA_ins : Finset.univ.filter (fun u : Fin n => u.val < m + 1) = insert t A := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, A, t, Fin.ext_iff]
    omega
  unfold colOpBound
  rw [hA_ins, Finset.powersetCard_succ_insert ht_not, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq => by
      have h1 : t ∉ S₁ := fun h => ht_not ((Finset.mem_powersetCard.mp hS₁).1 h)
      have h2 : t ∉ S₂ := fun h => ht_not ((Finset.mem_powersetCard.mp hS₂).1 h)
      have := congrArg (fun s => Finset.erase s t) heq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this)]
    rw [opComp_sum_right]
    refine Finset.sum_congr rfl fun S hS => ?_
    exact colWeight_insert_gt a b n (fun u hu => (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hS).1 hu)).2)
  · rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_image] at hS2
    obtain ⟨S', _, rfl⟩ := hS2
    exact ht_not ((Finset.mem_powersetCard.mp hS1).1 (Finset.mem_insert_self t S'))

/-- Let `m ≤ n`. The commutator of `P` with `colOpBound a b n (h + 1) m` is zero for `m = 0`. For
`m ≥ 1` it is `R_m` composed with `colOpBound a b' n h (m - 1)`, where `b'_k = b_{k+1}`. The proof
is by induction on `h` and `m` from the two relations for one box. -/
theorem opComm_opP_colOpBound {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) :
    ∀ (h : ℕ) (b : ℤ → K) (m : ℕ), m ≤ n →
      ∀ {ν lam : YoungDiagram}, ν.length ≤ n → lam.length ≤ n →
        opComm (opP a n) (colOpBound a b n (h + 1) m) ν lam =
          if m = 0 then 0 else opComp (opR n m) (colOpBound a (fun k => b (k + 1)) n h (m - 1)) ν lam := by
  intro h
  induction h with
  | zero =>
    intro b m hm ν lam hν hlam
    induction m with
    | zero =>
      simp [opComm, opComp, colOpBound_succ_zero]
    | succ m ih =>
      have hmn : m < n := by omega
      have hstep : colOpBound a b n 1 (m + 1) =
          fun x y => colOpBound a b n 1 m x y + opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)) x y := by
        funext x y
        rw [colOpBound_succ_m a b n 0 hmn x y]
        have h1 : colOpBound a (fun k => b (k + 1)) n 0 m = opId := by
          funext u v; exact colOpBound_zero_h a (fun k => b (k + 1)) n m u v
        rw [h1, opComp_id_right (isUpperTri_opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)))]
      rw [hstep]
      have hcomm_add : opComm (opP a n) (fun x y => colOpBound a b n 1 m x y +
          opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)) x y) ν lam =
          opComm (opP a n) (colOpBound a b n 1 m) ν lam +
          opComm (opP a n) (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1))) ν lam := by
        simp only [opComm, opComp_add_left, opComp_add_right]; ring
      rw [hcomm_add, ih (by omega), opComm_opP_opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)) hν hlam]
      have h0eq : colOpBound a (fun k => b (k + 1)) n 0 m = opId := by
        funext u v; exact colOpBound_zero_h a (fun k => b (k + 1)) n m u v
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h0eq,
        opComp_id_right (isUpperTri_opR n (m + 1))]
      cases m with
      | zero => simp [opR_zero]
      | succ m' =>
        have h0eq' : colOpBound a (fun k => b (k + 1)) n 0 m' = opId := by
          funext u v; exact colOpBound_zero_h a (fun k => b (k + 1)) n m' u v
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h0eq',
          opComp_id_right (isUpperTri_opR n (m' + 1))]
        ring
  | succ h ih_h =>
    intro b m hm ν lam hν hlam
    induction m with
    | zero =>
      simp [opComm, opComp, colOpBound_succ_zero]
    | succ m ih_m =>
      have hmn : m < n := by omega
      have hstep : colOpBound a b n (h + 2) (m + 1) =
          fun x y => colOpBound a b n (h + 2) m x y +
            opComp (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)))
              (colOpBound a (fun k => b (k + 1)) n (h + 1) m) x y := by
        funext x y; exact colOpBound_succ_m a b n (h + 1) hmn x y
      rw [hstep]
      have hcomm_add : opComm (opP a n) (fun x y => colOpBound a b n (h + 2) m x y +
          opComp (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)))
            (colOpBound a (fun k => b (k + 1)) n (h + 1) m) x y) ν lam =
          opComm (opP a n) (colOpBound a b n (h + 2) m) ν lam +
          opComm (opP a n) (opComp (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)))
            (colOpBound a (fun k => b (k + 1)) n (h + 1) m)) ν lam := by
        simp only [opComm, opComp_add_left, opComp_add_right]; ring
      rw [hcomm_add, ih_m (by omega), opComm_comp]
      -- The two terms of the Leibniz rule are given by `opComm_opP_opL` and `ih_h`.
      have hT1 : opComp (opComm (opP a n) (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1))))
          (colOpBound a (fun k => b (k + 1)) n (h + 1) m) ν lam =
          opComp (opR n (m + 1)) (colOpBound a (fun k => b (k + 1)) n (h + 1) m) ν lam -
          opComp (opR n m) (colOpBound a (fun k => b (k + 1)) n (h + 1) m) ν lam := by
        rw [← opComp_sub_left]
        unfold opComp
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
        rw [opComm_opP_opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)) hρ_len hlam]
      have hT2 : opComp (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)))
          (opComm (opP a n) (colOpBound a (fun k => b (k + 1)) n (h + 1) m)) ν lam =
          if m = 0 then 0
          else opComp (opL a n ⟨m, hmn⟩ (b ((m : ℤ) + 1)))
            (opComp (opR n m) (colOpBound a (fun k => b (k + 2)) n h (m - 1))) ν lam := by
        split_ifs with hm0
        · unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
          have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
          rw [ih_h (fun k => b (k + 1)) m (by omega) hν hρ_len, ite_eq_left_iff.mpr (fun hn => (hn hm0).elim), mul_zero]
        · unfold opComp; refine Finset.sum_congr rfl fun ρ hρ => ?_
          have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
          rw [ih_h (fun k => b (k + 1)) m (by omega) hν hρ_len, ite_eq_right_iff.mpr (fun hn => (hm0 hn).elim)]
          have hshift : (fun k => b (k + 1 + 1)) = (fun k => b (k + 2)) := by funext k; congr 1; ring
          rw [hshift]; rfl
      rw [hT1, hT2]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, zero_add]
        have hR0 : opComp (opR (K := K) n 0) (colOpBound a (fun k => b (k + 1)) n (h + 1) 0) ν lam = 0 := by
          unfold opComp; simp [opR_zero]
        rw [hR0, sub_zero]
      | succ m' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        -- Expand `colOpBound` for `m' + 1` by `colOpBound_succ_m`.
        have hstep' : colOpBound a (fun k => b (k + 1)) n (h + 1) (m' + 1) =
            fun x y => colOpBound a (fun k => b (k + 1)) n (h + 1) m' x y +
              opComp (opL a n ⟨m', by omega⟩ (b ((m' : ℤ) + 2)))
                (colOpBound a (fun k => b (k + 2)) n h m') x y := by
          funext x y
          rw [colOpBound_succ_m a (fun k => b (k + 1)) n h (by omega) x y]
          have hs1 : (m' : ℤ) + 1 + 1 = (m' : ℤ) + 2 := by ring
          have hs2 : (fun k => b (k + 1 + 1)) = (fun k => b (k + 2)) := by funext k; congr 1; ring
          rw [hs1, hs2]
        have hR_exp : opComp (opR n (m' + 1)) (colOpBound a (fun k => b (k + 1)) n (h + 1) (m' + 1)) ν lam =
            opComp (opR n (m' + 1)) (colOpBound a (fun k => b (k + 1)) n (h + 1) m') ν lam +
            opComp (opR n (m' + 1)) (opComp (opL a n ⟨m', by omega⟩ (b ((m' : ℤ) + 2)))
              (colOpBound a (fun k => b (k + 2)) n h m')) ν lam := by
          rw [hstep', opComp_add_right]
        -- By `opL_comp_opR`, `L_{m'+1, b(m'+2)} R_{m'+1} = R_{m'+1} L_{m', b(m'+2)}`.
        have hinter : opComp (opL a n ⟨m' + 1, hmn⟩ (b (((m' + 1 : ℕ) : ℤ) + 1)))
            (opComp (opR n (m' + 1)) (colOpBound a (fun k => b (k + 2)) n h m')) ν lam =
            opComp (opR n (m' + 1))
              (opComp (opL a n ⟨m', by omega⟩ (b ((m' : ℤ) + 2)))
                (colOpBound a (fun k => b (k + 2)) n h m')) ν lam := by
          rw [← opComp_assoc, ← opComp_assoc]
          have hLR : opComp (opL a n ⟨m' + 1, hmn⟩ (b (((m' + 1 : ℕ) : ℤ) + 1))) (opR n (m' + 1)) =
              opComp (opR n (m' + 1)) (opL a n ⟨m', by omega⟩ (b ((m' : ℤ) + 2))) := by
            funext x y
            have h1 := opL_comp_opR a n (k := m' + 1) (by omega) hmn (b ((m' : ℤ) + 2)) x y
            have h2 : (((m' + 1 : ℕ) : ℤ) + 1) = (m' : ℤ) + 2 := by push_cast; ring
            simpa only [h2, Nat.add_sub_cancel] using h1
          rw [hLR]
        rw [hR_exp, hinter]
        ring

/-- The operator `C_h(b)` commutes with `P` on diagrams with at most `n` rows. This is the case
`m = n` of `opComm_opP_colOpBound`, since `R_n = 0`. -/
theorem opComm_opP_colOp {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ)
    {ν lam : YoungDiagram} (hν : ν.length ≤ n) (hlam : lam.length ≤ n) :
    opComm (opP a n) (colOp a b n h) ν lam = 0 := by
  rw [← colOpBound_eq_colOp]
  cases h with
  | zero =>
    have h0 : colOpBound a b n 0 n = opId := by funext x y; exact colOpBound_zero_h a b n n x y
    rw [h0, opComm_id (isUpperTri_opP a n)]
  | succ h' =>
    rw [opComm_opP_colOpBound a n h' b n le_rfl hν hlam]
    split_ifs
    · rfl
    · unfold opComp; simp [opR_self]

/-! ### Column operators as multiplication operators -/

/-- The diagram `(1^h)`, a single column of height `h`. -/
def colDiag (h : ℕ) : YoungDiagram :=
  ⟨(Finset.range h).image (fun r => (r, 0)), by
    intro x y hyx hx
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with ⟨r, hr, rfl⟩
    refine ⟨y.1, lt_of_le_of_lt hyx.1 hr, Prod.ext rfl ?_⟩
    have := hyx.2; omega⟩

/-- The first `h` rows of `(1^h)` have length one, and the others are empty. -/
theorem colDiag_rowLen (h r : ℕ) : (colDiag h).rowLen r = if r < h then 1 else 0 := by
  have hmem_iff : ∀ c, (r, c) ∈ colDiag h ↔ r < h ∧ c = 0 := fun c => by
    change (r, c) ∈ (Finset.range h).image (fun r' => (r', 0)) ↔ _
    simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨r', hr', h1, h2⟩ => ⟨h1 ▸ hr', h2.symm⟩, fun ⟨hr, hc⟩ => ⟨r, hr, rfl, hc.symm⟩⟩
  split_ifs with hr
  · apply le_antisymm
    · by_contra hgt; push Not at hgt
      have := (hmem_iff 1).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
      omega
    · have := YoungDiagram.mem_iff_lt_rowLen.mp ((hmem_iff 0).mpr ⟨hr, rfl⟩)
      omega
  · by_contra hpos
    have := (hmem_iff 0).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos))
    exact hr this.1

/-- The diagram `(1^h)` has `h` rows. -/
theorem colDiag_length (h : ℕ) : (colDiag h).length = h := by
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have hmem : (h, 0) ∈ colDiag h := YoungDiagram.mem_iff_lt_colLen.mpr hgt
    have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [colDiag_rowLen] at this; simp at this
  · by_cases hh : h = 0
    · rw [hh]; exact Nat.zero_le _
    · have hmem : (h - 1, 0) ∈ colDiag h := by
        rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen]; split_ifs <;> omega
      have : h - 1 < (colDiag h).length := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega

/-- The diagonal entry of `C_h(b)` at `ν` is `s_{(1^h)}(a_ν‖b)`. -/
theorem colOp_self {K : Type*} [CommRing K] (a b : ℤ → K) (n h : ℕ) (ν : YoungDiagram) :
    colOp a b n h ν ν = MvPolynomial.eval (nodeA a n ν) (facSchurTab b n (colDiag h)) := by
  unfold colOp facSchurTab
  rw [map_sum]
  let mkTab : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard h, RevTab n (colDiag h) := fun S hS =>
    let l := S.sort (· ≥ ·)
    have hcard : S.card = h := (Finset.mem_powersetCard.mp hS).2
    have hlen : l.length = h := by simp [l, Finset.length_sort, hcard]
    have hnd : l.Nodup := Finset.sort_nodup _ _
    have hpw : l.Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
    { e := fun r c => if hr : r < h ∧ c = 0 then (l.get ⟨r, by omega⟩).val else 0
      empty := fun r c hnot => by
        rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen] at hnot
        rw [dite_eq_right_iff]; rintro ⟨h1, rfl⟩; simp [h1] at hnot
      rows := fun r j k hjk hk => by
        rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen] at hk
        have hk0 : k = 0 := by split_ifs at hk <;> omega
        have hj0 : j = 0 := by omega
        subst hk0; subst hj0; exact le_rfl
      cols := fun r₁ r₂ c hlt hmem => by
        rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen] at hmem
        have hr₂ : r₂ < h := by split_ifs at hmem with h'; exact h'; omega
        have hc0 : c = 0 := by rw [ite_eq_left_iff.mpr (fun hn => (hn hr₂).elim)] at hmem; omega
        have hr₁ : r₁ < h := by omega
        simp only [hr₂, hr₁, hc0, and_self, ↓reduceDIte]
        have hge := List.pairwise_iff_get.mp hpw ⟨r₁, by omega⟩ ⟨r₂, by omega⟩ hlt
        have hne := (List.nodup_iff_injective_get.mp hnd).ne (show (⟨r₁, by omega⟩ : Fin _) ≠ ⟨r₂, by omega⟩ by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        exact lt_of_le_of_ne hge (Fin.val_ne_of_ne (Ne.symm hne))
      lt_n := fun r c hc => by
        rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen] at hc
        have hr : r < h := by split_ifs at hc with h'; exact h'; omega
        have hc0 : c = 0 := by rw [ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at hc; omega
        simp only [hr, hc0, and_self, ↓reduceDIte]
        exact (l.get _).isLt }
  refine Finset.sum_bij mkTab (fun S hS => mem_revTabs _) ?_ ?_ ?_
  · intro S₁ hS₁ S₂ hS₂ heq
    have he := congrArg RevTab.e heq
    have hcard1 : S₁.card = h := (Finset.mem_powersetCard.mp hS₁).2
    have hcard2 : S₂.card = h := (Finset.mem_powersetCard.mp hS₂).2
    have hlist : S₁.sort (· ≥ ·) = S₂.sort (· ≥ ·) := by
      apply List.ext_get (by rw [Finset.length_sort, Finset.length_sort, hcard1, hcard2])
      intro r h1 h2
      have hr : r < h := by rw [Finset.length_sort, hcard1] at h1; exact h1
      have := congrFun (congrFun he r) 0
      dsimp only [mkTab] at this
      simp only [hr, and_self, ↓reduceDIte] at this
      exact Fin.ext this
    ext x
    rw [← Finset.mem_sort (· ≥ ·) (s := S₁), ← Finset.mem_sort (· ≥ ·) (s := S₂), hlist]
  · intro T _
    let f : Fin h → Fin n := fun r => ⟨T.e r.val 0, T.lt_n r.val 0 (by
      rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen]; simp [r.isLt])⟩
    have hf_anti : StrictAnti f := fun r₁ r₂ hlt =>
      T.cols r₁.val r₂.val 0 hlt (by rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen]; simp [r₂.isLt])
    let S : Finset (Fin n) := Finset.univ.image f
    have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard h := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ hf_anti.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨S, hS_mem, ?_⟩
    have hperm : (S.sort (· ≥ ·)).Perm (List.ofFn f) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_ofFn.mpr hf_anti.injective)]
      intro x; simp [S, Finset.mem_sort, List.mem_ofFn]
    have hsort : S.sort (· ≥ ·) = List.ofFn f :=
      hperm.eq_of_pairwise (fun _ _ _ _ hxy hyx => le_antisymm hyx hxy)
        (Finset.pairwise_sort _ _)
        (List.pairwise_ofFn.mpr fun i j hij => le_of_lt (hf_anti hij))
    apply RevTab.ext; funext r c
    dsimp only [mkTab]
    by_cases hrc : r < h ∧ c = 0
    · simp only [hrc.1, hrc.2, and_self, ↓reduceDIte]
      have hget : ((S.sort (· ≥ ·)).get ⟨r, by rw [hsort, List.length_ofFn]; exact hrc.1⟩) = f ⟨r, hrc.1⟩ := by
        simp [hsort]
      rw [hget]
    · simp only [hrc, ↓reduceDIte]
      symm; apply T.empty
      rw [YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen]
      push Not at hrc
      by_cases hr : r < h
      · simp [hr]; have := hrc hr; omega
      · simp [hr]
  · intro S hS
    have hcard : S.card = h := (Finset.mem_powersetCard.mp hS).2
    let l := S.sort (· ≥ ·)
    have hlen : l.length = h := by simp [l, Finset.length_sort, hcard]
    have hnd : l.Nodup := Finset.sort_nodup _ _
    have hpw : l.Pairwise (· ≥ ·) := Finset.pairwise_sort _ _
    rw [colWeight, ite_eq_left_iff.mpr (fun hn => (hn ⟨le_rfl, fun _ => by omega,
      fun _ hlt => (lt_irrefl _ hlt).elim⟩).elim), Finset.filter_true_of_mem (fun _ _ => rfl),
      map_prod]
    have hmem_col : ∀ t ∈ S, ((S.filter (fun u => t < u)).card, 0) ∈ (colDiag h).cells := fun t ht => by
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, colDiag_rowLen]
      have hlt : (S.filter (fun u => t < u)).card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
          have := heq ▸ ht; simp at this⟩)
      rw [hcard] at hlt; simp [hlt]
    refine Finset.prod_bij (fun t ht => ⟨((S.filter (fun u => t < u)).card, 0), hmem_col t ht⟩)
      (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro t₁ ht₁ t₂ ht₂ heq
      have hce : (S.filter (fun u => t₁ < u)).card = (S.filter (fun u => t₂ < u)).card :=
        (Prod.mk.inj (congrArg Subtype.val heq)).1
      rcases lt_trichotomy t₁ t₂ with hlt | rfl | hlt
      · have hss : S.filter (fun u => t₂ < u) ⊂ S.filter (fun u => t₁ < u) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
            lt_trans hlt (Finset.mem_filter.mp hu).2⟩, fun h => ?_⟩
          have : t₂ ∈ S.filter (fun u => t₁ < u) := Finset.mem_filter.mpr ⟨ht₂, hlt⟩
          rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2
        exact absurd hce (ne_of_gt (Finset.card_lt_card hss))
      · rfl
      · have hss : S.filter (fun u => t₁ < u) ⊂ S.filter (fun u => t₂ < u) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
            lt_trans hlt (Finset.mem_filter.mp hu).2⟩, fun h => ?_⟩
          have : t₁ ∈ S.filter (fun u => t₂ < u) := Finset.mem_filter.mpr ⟨ht₁, hlt⟩
          rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2
        exact absurd hce (ne_of_lt (Finset.card_lt_card hss))
    · rintro ⟨⟨r, j⟩, hcm⟩ _
      have hc := YoungDiagram.mem_iff_lt_rowLen.mp hcm
      rw [colDiag_rowLen] at hc
      have hr : r < h := by split_ifs at hc with h'; exact h'; omega
      have hc0 : j = 0 := by rw [ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at hc; omega
      let t := l.get ⟨r, by omega⟩
      have ht_mem : t ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.get_mem l ⟨r, by omega⟩)
      have hcard_r : (S.filter (fun u => t < u)).card = r := by
        have hbi : S.filter (fun u => t < u) =
            (Finset.univ.filter (fun i : Fin l.length => i.val < r)).image (fun i => l.get i) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hu, htu⟩
            have hu' : u ∈ l := (Finset.mem_sort (· ≥ ·)).mpr hu
            obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu'
            refine ⟨i, ?_, rfl⟩
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with heq | hlt'
            · have : i = ⟨r, by omega⟩ := Fin.ext heq.symm
              rw [this] at htu; exact lt_irrefl _ htu
            · have := List.pairwise_iff_get.mp hpw ⟨r, by omega⟩ i hlt'
              exact not_lt.mpr this htu
          · rintro ⟨i, hi, rfl⟩
            refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.get_mem l i), ?_⟩
            have hge := List.pairwise_iff_get.mp hpw i ⟨r, by omega⟩ hi
            have hne := (List.nodup_iff_injective_get.mp hnd).ne (show i ≠ ⟨r, by omega⟩ by
              intro h1; have := congrArg Fin.val h1; dsimp at this; omega)
            exact lt_of_le_of_ne hge (Ne.symm hne)
        rw [hbi, Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd)]
        have := Finset.card_image_of_injective
          (s := Finset.univ.filter (fun i : Fin l.length => i.val < r))
          (f := Fin.val) Fin.val_injective
        rw [← this]
        have heq_img : (Finset.univ.filter (fun i : Fin l.length => i.val < r)).image Fin.val =
            Finset.range r := by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          exact ⟨fun ⟨i, hi, h1⟩ => h1 ▸ hi, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
        rw [heq_img, Finset.card_range]
      exact ⟨t, ht_mem, Subtype.ext (Prod.ext hcard_r hc0.symm)⟩
    · intro t ht
      have hlt : (S.filter (fun u => t < u)).card < h := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
          have := heq ▸ ht; simp at this⟩)
      have hget_t : l.get ⟨(S.filter (fun u => t < u)).card, by omega⟩ = t := by
        have ht' : t ∈ l := (Finset.mem_sort (· ≥ ·)).mpr ht
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht'
        have hi_eq : i.val = (S.filter (fun u => t < u)).card := by
          have hbi : S.filter (fun u => t < u) =
              (Finset.univ.filter (fun j : Fin l.length => j.val < i.val)).image (fun j => l.get j) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hu, htu⟩
              obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≥ ·)).mpr hu)
              refine ⟨j, ?_, rfl⟩
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with heq | hlt'
              · have : j = i := Fin.ext heq.symm
                rw [this, hi] at htu; exact lt_irrefl _ htu
              · have := List.pairwise_iff_get.mp hpw i j hlt'
                rw [hi] at this; exact not_lt.mpr this htu
            · rintro ⟨j, hj, rfl⟩
              refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.get_mem l j), ?_⟩
              have hge := List.pairwise_iff_get.mp hpw j i hj
              have hne := (List.nodup_iff_injective_get.mp hnd).ne (show j ≠ i by
                intro h; have := congrArg Fin.val h; omega)
              rw [hi] at hge hne; exact lt_of_le_of_ne hge (Ne.symm hne)
          rw [hbi, Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd)]
          have h1 := Finset.card_image_of_injective
            (s := Finset.univ.filter (fun j : Fin l.length => j.val < i.val))
            (f := Fin.val) Fin.val_injective
          rw [← h1]
          have heq_img : (Finset.univ.filter (fun j : Fin l.length => j.val < i.val)).image Fin.val =
              Finset.range i.val := by
            ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            exact ⟨fun ⟨j, hj, h⟩ => h ▸ hj, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩
          rw [heq_img, Finset.card_range]
        have hfin : (⟨(S.filter (fun u => t < u)).card, by omega⟩ : Fin l.length) = i :=
          Fin.ext hi_eq.symm
        rw [hfin, hi]
      have htab_e : (mkTab S hS).e (S.filter (fun u => t < u)).card 0 = t.val := by
        dsimp only [mkTab]
        simp only [hlt, and_self, ↓reduceDIte]
        exact congrArg Fin.val hget_t
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, htab_e, nodeA,
        Nat.cast_zero, sub_zero]

/-- For the generic sequence `a` and `h ≤ n`, `C_h(b)(ν, λ) = c^λ_{(1^h),ν}(a, b)`. Hence `C_h(b)`
is multiplication by `s_{(1^h)}(x‖b)` in the basis of the polynomials `s_ν(x‖a)`. Both sides have
the same diagonal entries and satisfy the same recurrence. -/
theorem colOp_eq_doubleLRCoeff (b : ℤ → ParamF) {n h : ℕ} (hh : h ≤ n) :
    ∀ {ν lam : YoungDiagram} (hν : ν.length ≤ n), lam.length ≤ n →
      colOp genA b n h ν lam =
        doubleLRCoeff n (colDiag h) ν (by rw [colDiag_length]; exact hh) hν genA b lam := by
  -- Strong induction on `lam.size - ν.size`.
  suffices ∀ d : ℕ, ∀ {ν lam : YoungDiagram} (hν : ν.length ≤ n), lam.length ≤ n →
      lam.size - ν.size = d →
      colOp genA b n h ν lam =
        doubleLRCoeff n (colDiag h) ν (by rw [colDiag_length]; exact hh) hν genA b lam by
    intro ν lam hν hlam; exact this (lam.size - ν.size) hν hlam rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro ν lam hν hlam hd
    by_cases hle : ν ≤ lam
    swap
    · rw [isUpperTri_colOp genA b n h ν lam hle,
        doubleLRCoeff_eq_zero_of_not_le genA_injective _ hν b hle]
    by_cases heq : ν = lam
    · subst heq
      rw [colOp_self, doubleLRCoeff_self genA_injective _ hν b]
    · -- `ν < lam`, so `nodeSum genA n lam - nodeSum genA n ν ≠ 0`.
      have hne_ns : nodeSum genA n lam - nodeSum genA n ν ≠ 0 :=
        sub_ne_zero.mpr (nodeSum_genA_ne_of_ne hlam hν (Ne.symm heq))
      apply mul_left_cancel₀ hne_ns
      rw [doubleLRCoeff_rec genA_injective _ hν hlam b]
      -- By `opComm_opP_colOp`, `colOp` satisfies the same recurrence.
      have hcomm := opComm_opP_colOp genA b n h hν hlam
      have hsplit : opComm (opP genA n) (colOp genA b n h) ν lam =
          (nodeSum genA n lam - nodeSum genA n ν) * colOp genA b n h ν lam +
          (opComp (opE n) (colOp genA b n h) ν lam - opComp (colOp genA b n h) (opE n) ν lam) := by
        unfold opComm opP
        rw [opComp_add_left, opComp_add_right,
          opComp_opD_left genA n (isUpperTri_colOp genA b n h),
          opComp_opD_right genA n (isUpperTri_colOp genA b n h)]
        ring
      rw [hsplit] at hcomm
      have hEL : opComp (opE n) (colOp genA b n h) ν lam =
          ∑ lam' ∈ subBoxSet lam, colOp genA b n h ν lam' := by
        unfold opComp
        have hsub : (midDiags ν lam).filter (fun ρ => lam ∈ addBoxSet n ρ) =
            (subBoxSet lam).filter (fun ρ => ν ≤ ρ) := by
          ext ρ
          simp only [Finset.mem_filter, mem_midDiags, mem_subBoxSet]
          constructor
          · rintro ⟨⟨h1, h2⟩, hadd⟩
            have hρ_len : ρ.length ≤ n := (length_le_of_le h2).trans hlam
            have ⟨_, hsz, _⟩ := (mem_addBoxSet_iff hρ_len).mp hadd
            exact ⟨⟨h2, hsz⟩, h1⟩
          · rintro ⟨⟨h2, hsz⟩, h1⟩
            have hρ_len : ρ.length ≤ n := (length_le_of_le h2).trans hlam
            exact ⟨⟨h1, h2⟩, (mem_addBoxSet_iff hρ_len).mpr ⟨h2, hsz, hlam⟩⟩
        calc ∑ ρ ∈ midDiags ν lam, opE n ρ lam * colOp genA b n h ν ρ
            = ∑ ρ ∈ (midDiags ν lam).filter (fun ρ => lam ∈ addBoxSet n ρ), colOp genA b n h ν ρ := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ => by simp [opE]
          _ = ∑ ρ ∈ (subBoxSet lam).filter (fun ρ => ν ≤ ρ), colOp genA b n h ν ρ := by rw [hsub]
          _ = ∑ ρ ∈ subBoxSet lam, colOp genA b n h ν ρ :=
              Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot => by
                simp only [Finset.mem_filter, not_and] at hnot
                exact isUpperTri_colOp genA b n h ν ρ (hnot hρ)
      have hLE : opComp (colOp genA b n h) (opE n) ν lam =
          ∑ ν' ∈ (addBoxSet n ν).attach, colOp genA b n h ν'.1 lam := by
        unfold opComp
        have hsub : (midDiags ν lam).filter (fun ρ => ρ ∈ addBoxSet n ν) =
            (addBoxSet n ν).filter (fun ρ => ρ ≤ lam) := by
          ext ρ
          simp only [Finset.mem_filter, mem_midDiags]
          constructor
          · rintro ⟨⟨_, h2⟩, hadd⟩; exact ⟨hadd, h2⟩
          · rintro ⟨hadd, h2⟩; exact ⟨⟨((mem_addBoxSet_iff hν).mp hadd).1, h2⟩, hadd⟩
        calc ∑ ρ ∈ midDiags ν lam, colOp genA b n h ρ lam * opE n ν ρ
            = ∑ ρ ∈ (midDiags ν lam).filter (fun ρ => ρ ∈ addBoxSet n ν), colOp genA b n h ρ lam := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ => by simp [opE]
          _ = ∑ ρ ∈ (addBoxSet n ν).filter (fun ρ => ρ ≤ lam), colOp genA b n h ρ lam := by rw [hsub]
          _ = ∑ ρ ∈ addBoxSet n ν, colOp genA b n h ρ lam :=
              Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot => by
                simp only [Finset.mem_filter, not_and] at hnot
                exact isUpperTri_colOp genA b n h ρ lam (hnot hρ)
          _ = ∑ ν' ∈ (addBoxSet n ν).attach, colOp genA b n h ν'.1 lam :=
              (Finset.sum_attach (addBoxSet n ν) (fun ρ => colOp genA b n h ρ lam)).symm
      have hlt_sz : ν.size < lam.size :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h => heq (YoungDiagram.ext h)⟩)
      have hrec : (nodeSum genA n lam - nodeSum genA n ν) * colOp genA b n h ν lam =
          (∑ ν' ∈ (addBoxSet n ν).attach, colOp genA b n h ν'.1 lam) -
          ∑ lam' ∈ subBoxSet lam, colOp genA b n h ν lam' := by
        rw [hEL, hLE] at hcomm; linear_combination hcomm
      rw [hrec]
      congr 1
      · refine Finset.sum_congr rfl fun ν' _ => ?_
        have ⟨_, hsz', hlen'⟩ := (mem_addBoxSet_iff hν).mp ν'.2
        exact ih (lam.size - ν'.1.size) (by omega) hlen' hlam rfl
      · refine Finset.sum_congr rfl fun lam' hlam' => ?_
        have ⟨hle', hsz'⟩ := mem_subBoxSet.mp hlam'
        have hlen' : lam'.length ≤ n := (length_le_of_le hle').trans hlam
        exact ih (lam'.size - ν.size) (by omega) hν hlen' rfl

/-- For the generic sequence `a`, any two operators `C_p(b₁)` and `C_q(b₂)` commute, since both are
multiplication operators. -/
theorem colOp_comm (b₁ b₂ : ℤ → ParamF) (n p q : ℕ)
    {ν lam : YoungDiagram} (hν : ν.length ≤ n) (hlam : lam.length ≤ n) :
    opComp (colOp genA b₂ n q) (colOp genA b₁ n p) ν lam =
      opComp (colOp genA b₁ n p) (colOp genA b₂ n q) ν lam := by
  by_cases hp : p ≤ n
  swap
  · -- `p > n`: `powersetCard p` of `Fin n` is empty, so `colOp ... p = 0`.
    have h0 : colOp genA b₁ n p = fun _ _ => 0 := by
      funext x y; unfold colOp
      rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
    rw [h0, opComp_zero_right, opComp_zero_left]
  by_cases hq : q ≤ n
  swap
  · have h0 : colOp genA b₂ n q = fun _ _ => 0 := by
      funext x y; unfold colOp
      rw [Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
    rw [h0, opComp_zero_left, opComp_zero_right]
  -- Both `p ≤ n` and `q ≤ n`: compare coefficients of `facSchurTab genA n lam` in
  -- `facSchurTab b₂ n (colDiag q) * (facSchurTab b₁ n (colDiag p) * facSchurTab genA n ν)`
  -- and `facSchurTab b₁ n (colDiag p) * (facSchurTab b₂ n (colDiag q) * facSchurTab genA n ν)`.
  have hp' : (colDiag p).length ≤ n := by rw [colDiag_length]; exact hp
  have hq' : (colDiag q).length ≤ n := by rw [colDiag_length]; exact hq
  let dLR (A : YoungDiagram) (hA : A.length ≤ n) (ρ : YoungDiagram) (bA : ℤ → ParamF) :
      YoungDiagram →₀ ParamF :=
    if hρ : ρ.length ≤ n then doubleLRCoeff n A ρ hA hρ genA bA else 0
  let c₁ := doubleLRCoeff n (colDiag p) ν hp' hν genA b₁
  let c₂ := doubleLRCoeff n (colDiag q) ν hq' hν genA b₂
  let dL : YoungDiagram →₀ ParamF :=
    c₁.sum fun ρ r => (dLR (colDiag q) hq' ρ b₂).mapRange (r * ·) (mul_zero r)
  let dR : YoungDiagram →₀ ParamF :=
    c₂.sum fun ρ r => (dLR (colDiag p) hp' ρ b₁).mapRange (r * ·) (mul_zero r)
  have hexpand : ∀ (A B : YoungDiagram) (hA : A.length ≤ n) (hB : B.length ≤ n)
      (bA bB : ℤ → ParamF),
      let cA := doubleLRCoeff n A ν hA hν genA bA
      let d := cA.sum fun ρ r => (dLR B hB ρ bB).mapRange (r * ·) (mul_zero r)
      (∀ τ ∈ d.support, τ.length ≤ n) ∧
      facSchurTab bB n B * (facSchurTab bA n A * facSchurTab genA n ν) =
        d.sum (fun τ r => C r * facSchurTab genA n τ) := by
    intro A B hA hB bA bB cA d
    have hsum_lin : ∀ {ι : Type} (s : Finset ι) (g : ι → YoungDiagram →₀ ParamF),
        (∑ i ∈ s, g i).sum (fun τ r => C r * facSchurTab genA n τ) =
          ∑ i ∈ s, (g i).sum (fun τ r => C r * facSchurTab genA n τ) := by
      intro ι s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hxs ih =>
        rw [Finset.sum_insert hxs,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
          ih, Finset.sum_insert hxs]
    constructor
    · intro τ hτ
      have hne : d τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
      rw [show d τ = ∑ ρ ∈ cA.support, cA ρ * dLR B hB ρ bB τ by
        dsimp [d]; rw [Finsupp.sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun ρ _ => by simp] at hne
      obtain ⟨ρ, hρ, hρne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hρ_len : ρ.length ≤ n := doubleLRCoeff_support_length n A ν hA hν genA bA hρ
      have hτ_ne : doubleLRCoeff n B ρ hB hρ_len genA bB τ ≠ 0 := by
        have := right_ne_zero_of_mul hρne
        simpa [dLR, hρ_len] using this
      exact doubleLRCoeff_support_length n B ρ hB hρ_len genA bB (Finsupp.mem_support_iff.mpr hτ_ne)
    · rw [doubleLRCoeff_spec n A ν hA hν genA bA, Finsupp.sum, Finset.mul_sum]
      have hd_eq_sum : d = ∑ ρ ∈ cA.support, (dLR B hB ρ bB).mapRange (cA ρ * ·) (mul_zero _) := rfl
      rw [hd_eq_sum, hsum_lin]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρ_len : ρ.length ≤ n := doubleLRCoeff_support_length n A ν hA hν genA bA hρ
      rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
      have hmul : facSchurTab bB n B * (C (cA ρ) * facSchurTab genA n ρ) =
          C (cA ρ) * (facSchurTab bB n B * facSchurTab genA n ρ) := by ring
      rw [hmul, doubleLRCoeff_spec n B ρ hB hρ_len genA bB, Finsupp.mul_sum]
      simp only [dLR, hρ_len, ↓reduceDIte]
      refine Finsupp.sum_congr fun τ _ => ?_
      rw [map_mul, mul_assoc]
  have ⟨hL_len, hL_eq⟩ := hexpand (colDiag p) (colDiag q) hp' hq' b₁ b₂
  have ⟨hR_len, hR_eq⟩ := hexpand (colDiag q) (colDiag p) hq' hp' b₂ b₁
  have hpoly : facSchurTab b₂ n (colDiag q) * (facSchurTab b₁ n (colDiag p) * facSchurTab genA n ν) =
      facSchurTab b₁ n (colDiag p) * (facSchurTab b₂ n (colDiag q) * facSchurTab genA n ν) := by ring
  have hd_eq : dL = dR :=
    facSchur_expansion_unique genA_injective hL_len hR_len (hL_eq.symm.trans (hpoly.trans hR_eq))
  have hlam_eq := congrArg (fun f : YoungDiagram →₀ ParamF => f lam) hd_eq
  have hcomp_eq : ∀ (p' q' : ℕ) (hp0 : p' ≤ n) (hq0 : q' ≤ n) (bA bB : ℤ → ParamF),
      let hp1 : (colDiag p').length ≤ n := by rw [colDiag_length]; exact hp0
      let hq1 : (colDiag q').length ≤ n := by rw [colDiag_length]; exact hq0
      let cA := doubleLRCoeff n (colDiag p') ν hp1 hν genA bA
      (cA.sum fun ρ r => (dLR (colDiag q') hq1 ρ bB).mapRange (r * ·) (mul_zero r)) lam =
        opComp (colOp genA bB n q') (colOp genA bA n p') ν lam := by
    intro p' q' hp0 hq0 bA bB hp1 hq1 cA
    rw [Finsupp.sum, Finsupp.finsetSum_apply]
    simp only [Finsupp.mapRange_apply]
    unfold opComp
    let S := cA.support ∩ midDiags ν lam
    have hL_S : (∑ ρ ∈ cA.support, cA ρ * dLR (colDiag q') hq1 ρ bB lam) =
        ∑ ρ ∈ S, cA ρ * dLR (colDiag q') hq1 ρ bB lam := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun ρ hρ hnot => ?_
      have hρ_len : ρ.length ≤ n := doubleLRCoeff_support_length n (colDiag p') ν hp1 hν genA bA hρ
      have hνρ : ν ≤ ρ := by
        by_contra hn
        exact Finsupp.mem_support_iff.mp hρ (doubleLRCoeff_eq_zero_of_not_le genA_injective hp1 hν bA hn)
      have hnot_le : ¬ ρ ≤ lam := fun hle => hnot (Finset.mem_inter.mpr ⟨hρ, mem_midDiags.mpr ⟨hνρ, hle⟩⟩)
      have hcB0 : dLR (colDiag q') hq1 ρ bB lam = 0 := by
        simp only [dLR, hρ_len, ↓reduceDIte]
        exact doubleLRCoeff_eq_zero_of_not_le genA_injective hq1 hρ_len bB hnot_le
      rw [hcB0, mul_zero]
    have hR_S : (∑ ρ ∈ midDiags ν lam, colOp genA bB n q' ρ lam * colOp genA bA n p' ν ρ) =
        ∑ ρ ∈ S, colOp genA bB n q' ρ lam * colOp genA bA n p' ν ρ := by
      symm
      refine Finset.sum_subset Finset.inter_subset_right fun ρ hρ hnot => ?_
      have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
      have hnot_supp : ρ ∉ cA.support := fun hs => hnot (Finset.mem_inter.mpr ⟨hs, hρ⟩)
      have hcA0 : colOp genA bA n p' ν ρ = 0 := by
        rw [colOp_eq_doubleLRCoeff bA hp0 hν hρ_len]
        exact Finsupp.notMem_support_iff.mp hnot_supp
      rw [hcA0, mul_zero]
    rw [hL_S, hR_S]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp (Finset.mem_inter.mp hρ).2).2).trans hlam
    rw [colOp_eq_doubleLRCoeff bA hp0 hν hρ_len, colOp_eq_doubleLRCoeff bB hq0 hρ_len hlam, mul_comm]
    simp [dLR, hρ_len, cA]
  rw [hcomp_eq p q hp hq b₁ b₂, hcomp_eq q p hq hp b₂ b₁] at hlam_eq
  exact hlam_eq

/-! ### Splitting columns, and column operators for the first rows -/

/-- The operators `L_{t₁,β₁}` and `L_{t₂,β₂}` commute if the rows `t₁` and `t₂` are not equal or
adjacent. -/
theorem opL_comm_of_dist_ge_two {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ)
    {t₁ t₂ : Fin n} (hgap : t₁.val + 2 ≤ t₂.val) (β₁ β₂ : K) (ν lam : YoungDiagram) :
    opComp (opL a n t₂ β₂) (opL a n t₁ β₁) ν lam =
      opComp (opL a n t₁ β₁) (opL a n t₂ β₂) ν lam := by
  by_cases hle : ν ≤ lam
  swap
  · rw [isUpperTri_opComp ν lam hle, isUpperTri_opComp ν lam hle]
  have hsz_le : ν.size ≤ lam.size := Finset.card_le_card hle
  -- The value of `opComp (opL a n u βu) (opL a n v βv) ν lam` for `|u - v| ≥ 2`.
  have heval : ∀ (u v : Fin n) (βu βv : K), u.val ≠ v.val →
      (u.val = 0 ∨ u.val - 1 ≠ v.val) → (v.val = 0 ∨ v.val - 1 ≠ u.val) →
      opComp (opL a n u βu) (opL a n v βv) ν lam =
        if lam = ν then
          (a ((u.val : ℤ) + 1 - (ν.rowLen u.val : ℤ)) - βu) *
            (a ((v.val : ℤ) + 1 - (ν.rowLen v.val : ℤ)) - βv)
        else if lam.size = ν.size + 1 ∧ lam.rowLen u.val = ν.rowLen u.val + 1 then
          a ((v.val : ℤ) + 1 - (ν.rowLen v.val : ℤ)) - βv
        else if lam.size = ν.size + 1 ∧ lam.rowLen v.val = ν.rowLen v.val + 1 then
          a ((u.val : ℤ) + 1 - (ν.rowLen u.val : ℤ)) - βu
        else if lam.size = ν.size + 2 ∧ lam.rowLen u.val = ν.rowLen u.val + 1 ∧
            lam.rowLen v.val = ν.rowLen v.val + 1 then 1
        else 0 := by
    intro u v βu βv huv hu_sep hv_sep
    by_cases heq : lam = ν
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      unfold opComp
      rw [Finset.sum_eq_single lam]
      · simp [opL]
      · intro ρ hρ hne
        have ⟨h1, h2⟩ := mem_midDiags.mp hρ
        exact (hne (le_antisymm h2 h1)).elim
      · intro hnot; exact (hnot (mem_midDiags.mpr ⟨le_rfl, le_rfl⟩)).elim
    rw [ite_eq_right_iff.mpr (fun h => (heq h).elim)]
    by_cases h1 : lam.size = ν.size + 1
    · by_cases hru : lam.rowLen u.val = ν.rowLen u.val + 1
      · rw [ite_eq_left_iff.mpr (fun h => (h ⟨h1, hru⟩).elim)]
        unfold opComp
        rw [Finset.sum_eq_single ν]
        · simp [opL, heq, hle, h1, hru]
        · intro ρ hρ hne
          have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
          have hs1 : ν.cells.card ≤ ρ.cells.card := Finset.card_le_card hρ1
          have hs2 : ρ.cells.card ≤ lam.cells.card := Finset.card_le_card hρ2
          have h1c : lam.cells.card = ν.cells.card + 1 := h1
          have hρeq : ρ = lam := by
            have hcard : ρ.cells.card = lam.cells.card := by
              by_contra hlt
              exact hne (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hρ1 (by omega))).symm
            exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hρ2 (by omega))
          rw [hρeq]
          have hrv : lam.rowLen v.val = ν.rowLen v.val := rowLen_eq_of_size_succ hle h1 hru v.val huv.symm
          simp [opL, heq, show ¬ lam.rowLen v.val = ν.rowLen v.val + 1 by omega]
        · intro hnot; exact (hnot (mem_midDiags.mpr ⟨le_rfl, hle⟩)).elim
      · rw [ite_eq_right_iff.mpr (fun h => (hru h.2).elim)]
        by_cases hrv : lam.rowLen v.val = ν.rowLen v.val + 1
        · rw [ite_eq_left_iff.mpr (fun h => (h ⟨h1, hrv⟩).elim)]
          unfold opComp
          rw [Finset.sum_eq_single lam]
          · have hru' : lam.rowLen u.val = ν.rowLen u.val :=
              rowLen_eq_of_size_succ hle h1 hrv u.val huv
            simp [opL, heq, hle, h1, hrv, hru']
          · intro ρ hρ hne
            have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
            have hs1 : ν.cells.card ≤ ρ.cells.card := Finset.card_le_card hρ1
            have hs2 : ρ.cells.card ≤ lam.cells.card := Finset.card_le_card hρ2
            have h1c : lam.cells.card = ν.cells.card + 1 := h1
            have hρeq : ρ = ν := by
              have hcard : ρ.cells.card = ν.cells.card := by
                by_contra hlt
                exact hne (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hρ2 (by omega)))
              exact (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hρ1 (by omega))).symm
            rw [hρeq]
            simp [opL, heq, hru]
          · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hle, le_rfl⟩)).elim
        · rw [ite_eq_right_iff.mpr (fun h => (hrv h.2).elim),
            ite_eq_right_iff.mpr (fun h => by omega)]
          unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
          have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
          have hs1 : ν.cells.card ≤ ρ.cells.card := Finset.card_le_card hρ1
          have hs2 : ρ.cells.card ≤ lam.cells.card := Finset.card_le_card hρ2
          have h1c : lam.cells.card = ν.cells.card + 1 := h1
          by_cases hρν : ρ = ν
          · rw [hρν]; simp [opL, heq, hru]
          · have hρlam : ρ = lam := by
              have : ρ.cells.card = lam.cells.card := by
                by_contra hne'
                exact hρν (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hρ1 (by omega))).symm
              exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hρ2 (by omega))
            rw [hρlam]; simp [opL, heq, hrv]
    · rw [ite_eq_right_iff.mpr (fun h => (h1 h.1).elim), ite_eq_right_iff.mpr (fun h => (h1 h.1).elim)]
      by_cases h2 : lam.size = ν.size + 2 ∧ lam.rowLen u.val = ν.rowLen u.val + 1 ∧
          lam.rowLen v.val = ν.rowLen v.val + 1
      · rw [ite_eq_left_iff.mpr (fun h => (h h2).elim)]
        obtain ⟨hsz2, hru, hrv⟩ := h2
        have hleg_v : v.val = 0 ∨ ν.rowLen v.val < ν.rowLen (v.val - 1) := by
          by_cases hv0 : v.val = 0
          · exact Or.inl hv0
          · right
            have hsep : v.val - 1 ≠ u.val := by
              rcases hv_sep with h | h
              · exact (hv0 h).elim
              · exact h
            have hprev := rowLen_eq_of_size_add_two hle hsz2 huv hru hrv (v.val - 1) hsep (by omega)
            have hanti := lam.rowLen_anti (v.val - 1) v.val (by omega)
            omega
        let ρ₀ := addRowBox ν v.val hleg_v
        have hρ₀_le1 : ν ≤ ρ₀ := fun c hc => by
          rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
          rw [addRowBox_rowLen]; split_ifs with h
          · rw [h] at hc; omega
          · exact hc
        have hρ₀_le2 : ρ₀ ≤ lam := fun c hc => by
          rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
          rw [addRowBox_rowLen] at hc
          split_ifs at hc with h
          · rw [h]; omega
          · exact lt_of_lt_of_le hc (rowLen_le_of_le hle c.1)
        have hρ₀_sz : ρ₀.size = ν.size + 1 := by
          let m := max lam.length (v.val + 1)
          have hρ_m : ρ₀.length ≤ m := (length_le_of_le hρ₀_le2).trans (le_max_left _ _)
          have hν_m : ν.length ≤ m := (length_le_of_le hle).trans (le_max_left _ _)
          rw [size_eq_sum_rowLen_of_length_le hρ_m, size_eq_sum_rowLen_of_length_le hν_m]
          have hdiff : ∑ r ∈ Finset.range m, (ρ₀.rowLen r - ν.rowLen r) = 1 := by
            rw [Finset.sum_eq_single v.val]
            · simp [ρ₀, addRowBox_rowLen]
            · intro r _ hr; simp [ρ₀, addRowBox_rowLen, hr]
            · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
          rw [Finset.sum_tsub_distrib _ (fun r _ => rowLen_le_of_le hρ₀_le1 r)] at hdiff
          have hsum_le : ∑ r ∈ Finset.range m, ν.rowLen r ≤ ∑ r ∈ Finset.range m, ρ₀.rowLen r :=
            Finset.sum_le_sum fun r _ => rowLen_le_of_le hρ₀_le1 r
          omega
        have hρ₀_ne_ν : ρ₀ ≠ ν := fun h => by rw [h] at hρ₀_sz; omega
        have hlam_ne_ρ₀ : lam ≠ ρ₀ := fun h => by rw [h] at hsz2; omega
        unfold opComp
        rw [Finset.sum_eq_single ρ₀]
        · have hρ₀_u : ρ₀.rowLen u.val = ν.rowLen u.val := by simp [ρ₀, addRowBox_rowLen, huv]
          have hρ₀_v : ρ₀.rowLen v.val = ν.rowLen v.val + 1 := by simp [ρ₀, addRowBox_rowLen]
          simp [opL, hρ₀_ne_ν, hlam_ne_ρ₀, hρ₀_le1, hρ₀_le2, hρ₀_sz, hρ₀_u, hρ₀_v, hru,
            show lam.size = ρ₀.size + 1 by omega]
        · intro ρ hρ hne
          have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
          by_cases hρsz : ρ.size = ν.size + 1
          · by_cases hρv : ρ.rowLen v.val = ν.rowLen v.val + 1
            · exfalso; apply hne
              apply YoungDiagram.ext; ext ⟨r, c⟩
              simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, ρ₀, addRowBox_rowLen]
              split_ifs with hr
              · subst hr; rw [hρv]
              · rw [rowLen_eq_of_size_succ hρ1 hρsz hρv r hr]
            · have hρne : ρ ≠ ν := fun h => by rw [h] at hρsz; omega
              simp [opL, hρne, hρv]
          · by_cases hρν : ρ = ν
            · rw [hρν]; simp [opL, heq, show ¬ lam.size = ν.size + 1 by omega]
            · simp [opL, hρν, hρsz]
        · intro hnot; exact (hnot (mem_midDiags.mpr ⟨hρ₀_le1, hρ₀_le2⟩)).elim
      · rw [ite_eq_right_iff.mpr (fun h => (h2 h).elim)]
        unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
        have ⟨hρ1, hρ2⟩ := mem_midDiags.mp hρ
        by_cases hL1 : opL a n v βv ν ρ = 0
        · rw [hL1, mul_zero]
        · by_cases hL2 : opL a n u βu ρ lam = 0
          · rw [hL2, zero_mul]
          · exfalso
            have hc1 : ρ = ν ∨ (ν ≤ ρ ∧ ρ.size = ν.size + 1 ∧ ρ.rowLen v.val = ν.rowLen v.val + 1) := by
              by_contra hn; push Not at hn
              exact hL1 (by simp [opL, hn.1]; intro a1 a2 a3; exact (hn.2 a1 a2 a3).elim)
            have hc2 : lam = ρ ∨ (ρ ≤ lam ∧ lam.size = ρ.size + 1 ∧ lam.rowLen u.val = ρ.rowLen u.val + 1) := by
              by_contra hn; push Not at hn
              exact hL2 (by simp [opL, hn.1]; intro a1 a2 a3; exact (hn.2 a1 a2 a3).elim)
            rcases hc1 with rfl | ⟨_, hsz1, hv1⟩ <;> rcases hc2 with rfl | ⟨_, hsz2, hu2⟩
            · exact heq rfl
            · exact h1 hsz2
            · exact h1 hsz1
            · apply h2
              have hru1 := rowLen_eq_of_size_succ hρ1 hsz1 hv1 u.val huv
              have hrv2 := rowLen_eq_of_size_succ hρ2 hsz2 hu2 v.val huv.symm
              exact ⟨by omega, by omega, by omega⟩
  rw [heval t₂ t₁ β₂ β₁ (by omega) (Or.inr (by omega)) (by by_cases h0 : t₁.val = 0 <;> [exact Or.inl h0; exact Or.inr (by omega)]),
    heval t₁ t₂ β₁ β₂ (by omega) (by by_cases h0 : t₁.val = 0 <;> [exact Or.inl h0; exact Or.inr (by omega)]) (Or.inr (by omega))]
  by_cases heq : lam = ν
  · simp [heq, mul_comm]
  · simp only [heq, ↓reduceIte]
    by_cases h1 : lam.size = ν.size + 1
    · by_cases hrt2 : lam.rowLen t₂.val = ν.rowLen t₂.val + 1
      · have hnt1 : ¬ lam.rowLen t₁.val = ν.rowLen t₁.val + 1 := by
          have := rowLen_eq_of_size_succ hle h1 hrt2 t₁.val (by omega); omega
        simp [h1, hrt2, hnt1]
      · by_cases hrt1 : lam.rowLen t₁.val = ν.rowLen t₁.val + 1
        · simp [h1, hrt2, hrt1]
        · simp [h1, hrt2, hrt1]
    · simp only [h1, false_and, ↓reduceIte]
      by_cases h2 : lam.size = ν.size + 2 ∧ lam.rowLen t₂.val = ν.rowLen t₂.val + 1 ∧
          lam.rowLen t₁.val = ν.rowLen t₁.val + 1
      · simp [h2]
      · have h2' : ¬ (lam.size = ν.size + 2 ∧ lam.rowLen t₁.val = ν.rowLen t₁.val + 1 ∧
            lam.rowLen t₂.val = ν.rowLen t₂.val + 1) := fun ⟨a1, a2, a3⟩ => h2 ⟨a1, a3, a2⟩
        simp [h2, h2']

/-- Let every element of `D` be greater than every element of `A`. The operator of the column
`D ∪ A` is that of `D` composed with that of `A` for the parameters `b` shifted by the number of
elements of `D`. -/
theorem colWeight_split {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) :
    ∀ (k : ℕ) (D A : Finset (Fin n)), D.card = k → (∀ d ∈ D, ∀ u ∈ A, u < d) →
      ∀ (b : ℤ → K),
        colWeight a b n (D ∪ A) =
          opComp (colWeight a b n D) (colWeight a (fun j => b (j + (D.card : ℤ))) n A) := by
  intro k
  induction k with
  | zero =>
    intro D A hcard _ b
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    subst hD
    funext ν lam
    simp only [Finset.empty_union, Finset.card_empty, Nat.cast_zero, add_zero]
    have hid : colWeight a b n ∅ = opId := by funext x y; exact colWeight_empty a b n x y
    rw [hid, opComp_id_left (isUpperTri_colWeight a b n A)]
  | succ k ih =>
    intro D A hcard hlt b
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    let d := D.max' hne
    have hd_mem : d ∈ D := Finset.max'_mem D hne
    let D' := D.erase d
    have hD_ins : D = insert d D' := (Finset.insert_erase hd_mem).symm
    have hD'_card : D'.card = k := by rw [Finset.card_erase_of_mem hd_mem, hcard]; omega
    have hD'_lt : ∀ u ∈ D', u < d := fun u hu =>
      lt_of_le_of_ne (Finset.le_max' D u (Finset.mem_erase.mp hu).2) (Finset.mem_erase.mp hu).1
    have hDA_lt : ∀ u ∈ D' ∪ A, u < d := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · exact hD'_lt u h
      · exact hlt d hd_mem u h
    have hD'A_lt : ∀ c ∈ D', ∀ u ∈ A, u < c := fun c hc u hu =>
      hlt c (Finset.mem_erase.mp hc).2 u hu
    funext ν lam
    rw [hD_ins, Finset.insert_union,
      colWeight_insert_gt a b n hDA_lt,
      ih D' A hD'_card hD'A_lt (fun j => b (j + 1)),
      ← opComp_assoc]
    have hshift : (fun j => b (j + (D'.card : ℤ) + 1)) =
        (fun j => b (j + ((insert d D').card : ℤ))) := by
      funext j; congr 1
      rw [Finset.card_insert_of_notMem (Finset.notMem_erase d D)]; push_cast; ring
    have hD_eq : opComp (opL a n d (b ((d.val : ℤ) + 1)))
        (colWeight a (fun j => b (j + 1)) n D') = colWeight a b n (insert d D') := by
      funext x y; exact (colWeight_insert_gt a b n hD'_lt).symm
    rw [hD_eq, hshift]

/-- The operators of two columns `A` and `B` commute if every element of `B` exceeds every element
of `A` by at least two. -/
theorem colWeight_comm_of_gap {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ) :
    ∀ (k : ℕ) (B : Finset (Fin n)), B.card = k →
      ∀ (m : ℕ) (A : Finset (Fin n)), A.card = m →
        (∀ u ∈ A, ∀ c ∈ B, u.val + 2 ≤ c.val) →
        ∀ (b₁ b₂ : ℤ → K),
          opComp (colWeight a b₂ n B) (colWeight a b₁ n A) =
            opComp (colWeight a b₁ n A) (colWeight a b₂ n B) := by
  intro k
  induction k with
  | zero =>
    intro B hB _ A _ _ b₁ b₂
    have hB0 : B = ∅ := Finset.card_eq_zero.mp hB
    subst hB0
    have hid : colWeight a b₂ n ∅ = opId := by funext x y; exact colWeight_empty a b₂ n x y
    funext ν lam
    rw [hid, opComp_id_left (isUpperTri_colWeight a b₁ n A),
      opComp_id_right (isUpperTri_colWeight a b₁ n A)]
  | succ k ih_B =>
    intro B hB m
    induction m with
    | zero =>
      intro A hA _ b₁ b₂
      have hA0 : A = ∅ := Finset.card_eq_zero.mp hA
      subst hA0
      have hid : colWeight a b₁ n ∅ = opId := by funext x y; exact colWeight_empty a b₁ n x y
      funext ν lam
      rw [hid, opComp_id_right (isUpperTri_colWeight a b₂ n B),
        opComp_id_left (isUpperTri_colWeight a b₂ n B)]
    | succ m ih_A =>
      intro A hA hgap b₁ b₂
      have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      let c := B.max' hBne
      let u := A.max' hAne
      have hc_mem : c ∈ B := Finset.max'_mem B hBne
      have hu_mem : u ∈ A := Finset.max'_mem A hAne
      let B' := B.erase c
      let A' := A.erase u
      have hB_ins : B = insert c B' := (Finset.insert_erase hc_mem).symm
      have hA_ins : A = insert u A' := (Finset.insert_erase hu_mem).symm
      have hB'_lt : ∀ x ∈ B', x < c := fun x hx =>
        lt_of_le_of_ne (Finset.le_max' B x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
      have hA'_lt : ∀ x ∈ A', x < u := fun x hx =>
        lt_of_le_of_ne (Finset.le_max' A x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
      have hB_op : colWeight a b₂ n B =
          opComp (opL a n c (b₂ ((c.val : ℤ) + 1))) (colWeight a (fun j => b₂ (j + 1)) n B') := by
        funext x y; rw [hB_ins]; exact colWeight_insert_gt a b₂ n hB'_lt
      have hA_op : colWeight a b₁ n A =
          opComp (opL a n u (b₁ ((u.val : ℤ) + 1))) (colWeight a (fun j => b₁ (j + 1)) n A') := by
        funext x y; rw [hA_ins]; exact colWeight_insert_gt a b₁ n hA'_lt
      -- Also `opL c` commutes with `colWeight A`.
      have hcA : opComp (opL a n c (b₂ ((c.val : ℤ) + 1))) (colWeight a b₁ n A) =
          opComp (colWeight a b₁ n A) (opL a n c (b₂ ((c.val : ℤ) + 1))) := by
        have hL_comm_A : ∀ (r : ℕ) (S : Finset (Fin n)), S.card = r →
            (∀ x ∈ S, x.val + 2 ≤ c.val) → ∀ (bS : ℤ → K),
              opComp (opL a n c (b₂ ((c.val : ℤ) + 1))) (colWeight a bS n S) =
                opComp (colWeight a bS n S) (opL a n c (b₂ ((c.val : ℤ) + 1))) := by
          intro r
          induction r with
          | zero =>
            intro S hS _ bS
            have hS0 : S = ∅ := Finset.card_eq_zero.mp hS
            subst hS0
            have hid : colWeight a bS n ∅ = opId := by funext x y; exact colWeight_empty _ _ _ x y
            funext x y
            rw [hid, opComp_id_right (isUpperTri_opL _ _ _ _), opComp_id_left (isUpperTri_opL _ _ _ _)]
          | succ r ihS =>
            intro S hS hSg bS
            have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            let s := S.max' hSne
            have hs_mem : s ∈ S := Finset.max'_mem S hSne
            let S' := S.erase s
            have hS_ins : S = insert s S' := (Finset.insert_erase hs_mem).symm
            have hS'_lt : ∀ x ∈ S', x < s := fun x hx =>
              lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_erase.mp hx).2) (Finset.mem_erase.mp hx).1
            have hS_op : colWeight a bS n S =
                opComp (opL a n s (bS ((s.val : ℤ) + 1))) (colWeight a (fun j => bS (j + 1)) n S') := by
              funext x y; rw [hS_ins]; exact colWeight_insert_gt a bS n hS'_lt
            have hcs : opComp (opL a n c (b₂ ((c.val : ℤ) + 1))) (opL a n s (bS ((s.val : ℤ) + 1))) =
                opComp (opL a n s (bS ((s.val : ℤ) + 1))) (opL a n c (b₂ ((c.val : ℤ) + 1))) := by
              funext x y; exact opL_comm_of_dist_ge_two a n (hSg s hs_mem) _ _ x y
            funext x y
            rw [hS_op, ← opComp_assoc, hcs, opComp_assoc,
              ihS S' (by rw [Finset.card_erase_of_mem hs_mem, hS]; omega)
                (fun z hz => hSg z (Finset.mem_erase.mp hz).2) (fun j => bS (j + 1)),
              ← opComp_assoc]
        exact hL_comm_A (m + 1) A hA (fun x hx => hgap x hx c hc_mem) b₁
      have hB'_card : B'.card = k := by rw [Finset.card_erase_of_mem hc_mem, hB]; omega
      have hB'_comm : opComp (colWeight a (fun j => b₂ (j + 1)) n B') (colWeight a b₁ n A) =
          opComp (colWeight a b₁ n A) (colWeight a (fun j => b₂ (j + 1)) n B') :=
        ih_B B' hB'_card (m + 1) A hA (fun x hx y hy => hgap x hx y (Finset.mem_erase.mp hy).2)
          b₁ (fun j => b₂ (j + 1))
      funext x y
      rw [hB_op, opComp_assoc, hB'_comm, ← opComp_assoc, hcA, opComp_assoc]

/-- The diagram formed by the first `m` rows of `ρ`. -/
def truncDiag (m : ℕ) (ρ : YoungDiagram) : YoungDiagram :=
  ⟨ρ.cells.filter (fun c => c.1 < m), by
    intro x y hyx hx
    simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    exact ⟨ρ.isLowerSet hyx hx.1, lt_of_le_of_lt hyx.1 hx.2⟩⟩

/-- The first `m` rows of `truncDiag m ρ` are those of `ρ`, and the others are empty. -/
theorem truncDiag_rowLen (m : ℕ) (ρ : YoungDiagram) (r : ℕ) :
    (truncDiag m ρ).rowLen r = if r < m then ρ.rowLen r else 0 := by
  have hmem : ∀ c, (r, c) ∈ truncDiag m ρ ↔ (r, c) ∈ ρ ∧ r < m := fun c => by
    change (r, c) ∈ ρ.cells.filter _ ↔ _
    simp [YoungDiagram.mem_cells]
  split_ifs with hr
  · apply le_antisymm
    · by_contra hgt; push Not at hgt
      exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp ((hmem _).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt)).1)
    · by_cases h0 : ρ.rowLen r = 0
      · rw [h0]; exact Nat.zero_le _
      · have := YoungDiagram.mem_iff_lt_rowLen.mp
          ((hmem (ρ.rowLen r - 1)).mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (by omega), hr⟩)
        omega
  · by_contra hpos
    exact hr ((hmem 0).mp (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hpos))).2

/-- The diagram `truncDiag m ρ` has at most `m` rows. -/
theorem truncDiag_length_le (m : ℕ) (ρ : YoungDiagram) : (truncDiag m ρ).length ≤ m := by
  by_contra hgt; push Not at hgt
  have hmem : (m, 0) ∈ truncDiag m ρ := YoungDiagram.mem_iff_lt_colLen.mpr hgt
  have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  rw [truncDiag_rowLen] at this; simp at this

/-- For the generic sequence `a`, `colOpBound a b₁ n p m` and `colOpBound a b₂ n q m` commute for
every `m ≤ n`. These operators change only the first `m` rows, and on these rows they agree with the
operators `C_p(b₁)` and `C_q(b₂)` in `m` variables. -/
theorem colOpBound_comm (b₁ b₂ : ℤ → ParamF) {n m : ℕ} (hm : m ≤ n) (p q : ℕ)
    {ν lam : YoungDiagram} (_hν : ν.length ≤ n) (_hlam : lam.length ≤ n) :
    opComp (colOpBound genA b₂ n q m) (colOpBound genA b₁ n p m) ν lam =
      opComp (colOpBound genA b₁ n p m) (colOpBound genA b₂ n q m) ν lam := by
  by_cases hle : ν ≤ lam
  swap
  · rw [isUpperTri_opComp ν lam hle, isUpperTri_opComp ν lam hle]
  -- `colOpBound` is zero if some row `r ≥ m` changes.
  have hfix : ∀ (b : ℤ → ParamF) (h : ℕ) (x y : YoungDiagram),
      colOpBound genA b n h m x y ≠ 0 → ∀ r, m ≤ r → y.rowLen r = x.rowLen r := by
    intro b h x y hne r hr
    unfold colOpBound at hne
    obtain ⟨S, hS, hSne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsub := (Finset.mem_powersetCard.mp hS).1
    have hv : IsVStripOn n S x y := by
      by_contra hn; exact hSne (by simp [colWeight, hn])
    have h1 := rowLen_le_of_le hv.1 r
    by_contra hne_r
    obtain ⟨hrn, hmem⟩ := hv.2.2 r (by omega)
    have := (Finset.mem_filter.mp (hsub hmem)).2
    dsimp at this; omega
  by_cases htail : ∀ r, m ≤ r → lam.rowLen r = ν.rowLen r
  swap
  · push Not at htail
    obtain ⟨r, hr, hner⟩ := htail
    have hzero : ∀ (bA bB : ℤ → ParamF) (p' q' : ℕ),
        opComp (colOpBound genA bB n q' m) (colOpBound genA bA n p' m) ν lam = 0 := by
      intro bA bB p' q'
      unfold opComp; refine Finset.sum_eq_zero fun ρ _ => ?_
      by_cases h1 : colOpBound genA bA n p' m ν ρ = 0
      · rw [h1, mul_zero]
      · by_cases h2 : colOpBound genA bB n q' m ρ lam = 0
        · rw [h2, zero_mul]
        · exfalso; exact hner ((hfix bB q' ρ lam h2 r hr).trans (hfix bA p' ν ρ h1 r hr))
    rw [hzero b₁ b₂ p q, hzero b₂ b₁ q p]
  -- If `lam` and `ν` agree in the rows `r ≥ m`, `colOpBound` for `n` and `m` is `colOp` for `m`.
  have hcol_eq : ∀ (b : ℤ → ParamF) (h : ℕ) (x y : YoungDiagram),
      (∀ r, m ≤ r → y.rowLen r = x.rowLen r) →
      colOpBound genA b n h m x y = colOp genA b m h (truncDiag m x) (truncDiag m y) := by
    intro b h x y hxy
    unfold colOpBound colOp
    let emb : Fin m ↪ Fin n := ⟨fun u => ⟨u.val, lt_of_lt_of_le u.isLt hm⟩, fun u v huv =>
      Fin.ext (by simpa using congrArg Fin.val huv)⟩
    symm
    refine Finset.sum_bij (fun S _ => S.map emb) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun u hu => ?_, by rw [Finset.card_map, hS.2]⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.isLt⟩
    · intro S₁ _ S₂ _ heq
      ext v
      have := Finset.ext_iff.mp heq (emb v)
      simpa using this
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      let S : Finset (Fin m) := Finset.univ.filter (fun v => emb v ∈ T)
      have hmap : S.map emb = T := by
        ext u
        simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hu
          have hlt : u.val < m := (Finset.mem_filter.mp (hT.1 hu)).2
          exact ⟨⟨u.val, hlt⟩, hu, Fin.ext rfl⟩
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
      rw [← Finset.card_map emb, hmap, hT.2]
    · intro S _
      have hv_iff : IsVStripOn m S (truncDiag m x) (truncDiag m y) ↔
          IsVStripOn n (S.map emb) x y := by
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun c hc => ?_, fun r => ?_, fun r hlt => ?_⟩
          · rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
            by_cases hr : c.1 < m
            · have := rowLen_le_of_le h1 c.1
              rw [truncDiag_rowLen, truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn hr).elim),
                ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at this
              omega
            · rw [hxy c.1 (by omega)]; exact hc
          · by_cases hr : r < m
            · have := h2 r
              rw [truncDiag_rowLen, truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn hr).elim),
                ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at this
              exact this
            · rw [hxy r (by omega)]; omega
          · by_cases hr : r < m
            · have hlt' : (truncDiag m x).rowLen r < (truncDiag m y).rowLen r := by
                rw [truncDiag_rowLen, truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn hr).elim),
                  ite_eq_left_iff.mpr (fun hn => (hn hr).elim)]; exact hlt
              obtain ⟨_, hmem⟩ := h3 r hlt'
              exact ⟨lt_of_lt_of_le hr hm, Finset.mem_map.mpr ⟨⟨r, hr⟩, hmem, Fin.ext rfl⟩⟩
            · rw [hxy r (by omega)] at hlt; exact (lt_irrefl _ hlt).elim
        · rintro ⟨h1, h2, h3⟩
          refine ⟨fun c hc => ?_, fun r => ?_, fun r hlt => ?_⟩
          · rw [YoungDiagram.mem_iff_lt_rowLen, truncDiag_rowLen] at hc ⊢
            split_ifs at hc ⊢ with hr
            · exact lt_of_lt_of_le hc (rowLen_le_of_le h1 c.1)
            · omega
          · rw [truncDiag_rowLen, truncDiag_rowLen]
            split_ifs with hr
            · exact h2 r
            · omega
          · rw [truncDiag_rowLen, truncDiag_rowLen] at hlt
            split_ifs at hlt with hr
            · obtain ⟨_, hmem⟩ := h3 r hlt
              obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp hmem
              have hval : v.val = r := congrArg Fin.val hveq
              have : v = ⟨r, hr⟩ := Fin.ext hval
              exact ⟨hr, this ▸ hv⟩
            · omega
      unfold colWeight
      by_cases hv : IsVStripOn m S (truncDiag m x) (truncDiag m y)
      · rw [ite_eq_left_iff.mpr (fun h => (h hv).elim),
          ite_eq_left_iff.mpr (fun h => (h (hv_iff.mp hv)).elim)]
        refine Finset.prod_bij (fun u _ => emb u) ?_ (fun _ _ _ _ h => emb.injective h) ?_ ?_
        · intro u hu
          rw [Finset.mem_filter] at hu ⊢
          refine ⟨Finset.mem_map.mpr ⟨u, hu.1, rfl⟩, ?_⟩
          have h2 := hu.2
          rw [truncDiag_rowLen, truncDiag_rowLen,
            ite_eq_left_iff.mpr (fun hn => (hn u.isLt).elim),
            ite_eq_left_iff.mpr (fun hn => (hn u.isLt).elim)] at h2
          exact h2
        · intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hw.1
          refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩, rfl⟩
          rw [truncDiag_rowLen, truncDiag_rowLen,
            ite_eq_left_iff.mpr (fun hn => (hn u.isLt).elim),
            ite_eq_left_iff.mpr (fun hn => (hn u.isLt).elim)]
          exact hw.2
        · intro u _
          rw [truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn u.isLt).elim)]
          have hcard_eq : ((S.map emb).filter (fun w => emb u < w)).card =
              (S.filter (fun v => u < v)).card := by
            have : (S.map emb).filter (fun w => emb u < w) = (S.filter (fun v => u < v)).map emb := by
              ext w; simp only [Finset.mem_filter, Finset.mem_map]
              constructor
              · rintro ⟨⟨v, hv, rfl⟩, hlt⟩; exact ⟨v, ⟨hv, hlt⟩, rfl⟩
              · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hlt⟩
            rw [this, Finset.card_map]
          rw [hcard_eq]; rfl
      · rw [ite_eq_right_iff.mpr (fun h => (hv h).elim),
          ite_eq_right_iff.mpr (fun h => (hv (hv_iff.mpr h)).elim)]
  -- The composition of two `colOpBound` at `ν`, `lam` is that of two `colOp` at the truncations.
  have hred : ∀ (bA bB : ℤ → ParamF) (p' q' : ℕ),
      opComp (colOpBound genA bB n q' m) (colOpBound genA bA n p' m) ν lam =
        opComp (colOp genA bB m q') (colOp genA bA m p') (truncDiag m ν) (truncDiag m lam) := by
    intro bA bB p' q'
    unfold opComp
    let midFix := (midDiags ν lam).filter (fun ρ => ∀ r, m ≤ r → ρ.rowLen r = ν.rowLen r)
    have hL : (∑ ρ ∈ midDiags ν lam, colOpBound genA bB n q' m ρ lam * colOpBound genA bA n p' m ν ρ) =
        ∑ ρ ∈ midFix, colOpBound genA bB n q' m ρ lam * colOpBound genA bA n p' m ν ρ := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot => ?_
      by_cases h1 : colOpBound genA bA n p' m ν ρ = 0
      · rw [h1, mul_zero]
      · exfalso; exact hnot (Finset.mem_filter.mpr ⟨hρ, hfix bA p' ν ρ h1⟩)
    rw [hL]
    refine Finset.sum_bij (fun ρ _ => truncDiag m ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      have ⟨h1, h2⟩ := mem_midDiags.mp (Finset.mem_filter.mp hρ).1
      rw [mem_midDiags]
      refine ⟨fun c hc => ?_, fun c hc => ?_⟩
      · rw [YoungDiagram.mem_iff_lt_rowLen, truncDiag_rowLen] at hc ⊢
        split_ifs at hc ⊢ with hr
        · exact lt_of_lt_of_le hc (rowLen_le_of_le h1 c.1)
        · omega
      · rw [YoungDiagram.mem_iff_lt_rowLen, truncDiag_rowLen] at hc ⊢
        split_ifs at hc ⊢ with hr
        · exact lt_of_lt_of_le hc (rowLen_le_of_le h2 c.1)
        · omega
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      have hf1 := (Finset.mem_filter.mp hρ₁).2
      have hf2 := (Finset.mem_filter.mp hρ₂).2
      apply YoungDiagram.ext; ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
      by_cases hr : r < m
      · have := congrArg (fun d => d.rowLen r) heq
        rw [truncDiag_rowLen, truncDiag_rowLen,
          ite_eq_left_iff.mpr (fun hn => (hn hr).elim),
          ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at this
        rw [this]
      · rw [hf1 r (by omega), hf2 r (by omega)]
    · intro τ hτ
      have ⟨hτ1, hτ2⟩ := mem_midDiags.mp hτ
      -- Glue `τ` (rows `< m`) with `ν` (rows `≥ m`).
      let cells : Finset (ℕ × ℕ) := τ.cells ∪ ν.cells.filter (fun c => m ≤ c.1)
      have hlow : IsLowerSet (cells : Set (ℕ × ℕ)) := by
        intro x y hyx hx
        simp only [cells, Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at hx ⊢
        rcases hx with hxt | ⟨hxn, hxm⟩
        · left; exact τ.isLowerSet hyx hxt
        · by_cases hym : y.1 < m
          · left
            rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
            have hx_row := YoungDiagram.mem_iff_lt_rowLen.mp hxn
            have hanti := ν.rowLen_anti y.1 x.1 hyx.1
            have hτ_ge := rowLen_le_of_le hτ1 y.1
            rw [truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn hym).elim)] at hτ_ge
            have hy2 := hyx.2; omega
          · right; exact ⟨ν.isLowerSet hyx hxn, by omega⟩
      let ρ : YoungDiagram := ⟨cells, hlow⟩
      have hρ_row : ∀ r, ρ.rowLen r = if r < m then τ.rowLen r else ν.rowLen r := by
        intro r
        have hmem_ρ : ∀ c, (r, c) ∈ ρ ↔ (r < m ∧ (r, c) ∈ τ) ∨ (m ≤ r ∧ (r, c) ∈ ν) := fun c => by
          change (r, c) ∈ τ.cells ∪ ν.cells.filter (fun p => m ≤ p.1) ↔ _
          simp only [Finset.mem_union, Finset.mem_filter, YoungDiagram.mem_cells]
          constructor
          · rintro (h | ⟨h, hr⟩)
            · left
              have hlen : τ.length ≤ m := (length_le_of_le hτ2).trans (truncDiag_length_le m lam)
              have hr : r < m := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp (τ.up_left_mem le_rfl (Nat.zero_le c) h)) hlen
              exact ⟨hr, h⟩
            · exact Or.inr ⟨hr, h⟩
          · rintro (⟨_, h⟩ | ⟨hr, h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨h, hr⟩
        split_ifs with hr
        · apply le_antisymm
          · by_contra hgt; push Not at hgt
            rcases (hmem_ρ (τ.rowLen r)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt) with ⟨_, h⟩ | ⟨h, _⟩
            · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp h)
            · omega
          · by_cases h0 : τ.rowLen r = 0
            · rw [h0]; exact Nat.zero_le _
            · have := YoungDiagram.mem_iff_lt_rowLen.mp
                ((hmem_ρ (τ.rowLen r - 1)).mpr (Or.inl ⟨hr, YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩))
              omega
        · apply le_antisymm
          · by_contra hgt; push Not at hgt
            rcases (hmem_ρ (ν.rowLen r)).mp (YoungDiagram.mem_iff_lt_rowLen.mpr hgt) with ⟨h, _⟩ | ⟨_, h⟩
            · omega
            · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp h)
          · by_cases h0 : ν.rowLen r = 0
            · rw [h0]; exact Nat.zero_le _
            · have := YoungDiagram.mem_iff_lt_rowLen.mp
                ((hmem_ρ (ν.rowLen r - 1)).mpr (Or.inr ⟨by omega, YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)⟩))
              omega
      refine ⟨ρ, Finset.mem_filter.mpr ⟨mem_midDiags.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro c hc; rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
        rw [hρ_row c.1]; split_ifs with hr
        · have := rowLen_le_of_le hτ1 c.1
          rw [truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at this; omega
        · exact hc
      · intro c hc; rw [YoungDiagram.mem_iff_lt_rowLen] at hc ⊢
        rw [hρ_row c.1] at hc; split_ifs at hc with hr
        · have := rowLen_le_of_le hτ2 c.1
          rw [truncDiag_rowLen, ite_eq_left_iff.mpr (fun hn => (hn hr).elim)] at this; omega
        · rw [htail c.1 (by omega)]; exact hc
      · intro r hr; rw [hρ_row r, ite_eq_right_iff.mpr (fun h => by omega)]
      · apply YoungDiagram.ext; ext ⟨r, c⟩
        simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, truncDiag_rowLen, hρ_row]
        split_ifs with hr
        · rfl
        · have hlen : τ.length ≤ m := (length_le_of_le hτ2).trans (truncDiag_length_le m lam)
          rw [YoungDiagram.rowLen_eq_zero_of_length_le (hlen.trans (by omega))]
    · intro ρ hρ
      have hfixρ := (Finset.mem_filter.mp hρ).2
      rw [hcol_eq bA p' ν ρ hfixρ,
        hcol_eq bB q' ρ lam (fun r hr => (htail r hr).trans (hfixρ r hr).symm)]
  rw [hred b₁ b₂ p q, hred b₂ b₁ q p]
  exact colOp_comm b₁ b₂ m p q (truncDiag_length_le m ν) (truncDiag_length_le m lam)

/-! ### The determinant of column operators -/

/-- The composition of a list of operators, with the first operator of the list applied first. -/
def opListComp {K : Type*} [CommRing K] :
    List (YoungDiagram → YoungDiagram → K) → YoungDiagram → YoungDiagram → K
  | [] => opId
  | A :: rest => opComp (opListComp rest) A

/-- The composition of the empty list is the identity. -/
theorem opListComp_nil {K : Type*} [CommRing K] :
    opListComp ([] : List (YoungDiagram → YoungDiagram → K)) = opId := rfl

/-- The first operator of a list is applied first. -/
theorem opListComp_cons {K : Type*} [CommRing K] (A : YoungDiagram → YoungDiagram → K)
    (rest : List (YoungDiagram → YoungDiagram → K)) :
    opListComp (A :: rest) = opComp (opListComp rest) A := rfl

/-- The composition of a concatenation `l₁ ++ l₂` is that of `l₂` after that of `l₁`. -/
theorem opListComp_append {K : Type*} [CommRing K]
    (l₁ l₂ : List (YoungDiagram → YoungDiagram → K)) :
    opListComp (l₁ ++ l₂) = opComp (opListComp l₂) (opListComp l₁) := by
  induction l₁ with
  | nil =>
    funext ν lam
    have htri : IsUpperTri (opListComp l₂) := by
      induction l₂ with
      | nil => exact isUpperTri_opId
      | cons _ _ _ => exact isUpperTri_opComp
    rw [List.nil_append, opListComp_nil, opComp_id_right htri]
  | cons A rest ih =>
    funext ν lam
    rw [List.cons_append, opListComp_cons, ih, opListComp_cons, opComp_assoc]

/-- The composition of a list of operators vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_opListComp {K : Type*} [CommRing K]
    (l : List (YoungDiagram → YoungDiagram → K)) : IsUpperTri (opListComp l) := by
  cases l with
  | nil => exact isUpperTri_opId
  | cons _ _ => exact isUpperTri_opComp

/-- If every operator of a list commutes with `P` on diagrams with at most `n` rows, then so does
their composition. -/
theorem opComm_opP_opListComp {K : Type*} [CommRing K] (a : ℤ → K) (n : ℕ)
    (l : List (YoungDiagram → YoungDiagram → K))
    (hl : ∀ A ∈ l, ∀ {ν lam : YoungDiagram}, ν.length ≤ n → lam.length ≤ n →
      opComm (opP a n) A ν lam = 0) :
    ∀ {ν lam : YoungDiagram}, ν.length ≤ n → lam.length ≤ n →
      opComm (opP a n) (opListComp l) ν lam = 0 := by
  induction l with
  | nil =>
    intro ν lam _ _
    exact opComm_id (isUpperTri_opP a n) ν lam
  | cons A rest ih =>
    intro ν lam hν hlam
    rw [opListComp_cons, opComm_comp]
    have h1 : opComp (opComm (opP a n) (opListComp rest)) A ν lam = 0 := by
      unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
      have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
      rw [ih (fun B hB => hl B (List.mem_cons_of_mem A hB)) hρ_len hlam, zero_mul]
    have h2 : opComp (opListComp rest) (opComm (opP a n) A) ν lam = 0 := by
      unfold opComp; refine Finset.sum_eq_zero fun ρ hρ => ?_
      have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
      rw [hl A List.mem_cons_self hν hρ_len, mul_zero]
    rw [h1, h2, add_zero]

/-- The entry `(i, j)` of the matrix of column operators for `μ`. It is `C_h` with
`h = μ'_i + j - i` and the parameters `b_{k-j}` in place of `b_k`, or zero if `h` is negative. -/
def colMatOp {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (μ : YoungDiagram)
    (i j : Fin (μ.rowLen 0)) : YoungDiagram → YoungDiagram → K :=
  if i.val ≤ μ.colLen i.val + j.val then
    colOp a (fun k => b (k - (j.val : ℤ))) n (μ.colLen i.val + j.val - i.val)
  else fun _ _ => 0

/-- The determinant of the matrix `colMatOp a b n μ`, expanded over permutations. In each term the
operators are composed in the order of the columns. -/
def detColOp {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (μ : YoungDiagram)
    (ν lam : YoungDiagram) : K :=
  ∑ σ : Equiv.Perm (Fin (μ.rowLen 0)),
    ((Equiv.Perm.sign σ : ℤ) : K) *
      opListComp (List.ofFn fun j => colMatOp a b n μ (σ j) j) ν lam

/-- The operator `detColOp a b n μ` vanishes unless `ν ⊆ λ`. -/
theorem isUpperTri_detColOp {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (μ : YoungDiagram) :
    IsUpperTri (detColOp a b n μ) := by
  intro ν lam hnot
  unfold detColOp
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [isUpperTri_opListComp _ ν lam hnot, mul_zero]

/-- The operator `detColOp a b n μ` commutes with `P` on diagrams with at most `n` rows. -/
theorem opComm_opP_detColOp {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (μ : YoungDiagram)
    {ν lam : YoungDiagram} (hν : ν.length ≤ n) (hlam : lam.length ≤ n) :
    opComm (opP a n) (detColOp a b n μ) ν lam = 0 := by
  unfold opComm opComp detColOp
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := midDiags ν lam), ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hmul : (∑ ρ ∈ midDiags ν lam, opP a n ρ lam *
      (((Equiv.Perm.sign σ : ℤ) : K) * opListComp (List.ofFn fun j => colMatOp a b n μ (σ j) j) ν ρ)) -
      (∑ ρ ∈ midDiags ν lam, (((Equiv.Perm.sign σ : ℤ) : K) *
      opListComp (List.ofFn fun j => colMatOp a b n μ (σ j) j) ρ lam) * opP a n ν ρ) =
      ((Equiv.Perm.sign σ : ℤ) : K) *
        opComm (opP a n) (opListComp (List.ofFn fun j => colMatOp a b n μ (σ j) j)) ν lam := by
    unfold opComm opComp
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hmul, opComm_opP_opListComp a n _ (fun A hA => ?_) hν hlam, mul_zero]
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hA
  intro x y hx hy
  unfold colMatOp
  split_ifs
  · exact opComm_opP_colOp a _ n _ hx hy
  · simp [opComm, opComp]

/-! ### Expansion of the determinant and cancellation -/

/-- The value of a composition at two diagrams with at most `n` rows depends only on the values of
the two operators at such diagrams. -/
theorem opComp_congr_len {K : Type*} [CommRing K] {n : ℕ}
    {A₁ A₂ B₁ B₂ : YoungDiagram → YoungDiagram → K} {ν lam : YoungDiagram}
    (hν : ν.length ≤ n) (hlam : lam.length ≤ n)
    (hA : ∀ x y, x.length ≤ n → y.length ≤ n → A₁ x y = A₂ x y)
    (hB : ∀ x y, x.length ≤ n → y.length ≤ n → B₁ x y = B₂ x y) :
    opComp A₁ B₁ ν lam = opComp A₂ B₂ ν lam := by
  unfold opComp
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ_len : ρ.length ≤ n := (length_le_of_le (mem_midDiags.mp hρ).2).trans hlam
  rw [hA ρ lam hρ_len hlam, hB ν ρ hν hρ_len]

/-- The composition of a list of finite sums of operators is the sum over all choices of one term
from each sum. -/
theorem opListComp_ofFn_sum {K : Type*} [CommRing K] {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (F : Fin m → Finset α)
      (op : Fin m → α → YoungDiagram → YoungDiagram → K) (ν lam : YoungDiagram),
      opListComp (List.ofFn fun j => fun x y => ∑ a ∈ F j, op j a x y) ν lam =
        ∑ S ∈ Fintype.piFinset F, opListComp (List.ofFn fun j => op j (S j)) ν lam := by
  intro m
  induction m with
  | zero =>
    intro F op ν lam
    simp only [List.ofFn_zero, opListComp_nil]
    have hpi : Fintype.piFinset F = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ i => Fin.elim0 i⟩
    rw [hpi, Finset.sum_singleton]
  | succ m ih =>
    intro F op ν lam
    rw [List.ofFn_succ, opListComp_cons, opComp_sum_right]
    let F' : Fin m → Finset α := fun j => F j.succ
    let op' : Fin m → α → YoungDiagram → YoungDiagram → K := fun j => op j.succ
    have hstep : ∀ a ∈ F 0,
        opComp (opListComp (List.ofFn fun j : Fin m => fun x y => ∑ b ∈ F' j, op' j b x y))
          (op 0 a) ν lam =
        ∑ S' ∈ Fintype.piFinset F',
          opComp (opListComp (List.ofFn fun j : Fin m => op' j (S' j))) (op 0 a) ν lam := by
      intro a _
      have heq : opListComp (List.ofFn fun j : Fin m => fun x y => ∑ b ∈ F' j, op' j b x y) =
          fun x y => ∑ S' ∈ Fintype.piFinset F', opListComp (List.ofFn fun j : Fin m => op' j (S' j)) x y := by
        funext x y; exact ih F' op' x y
      rw [heq, opComp_sum_left]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      rw [Fintype.mem_piFinset] at h2 ⊢
      intro j; refine Fin.cases ?_ ?_ j
      · simpa using h1
      · intro i; simpa using h2 i
    · intro p₁ _ p₂ _ h
      apply Prod.ext
      · simpa using congrFun h 0
      · funext i; simpa using congrFun h i.succ
    · intro S hS
      rw [Fintype.mem_piFinset] at hS
      refine ⟨(S 0, fun i => S i.succ),
        Finset.mem_product.mpr ⟨hS 0, Fintype.mem_piFinset.mpr fun i => hS i.succ⟩, ?_⟩
      funext j; refine Fin.cases ?_ ?_ j <;> simp
    · intro p _
      rw [List.ofFn_succ, opListComp_cons]
      simp [op']

/-- The composition of a list of operators, written with the product of the operators `j` and
`j + 1` in the middle. -/
theorem opListComp_split_adj {K : Type*} [CommRing K] {m : ℕ}
    (f : Fin m → YoungDiagram → YoungDiagram → K) (hf : ∀ k, IsUpperTri (f k))
    (j : Fin m) (hj : j.val + 1 < m) :
    opListComp (List.ofFn f) =
      opComp (opListComp ((List.ofFn f).drop (j.val + 2)))
        (opComp (opComp (f ⟨j.val + 1, hj⟩) (f j))
          (opListComp ((List.ofFn f).take j.val))) := by
  have hlen : (List.ofFn f).length = m := List.length_ofFn
  have hlist : List.ofFn f =
      (List.ofFn f).take j.val ++ ([f j, f ⟨j.val + 1, hj⟩] ++ (List.ofFn f).drop (j.val + 2)) := by
    have h1 := (List.take_append_drop j.val (List.ofFn f)).symm
    have h2 : (List.ofFn f).drop j.val = f j :: (List.ofFn f).drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getElem_ofFn]
    have h3 : (List.ofFn f).drop (j.val + 1) = f ⟨j.val + 1, hj⟩ :: (List.ofFn f).drop (j.val + 2) := by
      rw [List.drop_eq_getElem_cons (by omega), List.getElem_ofFn]
    rw [h2, h3] at h1
    simpa using h1
  conv_lhs => rw [hlist]
  rw [opListComp_append, opListComp_append]
  have hpair : opListComp [f j, f ⟨j.val + 1, hj⟩] = opComp (f ⟨j.val + 1, hj⟩) (f j) := by
    have hid : opComp opId (f ⟨j.val + 1, hj⟩) = f ⟨j.val + 1, hj⟩ := by
      funext x y; exact opComp_id_left (hf ⟨j.val + 1, hj⟩) x y
    rw [opListComp_cons, opListComp_cons, opListComp_nil, hid]
  rw [hpair]
  funext x y
  exact opComp_assoc _ _ _ x y

/-- The set of entries in column `j` of a reverse tableau `E`. -/
def colSetOfTab (n : ℕ) (μ : YoungDiagram) (E : RevTab n μ) (j : Fin (μ.rowLen 0)) :
    Finset (Fin n) :=
  (Finset.range (μ.colLen j.val)).attach.image fun r =>
    ⟨E.e r.1 j.val, E.lt_n r.1 j.val (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r.2))⟩

/-- The entries of a column of a reverse tableau are distinct, so their number is the length of the
column. -/
theorem card_colSetOfTab (n : ℕ) (μ : YoungDiagram) (E : RevTab n μ) (j : Fin (μ.rowLen 0)) :
    (colSetOfTab n μ E j).card = μ.colLen j.val := by
  unfold colSetOfTab
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro r₁ r₂ heq
    apply Subtype.ext
    have hval : E.e r₁.1 j.val = E.e r₂.1 j.val := congrArg Fin.val heq
    rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq' | hlt
    · exfalso
      have := E.cols r₁.1 r₂.1 j.val hlt (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r₂.2))
      omega
    · exact heq'
    · exfalso
      have := E.cols r₂.1 r₁.1 j.val hlt (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r₁.2))
      omega

/-- The sum over barred reverse tableaux of shape `μ` in Molev's Lemma 2.4, (2.4), p. 9. For each
reverse tableau with entries less than `n` we compose the operators of its columns, starting with
column 0. The bars correspond to the boxes added to `ν`. The tableaux need not be bounded by `lam`.
-/
def unboundedLR {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ) (μ ν lam : YoungDiagram) : K :=
  ∑ E ∈ revTabs n μ,
    opListComp (List.ofFn fun j : Fin (μ.rowLen 0) =>
      colWeight a (fun k => b (k - (j.val : ℤ))) n (colSetOfTab n μ E j)) ν lam

/-- The condition on column sets `S_0, …, S_{m-1}` that `S_{j+1}` has at most as many elements `≥ x`
as `S_j`, for all `j` and `x`. -/
def IsNonCrossing (n m : ℕ) (S : Fin m → Finset (Fin n)) : Prop :=
  ∀ (j : Fin m) (hj : j.val + 1 < m) (x : Fin n),
    ((S ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card ≤
      ((S j).filter (fun u => x ≤ u)).card

/-- The entries of column `j` of a reverse tableau in decreasing order are `E(0, j), E(1, j), …`. -/
theorem colSetOfTab_sort_get (n : ℕ) (μ : YoungDiagram) (E : RevTab n μ)
    (j : Fin (μ.rowLen 0)) (r : ℕ) (hr : r < μ.colLen j.val) :
    ((colSetOfTab n μ E j).sort (· ≥ ·)).get
      ⟨r, by rw [Finset.length_sort, card_colSetOfTab]; exact hr⟩ =
    ⟨E.e r j.val, E.lt_n r j.val (YoungDiagram.mem_iff_lt_colLen.mpr hr)⟩ := by
  let S := colSetOfTab n μ E j
  let l := S.sort (· ≥ ·)
  have hlen : l.length = μ.colLen j.val := by rw [Finset.length_sort, card_colSetOfTab]
  let l' : List (Fin n) := List.ofFn fun i : Fin (μ.colLen j.val) =>
    ⟨E.e i.val j.val, E.lt_n i.val j.val (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt)⟩
  have hl_eq : l = l' := by
    refine List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => le_antisymm h2 h1)
      (Finset.pairwise_sort S (· ≥ ·)) ?_ ?_
    · rw [List.pairwise_iff_get]
      intro a b hab
      simp only [l', List.get_eq_getElem, List.getElem_ofFn]
      exact le_of_lt (E.cols a.val b.val j.val hab (YoungDiagram.mem_iff_lt_colLen.mpr (by
        have := b.isLt; simp only [l', List.length_ofFn] at this; exact this)))
    · have hnd1 : l.Nodup := Finset.sort_nodup S (· ≥ ·)
      have hnd2 : l'.Nodup := by
        rw [List.nodup_ofFn]
        intro a b hab
        have hval : E.e a.val j.val = E.e b.val j.val := congrArg Fin.val hab
        apply Fin.ext
        rcases lt_trichotomy a.val b.val with h | h | h
        · exfalso; have := E.cols a.val b.val j.val h (YoungDiagram.mem_iff_lt_colLen.mpr b.isLt); omega
        · exact h
        · exfalso; have := E.cols b.val a.val j.val h (YoungDiagram.mem_iff_lt_colLen.mpr a.isLt); omega
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro x
      simp only [l, Finset.mem_sort, S, colSetOfTab, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range, l', List.mem_ofFn]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨a.val, a.isLt, rfl⟩
  have hget : l.get ⟨r, by omega⟩ = l'.get ⟨r, by simp [l', hr]⟩ := by
    simp only [List.get_eq_getElem]; congr 1
  rw [hget]
  simp [l']

/-- The column sets that can occur in position `j` of a term of the determinant for the permutation
`σ`: all sets with `μ'_{σ(j)} + j - σ(j)` elements, or none if this number is negative. -/
private def detFset (μ : YoungDiagram) (n : ℕ)
    (σ : Equiv.Perm (Fin (μ.rowLen 0))) (j : Fin (μ.rowLen 0)) : Finset (Finset (Fin n)) :=
  if (σ j).val ≤ μ.colLen (σ j).val + j.val then
    Finset.powersetCard (μ.colLen (σ j).val + j.val - (σ j).val) Finset.univ
  else ∅

/-- The pairs `(σ, S)` indexing the expansion of `detColOp`: a permutation and, for every `j`, a
column set in `detFset μ n σ j`. -/
private def detValidPairs (μ : YoungDiagram) (n : ℕ) :
    Finset (Equiv.Perm (Fin (μ.rowLen 0)) × (Fin (μ.rowLen 0) → Finset (Fin n))) :=
  Finset.univ.sigma (fun σ => Fintype.piFinset (detFset μ n σ)) |>.map
    ⟨fun p => (p.1, p.2), fun p₁ p₂ h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      cases p₁; cases p₂; dsimp at h1 h2; subst h1; subst h2; rfl⟩

/-- The defining property of the pairs in `detValidPairs μ n`. -/
private lemma mem_detValidPairs (μ : YoungDiagram) (n : ℕ)
    (p : Equiv.Perm (Fin (μ.rowLen 0)) × (Fin (μ.rowLen 0) → Finset (Fin n))) :
    p ∈ detValidPairs μ n ↔ ∀ j : Fin (μ.rowLen 0), p.2 j ∈ detFset μ n p.1 j := by
  rcases p with ⟨σ, S⟩
  simp only [detValidPairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨σ', S'⟩, h, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact h
  · intro h; exact ⟨⟨σ, S⟩, h, rfl⟩

/-- The expansion of `detColOp` as a signed sum over the pairs `(σ, S)` in `detValidPairs μ n`. -/
private theorem detColOp_expand (b : ℤ → ParamF) {n : ℕ} (μ ν lam : YoungDiagram) :
    detColOp genA b n μ ν lam =
      ∑ p ∈ detValidPairs μ n,
        ((Equiv.Perm.sign p.1 : ℤ) : ParamF) *
          opListComp (List.ofFn fun j => colWeight genA (fun k => b (k - (j.val : ℤ))) n (p.2 j)) ν lam := by
  let m := μ.rowLen 0
  let Fset := detFset μ n
  let colW (j : Fin m) (S : Finset (Fin n)) : YoungDiagram → YoungDiagram → ParamF :=
    colWeight genA (fun k => b (k - (j.val : ℤ))) n S
  unfold detColOp
  have hinner : ∀ σ : Equiv.Perm (Fin m),
      opListComp (List.ofFn fun j => colMatOp genA b n μ (σ j) j) ν lam =
        ∑ S ∈ Fintype.piFinset (Fset σ),
          opListComp (List.ofFn fun j => colW j (S j)) ν lam := by
    intro σ
    have hmat : (fun j => colMatOp genA b n μ (σ j) j) =
        (fun j => fun x y => ∑ S ∈ Fset σ j, colW j S x y) := by
      funext j x y
      dsimp only [colMatOp, Fset, detFset, colW]
      by_cases h : (σ j).val ≤ μ.colLen (σ j).val + j.val
      · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
        rfl
      · rw [ite_eq_right_iff.mpr (fun hn => (h hn).elim),
          ite_eq_right_iff.mpr (fun hn => (h hn).elim), Finset.sum_empty]
    rw [hmat, opListComp_ofFn_sum]
  have hsum_eq : (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ParamF) *
      opListComp (List.ofFn fun j => colMatOp genA b n μ (σ j) j) ν lam) =
      ∑ σ : Equiv.Perm (Fin m), ∑ S ∈ Fintype.piFinset (Fset σ),
        ((Equiv.Perm.sign σ : ℤ) : ParamF) * opListComp (List.ofFn fun j => colW j (S j)) ν lam := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hinner σ, Finset.mul_sum]
  rw [hsum_eq]
  symm
  dsimp only [detValidPairs]
  rw [Finset.sum_map, Finset.sum_sigma']
  rfl

/-- **Noncrossing pairs.** A noncrossing pair has `σ = 1`, and its sets are the columns of a unique
reverse tableau of shape `μ`. The sum over the noncrossing pairs is therefore `unboundedLR`. -/
private theorem detColOp_goodPairs_eq_unboundedLR (b : ℤ → ParamF) {n : ℕ} (μ ν lam : YoungDiagram) :
    (∑ p ∈ (detValidPairs μ n).filter (fun p => IsNonCrossing n (μ.rowLen 0) p.2),
      ((Equiv.Perm.sign p.1 : ℤ) : ParamF) *
        opListComp (List.ofFn fun j => colWeight genA (fun k => b (k - (j.val : ℤ))) n (p.2 j)) ν lam) =
      unboundedLR genA b n μ ν lam := by
  let m := μ.rowLen 0
  let Fset := detFset μ n
  let colW (j : Fin m) (S : Finset (Fin n)) : YoungDiagram → YoungDiagram → ParamF :=
    colWeight genA (fun k => b (k - (j.val : ℤ))) n S
  let validPairs := detValidPairs μ n
  have hmem_valid := mem_detValidPairs μ n
  let goodPairs := validPairs.filter (fun p => IsNonCrossing n m p.2)
  change (∑ p ∈ goodPairs,
      ((Equiv.Perm.sign p.1 : ℤ) : ParamF) *
        opListComp (List.ofFn fun j => colW j (p.2 j)) ν lam) =
      unboundedLR genA b n μ ν lam
  -- The noncrossing pairs are in bijection with `revTabs n μ`.
  have hgood : (∑ p ∈ goodPairs,
      ((Equiv.Perm.sign p.1 : ℤ) : ParamF) *
        opListComp (List.ofFn fun j => colW j (p.2 j)) ν lam) =
      unboundedLR genA b n μ ν lam := by
    unfold unboundedLR
    symm
    refine Finset.sum_bij (fun E _ => (1, colSetOfTab n μ E)) ?_ ?_ ?_ ?_
    · intro E _
      rw [Finset.mem_filter, hmem_valid]
      refine ⟨fun j => ?_, fun j hj x => ?_⟩
      · simp only [detFset, Equiv.Perm.one_apply, Nat.add_sub_cancel, le_add_self, ↓reduceIte,
          Finset.mem_powersetCard, Finset.subset_univ, true_and, card_colSetOfTab]
      · -- Reverse-tableau row monotonicity implies non-crossing.
        let f : Fin n → Fin n := fun u => u
        have hsub : ((colSetOfTab n μ E ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card ≤
            ((colSetOfTab n μ E j).filter (fun u => x ≤ u)).card := by
          -- Map each `r < μ.colLen (j+1)` with `x ≤ E.e r (j+1)` to `⟨E.e r j, _⟩`.
          let R₁ := (Finset.range (μ.colLen (j.val + 1))).filter (fun r => x.val ≤ E.e r (j.val + 1))
          have hc1 : ((colSetOfTab n μ E ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card = R₁.card := by
            symm
            refine Finset.card_bij
              (fun r hr => ⟨E.e r (j.val + 1), E.lt_n r (j.val + 1)
                (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hr).1))⟩)
              ?_ ?_ ?_
            · intro r hr
              obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
              exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
                ⟨⟨r, hr1⟩, Finset.mem_attach _ _, rfl⟩, hr2⟩
            · intro r₁ hr₁ r₂ hr₂ heq
              have hv : E.e r₁ (j.val + 1) = E.e r₂ (j.val + 1) := congrArg Fin.val heq
              rcases lt_trichotomy r₁ r₂ with h | h | h
              · exfalso; have := E.cols r₁ r₂ (j.val + 1) h
                  (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)); omega
              · exact h
              · exfalso; have := E.cols r₂ r₁ (j.val + 1) h
                  (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)); omega
            · intro u hu
              obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
              obtain ⟨⟨r, hr⟩, _, rfl⟩ := Finset.mem_image.mp hu1
              exact ⟨r, Finset.mem_filter.mpr ⟨hr, hu2⟩, rfl⟩
          rw [hc1]
          have hcol_le : μ.colLen (j.val + 1) ≤ μ.colLen j.val :=
            μ.colLen_anti j.val (j.val + 1) (Nat.le_succ _)
          have hle_img : R₁.card ≤ ((colSetOfTab n μ E j).filter (fun u => x ≤ u)).card := by
            refine Finset.card_le_card_of_injOn
              (fun r => if hr : r < μ.colLen j.val then
                ⟨E.e r j.val, E.lt_n r j.val (YoungDiagram.mem_iff_lt_colLen.mpr hr)⟩
              else x) ?_ ?_
            · intro r hr
              obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
              have hrm : r < μ.colLen (j.val + 1) := Finset.mem_range.mp hr1
              have hrj : r < μ.colLen j.val := lt_of_lt_of_le hrm hcol_le
              simp only [hrj, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter]
              refine ⟨Finset.mem_image.mpr ⟨⟨r, Finset.mem_range.mpr hrj⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
              have hrow := E.rows r j.val (j.val + 1) (Nat.le_succ _)
                (YoungDiagram.mem_iff_lt_colLen.mpr hrm)
              exact show x.val ≤ E.e r j.val from le_trans hr2 hrow
            · intro r₁ hr₁ r₂ hr₂ heq
              have h1 : r₁ < μ.colLen j.val := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1) hcol_le
              have h2 : r₂ < μ.colLen j.val := lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1) hcol_le
              simp only [h1, h2, ↓reduceDIte] at heq
              have hv : E.e r₁ j.val = E.e r₂ j.val := congrArg Fin.val heq
              rcases lt_trichotomy r₁ r₂ with h | h | h
              · exfalso; have := E.cols r₁ r₂ j.val h (YoungDiagram.mem_iff_lt_colLen.mpr h2); omega
              · exact h
              · exfalso; have := E.cols r₂ r₁ j.val h (YoungDiagram.mem_iff_lt_colLen.mpr h1); omega
          exact hle_img
        exact hsub
    · intro E₁ _ E₂ _ heq
      have hS := congrArg Prod.snd heq
      ext r c
      by_cases hc : (r, c) ∈ μ
      · have hcm : c < m := by
          have := μ.up_left_mem (Nat.zero_le r) le_rfl hc
          exact YoungDiagram.mem_iff_lt_rowLen.mp this
        have hrc : r < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hSj : colSetOfTab n μ E₁ ⟨c, hcm⟩ = colSetOfTab n μ E₂ ⟨c, hcm⟩ := congrFun hS ⟨c, hcm⟩
        have h1 := colSetOfTab_sort_get n μ E₁ ⟨c, hcm⟩ r hrc
        have h2 := colSetOfTab_sort_get n μ E₂ ⟨c, hcm⟩ r hrc
        have hget : ((colSetOfTab n μ E₁ ⟨c, hcm⟩).sort (· ≥ ·)).get
            ⟨r, by rw [Finset.length_sort, card_colSetOfTab]; exact hrc⟩ =
            ((colSetOfTab n μ E₂ ⟨c, hcm⟩).sort (· ≥ ·)).get
            ⟨r, by rw [Finset.length_sort, card_colSetOfTab]; exact hrc⟩ := by
          simp only [List.get_eq_getElem, hSj]
        rw [h1, h2] at hget
        exact congrArg Fin.val hget
      · rw [E₁.empty r c hc, E₂.empty r c hc]
    · intro ⟨σ, S⟩ hp
      rw [Finset.mem_filter, hmem_valid] at hp
      obtain ⟨hvalid, hnc⟩ := hp
      -- First, `σ = 1`.
      have hσ_id : σ = 1 := by
        -- `σ` is strictly increasing.
        have hmono : ∀ (j : Fin m) (hj : j.val + 1 < m), (σ j).val < (σ ⟨j.val + 1, hj⟩).val := by
          intro j hj
          have hv1 := hvalid j
          have hv2 := hvalid ⟨j.val + 1, hj⟩
          simp only [detFset] at hv1 hv2
          split_ifs at hv1 with hg1
          · split_ifs at hv2 with hg2
            · have hc1 := (Finset.mem_powersetCard.mp hv1).2
              have hc2 := (Finset.mem_powersetCard.mp hv2).2
              have hcard_le : (S ⟨j.val + 1, hj⟩).card ≤ (S j).card := by
                by_cases hn0 : n = 0
                · subst hn0
                  have h1 : S ⟨j.val + 1, hj⟩ = ∅ := Finset.eq_empty_of_isEmpty _
                  have h2 : S j = ∅ := Finset.eq_empty_of_isEmpty _
                  rw [h1, h2]
                · have h0 := hnc j hj ⟨0, Nat.pos_of_ne_zero hn0⟩
                  have hf : ∀ T : Finset (Fin n), T.filter (fun u => (⟨0, Nat.pos_of_ne_zero hn0⟩ : Fin n) ≤ u) = T := fun T =>
                    Finset.filter_true_of_mem (fun u _ => Nat.zero_le u.val)
                  rw [hf, hf] at h0; exact h0
              by_contra hge; push Not at hge
              have hne : (σ j).val ≠ (σ ⟨j.val + 1, hj⟩).val := fun h => by
                have := σ.injective (Fin.ext h)
                have := congrArg Fin.val this; dsimp at this; omega
              have hlt : (σ ⟨j.val + 1, hj⟩).val < (σ j).val := by omega
              have hanti := μ.colLen_anti (σ ⟨j.val + 1, hj⟩).val (σ j).val (le_of_lt hlt)
              omega
            · simp at hv2
          · simp at hv1
        have hstrict : StrictMono σ := by
          intro a b hab
          have hstep : ∀ d, ∀ i : Fin m, (hi : i.val + d < m) →
              (σ i).val < (σ ⟨i.val + d, hi⟩).val ∨ d = 0 := by
            intro d
            induction d with
            | zero => intro _ _; exact Or.inr rfl
            | succ d ih =>
              intro i hi
              left
              rcases ih i (by omega) with hlt | hd0
              · exact lt_trans hlt (hmono ⟨i.val + d, by omega⟩ hi)
              · subst hd0; simpa using hmono i hi
          rcases hstep (b.val - a.val) a (by omega) with hlt | h0
          · have hfin : (⟨a.val + (b.val - a.val), by omega⟩ : Fin m) = b := Fin.ext (by dsimp; omega)
            rw [hfin] at hlt; exact hlt
          · exfalso; have : a.val < b.val := hab; omega
        -- Any strictly increasing permutation of `Fin m` is the identity.
        ext j
        have h1 : ∀ i : Fin m, i.val ≤ (σ i).val := by
          suffices ∀ k (hk : k < m), k ≤ (σ ⟨k, hk⟩).val from fun i => this i.val i.isLt
          intro k
          induction k with
          | zero => intro _; exact Nat.zero_le _
          | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hlt : (σ ⟨k, by omega⟩).val < (σ ⟨k + 1, hk⟩).val :=
              hstrict (show (⟨k, by omega⟩ : Fin m) < ⟨k + 1, hk⟩ by change k < k + 1; omega)
            omega
        have h2 : ∀ i : Fin m, (σ i).val ≤ i.val := by
          intro i
          suffices ∀ k (hk : k < m), (σ ⟨m - 1 - k, by omega⟩).val ≤ m - 1 - k by
            have := this (m - 1 - i.val) (by omega)
            have hfin : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            rw [hfin] at this; omega
          intro k
          induction k with
          | zero => intro hk; have := (σ ⟨m - 1 - 0, by omega⟩).isLt; omega
          | succ k ih =>
            intro hk
            have hprev := ih (by omega)
            have hlt := hstrict (show (⟨m - 1 - (k + 1), by omega⟩ : Fin m) < ⟨m - 1 - k, by omega⟩ by
              change m - 1 - (k + 1) < m - 1 - k; omega)
            omega
        exact le_antisymm (h2 j) (h1 j)
      subst hσ_id
      have hcard : ∀ j : Fin m, (S j).card = μ.colLen j.val := fun j => by
        have hv := hvalid j
        simp only [detFset, Equiv.Perm.one_apply, Nat.add_sub_cancel, le_add_self, ↓reduceIte,
          Finset.mem_powersetCard] at hv
        exact hv.2
      -- Build `E : RevTab n μ` from the descending sorts of `S j`.
      let E : RevTab n μ := {
        e := fun r c =>
          if h : (r, c) ∈ μ then
            have hcm : c < m := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le r) le_rfl h)
            have hrc : r < ((S ⟨c, hcm⟩).sort (· ≥ ·)).length := by
              rw [Finset.length_sort, hcard ⟨c, hcm⟩]; exact YoungDiagram.mem_iff_lt_colLen.mp h
            (((S ⟨c, hcm⟩).sort (· ≥ ·))[r]'hrc).val
          else 0
        empty := fun r c h => dite_eq_right_iff.mpr fun h' => (h h').elim
        rows := fun r c₁ c₂ hle hmem => by
          have hmem1 : (r, c₁) ∈ μ := μ.up_left_mem le_rfl hle hmem
          simp only [hmem, hmem1, ↓reduceDIte]
          have hcm2 : c₂ < m := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le r) le_rfl hmem)
          -- By `hnc`, `S(j+1)[r] ≤ S(j)[r]`.
          have hone : ∀ (j : Fin m) (hj : j.val + 1 < m) (hr : r < μ.colLen (j.val + 1)),
              (((S ⟨j.val + 1, hj⟩).sort (· ≥ ·))[r]'(by rw [Finset.length_sort, hcard]; exact hr)).val ≤
              (((S j).sort (· ≥ ·))[r]'(by
                rw [Finset.length_sort, hcard]
                exact lt_of_lt_of_le hr (μ.colLen_anti j.val (j.val + 1) (Nat.le_succ _)))).val := by
            intro j hj hr
            let l := (S ⟨j.val + 1, hj⟩).sort (· ≥ ·)
            have hlen : r < l.length := by rw [Finset.length_sort, hcard]; exact hr
            let x := l[r]'hlen
            have hge_count : r + 1 ≤ ((S ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card := by
              have hpw := Finset.pairwise_sort (S ⟨j.val + 1, hj⟩) (· ≥ ·)
              have hnd := Finset.sort_nodup (S ⟨j.val + 1, hj⟩) (· ≥ ·)
              have hinj : Finset.card (Finset.range (r + 1)) ≤ ((S ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card := by
                refine Finset.card_le_card_of_injOn
                  (fun i => if hi : i < l.length then l.get ⟨i, hi⟩ else x) ?_ ?_
                · intro i hi
                  have hil : i < l.length := by simp only [Finset.mem_coe, Finset.mem_range] at hi; omega
                  simp only [hil, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter]
                  refine ⟨(Finset.mem_sort (· ≥ ·)).mp (List.get_mem l ⟨i, hil⟩), ?_⟩
                  by_cases hir : i = r
                  · subst hir; exact le_rfl
                  · have hlt : i < r := by simp only [Finset.mem_coe, Finset.mem_range] at hi; omega
                    exact List.pairwise_iff_get.mp hpw ⟨i, hil⟩ ⟨r, hlen⟩ hlt
                · intro i₁ hi₁ i₂ hi₂ heq
                  have h1 : i₁ < l.length := by simp only [Finset.mem_coe, Finset.mem_range] at hi₁; omega
                  have h2 : i₂ < l.length := by simp only [Finset.mem_coe, Finset.mem_range] at hi₂; omega
                  simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq)
              simpa using hinj
            have hge_j : r + 1 ≤ ((S j).filter (fun u => x ≤ u)).card :=
              le_trans hge_count (hnc j hj x)
            let lj := (S j).sort (· ≥ ·)
            have hpwj := Finset.pairwise_sort (S j) (· ≥ ·)
            have hlenj : r < lj.length := by
              rw [Finset.length_sort, hcard]
              exact lt_of_lt_of_le hr (μ.colLen_anti j.val (j.val + 1) (Nat.le_succ _))
            by_contra hlt_x; push Not at hlt_x
            have hsub_r : ((S j).filter (fun u => x ≤ u)).card ≤ r := by
              have hcard_r : (Finset.univ.filter (fun i : Fin lj.length => i.val < r)).card ≤ r := by
                have h := Finset.card_image_of_injective
                  (s := Finset.univ.filter (fun i : Fin lj.length => i.val < r))
                  (f := Fin.val) Fin.val_injective
                rw [← h]
                have hsub : (Finset.univ.filter (fun i : Fin lj.length => i.val < r)).image Fin.val ⊆ Finset.range r := by
                  intro k hk
                  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
                  exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
                exact (Finset.card_le_card hsub).trans (by simp)
              refine le_trans ?_ hcard_r
              have hsub2 : (S j).filter (fun u => x ≤ u) ⊆
                  (Finset.univ.filter (fun i : Fin lj.length => i.val < r)).image (fun i => lj.get i) := by
                intro u hu
                obtain ⟨huS, hxu⟩ := Finset.mem_filter.mp hu
                obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≥ ·)).mpr huS)
                refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt'
                · have hfin : i = ⟨r, hlenj⟩ := Fin.ext heq.symm
                  rw [hfin] at hxu; exact not_le_of_gt hlt_x hxu
                · have := List.pairwise_iff_get.mp hpwj ⟨r, hlenj⟩ i hlt'
                  exact not_le_of_gt hlt_x (le_trans hxu this)
              exact (Finset.card_le_card hsub2).trans Finset.card_image_le
            omega
          -- Induction on `c₂ - c₁` using `hone`.
          suffices ∀ d, ∀ c (hc : c + d < m) (hr : r < μ.colLen (c + d)),
              (((S ⟨c + d, hc⟩).sort (· ≥ ·))[r]'(by rw [Finset.length_sort, hcard]; exact hr)).val ≤
              (((S ⟨c, by omega⟩).sort (· ≥ ·))[r]'(by
                rw [Finset.length_sort, hcard]
                exact lt_of_lt_of_le hr (μ.colLen_anti c (c + d) (by omega)))).val by
            have hadd : c₁ + (c₂ - c₁) = c₂ := by omega
            have hr' : r < μ.colLen (c₁ + (c₂ - c₁)) := by rw [hadd]; exact YoungDiagram.mem_iff_lt_colLen.mp hmem
            have h := this (c₂ - c₁) c₁ (by omega) hr'
            have heq_idx : (⟨c₂, hcm2⟩ : Fin m) = ⟨c₁ + (c₂ - c₁), by omega⟩ := Fin.ext hadd.symm
            refine le_trans (le_of_eq ?_) h
            congr 1; congr 1; rw [heq_idx]
          intro d
          induction d with
          | zero => intro c hc hr; exact le_rfl
          | succ d ih =>
            intro c hc hr
            have hstep1 := ih c (by omega) (lt_of_lt_of_le hr (μ.colLen_anti (c + d) (c + (d + 1)) (by omega)))
            exact le_trans (hone ⟨c + d, by omega⟩ (by dsimp; omega) hr) hstep1
        cols := fun r₁ r₂ c hlt hmem => by
          have hmem1 : (r₁, c) ∈ μ := μ.up_left_mem (le_of_lt hlt) le_rfl hmem
          simp only [hmem, hmem1, ↓reduceDIte]
          have hcm : c < m := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le r₂) le_rfl hmem)
          let l := (S ⟨c, hcm⟩).sort (· ≥ ·)
          have hpw := Finset.pairwise_sort (S ⟨c, hcm⟩) (· ≥ ·)
          have hnd := Finset.sort_nodup (S ⟨c, hcm⟩) (· ≥ ·)
          have h1 : r₁ < l.length := by rw [Finset.length_sort, hcard]; exact YoungDiagram.mem_iff_lt_colLen.mp hmem1
          have h2 : r₂ < l.length := by rw [Finset.length_sort, hcard]; exact YoungDiagram.mem_iff_lt_colLen.mp hmem
          have hge := List.pairwise_iff_get.mp hpw ⟨r₁, h1⟩ ⟨r₂, h2⟩ hlt
          have hne := (List.nodup_iff_injective_get.mp hnd).ne (show (⟨r₁, h1⟩ : Fin _) ≠ ⟨r₂, h2⟩ by
            intro h; have := congrArg Fin.val h; dsimp at this; omega)
          exact lt_of_le_of_ne hge (Fin.val_ne_of_ne (Ne.symm hne))
        lt_n := fun r c hmem => by
          simp only [hmem, ↓reduceDIte]
          exact Fin.isLt _
      }
      refine ⟨E, mem_revTabs E, Prod.ext rfl ?_⟩
      funext j
      ext u
      simp only [colSetOfTab, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        have hmem : (r, j.val) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
        dsimp only [E]; simp only [hmem, ↓reduceDIte]
        exact (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
      · intro hu
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≥ ·)).mpr hu)
        have hi_lt : i.val < μ.colLen j.val :=
          lt_of_lt_of_eq i.isLt (by rw [Finset.length_sort, hcard])
        refine ⟨i.val, hi_lt, ?_⟩
        have hmem : (i.val, j.val) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hi_lt
        dsimp only [E]; simp only [hmem, ↓reduceDIte]
        exact Fin.ext (by
          change (((S j).sort (· ≥ ·))[i.val]'_).val = u.val
          exact congrArg Fin.val hi)
    · intro E _; simp [colW]
      rfl
  exact hgood

/-- The set of all `x` for which `S_{j+1}` has more elements `≥ x` than `S_j` for some `j`. -/
private def badViolX {n m : ℕ} (S : Fin m → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun x =>
    ∃ (j : Fin m) (hj : j.val + 1 < m),
      ((S j).filter (fun u => x ≤ u)).card < ((S ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card

/-- The set of all `j` for which `S_{j+1}` has more elements `≥ x` than `S_j`, for a given `x`. -/
private def badViolJ {n m : ℕ} (S : Fin m → Finset (Fin n)) (x : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun j =>
    ∃ hj : j.val + 1 < m,
      ((S j).filter (fun u => x ≤ u)).card < ((S ⟨j.val + 1, hj⟩).filter (fun u => x ≤ u)).card

/-- The largest `x` for which the noncrossing condition fails. The value is `x₀` if there is none.
-/
private def badGetC {n m : ℕ} (x₀ : Fin n) (S : Fin m → Finset (Fin n)) : Fin n :=
  if h : (badViolX S).Nonempty then (badViolX S).max' h else x₀

/-- The smallest `j` for which the noncrossing condition fails at `x = badGetC x₀ S`. The value is
`j₀` if there is none. -/
private def badGetJ {n m : ℕ} (x₀ : Fin n) (j₀ : Fin m) (S : Fin m → Finset (Fin n)) : Fin m :=
  if h : (badViolJ S (badGetC x₀ S)).Nonempty then (badViolJ S (badGetC x₀ S)).min' h else j₀

/-- The value of `badGetC` if the noncrossing condition fails for some `x`. -/
private lemma badGetC_eq {n m : ℕ} (x₀ : Fin n) (S : Fin m → Finset (Fin n))
    (h : (badViolX S).Nonempty) : badGetC x₀ S = (badViolX S).max' h :=
  dite_eq_left_of_eq_true (eq_true h)

/-- The value of `badGetJ` if the noncrossing condition fails for some `j` at `x = badGetC x₀ S`. -/
private lemma badGetJ_eq {n m : ℕ} (x₀ : Fin n) (j₀ : Fin m) (S : Fin m → Finset (Fin n))
    (h : (badViolJ S (badGetC x₀ S)).Nonempty) :
    badGetJ x₀ j₀ S = (badViolJ S (badGetC x₀ S)).min' h :=
  dite_eq_left_of_eq_true (eq_true h)

/-- The group of a pair `(σ, S)` in the cancellation. It consists of `σ`, the values
`c = badGetC x₀ S` and `j = badGetJ x₀ j₀ S`, and the sets `S`, where in the columns `j` and `j + 1`
only the elements `≥ c` are kept. -/
private def badMkKey {n m : ℕ} (x₀ : Fin n) (j₀ : Fin m)
    (p : Equiv.Perm (Fin m) × (Fin m → Finset (Fin n))) :
    Equiv.Perm (Fin m) × Fin n × Fin m × (Fin m → Finset (Fin n)) :=
  let c := badGetC x₀ p.2
  let j := badGetJ x₀ j₀ p.2
  (p.1, c, j, fun k =>
    if k = j ∨ k.val = j.val + 1 then (p.2 k).filter (fun u => c ≤ u) else p.2 k)

/-- **Description of the groups.** Let `(σ, c, j, T)` be the group of a pair that is not
noncrossing. Then `c` is in `T_{j+1}` and not in `T_j`, all elements of `T_j` are greater than `c`,
those of `T_{j+1}` are at least `c`, and `T_{j+1}` has one element more than `T_j`. A pair that is
not noncrossing belongs to this group if and only if it has the same `σ`, the same sets in the
columns other than `j` and `j + 1`, and the elements `≥ c` of its sets `S_j` and `S_{j+1}` are `T_j`
and `T_{j+1}`. -/
private theorem badPairs_key_spec {n : ℕ} (μ : YoungDiagram)
    (x₀ : Fin n) (j₀ : Fin (μ.rowLen 0)) :
    let m := μ.rowLen 0
    let badPairs := (detValidPairs μ n).filter (fun p => ¬ IsNonCrossing n m p.2)
    let mkKey := badMkKey x₀ j₀
    let keys := badPairs.image mkKey
    ∀ σ c j T, (σ, c, j, T) ∈ keys →
      ∃ hj : j.val + 1 < m,
        c ∈ T ⟨j.val + 1, hj⟩ ∧
        c ∉ T j ∧
        (T ⟨j.val + 1, hj⟩).card = (T j).card + 1 ∧
        (∀ u ∈ T j, c < u) ∧
        (∀ u ∈ T ⟨j.val + 1, hj⟩, c ≤ u) ∧
        (σ j).val ≤ μ.colLen (σ j).val + j.val ∧
        (σ ⟨j.val + 1, hj⟩).val ≤ μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) ∧
        (T j).card ≤ μ.colLen (σ j).val + j.val - (σ j).val ∧
        (T ⟨j.val + 1, hj⟩).card ≤ μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val ∧
        (∀ p ∈ badPairs, mkKey p = (σ, c, j, T) ↔
          p.1 = σ ∧
          (∀ k : Fin m, k ≠ j → k.val ≠ j.val + 1 → p.2 k = T k) ∧
          (p.2 j).filter (fun u => c ≤ u) = T j ∧
          (p.2 ⟨j.val + 1, hj⟩).filter (fun u => c ≤ u) = T ⟨j.val + 1, hj⟩) := by
  intro m badPairs mkKey keys
  have hmem_valid := mem_detValidPairs μ n
  let violX := @badViolX n m
  let violJ := @badViolJ n m
  let getC := @badGetC n m x₀
  let getJ := @badGetJ n m x₀ j₀
  have hkey_spec : ∀ σ c j T, (σ, c, j, T) ∈ keys →
      ∃ hj : j.val + 1 < m,
        c ∈ T ⟨j.val + 1, hj⟩ ∧
        c ∉ T j ∧
        (T ⟨j.val + 1, hj⟩).card = (T j).card + 1 ∧
        (∀ u ∈ T j, c < u) ∧
        (∀ u ∈ T ⟨j.val + 1, hj⟩, c ≤ u) ∧
        (σ j).val ≤ μ.colLen (σ j).val + j.val ∧
        (σ ⟨j.val + 1, hj⟩).val ≤ μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) ∧
        (T j).card ≤ μ.colLen (σ j).val + j.val - (σ j).val ∧
        (T ⟨j.val + 1, hj⟩).card ≤ μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val ∧
        (∀ p ∈ badPairs, mkKey p = (σ, c, j, T) ↔
          p.1 = σ ∧
          (∀ k : Fin m, k ≠ j → k.val ≠ j.val + 1 → p.2 k = T k) ∧
          (p.2 j).filter (fun u => c ≤ u) = T j ∧
          (p.2 ⟨j.val + 1, hj⟩).filter (fun u => c ≤ u) = T ⟨j.val + 1, hj⟩) := by
      intro σ c j T hκ
      obtain ⟨p, hp, hmk⟩ := Finset.mem_image.mp hκ
      have hp_val := (hmem_valid p).mp (Finset.mem_filter.mp hp).1
      have hp_nc : ¬ IsNonCrossing n m p.2 := (Finset.mem_filter.mp hp).2
      have hvx_ne : (violX p.2).Nonempty := by
        unfold IsNonCrossing at hp_nc; push Not at hp_nc
        obtain ⟨j', hj', x', hx'⟩ := hp_nc
        exact ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hx'⟩⟩
      have hc_eq : getC p.2 = (violX p.2).max' hvx_ne := badGetC_eq x₀ p.2 hvx_ne
      have hc_mem : getC p.2 ∈ violX p.2 := hc_eq ▸ Finset.max'_mem _ hvx_ne
      have hvj_ne : (violJ p.2 (getC p.2)).Nonempty := by
        obtain ⟨j', hj', hx'⟩ := (Finset.mem_filter.mp hc_mem).2
        exact ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', hx'⟩⟩
      have hj_eq : getJ p.2 = (violJ p.2 (getC p.2)).min' hvj_ne := badGetJ_eq x₀ j₀ p.2 hvj_ne
      have hj_mem : getJ p.2 ∈ violJ p.2 (getC p.2) := hj_eq ▸ Finset.min'_mem _ hvj_ne
      -- Unpack `mkKey p = (σ, c, j, T)`.
      dsimp only [mkKey, badMkKey] at hmk
      have hσp : p.1 = σ := congrArg Prod.fst hmk
      have hcp : getC p.2 = c := congrArg (fun x => x.2.1) hmk
      have hjp : getJ p.2 = j := congrArg (fun x => x.2.2.1) hmk
      have hTp : (fun k => if k = getJ p.2 ∨ k.val = (getJ p.2).val + 1 then
          (p.2 k).filter (fun u => getC p.2 ≤ u) else p.2 k) = T := congrArg (fun x => x.2.2.2) hmk
      subst hσp; subst hcp; subst hjp
      obtain ⟨hj, hlt_c⟩ := (Finset.mem_filter.mp hj_mem).2
      -- The condition holds at `c + 1` if `c + 1 < n`.
      have hle_succ : ((p.2 ⟨(getJ p.2).val + 1, hj⟩).filter (fun u => getC p.2 < u)).card ≤
          ((p.2 (getJ p.2)).filter (fun u => getC p.2 < u)).card := by
        by_cases hcn : (getC p.2).val + 1 < n
        · let c1 : Fin n := ⟨(getC p.2).val + 1, hcn⟩
          have hc1_not : c1 ∉ violX p.2 := fun hmem => by
            have hle := Finset.le_max' (violX p.2) c1 hmem
            rw [← hc_eq] at hle
            have : (getC p.2).val + 1 ≤ (getC p.2).val := hle
            omega
          simp only [violX, badViolX, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_lt] at hc1_not
          have h := hc1_not (getJ p.2) hj
          have hfilt : ∀ U : Finset (Fin n), U.filter (fun u => getC p.2 < u) = U.filter (fun u => c1 ≤ u) := fun U => by
            ext u; simp only [Finset.mem_filter]
            refine and_congr_right fun _ => ?_
            change (getC p.2).val < u.val ↔ (getC p.2).val + 1 ≤ u.val
            omega
          rw [hfilt, hfilt]; exact h
        · have hemp : ∀ U : Finset (Fin n), U.filter (fun u => getC p.2 < u) = ∅ := fun U => by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt, Fin.le_def]
            intro _; have := u.isLt; omega
          rw [hemp, hemp]
      -- `U.filter (c ≤ ·)` consists of `U.filter (c < ·)` and of `c` if `c ∈ U`.
      have hsplit_c : ∀ U : Finset (Fin n),
          (U.filter (fun u => getC p.2 ≤ u)).card =
            (U.filter (fun u => getC p.2 < u)).card + if getC p.2 ∈ U then 1 else 0 := by
        intro U
        have hdisj : Disjoint (U.filter (fun u => getC p.2 < u)) (U.filter (fun u => u = getC p.2)) := by
          rw [Finset.disjoint_filter]; intro u _ h1 h2; rw [h2] at h1; exact lt_irrefl _ h1
        have hun : U.filter (fun u => getC p.2 ≤ u) =
            U.filter (fun u => getC p.2 < u) ∪ U.filter (fun u => u = getC p.2) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hu, hle⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inr ⟨hu, rfl⟩
            · exact Or.inl ⟨hu, hlt⟩
          · rintro (⟨hu, hlt⟩ | ⟨hu, rfl⟩)
            · exact ⟨hu, le_of_lt hlt⟩
            · exact ⟨hu, le_rfl⟩
        rw [hun, Finset.card_union_of_disjoint hdisj]
        congr 1
        split_ifs with hmem
        · have : U.filter (fun u => u = getC p.2) = {getC p.2} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
          rw [this, Finset.card_singleton]
        · have : U.filter (fun u => u = getC p.2) = ∅ := by
            ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hu heq; exact hmem (heq ▸ hu)
          rw [this, Finset.card_empty]
      have hsc1 := hsplit_c (p.2 (getJ p.2))
      have hsc2 := hsplit_c (p.2 ⟨(getJ p.2).val + 1, hj⟩)
      have hc_in : getC p.2 ∈ p.2 ⟨(getJ p.2).val + 1, hj⟩ := by
        by_contra hnot; split_ifs at hsc1 hsc2; all_goals omega
      have hc_notin : getC p.2 ∉ p.2 (getJ p.2) := by
        by_contra hin; split_ifs at hsc1 hsc2; all_goals omega
      have hcard_eq : ((p.2 ⟨(getJ p.2).val + 1, hj⟩).filter (fun u => getC p.2 ≤ u)).card =
          ((p.2 (getJ p.2)).filter (fun u => getC p.2 ≤ u)).card + 1 := by
        split_ifs at hsc1 hsc2; all_goals omega
      have hTj : T (getJ p.2) = (p.2 (getJ p.2)).filter (fun u => getC p.2 ≤ u) := by
        rw [← hTp]; simp
      have hTj1 : T ⟨(getJ p.2).val + 1, hj⟩ =
          (p.2 ⟨(getJ p.2).val + 1, hj⟩).filter (fun u => getC p.2 ≤ u) := by
        rw [← hTp]; simp
      have hTother : ∀ k : Fin m, k ≠ getJ p.2 → k.val ≠ (getJ p.2).val + 1 → T k = p.2 k := by
        intro k hk1 hk2; rw [← hTp]; simp [hk1, hk2]
      have hv_j := hp_val (getJ p.2)
      have hv_j1 := hp_val ⟨(getJ p.2).val + 1, hj⟩
      simp only [detFset] at hv_j hv_j1
      have hg_j : (p.1 (getJ p.2)).val ≤ μ.colLen (p.1 (getJ p.2)).val + (getJ p.2).val := by
        by_contra hn; rw [ite_eq_right_iff.mpr (fun h => (hn h).elim)] at hv_j; simp at hv_j
      have hg_j1 : (p.1 ⟨(getJ p.2).val + 1, hj⟩).val ≤
          μ.colLen (p.1 ⟨(getJ p.2).val + 1, hj⟩).val + ((getJ p.2).val + 1) := by
        by_contra hn; rw [ite_eq_right_iff.mpr (fun h => (hn h).elim)] at hv_j1; simp at hv_j1
      rw [ite_eq_left_iff.mpr (fun h => (h hg_j).elim), Finset.mem_powersetCard] at hv_j
      rw [ite_eq_left_iff.mpr (fun h => (h hg_j1).elim), Finset.mem_powersetCard] at hv_j1
      refine ⟨hj, ?_, ?_, ?_, ?_, ?_, hg_j, hg_j1, ?_, ?_, ?_⟩
      · rw [hTj1]; exact Finset.mem_filter.mpr ⟨hc_in, le_rfl⟩
      · rw [hTj]; exact fun h => hc_notin (Finset.mem_filter.mp h).1
      · rw [hTj, hTj1]; exact hcard_eq
      · intro u hu; rw [hTj] at hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
        exact lt_of_le_of_ne hu2 (fun heq => hc_notin (heq ▸ hu1))
      · intro u hu; rw [hTj1] at hu; exact (Finset.mem_filter.mp hu).2
      · rw [hTj, ← hv_j.2]; exact Finset.card_filter_le _ _
      · rw [hTj1, ← hv_j1.2]; exact Finset.card_filter_le _ _
      · -- The group is determined by `σ`, `D₀`, `D₁` and the other columns.
        intro q hq
        constructor
        · intro hqmk
          dsimp only [mkKey, badMkKey] at hqmk
          have h1 : q.1 = p.1 := congrArg (fun x => x.1) hqmk
          have h2 : getC q.2 = getC p.2 := congrArg (fun x => x.2.1) hqmk
          have h3 : getJ q.2 = getJ p.2 := congrArg (fun x => x.2.2.1) hqmk
          have h4 : (fun k => if k = getJ q.2 ∨ k.val = (getJ q.2).val + 1 then
              (q.2 k).filter (fun u => getC q.2 ≤ u) else q.2 k) = T := congrArg (fun x => x.2.2.2) hqmk
          refine ⟨h1, fun k hk1 hk2 => ?_, ?_, ?_⟩
          · have hk := congrFun h4 k
            rw [h2, h3] at hk
            simpa [hk1, hk2] using hk
          · have hk := congrFun h4 (getJ p.2)
            rw [h2, h3] at hk
            simpa using hk
          · have hk := congrFun h4 ⟨(getJ p.2).val + 1, hj⟩
            rw [h2, h3] at hk
            simpa using hk
        · rintro ⟨hq1, hq_other, hq_j, hq_j1⟩
          -- For every `x ≥ getC p.2` and every `k`,
          -- `(q.2 k).filter (x ≤ ·) = (p.2 k).filter (x ≤ ·)`.
          have hsame_ge : ∀ x : Fin n, getC p.2 ≤ x → ∀ k : Fin m,
              (q.2 k).filter (fun u => x ≤ u) = (p.2 k).filter (fun u => x ≤ u) := by
            intro x hx k
            by_cases hkj : k = getJ p.2
            · subst hkj
              have hfilt : ∀ U : Finset (Fin n),
                  U.filter (fun u => x ≤ u) = (U.filter (fun u => getC p.2 ≤ u)).filter (fun u => x ≤ u) := fun U => by
                ext u; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, le_trans hx b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
              rw [hfilt (q.2 _), hfilt (p.2 _), hq_j, hTj]
            · by_cases hkj1 : k.val = (getJ p.2).val + 1
              · have hkeq : k = ⟨(getJ p.2).val + 1, hj⟩ := Fin.ext hkj1
                subst hkeq
                have hfilt : ∀ U : Finset (Fin n),
                    U.filter (fun u => x ≤ u) = (U.filter (fun u => getC p.2 ≤ u)).filter (fun u => x ≤ u) := fun U => by
                  ext u; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, le_trans hx b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
                rw [hfilt (q.2 _), hfilt (p.2 _), hq_j1, hTj1]
              · rw [hq_other k hkj hkj1, hTother k hkj hkj1]
          -- Hence `getC q.2 = getC p.2` and `getJ q.2 = getJ p.2`.
          have hq_vx_ne : (violX q.2).Nonempty := by
            have hncq := (Finset.mem_filter.mp hq).2
            unfold IsNonCrossing at hncq; push Not at hncq
            obtain ⟨j', hj', x', hx'⟩ := hncq
            exact ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hx'⟩⟩
          have hq_c : getC q.2 = getC p.2 := by
            have hgetq : getC q.2 = (violX q.2).max' hq_vx_ne := badGetC_eq x₀ q.2 hq_vx_ne
            rw [hgetq]
            apply le_antisymm
            · rw [Finset.max'_le_iff]
              intro x hx
              by_contra hgt; push Not at hgt
              obtain ⟨j', hj', hlt'⟩ := (Finset.mem_filter.mp hx).2
              rw [hsame_ge x (le_of_lt hgt), hsame_ge x (le_of_lt hgt)] at hlt'
              have hx_p : x ∈ violX p.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hlt'⟩
              have := Finset.le_max' (violX p.2) x hx_p
              rw [← hc_eq] at this
              exact not_le_of_gt hgt this
            · refine Finset.le_max' (violX q.2) (getC p.2) ?_
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, getJ p.2, hj, ?_⟩
              rw [hsame_ge (getC p.2) le_rfl, hsame_ge (getC p.2) le_rfl]
              exact hlt_c
          have hq_vj_eq : violJ q.2 (getC q.2) = violJ p.2 (getC p.2) := by
            ext k; simp only [violJ, badViolJ, Finset.mem_filter, Finset.mem_univ, true_and, hq_c]
            constructor
            · rintro ⟨hk, hlt'⟩; refine ⟨hk, ?_⟩; rw [hsame_ge (getC p.2) le_rfl, hsame_ge (getC p.2) le_rfl] at hlt'; exact hlt'
            · rintro ⟨hk, hlt'⟩; refine ⟨hk, ?_⟩; rw [hsame_ge (getC p.2) le_rfl, hsame_ge (getC p.2) le_rfl]; exact hlt'
          have hq_j_eq : getJ q.2 = getJ p.2 := by
            have hne' : (violJ q.2 (getC q.2)).Nonempty := hq_vj_eq ▸ hvj_ne
            have hgetqj : getJ q.2 = (violJ q.2 (getC q.2)).min' hne' := badGetJ_eq x₀ j₀ q.2 hne'
            rw [hgetqj, hj_eq]
            simp only [hq_vj_eq]
          dsimp only [mkKey, badMkKey]
          refine Prod.ext hq1 (Prod.ext hq_c (Prod.ext hq_j_eq ?_))
          funext k
          change (if k = getJ q.2 ∨ k.val = (getJ q.2).val + 1 then (q.2 k).filter (fun u => getC q.2 ≤ u) else q.2 k) = T k
          rw [hq_c, hq_j_eq]
          split_ifs with hk
          · rcases hk with rfl | hk1
            · exact hq_j
            · have hkeq : k = ⟨(getJ p.2).val + 1, hj⟩ := Fin.ext hk1
              rw [hkeq]; exact hq_j1
          · push Not at hk; exact hq_other k hk.1 hk.2
  exact hkey_spec

/-- **Sum over a group.** The elements `< c` of `S_j` and `S_{j+1}` are arbitrary sets with `p` and
`q` elements. By `colWeight_split` and `colWeight_comm_of_gap` the sum over the group is the sign of
`σ` times a composition that contains the product of `colOpBound` for `q` and `colOpBound` for `p`,
both for the rows `< c` and with the same parameters. The other factors do not depend on `σ`. -/
private theorem badPairs_fiber (b : ℤ → ParamF) {n : ℕ} (μ ν lam : YoungDiagram)
    (x₀ : Fin n) (j₀ : Fin (μ.rowLen 0)) :
    let m := μ.rowLen 0
    let colW (j : Fin m) (S : Finset (Fin n)) := colWeight genA (fun k => b (k - (j.val : ℤ))) n S
    let badPairs := (detValidPairs μ n).filter (fun p => ¬ IsNonCrossing n m p.2)
    let mkKey := badMkKey x₀ j₀
    let keys := badPairs.image mkKey
    ∀ σ c j T (hκ : (σ, c, j, T) ∈ keys),
      let hj := (badPairs_key_spec μ x₀ j₀ σ c j T hκ).choose
      let D₀ := T j
      let D₁ := T ⟨j.val + 1, hj⟩
      let p := μ.colLen (σ j).val + j.val - (σ j).val - D₀.card
      let q := μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - D₁.card
      let btilde : ℤ → ParamF := fun k => b (k + (D₀.card : ℤ) - (j.val : ℤ))
      let pref := opListComp ((List.ofFn fun k => colW k (T k)).take j.val)
      let suff := opListComp ((List.ofFn fun k => colW k (T k)).drop (j.val + 2))
      (∑ r ∈ badPairs.filter (fun r => mkKey r = (σ, c, j, T)),
        ((Equiv.Perm.sign r.1 : ℤ) : ParamF) *
          opListComp (List.ofFn fun k => colW k (r.2 k)) ν lam) =
        ((Equiv.Perm.sign σ : ℤ) : ParamF) *
          opComp suff (opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
            (opComp (colOpBound genA btilde n q c.val) (colOpBound genA btilde n p c.val))) pref) ν lam := by
  intro m colW badPairs mkKey keys
  have hmem_valid := mem_detValidPairs μ n
  have hkey_spec := badPairs_key_spec μ x₀ j₀
  have hfiber : ∀ σ c j T (hκ : (σ, c, j, T) ∈ keys),
      let hj := (hkey_spec σ c j T hκ).choose
      let D₀ := T j
      let D₁ := T ⟨j.val + 1, hj⟩
      let p := μ.colLen (σ j).val + j.val - (σ j).val - D₀.card
      let q := μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - D₁.card
      let btilde : ℤ → ParamF := fun k => b (k + (D₀.card : ℤ) - (j.val : ℤ))
      let pref := opListComp ((List.ofFn fun k => colW k (T k)).take j.val)
      let suff := opListComp ((List.ofFn fun k => colW k (T k)).drop (j.val + 2))
      (∑ r ∈ badPairs.filter (fun r => mkKey r = (σ, c, j, T)),
        ((Equiv.Perm.sign r.1 : ℤ) : ParamF) *
          opListComp (List.ofFn fun k => colW k (r.2 k)) ν lam) =
        ((Equiv.Perm.sign σ : ℤ) : ParamF) *
          opComp suff (opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
            (opComp (colOpBound genA btilde n q c.val) (colOpBound genA btilde n p c.val))) pref) ν lam := by
      intro σ c j T hκ
      have hsp := (hkey_spec σ c j T hκ).choose_spec
      set hj := (hkey_spec σ c j T hκ).choose
      obtain ⟨hc_in, hc_notin, hD_card, hD0_gt, hD1_ge, hg_j, hg_j1, hD0_le, hD1_le, hfib_iff⟩ := hsp
      set D₀ := T j
      set D₁ := T ⟨j.val + 1, hj⟩
      set p := μ.colLen (σ j).val + j.val - (σ j).val - D₀.card
      set q := μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - D₁.card
      set btilde : ℤ → ParamF := fun k => b (k + (D₀.card : ℤ) - (j.val : ℤ))
      set pref := opListComp ((List.ofFn fun k => colW k (T k)).take j.val)
      set suff := opListComp ((List.ofFn fun k => colW k (T k)).drop (j.val + 2))
      -- The group is in bijection with the pairs of a `p`-subset and a `q`-subset of `{u | u < c}`.
      let lowC : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u.val < c.val)
      let tailPairs := (Finset.powersetCard p lowC) ×ˢ (Finset.powersetCard q lowC)
      let mkPair (A : Finset (Fin n) × Finset (Fin n)) :
          Equiv.Perm (Fin m) × (Fin m → Finset (Fin n)) :=
        (σ, fun k =>
          if k = j then D₀ ∪ A.1
          else if k.val = j.val + 1 then D₁ ∪ A.2
          else T k)
      have hfib_bij :
          (∑ r ∈ badPairs.filter (fun r => mkKey r = (σ, c, j, T)),
            ((Equiv.Perm.sign r.1 : ℤ) : ParamF) *
              opListComp (List.ofFn fun k => colW k (r.2 k)) ν lam) =
          ∑ A ∈ tailPairs,
            ((Equiv.Perm.sign σ : ℤ) : ParamF) *
              opComp suff (opComp (opComp (colW ⟨j.val + 1, hj⟩ (D₁ ∪ A.2)) (colW j (D₀ ∪ A.1))) pref) ν lam := by
        symm
        refine Finset.sum_bij (fun A _ => mkPair A) ?_ ?_ ?_ ?_
        · intro ⟨A₀, A₁⟩ hA
          obtain ⟨hA0, hA1⟩ := Finset.mem_product.mp hA
          obtain ⟨hA0_sub, hA0_card⟩ := Finset.mem_powersetCard.mp hA0
          obtain ⟨hA1_sub, hA1_card⟩ := Finset.mem_powersetCard.mp hA1
          -- The conditions for `k ∉ {j, j + 1}` follow from those for an element `r₀` of the group.
          obtain ⟨r₀, hr₀, hr₀_mk⟩ := Finset.mem_image.mp hκ
          have hr₀_val := (hmem_valid r₀).mp (Finset.mem_filter.mp hr₀).1
          have hr₀_fib := (hfib_iff r₀ hr₀).mp hr₀_mk
          have hdisj0 : Disjoint D₀ A₀ := Finset.disjoint_left.mpr fun u hu0 huA => by
            have h1 := hD0_gt u hu0
            have h2 := (Finset.mem_filter.mp (hA0_sub huA)).2
            have : c.val < u.val := h1; omega
          have hdisj1 : Disjoint D₁ A₁ := Finset.disjoint_left.mpr fun u hu1 huA => by
            have h1 := hD1_ge u hu1
            have h2 := (Finset.mem_filter.mp (hA1_sub huA)).2
            have : c.val ≤ u.val := h1; omega
          have hfilt0 : (D₀ ∪ A₀).filter (fun u => c ≤ u) = D₀ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨h | h, hcu⟩
              · exact h
              · exfalso; have := (Finset.mem_filter.mp (hA0_sub h)).2; have : c.val ≤ u.val := hcu; omega
            · intro h; exact ⟨Or.inl h, le_of_lt (hD0_gt u h)⟩
          have hfilt1 : (D₁ ∪ A₁).filter (fun u => c ≤ u) = D₁ := by
            ext u; simp only [Finset.mem_filter, Finset.mem_union]
            constructor
            · rintro ⟨h | h, hcu⟩
              · exact h
              · exfalso; have := (Finset.mem_filter.mp (hA1_sub h)).2; have : c.val ≤ u.val := hcu; omega
            · intro h; exact ⟨Or.inl h, hD1_ge u h⟩
          have hmk_bad : mkPair (A₀, A₁) ∈ badPairs := by
            rw [Finset.mem_filter, hmem_valid]
            refine ⟨fun k => ?_, ?_⟩
            · dsimp only [mkPair]
              split_ifs with hkj hkj1
              · subst hkj
                simp only [detFset, hg_j, ↓reduceIte, Finset.mem_powersetCard, Finset.subset_univ, true_and]
                rw [Finset.card_union_of_disjoint hdisj0, hA0_card]; omega
              · have hkeq : k = ⟨j.val + 1, hj⟩ := Fin.ext hkj1
                subst hkeq
                simp only [detFset, hg_j1, ↓reduceIte, Finset.mem_powersetCard, Finset.subset_univ, true_and]
                rw [Finset.card_union_of_disjoint hdisj1, hA1_card]; omega
              · have hk := hr₀_val k
                rw [hr₀_fib.1, hr₀_fib.2.1 k hkj hkj1] at hk
                exact hk
            · intro hnc
              have h := hnc j hj c
              dsimp only [mkPair] at h
              have hjne : (⟨j.val + 1, hj⟩ : Fin m) ≠ j := fun heq => by
                have := congrArg Fin.val heq; dsimp at this; omega
              simp only [hjne, ↓reduceIte, hfilt0, hfilt1] at h
              omega
          refine Finset.mem_filter.mpr ⟨hmk_bad, (hfib_iff _ hmk_bad).mpr ⟨rfl, fun k hk1 hk2 => ?_, ?_, ?_⟩⟩
          · dsimp only [mkPair]; simp [hk1, hk2]
          · dsimp only [mkPair]; simp [hfilt0]
          · dsimp only [mkPair]
            have hjne : (⟨j.val + 1, hj⟩ : Fin m) ≠ j := fun heq => by
              have := congrArg Fin.val heq; dsimp at this; omega
            simp [hjne, hfilt1]
        · intro ⟨A₀, A₁⟩ hA ⟨B₀, B₁⟩ hB heq
          have hS := congrArg Prod.snd heq
          have hA0_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).1).1
          have hA1_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).2).1
          have hB0_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hB).1).1
          have hB1_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hB).2).1
          have hjne : (⟨j.val + 1, hj⟩ : Fin m) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have h0 : D₀ ∪ A₀ = D₀ ∪ B₀ := by simpa [mkPair] using congrFun hS j
          have h1 : D₁ ∪ A₁ = D₁ ∪ B₁ := by simpa [mkPair, hjne] using congrFun hS ⟨j.val + 1, hj⟩
          apply Prod.ext
          · ext u; constructor <;> intro hu
            · have hmem : u ∈ D₀ ∪ B₀ := h0 ▸ Finset.mem_union_right D₀ hu
              rcases Finset.mem_union.mp hmem with hD | hB'
              · exfalso; have := hD0_gt u hD; have := (Finset.mem_filter.mp (hA0_sub hu)).2; have : c.val < u.val := ‹_›; omega
              · exact hB'
            · have hmem : u ∈ D₀ ∪ A₀ := h0.symm ▸ Finset.mem_union_right D₀ hu
              rcases Finset.mem_union.mp hmem with hD | hA'
              · exfalso; have := hD0_gt u hD; have := (Finset.mem_filter.mp (hB0_sub hu)).2; have : c.val < u.val := ‹_›; omega
              · exact hA'
          · ext u; constructor <;> intro hu
            · have hmem : u ∈ D₁ ∪ B₁ := h1 ▸ Finset.mem_union_right D₁ hu
              rcases Finset.mem_union.mp hmem with hD | hB'
              · exfalso; have := hD1_ge u hD; have := (Finset.mem_filter.mp (hA1_sub hu)).2; have : c.val ≤ u.val := ‹_›; omega
              · exact hB'
            · have hmem : u ∈ D₁ ∪ A₁ := h1.symm ▸ Finset.mem_union_right D₁ hu
              rcases Finset.mem_union.mp hmem with hD | hA'
              · exfalso; have := hD1_ge u hD; have := (Finset.mem_filter.mp (hB1_sub hu)).2; have : c.val ≤ u.val := ‹_›; omega
              · exact hA'
        · intro r hr
          obtain ⟨hr_bad, hr_mk⟩ := Finset.mem_filter.mp hr
          obtain ⟨hr1, hr_other, hr_j, hr_j1⟩ := (hfib_iff r hr_bad).mp hr_mk
          have hr_val := (hmem_valid r).mp (Finset.mem_filter.mp hr_bad).1
          let A₀ := (r.2 j).filter (fun u => u < c)
          let A₁ := (r.2 ⟨j.val + 1, hj⟩).filter (fun u => u < c)
          have hpart : ∀ U : Finset (Fin n), U.filter (fun u => c ≤ u) ∪ U.filter (fun u => u < c) = U := fun U => by
            ext u; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => by rcases h with ⟨a, _⟩ | ⟨a, _⟩ <;> exact a,
              fun hu => by by_cases h : c ≤ u; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, lt_of_not_ge h⟩⟩
          have hdisj : ∀ U : Finset (Fin n), Disjoint (U.filter (fun u => c ≤ u)) (U.filter (fun u => u < c)) := fun U =>
            Finset.disjoint_filter.mpr fun u _ h1 h2 => not_lt_of_ge h1 h2
          have hcard0 : A₀.card = p := by
            have hv := hr_val j; rw [hr1] at hv
            simp only [detFset, hg_j, ↓reduceIte, Finset.mem_powersetCard] at hv
            have hsum := Finset.card_union_of_disjoint (hdisj (r.2 j))
            rw [hpart, hv.2, hr_j] at hsum
            change μ.colLen (σ j).val + j.val - (σ j).val = D₀.card + A₀.card at hsum
            change A₀.card = μ.colLen (σ j).val + j.val - (σ j).val - D₀.card
            omega
          have hcard1 : A₁.card = q := by
            have hv := hr_val ⟨j.val + 1, hj⟩; rw [hr1] at hv
            simp only [detFset, hg_j1, ↓reduceIte, Finset.mem_powersetCard] at hv
            have hsum := Finset.card_union_of_disjoint (hdisj (r.2 ⟨j.val + 1, hj⟩))
            rw [hpart, hv.2, hr_j1] at hsum
            change μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val = D₁.card + A₁.card at hsum
            change A₁.card = μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - D₁.card
            omega
          refine ⟨(A₀, A₁), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, hcard0⟩,
            Finset.mem_powersetCard.mpr ⟨fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, hcard1⟩⟩, ?_⟩
          refine Prod.ext hr1.symm ?_
          funext k
          dsimp only [mkPair]
          split_ifs with hk1 hk2
          · rw [hk1, ← hr_j]; exact hpart (r.2 j)
          · have hkeq : k = ⟨j.val + 1, hj⟩ := Fin.ext hk2
            rw [hkeq, ← hr_j1]; exact hpart (r.2 ⟨j.val + 1, hj⟩)
          · exact (hr_other k hk1 hk2).symm
        · intro ⟨A₀, A₁⟩ _
          congr 1
          rw [opListComp_split_adj (fun k => colW k ((mkPair (A₀, A₁)).2 k))
            (fun k => isUpperTri_colWeight _ _ _ _) j hj]
          have htake : (List.ofFn fun k => colW k ((mkPair (A₀, A₁)).2 k)).take j.val =
              (List.ofFn fun k => colW k (T k)).take j.val := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              simp only [List.getElem_take, List.getElem_ofFn, mkPair]
              have hi : i < j.val := by simp only [List.length_take, List.length_ofFn] at h1; omega
              have hne1 : (⟨i, by omega⟩ : Fin m) ≠ j := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : i ≠ j.val + 1 := by omega
              simp [hne1, hne2]
          have hdrop : (List.ofFn fun k => colW k ((mkPair (A₀, A₁)).2 k)).drop (j.val + 2) =
              (List.ofFn fun k => colW k (T k)).drop (j.val + 2) := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              have hi : j.val + 2 + i < m := by simp only [List.length_drop, List.length_ofFn] at h1; omega
              simp only [List.getElem_drop, List.getElem_ofFn, mkPair]
              have hne1 : (⟨j.val + 2 + i, hi⟩ : Fin m) ≠ j := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne2 : j.val + 2 + i ≠ j.val + 1 := by omega
              simp [hne1, hne2]
          have hjne : (⟨j.val + 1, hj⟩ : Fin m) ≠ j := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [htake, hdrop]
          dsimp only [mkPair]
          simp [hjne, pref, suff]
      rw [hfib_bij, ← Finset.mul_sum]
      congr 1
      -- Rewrite each middle pair `(D₁ ∪ A₁, D₀ ∪ A₀)` by `colWeight_split` and
      -- `colWeight_comm_of_gap`.
      have hmid : ∀ A ∈ tailPairs,
          opComp (colW ⟨j.val + 1, hj⟩ (D₁ ∪ A.2)) (colW j (D₀ ∪ A.1)) =
            opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
              (opComp (colWeight genA btilde n A.2) (colWeight genA btilde n A.1)) := by
        intro ⟨A₀, A₁⟩ hA
        have hA0_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).1).1
        have hA1_sub := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hA).2).1
        have hlt0 : ∀ d ∈ D₀, ∀ u ∈ A₀, u < d := fun d hd u hu =>
          lt_trans (Finset.mem_filter.mp (hA0_sub hu)).2 (hD0_gt d hd)
        have hlt1 : ∀ d ∈ D₁, ∀ u ∈ A₁, u < d := fun d hd u hu =>
          lt_of_lt_of_le (Finset.mem_filter.mp (hA1_sub hu)).2 (hD1_ge d hd)
        have hgap : ∀ u ∈ A₁, ∀ d ∈ D₀, u.val + 2 ≤ d.val := fun u hu d hd => by
          have h1 : u.val < c.val := (Finset.mem_filter.mp (hA1_sub hu)).2
          have h2 : c.val < d.val := hD0_gt d hd
          omega
        have hs0 := colWeight_split genA n D₀.card D₀ A₀ rfl hlt0 (fun k => b (k - (j.val : ℤ)))
        have hs1 := colWeight_split genA n D₁.card D₁ A₁ rfl hlt1 (fun k => b (k - ((j.val + 1 : ℕ) : ℤ)))
        have hb0 : (fun k => b (k + (D₀.card : ℤ) - (j.val : ℤ))) = btilde := rfl
        have hb1 : (fun k => b (k + (D₁.card : ℤ) - ((j.val + 1 : ℕ) : ℤ))) = btilde := by
          funext k; dsimp only [btilde]; congr 1; rw [hD_card]; push_cast; ring
        rw [hb0] at hs0; rw [hb1] at hs1
        have hcomm := colWeight_comm_of_gap genA n D₀.card D₀ rfl A₁.card A₁ rfl hgap btilde (fun k => b (k - (j.val : ℤ)))
        have hA_assoc : ∀ A B C : YoungDiagram → YoungDiagram → ParamF,
            opComp (opComp A B) C = opComp A (opComp B C) :=
          fun A B C => funext fun x => funext fun y => opComp_assoc A B C x y
        dsimp only [colW]
        rw [hs1, hs0, hA_assoc, ← hA_assoc (colWeight genA btilde n A₁),
          hcomm.symm, hA_assoc (colWeight genA _ n D₀), ← hA_assoc]
      rw [Finset.sum_congr rfl (fun A hA => by rw [hmid A hA])]
      -- Move the sums inside `opComp`.
      have hsum_mid : (fun x y => ∑ A ∈ tailPairs,
          opComp (colWeight genA btilde n A.2) (colWeight genA btilde n A.1) x y) =
          opComp (colOpBound genA btilde n q c.val) (colOpBound genA btilde n p c.val) := by
        funext x y
        dsimp only [tailPairs]
        rw [Finset.sum_product]
        unfold colOpBound
        rw [opComp_sum_right]
        refine Finset.sum_congr rfl fun A₀ _ => ?_
        rw [opComp_sum_left]
      calc ∑ A ∈ tailPairs, opComp suff (opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
            (opComp (colWeight genA btilde n A.2) (colWeight genA btilde n A.1))) pref) ν lam
          = opComp suff (fun x y => ∑ A ∈ tailPairs, opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
            (opComp (colWeight genA btilde n A.2) (colWeight genA btilde n A.1))) pref x y) ν lam :=
            (opComp_sum_right _ _ _ _ _).symm
        _ = opComp suff (opComp (fun x y => ∑ A ∈ tailPairs, opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
            (opComp (colWeight genA btilde n A.2) (colWeight genA btilde n A.1)) x y) pref) ν lam := by
            congr 1; funext x y; exact (opComp_sum_left _ _ _ _ _).symm
        _ = opComp suff (opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ D₁) (colW j D₀))
            (fun x y => ∑ A ∈ tailPairs, opComp (colWeight genA btilde n A.2) (colWeight genA btilde n A.1) x y)) pref) ν lam := by
            congr 1; congr 1; funext x y; exact (opComp_sum_right _ _ _ _ _).symm
        _ = _ := by rw [hsum_mid]
  exact hfiber

/-- **Cancellation of the remaining pairs.** Replacing `σ` by `σ (j j+1)` exchanges the numbers `p`
and `q` of `badPairs_fiber` and changes the sign. The two operators `colOpBound` commute by
`colOpBound_comm`, so the groups for `σ` and `σ (j j+1)` cancel. -/
private theorem detColOp_badPairs_eq_zero (b : ℤ → ParamF) {n : ℕ} (μ : YoungDiagram)
    {ν lam : YoungDiagram} (hν : ν.length ≤ n) (hlam : lam.length ≤ n) :
    (∑ p ∈ (detValidPairs μ n).filter (fun p => ¬ IsNonCrossing n (μ.rowLen 0) p.2),
      ((Equiv.Perm.sign p.1 : ℤ) : ParamF) *
        opListComp (List.ofFn fun j => colWeight genA (fun k => b (k - (j.val : ℤ))) n (p.2 j)) ν lam) = 0 := by
  let m := μ.rowLen 0
  let colW (j : Fin m) (S : Finset (Fin n)) : YoungDiagram → YoungDiagram → ParamF :=
    colWeight genA (fun k => b (k - (j.val : ℤ))) n S
  let badPairs := (detValidPairs μ n).filter (fun p => ¬ IsNonCrossing n m p.2)
  have hmem_valid := mem_detValidPairs μ n
  change (∑ p ∈ badPairs,
      ((Equiv.Perm.sign p.1 : ℤ) : ParamF) *
        opListComp (List.ofFn fun j => colW j (p.2 j)) ν lam) = 0
  by_cases hbad_empty : badPairs = ∅
  · rw [hbad_empty, Finset.sum_empty]
  have hbad_ne : badPairs.Nonempty := Finset.nonempty_iff_ne_empty.mpr hbad_empty
  obtain ⟨p₀, hp₀⟩ := hbad_ne
  have hnc0 : ¬ IsNonCrossing n m p₀.2 := (Finset.mem_filter.mp hp₀).2
  unfold IsNonCrossing at hnc0; push Not at hnc0
  obtain ⟨j₀, hj₀, x₀, _⟩ := hnc0
  let violX := @badViolX n m
  let violJ := @badViolJ n m
  let getC := @badGetC n m x₀
  let getJ := @badGetJ n m x₀ j₀
  let mkKey := @badMkKey n m x₀ j₀
  let keys := badPairs.image mkKey
  rw [← Finset.sum_fiberwise_of_maps_to (g := mkKey) (t := keys) (fun p hp => Finset.mem_image_of_mem mkKey hp)]
  have hkey_spec := badPairs_key_spec μ x₀ j₀
  have hfiber := badPairs_fiber b μ ν lam x₀ j₀
  let invKey (κ : Equiv.Perm (Fin m) × Fin n × Fin m × (Fin m → Finset (Fin n))) :
      Equiv.Perm (Fin m) × Fin n × Fin m × (Fin m → Finset (Fin n)) :=
    if hj : κ.2.2.1.val + 1 < m then
      (κ.1 * Equiv.swap κ.2.2.1 ⟨κ.2.2.1.val + 1, hj⟩, κ.2.1, κ.2.2.1, κ.2.2.2)
    else κ
  have hbad : (∑ x ∈ keys, ∑ r ∈ badPairs with mkKey r = x,
      ((Equiv.Perm.sign r.1 : ℤ) : ParamF) *
        opListComp (List.ofFn fun j => colW j (r.2 j)) ν lam) = 0 := by
    have hinv_mem : ∀ σ c j T, (σ, c, j, T) ∈ keys → invKey (σ, c, j, T) ∈ keys := by
      intro σ c j T hκ
      have hsp := (hkey_spec σ c j T hκ).choose_spec
      set hj := (hkey_spec σ c j T hκ).choose
      have hinv_eq : invKey (σ, c, j, T) = (σ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) :=
        dite_eq_left_of_eq_true (eq_true (hj : j.val + 1 < m))
      rw [hinv_eq]
      obtain ⟨hc_in, hc_notin, hD_card, hD0_gt, hD1_ge, hg_j, hg_j1, hD0_le, hD1_le, hfib_iff⟩ := hsp
      obtain ⟨r₀, hr₀, hr₀_mk⟩ := Finset.mem_image.mp hκ
      have hr₀_val := (hmem_valid r₀).mp (Finset.mem_filter.mp hr₀).1
      have hr₀_fib := (hfib_iff r₀ hr₀).mp hr₀_mk
      let A₀ := (r₀.2 j).filter (fun u => u < c)
      let A₁ := (r₀.2 ⟨j.val + 1, hj⟩).filter (fun u => u < c)
      let r₁ : Equiv.Perm (Fin m) × (Fin m → Finset (Fin n)) :=
        (σ * Equiv.swap j ⟨j.val + 1, hj⟩, fun k =>
          if k = j then T j ∪ A₁
          else if k.val = j.val + 1 then T ⟨j.val + 1, hj⟩ ∪ A₀
          else T k)
      have hpart : ∀ U : Finset (Fin n), U.filter (fun u => c ≤ u) ∪ U.filter (fun u => u < c) = U := fun U => by
        ext u; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ⟨a, _⟩ | ⟨a, _⟩ <;> exact a,
          fun hu => by by_cases h : c ≤ u; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, lt_of_not_ge h⟩⟩
      have hdisj : ∀ U : Finset (Fin n), Disjoint (U.filter (fun u => c ≤ u)) (U.filter (fun u => u < c)) := fun U =>
        Finset.disjoint_filter.mpr fun u _ h1 h2 => not_lt_of_ge h1 h2
      have hdisj01 : Disjoint (T j) A₁ := Finset.disjoint_left.mpr fun u hu0 huA =>
        not_lt_of_ge (le_of_lt (hD0_gt u hu0)) (Finset.mem_filter.mp huA).2
      have hdisj10 : Disjoint (T ⟨j.val + 1, hj⟩) A₀ := Finset.disjoint_left.mpr fun u hu1 huA =>
        not_lt_of_ge (hD1_ge u hu1) (Finset.mem_filter.mp huA).2
      have hfilt01 : (T j ∪ A₁).filter (fun u => c ≤ u) = T j := by
        ext u; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hcu⟩; exact h; exact (not_lt_of_ge hcu (Finset.mem_filter.mp h).2).elim
        · intro h; exact ⟨Or.inl h, le_of_lt (hD0_gt u h)⟩
      have hfilt10 : (T ⟨j.val + 1, hj⟩ ∪ A₀).filter (fun u => c ≤ u) = T ⟨j.val + 1, hj⟩ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hcu⟩; exact h; exact (not_lt_of_ge hcu (Finset.mem_filter.mp h).2).elim
        · intro h; exact ⟨Or.inl h, hD1_ge u h⟩
      have hjne : (⟨j.val + 1, hj⟩ : Fin m) ≠ j := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hr₁_bad : r₁ ∈ badPairs := by
        rw [Finset.mem_filter, hmem_valid]
        refine ⟨fun k => ?_, ?_⟩
        · dsimp only [r₁]
          by_cases hkj : k = j
          · rw [hkj, ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
            have hswap : (σ * Equiv.swap j ⟨j.val + 1, hj⟩) j = σ ⟨j.val + 1, hj⟩ := by simp
            have hD1_pos : 1 ≤ (T ⟨j.val + 1, hj⟩).card := Finset.card_pos.mpr ⟨c, hc_in⟩
            have hg' : (σ ⟨j.val + 1, hj⟩).val ≤ μ.colLen (σ ⟨j.val + 1, hj⟩).val + j.val := by omega
            simp only [detFset, hswap, hg', ↓reduceIte, Finset.mem_powersetCard, Finset.subset_univ, true_and]
            have hv := hr₀_val ⟨j.val + 1, hj⟩; rw [hr₀_fib.1] at hv
            simp only [detFset, hg_j1, ↓reduceIte, Finset.mem_powersetCard] at hv
            have hsum := Finset.card_union_of_disjoint (hdisj (r₀.2 ⟨j.val + 1, hj⟩))
            rw [hpart, hv.2, hr₀_fib.2.2.2] at hsum
            change μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val =
              (T ⟨j.val + 1, hj⟩).card + A₁.card at hsum
            rw [Finset.card_union_of_disjoint hdisj01]; omega
          · by_cases hkj1 : k.val = j.val + 1
            · have hkeq : k = ⟨j.val + 1, hj⟩ := Fin.ext hkj1
              rw [hkeq, ite_eq_right_iff.mpr (fun hn => (hjne hn).elim),
                ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
              have hswap : (σ * Equiv.swap j ⟨j.val + 1, hj⟩) ⟨j.val + 1, hj⟩ = σ j := by simp
              have hg' : (σ j).val ≤ μ.colLen (σ j).val + (j.val + 1) := by omega
              simp only [detFset, hswap, hg', ↓reduceIte, Finset.mem_powersetCard, Finset.subset_univ, true_and]
              have hv := hr₀_val j; rw [hr₀_fib.1] at hv
              simp only [detFset, hg_j, ↓reduceIte, Finset.mem_powersetCard] at hv
              have hsum := Finset.card_union_of_disjoint (hdisj (r₀.2 j))
              rw [hpart, hv.2, hr₀_fib.2.2.1] at hsum
              change μ.colLen (σ j).val + j.val - (σ j).val = (T j).card + A₀.card at hsum
              rw [Finset.card_union_of_disjoint hdisj10]; omega
            · rw [ite_eq_right_iff.mpr (fun hn => (hkj hn).elim),
                ite_eq_right_iff.mpr (fun hn => (hkj1 hn).elim)]
              have hkeq2 : k ≠ ⟨j.val + 1, hj⟩ := fun h => hkj1 (congrArg Fin.val h)
              have hswap : (σ * Equiv.swap j ⟨j.val + 1, hj⟩) k = σ k := by
                simp [Equiv.swap_apply_of_ne_of_ne hkj hkeq2]
              have hk := hr₀_val k
              rw [hr₀_fib.1, hr₀_fib.2.1 k hkj hkj1] at hk
              simpa [detFset, hswap] using hk
        · intro hnc
          have h := hnc j hj c; dsimp only [r₁] at h
          simp only [hjne, ↓reduceIte, hfilt01, hfilt10] at h; omega
      have hsame_ge : ∀ x : Fin n, c ≤ x → ∀ k : Fin m,
          (r₁.2 k).filter (fun u => x ≤ u) = (r₀.2 k).filter (fun u => x ≤ u) := by
        intro x hx k; dsimp only [r₁]
        by_cases hkj : k = j
        · rw [hkj, ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
          have hfilt : ∀ U : Finset (Fin n), U.filter (fun u => x ≤ u) = (U.filter (fun u => c ≤ u)).filter (fun u => x ≤ u) := fun U => by
            ext u; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, le_trans hx b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
          rw [hfilt, hfilt (r₀.2 j), hfilt01, hr₀_fib.2.2.1]
        · by_cases hkj1 : k.val = j.val + 1
          · have hkeq : k = ⟨j.val + 1, hj⟩ := Fin.ext hkj1
            rw [hkeq, ite_eq_right_iff.mpr (fun hn => (hjne hn).elim),
              ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
            have hfilt : ∀ U : Finset (Fin n), U.filter (fun u => x ≤ u) = (U.filter (fun u => c ≤ u)).filter (fun u => x ≤ u) := fun U => by
              ext u; simp only [Finset.mem_filter]; exact ⟨fun ⟨a, b⟩ => ⟨⟨a, le_trans hx b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
            rw [hfilt, hfilt (r₀.2 ⟨j.val + 1, hj⟩), hfilt10, hr₀_fib.2.2.2]
          · rw [ite_eq_right_iff.mpr (fun hn => (hkj hn).elim),
              ite_eq_right_iff.mpr (fun hn => (hkj1 hn).elim), hr₀_fib.2.1 k hkj hkj1]
      have hr₀_c : getC r₀.2 = c := congrArg (fun x => x.2.1) hr₀_mk
      have hr₀_j : getJ r₀.2 = j := congrArg (fun x => x.2.2.1) hr₀_mk
      have hvx0_ne : (violX r₀.2).Nonempty := by
        have hnc0' := (Finset.mem_filter.mp hr₀).2; unfold IsNonCrossing at hnc0'; push Not at hnc0'
        obtain ⟨j', hj', x', hx'⟩ := hnc0'; exact ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hx'⟩⟩
      have hvx1_ne : (violX r₁.2).Nonempty := by
        have hnc1' := (Finset.mem_filter.mp hr₁_bad).2; unfold IsNonCrossing at hnc1'; push Not at hnc1'
        obtain ⟨j', hj', x', hx'⟩ := hnc1'; exact ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hx'⟩⟩
      have hr₁_c : getC r₁.2 = c := by
        have hget1 : getC r₁.2 = (violX r₁.2).max' hvx1_ne := badGetC_eq x₀ r₁.2 hvx1_ne
        have hget0 : getC r₀.2 = (violX r₀.2).max' hvx0_ne := badGetC_eq x₀ r₀.2 hvx0_ne
        rw [hget1]; apply le_antisymm
        · rw [Finset.max'_le_iff]; intro x hx; by_contra hgt; push Not at hgt
          obtain ⟨j', hj', hlt'⟩ := (Finset.mem_filter.mp hx).2
          rw [hsame_ge x (le_of_lt hgt), hsame_ge x (le_of_lt hgt)] at hlt'
          have := Finset.le_max' (violX r₀.2) x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j', hj', hlt'⟩)
          rw [← hget0, hr₀_c] at this; exact not_le_of_gt hgt this
        · refine Finset.le_max' (violX r₁.2) c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, ?_⟩)
          rw [hsame_ge c le_rfl, hsame_ge c le_rfl, hr₀_fib.2.2.1, hr₀_fib.2.2.2]; omega
      have hvj_eq : violJ r₁.2 (getC r₁.2) = violJ r₀.2 (getC r₀.2) := by
        ext k; simp only [violJ, badViolJ, Finset.mem_filter, Finset.mem_univ, true_and, hr₁_c, hr₀_c]
        constructor
        · rintro ⟨hk, hlt'⟩; refine ⟨hk, ?_⟩; rw [hsame_ge c le_rfl, hsame_ge c le_rfl] at hlt'; exact hlt'
        · rintro ⟨hk, hlt'⟩; refine ⟨hk, ?_⟩; rw [hsame_ge c le_rfl, hsame_ge c le_rfl]; exact hlt'
      have hr₁_j : getJ r₁.2 = j := by
        have hvj0_ne : (violJ r₀.2 (getC r₀.2)).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, by
          rw [hr₀_c, hr₀_fib.2.2.1, hr₀_fib.2.2.2]; omega⟩⟩
        have hvj1_ne : (violJ r₁.2 (getC r₁.2)).Nonempty := hvj_eq ▸ hvj0_ne
        have hgj1 : getJ r₁.2 = (violJ r₁.2 (getC r₁.2)).min' hvj1_ne := badGetJ_eq x₀ j₀ r₁.2 hvj1_ne
        have hgj0 : getJ r₀.2 = (violJ r₀.2 (getC r₀.2)).min' hvj0_ne := badGetJ_eq x₀ j₀ r₀.2 hvj0_ne
        rw [hgj1, ← hr₀_j, hgj0]; simp only [hvj_eq]
      refine Finset.mem_image.mpr ⟨r₁, hr₁_bad, ?_⟩
      dsimp only [mkKey, badMkKey]
      refine Prod.ext rfl (Prod.ext hr₁_c (Prod.ext hr₁_j ?_))
      funext k
      change (if k = getJ r₁.2 ∨ k.val = (getJ r₁.2).val + 1 then (r₁.2 k).filter (fun u => getC r₁.2 ≤ u) else r₁.2 k) = T k
      rw [hr₁_c, hr₁_j]; dsimp only [r₁]
      by_cases hkj : k = j
      · rw [hkj]; simp [hfilt01]
      · by_cases hkj1 : k.val = j.val + 1
        · have hkeq : k = ⟨j.val + 1, hj⟩ := Fin.ext hkj1
          rw [hkeq]; simp [hjne, hfilt10]
        · simp [hkj, hkj1]
    -- Apply `Finset.sum_involution` on `keys` with `invKey`.
    refine Finset.sum_involution (fun κ _ => invKey κ) ?_ ?_ ?_ ?_
    · -- The sums over the groups `κ` and `invKey κ` cancel.
      intro ⟨σ, c, j, T⟩ hκ
      have hsp := (hkey_spec σ c j T hκ).choose_spec
      set hj := (hkey_spec σ c j T hκ).choose
      have hinv_eq : invKey (σ, c, j, T) = (σ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) :=
        dite_eq_left_of_eq_true (eq_true (hj : j.val + 1 < m))
      have hinv_in : (σ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) ∈ keys := hinv_eq ▸ hinv_mem σ c j T hκ
      rw [hfiber σ c j T hκ, hinv_eq, hfiber (σ * Equiv.swap j ⟨j.val + 1, hj⟩) c j T hinv_in]
      have hjne : j ≠ ⟨j.val + 1, hj⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsgn : ((Equiv.Perm.sign (σ * Equiv.swap j ⟨j.val + 1, hj⟩) : ℤ) : ParamF) =
          -((Equiv.Perm.sign σ : ℤ) : ParamF) := by
        rw [map_mul, Equiv.Perm.sign_swap hjne]; push_cast; ring
      have hD_card := hsp.2.2.1
      have hp_eq : μ.colLen ((σ * Equiv.swap j ⟨j.val + 1, hj⟩) j).val + j.val -
          ((σ * Equiv.swap j ⟨j.val + 1, hj⟩) j).val - (T j).card =
          μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - (T ⟨j.val + 1, hj⟩).card := by
        have hsw : (σ * Equiv.swap j ⟨j.val + 1, hj⟩) j = σ ⟨j.val + 1, hj⟩ := by simp
        rw [hsw, hD_card]
        have := hsp.2.2.2.2.2.2.2.2.1
        have := hsp.2.2.2.2.2.2.1
        have := hsp.2.2.2.2.2.2.2.1
        have hD1_pos : 1 ≤ (T ⟨j.val + 1, hj⟩).card := Finset.card_pos.mpr ⟨c, hsp.1⟩
        omega
      have hq_eq : μ.colLen ((σ * Equiv.swap j ⟨j.val + 1, hj⟩) ⟨j.val + 1, hj⟩).val + (j.val + 1) -
          ((σ * Equiv.swap j ⟨j.val + 1, hj⟩) ⟨j.val + 1, hj⟩).val - (T ⟨j.val + 1, hj⟩).card =
          μ.colLen (σ j).val + j.val - (σ j).val - (T j).card := by
        have hsw : (σ * Equiv.swap j ⟨j.val + 1, hj⟩) ⟨j.val + 1, hj⟩ = σ j := by simp
        rw [hsw, hD_card]
        have := hsp.2.2.2.2.2.2.1
        omega
      rw [hsgn, hp_eq, hq_eq]
      have hcomm : opComp (opListComp ((List.ofFn fun k => colW k (T k)).drop (j.val + 2)))
          (opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ (T ⟨j.val + 1, hj⟩)) (colW j (T j)))
            (opComp (colOpBound genA (fun k => b (k + ((T j).card : ℤ) - (j.val : ℤ))) n
              (μ.colLen (σ j).val + j.val - (σ j).val - (T j).card) c.val)
              (colOpBound genA (fun k => b (k + ((T j).card : ℤ) - (j.val : ℤ))) n
              (μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - (T ⟨j.val + 1, hj⟩).card) c.val)))
            (opListComp ((List.ofFn fun k => colW k (T k)).take j.val))) ν lam =
          opComp (opListComp ((List.ofFn fun k => colW k (T k)).drop (j.val + 2)))
          (opComp (opComp (opComp (colW ⟨j.val + 1, hj⟩ (T ⟨j.val + 1, hj⟩)) (colW j (T j)))
            (opComp (colOpBound genA (fun k => b (k + ((T j).card : ℤ) - (j.val : ℤ))) n
              (μ.colLen (σ ⟨j.val + 1, hj⟩).val + (j.val + 1) - (σ ⟨j.val + 1, hj⟩).val - (T ⟨j.val + 1, hj⟩).card) c.val)
              (colOpBound genA (fun k => b (k + ((T j).card : ℤ) - (j.val : ℤ))) n
              (μ.colLen (σ j).val + j.val - (σ j).val - (T j).card) c.val)))
            (opListComp ((List.ofFn fun k => colW k (T k)).take j.val))) ν lam := by
        refine opComp_congr_len hν hlam (fun _ _ _ _ => rfl) fun x y hx hy => ?_
        refine opComp_congr_len hx hy (fun u v hu hv => ?_) (fun _ _ _ _ => rfl)
        refine opComp_congr_len hu hv (fun _ _ _ _ => rfl) fun w z hw hz => ?_
        exact colOpBound_comm _ _ (le_of_lt c.isLt) _ _ hw hz
      rw [hcomm]; ring
    · -- `invKey κ ≠ κ`.
      intro ⟨σ, c, j, T⟩ hκ _
      have hj := (hkey_spec σ c j T hκ).choose
      intro heq
      have hinv_eq : invKey (σ, c, j, T) = (σ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) :=
        dite_eq_left_of_eq_true (eq_true (hj : j.val + 1 < m))
      rw [hinv_eq] at heq
      have h1 : σ * Equiv.swap j ⟨j.val + 1, hj⟩ = σ := congrArg Prod.fst heq
      have hsw : Equiv.swap j ⟨j.val + 1, hj⟩ = 1 := mul_left_cancel (h1.trans (mul_one σ).symm)
      have := congrArg (fun e : Equiv.Perm (Fin m) => (e j).val) hsw
      simp at this
    · -- `invKey κ ∈ keys`.
      intro ⟨σ, c, j, T⟩ hκ
      exact hinv_mem σ c j T hκ
    · -- `invKey (invKey κ) = κ`.
      intro ⟨σ, c, j, T⟩ hκ
      have hj := (hkey_spec σ c j T hκ).choose
      have h1 : invKey (σ, c, j, T) = (σ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) :=
        dite_eq_left_of_eq_true (eq_true (hj : j.val + 1 < m))
      have h2 : invKey (σ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) =
          (σ * Equiv.swap j ⟨j.val + 1, hj⟩ * Equiv.swap j ⟨j.val + 1, hj⟩, c, j, T) :=
        dite_eq_left_of_eq_true (eq_true (hj : j.val + 1 < m))
      rw [h1, h2]
      refine Prod.ext ?_ rfl
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  exact hbad

/-- For the generic sequence `a` the determinant of column operators is the sum over barred reverse
tableaux: `detColOp a b n μ = unboundedLR a b n μ` on diagrams with at most `n` rows. -/
theorem detColOp_eq_unboundedLR (b : ℤ → ParamF) {n : ℕ} (μ : YoungDiagram)
    {ν lam : YoungDiagram} (hν : ν.length ≤ n) (hlam : lam.length ≤ n) :
    detColOp genA b n μ ν lam = unboundedLR genA b n μ ν lam := by
  rw [detColOp_expand, ← Finset.sum_filter_add_sum_filter_not (detValidPairs μ n)
    (fun p => IsNonCrossing n (μ.rowLen 0) p.2),
    detColOp_goodPairs_eq_unboundedLR, detColOp_badPairs_eq_zero b μ hν hlam, add_zero]

/-- The diagonal entry of `unboundedLR` at `ν` is `s_μ(a_ν‖b)`, since no entry is barred. -/
theorem unboundedLR_self {K : Type*} [CommRing K] (a b : ℤ → K) (n : ℕ)
    (μ ν : YoungDiagram) :
    unboundedLR a b n μ ν ν = MvPolynomial.eval (nodeA a n ν) (facSchurTab b n μ) := by
  unfold unboundedLR facSchurTab
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_prod]
  -- The diagonal entry of `opListComp` is the product of the diagonal entries.
  have hdiag : ∀ (l : List (YoungDiagram → YoungDiagram → K)),
      opListComp l ν ν = (l.map (fun A => A ν ν)).prod := by
    intro l
    induction l with
    | nil => simp [opListComp, opId]
    | cons A rest ih =>
      rw [opListComp_cons, List.map_cons, List.prod_cons, ← ih]
      unfold opComp
      rw [Finset.sum_eq_single ν]
      · exact mul_comm _ _
      · intro ρ hρ hne
        have ⟨h1, h2⟩ := mem_midDiags.mp hρ
        exact (hne (le_antisymm h2 h1)).elim
      · intro h; exact (h (mem_midDiags.mpr ⟨le_rfl, le_rfl⟩)).elim
  rw [hdiag, List.map_ofFn, List.prod_ofFn]
  -- Split `μ.cells.attach` by column `j : Fin (μ.rowLen 0)`.
  have hcells : (∏ c ∈ μ.cells.attach,
      MvPolynomial.eval (nodeA a n ν)
        (MvPolynomial.X ⟨E.e c.1.1 c.1.2, E.lt_n _ _ c.2⟩ -
          MvPolynomial.C (b ((E.e c.1.1 c.1.2 : ℤ) + 1 - (c.1.2 : ℤ) + (c.1.1 : ℤ))))) =
      ∏ j : Fin (μ.rowLen 0),
        ∏ r ∈ (Finset.range (μ.colLen j.val)).attach,
          (a ((E.e r.1 j.val : ℤ) + 1 - (ν.rowLen (E.e r.1 j.val) : ℤ)) -
            b ((E.e r.1 j.val : ℤ) + 1 - (j.val : ℤ) + (r.1 : ℤ))) := by
    rw [show (∏ j : Fin (μ.rowLen 0),
        ∏ r ∈ (Finset.range (μ.colLen j.val)).attach,
          (a ((E.e r.1 j.val : ℤ) + 1 - (ν.rowLen (E.e r.1 j.val) : ℤ)) -
            b ((E.e r.1 j.val : ℤ) + 1 - (j.val : ℤ) + (r.1 : ℤ)))) =
      ∏ p ∈ Finset.univ.sigma (fun j : Fin (μ.rowLen 0) => (Finset.range (μ.colLen j.val)).attach),
        (a ((E.e p.2.1 p.1.val : ℤ) + 1 - (ν.rowLen (E.e p.2.1 p.1.val) : ℤ)) -
          b ((E.e p.2.1 p.1.val : ℤ) + 1 - (p.1.val : ℤ) + (p.2.1 : ℤ))) from Finset.prod_sigma' _ _ _]
    refine Finset.prod_bij
      (fun c _ => ⟨⟨c.1.2, YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl c.2)⟩,
        ⟨c.1.1, Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp c.2)⟩⟩)
      (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩)
      (fun c₁ _ c₂ _ h => by
        apply Subtype.ext; apply Prod.ext
        · have := congrArg (fun x : Σ j : Fin (μ.rowLen 0), {r // r ∈ Finset.range (μ.colLen j.val)} => x.2.1) h
          exact this
        · exact congrArg (fun x => x.1.val) h)
      (fun ⟨j, ⟨r, hr⟩⟩ _ => ⟨⟨(r, j.val), YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hr)⟩,
        Finset.mem_attach _ _, rfl⟩)
      (fun c _ => by simp [nodeA])
  rw [hcells]
  refine Finset.prod_congr rfl fun j _ => ?_
  -- Compare `colWeight a (fun k => b (k - j)) n (colSetOfTab n μ E j) ν ν` with the column product.
  dsimp only [Function.comp_apply]
  unfold colWeight
  have hv : IsVStripOn n (colSetOfTab n μ E j) ν ν :=
    ⟨le_rfl, fun _ => Nat.le_succ _, fun _ h => (lt_irrefl _ h).elim⟩
  rw [ite_eq_left_iff.mpr (fun h => (h hv).elim)]
  have hfilt : (colSetOfTab n μ E j).filter (fun t => ν.rowLen t.val = ν.rowLen t.val) = colSetOfTab n μ E j :=
    Finset.filter_true_of_mem fun _ _ => rfl
  rw [hfilt]
  symm
  refine Finset.prod_bij
    (fun r _ => ⟨E.e r.1 j.val, E.lt_n r.1 j.val (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r.2))⟩)
    (fun r _ => Finset.mem_image.mpr ⟨r, Finset.mem_attach _ _, rfl⟩)
    (fun r₁ _ r₂ _ heq => by
      apply Subtype.ext
      have hv' : E.e r₁.1 j.val = E.e r₂.1 j.val := congrArg Fin.val heq
      rcases lt_trichotomy r₁.1 r₂.1 with h | h | h
      · exfalso; have := E.cols r₁.1 r₂.1 j.val h (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r₂.2)); omega
      · exact h
      · exfalso; have := E.cols r₂.1 r₁.1 j.val h (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r₁.2)); omega)
    (fun u hu => by obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨r, Finset.mem_attach _ _, rfl⟩)
    (fun r _ => ?_)
  -- The number of elements in `colSetOfTab n μ E j` strictly greater than `E.e r j` is `r`.
  have hcard_gt : ((colSetOfTab n μ E j).filter (fun u =>
      (⟨E.e r.1 j.val, E.lt_n r.1 j.val (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r.2))⟩ : Fin n) < u)).card = r.1 := by
    let t : Fin n := ⟨E.e r.1 j.val, E.lt_n r.1 j.val (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r.2))⟩
    have hbi : (colSetOfTab n μ E j).filter (fun u => t < u) =
        (Finset.range r.1).attach.image fun s =>
          ⟨E.e s.1 j.val, E.lt_n s.1 j.val (YoungDiagram.mem_iff_lt_colLen.mpr
            (lt_trans (Finset.mem_range.mp s.2) (Finset.mem_range.mp r.2)))⟩ := by
      ext u; simp only [Finset.mem_filter, colSetOfTab, Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, htu⟩
        refine ⟨s, ?_, rfl⟩
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · exact lt_irrefl _ htu
        · have := E.cols r.1 s j.val hlt (YoungDiagram.mem_iff_lt_colLen.mpr hs)
          have : E.e r.1 j.val < E.e s j.val := htu
          omega
      · rintro ⟨s, hs, rfl⟩
        have hsm : s < μ.colLen j.val := lt_trans hs (Finset.mem_range.mp r.2)
        refine ⟨⟨s, hsm, rfl⟩, E.cols s r.1 j.val hs (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r.2))⟩
    rw [hbi, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro s₁ s₂ heq
      apply Subtype.ext
      have hv' : E.e s₁.1 j.val = E.e s₂.1 j.val := congrArg Fin.val heq
      rcases lt_trichotomy s₁.1 s₂.1 with h | h | h
      · exfalso; have := E.cols s₁.1 s₂.1 j.val h (YoungDiagram.mem_iff_lt_colLen.mpr
          (lt_trans (Finset.mem_range.mp s₂.2) (Finset.mem_range.mp r.2))); omega
      · exact h
      · exfalso; have := E.cols s₂.1 s₁.1 j.val h (YoungDiagram.mem_iff_lt_colLen.mpr
          (lt_trans (Finset.mem_range.mp s₁.2) (Finset.mem_range.mp r.2))); omega
  rw [hcard_gt]
  congr 2; ring

/-- **Molev's Lemma 2.4, p. 9.** For the sequence `a` of independent variables and diagrams with at
most `n` rows, the coefficient `c^λ_{μν}(a, b)` is the sum `unboundedLR` over barred reverse
tableaux of shape `μ`. -/
theorem unboundedLR_eq_doubleLRCoeff (b : ℤ → ParamF) {n : ℕ}
    {μ : YoungDiagram} (hμ : μ.length ≤ n) :
    ∀ {ν lam : YoungDiagram} (hν : ν.length ≤ n), lam.length ≤ n →
      unboundedLR genA b n μ ν lam = doubleLRCoeff n μ ν hμ hν genA b lam := by
  suffices ∀ d : ℕ, ∀ {ν lam : YoungDiagram} (hν : ν.length ≤ n), lam.length ≤ n →
      lam.size - ν.size = d →
      unboundedLR genA b n μ ν lam = doubleLRCoeff n μ ν hμ hν genA b lam by
    intro ν lam hν hlam; exact this (lam.size - ν.size) hν hlam rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro ν lam hν hlam hd
    by_cases hle : ν ≤ lam
    swap
    · have h1 : unboundedLR genA b n μ ν lam = 0 := by
        rw [← detColOp_eq_unboundedLR b μ hν hlam]
        exact isUpperTri_detColOp genA b n μ ν lam hle
      rw [h1, doubleLRCoeff_eq_zero_of_not_le genA_injective hμ hν b hle]
    by_cases heq : lam = ν
    · subst heq
      rw [unboundedLR_self, doubleLRCoeff_self genA_injective hμ hν b]
    · have hne_sum : nodeSum genA n lam - nodeSum genA n ν ≠ 0 :=
        sub_ne_zero.mpr (nodeSum_genA_ne_of_ne hlam hν heq)
      have hcomm : opComm (opP genA n) (unboundedLR genA b n μ) ν lam = 0 := by
        have hdet := opComm_opP_detColOp genA b n μ hν hlam
        have heq_comm : opComm (opP genA n) (detColOp genA b n μ) ν lam =
            opComm (opP genA n) (unboundedLR genA b n μ) ν lam := by
          unfold opComm
          rw [opComp_congr_len hν hlam (fun _ _ _ _ => rfl) (fun x y hx hy => detColOp_eq_unboundedLR b μ hx hy),
            opComp_congr_len hν hlam (fun x y hx hy => detColOp_eq_unboundedLR b μ hx hy) (fun _ _ _ _ => rfl)]
        rw [← heq_comm]; exact hdet
      have htri : IsUpperTri (unboundedLR genA b n μ) := fun x y hnot => by
        unfold unboundedLR
        exact Finset.sum_eq_zero fun E _ => isUpperTri_opListComp _ x y hnot
      have hsplit : opComm (opP genA n) (unboundedLR genA b n μ) ν lam =
          (nodeSum genA n lam - nodeSum genA n ν) * unboundedLR genA b n μ ν lam +
          (opComp (opE n) (unboundedLR genA b n μ) ν lam - opComp (unboundedLR genA b n μ) (opE n) ν lam) := by
        unfold opComm opP
        rw [opComp_add_left, opComp_add_right,
          opComp_opD_left genA n htri,
          opComp_opD_right genA n htri]
        ring
      rw [hsplit] at hcomm
      have hEL : opComp (opE n) (unboundedLR genA b n μ) ν lam =
          ∑ lam' ∈ subBoxSet lam, unboundedLR genA b n μ ν lam' := by
        unfold opComp
        have hsub : (midDiags ν lam).filter (fun ρ => lam ∈ addBoxSet n ρ) =
            (subBoxSet lam).filter (fun ρ => ν ≤ ρ) := by
          ext ρ
          simp only [Finset.mem_filter, mem_midDiags, mem_subBoxSet]
          constructor
          · rintro ⟨⟨h1, h2⟩, hadd⟩
            have hρ_len : ρ.length ≤ n := (length_le_of_le h2).trans hlam
            have ⟨_, hsz, _⟩ := (mem_addBoxSet_iff hρ_len).mp hadd
            exact ⟨⟨h2, hsz⟩, h1⟩
          · rintro ⟨⟨h2, hsz⟩, h1⟩
            have hρ_len : ρ.length ≤ n := (length_le_of_le h2).trans hlam
            exact ⟨⟨h1, h2⟩, (mem_addBoxSet_iff hρ_len).mpr ⟨h2, hsz, hlam⟩⟩
        calc ∑ ρ ∈ midDiags ν lam, opE n ρ lam * unboundedLR genA b n μ ν ρ
            = ∑ ρ ∈ (midDiags ν lam).filter (fun ρ => lam ∈ addBoxSet n ρ), unboundedLR genA b n μ ν ρ := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ => by simp [opE]
          _ = ∑ ρ ∈ (subBoxSet lam).filter (fun ρ => ν ≤ ρ), unboundedLR genA b n μ ν ρ := by rw [hsub]
          _ = ∑ ρ ∈ subBoxSet lam, unboundedLR genA b n μ ν ρ :=
              Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot => by
                simp only [Finset.mem_filter, not_and] at hnot
                exact htri ν ρ (hnot hρ)
      have hLE : opComp (unboundedLR genA b n μ) (opE n) ν lam =
          ∑ ν' ∈ (addBoxSet n ν).attach, unboundedLR genA b n μ ν'.1 lam := by
        unfold opComp
        have hsub : (midDiags ν lam).filter (fun ρ => ρ ∈ addBoxSet n ν) =
            (addBoxSet n ν).filter (fun ρ => ρ ≤ lam) := by
          ext ρ
          simp only [Finset.mem_filter, mem_midDiags]
          constructor
          · rintro ⟨⟨_, h2⟩, hadd⟩; exact ⟨hadd, h2⟩
          · rintro ⟨hadd, h2⟩; exact ⟨⟨((mem_addBoxSet_iff hν).mp hadd).1, h2⟩, hadd⟩
        calc ∑ ρ ∈ midDiags ν lam, unboundedLR genA b n μ ρ lam * opE n ν ρ
            = ∑ ρ ∈ (midDiags ν lam).filter (fun ρ => ρ ∈ addBoxSet n ν), unboundedLR genA b n μ ρ lam := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ρ _ => by simp [opE]
          _ = ∑ ρ ∈ (addBoxSet n ν).filter (fun ρ => ρ ≤ lam), unboundedLR genA b n μ ρ lam := by rw [hsub]
          _ = ∑ ρ ∈ addBoxSet n ν, unboundedLR genA b n μ ρ lam :=
              Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ hnot => by
                simp only [Finset.mem_filter, not_and] at hnot
                exact htri ρ lam (hnot hρ)
          _ = ∑ ν' ∈ (addBoxSet n ν).attach, unboundedLR genA b n μ ν'.1 lam :=
              (Finset.sum_attach (addBoxSet n ν) (fun ρ => unboundedLR genA b n μ ρ lam)).symm
      have hlt_sz : ν.size < lam.size :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hle, fun h => heq (YoungDiagram.ext h).symm⟩)
      have hrec_u : (nodeSum genA n lam - nodeSum genA n ν) * unboundedLR genA b n μ ν lam =
          (∑ ν' ∈ (addBoxSet n ν).attach, unboundedLR genA b n μ ν'.1 lam) -
            ∑ lam' ∈ subBoxSet lam, unboundedLR genA b n μ ν lam' := by
        rw [hEL, hLE] at hcomm; linear_combination hcomm
      have hrec_d := doubleLRCoeff_rec genA_injective hμ hν hlam b
      apply mul_left_cancel₀ hne_sum
      rw [hrec_u, hrec_d]
      congr 1
      · refine Finset.sum_congr rfl fun ν' _ => ?_
        have ⟨_, hsz', hlen'⟩ := (mem_addBoxSet_iff hν).mp ν'.2
        exact ih (lam.size - ν'.1.size) (by omega) hlen' hlam rfl
      · refine Finset.sum_congr rfl fun lam' hlam' => ?_
        have ⟨hle', hsz'⟩ := mem_subBoxSet.mp hlam'
        have hlen' : lam'.length ≤ n := (length_le_of_le hle').trans hlam
        exact ih (lam'.size - ν.size) (by omega) hν hlen' rfl

/-! ### Specialization, symmetry, boundedness and Schur coefficients -/

/-- A ring homomorphism applied to `colWeight` is `colWeight` for the images of the parameters. -/
theorem map_colWeight {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : ℤ → R) (n : ℕ) (U : Finset (Fin n)) (ν lam : YoungDiagram) :
    φ (colWeight a b n U ν lam) = colWeight (φ ∘ a) (φ ∘ b) n U ν lam := by
  unfold colWeight
  split_ifs
  · rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [map_sub]
  · exact map_zero φ

/-- A ring homomorphism applied to a composition is the composition of the images. -/
theorem map_opComp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : YoungDiagram → YoungDiagram → R) (ν lam : YoungDiagram) :
    φ (opComp A B ν lam) =
      opComp (fun x y => φ (A x y)) (fun x y => φ (B x y)) ν lam := by
  unfold opComp
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_mul φ _ _

/-- A ring homomorphism applied to the composition of a list of operators is the composition of the
images. -/
theorem map_opListComp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (l : List (YoungDiagram → YoungDiagram → R)) (ν lam : YoungDiagram) :
    φ (opListComp l ν lam) = opListComp (l.map fun A x y => φ (A x y)) ν lam := by
  induction l generalizing ν lam with
  | nil =>
    rw [List.map_nil, opListComp_nil, opListComp_nil]
    unfold opId
    split_ifs <;> simp
  | cons A rest ih =>
    rw [opListComp_cons, List.map_cons, opListComp_cons, map_opComp]
    unfold opComp
    refine Finset.sum_congr rfl fun ρ _ => ?_
    dsimp only; rw [ih ρ lam]

/-- A ring homomorphism applied to `unboundedLR` is `unboundedLR` for the images of the parameters.
-/
theorem map_unboundedLR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a b : ℤ → R) (n : ℕ) (μ ν lam : YoungDiagram) :
    φ (unboundedLR a b n μ ν lam) = unboundedLR (φ ∘ a) (φ ∘ b) n μ ν lam := by
  unfold unboundedLR
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_opListComp, List.map_ofFn]
  congr 1; apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, Function.comp_apply]
  funext x y
  exact map_colWeight φ a (fun k => b (k - (i : ℤ))) n (colSetOfTab n μ E ⟨i, by simpa using hi⟩) x y

/-- A ring homomorphism applied to the coefficients of `s_ρ(x‖b)` gives the double Schur polynomial
for the images of the parameters. -/
theorem map_facSchurTab {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (b : ℤ → R) (n : ℕ) (ρ : YoungDiagram) :
    MvPolynomial.map φ (facSchurTab b n ρ) = facSchurTab (φ ∘ b) n ρ := by
  unfold facSchurTab
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun c _ => ?_
  simp [map_sub, MvPolynomial.map_X, MvPolynomial.map_C]

/-- The generic parameter sequence `a` as a sequence in the polynomial ring `ParamR`. -/
def genAR (k : ℤ) : ParamR := MvPolynomial.X (Sum.inl k)

/-- The image of `genAR` in the fraction field is `genA`. -/
theorem algebraMap_genAR : algebraMap ParamR ParamF ∘ genAR = genA := rfl

/-- For injective `a`, `c^λ_{μν}(a, a) = c^λ_{νμ}(a, a)`. This is the commutativity of the product
of double Schur polynomials. -/
theorem doubleLRCoeff_symm {K : Type*} [Field K] [CharZero K] {a : ℤ → K}
    (ha : Function.Injective a) {n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) :
    doubleLRCoeff n μ ν hμ hν a a = doubleLRCoeff n ν μ hν hμ a a := by
  apply facSchur_expansion_unique ha
    (fun _ h => doubleLRCoeff_support_length n μ ν hμ hν a a h)
    (fun _ h => doubleLRCoeff_support_length n ν μ hν hμ a a h)
  rw [← doubleLRCoeff_spec n μ ν hμ hν a a, ← doubleLRCoeff_spec n ν μ hν hμ a a, mul_comm]

/-- For every integer sequence `z` the sum `unboundedLR z z n μ ν lam` is symmetric in `μ` and `ν`.
The identity holds for the sequence of independent variables by `doubleLRCoeff_symm`, and we
specialize the variables to `z`. -/
theorem unboundedLR_symm_int {n : ℕ} {μ ν lam : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (hlam : lam.length ≤ n) (z : ℤ → ℤ) :
    unboundedLR z z n μ ν lam = unboundedLR z z n ν μ lam := by
  have hF : unboundedLR genA genA n μ ν lam = unboundedLR genA genA n ν μ lam := by
    rw [unboundedLR_eq_doubleLRCoeff genA hμ hν hlam,
      unboundedLR_eq_doubleLRCoeff genA hν hμ hlam,
      doubleLRCoeff_symm genA_injective hμ hν]
  have hR : unboundedLR genAR genAR n μ ν lam = unboundedLR genAR genAR n ν μ lam := by
    apply IsFractionRing.injective ParamR ParamF
    rw [map_unboundedLR, map_unboundedLR, algebraMap_genAR]
    exact hF
  let ev : ParamR →+* ℚ := MvPolynomial.eval (fun s : ℤ ⊕ ℤ =>
    match s with | Sum.inl k => (z k : ℚ) | Sum.inr k => (z k : ℚ))
  have hev : ev ∘ genAR = fun k => (z k : ℚ) := by
    funext k; simp [ev, genAR]
  have hQ : unboundedLR (fun k => (z k : ℚ)) (fun k => (z k : ℚ)) n μ ν lam =
      unboundedLR (fun k => (z k : ℚ)) (fun k => (z k : ℚ)) n ν μ lam := by
    have := congrArg ev hR
    rw [map_unboundedLR, map_unboundedLR, hev] at this
    exact this
  apply Int.cast_injective (α := ℚ)
  change (Int.castRingHom ℚ) (unboundedLR z z n μ ν lam) =
    (Int.castRingHom ℚ) (unboundedLR z z n ν μ lam)
  rw [map_unboundedLR, map_unboundedLR]
  exact hQ

/-- The set of chains of diagrams `ν = ρ_0 ⊆ ρ_1 ⊆ … ⊆ ρ_m = lam`. -/
def diagChains (m : ℕ) (ν lam : YoungDiagram) : Finset (Fin (m + 1) → YoungDiagram) :=
  (Fintype.piFinset fun _ : Fin (m + 1) => midDiags ν lam).filter fun ρ =>
    ρ 0 = ν ∧ ρ (Fin.last m) = lam ∧ ∀ j : Fin m, ρ j.castSucc ≤ ρ j.succ

/-- The defining property of the chains in `diagChains m ν lam`. -/
theorem mem_diagChains {m : ℕ} {ν lam : YoungDiagram} {ρ : Fin (m + 1) → YoungDiagram} :
    ρ ∈ diagChains m ν lam ↔
      ρ 0 = ν ∧ ρ (Fin.last m) = lam ∧ ∀ j : Fin m, ρ j.castSucc ≤ ρ j.succ := by
  simp only [diagChains, Finset.mem_filter, Fintype.mem_piFinset, mem_midDiags]
  constructor
  · exact fun h => h.2
  · rintro ⟨h0, hl, hmono⟩
    refine ⟨fun k => ?_, h0, hl, hmono⟩
    have hstep : ∀ a b : Fin (m + 1), a ≤ b → ρ a ≤ ρ b := by
      intro a b hab
      suffices ∀ d (i : ℕ) (hi : i + d < m + 1), ρ ⟨i, by omega⟩ ≤ ρ ⟨i + d, hi⟩ by
        have := this (b.val - a.val) a.val (by omega)
        have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b := Fin.ext (by dsimp; omega)
        rw [hb] at this; exact this
      intro d
      induction d with
      | zero => intro i _; exact le_rfl
      | succ d ih =>
        intro i hi
        exact le_trans (ih i (by omega)) (hmono ⟨i + d, by omega⟩)
    exact ⟨h0 ▸ hstep 0 k (Fin.zero_le k), hl ▸ hstep k (Fin.last m) (Fin.le_last k)⟩

/-- The composition of `m` operators as a sum over chains of diagrams `ν = ρ_0 ⊆ … ⊆ ρ_m = lam`. -/
theorem opListComp_ofFn_eq_sum_chains {K : Type*} [CommRing K] {m : ℕ}
    (f : Fin m → YoungDiagram → YoungDiagram → K) (ν lam : YoungDiagram) :
    opListComp (List.ofFn f) ν lam =
      ∑ ρ ∈ diagChains m ν lam, ∏ j : Fin m, f j (ρ j.castSucc) (ρ j.succ) := by
  induction m generalizing ν with
  | zero =>
    rw [List.ofFn_zero, opListComp_nil]
    unfold opId
    by_cases h : ν = lam
    · subst h
      rw [ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
      have hsingle : diagChains 0 ν ν = {fun _ => ν} := by
        ext ρ; simp only [mem_diagChains, Finset.mem_singleton]
        constructor
        · rintro ⟨h0, _, _⟩; funext k; rw [Fin.eq_zero k]; exact h0
        · rintro rfl; exact ⟨rfl, rfl, fun j => Fin.elim0 j⟩
      rw [hsingle, Finset.sum_singleton]; simp
    · rw [ite_eq_right_iff.mpr (fun he => (h he).elim)]
      have hempty : diagChains 0 ν lam = ∅ := by
        ext ρ; simp only [mem_diagChains, Finset.notMem_empty, iff_false]
        rintro ⟨h0, hl, _⟩
        have : (0 : Fin 1) = Fin.last 0 := rfl
        rw [← this] at hl; exact h (h0.symm.trans hl)
      rw [hempty, Finset.sum_empty]
  | succ m ih =>
    rw [List.ofFn_succ, opListComp_cons]
    unfold opComp
    have hstep : ∀ ρ₁ ∈ midDiags ν lam,
        opListComp (List.ofFn fun i : Fin m => f i.succ) ρ₁ lam * f 0 ν ρ₁ =
        ∑ τ ∈ diagChains m ρ₁ lam,
          f 0 ν ρ₁ * ∏ j : Fin m, f j.succ (τ j.castSucc) (τ j.succ) := by
      intro ρ₁ _
      rw [ih (fun i => f i.succ) ρ₁, mul_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ => Fin.cons ν p.2)
      (fun p hp => by
        obtain ⟨hmid, hch⟩ := Finset.mem_sigma.mp hp
        obtain ⟨h0, hl, hmono⟩ := mem_diagChains.mp hch
        have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := Fin.ext rfl
        rw [mem_diagChains]
        refine ⟨by simp, by rw [hlast_eq, Fin.cons_succ]; exact hl, fun j => ?_⟩
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
          rw [h0]; exact (mem_midDiags.mp hmid).1
        · simp only [Fin.castSucc_succ, Fin.cons_succ]
          exact hmono i)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        obtain ⟨_, hch₁⟩ := Finset.mem_sigma.mp hp₁
        obtain ⟨_, hch₂⟩ := Finset.mem_sigma.mp hp₂
        have htail : p₁.2 = p₂.2 := by
          funext i
          have := congrFun heq i.succ
          simpa using this
        have hfst : p₁.1 = p₂.1 := by
          rw [← (mem_diagChains.mp hch₁).1, ← (mem_diagChains.mp hch₂).1, htail]
        exact Sigma.ext hfst (heq_of_eq htail))
      (fun ρ hρ => by
        obtain ⟨h0, hl, hmono⟩ := mem_diagChains.mp hρ
        have hmid : ρ 1 ∈ midDiags ν lam := by
          have := (Finset.mem_filter.mp hρ).1
          exact (Fintype.mem_piFinset.mp this) 1
        have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := Fin.ext rfl
        refine ⟨⟨ρ 1, fun i => ρ i.succ⟩, Finset.mem_sigma.mpr ⟨hmid, ?_⟩, ?_⟩
        · rw [mem_diagChains]
          exact ⟨rfl, by dsimp only; rw [← hlast_eq]; exact hl, fun i => by simpa using hmono i.succ⟩
        · funext k
          refine Fin.cases ?_ (fun i => by simp) k
          simp [h0])
      (fun p hp => by
        obtain ⟨_, hch⟩ := Finset.mem_sigma.mp hp
        have h0 := (mem_diagChains.mp hch).1
        rw [Fin.prod_univ_succ]
        simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ, Fin.cons_succ, h0])

/-- **Boundedness.** Let `ρ_0 ⊆ ρ_1 ⊆ …` be the diagrams given by the columns of a barred reverse
tableau `E` of shape `μ`. Suppose that for `b = a` no unbarred entry `t = E(a, k)` has a factor zero
because its two parameters have the same index, that is, `(ρ_k)_t + a ≠ k`. Then
`k < (ρ_{k+1})_t + a` for every box `(a, k)` of `μ` with entry `t`. For `a = 0` this is the
condition that `E` is bounded by the last diagram. The argument combines Molev's Lemmas 2.6 and 2.7,
p. 12. -/
theorem unbounded_reach {n : ℕ} {μ : YoungDiagram} (E : RevTab n μ)
    (ρ : Fin (μ.rowLen 0 + 1) → YoungDiagram)
    (hstep : ∀ j : Fin (μ.rowLen 0), IsVStripOn n (colSetOfTab n μ E j) (ρ j.castSucc) (ρ j.succ))
    (hnonzero : ∀ (j : Fin (μ.rowLen 0)) (a : ℕ), (a, j.val) ∈ μ →
      (ρ j.succ).rowLen (E.e a j.val) = (ρ j.castSucc).rowLen (E.e a j.val) →
      (ρ j.castSucc).rowLen (E.e a j.val) + a ≠ j.val) :
    ∀ (j : Fin (μ.rowLen 0)) (a : ℕ), (a, j.val) ∈ μ →
      j.val < (ρ j.succ).rowLen (E.e a j.val) + a := by
  intro j
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    intro a ha
    have hv := hstep ⟨0, hk⟩
    have hle := rowLen_le_of_le hv.1 (E.e a 0)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hne := hnonzero ⟨0, hk⟩ a ha heq.symm
      dsimp only at heq hne ⊢
      omega
    · dsimp only at hlt ⊢; omega
  | succ k ih =>
    intro a ha
    have hprev_mem : (a, k) ∈ μ := μ.up_left_mem le_rfl (Nat.le_succ k) ha
    have hprev := ih (lt_trans (Nat.lt_succ_self k) hk) a hprev_mem
    have hrow_mono : E.e a (k + 1) ≤ E.e a k := E.rows a k (k + 1) (Nat.le_succ k) ha
    have hsucc_eq : (⟨k, lt_trans (Nat.lt_succ_self k) hk⟩ : Fin (μ.rowLen 0)).succ =
        (⟨k + 1, hk⟩ : Fin (μ.rowLen 0)).castSucc := Fin.ext rfl
    rw [hsucc_eq] at hprev
    have hpart : (ρ (⟨k + 1, hk⟩ : Fin (μ.rowLen 0)).castSucc).rowLen (E.e a k) ≤
        (ρ (⟨k + 1, hk⟩ : Fin (μ.rowLen 0)).castSucc).rowLen (E.e a (k + 1)) :=
      (ρ (⟨k + 1, hk⟩ : Fin (μ.rowLen 0)).castSucc).rowLen_anti _ _ hrow_mono
    have hv := hstep ⟨k + 1, hk⟩
    have hle := rowLen_le_of_le hv.1 (E.e a (k + 1))
    have hge : k + 1 ≤ (ρ (⟨k + 1, hk⟩ : Fin (μ.rowLen 0)).castSucc).rowLen (E.e a (k + 1)) + a := by
      dsimp only at hprev; omega
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hne := hnonzero ⟨k + 1, hk⟩ a ha heq.symm
      dsimp only at heq hne ⊢
      omega
    · dsimp only at hlt ⊢; omega

/-- In column `j` of a reverse tableau the number of entries greater than `E(a, j)` is `a`. -/
theorem card_filter_gt_colSetOfTab {n : ℕ} {μ : YoungDiagram} (E : RevTab n μ)
    (j : Fin (μ.rowLen 0)) (a : ℕ) (ha : (a, j.val) ∈ μ) :
    ((colSetOfTab n μ E j).filter (fun u =>
      (⟨E.e a j.val, E.lt_n a j.val ha⟩ : Fin n) < u)).card = a := by
  let t : Fin n := ⟨E.e a j.val, E.lt_n a j.val ha⟩
  have hlt_col : a < μ.colLen j.val := YoungDiagram.mem_iff_lt_colLen.mp ha
  have hbi : (colSetOfTab n μ E j).filter (fun u => t < u) =
      (Finset.range a).attach.image fun s =>
        ⟨E.e s.1 j.val, E.lt_n s.1 j.val (YoungDiagram.mem_iff_lt_colLen.mpr
          (lt_trans (Finset.mem_range.mp s.2) hlt_col))⟩ := by
    ext u; simp only [Finset.mem_filter, colSetOfTab, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, htu⟩
      refine ⟨s, ?_, rfl⟩
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · exact lt_irrefl _ htu
      · have := E.cols a s j.val hlt (YoungDiagram.mem_iff_lt_colLen.mpr hs)
        have : E.e a j.val < E.e s j.val := htu
        omega
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, lt_trans hs hlt_col, rfl⟩, E.cols s a j.val hs ha⟩
  rw [hbi, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro s₁ s₂ heq
    apply Subtype.ext
    have hv' : E.e s₁.1 j.val = E.e s₂.1 j.val := congrArg Fin.val heq
    rcases lt_trichotomy s₁.1 s₂.1 with h | h | h
    · exfalso; have := E.cols s₁.1 s₂.1 j.val h (YoungDiagram.mem_iff_lt_colLen.mpr
        (lt_trans (Finset.mem_range.mp s₂.2) hlt_col)); omega
    · exact h
    · exfalso; have := E.cols s₂.1 s₁.1 j.val h (YoungDiagram.mem_iff_lt_colLen.mpr
        (lt_trans (Finset.mem_range.mp s₁.2) hlt_col)); omega

/-- For `b = a` and `lam` with at most `n` rows, `unboundedLR` is the sum over the barred reverse
tableaux of shape `μ` bounded by `lam`, as in Molev's (2.2), p. 7. The index set is that of
`Valid μ ν lam`. The parameters `z` are arbitrary elements of a commutative ring. -/
theorem unboundedLR_eq_sum_valid {K : Type*} [CommRing K] (z : ℤ → K) {n : ℕ}
    {μ ν lam : YoungDiagram} (hlam : lam.length ≤ n)
    (S : Finset Filling) (hS : ∀ T, T ∈ S ↔ Valid μ ν lam T) :
    unboundedLR z z n μ ν lam =
      ∑ T ∈ S, ∏ b ∈ loose μ T,
        (z ((T.e b.1 b.2 : ℤ) + 1 - T.r b.2 (T.e b.1 b.2)) -
          z ((T.e b.1 b.2 : ℤ) + 1 - b.2 + b.1)) := by
  let m := μ.rowLen 0
  unfold unboundedLR
  have hexp : ∀ E ∈ revTabs n μ,
      opListComp (List.ofFn fun j : Fin m =>
        colWeight z (fun k => z (k - (j.val : ℤ))) n (colSetOfTab n μ E j)) ν lam =
      ∑ ρ ∈ diagChains m ν lam,
        ∏ j : Fin m, colWeight z (fun k => z (k - (j.val : ℤ))) n (colSetOfTab n μ E j)
          (ρ j.castSucc) (ρ j.succ) :=
    fun E _ => opListComp_ofFn_eq_sum_chains _ ν lam
  rw [Finset.sum_congr rfl hexp, ← Finset.sum_product']
  -- Restrict to the pairs `(E, ρ)` for which every step is `IsVStripOn` and `E` is bounded by
  -- `lam`.
  let goodPair (p : RevTab n μ × (Fin (m + 1) → YoungDiagram)) : Prop :=
    (∀ j : Fin m, IsVStripOn n (colSetOfTab n μ p.1 j) (p.2 j.castSucc) (p.2 j.succ)) ∧
    ∀ j : Fin m, (p.1.e 0 j.val, j.val) ∈ lam
  let allPairs := (revTabs n μ) ×ˢ (diagChains m ν lam)
  rw [← Finset.sum_subset (Finset.filter_subset goodPair allPairs)]
  · -- Bijection between `allPairs.filter goodPair` and `S` (`Valid μ ν lam`).
    let toFilling (p : RevTab n μ × (Fin (m + 1) → YoungDiagram)) : Filling :=
      ⟨p.1.e, fun k t => if hk : k < m then (p.2 ⟨k, Nat.lt_succ_of_lt hk⟩).rowLen t else lam.rowLen t⟩
    refine Finset.sum_bij (fun p _ => toFilling p) ?_ ?_ ?_ ?_
    · -- Maps into `S`
      intro ⟨E, ρ⟩ hp
      obtain ⟨hmem, hvstrip, hbound⟩ := Finset.mem_filter.mp hp
      obtain ⟨h0, hl, hmono⟩ := mem_diagChains.mp (Finset.mem_product.mp hmem).2
      rw [hS]
      refine ⟨⟨E.empty, E.rows, E.cols, fun j hj =>
        hbound ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp hj⟩⟩, ?_, ?_, ?_, ?_⟩
      · intro t
        dsimp only [toFilling]
        split_ifs with h0m
        · exact congrArg (fun d : YoungDiagram => d.rowLen t) h0
        · have hm0 : m = 0 := by omega
          have heq : (0 : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hm0])
          rw [← h0, heq, hl]
      · intro k t hk
        dsimp only [toFilling]
        rw [dite_eq_right_iff.mpr fun h => (not_lt.mpr hk h).elim]
      · intro k t
        dsimp only [toFilling]
        split_ifs with hk
        · exact (ρ ⟨k, Nat.lt_succ_of_lt hk⟩).rowLen_anti t (t + 1) (Nat.le_succ t)
        · exact lam.rowLen_anti t (t + 1) (Nat.le_succ t)
      · intro j t
        dsimp only [toFilling]
        by_cases hj : j < m
        · have hstep := hvstrip ⟨j, hj⟩
          have hr_next : (if h : j + 1 < m then (ρ ⟨j + 1, Nat.lt_succ_of_lt h⟩).rowLen t else lam.rowLen t) =
              (ρ (⟨j, hj⟩ : Fin m).succ).rowLen t := by
            split_ifs with h1
            · rfl
            · have hlast : (⟨j, hj⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp; omega)
              exact congrArg (fun d : YoungDiagram => d.rowLen t) (hl.symm.trans (congrArg ρ hlast.symm))
          have hr_cur : (ρ ⟨j, Nat.lt_succ_of_lt hj⟩).rowLen t =
              (ρ (⟨j, hj⟩ : Fin m).castSucc).rowLen t := rfl
          rw [dite_eq_left_of_eq_true (eq_true hj), hr_next, hr_cur]
          have hle := rowLen_le_of_le hstep.1 t
          have hle1 := hstep.2.1 t
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl heq.symm
          · right
            dsimp only at hle hle1 hlt
            refine ⟨by omega, ?_⟩
            obtain ⟨htn, htmem⟩ := hstep.2.2 t hlt
            obtain ⟨r, _, hr_eq⟩ := Finset.mem_image.mp htmem
            exact ⟨r.1, YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp r.2), congrArg Fin.val hr_eq⟩
        · left
          rw [dite_eq_right_iff.mpr (fun h => (hj (by omega)).elim),
            dite_eq_right_iff.mpr (fun h => (hj h).elim)]
    · -- Injectivity
      intro ⟨E₁, ρ₁⟩ hp₁ ⟨E₂, ρ₂⟩ hp₂ heq
      have hmem₁ := (Finset.mem_filter.mp hp₁).1
      have hmem₂ := (Finset.mem_filter.mp hp₂).1
      have hE : E₁ = E₂ := RevTab.ext (congrArg Filling.e heq)
      have hρ : ρ₁ = ρ₂ := by
        funext ⟨k, hk⟩
        by_cases hkm : k < m
        · apply YoungDiagram.ext; ext ⟨t, c⟩
          simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
          have hrt := congrFun (congrFun (congrArg Filling.r heq) k) t
          simp only [toFilling, hkm, ↓reduceDIte] at hrt
          rw [hrt]
        · have hk_eq : (⟨k, hk⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
          have h1 := (mem_diagChains.mp (Finset.mem_product.mp hmem₁).2).2.1
          have h2 := (mem_diagChains.mp (Finset.mem_product.mp hmem₂).2).2.1
          exact (congrArg ρ₁ hk_eq).trans (h1.trans (h2.symm.trans (congrArg ρ₂ hk_eq.symm)))
      exact Prod.ext hE hρ
    · -- Surjectivity
      intro T hT
      have hv := (hS T).mp hT
      let E : RevTab n μ :=
        { e := T.e
          empty := hv.empty
          rows := hv.rows
          cols := hv.cols
          lt_n := fun a j ha => by
            have hbc := hv.bound_cell ha
            have hmem : (T.e a j, 0) ∈ lam :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_le_of_lt (Nat.zero_le j) hbc)
            exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hmem) hlam }
      let ρ : Fin (m + 1) → YoungDiagram := fun k =>
        ⟨lam.cells.filter fun c => c.2 < T.r k.val c.1, by
          intro x y hle hx
          simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
          refine ⟨lam.isLowerSet hle hx.1, ?_⟩
          have hpart : ∀ a b, a ≤ b → T.r k.val b ≤ T.r k.val a := by
            intro a b hab
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih => exact le_trans (hv.part k.val b) ih
          exact lt_of_le_of_lt hle.2 (lt_of_lt_of_le hx.2 (hpart y.1 x.1 hle.1))⟩
      have hρ_row : ∀ (k : Fin (m + 1)) (t : ℕ), (ρ k).rowLen t = T.r k.val t := by
        intro k t
        have hiff : ∀ c, c < (ρ k).rowLen t ↔ c < T.r k.val t := by
          intro c
          rw [← YoungDiagram.mem_iff_lt_rowLen]
          change (t, c) ∈ lam.cells.filter (fun p => p.2 < T.r k.val p.1) ↔ c < T.r k.val t
          rw [Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
          exact ⟨fun h => h.2, fun hc => ⟨lt_of_lt_of_le hc (hv.le k.val t), hc⟩⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact lt_irrefl _ ((hiff _).mpr h)
        · exact lt_irrefl _ ((hiff _).mp h)
      have hρ_ch : ρ ∈ diagChains m ν lam := by
        rw [mem_diagChains]
        refine ⟨YoungDiagram.ext (Finset.ext fun ⟨t, c⟩ => by
            simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hρ_row, Fin.val_zero, hv.start]),
          YoungDiagram.ext (Finset.ext fun ⟨t, c⟩ => by
            simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hρ_row, Fin.val_last,
              hv.finish m t le_rfl]),
          fun j c hc => ?_⟩
        rw [YoungDiagram.mem_iff_lt_rowLen, hρ_row] at hc ⊢
        simp only [Fin.val_succ, Fin.val_castSucc] at hc ⊢
        exact lt_of_lt_of_le hc (hv.mono c.1 (Nat.le_succ j.val))
      have hgood : goodPair (E, ρ) := by
        refine ⟨fun j => ⟨?_, fun t => ?_, fun t hlt => ?_⟩,
          fun j => hv.bound j.val (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)⟩
        · exact (mem_diagChains.mp hρ_ch).2.2 j
        · rw [hρ_row, hρ_row, Fin.val_succ, Fin.val_castSucc]
          rcases hv.step j.val t with h | ⟨h, _⟩ <;> omega
        · rw [hρ_row, hρ_row, Fin.val_succ, Fin.val_castSucc] at hlt
          rcases hv.step j.val t with h | ⟨_, a, ha, he⟩
          · omega
          · refine ⟨by rw [← he]; exact E.lt_n a j.val ha, Finset.mem_image.mpr
              ⟨⟨a, Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp ha)⟩,
                Finset.mem_attach _ _, Fin.ext he⟩⟩
      refine ⟨(E, ρ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_revTabs E, hρ_ch⟩, hgood⟩, ?_⟩
      cases T with | mk Te Tr =>
        apply congrArg (Filling.mk Te)
        funext k t
        dsimp only [toFilling]
        split_ifs with hkm
        · exact hρ_row ⟨k, Nat.lt_succ_of_lt hkm⟩ t
        · exact (hv.finish k t (not_lt.mp hkm)).symm
    · -- The weights agree.
      intro ⟨E, ρ⟩ hp
      obtain ⟨hmem, hvstrip, _⟩ := Finset.mem_filter.mp hp
      have hhl := (mem_diagChains.mp (Finset.mem_product.mp hmem).2).2.1
      have hstep_r : ∀ (j : Fin m) (t : ℕ),
          (toFilling (E, ρ)).r j.val t = (ρ j.castSucc).rowLen t ∧
          (toFilling (E, ρ)).r (j.val + 1) t = (ρ j.succ).rowLen t := by
        intro j t
        refine ⟨by
            dsimp only [toFilling]
            rw [dite_eq_left_of_eq_true (eq_true j.isLt)]
            rfl, ?_⟩
        dsimp only [toFilling]
        split_ifs with h1
        · rfl
        · have hlast : j.succ = Fin.last m := Fin.ext (by simp; omega)
          exact congrArg (fun d : YoungDiagram => d.rowLen t) (hhl.symm.trans (congrArg ρ hlast.symm))
      -- Compare the product over the columns with the product over `loose μ (toFilling (E, ρ))`.
      have hcol_wt : ∀ j : Fin m,
          colWeight z (fun k => z (k - (j.val : ℤ))) n (colSetOfTab n μ E j) (ρ j.castSucc) (ρ j.succ) =
          ∏ b ∈ (loose μ (toFilling (E, ρ))).filter (fun b => b.2 = j.val),
            (z (((toFilling (E, ρ)).e b.1 b.2 : ℤ) + 1 - (toFilling (E, ρ)).r b.2 ((toFilling (E, ρ)).e b.1 b.2)) -
              z (((toFilling (E, ρ)).e b.1 b.2 : ℤ) + 1 - b.2 + b.1)) := by
        intro j
        unfold colWeight
        rw [ite_eq_left_iff.mpr fun h => (h (hvstrip j)).elim]
        symm
        refine Finset.prod_bij
          (fun b hb => ⟨E.e b.1 j.val, E.lt_n b.1 j.val (by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
            have h2 := (Finset.mem_filter.mp hb).2
            rwa [← h2])⟩)
          (fun b hb => by
            obtain ⟨hlb, hbj⟩ := Finset.mem_filter.mp hb
            obtain ⟨hbm, hfree⟩ := Finset.mem_filter.mp hlb
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_image.mpr ⟨⟨b.1, Finset.mem_range.mpr
              (YoungDiagram.mem_iff_lt_colLen.mp (hbj ▸ hbm))⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
            change (toFilling (E, ρ)).r (b.2 + 1) (E.e b.1 b.2) = (toFilling (E, ρ)).r b.2 (E.e b.1 b.2) at hfree
            rw [hbj, (hstep_r j _).1, (hstep_r j _).2] at hfree
            exact hfree)
          (fun b₁ hb₁ b₂ hb₂ heq => by
            have hj1 := (Finset.mem_filter.mp hb₁).2
            have hj2 := (Finset.mem_filter.mp hb₂).2
            have hm1 : (b₁.1, j.val) ∈ μ := hj1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
            have hm2 : (b₂.1, j.val) ∈ μ := hj2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
            have hv' : E.e b₁.1 j.val = E.e b₂.1 j.val := congrArg Fin.val heq
            apply Prod.ext _ (hj1.trans hj2.symm)
            rcases lt_trichotomy b₁.1 b₂.1 with h | h | h
            · exfalso; have := E.cols b₁.1 b₂.1 j.val h hm2; omega
            · exact h
            · exfalso; have := E.cols b₂.1 b₁.1 j.val h hm1; omega)
          (fun u hu => by
            obtain ⟨huS, hufree⟩ := Finset.mem_filter.mp hu
            obtain ⟨⟨a, ha⟩, _, hua⟩ := Finset.mem_image.mp huS
            have ham : (a, j.val) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp ha)
            have hua' : E.e a j.val = u.val := congrArg Fin.val hua
            refine ⟨(a, j.val), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ham, ?_⟩, rfl⟩,
              Fin.ext hua'⟩
            change (toFilling (E, ρ)).r (j.val + 1) (E.e a j.val) = (toFilling (E, ρ)).r j.val (E.e a j.val)
            rw [(hstep_r j _).1, (hstep_r j _).2, hua']
            exact hufree)
          (fun ⟨a, k⟩ hb => by
            have hbj : k = j.val := (Finset.mem_filter.mp hb).2
            subst hbj
            have hbm : (a, j.val) ∈ μ := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
            dsimp only
            rw [(hstep_r j _).1, card_filter_gt_colSetOfTab E j a hbm]
            congr 2; ring)
      simp_rw [hcol_wt]
      rw [← Finset.prod_biUnion]
      · congr 1; ext ⟨a, k⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, hmem, rfl⟩; exact hmem
        · intro hmem
          have hk : k < m := YoungDiagram.mem_iff_lt_rowLen.mp
            (μ.up_left_mem (Nat.zero_le a) le_rfl (Finset.mem_filter.mp hmem).1)
          exact ⟨⟨k, hk⟩, hmem, rfl⟩
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun b h1 h2 =>
          hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  · -- The pairs `(E, ρ) ∈ allPairs` that do not satisfy `goodPair` have weight zero.
    intro ⟨E, ρ⟩ hp hnot
    simp only [Finset.mem_filter, not_and] at hnot
    have hnot_good := hnot hp
    by_cases hv : ∀ j : Fin m, IsVStripOn n (colSetOfTab n μ E j) (ρ j.castSucc) (ρ j.succ)
    · -- All steps are vertical strips, so `E` is not bounded by `lam`. By `unbounded_reach` some
      -- unbarred entry has `ρ_k(E(a, k)) + a = k`.
      have hbad : ¬ ∀ (j : Fin m) (a : ℕ), (a, j.val) ∈ μ →
          (ρ j.succ).rowLen (E.e a j.val) = (ρ j.castSucc).rowLen (E.e a j.val) →
          (ρ j.castSucc).rowLen (E.e a j.val) + a ≠ j.val := by
        intro hnz
        apply hnot_good
        refine ⟨hv, fun j => ?_⟩
        have hreach := unbounded_reach E ρ hv hnz j 0 (YoungDiagram.mem_iff_lt_rowLen.mpr j.isLt)
        have hch := (Finset.mem_product.mp hp).2
        have hle_lam : (ρ j.succ).rowLen (E.e 0 j.val) ≤ lam.rowLen (E.e 0 j.val) :=
          rowLen_le_of_le (mem_midDiags.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hch).1) j.succ)).2 _
        dsimp only
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      push Not at hbad
      obtain ⟨j, a, ha, hfree, heq_idx⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold colWeight
      rw [ite_eq_left_iff.mpr fun h => (h (hv j)).elim]
      let u : Fin n := ⟨E.e a j.val, E.lt_n a j.val ha⟩
      refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨⟨a, Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp ha)⟩,
          Finset.mem_attach _ _, rfl⟩, hfree⟩) ?_
      rw [card_filter_gt_colSetOfTab E j a ha]
      have hidx : ((u.val : ℤ) + 1 - ((ρ j.castSucc).rowLen u.val : ℤ)) =
          ((u.val : ℤ) + 1 + (a : ℤ) - (j.val : ℤ)) := by
        dsimp only [u]; omega
      rw [hidx, sub_self]
    · push Not at hv
      obtain ⟨j, hj⟩ := hv
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold colWeight
      exact ite_eq_right_iff.mpr fun h => (hj h).elim

/-- For `b = 0` the double Schur polynomial `s_ρ(x‖b)` is the Schur polynomial of `ρ` in `n`
variables. -/
theorem facSchurTab_zero_eq_toPoly_schur (n : ℕ) (ρ : YoungDiagram) (hρ : ρ.length ≤ n) :
    facSchurTab (fun _ => (0 : ℚ)) n ρ = SymFun.toPoly n (SymFun.schur ρ) := by
  have hfacPow0 : ∀ (x : MvPolynomial (Fin n) ℚ) (m : ℕ),
      facPow (fun _ => (0 : MvPolynomial (Fin n) ℚ)) n x m = x ^ m := by
    intro x m; unfold facPow; simp [Finset.prod_const, Finset.card_range]
  have hdet0 : ∀ τ : YoungDiagram,
      facSchurDet (fun _ => (0 : ℚ)) n τ =
        SchurFacts.alt n (fun j : Fin n => τ.rowLen j.val + (n - 1 - j.val)) := by
    intro τ; unfold facSchurDet SchurFacts.alt; congr 1
    apply Matrix.ext; intro i j
    simp only [Matrix.of_apply, map_zero, hfacPow0]
    congr 1; have := j.isLt; omega
  have hvd_eq : vandermondePoly (K := ℚ) n = SchurFacts.alt n (fun j : Fin n => n - 1 - j.val) := by
    have hbot_len : (⊥ : YoungDiagram).length ≤ n := by
      by_contra h; push Not at h
      exact YoungDiagram.notMem_bot (0, 0) (YoungDiagram.mem_iff_lt_colLen.mpr (by change 0 < (⊥ : YoungDiagram).length; omega))
    have hbot := vandermonde_mul_facSchurTab n (fun _ => (0 : ℚ)) ⊥ hbot_len
    have htab_bot : facSchurTab (fun _ => (0 : ℚ)) n ⊥ = 1 := by
      unfold facSchurTab
      have hsingle : revTabs n ⊥ =
          {⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ h => (YoungDiagram.notMem_bot _ h).elim,
            fun _ _ _ _ h => (YoungDiagram.notMem_bot _ h).elim,
            fun _ _ h => (YoungDiagram.notMem_bot _ h).elim⟩} := by
        ext E; simp only [mem_revTabs, Finset.mem_singleton, true_iff]
        apply RevTab.ext; funext a j; exact E.empty a j (YoungDiagram.notMem_bot _)
      rw [hsingle, Finset.sum_singleton]
      simp
    rw [htab_bot, mul_one, hdet0] at hbot
    simpa [SchurFacts.rowLen_bot] using hbot
  apply mul_left_cancel₀ (vandermondePoly_ne_zero (K := ℚ) n)
  rw [vandermonde_mul_facSchurTab n (fun _ => (0 : ℚ)) ρ hρ, hdet0,
    SchurFacts.macdonald1995_i_eq_3_1_bialternant ρ hρ, ← hvd_eq, mul_comm]

/-- The set of diagrams of size at most `d` with at most `n` rows. -/
def candDiags (n d : ℕ) : Finset YoungDiagram :=
  ((Finset.powerset ((Finset.range n) ×ˢ (Finset.range d))).image fun (s : Finset (ℕ × ℕ)) =>
    if h : IsLowerSet (s : Set (ℕ × ℕ)) then ⟨s, h⟩ else ⊥).filter
      fun ρ => ρ.size ≤ d ∧ ρ.length ≤ n

/-- The elements of `candDiags n d` are the diagrams of size at most `d` with at most `n` rows. -/
theorem mem_candDiags {n d : ℕ} {ρ : YoungDiagram} :
    ρ ∈ candDiags n d ↔ ρ.size ≤ d ∧ ρ.length ≤ n := by
  simp only [candDiags, Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
  constructor
  · exact fun h => h.2
  · rintro ⟨hsz, hlen⟩
    refine ⟨⟨ρ.cells, ?_, ?_⟩, hsz, hlen⟩
    · intro ⟨i, j⟩ hij
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      have hi : i < n := lt_of_lt_of_le
        (YoungDiagram.mem_iff_lt_colLen.mp (ρ.up_left_mem le_rfl (Nat.zero_le j) hij)) hlen
      have hj_row : j < ρ.rowLen 0 :=
        lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hij) (ρ.rowLen_anti 0 i (Nat.zero_le i))
      have hrow_sz : ρ.rowLen 0 ≤ ρ.size := by
        have hsub : (Finset.range (ρ.rowLen 0)).image (fun c => (0, c)) ⊆ ρ.cells := by
          intro x hx
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
          exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_range] at hcard
        exact hcard
      exact ⟨hi, lt_of_lt_of_le hj_row (le_trans hrow_sz hsz)⟩
    · simp [ρ.isLowerSet]

/-- The sum `unboundedLR a b n μ ν lam` is zero for `|lam| > |μ| + |ν|`, since every bar adds one
box. -/
theorem unboundedLR_eq_zero_of_size_gt {K : Type*} [CommRing K] (a b : ℤ → K) {n : ℕ}
    {μ ν lam : YoungDiagram} (hgt : μ.size + ν.size < lam.size) :
    unboundedLR a b n μ ν lam = 0 := by
  unfold unboundedLR
  refine Finset.sum_eq_zero fun E _ => ?_
  rw [opListComp_ofFn_eq_sum_chains]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  by_contra hnz
  have hv : ∀ j : Fin (μ.rowLen 0),
      IsVStripOn n (colSetOfTab n μ E j) (ρ j.castSucc) (ρ j.succ) := fun j => by
    by_contra hnot
    apply hnz
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    unfold colWeight; exact ite_eq_right_iff.mpr fun h => (hnot h).elim
  have hstep_sz : ∀ j : Fin (μ.rowLen 0),
      (ρ j.succ).size ≤ (ρ j.castSucc).size + μ.colLen j.val := by
    intro j
    have hvj := hv j
    have hdiff : ((ρ j.succ).cells \ (ρ j.castSucc).cells).card ≤ (colSetOfTab n μ E j).card := by
      have hinj : ∀ c₁ ∈ (ρ j.succ).cells \ (ρ j.castSucc).cells,
          ∀ c₂ ∈ (ρ j.succ).cells \ (ρ j.castSucc).cells, c₁.1 = c₂.1 → c₁ = c₂ := by
        intro c₁ hc₁ c₂ hc₂ hr
        obtain ⟨h1s, h1n⟩ := Finset.mem_sdiff.mp hc₁
        obtain ⟨h2s, h2n⟩ := Finset.mem_sdiff.mp hc₂
        have h1a := YoungDiagram.mem_iff_lt_rowLen.mp h1s
        have h1b : (ρ j.castSucc).rowLen c₁.1 ≤ c₁.2 :=
          not_lt.mp fun h => h1n (YoungDiagram.mem_iff_lt_rowLen.mpr h)
        have h2a := YoungDiagram.mem_iff_lt_rowLen.mp h2s
        have h2b : (ρ j.castSucc).rowLen c₂.1 ≤ c₂.2 :=
          not_lt.mp fun h => h2n (YoungDiagram.mem_iff_lt_rowLen.mpr h)
        have hbd1 := hvj.2.1 c₁.1
        have hbd2 := hvj.2.1 c₂.1
        exact Prod.ext hr (by rw [hr] at h1a h1b hbd1; omega)
      have hsub : ((ρ j.succ).cells \ (ρ j.castSucc).cells).image Prod.fst ⊆
          (colSetOfTab n μ E j).image Fin.val := by
        intro r hr
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hcs, hcn⟩ := Finset.mem_sdiff.mp hc
        have hlt : (ρ j.castSucc).rowLen c.1 < (ρ j.succ).rowLen c.1 :=
          lt_of_le_of_lt (not_lt.mp fun h => hcn (YoungDiagram.mem_iff_lt_rowLen.mpr h))
            (YoungDiagram.mem_iff_lt_rowLen.mp hcs)
        obtain ⟨hrn, hrmem⟩ := hvj.2.2 c.1 hlt
        exact Finset.mem_image.mpr ⟨⟨c.1, hrn⟩, hrmem, rfl⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ h => hinj c₁ hc₁ c₂ hc₂ h),
        Finset.card_image_of_injective _ Fin.val_injective] at h1
      exact h1
    rw [card_colSetOfTab] at hdiff
    have hcard := Finset.card_sdiff_of_subset (show (ρ j.castSucc).cells ⊆ (ρ j.succ).cells from hvj.1)
    have hle := Finset.card_le_card (show (ρ j.castSucc).cells ⊆ (ρ j.succ).cells from hvj.1)
    unfold YoungDiagram.size at *
    omega
  have hsum_step : ∀ k (hk : k ≤ μ.rowLen 0),
      (ρ ⟨k, Nat.lt_succ_of_le hk⟩).size ≤ (ρ 0).size + ∑ i ∈ Finset.range k, μ.colLen i := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep_sz ⟨k, hk⟩
      have hcs : (⟨k, hk⟩ : Fin (μ.rowLen 0)).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := rfl
      have hsc : (⟨k, hk⟩ : Fin (μ.rowLen 0)).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hcs, hsc] at h2
      dsimp only at h1 h2
      omega
  have htot := hsum_step (μ.rowLen 0) le_rfl
  obtain ⟨h0, hl, _⟩ := mem_diagChains.mp hρ
  have hlast : (⟨μ.rowLen 0, Nat.lt_succ_self _⟩ : Fin (μ.rowLen 0 + 1)) = Fin.last (μ.rowLen 0) := rfl
  rw [hlast, hl, h0] at htot
  have hμ_sz : ∑ i ∈ Finset.range (μ.rowLen 0), μ.colLen i = μ.size := by
    have hbi : μ.cells = (Finset.range (μ.rowLen 0)).biUnion fun j =>
        (Finset.range (μ.colLen j)).image fun i => (i, j) := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      constructor
      · intro h
        exact ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le i) le_rfl h),
          i, YoungDiagram.mem_iff_lt_colLen.mp h, rfl⟩
      · rintro ⟨_, _, i', hi', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact YoungDiagram.mem_iff_lt_colLen.mpr hi'
    unfold YoungDiagram.size
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_range]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun c h1 h2 => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hpair⟩ := Finset.mem_image.mp h2
        exact hne (Prod.mk.inj hpair).2.symm
  rw [hμ_sz] at htot
  omega

/-- For `a = b = 0` the sum `unboundedLR` is zero unless `|lam| = |μ| + |ν|`. The hypotheses `hS`
and `hbal` describe the barred tableaux in `Valid μ ν lam`, and `ShiftedMolev.lean` proves them. -/
theorem unboundedLR_zero_eq_zero_of_size_ne {n : ℕ} {μ ν lam : YoungDiagram}
    (hlam : lam.length ≤ n) (hne : lam.size ≠ μ.size + ν.size)
    (S : Finset Filling) (hS : ∀ T, T ∈ S ↔ Valid μ ν lam T)
    (hbal : ∀ T, Valid μ ν lam T → μ.size + ν.size = lam.size + (loose μ T).card) :
    unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν lam = 0 := by
  rw [unboundedLR_eq_sum_valid (fun _ => (0 : ℚ)) hlam S hS]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hb := hbal T ((hS T).mp hT)
  have hpos : 0 < (loose μ T).card := by omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  exact Finset.prod_eq_zero hc (sub_self _)

/-- **Schur coefficients.** For `a = b = 0` and `|lam| = |μ| + |ν|`, the sum `unboundedLR` is the
Littlewood–Richardson coefficient of `μ`, `ν` and `lam`. The number `n` of variables is at least the
number of rows of each diagram and at least `|μ| + |ν|`. The hypotheses `hfin` and `hbal` describe
the barred tableaux in `Valid μ ν ρ`, and `ShiftedMolev.lean` proves them. -/
theorem unboundedLR_zero_eq_lrCoeff {n : ℕ} {μ ν lam : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (hlam : lam.length ≤ n)
    (hn_deg : μ.size + ν.size ≤ n) (hd : μ.size + ν.size = lam.size)
    (hfin : ∀ ρ : YoungDiagram, ∃ S : Finset Filling, ∀ T, T ∈ S ↔ Valid μ ν ρ T)
    (hbal : ∀ ρ T, Valid μ ν ρ T → μ.size + ν.size = ρ.size + (loose μ T).card) :
    unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν lam = _root_.lrCoeff μ ν lam := by
  let d := μ.size + ν.size
  -- Step 1: over `ParamF`, the product of two double Schur polynomials is a sum over
  -- `candDiags n d`.
  have hF : facSchurTab genA n μ * facSchurTab genA n ν =
      ∑ ρ ∈ candDiags n d, C (unboundedLR genA genA n μ ν ρ) * facSchurTab genA n ρ := by
    rw [doubleLRCoeff_spec n μ ν hμ hν genA genA, Finsupp.sum]
    have hsub_supp : (doubleLRCoeff n μ ν hμ hν genA genA).support ⊆ candDiags n d := by
      intro ρ hρ
      have hlen := doubleLRCoeff_support_length n μ ν hμ hν genA genA hρ
      rw [mem_candDiags]
      refine ⟨?_, hlen⟩
      by_contra hgt; push Not at hgt
      have h0 : doubleLRCoeff n μ ν hμ hν genA genA ρ = 0 := by
        rw [← unboundedLR_eq_doubleLRCoeff genA hμ hν hlen]
        exact unboundedLR_eq_zero_of_size_gt genA genA hgt
      exact Finsupp.mem_support_iff.mp hρ h0
    rw [Finset.sum_subset hsub_supp (fun ρ _ hnot => by
      rw [Finsupp.notMem_support_iff.mp hnot, map_zero, zero_mul])]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hlen := (mem_candDiags.mp hρ).2
    rw [unboundedLR_eq_doubleLRCoeff genA hμ hν hlen]
  -- Step 2: the same identity holds over `ParamR`.
  have hR : facSchurTab genAR n μ * facSchurTab genAR n ν =
      ∑ ρ ∈ candDiags n d, C (unboundedLR genAR genAR n μ ν ρ) * facSchurTab genAR n ρ := by
    apply MvPolynomial.map_injective (algebraMap ParamR ParamF) (IsFractionRing.injective ParamR ParamF)
    rw [map_mul, map_facSchurTab, map_facSchurTab, map_sum, algebraMap_genAR, hF]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [map_mul, MvPolynomial.map_C, map_facSchurTab, algebraMap_genAR,
      map_unboundedLR (algebraMap ParamR ParamF), algebraMap_genAR]
  -- Step 3: set all variables of `ParamR` to zero.
  let ev0 : ParamR →+* ℚ := MvPolynomial.eval (fun _ : ℤ ⊕ ℤ => (0 : ℚ))
  have hev0 : ev0 ∘ genAR = fun _ => (0 : ℚ) := by funext k; simp [ev0, genAR]
  have hQ : facSchurTab (fun _ => (0 : ℚ)) n μ * facSchurTab (fun _ => (0 : ℚ)) n ν =
      ∑ ρ ∈ candDiags n d,
        C (unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν ρ) *
          facSchurTab (fun _ => (0 : ℚ)) n ρ := by
    have := congrArg (MvPolynomial.map ev0) hR
    rw [map_mul, map_facSchurTab, map_facSchurTab, map_sum, hev0] at this
    rw [this]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [map_mul, MvPolynomial.map_C, map_facSchurTab, hev0, map_unboundedLR ev0, hev0]
  -- Step 4: only the terms of size `d` remain, and `facSchurTab 0 n` is a Schur polynomial.
  let S_d := (candDiags n d).filter fun ρ => ρ.size = d
  have hQ' : SymFun.toPoly n (SymFun.schur μ * SymFun.schur ν : SymFun ℚ) =
      SymFun.toPoly n (∑ ρ ∈ S_d,
        unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν ρ • (SymFun.schur ρ : SymFun ℚ)) := by
    rw [map_mul, ← facSchurTab_zero_eq_toPoly_schur n μ hμ, ← facSchurTab_zero_eq_toPoly_schur n ν hν, hQ]
    rw [map_sum, ← Finset.sum_subset (Finset.filter_subset (fun ρ => ρ.size = d) (candDiags n d))]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hlen := (mem_candDiags.mp (Finset.mem_filter.mp hρ).1).2
      rw [map_smul, MvPolynomial.smul_eq_C_mul, facSchurTab_zero_eq_toPoly_schur n ρ hlen]
    · intro ρ hρ hnot
      have hne : ρ.size ≠ d := by
        simp only [Finset.mem_filter] at hnot
        exact fun h => hnot ⟨hρ, h⟩
      obtain ⟨Sρ, hSρ⟩ := hfin ρ
      rw [unboundedLR_zero_eq_zero_of_size_ne (mem_candDiags.mp hρ).2 hne Sρ hSρ (hbal ρ),
        map_zero, zero_mul]
  -- Step 5: since `d ≤ n`, the identity holds for symmetric functions.
  have hhom_lhs : SymFun.IsHomogeneous (SymFun.schur μ * SymFun.schur ν : SymFun ℚ) d :=
    MvPolynomial.IsWeightedHomogeneous.mul (SymFun.isHomogeneous_schur μ) (SymFun.isHomogeneous_schur ν)
  have hhom_rhs : SymFun.IsHomogeneous
      (∑ ρ ∈ S_d, unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν ρ • (SymFun.schur ρ : SymFun ℚ)) d := by
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun ρ hρ => ?_
    have hsz : ρ.size = d := (Finset.mem_filter.mp hρ).2
    rw [← hsz, MvPolynomial.smul_eq_C_mul]
    exact MvPolynomial.IsWeightedHomogeneous.C_mul (SymFun.isHomogeneous_schur ρ) _
  have hsym : (SymFun.schur μ * SymFun.schur ν : SymFun ℚ) =
      ∑ ρ ∈ S_d, unboundedLR (fun _ => (0 : ℚ)) (fun _ => 0) n μ ν ρ • SymFun.schur ρ :=
    SymFun.toPoly_injective_of_homogeneous hn_deg hhom_lhs hhom_rhs hQ'
  -- Step 6: take the Hall pairing with `SymFun.schur lam`.
  rw [lrCoeff_eq_hallForm, hsym]
  have hhall_sum : ∀ (U : Finset YoungDiagram) (c : YoungDiagram → ℚ),
      SymFun.hallForm (∑ ρ ∈ U, c ρ • SymFun.schur ρ) (SymFun.schur lam) =
        ∑ ρ ∈ U, c ρ * SymFun.hallForm (SymFun.schur ρ) (SymFun.schur lam) := by
    intro U c
    rw [SymFun.hallForm, SymFun.diagForm_comm, SchurFacts.diagForm_sum_smul_right']
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [SymFun.diagForm_comm, SymFun.hallForm]
  rw [hhall_sum]
  have hlam_mem : lam ∈ S_d :=
    Finset.mem_filter.mpr ⟨mem_candDiags.mpr ⟨by omega, hlam⟩, hd.symm⟩
  rw [Finset.sum_eq_single lam]
  · rw [SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal, ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
  · intro ρ _ hne
    rw [SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal, ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero]
  · intro h; exact (h hlam_mem).elim

end ShiftedJack.Molev.Proof
