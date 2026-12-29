import StanleyConj.DolegaSeries
import StanleyConj.UnionFKHaiman
import StanleyConj.ShiftedMacExistence

/-!
# Dołęga's Macdonald cumulants and Conjecture 1.2

This file defines the normalized Macdonald cumulant of a finite family of partitions and states
Conjecture 1.2 of Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, §1.2, (2), (4) and pp. 2–4, https://arxiv.org/pdf/1707.02656v2#page=2. The
conjecture says that every Schur coefficient of the cumulant is a polynomial in q and t with
nonnegative integer coefficients.

It then proves the last step of §6 of `notes/macdonald_cumulants/schur_positivity.md`. A relative
resolution of a Schur multiplicity whose endpoints have the characters of the products of modified
Macdonald functions gives such a polynomial, namely the generating function of the dimensions of the
last cokernel.
-/

namespace Dolega
noncomputable section
open Classical Finset SymFun UnionCorr MacCongruence.ShiftedInterp

variable {ι : Type}

/-- The sums of the row lengths over a set of inputs decrease weakly with the row index. -/
theorem rowSum_antitone (shapes : ι → YoungDiagram) (B : Finset ι) :
    Antitone (fun j => ∑ i ∈ B, (shapes i).rowLen j) :=
  fun _ _ h => sum_le_sum fun i _ => (shapes i).rowLen_anti _ _ h

/-- The rowwise sum of the inputs in B, Dołęga's ⊕ (§1.2.1, p. 2), padding shorter diagrams with
empty rows. Row 0 is the bottom row. The cutoff is the largest height of an input in B. -/
def rowSum (shapes : ι → YoungDiagram) (B : Finset ι) : YoungDiagram :=
  ydOfAntitone (fun j => ∑ i ∈ B, (shapes i).rowLen j)
    (rowSum_antitone shapes B)
    (B.sup fun i => (shapes i).length)

/-- Every row of the sum has length the sum of the lengths of that row in the inputs. -/
theorem rowLen_rowSum (shapes : ι → YoungDiagram) (B : Finset ι) (j : ℕ) :
    (rowSum shapes B).rowLen j = ∑ i ∈ B, (shapes i).rowLen j := by
  unfold rowSum
  by_cases h : j < B.sup (fun i => (shapes i).length)
  · exact rowLen_ydOfAntitone h
  rw [YoungDiagram.rowLen_eq_zero_of_length_le ((length_ydOfAntitone_le _ _ _).trans
    (le_of_not_gt h))]
  exact (sum_eq_zero fun i hi => YoungDiagram.rowLen_eq_zero_of_length_le
    ((le_sup (f := fun i => (shapes i).length) hi).trans (le_of_not_gt h))).symm

/-- The size of the rowwise sum is the total size of the inputs. -/
theorem size_rowSum (shapes : ι → YoungDiagram) (B : Finset ι) :
    (rowSum shapes B).size = ∑ i ∈ B, (shapes i).size := by
  rw [rowSum, size_ydOfAntitone, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [YoungDiagram.size_eq_sum_rowLen]
  exact (sum_subset (range_subset_range.mpr (le_sup (f := fun i => (shapes i).length) hi)) fun j _ hj =>
    YoungDiagram.rowLen_eq_zero_of_length_le (le_of_not_gt (mt mem_range.mpr hj))).symm

/-- The modified Macdonald function of Haiman, *Hilbert schemes, polygraphs, and the Macdonald
positivity conjecture*, arXiv:math/0010246v2, §2.1, (3), p. 5,
https://arxiv.org/pdf/math/0010246v2#page=5. For P monic at (q,t⁻¹) this is H̃ at (q,t). The
exponent `legSum lam` is n(λ), and `haimanPi` divides the power sum pₖ by 1 − t⁻ᵏ. -/
def modified (P : YoungDiagram → SymFun QQt) (lam : YoungDiagram) : SymFun QQt :=
  macT ^ legSum lam • haimanPi (macJ macQ macT⁻¹ P lam)

variable [Fintype ι]

/-- The inputs in the block B of the set partition π. -/
def block (π : Setoid ι) (B : Quotient π) : Finset ι :=
  univ.filter fun i => Quotient.mk π i = B

/-- The sizes of the rowwise sums of all blocks add up to the total size of the inputs. -/
theorem sum_size_blocks (shapes : ι → YoungDiagram) (π : Setoid ι) :
    ∑ B : Quotient π, (rowSum shapes (block π B)).size = ∑ i, (shapes i).size := by
  simp_rw [size_rowSum, block]
  exact sum_fiberwise_of_maps_to (fun i _ => mem_univ (Quotient.mk π i)) _

variable (P : YoungDiagram → SymFun QQt) (shapes : ι → YoungDiagram)

/-- The product over the blocks of π in Dołęga's (2). In the geometry it is the characteristic of
the fibre at the origin of the algebra (3) for π. -/
def endpoint (π : Setoid ι) : SymFun QQt :=
  ∏ B : Quotient π, modified P (rowSum shapes (block π B))

/-- The normalized Macdonald cumulant of Dołęga, arXiv:1707.02656v2, (2) and (4), pp. 3–4. For P
monic at (q,t⁻¹) it is written in the original parameters q and t. -/
def cumulant : SymFun QQt :=
  ((macQ - 1) ^ (Fintype.card ι - 1))⁻¹ •
    ∑ π : Setoid ι, (weight (blocks π) : QQt) • endpoint P shapes π

/-- The Schur coefficient of the cumulant at μ, computed with the Hall inner product. -/
def kostka (μ : YoungDiagram) : QQt := hallForm (cumulant P shapes) (schur μ)

/-- Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, Conjecture 1.2, p. 4, https://arxiv.org/pdf/1707.02656v2#page=4. Every Schur
coefficient of the normalized cumulant of one or more partitions is a polynomial in q and t with
nonnegative integer coefficients. The family P is the monic Macdonald family at (q,t⁻¹), as in
Haiman's definition of H̃. The proof is in `StanleyConj.DolegaEndpointsFinal`. -/
def dolega_1707_02656v2_conj_1_2_macdonald_positivity : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT⁻¹ P →
    ∀ (r : ℕ), 0 < r → ∀ (shapes : Fin r → YoungDiagram) (μ : YoungDiagram),
      ∃ p : MvPolynomial (Fin 2) ℕ, MvPolynomial.aeval ![macQ, macT] p = kostka P shapes μ

/-- The Schur coefficient of the cumulant is the corresponding sum of Schur coefficients over the
set partitions. -/
theorem kostka_eq_sum (μ : YoungDiagram) :
    kostka P shapes μ = ((macQ - 1) ^ (Fintype.card ι - 1))⁻¹ *
      ∑ π : Setoid ι, (weight (blocks π) : QQt) * hallForm (endpoint P shapes π) (schur μ) := by
  unfold kostka cumulant hallForm
  rw [diagForm_comm, diagForm_smul_right, diagForm_comm, diagForm_sum_smul_left]

/-- The polynomials f are the Schur coefficients at μ of the products over the blocks. By (4) of the
note they are also the numerators of the endpoint series. -/
def EndpointCharacter (μ : YoungDiagram) (f : Setoid ι → MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ π, MvPolynomial.aeval ![macQ, macT] (f π) = hallForm (endpoint P shapes π) (schur μ)

/-- The Schur coefficient of the cumulant is the generating function of the dimensions of the last
cokernel. The sign and the power of q − 1 are deduced from the resolution. -/
theorem kostka_eq_top [Nonempty ι] (μ : YoungDiagram)
    {f : Setoid ι → MvPolynomial (Fin 2) ℤ} (hf : EndpointCharacter P shapes μ f)
    (R : RelativeResolution f) :
    ∃ p : MvPolynomial (Fin 2) ℕ, (∀ b, MvPolynomial.coeff b p = R.top b) ∧
      MvPolynomial.aeval ![macQ, macT] p = kostka P shapes μ := by
  obtain ⟨p, hp, h⟩ := R.exists_quotient
  refine ⟨p, hp, ?_⟩
  have hq : macQ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using macQ_pow_ne_one (r := 1) Nat.zero_lt_one)
  have hmap : MvPolynomial.aeval ![macQ, macT] (MvPolynomial.map (Nat.castRingHom ℤ) p) =
      MvPolynomial.aeval ![macQ, macT] p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
    rfl
  have he := congrArg (MvPolynomial.aeval ![macQ, macT]) h
  rw [map_sum, map_mul, map_pow, map_sub, MvPolynomial.aeval_X, map_one, hmap] at he
  unfold EndpointCharacter at hf
  simp only [map_zsmul] at he
  simp only [zsmul_eq_mul, hf, Matrix.cons_val_zero] at he
  rw [kostka_eq_sum, he, inv_mul_cancel_left₀ (pow_ne_zero _ hq)]

/-- The hypothesis that some polynomials f are the endpoint coefficients at μ and have a relative
resolution. -/
def HasGeometricResolution (μ : YoungDiagram) : Prop :=
  ∃ f, EndpointCharacter P shapes μ f ∧ Nonempty (RelativeResolution f)

/-- The conjecture follows if every tuple of shapes and every Schur label has such a resolution. -/
theorem dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_resolutions
    (h : ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT⁻¹ P →
      ∀ (r : ℕ), 0 < r → ∀ (shapes : Fin r → YoungDiagram) (μ : YoungDiagram),
        HasGeometricResolution P shapes μ) :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity := by
  intro P hP r hr shapes μ
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨f, hf, ⟨R⟩⟩ := h P hP r hr shapes μ
  obtain ⟨p, _, he⟩ := kostka_eq_top P shapes μ hf R
  exact ⟨p, he⟩

end
end Dolega
