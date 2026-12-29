import StanleyConj.GenKTTAlternating
import StanleyConj.GenKTTNormalization
import StanleyConj.SmoothHornDilation
import StanleyConj.SmoothHornInduction

/-!
# Repetition of rows in Geometric KTT

We treat “A proper fraction gives only smooth factors” in §5 of
`notes/geometric_ktt/horn_separation.md`.
A row multiset union of `m` copies multiplies all column heights by `m`. After
transposition this is horizontal stretching. A positive repetition of a triple
of LR coefficient one has coefficient one by `StanleySmooth.Horn.one_dilate`.
The smoothness theorem then computes the Zariski tangent dimension.

Suppose that the rows of a triple `U` are divided between `A` and `B` and that the same
proper fraction of every column height goes to `B`. This proportionality is a hypothesis
here. We write the fraction in lowest terms and divide the column heights of `U` by its
denominator. This gives a triple `C` such that `U`, `A` and `B` are repetitions of `C`.
The proof that `C` has multiplicity one uses the bound (6) and requires the restriction
hypotheses of §4.

The proof uses two published theorems, which are proved in `SmoothHornDilation.lean`
and `SmoothHornSupport.lean`. Knutson, Tao and Woodward, *The honeycomb model of
GL(n) tensor products II*, [arXiv:math/0107011v2](https://arxiv.org/pdf/math/0107011v2),
§6.1, p. 26, prove preservation of multiplicity one under positive stretching.
Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*,
[arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3), Theorems 11–12,
pp. 14–15, gives the Horn criterion. We apply it at a common rank to descend
positivity from the stretched triple.
-/

namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn YoungDiagram
open scoped TensorProduct

noncomputable section

/-- At a supported triple, `e(T)` of §2 of `horn_separation.md` is the Zariski
tangent dimension of the reduced union correspondence at the monomial point. -/
def Triple.tangentDim (T : Triple) : ℕ :=
  Module.finrank ℂ (WGA.tanAt (unionIdeal T.1 T.2.1 T.2.2) 0)

/-- Each diagram of `U` is the multiset union of `m` copies of the rows of the
corresponding diagram of `C`. Column heights count the rows reaching each column. -/
structure RowRepetition (U C : Triple) (m : ℕ) : Prop where
  /-- The first input has `m` copies of each row. -/
  mu : ∀ j, U.1.colLen j = m * C.1.colLen j
  /-- The second input has `m` copies of each row. -/
  nu : ∀ j, U.2.1.colLen j = m * C.2.1.colLen j
  /-- The output has `m` copies of each row. -/
  lam : ∀ j, U.2.2.colLen j = m * C.2.2.colLen j

variable {U A B C : Triple} {m p q : ℕ}

/-- A smooth tangent cone of dimension `d` at a point of the correspondence gives
a Zariski tangent space of dimension `d` in the same chart. -/
theorem Triple.tangentDim_of_smoothAtDim {T : Triple} {d : ℕ} (hon : T.OnU)
    (hs : SmoothAtDim T d) : T.tangentDim = d := by
  obtain ⟨W, hdim, -, hI, -⟩ := exists_subspace_of_smoothAtDim hs
  rw [Triple.tangentDim, SmoothLag.tanAt_zero_eq hon W hI, hdim]

/-- A monomial triple of LR coefficient one has Zariski tangent dimension twice
the number of output boxes, including the cases with empty inputs. -/
theorem Triple.tangentDim_of_one {T : Triple} (hc : lrCoeff T.1 T.2.1 T.2.2 = 1) :
    T.tangentDim = 2 * T.2.2.size :=
  Triple.tangentDim_of_smoothAtDim (onUnion_of_one hc) (smoothAtDim_of_one hc)

/-- Multiplying column heights by `m` stretches the transposed diagram horizontally. -/
theorem transpose_eq_stretch_of_colLen_mul {ρ σ : YoungDiagram}
    (h : ∀ j, ρ.colLen j = m * σ.colLen j) : ρ.transpose = stretch m σ.transpose := by
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, rowLen_stretch, rowLen_transpose, h]

/-- Multiplying column heights by `m` is vertical dilation by `m` with width one. -/
theorem eq_dilate_of_colLen_mul {ρ σ : YoungDiagram} (h : ∀ j, ρ.colLen j = m * σ.colLen j) :
    ρ = dilate m 1 σ := by
  rw [dilate, ← transpose_eq_stretch_of_colLen_mul h, transpose_transpose]
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  simp only [mem_cells, mem_iff_lt_rowLen, rowLen_stretch, one_mul]

/-- The output of an `m`-fold repetition has `m` times as many boxes. -/
theorem RowRepetition.output_size (h : RowRepetition U C m) :
    U.2.2.size = m * C.2.2.size := by
  rw [eq_dilate_of_colLen_mul h.lam, size_dilate, one_mul]

/-- If `C` has multiplicity one, so does every positive repetition of `C`. This is the
stretching theorem of Knutson, Tao and Woodward after transposition, in the form
`StanleySmooth.Horn.one_dilate`. -/
theorem RowRepetition.lrCoeff_eq_one (h : RowRepetition U C m) (hm : 0 < m)
    (hc : lrCoeff C.1 C.2.1 C.2.2 = 1) : lrCoeff U.1 U.2.1 U.2.2 = 1 := by
  rw [eq_dilate_of_colLen_mul h.mu, eq_dilate_of_colLen_mul h.nu, eq_dilate_of_colLen_mul h.lam]
  exact one_dilate hm Nat.one_pos hc

/-- For a common summand of multiplicity one, the Zariski tangent dimension of
a positive repetition is twice the repeated output size. -/
theorem RowRepetition.tangentDim_eq (h : RowRepetition U C m) (hm : 0 < m)
    (hc : lrCoeff C.1 C.2.1 C.2.2 = 1) : U.tangentDim = 2 * (m * C.2.2.size) := by
  rw [Triple.tangentDim_of_one (h.lrCoeff_eq_one hm hc), h.output_size]

/-- Let `U`, `A` and `B` be repetitions of `C` with `p + q`, `p` and `q` copies, where `p`
and `q` are positive. If `C` has multiplicity one, the tangent dimension of `U` is the sum
of those of `A` and `B`. -/
theorem tangentDim_add_of_rowRepetition (hU : RowRepetition U C (p + q))
    (hA : RowRepetition A C p) (hB : RowRepetition B C q) (hp : 0 < p) (hq : 0 < q)
    (hc : lrCoeff C.1 C.2.1 C.2.2 = 1) : U.tangentDim = A.tangentDim + B.tangentDim := by
  rw [hU.tangentDim_eq (Nat.add_pos_left hp q) hc, hA.tangentDim_eq hp hc,
    hB.tangentDim_eq hq hc, Nat.add_mul, Nat.mul_add]

/-! ## Support under repetition -/

/-- A positive stretch reflects LR support. Use the same rank in both Horn tests,
and cancel the positive scale in the size equation and each width inequality. -/
private theorem positive_of_positive_stretch {μ ν lam : YoungDiagram} (hm : 0 < m)
    (hc : 0 < lrCoeff (stretch m μ) (stretch m ν) (stretch m lam)) :
    0 < lrCoeff μ ν lam := by
  have hs := (lrCoeff_ne_zero_size hc.ne').symm
  rw [size_stretch, size_stretch, size_stretch, ← Nat.mul_add] at hs
  let n := μ.length + ν.length + lam.length + 1
  have hn : 0 < n := by unfold n; omega
  have hμ : μ.length ≤ n := by unfold n; omega
  have hν : ν.length ≤ n := by unfold n; omega
  have hl : lam.length ≤ n := by unfold n; omega
  apply (horn_criterion hn hμ hν hl (Nat.mul_left_cancel hm hs)).mpr
  intro k α β γ hi
  have hw := (horn_criterion hn ((length_stretch_le m μ).trans hμ)
    ((length_stretch_le m ν).trans hν) ((length_stretch_le m lam).trans hl)
    (lrCoeff_ne_zero_size hc.ne').symm).mp hc hi
  rw [width_stretch, width_stretch, width_stretch, ← Nat.mul_add] at hw
  exact Nat.le_of_mul_le_mul_left hw hm

/-- A triple and any positive row repetition have the same LR support. This
supplies support of the common summand before applying the bound (6). -/
theorem RowRepetition.lrCoeff_pos_iff (h : RowRepetition U C m) (hm : 0 < m) :
    0 < lrCoeff U.1 U.2.1 U.2.2 ↔ 0 < lrCoeff C.1 C.2.1 C.2.2 := by
  rw [← gutschwager2011_sec_2_conjugation U.1 U.2.1 U.2.2,
    ← gutschwager2011_sec_2_conjugation C.1 C.2.1 C.2.2,
    transpose_eq_stretch_of_colLen_mul h.mu, transpose_eq_stretch_of_colLen_mul h.nu,
    transpose_eq_stretch_of_colLen_mul h.lam]
  exact ⟨positive_of_positive_stretch hm,
    fun hc => positive_stretch m (lrCoeff_ne_zero_size hc.ne').symm hc⟩

/-! ## A proportional split gives a common triple -/

/-- `U` is the row union of `A` and `B`, and `B` contains the fraction `a / d` of the
cells of every column of the three diagrams. The proportion is stated without division,
and `0 < a < d` is a separate hypothesis where it is needed. -/
structure ProportionalRowSplit (U A B : Triple) (a d : ℕ) : Prop where
  /-- Allocation of the first input. -/
  mu : ∀ j, U.1.colLen j = A.1.colLen j + B.1.colLen j ∧ d * B.1.colLen j = a * U.1.colLen j
  /-- Allocation of the second input. -/
  nu : ∀ j, U.2.1.colLen j = A.2.1.colLen j + B.2.1.colLen j ∧
    d * B.2.1.colLen j = a * U.2.1.colLen j
  /-- Allocation of the output. -/
  lam : ∀ j, U.2.2.colLen j = A.2.2.colLen j + B.2.2.colLen j ∧
    d * B.2.2.colLen j = a * U.2.2.colLen j

variable {a d : ℕ}

/-- For the two factors of `GenKTT`, only the proportions for the complementary
rows need to be checked. The column sums follow from the partition of the rows. -/
theorem proportionalRowSplit_of_subRowsCompl {μ ν lam : YoungDiagram} {I J K : Finset ℕ}
    (hμ : ∀ j, d * (subRowsCompl μ I).colLen j = a * μ.colLen j)
    (hν : ∀ j, d * (subRowsCompl ν J).colLen j = a * ν.colLen j)
    (hl : ∀ j, d * (subRowsCompl lam K).colLen j = a * lam.colLen j) :
    ProportionalRowSplit (μ, ν, lam) (fac1 μ ν lam I J K) (fac2 μ ν lam I J K) a d :=
  ⟨fun j => ⟨(colLen_subRows_add μ I j).symm, hμ j⟩,
   fun j => ⟨(colLen_subRows_add ν J j).symm, hν j⟩,
   fun j => ⟨(colLen_subRows_add lam K j).symm, hl j⟩⟩

/-- Reduce a proper fraction `a / d` to `q / (p + q)` with both parts positive. -/
private theorem reduce_proper_fraction (ha : 0 < a) (had : a < d) :
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p.Coprime q ∧ d * q = a * (p + q) := by
  let g := d.gcd a
  let n := d / g
  let q := a / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d ha
  have hd : g * n = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
  have hq : g * q = a := Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)
  have hpos : 0 < q := Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_zero, hq]; exact ha)
  have hlt : q < n := Nat.lt_of_mul_lt_mul_left (by rw [hq, hd]; exact had)
  refine ⟨n - q, q, Nat.sub_pos_of_lt hlt, hpos, ?_, ?_⟩
  · rw [← Nat.coprime_add_self_left, Nat.sub_add_cancel hlt.le]
    exact Nat.coprime_div_gcd_div_gcd hg
  · rw [Nat.sub_add_cancel hlt.le, ← hd, ← hq]
    ac_rfl

/-- Dividing the column heights by a positive integer, rounding down, preserves
their weakly decreasing order. Lean's division by zero gives the empty diagram. -/
private theorem exists_colLen_div (ρ : YoungDiagram) (n : ℕ) :
    ∃ σ : YoungDiagram, ∀ j, σ.colLen j = ρ.colLen j / n := by
  let f := fun i : Fin ρ.transpose.length => ρ.transpose.rowLen i / n
  have hf : Antitone f :=
    fun i j hij => Nat.div_le_div_right (ρ.transpose.rowLen_anti i j hij)
  refine ⟨(ofAntitone f hf).transpose, fun j => ?_⟩
  rw [colLen_transpose, ← rowLen_transpose ρ]
  by_cases hj : j < ρ.transpose.length
  · exact rowLen_ofAntitone f hf ⟨j, hj⟩
  · have h := Nat.le_of_not_lt hj
    rw [rowLen_eq_zero_of_length_le ((length_ofAntitone_le f hf).trans h),
      rowLen_eq_zero_of_length_le h, Nat.zero_div]

/-- For one diagram the reduced denominator divides every column height. The
quotient heights recover both parts with the same factors `p` and `q`. -/
private theorem exists_common_diagram {ρ α β : YoungDiagram} (hd : 0 < d)
    (hq : 0 < q) (hcop : p.Coprime q) (hfrac : d * q = a * (p + q))
    (h : ∀ j, ρ.colLen j = α.colLen j + β.colLen j ∧ d * β.colLen j = a * ρ.colLen j) :
    ∃ σ : YoungDiagram, (∀ j, ρ.colLen j = (p + q) * σ.colLen j) ∧
      (∀ j, α.colLen j = p * σ.colLen j) ∧ (∀ j, β.colLen j = q * σ.colLen j) := by
  obtain ⟨σ, hσ⟩ := exists_colLen_div ρ (p + q)
  have he (j : ℕ) : (p + q) * β.colLen j = q * ρ.colLen j := by
    apply Nat.mul_left_cancel hd
    rw [Nat.mul_left_comm d, (h j).2, ← Nat.mul_assoc d, hfrac]
    ac_rfl
  have hρ (j : ℕ) : ρ.colLen j = (p + q) * σ.colLen j := by
    rw [hσ]
    have hdvd : p + q ∣ ρ.colLen j :=
      (Nat.coprime_add_self_left.mpr hcop).dvd_of_dvd_mul_left ⟨β.colLen j, (he j).symm⟩
    exact (Nat.mul_div_cancel' hdvd).symm
  have hβ (j : ℕ) : β.colLen j = q * σ.colLen j := by
    apply Nat.mul_left_cancel (Nat.add_pos_right p hq)
    rw [he, hρ, Nat.mul_left_comm]
  refine ⟨σ, hρ, fun j => ?_, hβ⟩
  have hsum := hρ j
  rw [(h j).1, hβ, Nat.add_mul] at hsum
  exact Nat.add_right_cancel hsum

/-- A proper fraction in §5 gives a common triple on all three sides. The two
copy counts are coprime and the fraction assigned to `B` is `q / (p + q)`.
This construction requires neither a Horn hypothesis nor LR support. -/
theorem ProportionalRowSplit.exists_rowRepetition (h : ProportionalRowSplit U A B a d)
    (ha : 0 < a) (had : a < d) :
    ∃ (C : Triple) (p q : ℕ), 0 < p ∧ 0 < q ∧ p.Coprime q ∧ d * q = a * (p + q) ∧
      RowRepetition U C (p + q) ∧ RowRepetition A C p ∧ RowRepetition B C q := by
  obtain ⟨p, q, hp, hq, hcop, hfrac⟩ := reduce_proper_fraction ha had
  obtain ⟨μ, hμ, hμA, hμB⟩ := exists_common_diagram (ha.trans had) hq hcop hfrac h.mu
  obtain ⟨ν, hν, hνA, hνB⟩ := exists_common_diagram (ha.trans had) hq hcop hfrac h.nu
  obtain ⟨lam, hl, hlA, hlB⟩ := exists_common_diagram (ha.trans had) hq hcop hfrac h.lam
  exact ⟨(μ, ν, lam), p, q, hp, hq, hcop, hfrac,
    ⟨hμ, hν, hl⟩, ⟨hμA, hνA, hlA⟩, ⟨hμB, hνB, hlB⟩⟩

/-- If the parent is supported, so are the common triple and both parts of the
proper split. No assumption on their LR multiplicities is needed. -/
theorem ProportionalRowSplit.exists_supported_rowRepetition (h : ProportionalRowSplit U A B a d)
    (ha : 0 < a) (had : a < d) (hu : 0 < lrCoeff U.1 U.2.1 U.2.2) :
    ∃ (C : Triple) (p q : ℕ), 0 < p ∧ 0 < q ∧ RowRepetition U C (p + q) ∧
      RowRepetition A C p ∧ RowRepetition B C q ∧ 0 < lrCoeff C.1 C.2.1 C.2.2 ∧
      0 < lrCoeff A.1 A.2.1 A.2.2 ∧ 0 < lrCoeff B.1 B.2.1 B.2.2 := by
  obtain ⟨C, p, q, hp, hq, -, -, hU, hA, hB⟩ := h.exists_rowRepetition ha had
  have hc := (hU.lrCoeff_pos_iff (Nat.add_pos_left hp q)).mp hu
  exact ⟨C, p, q, hp, hq, hU, hA, hB, hc, (hA.lrCoeff_pos_iff hp).mpr hc,
    (hB.lrCoeff_pos_iff hq).mpr hc⟩

/-! ## Applying the global restriction to one local split -/

/-- In §5 the global triple `T` factors into `X` and `Y`, while `U` denotes one of the
smaller triples in (5), locally divided into `A` and `B`. Given positive copy counts
and support of `U`, the restrictions of §4 for the common summand `C` and ordinary
LR factorization of `T` imply that this local split preserves tangent dimensions.
The dimension identifications and maps of (8) concern `T, X, Y, C`. We do not require
LR factorization of `U` as an input. -/
theorem tangentDim_add_of_common_summand
    (hU : RowRepetition U C (p + q)) (hA : RowRepetition A C p) (hB : RowRepetition B C q)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < lrCoeff U.1 U.2.1 U.2.2)
    {T X Y : Triple} {H_T H_Y H_X H_C : Type*}
    [AddCommGroup H_T] [Module ℂ H_T]
    [AddCommGroup H_Y] [Module ℂ H_Y] [FiniteDimensional ℂ H_Y]
    [AddCommGroup H_X] [Module ℂ H_X] [FiniteDimensional ℂ H_X]
    [AddCommGroup H_C] [Module ℂ H_C] [FiniteDimensional ℂ H_C]
    (r : H_T →ₗ[ℂ] H_Y ⊗[ℂ] H_X) (pY : H_Y →ₗ[ℂ] H_C) (pX : H_X →ₗ[ℂ] H_C)
    (hr : Function.Injective r) (hY : Function.Surjective pY) (hX : Function.Surjective pX)
    (hflip : ∀ x, TensorProduct.comm ℂ H_C H_C (TensorProduct.map pY pX (r x)) =
      TensorProduct.map pY pX (r x))
    (hdT : lrCoeff T.1 T.2.1 T.2.2 = (Module.finrank ℂ H_T : ℚ))
    (hdX : lrCoeff X.1 X.2.1 X.2.2 = (Module.finrank ℂ H_X : ℚ))
    (hdY : lrCoeff Y.1 Y.2.1 Y.2.2 = (Module.finrank ℂ H_Y : ℚ))
    (hdC : lrCoeff C.1 C.2.1 C.2.2 = (Module.finrank ℂ H_C : ℚ))
    (heq : lrCoeff T.1 T.2.1 T.2.2 =
      lrCoeff X.1 X.2.1 X.2.2 * lrCoeff Y.1 Y.2.1 Y.2.2) :
    U.tangentDim = A.tangentDim + B.tangentDim := by
  have hpos := (hU.lrCoeff_pos_iff (Nat.add_pos_left hp q)).mp hu
  have hc := lrCoeff_common_summand_eq_one r pY pX hr hY hX hflip hdT hdX hdY hdC heq hpos
  exact tangentDim_add_of_rowRepetition hU hA hB hp hq hc

end

end UnionCorr.KTT
