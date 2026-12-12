import StanleyConj.SmoothHornLabels
import StanleyConj.StanleySmoothS

/-!
# Rectangular dilation and Littlewood–Richardson multiplicities

The two-block argument of §2 of `notes/smoothness_horn_resolvent.md`
(11 December 2026) uses positive horizontal and vertical dilations. We distinguish
stretching a multiplicity-one triple from preserving positivity.
-/

noncomputable section
namespace UnionCorr.StanleySmooth.Horn

open YoungDiagram Flags
variable {μ ν lam ρ : YoungDiagram} {p q r w : ℕ}

/-- **Cited theorem.** Transposing all three diagrams preserves the
Littlewood–Richardson coefficient.

**Source.** Christian Gutschwager, *Generalised Stretched Littlewood-Richardson
Coefficients*, [arXiv:0904.4778v3](https://arxiv.org/pdf/0904.4778v3),
§2, p. 3, conjugation symmetry before Theorem 2.1. The versioned PDF
was checked on 11 December 2026. This passage states the equality as a
known symmetry without proof. The source's `c(λ; μ, ν)` puts the output first and
is the integer multiplicity that `lrCoeff μ ν lam` reads in ℚ. -/
theorem gutschwager2011_sec_2_conjugation (μ ν lam : YoungDiagram) :
    lrCoeff μ.transpose ν.transpose lam.transpose = lrCoeff μ ν lam := by
  sorry

/-- **Cited theorem.** Every positive integral stretch of a polynomial
tensor product multiplicity of one has multiplicity one.

**Source.** Allen Knutson, Terence Tao and Christopher Woodward,
*The honeycomb model of GL(n) tensor products II: Puzzles determine facets
of the Littlewood-Richardson cone*, [arXiv:math/0107011v2](https://arxiv.org/pdf/math/0107011v2),
§6.1, p. 26, the statement and proof of Fulton's conjecture. Checked the
statement and the start of the proof in the versioned PDF on 11 December
2026. Use the polynomial weights `μ, ν, lam` padded to any common positive
rank at least their lengths. Their stretched weights have parts given by
`rowLen_stretch`. Tensor product multiplicities are the Schur coefficients
by the character identity in William Fulton, *Eigenvalues, invariant
factors, highest weights, and Schubert calculus*, [arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3),
§6.2, p. 22, immediately before Proposition 3, checked the same day.
The project takes these integer coefficients in ℚ. -/
theorem knutson_tao_woodward2004_sec_6_1_stretch (hp : 0 < p)
    (hc : lrCoeff μ ν lam = 1) :
    lrCoeff (stretch p μ) (stretch p ν) (stretch p lam) = 1 := by
  sorry

/-- Scaling all widths preserves positivity by scaling every inequality
in the Horn criterion. The rank need only bound the three lengths. -/
theorem positive_stretch (p : ℕ) (hs : lam.size = μ.size + ν.size)
    (hc : 0 < lrCoeff μ ν lam) :
    0 < lrCoeff (stretch p μ) (stretch p ν) (stretch p lam) := by
  let n := μ.length + ν.length + lam.length + 1
  have hn : 0 < n := by unfold n; omega
  have hm : μ.length ≤ n := by unfold n; omega
  have hv : ν.length ≤ n := by unfold n; omega
  have hl : lam.length ≤ n := by unfold n; omega
  apply (horn_criterion hn ((length_stretch_le _ _).trans hm)
    ((length_stretch_le _ _).trans hv) ((length_stretch_le _ _).trans hl)
    (by simp only [size_stretch, hs, Nat.mul_add])).mpr
  intro k α β γ hi
  rw [width_stretch, width_stretch, width_stretch, ← Nat.mul_add]
  exact Nat.mul_le_mul_left p ((horn_criterion hn hm hv hl hs).mp hc hi)

/-- Dilation replaces each cell by a rectangle of height `p` and width `q`. -/
def dilate (p q : ℕ) (ρ : YoungDiagram) : YoungDiagram :=
  stretch q (stretch p ρ.transpose).transpose

/-- Each original box contributes the area of the dilation rectangle. -/
theorem size_dilate (p q : ℕ) (ρ : YoungDiagram) :
    (dilate p q ρ).size = q * (p * ρ.size) := by
  simp only [dilate, size_stretch, size_transpose]

/-- Dividing both indices by the respective positive factors recovers
the original diagram. -/
theorem mem_dilate (hp : 0 < p) (hq : 0 < q) {i j : ℕ} :
    (i,j) ∈ dilate p q ρ ↔ (i / p, j / q) ∈ ρ := by
  rw [dilate, mem_iff_lt_rowLen, rowLen_stretch, Nat.mul_comm,
    ← Nat.div_lt_iff_lt_mul hq, ← mem_iff_lt_rowLen, mem_transpose, Prod.swap_prod_mk,
    mem_iff_lt_rowLen, rowLen_stretch, Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hp,
    ← mem_iff_lt_rowLen, mem_transpose, Prod.swap_prod_mk]

/-- The two directions of a rectangular dilation are exchanged by transposition. -/
theorem transpose_dilate (hp : 0 < p) (hq : 0 < q) (ρ : YoungDiagram) :
    (dilate p q ρ).transpose = dilate q p ρ.transpose := by
  apply YoungDiagram.ext
  ext ⟨i,j⟩
  simp only [mem_cells, mem_transpose, Prod.swap_prod_mk, mem_dilate hp hq,
    mem_dilate hq hp]

/-- An ambient rectangle containing a diagram can be dilated with it. -/
theorem fits_dilate (p q : ℕ) (h : Fits r w ρ) :
    Fits (p*r) (q*w) (dilate p q ρ) := by
  constructor
  · apply (length_stretch_le _ _).trans
    rw [length, colLen_transpose, rowLen_stretch, rowLen_transpose]
    exact Nat.mul_le_mul_left p h.1
  · rw [dilate, rowLen_stretch, rowLen_transpose]
    apply Nat.mul_le_mul_left
    apply (length_stretch_le p ρ.transpose).trans
    rw [length, colLen_transpose]
    exact h.2

/-- Containment in the output bounds both dimensions of the inputs. -/
theorem fits_of_le (h : μ ≤ lam) (hl : Fits r w lam) : Fits r w μ := by
  refine ⟨(length_le_of_le h).trans hl.1, le_trans ?_ hl.2⟩
  by_contra! he
  exact (lt_irrefl _) (mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr he)))

/-- At a positive triple the membership theorem gives containment.
Consequently the input flags can use the output rectangle. -/
theorem fits_of_positive (hs : lam.size = μ.size + ν.size)
    (hc : 0 < lrCoeff μ ν lam) (hl : Fits r w lam) : Fits r w μ ∧ Fits r w ν := by
  obtain ⟨hm, hv⟩ := Isospectral.diagrams_le_of_onUnion hs (onUnion_of_lrCoeff hs hc.ne')
  exact ⟨fits_of_le hm hl, fits_of_le hv hl⟩

/-- Apply the stretching theorem in both directions. -/
theorem one_dilate (hp : 0 < p) (hq : 0 < q) (hc : lrCoeff μ ν lam = 1) :
    lrCoeff (dilate p q μ) (dilate p q ν) (dilate p q lam) = 1 := by
  apply knutson_tao_woodward2004_sec_6_1_stretch hq
  rw [gutschwager2011_sec_2_conjugation]
  exact knutson_tao_woodward2004_sec_6_1_stretch hp
    (by rw [gutschwager2011_sec_2_conjugation, hc])

end UnionCorr.StanleySmooth.Horn
