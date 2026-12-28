import StanleyConj.SmoothHornChart

/-!
# Selected row polynomials at a tight Horn inequality

Equation (4) in §3 of `notes/geometric_ktt/horn_separation.md` concerns motions of the columns of
the three diagrams. This module treats the case in which the output stays at its monomial ideal. It
proves that at a tight Horn inequality the next coefficients of the selected input row polynomials
sum to zero (`nextCoeff_of_tight`). `GenKTTColumnTests` applies this to motions of the input
columns. `GenKTTColumnBalance` treats motions of all three sets of columns.

The proof uses the rectangle projection of §1, Lemmas 1–2 of
`notes/stanley_8_5/smoothness_and_8_5.md` (11 December 2026), as in
`StanleySmooth.Horn.constraints_on_union`. There each input is translated as a whole. Here each
selected row may have its own polynomial, provided that all row relations come from one
specialization that sends the union ideal to zero.

In a row relation the outer variable is the ordinate, and its exponent is the row number, counted
from zero. The inner variable is the abscissa. The next coefficient of a product of monic linear
factors is the negative of the sum of the roots.
-/

namespace UnionCorr.KTT

open StanleySmooth.Horn Polynomial

variable {μ ν lam : YoungDiagram} {S : Type*} [CommRing S]

/-- Suppose that every polynomial vanishing on the tests vanishes in the selected output rectangles,
of widths `b j + 1`, and that the row relations specialize to powers of the ordinate times the
polynomials `f i` and `g i`. If the Littlewood–Richardson coefficient of the index partitions is
nonzero, the product of all `f i` and `g i` is divisible by `X` to the total width of the
rectangles. The proof factors the specialized numerator into this product and the Schur numerator.
The ring `S` may have zero divisors, because the index coefficient is a unit in it. -/
private theorem row_order_of_tests {k : ℕ} {R K : Type*} [CommRing R] [IsDomain R]
    [CharZero R] [Field K] (tests : Set (Tuple k R K)) (φ : R →+* S) (ι : ℚ →+* S)
    (α β γ : YoungDiagram) (hα : α.length ≤ k) (hβ : β.length ≤ k)
    (hγ : γ.length ≤ k) (hlr : lrCoeff α β γ ≠ 0)
    (b : Fin k → ℕ) (ht : Detects tests φ b (rows k γ))
    (F G : Fin k → Polynomial (Polynomial R)) (hv : ValidTests tests F G)
    (f g : Fin k → Polynomial S)
    (hf : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (F i) =
      Polynomial.monomial (rows k α i) (f i))
    (hg : ∀ i, Polynomial.map (Polynomial.mapRingHom φ) (G i) =
      Polynomial.monomial (rows k β i) (g i)) :
    X ^ (∑ j, (b j + 1)) ∣ (∏ i, f i) * ∏ i, g i := by
  obtain ⟨B, hΔ, hB⟩ := exists_numerator F G
  have hdvd := rectangular_divisibility tests φ b (rows k γ) ht F G hv B hΔ hB
  let π := project S b (rows k γ)
  let u := π (MvPolynomial.C (MvPolynomial.map ι (schurNumerator k α β)))
  refine selected_order (π.comp (scalars k S)) (fun j => π (MvPolynomial.X j)) b
    (project_X_pow b (rows k γ)) u ?_ _ ?_
  · intro z hz
    rw [RingHom.comp_apply] at hz
    exact project_detects ι b α β γ hγ hlr z hz
  · have hnum := map_numerator_of_rows (Polynomial.mapRingHom φ) (Polynomial.C.comp ι)
      α β hα hβ F G f g hf hg B hB
    rw [hnum, ← MvPolynomial.map_map] at hdvd
    rw [← specialize_factor b (rows k γ) (MvPolynomial.map ι (schurNumerator k α β))]
    exact hdvd

/-- Let `φ` be a specialization of the chart ring that sends the union ideal and all output
coordinates to zero. Suppose that it takes each selected input row relation to the power of the
ordinate given by the row number, times a polynomial in the abscissa. Assume the graph density
property and a positive Littlewood–Richardson coefficient of the index partitions (`Indices`). Then
the product of these polynomials is divisible by `X` to the selected output width. The polynomials
need not be monic, and their degrees are arbitrary. -/
theorem X_pow_width_dvd_rowProducts (hd : GraphDensity μ ν lam)
    (φ : Ambient μ ν lam →+* S) (ι : ℚ →+* S)
    (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ) (h0 : φ ∘ output μ ν lam = 0)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ)
    (f g : Fin k → Polynomial S)
    (hf : ∀ i, Polynomial.map (Polynomial.mapRingHom φ)
      (rowRelation μ (first μ ν lam) (rows k α i)) = Polynomial.monomial (rows k α i) (f i))
    (hg : ∀ i, Polynomial.map (Polynomial.mapRingHom φ)
      (rowRelation ν (second μ ν lam) (rows k β i)) = Polynomial.monomial (rows k β i) (g i)) :
    X ^ width k lam γ ∣ (∏ i, f i) * ∏ i, g i := by
  obtain ⟨hk, hn, hα, hβ, hγ, _, _, hK, hlr⟩ := h
  have hlam : (0, 0) ∈ lam.cells := YoungDiagram.mem_iff_lt_colLen.mpr (hk.trans hn)
  let b := fun j => lam.rowLen (rows k γ j) - 1
  have hpos (j : Fin k) : 0 < lam.rowLen (rows k γ j) :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (hK j))
  have hb (j : Fin k) : (rows k γ j, b j) ∈ lam :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.sub_lt (hpos j) Nat.one_pos)
  have hsum : ∑ j, (b j + 1) = width k lam γ :=
    Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hpos j)
  rw [← hsum]
  exact row_order_of_tests _ φ ι α β γ hα hβ hγ hlr.ne' b
    (detects_on_union hd φ hφ h0 hlam b _ hb) _ _
    (valid_row_tests μ ν lam (rows k α) (rows k β)) f g hf hg

/-- **The next coefficients at a tight Horn inequality, with fixed output.** Assume the hypotheses
of `X_pow_width_dvd_rowProducts`, and let the Horn inequality be an equality. Let each specialized
polynomial be monic of degree equal to the length of its row, which is zero for rows beyond the
diagram. Then the next coefficients of all selected input row polynomials sum to zero. This is the
input part of §3 (4) of `notes/geometric_ktt/horn_separation.md`. -/
theorem nextCoeff_of_tight (hd : GraphDensity μ ν lam)
    (φ : Ambient μ ν lam →+* S) (ι : ℚ →+* S)
    (hφ : unionIdeal μ ν lam ≤ RingHom.ker φ) (h0 : φ ∘ output μ ν lam = 0)
    {k : ℕ} {α β γ : YoungDiagram} (h : Indices k lam.length α β γ)
    (he : width k lam γ = width k μ α + width k ν β)
    (f g : Fin k → Polynomial S)
    (hf : ∀ i, Polynomial.map (Polynomial.mapRingHom φ)
      (rowRelation μ (first μ ν lam) (rows k α i)) = Polynomial.monomial (rows k α i) (f i))
    (hg : ∀ i, Polynomial.map (Polynomial.mapRingHom φ)
      (rowRelation ν (second μ ν lam) (rows k β i)) = Polynomial.monomial (rows k β i) (g i))
    (hmf : ∀ i, (f i).Monic) (hmg : ∀ i, (g i).Monic)
    (hdf : ∀ i, (f i).natDegree = μ.rowLen (rows k α i))
    (hdg : ∀ i, (g i).natDegree = ν.rowLen (rows k β i)) :
    (∑ i, (f i).nextCoeff) + ∑ i, (g i).nextCoeff = 0 := by
  nontriviality S
  have hdvd := X_pow_width_dvd_rowProducts hd φ ι hφ h0 h f g hf hg
  have hF := monic_prod_of_monic Finset.univ f (fun i _ => hmf i)
  have hG := monic_prod_of_monic Finset.univ g (fun i _ => hmg i)
  have hprod : (∏ i, f i) * ∏ i, g i = X ^ width k lam γ := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_X.pow _) (hF.mul hG) hdvd
    rw [hF.natDegree_mul hG, natDegree_prod_of_monic _ f (fun i _ => hmf i),
      natDegree_prod_of_monic _ g (fun i _ => hmg i), natDegree_X_pow, he]
    simp only [hdf, hdg, width, le_refl]
  have hX : (X : Polynomial S).nextCoeff = 0 := by
    simpa using nextCoeff_X_sub_C (0 : S)
  rw [← Monic.nextCoeff_prod Finset.univ f (fun i _ => hmf i),
    ← Monic.nextCoeff_prod Finset.univ g (fun i _ => hmg i), ← hF.nextCoeff_mul hG,
    hprod, monic_X.nextCoeff_pow, hX, smul_zero]

end UnionCorr.KTT
