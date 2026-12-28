import StanleyConj.GenKTTFlagIncidence

/-!
# Upper bound for the dimension of the determinant span

We prove `FlagSpanUpper`: the determinants of `notes/geometric_ktt/horn_separation.md`, §4, span a
space of dimension at most the Schur coefficient. The cited theorem of `SmoothHornSections`
describes when Belkale's invariant sections vanish. For the restriction maps we also need that the
values of these sections are the determinants of the flag equations. This is the published input
stated here. The bound for box patterns is deduced from it.
-/

noncomputable section
namespace UnionCorr.KTT
open Module StanleySmooth.Horn.Flags

/-- **Cited theorem.** For each quotient flag, the determinant of the
square system defining Belkale's Hom space is the evaluation of an
invariant section. The invariant space has dimension the intersection
number. This statement concerns the section values, in addition to the
zero locus used in `belkale_0511664v1_sec_3_5_sections`.

**Source.** P. Belkale, *Geometric proof of a conjecture of Fulton*,
[Adv. Math. 216 (2007), 346–357](https://doi.org/10.1016/j.aim.2007.05.013),
[arXiv:math/0511664v1](https://arxiv.org/pdf/math/0511664v1),
Section 2.3, Definition 2.4 (2.2), pp. 3–4, (3.1)–(3.2), p. 5, and
Section 3.5, p. 6. Checked the map conditions, invariant section
space and determinant description in the PDF on 27 December 2026.
Section 3.5 summarizes the construction attributed there to [I].
We use that account. For the intersection number see W. Fulton,
*Eigenvalues, invariant factors, highest weights, and Schubert calculus*,
[arXiv:math/9908012v3](https://arxiv.org/pdf/math/9908012v3), (21)–(23),
pp. 16–17 and Proposition 3, p. 22, checked the same day.

Set n = r + w and use the three partitions `schubertPart`, including
the rotated complement of the output. At source vector i the incidence
condition imposes one scalar equation for each of the first dᵢ target
covectors. The earlier vectors already satisfy these equations. Written
in the entries of the unknown linear map the row is the tensor of that
source vector with the target covector, exactly `coeffs`. The size identity
gives rw equations. The ordered bases trivialize the evaluation lines.
A change of equation order gives a fixed sign, absorbed in the section.
Choose coordinates on the space of sections of dimension d. Their
evaluations on all ordered source bases define the linear map below. -/
theorem belkale_0511664v1_sec_3_5_determinant_sections
    {r w : ℕ} {μ ν lam : YoungDiagram} (hr : 0 < r) (hw : 0 < w)
    (hm : Fits r w μ) (hn : Fits r w ν) (hl : Fits r w lam)
    (hs : lam.size = μ.size + ν.size) (hc : 0 < lrCoeff μ ν lam)
    (t : FlagOrder (schubert (Equiv.refl (Fin r)) (Equiv.refl (Fin w)) μ ν lam)) :
    ∃ d : ℕ, (d : ℚ) = lrCoeff μ ν lam ∧
      ∃ ev : (Fin d → ℂ) →ₗ[ℂ] (FlagBases (Fin r) → ℂ),
        ∀ G : FlagBases (Fin w), ∃ v : Fin d → ℂ,
          ∀ F : FlagBases (Fin r), ev v F = flagDet t F.val G.val := by
  sorry

/-- **The upper bound for the determinant space.** By the cited theorem, every determinant section
in the box convention lies in the image of a linear map from a space whose dimension is the Schur
coefficient. This bounds the dimension of their span. The linear map need not be injective. -/
theorem flagSpanUpper_holds : FlagSpanUpper := by
  intro T r w h hr hw
  unfold Triple.pattern
  rw [← schubert_eq]
  intro t
  obtain ⟨d,hd,ev,he⟩ := belkale_0511664v1_sec_3_5_determinant_sections hr hw
    h.fits.1 h.fits.2.1 h.fits.2.2 (lrCoeff_ne_zero_size h.positive.ne').symm h.positive t
  have hle : flagSpan t ≤ LinearMap.range ev := by
    rw [flagSpan, Submodule.span_le]
    rintro _ ⟨G,rfl⟩
    obtain ⟨v,hv⟩ := he G
    exact ⟨v,funext hv⟩
  have hd' : finrank ℂ (flagSpan t) ≤ d := by
    simpa using (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ev)
  rw [Triple.multiplicity, ← hd]
  exact_mod_cast hd'

end UnionCorr.KTT
