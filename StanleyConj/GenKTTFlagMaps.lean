import StanleyConj.GenKTTFlagDiagonal

/-!
# From incidence tests to the common summand bound

This module constructs the maps required by the common summand bound (6) of
`notes/geometric_ktt/horn_separation.md`, §4, from the flag determinants. The spaces are the spans
`flagSpan` of the determinants. The hypotheses are the following.

* The four determinant spaces have the dimensions given by the Schur coefficients
  (`FlagDimension`).
* The splitting of the parent has the incidence property `FlagSplit.preservesTests`.
* The two remainders of the common summand have transverse pairs of bases.

The restriction maps, their injectivity and surjectivity, and the symmetry on the common summand
follow from `GenKTTFlip` and `GenKTTFlagDiagonal`. The result is a `RestrictionData`, to which
`GenKTTRegrouping` applies the alternating-square bound.
-/

noncomputable section
namespace UnionCorr.KTT
open StanleySmooth.Horn.Flags Module
open scoped TensorProduct

variable {ι α β γ δ ε κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  [Fintype ε] [DecidableEq ε]
  {P : Pattern ι κ} {Q : Pattern α κ} {R : Pattern β κ}
  {S : Pattern γ κ} {Q₀ : Pattern δ κ} {R₀ : Pattern ε κ}

/-- The statement that the determinant space `flagSpan t` of the pattern `P` has dimension the
Schur coefficient of `T`, given by a lower and an upper bound. The equality is
`FlagDimension.eq`. -/
structure FlagDimension (T : Triple) (t : FlagOrder P) : Prop where
  /-- The lower bound: a diagonal family with as many pairs as the Schur coefficient, as in
  Belkale's Section 3.5. -/
  diagonal : ∃ d : ℕ, (d : ℚ) = T.multiplicity ∧ FlagDiagonal P d
  /-- The upper bound: the dimension of the determinant space is at most the Schur coefficient. -/
  upper : (finrank ℂ (flagSpan t) : ℚ) ≤ T.multiplicity

/-- The Schur coefficient of `T` equals the dimension of the determinant space. -/
theorem FlagDimension.eq {T : Triple} {t : FlagOrder P} (h : FlagDimension T t) :
    T.multiplicity = (finrank ℂ (flagSpan t) : ℚ) := by
  obtain ⟨d,hd,hD⟩ := h.diagonal
  refine le_antisymm ?_ h.upper
  rw [← hd]
  exact_mod_cast hD.le_finrank t

/-- **Restriction maps for a common summand.** Let the rows of `T` be split between `Y` and `X`,
and let the rows of `Y` and `X` be split between a common triple `C` and the two remainders. The
patterns `P`, `Q`, `R` and `S` belong to `T`, `Y`, `X` and `C`, and `Q₀` and `R₀` to the
remainders. Suppose the four determinant spaces have the dimensions given by the Schur
coefficients, the splitting of `T` has the incidence property, and both remainders have transverse
pairs of bases. Then the maps and identities of `RestrictionData T X Y C` exist. The blocks may
have unequal sizes. -/
theorem restrictionData_of_flags {T X Y C : Triple}
    (D : FlagSplit P Q R) (DY : FlagSplit Q S Q₀) (DX : FlagSplit R S R₀)
    (t : FlagOrder P) (y : FlagOrder Q) (x : FlagOrder R)
    (c : FlagOrder S) (y₀ : FlagOrder Q₀) (x₀ : FlagOrder R₀)
    (ht : FlagDimension T t) (hy : FlagDimension Y y)
    (hx : FlagDimension X x) (hc : FlagDimension C c)
    (hi : D.preservesTests) (hY : Realized Q₀) (hX : Realized R₀) :
    Nonempty (RestrictionData T X Y C) := by
  obtain ⟨d,hd,hD⟩ := ht.diagonal
  obtain ⟨F,hF⟩ := DY.exists_restrictAt_surjective y c y₀ hY
  obtain ⟨G,hG⟩ := DX.exists_restrictAt_surjective x c x₀ hX
  have hl : finrank ℂ (flagSpan t) ≤ d := by
    have h := ht.upper
    rw [← hd] at h
    exact_mod_cast h
  exact ⟨{
    parent := flagSpan t
    left := flagSpan x
    right := flagSpan y
    common := flagSpan c
    r := D.restrict t y x
    pX := DX.restrictAt x c x₀ G
    pY := DY.restrictAt y c y₀ F
    inj := D.restrict_injective t y x hi hD hl
    ontoX := hG
    ontoY := hF
    flip := flagRestriction_flip D DY DX t y x c y₀ x₀ F G
    dimT := ht.eq
    dimX := hx.eq
    dimY := hy.eq
    dimC := hc.eq }⟩

end UnionCorr.KTT
