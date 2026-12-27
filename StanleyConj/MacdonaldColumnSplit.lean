import StanleyConj.MWPairFormProof
import StanleyConj.WindowDefs

/-!
# The first-column coefficients of an ordered Macdonald triple

Our draft `column_lowering.md`, 16 December 2026, §§1–2 (2), (5)–(7). We use
the shifts of `MacdonaldOperator` and keep the individual summands in the
fraction field in the alphabet variables. The index j counts variables
assigned to the second input.

The relation below requires a finite expansion in the monic Macdonald
basis. We prove uniqueness here. The downstream modules
`MacdonaldColumnProduct`, `MacdonaldColumnTotal` and
`MacdonaldColumnSupport` prove the product rule, the scalar identity
for a given set of expansions and the sharp length bound. For each index separately
`MacdonaldColumnRegular` proves existence by division by the
Vandermonde. Its `columnCoefficient` gives a scalar for every j,
and `sum_columnCoefficient` proves the sum identity for all triples.
-/

noncomputable section
open MvPolynomial
namespace SymFun.ColumnSplit

/-- Polynomials in the n alphabet variables over the plane field. -/
abbrev Alphabet (n : ℕ) := MvPolynomial (Fin n) QQt

/-- The localization used for the crossing factors between disjoint blocks. -/
abbrev Localized (n : ℕ) := FractionRing (Alphabet n)

variable {n : ℕ}

/-- The coefficient a(J,I) from the column formula, for disjoint J and I. -/
def crossing (J I : Finset (Fin n)) : Localized n :=
  ∏ j ∈ J, ∏ i ∈ I,
    algebraMap (Alphabet n) (Localized n) (C macT * X j - X i) /
    algebraMap (Alphabet n) (Localized n) (X j - X i)

/-- Lower on B by applying the finite Macdonald operator D_B(1) and
dividing by the product of the B variables. The other variables are fixed. -/
def lower (B : Finset (Fin n)) (f : Alphabet n) : Localized n :=
  (∑ S ∈ B.powerset,
    algebraMap (Alphabet n) (Localized n)
      (C ((-1 : QQt)^S.card * macT^(S.card.choose 2)) * shiftOp macQ S f) *
    crossing S (B \ S)) /
  algebraMap (Alphabet n) (Localized n) (∏ i ∈ B, X i)

/-- Formula (5) for the jth part of the first-column lowering of a product.
The q-shift of the first input commutes with lowering on the complementary
block since their variable sets are disjoint. -/
def split (f g : Alphabet n) (j : ℕ) : Localized n :=
  ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
    crossing J Jᶜ * lower Jᶜ (shiftOp macQ J f) * lower J g

/-- Delete the leftmost column of the output in French coordinates. -/
def shortened (lam : YoungDiagram) : YoungDiagram :=
  (UnionCorr.Window.removeRow lam.transpose 0).transpose

/-- The possible j in (6), including the vanishing for inputs too long
for the alphabet. -/
def indices (μ ν lam : YoungDiagram) : Finset ℕ :=
  if μ.length ≤ lam.length ∧ ν.length ≤ lam.length then
    Finset.Icc (lam.length - μ.length) ν.length
  else ∅

/-- The alphabet expression F has a finite expansion in the monic basis.
The same linear combination in the stable basis has scalar product v
with the shortened output integral form. This is the functional in (5). -/
def HasValue (P : YoungDiagram → SymFun QQt) (lam : YoungDiagram)
    (F : Localized lam.length) (v : QQt) : Prop :=
  ∃ c : {ρ : YoungDiagram // ρ.length ≤ lam.length} →₀ QQt,
    algebraMap (Alphabet lam.length) (Localized lam.length)
      (Finsupp.linearCombination QQt (fun ρ => toPoly lam.length (P ρ.val)) c) = F ∧
    macForm macQ macT (Finsupp.linearCombination QQt (fun ρ => P ρ.val) c)
      (macJ macQ macT P (shortened lam)) = v

variable (P : YoungDiagram → SymFun QQt)

/-- The prescribed value G_{T,j} of (5). Expand the finite rational
expression in the P basis with at most n rows. Use the same coefficients
in the stable basis and take the scalar product with the shortened J.
Existence of such an expansion is required, even for the value zero. -/
def IsCoefficient (μ ν lam : YoungDiagram) (j : ℕ) (v : QQt) : Prop :=
  let n := lam.length
  HasValue P lam
    (split (toPoly n (macJ macQ macT P μ)) (toPoly n (macJ macQ macT P ν)) j) v

variable {P} {μ ν lam : YoungDiagram} {j : ℕ} {v w : QQt}

/-- The finite monic family is independent, so any two witnesses
give the same scalar even if F was presented as a rational expression. -/
theorem HasValue.unique {F : Localized lam.length} (hp : IsMacdonaldP macQ macT P)
    (h : HasValue P lam F v) (g : HasValue P lam F w) : v = w := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := g
  have he := IsFractionRing.injective (Alphabet lam.length) (Localized lam.length)
    (hc.trans hd.symm)
  rw [show c = d from linearIndependent_toPoly_P hp lam.length he]

/-- Independence of the finite monic family fixes each split coefficient
before any geometric section or positivity certificate is chosen. -/
theorem IsCoefficient.unique (hp : IsMacdonaldP macQ macT P)
    (hv : IsCoefficient P μ ν lam j v) (hw : IsCoefficient P μ ν lam j w) : v = w :=
  HasValue.unique hp hv hw

end SymFun.ColumnSplit
