import StanleyConj.WGAChartDefs

/-!
# Proposition 5.2 of the algebraic window germ note (density): the statements

Defines the statements of Proposition 5.2, the density of `Π°_dis` in `Π°`, and of the two steps of
its proof (`DenseDis`, `PiOIrreducible`, `PiDisOpen`). The proofs are in the files
`WGADense*.lean`, and the main theorem is `denseDis` in `WGADense.lean`.

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), §5 "Density", Proposition 5.2 (`prop:dense`, lines 711–713) and its proof
(lines 715–747).

## Conventions

Those of `WGAChartDefs.lean`: `AVar μ ν lam` are the coordinates of the note's space `𝔸`,
`piOSet μ ν lam` is `Π°` and `piDisSet μ ν lam` is `Π°_dis` (Definition 2.2, note lines 222–225).
A polynomial on `𝔸` is an element of `MvPolynomial (AVar μ ν lam) ℂ`.

## Irreducibility without a topology

The library has no Zariski topology on subsets of `ℂ^σ`. The proof of the note uses
irreducibility of subsets in the following form (`IsIrrSet`): if a product of two polynomials
vanishes on `Y`, one of the two vanishes on `Y`. For a nonempty subset `Y` of `ℂ^σ` this says that
the vanishing ideal of `Y` is prime, which is the irreducibility of `Y` in the Zariski topology.
The cited statement `gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_chart_irreducible` (`WGANested.lean`) is in this form.

## The three statements

* `DenseDis`: Proposition 5.2.
* `PiOIrreducible`: the second paragraph of the proof (note lines 725–734): `Π°` is irreducible.
* `PiDisOpen`: the third paragraph (lines 736–746), in the form used: there is a polynomial `h` on
  `𝔸` such that every point of `Π°` at which `h` is not `0` lies in `Π°_dis`, and `h` is not `0` at
  some point of `Π°_dis`.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

/-- A subset `Y` of `ℂ^σ` is **irreducible** in the form used here: if a product of two polynomials
vanishes on `Y`, one of the two vanishes on `Y`. For a nonempty `Y` this says that the vanishing
ideal of `Y` is a prime ideal, that is, `Y` is irreducible in the Zariski topology. -/
def IsIrrSet {σ : Type*} (Y : Set (σ → ℂ)) : Prop :=
  ∀ f g : MvPolynomial σ ℂ, (∀ y ∈ Y, eval y (f * g) = 0) →
    (∀ y ∈ Y, eval y f = 0) ∨ (∀ y ∈ Y, eval y g = 0)

/-- **Proposition 5.2** (`prop:dense`, note lines 711–713): "Every polynomial on `𝔸` that vanishes
on `Π°_dis` vanishes on `Π°`."

The hypotheses are those of the note's setting for `μ ≠ ∅` (note §1 and Definition 2.2): `μ ⊆ λ`,
the cell `(0, 0)` lies in `μ`, and `|λ| = |μ| + |ν|`. The case `ν = ∅` is included: then
`I(z_2) = ℂ[x, y]` for the only point `z_2` of the chart of `ν`, so `Π°_dis = Π°` and there is
nothing to prove (`WGADense.lean`). -/
def DenseDis : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells → lam.size = μ.size + ν.size →
    ∀ f : MvPolynomial (AVar μ ν lam) ℂ, (∀ y ∈ piDisSet μ ν lam, eval y f = 0) →
      ∀ y ∈ piOSet μ ν lam, eval y f = 0

/-- **`Π°` is irreducible** (proof of Proposition 5.2, second paragraph, note lines 725–734:
"`Π°` is homeomorphic to `N' × GL_S`, which is irreducible or empty", where `N'` is the open
subset of `N = nestedSet μ lam` of the pairs `(z_1, z_3)` for which `I(z_1)/I(z_3)` is cyclic with
an annihilator in `U_ν`), in the form `IsIrrSet`. The hypotheses are `μ ⊆ λ`, `(0, 0) ∈ μ`,
`|λ| = |μ| + |ν|`, and `|μ| < |λ|` (that is, `ν ≠ ∅`), the last one being that of the cited
`gangopadhyay_rasul_sebastian_2209_09003v2_thm_3_8_nested_chart_irreducible`. -/
def PiOIrreducible : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells → lam.size = μ.size + ν.size →
    μ.size < lam.size → IsIrrSet (piOSet μ ν lam)

/-- **`Π°_dis` contains a nonempty open subset of `Π°`** (proof of Proposition 5.2, third paragraph,
note lines 736–746: "`Π°_dis` is open in `Π°` … It is not empty"). For `μ ⊆ λ`, `(0, 0) ∈ μ` and
`|λ| = |μ| + |ν|`, there is a polynomial `h` on `𝔸` such that every point of `Π°` at which `h ≠ 0`
lies in `Π°_dis`, and `h ≠ 0` at some point of `Π°_dis`. -/
def PiDisOpen : Prop :=
  ∀ μ ν lam : YoungDiagram, μ ≤ lam → (0, 0) ∈ μ.cells → lam.size = μ.size + ν.size →
    ∃ h : MvPolynomial (AVar μ ν lam) ℂ,
      (∀ y ∈ piOSet μ ν lam, eval y h ≠ 0 → y ∈ piDisSet μ ν lam) ∧
      ∃ y ∈ piDisSet μ ν lam, eval y h ≠ 0

end WGA

end UnionCorr
