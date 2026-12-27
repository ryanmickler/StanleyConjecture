import StanleyConj.MacdonaldColumnRegular
import StanleyConj.KnopTopPart

/-!
# Individual bottom-row Schubert contributions

We use the first line of (6) of our `bottom_positions.md`, 17 December
2026, version `585b6fbf46c8`, and the ordered eigenrelations (1) of
`marker_row.md`, same date, version `af56f14ba8bd`. Positions start
at zero in Lean. `S` records the first input; its complement records
the second input. The equality with the two-alphabet filling formula
(1) of `bottom_positions.md` is a written argument, not proved here.
-/

noncomputable section

open Finset MvPolynomial KnopInterp
namespace SymFun.ColumnSplit

variable {n : ℕ} {P : YoungDiagram → SymFun QQt}

/-- Knop's inverse Cherednik operators, also for the empty alphabet.
In the notation of `marker_row.md` (1), `g` is `heckeBar`, its inverse
is `t⁻¹ • hecke`, and `delta` is inverse rotation. We use `Y_i⁻¹`
so that the ordered eigenvalues are the reciprocals of the Knop point. -/
def orderedInv : (m : ℕ) → Fin m → Module.End QQt (Alphabet m)
  | 0, i => Fin.elim0 i
  | m + 1, i => xiInv macQ macT m i

/-- The ordered functional for the shortened output. Its restriction to
finite monic polynomials uses the integral Macdonald scalar product.
The eigenrelations use the entire polynomial ring, not the fraction field. -/
def IsOrdered (P : YoungDiagram → SymFun QQt) (lam : YoungDiagram)
    (L : Alphabet lam.length →ₗ[QQt] QQt) : Prop :=
  (∀ i f, L (orderedInv lam.length i f) =
    (bar macQ macT (ydFun lam.length (shortened lam)) i)⁻¹ * L f) ∧
  ∀ ρ : YoungDiagram, ρ.length ≤ lam.length →
    L (toPoly lam.length (P ρ)) =
      macForm macQ macT (P ρ) (macJ macQ macT P (shortened lam))

/-- Adjacent Hecke operator (4) of `bottom_positions.md`, with parameter
`t⁻¹`. As in `heckeBarN`, only indices below the last slot are used. -/
def positionHecke : (m : ℕ) → ℕ → Module.End QQt (Alphabet m)
  | 0, _ => 1
  | m + 1, i => macT⁻¹ • heckeBarN m macT i

/-- The minimal shuffle for which the first block goes to `I`, in
increasing order within both blocks. If the last slot takes a first-block
letter, first move the last such letter through the second block, then
shuffle the shorter prefix. The rightmost operator acts first. -/
def positionWord (I : Finset (Fin n)) : ℕ → Module.End QQt (Alphabet n)
  | 0 => 1
  | m + 1 =>
    let j := (I.filter (fun i => i.val < m)).card
    if ∃ i ∈ I, i.val = m then
      positionWord I m * ((List.range' j (m - j)).reverse.map (positionHecke n)).prod
    else positionWord I m

/-- The two lowered blocks of (6), with the first `j` slots assigned
to the second input. The disjoint shift acts on the first input only. -/
def positionBlocks (P : YoungDiagram → SymFun QQt) (μ ν : YoungDiagram)
    (n j : ℕ) : Localized n :=
  let J := (univ : Finset (Fin n)).filter (fun i => i.val < j)
  lower Jᶜ (shiftOp macQ J (toPoly n (macJ macQ macT P μ))) *
    lower J (toPoly n (macJ macQ macT P ν))

/-- The ordered formula (6) for the individual contribution `G_{T,S}`.
The equality to the filling definition (1) is not formalized. We ask for
a polynomial representative of the lowered blocks, before applying
the shuffle and the ordered functional. -/
def IsSchubertCoefficient (P : YoungDiagram → SymFun QQt) (μ ν lam : YoungDiagram)
    (S : Finset (Fin lam.length)) (v : QQt) : Prop :=
  ∃ L : Alphabet lam.length →ₗ[QQt] QQt, IsOrdered P lam L ∧
    ∃ D : Alphabet lam.length, algebraMap _ (Localized lam.length) D =
      positionBlocks P μ ν lam.length Sᶜ.card ∧
      macT ^ (Sᶜ.card * S.card) * L (positionWord Sᶜ lam.length D) = v

end SymFun.ColumnSplit
