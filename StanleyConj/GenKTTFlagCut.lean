import StanleyConj.GenKTTFlagCount
import StanleyConj.GenKTTRemainder

/-!
# Allocating the jumps of a plane among terminal pieces

In `notes/geometric_ktt/horn_separation.md`, §5, the incidence plane is replaced by a direct sum
with one plane on each terminal piece. A `FlagCut` records one piece, its row flags, its plane `W`
and the rows at which `W` has jumps. The dimension of `W` can differ from piece to piece.

Inequality (7) holds on every piece (`FlagCut.gap_le`). If it is an equality, the selected rows
form the same fraction of every column of the three diagrams (`FlagCut.split`). A plane of
dimension zero selects no rows, and a plane of full dimension then selects the whole piece.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flags Perturb

/-- One terminal piece, with row flags which pass all the determinant tests on it and with the
rows selected by a plane. -/
structure FlagCut where
  /-- The terminal piece. -/
  U : Triple
  /-- The row frames on the three sides, common to all the tests. -/
  F : Frames (Fin U.2.2.length)
  /-- The labels of the selected rows on each side, numbered as in the diagrams. -/
  S : Fin 3 → Finset ℕ
  /-- The incidence plane on this piece. -/
  W : Submodule ℂ (Fin U.2.2.length → ℂ)
  /-- The dimension of `W`. -/
  k : ℕ
  /-- The row frames pass the flag test of `U` and those of both signs of every column
  perturbation. -/
  flags : PotentialFlag U F
  /-- The three selections have `k` rows each and are adapted to `W`. -/
  jumps : FlagSelection F S W k
  /-- Terminal pieces have positive output size. -/
  positive : 0 < U.2.2.size

namespace FlagCut

variable (p : FlagCut)

/-- The triple of rows of the piece which are not selected. These rows go to the first factor `X`
of the prescribed splitting. -/
abbrev A := fac2 p.U.1 p.U.2.1 p.U.2.2 (p.S 0) (p.S 1) (p.S 2)

/-- The triple of selected rows of the piece. These rows go to the second factor `Y` of the
prescribed splitting. -/
abbrev B := fac1 p.U.1 p.U.2.1 p.U.2.2 (p.S 0) (p.S 1) (p.S 2)

/-- By (7), the total length of the selected input rows is at most that of the selected output
rows. -/
theorem gap_le : gap p.U p.S ≤ 0 := p.flags.gap_le p.jumps

/-- The dimension of the plane is at most the number of output rows of the piece. -/
theorem rank_le : p.k ≤ p.U.2.2.length := by
  rw [← p.jumps.card 2]
  exact (Finset.card_le_card (p.jumps.bounded 2)).trans_eq (Finset.card_range _)

/-- If equality holds in (7), the selected rows are the fraction `p.k / p.U.2.2.length` of the
rows reaching each column, on each of the three diagrams. -/
theorem split (he : gap p.U p.S = 0) :
    ProportionalRowSplit p.U p.A p.B p.k p.U.2.2.length :=
  p.flags.proportionalRowSplit p.jumps he

end FlagCut

end UnionCorr.KTT
