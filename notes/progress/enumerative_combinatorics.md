# Enumerative Combinatorics integration

Branch `codex/stanley-ec-integration` starts at `a81c246` on `main`.
The goal is to use Axiom’s classical Littlewood–Richardson theory and
retain the power-sum coordinates for Jack and Macdonald functions.

## Dependency and scope

The first change owns `lakefile.toml`, `lake-manifest.json` and this note.
It pins [Axiom’s EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics/tree/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa)
at `21382f1`. Lean and Mathlib stay at 4.33.1. The other nine entries
in the manifest are unchanged. This change leaves the Lean library,
including its 19 admissions, unchanged.

## Compatibility check on 12 December 2026

`lake exe cache get` and the following build passed in this worktree.

```sh
lake build EnumerativeCombinatorics.Definitions \
  EnumerativeCombinatorics.YoungTableau.YoungDiagramOf \
  EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum
```

The examples below elaborated with
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false .lake/CheckEC.lean`.
The file was a temporary copy of the example block. The power-sum equivalence
in [Stanley, *Enumerative Combinatorics*, Vol. 2 (1999), Corollary 7.7.2, p. 298](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/SymmetricFunction/Basis/PowerSum.lean#L308-L313)
has source `SymFun ℚ` by definition. `#print axioms` reported only
`propext`, `Classical.choice` and `Quot.sound`. The `#sorry_deps`
command from `tools/SorryDeps.lean` found no admissions for
`EnumerativeCombinatorics.exists_algEquiv_psumFun`.

```lean
import StanleyConj.Schur
import EnumerativeCombinatorics.YoungTableau.YoungDiagramOf
import EnumerativeCombinatorics.SymmetricFunction.Basis.PowerSum

open EnumerativeCombinatorics

example : ∃ e : SymFun ℚ ≃ₐ[ℚ] symmetricFunctions ℚ,
    ∀ k : ℕ+, (e (SymFun.p k) : MvPowerSeries ℕ ℚ) = psumFun ℚ k :=
  exists_algEquiv_psumFun

example {n : ℕ} (μ ν : n.Partition) :
    (youngDiagramOf μ).DomLE (youngDiagramOf ν) ↔ DominanceLE μ ν := by
  simp only [YoungDiagram.DomLE, YoungDiagram.size, card_cells_youngDiagramOf,
    rowLen_youngDiagramOf, DominanceLE, true_and]

example {μ : YoungDiagram} {u : ℕ × ℕ} (hu : u ∈ μ) :
    hookLength μ u = μ.arm u + μ.leg u + 1 := by
  have hr := YoungDiagram.mem_iff_lt_rowLen.mp hu
  have hc := YoungDiagram.mem_iff_lt_colLen.mp hu
  unfold hookLength YoungDiagram.arm YoungDiagram.leg
  omega

#print axioms EnumerativeCombinatorics.exists_algEquiv_psumFun
```

## Next proof

Compare the two Schur polynomials in sufficiently many variables by
identifying their alternants and cancelling the Vandermonde. Apply the
finite Schur product expansion and extract a coefficient with
`UnionCorr.StanleySmooth.Horn.coeff_alt_mul`. The required identity is
`lrCoeff μ ν lam = EnumerativeCombinatorics.lrCoeff lam μ ν`. The earlier
experiment took Axiom’s comparison inputs as hypotheses. The next check
must use the imported theorems directly.

Use the Schur involution and Hall isometry for conjugation. For the
row-union inequality, transpose, add a fixed Berenstein–Zelevinsky
pattern of the second triple to each pattern of the first, then transpose
back. These are the two Gutschwager inputs in `SmoothHornDilation.lean`
and `SmoothHornInduction.lean`. Both remain admitted. Keep the existing
input order for callers of `lrCoeff` and verify the proof dependencies
before changing the shared definition.
