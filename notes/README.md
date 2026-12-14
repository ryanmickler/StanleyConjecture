# Notes

## Macdonald flow polytopes and the geometry of the union

Start with [Three ways to compute a Macdonald pairing](inprogress/flow-geometry/guide.md).
Its diagrams follow the three corners from physical cells to
the flow polytope and the Plücker cone. The
[Lean triangle](inprogress/flow-geometry/triangle.md) distinguishes
the two lattice sums. The [edge and block proof](inprogress/flow-geometry/triangle.md#from-edges-to-shifts)
evaluates the signed lattice formula for every triple and gives
both wall restrictions. It determines the relative K-polynomial
in the original tangent space via Claim K. For nonempty inputs on
Schur support, the [ambient theorem](inprogress/flow-geometry/triangle.md#constructing-the-presentation)
constructs graded coordinates for the same cone in which the
cleared numerator gives its K-polynomial up to a monomial.

The [hook resolution](inprogress/flow-geometry/hook-resolution.md) constructs
a free resolution for every supported triple with first input
$(2,1^{k-2})$ of size k, including the diagonal case.

[Flow polytopes and positivity](inprogress/flow-geometry/literature.md)
relates the signed sum to generalized chessboard complexes and
Segre syzygies. It gives a cubical resolution for the direct masks,
a regular unimodular triangulation and exact tests of sign and
log-concavity.

The [capacity-two resolution](inprogress/flow-geometry/chessboard-resolution.md)
gives the tangent-cone ideal and a free resolution for a vertical
strip with three growing columns of heights at least two. It
also describes the relative chessboard algorithm for the other
shapes and identifies two copies of the hook syzygies for every
tall vertical strip.

For [four tall columns](inprogress/flow-geometry/four-columns.md)
the residual cone has 184 independent quadrics and 52 minimal
cubics. The calculation determines the ideal through degree three.

The [correspondence](inprogress/flow-geometry/correspondence.md) compares
the algebraic shift coefficients, the two combinatorial sums and the
geometry of flags of the skew module. The general scheme and complex
comparisons have written proofs and exact checks. The fixed flag
bijection and the square count have Lean proofs. See the
[progress record](inprogress/flow-geometry/progress.md) for the scope.

The earlier notes on this local branch cover the
[ambient theorem](macdonald_flow_tangent_cone.md),
[lattice flags](macdonald_flow_jets.md),
[three-corner calculation](macdonald_flow_resolution.md),
[Plücker resolution](macdonald_flow_schreyer.md) and
[stabilization](macdonald_flow_stabilization.md).
The [polytope construction record](progress/macdonald_flow_polytope.md)
lists the Lean modules and the preceding computational checks.
