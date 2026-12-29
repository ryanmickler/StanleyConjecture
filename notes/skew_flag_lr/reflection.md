# The Littlewood–Richardson rule by reflection of skew-module flags

**Written proof.** We compute a Schur product coefficient as the compactly
supported Euler characteristic of a constructible locus in one flag
variety. On the other strata a reflection pairs varieties of invariant
subspaces in complementary dimensions. The remaining torus-fixed flags
are the Littlewood–Richardson tableaux.

We use the geometry of the [skew module](../inprogress/macdonald_flow_polytope/skew_module_flags.md),
§§1–3 at commit 5919e07. The fixed flag correspondence for Pieri chains
is formalized in [MacdonaldFlowFlags.lean](../../StanleyConj/MacdonaldFlowFlags.lean).
[Lean proves the numerical LR rule by reflection on the coordinate
flags](#7-lean-proof-on-coordinate-flags) and
[localization of the Euler integral on the full complex charts](#8-euler-integration-on-the-full-complex-ballot-locus).
The class identity for the
full varieties remains a written proof.

**Earlier work.** We make no priority claim. The cancellation on
coordinate flags is known. Remmel and Shimozono (Discrete Math. 193
(1998), 257–266), Gasharov (European J. Combin. 19 (1998), 451–453) and
Stembridge, [*A concise proof of the Littlewood–Richardson rule*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v9i1n5)
(Electron. J. Combin. 9 (2002), N5), prove the rule by a sign-reversing
involution. Stembridge (p. 1) describes that proof as essentially a
translation of the one of Berenstein and Zelevinsky (Soviet Math. Dokl. 37
(1988), 799–802). Tamvakis, [*The theory of Schur polynomials revisited*](https://math.umd.edu/~harryt/papers/schurrev.pdf)
(Enseign. Math. 58 (2012), §2.6, (11)), uses the same signed sum from
Jacobi–Trudi and Pieri. For a fixed pair of adjacent letters our
operation on coordinate flags is Stembridge's. We choose the first
violation in reading order. Stembridge chooses the rightmost violating
column and then the smallest letter, so the two pairings can differ when
several pairs violate, as they do for
$`((2,1),(2,2,1,1);(3,3,3))`$. The papers of Remmel and Shimozono, Gasharov, and
Berenstein and Zelevinsky are cited here through Stembridge and Tamvakis.
The addition in this note is the description by invariant subspaces in §4.

For a geometric proof by degeneration of Schubert varieties see Vakil,
[*A geometric Littlewood–Richardson rule*](https://annals.math.princeton.edu/2006/164-2/p01)
(2006, abstract). None of these rules is an input.

## 1. The Petersen triple

Take $`T=((2,1),(2,1);(3,2,1))`$. The skew module is

```math
W=(x,y)^2/(x,y)^3=ℂ x^2\oplus ℂ xy\oplus ℂ y^2.
```

Both operators act by zero. In the expansion $`s_{21}=h_2h_1-h_3`$
the first term chooses a line in $`W`$ for the last strip. The other
term has a unique flag. The first space is a projective plane.

Read the three basis cells from bottom to top in French notation.
The position of the last nonzero coordinate of a line gives its
pivot. Mark that position 2 and the others 1. A ballot word has at
least as many 1s as 2s in every prefix.

| Line in the indicated basis | Word | Stratum |
|---|---|---|
| $`[1:0:0]`$ | 211 | point |
| $`[a:1:0]`$ | 121 | affine line |
| $`[a:b:1]`$ | 112 | affine plane |

The negative term, written with strip sizes $`(0,3)`$, has word 222.
It cancels the point 211. Projection away from $`ℂ x^2`$ makes the
remaining locus an affine-line bundle over the projective line of
$`W/ℂ x^2`$. Its Euler characteristic is two. This realizes the
cancellation $`3-1`$ geometrically. The [26-term Petersen sum](../stanley_sums/petersen_triple.md)
has a different indexing set. We do not identify its summands with
these strata.

## 2. The flag formula

Assume $`\mu\subseteq\lambda`$ and $`|\lambda|-|\mu|=|\nu|`$.
Take $`m\ge1`$ at least the length of $`\nu`$, padding by zeros. A box
in row $`r`$ and column $`c`$ represents $`x^c y^r`$, indexed from zero.
Let $`I_\rho`$ be the monomial ideal of the complement of $`\rho`$.
Use $`W=I_\mu/I_\lambda`$ with the two multiplication operators.
For a weak composition $`d`$ of its dimension into $`m`$ parts let
$`F_d`$ be the projective variety of decreasing flags

```math
W=D_0\supseteq D_1\supseteq\cdots\supseteq D_m=0,\qquad
\dim D_{a-1}/D_a=d_a,\quad xD_a\subseteq D_a,\quad
yD_{a-1}\subseteq D_a.
```

The skew-module note uses $`I_\nu/I_\lambda`$ and the opposite flag
indices. We exchange the two inputs and reverse the indices, so that
strips are added from the inner shape $`\mu`$. A negative part means an
empty variety. We use complex varieties with their reduced structures.

Read rows from bottom to top, each from right to left, and let $`E_p`$
be the span of the first $`p`$ cells. Give position $`p`$ letter $`a`$
when the function

```math
p\longmapsto \dim(E_p\cap D_{a-1})-\dim(E_p\cap D_a)
```

increases by one there. There is exactly one such letter, since the
intersection jumps are a nested sequence of zeros and ones as the
flag decreases. This pivot word has content $`d`$. Its level sets are
constructible by the rank conditions. Define $`B_\nu\subset F_\nu`$
by asking that every prefix contain at least as many letters $`a`$
as $`a+1`$ for all $`a`$.

**Theorem.** Writing $`\chi`$ for compactly supported Euler characteristic,

```math
[s_\lambda]\,s_\mu s_\nu=\chi(B_\nu)
=\#\{\text{semistandard ballot tableaux of shape }\lambda/\mu
\text{ and content }\nu\}.
```

Outside the size and containment conditions the coefficient and the
tableau count vanish by grading and Pieri. We prove the two equalities
without invoking a tableau formula for a Schur product.

**Identity of classes.** In the Grothendieck ring of complex
varieties let $`𝔏`$ be the class of the affine line. Use brackets
for classes of constructible sets by additivity. We prove

```math
\sum_{w\in S_m}\mathrm{sgn}(w)[F_{d(w)}]=[B_\nu]
\quad\text{modulo }(𝔏-1),
\qquad d_j(w)=\nu_{w(j)}-w(j)+j.
```

All classes used in the cancellation are taken in this quotient.
Compactly supported Euler characteristic respects addition and
products and sends the complex affine line to one. It therefore
gives the numerical statement. The classes of affine spaces of
different dimensions need not agree before taking the quotient.
Conversely, the localization below shows that in this quotient
$`[F_d]`$ and $`[B_\nu]`$ are the numbers of their coordinate flags
times the class of a point. The identity of classes is therefore
equivalent to the identity of these numbers. Section 4 gives a geometric
form of the cancellation, fibre by fibre.

**Localization used below.** The two-dimensional torus scales $`x,y`$.
For a stable constructible subset of a flag variety here, its
class modulo $`𝔏-1`$ equals that of its coordinate flags. More generally when
mapping equivariantly to another such flag variety we may restrict
to the inverse image of the fixed flags in the target. This last
version lets us leave one subspace variable.

Indeed use a one-parameter subgroup separating the finitely many
basis weights in both varieties. Embed the source into a product
of Grassmannians. In their coordinate echelon cells the free entries
scale by nonzero powers, the weight differences. Stratify further
by which entries are nonzero. Off the coordinate flags each such
stratum lies in a torus of entries on which the subgroup has a
one-dimensional image. An integral change of monomial coordinates
sends that image to the first coordinate subtorus. To see this,
divide the vector of exponents by its gcd and complete the resulting
primitive vector to a lattice basis. Taking a nonzero power on
$`ℂ^*`$ is surjective. Any invariant constructible subset in this
stratum is therefore a product of $`ℂ^*`$ with its slice at first
coordinate one, of class zero in the quotient. Apply this to the
part over the nonfixed target, which contains no source fixed
points. The proof works equally for a stable constructible domain
of a morphism defined by intersection with a fixed coordinate
subspace on a constant-rank stratum.

A fixed flag consists of coordinate subspaces. Its letters weakly
increase to the right by $`x`$-stability and strictly increase upwards
by the $`y`$ condition. Conversely these inequalities give exactly
the fixed flags. This proves the second equality, and identifies
$`\chi(F_d)`$ with the number of chains of horizontal strips of
sizes $`d`$.

## 3. The signed sum

Start with the Jacobi–Trudi determinant as the definition of Schur
functions. Expanding by its columns and using horizontal Pieri gives

```math
[s_\lambda]\,s_\mu s_\nu
=\sum_{w\in S_m}\mathrm{sgn}(w)\,\chi(F_{d(w)}),
\qquad d_j(w)=\nu_{w(j)}-w(j)+j.
```

For completeness Pieri here needs only the bialternant, proved in
[SchurFacts.lean](../../StanleyConj/SchurFacts.lean) as
`SchurFacts.macdonald1995_i_eq_3_1_bialternant`. In sufficiently
many variables write $`b_j=\mu_j+N-j`$. Sum the alternant with
exponents $`c_j`$ over $`c_1\ge b_1`$ and $`b_j\le c_j < b_{j-1}`$
for $`j>1`$, weighting by $`z^{\sum(c_j-b_j)}`$.
Factor $`1/(1-zx_i)`$ out of each row. Each remaining column is
the old column minus $`z^{b_{j-1}-b_j}`$ times the preceding old
column, with the first unchanged. The determinant is unchanged.
Divide by the Vandermonde and extract a power of $`z`$ to obtain
Pieri, since the bounds are the horizontal interlacing conditions.

If a flag is ballot then its content is weakly decreasing.
The numbers $`d_j-j`$ are then strictly decreasing and permute
$`\nu_j-j`$, so $`w`$ is the identity. It remains to cancel all
nonballot flags. At the first violation, say letter $`i+1`$ at
position $`p`$, the counts of $`i,i+1`$ through $`p`$ are $`b,b+1`$.
The partner permutation exchanges positions $`i,i+1`$ of $`w`$. Its
two strip sizes are

```math
(d_i,d_{i+1})\longmapsto(d_{i+1}-1,d_i+1).
```

These are nonnegative. We will preserve the prefix and interchange
the two remaining counts. In particular the first violation and
the partner operation will be the same in both directions.

## 4. Reflection of the remaining subspace

Fix $`w`$, the first violation and the entire prefix through it.
Forget $`D_i`$. The two signs have identical prescribed dimensions
at every retained step. Localize over this partial flag variety
as in §2. We may therefore work over each coordinate partial flag,
with $`D_i`$ still variable.

The subquotient $`R=D_{i-1}/D_{i+1}`$ is itself a skew module.
Indeed the two coordinate submodules are complements of order
ideals in the diagram. If a completion exists then $`y^2R=0`$,
so its columns have height at most two. Put

```math
Q=\ker(y:R\to R)/yR.
```

The missing step $`D_i/D_{i+1}`$ must contain $`yR`$, be contained
in $`\ker y`$ and be stable under $`x`$. Thus its choice is an
$`x`$-invariant subspace $`H`$ of $`Q`$. In every double column the
bottom and top cells are forced to have letters $`i`$ and $`i+1`$
respectively. The single columns form a basis of $`Q`$. In each
row they form a single interval, possibly empty. Overlaps with
the row below occupy the right end and overlaps with the row
above occupy the left end. On each remaining interval $`x`$ acts
as one nilpotent Jordan block, moving towards the right.
The letters on this interval are $`i+1`$ at the pivots of $`H`$
and $`i`$ elsewhere. These claims on pivots follow directly by
intersecting with the coordinate prefix filtration, since both
the forced and forbidden subspaces are coordinate.

The violating cell cannot be the top of a double column.
At the start of the current row the excess of
$`i`$ over $`i+1`$ is at least the number of double columns arriving
from the previous row. Their bottoms were the last letters of
the two types in that previous row, all $`i`$, and the prefix
before them was ballot. The tops are the first letters of these
types in the current row. Thus the violation occurs in a single
column. No double column straddles the cut after $`p`$.

To justify the row order for a variable $`H`$, let $`P`$ be the span
of the single cells through $`p`$. It is $`x`$-stable, since rightward
cells come first. Fix the dimension of $`U=H\cap P`$ by the prefix
and localize again, now over the Grassmannian of $`U`$ in $`P`$.
The exclusion of double columns used only the forced letters, so it
holds for every $`H`$ over a coordinate partial flag. On the locus with
the given prefix the map $`H\mapsto U`$ is regular. A coordinate $`U`$
is the span of the single cells through $`p`$ with letter $`i+1`$, and
by $`x`$-stability it is a rightmost interval in each row.
In particular $`U`$ contains the entire read portion of the
offending row, because the last letter read there is $`i+1`$.
All other letters in the prefix are already fixed by the partial
flag. The same choices of coordinate $`U`$ are used on both sides.

This yields an $`x`$-module splitting

```math
Q/U=(P/U)\oplus S,\qquad S\simeq Q/P.
```

Indeed the unread cells span the second summand modulo $`U`$.
Only the cut in the offending row can send an unread cell into
the read portion, and its image there lies in $`U`$.

Now $`H/U`$ has zero intersection with $`P/U`$. It is the
graph of an $`x`$-linear map from an invariant subspace $`B\subset S`$
to $`P/U`$. Write $`h=\dim B`$. Above the variety
$`\mathrm{Gr}^x_h(S)`$ of such subspaces the graphs form affine
spaces of possibly varying dimensions. The fibre over $`B`$ is the
kernel of $`f\mapsto xf-fx`$ on $`\mathrm{Hom}(B,P/U)`$. Stratify by
the rank of this map of vector bundles. On each stratum the kernel is a
vector bundle and $`H\mapsto(B,f)`$ is an isomorphism onto it. Its class
equals the base class in our quotient by local triviality. Thus the whole
space of graphs has class $`[\mathrm{Gr}^x_h(S)]`$ there.

Each unread double column contributes one of each letter. Thus
$`h`$ counts the unread single $`i+1`$ letters, and $`\dim S-h`$
counts the unread single $`i`$ letters. The partner dimensions
require $`\dim S-h`$ in place of $`h`$.

On each interval of $`S`$ put ones on the antidiagonal of the
Gram matrix and zeros elsewhere. Take the orthogonal direct
sum. This form is nondegenerate and $`x`$ is self-adjoint. Thus

```math
B\longmapsto B^\perp:\quad
\mathrm{Gr}^x_h(S)\simeq \mathrm{Gr}^x_{\dim S-h}(S).
```

The two classes agree in the quotient, with opposite determinant
signs. Each prefix determines one coordinate $`U`$. Summing over
coordinate partial flags and prefixes proves the first equality of §2. On coordinate subspaces the complement
reverses each unread interval and switches its two letters.
This is the rowwise Bender–Knuth operation on the free suffix.

## 5. Why the prefix localization matters

For $`(4,3)/(3)`$ the four cells in reading order are $`a,b,c,d`$,
with $`a`$ alone in the bottom row. Here $`y=0`$, $`xd=c`$,
$`xc=b`$, and $`xa=xb=0`$. In the term with strip sizes $`(2,2)`$ take
$`H=\mathrm{span}(b,a+c)`$. Its pivot word is 1221, with the
first violation at position three. The read part is $`P=\mathrm{span}(a,b,c)`$
and $`U=H`$. The partner would need to lift the line spanned by
the image of $`d`$ modulo $`P`$. But $`x(d+P)=c+\mathrm{span}(b)`$
does not meet $`U`$. There is no such lift for this mixed prefix.
The second localization removes this kind of obstruction
from the Euler characteristic calculation. In particular the proof
does not give an isomorphism between the full bad loci.

In contrast, at the coordinate prefix $`U=\mathrm{span}(b,c)`$,
the first fibre is a point. The other consists of
$`U+ℂ(d+za)`$ for arbitrary $`z\in ℂ`$, an affine line.
The two fibres contribute equally modulo $`𝔏-1`$.

## 6. Checks and the relation to the union

Run `python3 -B checks/lr_skew_flag_reflection.py 9`.
For nonempty second input and output size at most nine, with
containment and matching sizes, the script enumerates all
coordinate flags in all feasible determinant terms with $`m`$
the length of the second input. It checks the sign, first defect,
involution and determinant total. There were 9,284 triples,
295,344 flags and 2,696 ballot flags. For two-step skew modules
through output size seven, it also enumerates invariant subspaces
over the field of two elements. All 724 nonempty graph fibres
with coordinate prefix had the predicted dual base point and
power-of-two size. All but one of these fibres are single points. Two had sizes different from their partners, namely
the exceptional fibre and its partner.
Of 16 fibres with mixed prefix, one had no partner at that prefix.
These are separate checks of the argument.

The [direct union comparison](union_axis.md) now gives

```math
\frac{(-1)^{|\lambda|}[\mathrm{TC}_T](1,-1,0)}
{\prod_{\rho\in(\mu,\nu,\lambda)} H(\rho)}
=[s_\lambda]\,s_\mu s_\nu=\chi(B_\nu),
```

where $`H(\rho)`$ is the ordinary hook product and the product
includes repeated inputs. The written comparison computes the entire
anti-diagonal K-class using the ordered resolution and two axis
quotients. It uses neither Jack specialization nor the LR rule.
For the [Petersen triple](petersen_projection.md) there is also
a direct projection on an open set and a closed incidence extending
its graph. The [general normal-cone incidence](flag_incidence.md)
also explains why a single open projection cannot always exist.

## 7. Lean proof on coordinate flags

[UnionCorr.Horizontal.Ballot.lrCoeff_eq_card_tableaux](../../StanleyConj/UnionBallot.lean)
proves the numerical rule for every triple of Young diagrams. Its right
side is the rational cast of the cardinality of `SchurFacts.LRTableaux`,
with skew shape obtained by removing the first input and content given
by the second input. For mismatched sizes, homogeneity and counting the
cells of a tableau give zero on the two sides.

The proof works directly on the coordinate flags of §§2–4. There is no
need to identify their count with a compactly supported Euler characteristic
to obtain the classical coefficient. The result about the classes of the
noncoordinate strata in §4 remains separate.

1. [Horizontal paths](../../StanleyConj/UnionHorizontalPaths.lean) and
   [grids](../../StanleyConj/UnionBallotGrids.lean).
   Pad by any common bound on the three lengths. The column expansion
   of Jacobi–Trudi and one-row Pieri give the signed sum.
   Lean takes one-row Pieri from EnumerativeCombinatorics
   (`schurFun_mul_schurFun_indiscrete_rat`), whose proof differs from the
   one in §3.
   `fixedEquiv` identifies a grid of successive diagram row lengths
   with the coordinate flags of `MacdonaldFlow.SkewFlag`, reversing
   the steps. Negative increments give empty fibres. For noncontainment
   the path calculation works without assuming a skew module.
2. [Reflection](../../StanleyConj/UnionBallotReflection.lean).
   In a row, write the three boundaries around the forgotten stage
   as old, middle and new. The left boundary of the single columns is
   the maximum of old and the next row's new. The right boundary is
   the minimum of new and the preceding row's old, or new in row zero.
   `single` proves the first violating letter lies in this interval.
   Keep the prefix through that letter. On each unread interval replace
   middle by the sum of the endpoints minus middle. `exchange_prefix`
   keeps the double columns crossing the last row of the prefix.
   Their correction vanishes at the top by `exchange`.
3. [Cancellation](../../StanleyConj/UnionBallotCancel.lean).
   Choose the earliest offending row and the largest offending letter
   in it. This is the first violation because the letters decrease
   weakly in reading order within a row. The choice is unchanged by
   reflection. `cancel_bad` pairs the two flags using the adjacent
   transposition, and `good_perm` forces the identity permutation on
   ballot flags. This proves `lrCoeff_eq_locus`.
   [mate_perpendicular](../../StanleyConj/UnionBallotOrthogonal.lean)
   separately verifies that this same partner operation takes the
   orthogonal complement in the complex anti-diagonal form of each
   unread block. The cancellation does not use this theorem. It uses the
   formula `middle` for the new row lengths.
4. [Arrays](../../StanleyConj/UnionBallotArrays.lean) and
   [tableaux](../../StanleyConj/UnionBallot.lean).
   Consecutive differences of the grid give triangular row counts,
   with inverse given by partial sums. The final conversion uses
   `EnumerativeCombinatorics.lrTableauEquiv` from
   [BZPattern.lean](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/EnumerativeCombinatorics/YoungTableau/LittlewoodRichardson/BZPattern.lean).
   That bijection checks the semistandard and reading-word conditions
   without computing a Schur coefficient.

The full build and the layer check passed. The dependency audit found
only `propext`, `Classical.choice` and `Quot.sound` in the classical
theorem. Its proof uses neither the prior LR count nor the union
comparison. The union-cone theorem
[UnionCorr.Horizontal.restriction_eq_card](../../StanleyConj/UnionHorizontalVerification.lean)
uses this classical theorem in its last step. Its Lean proof evaluates the
cone by the Jack specialization of the union theorem, not by the
comparison in [union_axis.md](union_axis.md), and it uses two admitted
theorems of Haiman.

## 8. Euler integration on the full complex ballot locus

**Proved in Lean in reduced coordinates.**
[UnionCorr.Horizontal.Ballot.chiC_eq_card_fixed](../../StanleyConj/UnionBallotEuler.lean)
identifies the compactly supported Euler integral of the full complex
ballot charts with the cardinality of their torus-fixed flags.
[UnionCorr.Horizontal.Ballot.lrCoeff_eq_chiC](../../StanleyConj/UnionBallotEuler.lean)
then identifies the integral with the Schur coefficient when the padding
bounds the lengths of the output and content diagrams. The comparison
with cohomology below is proved in Lean from two cited results of Joyce.
That the charts cover the locus is a written argument. The motivic cancellation
of §4 is a separate result.

### The space in Lean

For the skew module and content of §2 take a common padding bound.
`FullLocus` is the disjoint union over the ballot pivot grids
of the sets `chart A`. A grid prescribes the pivots at each stage by
the cells still outside the intermediate diagram. The grid conditions
are the semistandard and ballot conditions on that word. Each stage
has its own complex matrix in reduced form. An entry goes from a pivot
to an earlier nonpivot in French reading order. All other entries are
zero. The resulting graph is the complex submodule `space A c j` of
the ambient vector space. The conditions are nesting, invariance under
the right shift and lowering by the up shift. These conditions are
imposed on all vectors, including noncoordinate ones.

`graphRow_mem` and `graphRow_sum` verify membership and reconstruction
from the pivot coordinates. `chart_ext` proves uniqueness for a given
grid. [chart_equations](../../StanleyConj/UnionBallotEquations.lean)
exhibits each chart as the common zeros of a finite family of complex
polynomials. It suffices to test the three linear conditions on the
pivot rows. Lean takes the disjoint union of these charts as the
definition of the locus. The comparison with the flags of §2 is the
following written argument.

**The charts cover the ballot locus.** Take a flag in $`B_\nu`$. The pivot
of a nonzero vector is its last nonzero coordinate in the reading order of
§2. The right shift and the up shift preserve this order on the cells that
they keep in the skew diagram. Suppose that a stage contains a vector
with a given pivot.

* If the cell to the right of the pivot is in the skew diagram, the right
  shift of the vector lies in the same stage and has that cell as its pivot.
* If the cell above the pivot is in the skew diagram, the up shift of the
  vector lies in the next stage and has that cell as its pivot.

The stages decrease, so the pivots of a stage are closed under moving right
and up inside the skew diagram. The cells that are not pivots, together
with $`\mu`$, therefore form a Young diagram. From one stage to the next this
diagram grows by a horizontal strip, because the cell above a pivot of one
stage is a pivot of the next. The row lengths of these diagrams form a grid,
and the prefix condition of §2 is its ballot condition. For the given
pivots each stage has a unique reduced echelon basis, which is its matrix.
Hence every flag in $`B_\nu`$ lies in one chart and in no other. Conversely
every point of a chart is a flag in $`B_\nu`$. A common padding bound adds
only zero stages at the end.

### Compact supports and line integration

[ComplexEuler.line](../../StanleyConj/ComplexEuler.lean) integrates a
constructible integer function on the complex line by taking its
generic value and adding the sum of the deviations from this value.
Such a function is constant outside a finite set, and a complex line and
a point both have compactly supported Euler characteristic one.
`chiC` integrates each chart indicator in all the matrix coordinates
by this rule and sums the results over the ballot grids. By
`fixedChartEquiv` the same grids index the torus-fixed flags. The content
of `chiC_eq_card_fixed` is therefore that each chart has integral one.

For the comparison with compactly supported cohomology, see Dominic
Joyce, [Constructible functions on Artin stacks, arXiv:math/0403305v7,
§3.2, pp. 6–7](https://arxiv.org/pdf/math/0403305v7#page=6).
Definition 3.5 uses compactly supported cohomology. Proposition 3.6
gives additivity and the value on affine space. Definition 3.7,
equations (2) and (3), gives integration of constructible functions
and pushforward. Theorem 3.8 says that these pushforwards preserve
constructibility and compose. Lean uses two cited admissions in
[UnionBallotComparison](../../StanleyConj/UnionBallotComparison.lean).
`ComplexEuler.joyce_0403305v7_prop_3_6_line` gives additivity for
a finite closed subset and its complement in the complex line, whose
Euler characteristic is one. `ComplexEuler.joyce_0403305v7_thm_3_8_coordinate`
gives constructibility of the fibre weights and composition for a
coordinate projection from an affine algebraic set to the line followed
by the map to a point. Both statements use the analytic topology.
The second input uses the characterization of constructible subsets
of a line as finite or cofinite.

[CompactSupportEuler](../../StanleyConj/CompactSupportEuler.lean) defines
a rational singular cochain by its values on continuous simplices.
It must vanish on every simplex disjoint from a single compact set
depending on the cochain. See Hatcher,
[Algebraic Topology (2002), §3.3, p. 243](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=252).
Lean constructs the alternating coboundary and proves it squares to
zero. `CompactSupportEuler.euler` sums the signed dimensions of cycles
modulo boundaries. We only use it on spaces of finite cohomological type.
No general finiteness theorem is formalized. On a finite discrete space
all simplices are constant. The differentials alternate between zero
and the identity in these coordinates, giving `CompactSupportEuler.euler_finite`.

`ComplexEuler.weighted_line` groups the deviations by level.
The generic level contributes its weight times one minus the number
of exceptional points, and every other level contributes its weight
times its cardinality. Fix the coordinates outside the remaining list
to obtain an affine algebraic slice. Its fibre at the next coordinate
is the slice for the shorter list. The terminal slice is empty or a
point. This proves `ComplexEuler.chi_eq_euler_of_pushforward` for any
complete order without repetitions, with both inputs explicit.
`ComplexEuler.chi_eq_euler` applies the cited results.

In the namespace `UnionCorr.Horizontal.Ballot`,
`compactSupportChi` sums the cohomological values over the finite
pivot stratification, following Joyce’s Definition 3.7.
`chiC_eq_compactSupportChi` applies the comparison to the polynomial
charts. Thus `compactSupportChi_eq_card_fixed` counts the fixed flags
for every stage bound, and `lrCoeff_eq_compactSupportChi` identifies
the value with the Schur coefficient when the bound covers the lengths
of the outer diagram and content. These three results use both cited
admissions. There is no separate comparison to the cohomology of a
glued flag scheme in Lean.

### Localization

Rescaling the row and column variables acts on each graph entry by
the ratio of the two cell characters. Distinct cells differ in at
least one exponent, so every ratio attains all nonzero complex
scalars. `scale_mem` checks that this is the action on the graph
subspaces. `scale_move` and `scale_chart_iff` prove invariance of
the full equations. `fixedSpaces_iff` and `fixedChartEquiv` identify
the flags whose stage spaces are preserved under every scaling with
the coordinate ballot grids.

The line integral is invariant under bijective reindexing. Integrating
one coordinate therefore leaves an invariant function on the remaining
coordinates. Along a coordinate axis the integrand is constant off zero,
so its integral is its value at zero. Induction gives
[ComplexEuler.integral_eq_origin](../../StanleyConj/ComplexEuler.lean)
for every order. Lean states it for an arbitrary list of coordinates. The
value is the Euler integral when the list contains each coordinate once, as
it does in `chiC`. The argument does not require the torus to act
independently on different coordinates. Each full chart contains
its origin by interlacing and contributes one by `chi_chart`.
The same calculation on the nonfixed part gives zero by `chi_nonfixed`.
This proof uses neither the union comparison nor the class calculation.

The Lean dependency audit (`#print axioms` and `#sorry_deps`) for
`chart_equations`, `fixedChartEquiv`, `chi_nonfixed`, `chiC_eq_card_fixed`
and `lrCoeff_eq_chiC` found only `propext`, `Classical.choice` and
`Quot.sound`, with no transitive admissions.
