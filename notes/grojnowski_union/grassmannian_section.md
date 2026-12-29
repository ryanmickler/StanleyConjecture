# The union correspondence is a linear section of a Grassmannian

Fix a point of the output Hilbert scheme, and let $R$ be its algebra. A point of the union
correspondence $𝔏$ above it gives two quotient algebras of $R$, but not every two quotient algebras
of the right dimensions come from a point of $𝔏$. This note shows that linear equations on the
Plücker coordinates of the two quotients describe exactly the pairs that do. Lean proves the theorem over
local algebras, up to two published results of Haiman. The
[form for schemes](#the-statement-for-schemes) is a written argument.

The [guide](../../HIGHLIGHTS.md#the-geometry-the-union-correspondence) defines $𝔏$.

## Statement

Let $a$ and $b$ be positive integers and put $N:=a+b$. Let $S$ be a local commutative
$ℂ$-algebra. It may have nilpotent elements. Let $I$ be an ideal of $S[x,y]$ whose quotient

$$ R:=S[x,y]/I $$

is free over $S$ with the monomials of a diagram $\lambda$ with $N$ boxes as a basis. This is a
point over $S$ of the chart of $\lambda$ in the Hilbert scheme $H_N$. For $f\in R$ let $m_f$ be
the matrix of multiplication by $f$ in this basis.

A pair of quotients of $R$ of ranks $a$ and $b$ is given by an $a\times N$ matrix $P$ and a
$b\times N$ matrix $Q$ over $S$, each with a right inverse. The kernels of $P$ and $Q$ are
$S$-submodules of $R$. They are not assumed to be ideals.

Let $U$ and $W$ be matrices over $S$ with $N$ rows and with $a$ and $b$ columns. Define two
kinds of functions of the pair $(U,W)$ by

```math
d_{P,Q}(U,W):=\det(PU)\,\det(QW),\qquad d_f(U,W):=\det\big[\,m_f U\;\big|\;W\,\big].
```

The function $d_{P,Q}$ records the Plücker coordinates of the two quotients, combined by the
Segre embedding. Let $\Gamma$ be the $S$-linear span of the functions $d_f$ for $f\in R$, inside
the $S$-module of all functions of $(U,W)$.

**Theorem.**

1. The span $\Gamma$ is a direct summand of the module of all functions, and it is free of rank
   $\binom{N}{a}$.
2. The kernels of $P$ and $Q$ are ideals of $R$ that form with $I$ a point of $𝔏$ if and only if
   $d_{P,Q}$ lies in $\Gamma$.

In part 2 the first two ideals of the triple are the inverse images of the two kernels in
$S[x,y]$. The triple is a point of $𝔏$ when its chart coordinates satisfy all the equations of
$𝔏$ in $S$ itself.

In Lean the statement is the proposition `UnionCorr.Plucker.GrassmannianLinearSection`, and
`UnionCorr.Plucker.GrassmannianLinearSection_holds` proves it for all algebras $S$ in Lean's
`Type`. The identification of the boxes of $\lambda$ with the $N$ columns is arbitrary, since
changing it only changes signs.

The theorem does not say that the intersection is transverse. By itself it gives no
nonnegativity statement for the Macdonald coefficients.

## Examples

**Distinct points.** Let $S=ℂ$ and let $I$ be the ideal of $N$ distinct points
$z_1,\dots,z_N$ of the plane. Use the idempotents of $R$ as its basis, so that $m_f$ is diagonal
with entries $f(z_i)$. For a set $A$ of $a$ points let $U_A$ be the matrix of the rows of $U$
indexed by $A$, and let $A'$ be the complement of $A$. The Laplace expansion gives

```math
d_f(U,W)=\sum_{\lvert A\rvert=a}\pm\Big(\prod_{i\in A}f(z_i)\Big)\det(U_A)\det(W_{A'}).
```

So $\Gamma$ is spanned by the $\binom{N}{a}$ products $\det(U_A)\det(W_{A'})$. Write $P_A$ and
$Q_B$ for the maximal minors of $P$ and $Q$. The coefficient of $\det(U_A)\det(W_B)$ in
$d_{P,Q}$ is $P_AQ_B$. Hence $d_{P,Q}$ lies in $\Gamma$ exactly when $P_AQ_B=0$ for all
$B\neq A'$. Then only one $P_A$ is nonzero, and $P$ and $Q$ are the restrictions to $A$ and to
$A'$, up to a change of basis. The two inputs are complementary subsets of the $N$ points.

**A collision.** Let $a=b=1$ and $I=(x^2,y)$, so that $R$ has the basis $1,x$. Write $U$ and $W$
as columns with entries $u_0,u_1$ and $w_0,w_1$. For $f=f_0+f_1x$,

$$ d_f(U,W)=f_0(u_0w_1-u_1w_0)-f_1u_0w_0. $$

So $\Gamma$ has the basis $u_0w_1-u_1w_0$ and $u_0w_0$, and its rank is $\binom{2}{1}=2$. For
$P=(p_0,p_1)$ and $Q=(q_0,q_1)$,

$$ d_{P,Q}(U,W)=(p_0u_0+p_1u_1)(q_0w_0+q_1w_1), $$

which lies in $\Gamma$ exactly when $p_1q_1=0$ and $p_0q_1+p_1q_0=0$. If $p_0$ is not a unit,
then $p_1$ is one, and the two equations give $q_1=0$ and $q_0=0$, which is impossible. So $p_0$
is a unit, and so is $q_0$. Scale both to 1 and put $\varepsilon:=p_1$. The equations become
$q_1=-\varepsilon$ and $\varepsilon^2=0$. The two input ideals are

$$ (x-\varepsilon,y)\quad\text{and}\quad(x+\varepsilon,y),\qquad\varepsilon^2=0. $$

Over a field $\varepsilon=0$, and both inputs are the origin. The equation $\varepsilon^2=0$ says
that the fibre of $𝔏$ over this output point has length 2, which is the degree of $𝔏$ over $H_2$.

## Proof

Label $N$ points of the plane, and put the first $a$ labels in the first block and the last $b$
in the second. Let $D$ be the polynomial ring over $S$ in their $2N$ coordinates. The ordered
cover of $H_N$ is Haiman's isospectral Hilbert scheme, with its reduced structure. Its points are the
points of $H_N$ with an ordering of their support, counted with multiplicities. Let $A$ be the
quotient of $D$ by the equations of this cover, pulled back to $S$. We call it the **ordered
algebra** of the output. A **relation** of the output is an element of the kernel of $D\to A$.

For $f_1,\dots,f_N$ in $S[x,y]$ let $f_i(i)$ be the value of $f_i$ at the point with label $i$.
The products

$$ f_1(1)f_2(2)\cdots f_N(N) $$

are called labelled products, and they span $D$. The **alternation** is the $S$-linear functional
$\mathrm{alt}$ on $A$ that sends a labelled product to the determinant of the coordinates of
$f_1,\dots,f_N$ in the basis of $R$. The same definitions apply to an input.

Haiman proved that the ordered algebra is flat over the chart and that the pairing
$\mathrm{alt}(zw)$ is perfect on the reduced chart. The ordered algebra is finite, so it is
projective over the chart. It follows that over every $S$ each $S$-linear functional on $A$ has
the form $w\mapsto\mathrm{alt}(zw)$ for some $z$ in $A$
(`UnionCorr.Plucker.familyPairing_surjective`).

### 1. One functional gives the equations of the union

Take two input points of lengths $a$ and $b$ with ordered algebras $A_1$ and $A_2$ and
alternations $\mathrm{alt}_1$ and $\mathrm{alt}_2$. Let $L$ be the functional on $D$ obtained by
applying $\mathrm{alt}_1$ to the first block and $\mathrm{alt}_2$ to the second and multiplying
the results.

Evaluate the equations of $𝔏$ at the triple. They generate the same ideal of $S$ as the values
$\ell(g)$, where $g$ is a relation of the output and $\ell$ is a linear functional on the tensor
product of $A_1$ and $A_2$. The library had proved this on a neighbourhood in the triple chart where
the ordered algebras are free
([affine calculations](affine_calculations.md#scheme-theoretic-comparison-and-projective-resolution)).
Every $S$-valued point factors through such a neighbourhood, because $S$ is local, and
`UnionCorr.Plucker.orderedContainmentIdeal_eq_map_unionIdeal` gives the equality of ideals in $S$.

Every $\ell$ has the form $g\mapsto L(zg)$ for some $z\in D$, and $zg$ is again a relation. So the
values of $L$ alone generate the ideal (`UnionCorr.Plucker.alternantIdeal_eq_union`). This is an
equality of ideals. It includes the equations at points where the two inputs meet.

The triple is therefore a point of $𝔏$ if and only if $L$ vanishes on every relation of the
output, that is, if and only if $L$ is defined on $A$
(`UnionCorr.Plucker.hasUnionInputs_iff`).

### 2. From the section to the union

Assume that $d_{P,Q}$ lies in $\Gamma$.

**The kernels are ideals.** For $r\in R$ and a column $k$ of the pair $(U,W)$, let
$T_k(U,W)$ be the pair in which column $k$ is multiplied by $m_r$. Every $F\in\Gamma$ satisfies

```math
\sum_{k=1}^{N}F\big(T_k(U,W)\big)=\mathrm{tr}(m_r)\,F(U,W). \qquad\text{(1)}
```

For $F=d_f$ this is the formula for the sum of the determinants in which one column is
multiplied by a fixed matrix. It applies because $m_f$ and $m_r$ commute. Lean proves it with the
adjugate matrix, so the matrix with columns $m_fU$ and $W$ may be singular
(`UnionCorr.Plucker.gammaSpan_trace`).

Apply (1) to $F=d_{P,Q}$. Let $U$ and $W$ be right inverses of $P$ and $Q$, and replace column
$j$ of $U$ by an element $v$ of the kernel of $P$. The right side is zero. On the left only the
term that acts on $v$ can be nonzero, and it equals coordinate $j$ of $P(m_rv)$. Hence
$P(m_rv)=0$. So the kernel of $P$ is an ideal, and the same argument applies to $Q$
(`UnionCorr.Plucker.mul_mem_ker_of_mem_gammaSpan`). This step uses no admitted result.

**The kernels are points of Hilbert charts.** Over the residue field of $S$ the quotient by the
first ideal has a basis of monomials indexed by a diagram. By flatness and Nakayama's lemma the
same monomials form a basis over $S$ (`UnionCorr.Plucker.exists_matchesQuotient`).

**The functional is defined on the output.** Let $f_1,\dots,f_N$ be polynomials, and let $U$ and
$W$ be the matrices whose columns are the coordinates of $f_1,\dots,f_a$ and of
$f_{a+1},\dots,f_N$. The two chart bases differ from the bases given by $P$ and $Q$ by invertible
matrices. So there is a unit $c$ of $S$, the same for all $f_i$, with

```math
L\big(f_1(1)\cdots f_N(N)\big)=c\,d_{P,Q}(U,W).
```

By the definition of the alternation,

```math
d_f(U,W)=\mathrm{alt}\big(f(1)\cdots f(a)\cdot f_1(1)\cdots f_N(N)\big). \qquad\text{(2)}
```

So every function in $\Gamma$ gives a linear functional on $A$. Since $d_{P,Q}$ lies in $\Gamma$
and the labelled products span $D$, the functional $L$ is defined on $A$. By step 1 the triple is a
point of $𝔏$ (`UnionCorr.Plucker.hasUnionInputs_of_mem_gammaSpan`).

### 3. From the union to the section

Assume that the triple is a point of $𝔏$. By step 1, $L$ is defined on $A$, so
$L(w)=\mathrm{alt}(zw)$ for some $z\in A$. The group $S_a\times S_b$ permutes the labels within the
two blocks. It changes $L$ and $\mathrm{alt}$ by the same sign. So $z$ can be replaced by its average
over this group.

Let $B$ be the $S$-span in $A$ of the products $f(1)f(2)\cdots f(a)$, with the same polynomial $f$
at each label of the first block. It is a subalgebra of $A$. The average of every element of $A$
lies in $B$, for the following reasons.

* The sum of the images of an element under $S_a\times S_b$ lies in the algebra generated by the power
  sums $h(1)+\cdots+h(a)$ and $h(a+1)+\cdots+h(N)$, where $h$ is a monomial in $x$ and $y$.
* The sum $h(1)+\cdots+h(N)$ over all labels is the scalar $\mathrm{tr}(m_h)$ in $A$. So the power
  sums of the first block suffice.
* The power sum of the first block is the coefficient of $s$ in the product of the factors
  $1+sh(i)$ over $i\le a$. The values of this polynomial at all complex $s$ lie in $B$, so its
  coefficients lie in $B$. This holds also when $S$ has nilpotent elements.

Hence $z$ is a combination of products $f(1)\cdots f(a)$. By (2) the function $d_{P,Q}$, up to the
unit $c$, is the same combination of the functions $d_f$
(`UnionCorr.Plucker.mem_gammaSpan_of_hasUnionInputs`).

### 4. The rank

**B is a direct summand of A.** The average over $S_a\times S_b$ maps $A$ onto $B$ and fixes $B$.

**The trace of a permutation.** The group $S_N$ acts on $A$, which is free over $S$. The trace of a
permutation $\sigma$ on $A$ is zero if $\sigma\neq1$, and it is $N!$ if $\sigma=1$. The trace is the
value of a function on the chart, because the ordered algebra is projective there. The chart is
reduced and its points with distinct support are dense. So it suffices to prove the two values when
$S=ℂ$ and the $N$ points are distinct.

* Let $\sigma\neq1$, and let $K$ be the set of $v\in A$ such that $w\mapsto vu\sigma(w)$ has trace
  zero for every $u\in A$. Then $K$ is an ideal, and it contains $\sigma(v)-v$ for all $v$ because
  the trace of a product does not depend on the cyclic order. If $K\neq A$, a maximal ideal that
  contains $K$ is an ordering of the points fixed by $\sigma$, and there is none. So $1\in K$.
* The average over $S_N$ is a projection of $A$ onto the scalars, so it has trace 1. The sum of the
  traces of all permutations is therefore $N!$, and only $\sigma=1$ contributes.

**The rank of B.** Let $E:A\to A$ be the sum of the elements of $S_a\times S_b$. Its trace is $N!$ by
the two values above. Its image lies in $B$, and it acts on $B$ as multiplication by $a!b!$. So its
trace is also $a!b!$ times the rank of $B$, and

```math
\mathrm{rank}_S\,B=\frac{N!}{a!\,b!}=\binom{N}{a}
```

(`UnionCorr.Plucker.firstBlockSpan_basis`). This part uses only the flatness theorem.

**From B to Γ.** By (2) an element $z$ of $B$ gives a function in $\Gamma$, and every function in
$\Gamma$ arises in this way. Because the pairing is perfect and the labelled products span $A$, each
coordinate of $z$ in a basis of $A$ is a fixed linear combination of values of this function. These
combinations are defined on all functions of $(U,W)$. Composed with the projection of $A$ onto $B$,
they give a linear map from the module of all functions to $B$ that is an isomorphism on $\Gamma$. So
$\Gamma$ is a direct summand, and it has the rank of $B$
(`UnionCorr.Plucker.gammaSpanRank_holds`).

## The statement for schemes

This section is a written argument. It is not formalized.

Let $G$ be the scheme over $H_N$ of pairs of quotients, of ranks $a$ and $b$, of the tautological
bundle. By part 1 of the theorem the spans $\Gamma$ on the charts form a subbundle of the bundle in
which the determinants $d_{P,Q}$ take their values. The formation of $\Gamma$ commutes with a change
of the base: $\Gamma$ is spanned by the coefficients of $d_f$ as a polynomial in the coordinates of
$f$, by interpolation at complex scalars. So the condition in part 2 defines a closed subscheme $Z$
of $G$, the intersection of $G$ in its Plücker and Segre embedding with a projective subbundle.

On $𝔏$ the output ideal is contained in both input ideals, because this is a closed condition that
holds for disjoint subschemes. So $𝔏$ maps to $G$ over $H_N$. The map is a monomorphism. The scheme
$𝔏$ is proper over $H_N$, because the support of the output determines the supports of the inputs up
to finitely many choices and the Hilbert–Chow morphisms are projective. Hence $𝔏$ is a closed
subscheme of $G$. By part 2 the closed subschemes $𝔏$ and $Z$ have the same points over every local
$ℂ$-algebra. Applying this to the local rings of $𝔏$ and of $Z$ shows that $𝔏=Z$.

## Lean declarations

The declarations are in the namespace `UnionCorr.Plucker`. The umbrella imports all 18 modules.

| Step | Module | Main declarations |
| --- | --- | --- |
| Statement | [`UnionPluckerSection`](../../StanleyConj/UnionPluckerSection.lean) | `segrePlucker` ($d_{P,Q}$), `multiplicationDet` ($d_f$), `gammaSpan` ($\Gamma$), `HasUnionInputs`, `GrassmannianLinearSection` |
| 1 | [`UnionPluckerPairing`](../../StanleyConj/UnionPluckerPairing.lean) | `familyPairing_surjective`, `alternantIdeal_eq_union`, `hasUnionInputs_iff` |
| 2 | [`UnionPluckerTrace`](../../StanleyConj/UnionPluckerTrace.lean) | `gammaSpan_trace`, `mul_mem_ker_of_mem_gammaSpan` |
| 2 | [`UnionPluckerChart`](../../StanleyConj/UnionPluckerChart.lean) | `exists_matchesQuotient` |
| 2 | [`UnionPluckerColumns`](../../StanleyConj/UnionPluckerColumns.lean) | `labelledProduct`, `labelledProduct_ext`, `MatchesQuotient.det_comparison` |
| 2 | [`UnionPluckerDescent`](../../StanleyConj/UnionPluckerDescent.lean) | `generatorFunctional_apply`, `factorsThroughOutput_of_mem_gammaSpan` |
| 2 | [`UnionPluckerInclusion`](../../StanleyConj/UnionPluckerInclusion.lean) | `hasUnionInputs_of_mem_gammaSpan` |
| 3 | [`UnionPluckerSigns`](../../StanleyConj/UnionPluckerSigns.lean) | `outputAlternant_relabel`, `inputAlternant_rename` |
| 3 | [`UnionPluckerPower`](../../StanleyConj/UnionPluckerPower.lean) | `firstBlockSpan` ($B$), `firstBlockSpan_powerSum` |
| 3 | [`UnionPluckerOrbit`](../../StanleyConj/UnionPluckerOrbit.lean) | `blockOrbitSum_mem` |
| 3 | [`UnionPluckerConverse`](../../StanleyConj/UnionPluckerConverse.lean) | `mem_gammaSpan_of_hasUnionInputs`, `hasUnionInputs_iff_mem_gammaSpan` (part 2) |
| 4 | [`UnionPluckerBlock`](../../StanleyConj/UnionPluckerBlock.lean) | `blockTrace`, `firstBlockSpan_split` |
| 4 | [`UnionPluckerDistinct`](../../StanleyConj/UnionPluckerDistinct.lean) | `trace_relabel_eq_zero_of_distinct` |
| 4 | [`UnionPluckerCharacter`](../../StanleyConj/UnionPluckerCharacter.lean) | `exists_relabel_trace`, `trace_relabel_of_distinct` |
| 4 | [`UnionPluckerRegular`](../../StanleyConj/UnionPluckerRegular.lean) | `sum_trace_relabel`, `trace_relabel_zero`, `trace_relabel_one` |
| 4 | [`UnionPluckerBlockRank`](../../StanleyConj/UnionPluckerBlockRank.lean) | `trace_blockTrace`, `firstBlockSpan_basis` |
| 4 | [`UnionPluckerSplitting`](../../StanleyConj/UnionPluckerSplitting.lean) | `split_of_evaluation` |
| 4 | [`UnionPluckerTheorem`](../../StanleyConj/UnionPluckerTheorem.lean) | `gammaSpanRank_holds` (part 1), `GrassmannianLinearSection_holds` |

Three lemmas in `UnionPluckerSection` check the definitions. `segrePlucker_mem_iff_of_isUnit` says
that the condition in part 2 does not depend on the bases of the two quotients. `gammaSpan_eq` says
that $\Gamma$ does not depend on the numbering of the columns. `exists_segrePlucker_eq_one` says that
$d_{P,Q}$ takes the value 1, so it spans a line even when $S$ has nilpotent elements.

## Admitted results

`#sorry_deps` finds two admitted results below `GrassmannianLinearSection_holds`. Both are Haiman's,
from
[*Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*, arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2),
and the proof that [𝔏 is Gorenstein](gorenstein.md#admissions-and-checks) uses the same two.

* `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`: the ordered algebra is flat over the
  chart (Theorem 1, p. 19, and §5.1, p. 57).
* `UnionCorr.Isospectral.haiman2001_prop_3_7_4_orderedChart_pairing`: the pairing
  $\mathrm{alt}(zw)$ is perfect on the reduced chart (Proposition 3.7.4, proof, (44)–(45), p. 19, with
  Propositions 3.7.2 and 3.7.3).

Their docstrings compare the Lean statements with Haiman's and give the dates of these checks. The
theorem adds no admitted result.

## Source

The theorem and its proof come from an unpublished note of this project, *The union is a linear
section of a relative Grassmannian*, 28 December 2026. It is not in this repository. A short search
of the literature on the same day did not find the statement.
