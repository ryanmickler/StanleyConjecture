# From the union tangent cone to ballot flags on the anti-diagonal

**Written proof.** We compare the restricted K-class of the union with
Euler characteristics of skew-module flags. The two coordinate axes
determine the permutation character of a Koszul complex up to a scalar.
Its invariant part determines the scalar. This uses the ordered resolution
and Haiman's flatness results, without the modified Macdonald character
formula, Jack specialization or the Littlewood–Richardson rule. The
support argument of §3 follows Haiman's own argument in §3.9 of the paper
cited there, restricted to the anti-diagonal. The published inputs are
Theorem 1, Proposition 3.7.3 and Corollary 3.8.2 of that paper. Theorem 2
is not used.

## 1. Statement

Work over ℂ. Write $`T=(\mu,\nu;\lambda)`$ with input sizes $`r,s`$
and output size $`N=r+s`$. Let $`K_T^\vee(z)`$ denote the restriction of
`UnionCorr.corrRestrK` to plane function weights $`x:z`$, $`y:z^{-1}`$
in the output fibre convention. This is the cone K-polynomial in the
product of the three Hilbert tangent spaces. Cancel any excess chart
Euler factor **before** restriction. Write $`[\mathrm{TC}_T]`$ for the
corresponding multidegree, with the third variable recording cone degree.
Both classes are zero off the correspondence.

For a partition $`\rho`$ use one-based row numbers from the bottom,
hook lengths $`h_b`$, and

```math
n(\rho)=\sum_i(i-1)\rho_i,\qquad H(\rho)=\prod_{b\in\rho}h_b,
\qquad C_\rho(z)=z^{-n(\rho)}\prod_{b\in\rho}(1-z^{h_b}).
```

Use the flags $`F_d`$ and ballot locus $`B_\nu`$ of
[Reflection, §2](reflection.md#2-the-flag-formula) on $`I_\mu/I_\lambda`$.
Take these loci empty if containment fails. Write $`\chi_c`$ for compactly
supported Euler characteristic.

**Theorem.** In Laurent polynomials we have

```math
K_T^\vee(z)=C_\mu(z^{-1})\,C_\nu(z^{-1})\,C_\lambda(z)\,\chi_c(B_\nu).
```

Consequently,

```math
\frac{(-1)^N[\mathrm{TC}_T](1,-1,0)}
{H(\mu)\,H(\nu)\,H(\lambda)}=\chi_c(B_\nu).
```

The comparison is through equivariant Euler classes and a termwise
calculation with permutation representations. It gives no map from
the tangent cone to the flag variety. For the
[Petersen triple](petersen_projection.md) a separate argument gives
such a map on an open set. Neither proof has been formalized.

## 2. Split the diagonal Koszul factors

Let $`R_\rho`$ be the coordinate ring of the fibre of the isospectral
Hilbert scheme over $`I_\rho`$, with its labelled coordinates $`x_i,y_i`$.
For $`a=|\rho|`$ and $`\pi\in S_a`$ put

```math
A_\rho(z)(\pi)=\det(1-z\pi\mid ℂ^a)\,
\mathrm{tr}(\pi\mid R_\rho)(z,z^{-1}).
```

Here the trace weights a bidegree $`(i,j)`$ by $`z^{i-j}`$. For nonempty
inputs the ordered resolution gives

```math
K_T^\vee(z)=\frac{1}{r!\,s!}\sum_{g\in S_r,\,h\in S_s}
 A_\mu(z^{-1})(g)\,A_\nu(z^{-1})(h)\,A_\lambda(z)(g\sqcup h).
\qquad\text{(1)}
```

Specifically, use the [local union comparison](../grojnowski_union/k_theoretic_union_theorem.md#how-the-theorem-is-proved).
The Lean inputs in namespace `UnionCorr` are
[nonempty_unionResolutionChart](../../StanleyConj/UnionFKDerivedRestriction.lean),
`UnionResolutionChart.torEuler_eq_fixedUnionEulerValue` and
[UnionResolutionChart.torEuler_eq_corrRestrK](../../StanleyConj/UnionFKJetComparison.lean).
The [fixed trace calculation](../../StanleyConj/UnionFKHallComparison.lean)
is needed only through `fixedUnionEulerValue_eq_hallForm`.

Indeed the ordered labels of the two inputs are identified with the
output labels by a diagonal Koszul complex. In the dual convention
the input traces use inverse plane weights. Taking block invariants
averages the trace. Each cycle of length $`d`$ contributes
$`(1-z^d)(1-z^{-d})`$ from the two coordinates. Assign the first factor
to the output and the second to the block containing that cycle.
This gives (1). Do the comparison first in independent plane variables
and restrict the resulting Laurent identity. In particular no embedding
of a two-variable rational function field at equal parameters is required.

## 3. Two supports from the axes

We prove that the irreducible constituents with nonzero Laurent
coefficient in $`A_\rho`$ occur in **both** of the modules

```math
M^\rho,\qquad \mathrm{sgn}\otimes M^{\rho'}.
```

Here $`M^d`$ is the permutation representation on divisions of the labels
into ordered blocks of sizes $`d_i`$, and $`\rho'`$ is the transpose.

We use Haiman, [*Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
arXiv:math/0010246v2, §§3.7–3.8, Proposition 3.7.3, Theorem 1 and Corollary 3.8.2, pp. 17–19](https://arxiv.org/pdf/math/0010246v2#page=19),
for the finite flat ordered cover of rank $`a!`$ and flatness over the
labelled coordinates of one axis. Exchange the axes as necessary.
The use of Koszul complexes for dominance follows
[§3.9, (57), (59)–(61), pp. 22–23](https://arxiv.org/pdf/math/0010246v2#page=22).
We give the ungraded support calculation by separating the rows.

Let $`P`$ be the finite free ordered algebra over the local Hilbert ring
at $`I_\rho`$. Flatness over the labelled first coordinates makes their
Koszul complex on $`P`$ a resolution of $`P/(x_1,\ldots,x_a)`$.
Tensoring with the residue field gives Euler character $`A_\rho`$.
If an isotypic summand is absent from $`R_\rho/(x_1,\ldots,x_a)`$,
the corresponding summand of the local quotient vanishes by Nakayama.
The group projectors commute with base change, so all its Tor groups
vanish as well. It suffices to identify the ordinary quotient.

Choose distinct constants $`c_i`$. Over the affine line with parameter
$`t`$ take the ideal generated by

```math
x^j\prod_{i:\rho_i>j}(y-tc_i),\qquad 0\le j\le\rho_1.
```

At each $`x`$-degree the monic polynomial displayed generates the
relations in $`y`$, since the earlier polynomials are its multiples.
The box monomials form a free basis. The special ideal is $`I_\rho`$.
For nonzero $`t`$ the scheme is the union of disjoint rows
$`(x^{\rho_i},y-tc_i)`$.

Scaling $`x`$ fixes the whole base. In the pulled-back ordered algebra
the degree-zero summand for this scaling is a vector bundle, with
constant multiplicities of every permutation type by the group
projectors. The algebra is generated over the base by the labels,
so this summand is the quotient by all $`x_i`$. At nonzero $`t`$ each
$`y_j`$ satisfies the squarefree polynomial $`\prod_i(Y-tc_i)`$.
Indeed each labelled point belongs scheme-theoretically to the
universal subscheme, by density of the distinct-point locus on the
reduced ordered cover, before pulling back. Thus the degree-zero
algebra is a quotient of a product of copies of ℂ. Its points are
exactly the orderings of the rows with multiplicities $`\rho_i`$ by
the Hilbert–Chow cycle. It has character $`M^\rho`$, also at zero.

Exchanging coordinates gives $`M^{\rho'}`$ for the quotient by all
$`y_i`$. Its Koszul Euler character at the same plane weights differs
from $`A_\rho`$ by $`(-z^{-1})^a\mathrm{sgn}`$, by the determinant
identity for the inverse permutation. This proves the two bounds.

## 4. Determine the single character and its scalar

For clarity we derive the representation facts needed here without
using the LR rule. Send a class function $`f`$ to

```math
\mathrm{ch}(f)=\frac1{a!}\sum_{\pi\in S_a}f(\pi)\,p_{\mathrm{type}(\pi)}.
```

Counting cycles gives the Hall isometry since a type with $`m_i`$
cycles of length $`i`$ has centralizer order $`\prod_i i^{m_i}m_i!`$.
The induced character formula gives multiplication for induction
from two blocks, by summing over conjugators and then the two blocks.
The trivial and sign characters give $`h_a`$ and $`e_a`$ by expanding
$`\exp(\sum_{i\ge1}p_i t^i/i)`$ and its signed version with the
$`i`$th summand multiplied by $`(-1)^{i-1}`$. Thus $`M^d`$ gives $`h_d`$
and its sign twist gives $`e_d`$, with products over the parts.

Let $`S_\tau`$ be the virtual character

```math
S_\tau=\sum_{w\in S_m}\mathrm{sgn}(w) M^{d(w)},
\qquad d_j(w)=\tau_{w(j)}-w(j)+j,
```

padding to $`m`$ rows and dropping terms with negative parts.
Its characteristic is $`s_\tau`$ by Jacobi–Trudi. These form an
orthonormal basis by the Schur Cauchy identity. Indeed, expand
$`\det((1-X_iY_j)^{-1})`$ by Cauchy–Binet on the geometric series.
Dividing by both Vandermondes gives a sum of products of Schur functions
by the [bialternant formula](../../StanleyConj/SchurFacts.lean).
The Cauchy determinant gives the same quotient as
$`\prod_{i,j}(1-X_iY_j)^{-1}`$, whose logarithm is
$`\sum_{k\ge1}p_k(X)p_k(Y)/k`$. Exponentiating gives inverse
centralizer coefficients in power sums. Take at least $`a`$ variables
on each side in degree $`a`$.
An integral virtual character of norm one is an irreducible up to
sign by character orthogonality. The sign is positive since the
coefficient in $`M^\tau`$ is one by horizontal Pieri.

Repeated horizontal Pieri shows that a constituent $`S_\tau`$ of
$`M^\rho`$ has $`\tau`$ dominating $`\rho`$. The first $`k`$ strips occupy
at most $`k`$ rows. For the sign twist of $`M^{\rho'}`$, vertical Pieri
instead gives $`\tau'`$ dominating $`\rho'`$, or $`\rho`$ dominating
$`\tau`$. The horizontal calculation is in [Reflection, §3](reflection.md).
For the vertical version multiply an alternant by $`e_j`$, adding
one to $`j`$ distinct exponents in all ways. Ties give zero and the
other exponent lists remain strictly decreasing. Hence

```math
A_\rho(z)=\gamma_\rho(z)\, S_\rho.
```

This identity is known. It is the anti-diagonal case of Haiman's Theorem 2,
which gives the character of $`R_\rho`$ by a modified Macdonald polynomial,
combined with $`P_\rho(x;t,t)=s_\rho`$ (Macdonald, *Symmetric Functions and
Hall Polynomials*, 2nd ed., VI (4.14)(i), p. 324). The argument here
determines the scalar without Theorem 2.

The invariant subspace of $`R_\rho`$ consists of constants. Indeed the
ordered bundle has regular representation on the distinct-point locus
and constant multiplicities by flatness on the connected Hilbert scheme.
Divide the last identity by the determinant and average. Expanding
one geometric series per permutation cycle gives

```math
1=\gamma_\rho(z)\,s_\rho(1,z,z^2,\ldots).
```

To compute this specialization, pad to $`L`$ rows and put
$`b_i=\rho_i+L-i`$. The ratio of alternants at the first $`L`$ powers
starting at one is the Vandermonde quotient

```math
z^{n(\rho)}\prod_{i < j}\frac{1-z^{b_i-b_j}}{1-z^{j-i}}
=z^{n(\rho)}\prod_{(i,c)\in\rho}\frac{1-z^{L+c-i}}{1-z^{h_{ic}}}.
```

Indeed the hooks in row $`i`$ are the integers from one to $`b_i`$
excluding $`b_i-b_j`$ for $`j>i`$. The complementary values
$`b_i-h_{ic}=L+c-1-\rho'_c`$ increase strictly with $`c`$ and miss
every $`b_j`$ by considering $`j\le\rho'_c`$ and $`j>\rho'_c`$ separately.
Counting proves the assertion. Taking the formal limit in $`z`$ gives
$`\gamma_\rho(z)=C_\rho(z)`$.

## 5. Identify each flag term and take the lowest degree

Remove the three factors $`C`$ from (1) and expand only $`S_\nu`$.
For each nonnegative composition $`d`$ in that expansion we have

```math
\begin{aligned}
\frac1{r!\,s!}\sum_{g,h} S_\mu(g)M^d(h)S_\lambda(g\sqcup h)
&=\left\langle s_\mu\prod_j h_{d_j},s_\lambda\right\rangle\\ &=\chi_c(F_d).
\end{aligned}
```

The first equality is block induction and the isometry. For the
second, the successive horizontal strips are exactly the coordinate
flags. The inverse images of the subspaces in $`I_\mu`$ are monomial
ideals, and the condition $`yD_{j-1}\subseteq D_j`$ permits at most
one new box per column. Conversely each such chain gives a flag.
Torus localization as in [Reflection, §2](reflection.md#2-the-flag-formula)
computes the Euler characteristic from these flags. The signed sum is
$`\chi_c(B_\nu)`$ by the first-defect reflection in §4 of that proof.
This proves the Laurent identity without evaluating a general Schur
product by LR.

For an empty input the correspondence is the diagonal. At unequal
remaining shapes the class vanishes. At equal shape $`\rho`$ the normal
space is the Hilbert tangent space with anti-diagonal weights
$`\pm h_b`$, giving $`C_\rho(z^{-1})C_\rho(z)`$. The flag sum likewise
gives the Kronecker delta by orthonormality, including the empty triple.

On the correspondence the ambient dimension is $`4N`$ and the cone
dimension is $`2N`$. The codimension moment
[UnionCorr.JackFromFK.codim_moment_eq](../../StanleyConj/UnionJackFromFK.lean)
is a general multidegree calculation. Applying it to the full graded
K-polynomial and then evaluating the weights gives

```math
[\epsilon^{2N}]K_T^\vee(e^\epsilon)=[\mathrm{TC}_T](1,-1,0).
```

The sign convention for exponential substitution has no effect in
even degree. Each input hook contributes $`+h_b`$ and each output hook
$`-h_b`$ to the leading coefficient. This proves the second identity.

## 6. Petersen triple and exact checks

For $`(21,21;321)`$ the two flag terms are a projective plane and a
point, as in [Reflection, §1](reflection.md#1-the-petersen-triple).
Thus

```math
K_T^\vee(z)=2z^{-12}(1-z)^7(1-z^3)^4(1-z^5),
\qquad [\mathrm{TC}_T](1,-1,0)=810=2\cdot3\cdot3\cdot45.
```

Run `python3 -B checks/lr_union_axis.py 6`.
The [script](../../checks/lr_union_axis.py) constructs the ordered
fibres by the alternating pairing in Haiman,
[§3.7, Proposition 3.7.3, (40)–(43), pp. 17–18](https://arxiv.org/pdf/math/0010246v2#page=17).
It checks the Koszul character on 210 conjugacy classes across 30
shapes, then compares (1) with independently enumerated ballot words
for all 1,110 size-matching triples through output size six, including
empty blocks. All Laurent polynomials agreed, with 294 nonzero.
This tests the ordered trace. For the Petersen triple the script
also computes the cone polynomial independently using the
[Plücker calculation](../../checks/check_flow_tangent_cone.py).
All 25 nonzero terms agreed, the moments below degree 12 vanished
and the degree-12 coefficient was 810.
