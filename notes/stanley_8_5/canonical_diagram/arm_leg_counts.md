# Which hooks does the triple determine?

Let $T=(\mu,\nu;\lambda)$ have Schur coefficient $c^\lambda_{\mu\nu}=1$.
Pool the boxes of the three partitions, computing each arm and leg in its own
partition. Count the hooks as they occur in the product. This means flipping
the recorded states on $\lambda$ before counting.

**Theorem.** The triple determines the numbers of upper and lower hooks for
each pair $(a,\ell)$ in a common Jack and Macdonald Stanley diagram.
Every assignment with these counts is a weight-zero common diagram. Thus the
only freedom is to permute the effective states within each pair, even across
the three partitions. To write down a diagram, assign the prescribed number
of upper hooks in each class, make the rest lower, then flip the output
states back.

Import [`StanleyConj.SmoothArmLeg`](../../../StanleyConj/SmoothArmLeg.lean).
The theorem [`UnionCorr.StanleySmooth.canonical_arm_leg_counts`](../../../StanleyConj/SmoothArmLeg.lean#L268)
takes only the multiplicity-one hypothesis. The uniqueness argument uses the
Macdonald identity. It does not assert uniqueness for the Jack identity alone.

The [split and pivot rule](tableau_splits.md) computes all counts
directly from the unique LR tableau. Its [Python implementation](../../../scripts/stanley_tableau_hooks.py)
uses no other LR coefficients. The [bounded move formula](truncation_bound.md)
explains how much of the tableau data matters for a given hook length.
The [rigid honeycomb rule](canonical_diagram.md) replaces interpolation
by intersections of row spaces. Lean proves that every valid tree of binary
cuts gives the same ordered diagram. See the [five worked examples](examples.md)
and the [proof companion](proof_guide.md). The split and pivot
algorithm, the bounded move formula and the extension to [intervals](interval_rule.md)
for all root densities on one support have written proofs.

## A finite calculation from the partitions

Write $m(a,\ell)$ for the total number of boxes of type $(a,\ell)$ in the
three shapes. Choose $B$ one greater than the largest arm, taking $B=1$ for
the empty triple. Put

$$ k(a,\ell)=B(a+\ell+1)+a. $$

The calculation below gives a polynomial $H(x)$ from $T$. Starting with
$R_0=H$, compute the following integers and polynomials in order, for $j\ge 1$.

$$ e_j=-[x^j]R_{j-1}(x),\qquad R_j(x)=\frac{R_{j-1}(x)}{(1-x^j)^{e_j}}. $$

For each occurring pair, put $k=k(a,\ell)$. The answer is

$$ n_U(a,\ell)=\sum_{k(i,j)\le k}m(i,j)-\sum_{r=1}^{k}e_r,\qquad n_L(a,\ell)=m(a,\ell)-n_U(a,\ell). $$

Both counts vanish on absent pairs. One sequence of divisions serves all
pairs. Stop at the largest lower exponent. The empty triple requires no divisions.

### Building the polynomial

Use the monomial symmetric functions and scalar product of I. G. Macdonald,
[*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995)](https://academic.oup.com/book/52932),
I (2.1) and VI (1.5). For $\rho$ equal to each of $\mu,\nu,\lambda$, index a
matrix and a column by the partitions of the same size strictly below $\rho$
in dominance order. Set

```math
A_{ij}=\langle m_i,m_j\rangle_{q,t},\qquad b_i=-\langle m_i,m_\rho\rangle_{q,t},\qquad v_\rho=m_\rho+\sum_{i < \rho}(A^{-1}b)_i\,m_i.
```

At the origin the matrix is the positive definite Hall Gram matrix, hence
$A$ is invertible over $\mathbb Q(q,t)$. Orthogonality and monicity give
$v_\rho=P_\rho$ in VI (4.7). This is
[`gramP_eq`](../../../StanleyConj/SmoothArmLeg.lean#L45). The empty system gives
$v_\rho=m_\rho$.

Here is a way to perform all the scalar operations using partitions. In
degree $d$, form the matrix with rows and columns indexed by partitions
of $d$, padding the column index $\beta$ with zeros to length $d$.

$$ C_{\alpha\beta}=[y^\beta]\prod_{r\in\alpha}(y_1^r+\cdots+y_d^r). $$

Each entry counts assignments of the parts of $\alpha$ to labelled slots
with totals $\beta$. Since the product is symmetric, $C$ expands power sums
in monomials. Merging parts reduces the length, and the diagonal is the
product of the factorials of the part multiplicities. Thus $C$ is invertible.
The rows of $C^{-1}$ expand monomials in power sums. If $d_r(\alpha)$
counts parts equal to $r$, the diagonal entries of the scalar product in
power sums are

$$ w_\alpha=\prod_{r\ge 1} r^{d_r(\alpha)}d_r(\alpha)!\left(\frac{1-q^r}{1-t^r}\right)^{d_r(\alpha)}. $$

In particular the Gram entries are entries of
$C^{-1}\mathrm{diag}(w)(C^{-1})^\mathsf{T}$. Write $v_{\rho,\alpha}$
for the power-sum coefficients of $v_\rho$. With $\alpha\sqcup\beta$
denoting multiset union of parts, form

```math
F_T(q,t)=\sum_{\alpha\vdash|\mu|,\,\beta\vdash|\nu|}v_{\mu,\alpha}\,v_{\nu,\beta}\,v_{\lambda,\alpha\sqcup\beta}\,w_{\alpha\sqcup\beta}.
```

This is the expansion of the scalar product of $v_\mu v_\nu$ with $v_\lambda$,
since power-sum multiplication takes multiset union. Lean uses the library's
power-sum representation directly. The matrix $C$ describes how to evaluate
the same expression by finite arithmetic.

Multiply by the lower hooks of all boxes, as in Macdonald VI (8.1) and
(8.3). Cancel denominators **before** substitution.

$$ G_T(q,t)=F_T(q,t)\prod_{a,\ell}(1-q^a t^{\ell+1})^{m(a,\ell)},\qquad H(x)=G_T(x^{B+1},x^B). $$

The resulting $G_T$ is the integral Macdonald pairing. The formula computes
it internally. It needs neither a supplied pairing nor a tangent space.
The Lean definitions are noncomputable and specify an exact finite formula.

## Why the counts are forced

The [multiplicity-one product theorem](../../../StanleyConj/SmoothHornFinal.lean)
gives at least one diagram for $G_T$, so the denominators cancel. In that
diagram the substitution sends a lower hook to $1-x^k$ and an upper hook
to $1-x^{k+1}$. At stage $j$, all remaining exponents are at least $j$.
Only a single nonconstant term of exponent $j$ can contribute to degree
$j$. Thus $e_j$ counts exactly those factors and the division is exact.
[`removeBinomials_prod`](../../../StanleyConj/HookExponent.lean#L55) proves this
for every finite product of positive-exponent binomials.

Compared with the all-lower product, the only factors that cross a cutoff
$k$ are upper choices with lower exponent exactly $k$. The residue of $k$
modulo $B$ gives the arm, and its quotient gives the hook length.
Consequently the difference of cumulative counts gives precisely $n_U$.
This proves [necessity](../../../StanleyConj/SmoothArmLeg.lean#L220) for any
realizing diagram, without the smoothness hypothesis or admitted inputs.

Conversely, grouping by arm, leg and effective state shows that any assignment
with those counts has the same bivariate product. The existing weight-zero
and Jack degeneration theorems apply to every such assignment. This proves
[sufficiency](../../../StanleyConj/SmoothArmLeg.lean#L254) at multiplicity one.
Existence and sufficiency use the [five published inputs](../../../HIGHLIGHTS.md#stanleys-conjecture-85)
of the smoothness and product proof.

## A generating function for the same answer

There is also a short formal-series derivation on paper. The Lean proof uses
the exact divisions above. Let $\mu_{\rm ar}$ denote the arithmetic Möbius
function. Then

```math
(t-q)\sum_{a,\ell} n_U(a,\ell)\,q^a t^\ell=\sum_{r\ge1}\frac{\mu_{\rm ar}(r)}{r}\log F_T(q^r,t^r).
```

Indeed, cancelling the all-lower product gives

$$ F_T(q,t)=\prod_{a,\ell}\left(\frac{1-q^{a+1}t^\ell}{1-q^a t^{\ell+1}}\right)^{n_U(a,\ell)}. $$

Its constant coefficient is one. For a monomial $z$ of positive degree,
the coefficient of $z^d$ in the Möbius sum for $\log(1-z)$ is
$-\frac1d\sum_{r\mid d}\mu_{\rm ar}(r)$, which vanishes unless $d=1$.
Each ratio therefore contributes $q^a t^\ell(t-q)$. To recover a pair
of total degree $a+\ell$, only terms through degree $a+\ell+1$ are needed.
