# Stanley 8.5 from the union correspondence and the Horn inequalities

**Statement (S).** If the Schur coefficient $c^\lambda_{\mu\nu}$ is one,
the union correspondence is smooth at the monomial point of $(\mu,\nu;\lambda)$.
Its tangent cone is a linear space of dimension $`2\,|\lambda|`$.

This gives both conclusions of [Stanley (1989), Conjecture 8.5, equation (58), p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36).
The norm-cleared Jack pairing has one hook per box of the three diagrams,
with $|\lambda|$ upper and $|\lambda|$ lower hooks. A single diagram of weight
zero gives the Jack pairing and the Macdonald coefficient. The [five Lean proofs](../../StanleyConj/SmoothHornFinal.lean)
use the [published inputs listed in Highlights](../../HIGHLIGHTS.md#stanleys-conjecture-85).
Two of the three enter through Statement $F_{K}$ ([proof](../../StanleyConj/UnionFKTheorem.lean)).

## Reading the Lean proof

Import `StanleyConj.SmoothHornFinal`. For the general statement use
`UnionCorr.StanleySmooth.statementS_holds`. For a given triple, the version
below also specifies the dimension.

```lean
import StanleyConj.SmoothHornFinal

open UnionCorr

example {μ ν lam : YoungDiagram} (hc : lrCoeff μ ν lam = 1) :
    KTT.SmoothAtDim (μ, ν, lam) (2 * lam.size) :=
  StanleySmooth.Horn.smoothAtDim_of_one hc
```

Start with [the induction](#4-smoothness-and-stanleys-product). Its key
move is to consider **all points fixed by scaling the first coordinate**
in a chart. This allows the proof to move away from the monomial point
while retaining a pair of tangent vectors with nonzero pairing. The
tangent vectors themselves need not be fixed.

| Question | Where to look in Lean |
| --- | --- |
| Why does the monomial point belong to the union? | [`onUnion_of_one`](../../StanleyConj/SmoothHornDetection.lean#L134) applies the consequence of $F_{K}$. |
| Why does isotropy suffice? | [`smoothAtDim_iff_tanAt_isotropic`](../../StanleyConj/SmoothTangentCriterion.lean#L204) compares the tangent dimension with the local dimension. |
| What does a tight Horn inequality detect? | [`relativeX_not_tangent`](../../StanleyConj/SmoothHornTangent.lean#L122) tests the infinitesimal translations in §1. |
| Why is there a detecting inequality for nonempty inputs? | [`obstruction_or_transpose`](../../StanleyConj/SmoothHornDetection.lean#L159) uses the [flag argument](#flag-proof-of-lemma-3-used-in-lean) in §2. |
| Why must the support split if isotropy fails? | [`separated_of_nonisotropic`](../../StanleyConj/SmoothHornSeparation.lean#L161) produces a fixed point with nonzero relative trace by [algebraic separation](#algebraic-separation-in-lean). |
| How does the proof reduce the output size? | [`fixed_decomposition`](../../StanleyConj/SmoothHornFixedDecomposition.lean#L105) gives either [translation to the origin](../../StanleyConj/SmoothHornMove.lean#L442) or [two smaller factors](../../StanleyConj/SmoothHornEtale.lean#L156). |
| Why do both factors have multiplicity one? | [`of_split`](../../StanleyConj/SmoothHornInduction.lean#L86) uses positivity, the row-union inequality and integrality. |

*Proof of 11 December 2026, revised 12 December 2026.*

## Conventions and inputs

Work over $ℂ$. Write $H_d$ for the Hilbert scheme of $d$ points of the plane, with $H_0$ a point. For partitions $T=(\mu,\nu;\lambda)$ put $a=|\mu|$, $b=|\nu|$, $N=a+b=|\lambda|$ and $c(T)=c^\lambda_{\mu\nu}$. Let $X$ be the reduced closure in $H_a\times H_b\times H_{N}$ of the graph of union on disjoint supports. On a monomial chart, [`unionIdeal`](../../StanleyConj/UnionChart.lean#L188) is the vanishing ideal of that graph. By Fogarty's theorem, as stated in [Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, v2, Proposition 3.2.2, p. 8](https://arxiv.org/pdf/math/0010246v2#page=8), $H_d$ is smooth and irreducible of dimension $`2\,d`$. Thus $X$ has dimension $`2\,N`$ and the graph on distinct reduced points is dense.

Number rows from 1 and pad with zeros. The ideal of $\rho$ contains $x^{\rho_i}y^{i-1}$ for all $i$, and these monomials generate it. Denote the monomial triple by $p_{T}$. The K-theoretic product identity $F_{K}$ has the following consequence for membership.

$$ c(T)>0\quad\Longrightarrow\quad p_{T}\in X. $$

This is [`onUnion_of_lrCoeff`](../../StanleyConj/StanleySmoothS.lean#L141).
Off the union the Macdonald coefficient vanishes, whereas at $q=t=0$ it
has value $c(T)$. In the other direction, §1 proves
[`positive_of_onUnion`](../../StanleyConj/SmoothHornSupport.lean#L128)
using the Horn criterion.

For a $k$-subset $`I=\{i_1 < \cdots < i_k\}`$ of $`\{1,\ldots,n\}`$ put $\pi(I)=(i_k-k,\ldots,i_1-1)$. Write $\rho(I)=\sum_{i\in I}\rho_i$. A Horn inequality here is

$$ \lambda(K)\le\mu(I)+\nu(J),\qquad c^{\pi(K)}_{\pi(I),\pi(J)}>0,\quad 1\le k < n. $$

We use [Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, v3, (10), Theorems 11–12, (18) and Theorem 17, pp. 5, 14–15, 32](https://arxiv.org/pdf/math/9908012v3#page=14). For partitions of length at most $n$ satisfying the size equality, these inequalities characterize positivity of the Littlewood–Richardson coefficient and equivalently existence of Hermitian matrices with spectra $\mu,\nu,\lambda$ such that the first two sum to the third. The involution on symmetric functions gives simultaneous conjugation invariance. [Gutschwager, v3, §2, p. 3](https://arxiv.org/pdf/0904.4778v3#page=3) records this known symmetry without proof. We also use [Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor products II*, v2, §6.1, p. 26](https://arxiv.org/pdf/math/0107011v2#page=26). They prove Fulton's conjecture that stretching every part by the same positive integer preserves multiplicity one. By transposing, repeating every row the same number of times also preserves multiplicity one. Lean proves the Horn criterion and the stretching theorem ([hives and puzzles](../hive_library/hives_and_puzzles.md)).

## 1. A polynomial identity giving all Horn equations

**Scope in Lean.** The [polynomial tests](../../StanleyConj/SmoothHornTests.lean)
specialize the output to the monomial point. They treat the translations
of the two inputs over the dual numbers needed for the tangent equation.
Lemmas 1 and 2 below give the more general written argument for homogeneous
deformations.

On a chart let $R$ be the output tautological algebra, locally free of rank $N$. In its $k$-fold tensor power over the chart ring write $x_j,y_j$ for the two coordinate classes in slot $j$. Choose $k$ polynomials $f_i$ in the first input ideal and $k$ polynomials $g_i$ in the second, with coefficients regular on the chart. Use an indeterminate $t$ and independent variables $z_j$. Form the polynomial

```math
B(t,z)=\frac{\det(f_i(t,z_j))_{i,j=1}^k\,\det(g_i(t,z_j))_{i,j=1}^k}{\prod_{i < j}(z_j-z_i)}.
```

Each determinant is divisible by the Vandermonde, so $B$ still contains one Vandermonde factor. Division is performed before evaluation. Consider the Laurent expansion at infinity

$$ ℛ(t)= B(t,y_1,\ldots,y_k)\prod_{j=1}^k(t-x_j)^{-1}\quad\text{in } R^{\otimes k}((t^{-1})). $$

**Lemma 1.** On $X$ this series is a polynomial in $t$. All its negative coefficients vanish as sections, including after base change to dual numbers.

**Proof.** Each coefficient is regular since the inverse is expanded at infinity. On the dense graph of reduced points with all abscissas distinct and all ordinates distinct, evaluate on any ordered $k$-tuple of output points. Repetitions give zero by the remaining Vandermonde. Otherwise the denominator has simple roots. At each root $t=x_j$ the corresponding point is in one of the two inputs, so column $j$ of the corresponding determinant vanishes. The Vandermonde is nonzero at this tuple. Thus all poles cancel. These evaluations detect the full tensor algebra on that locus. The coefficients vanish everywhere on $X$ by local freeness and reducedness. This proves the base change assertion. ∎

For an ideal homogeneous in $y$ on the chart of $\rho$, write $p_{\rho,i}(x)$ for the monic polynomial defining row $i$. Thus the ideal in degree $i-1$ is generated by $p_{\rho,i}(x)y^{i-1}$ and $\deg p_{\rho,i}=\rho_i$, with $p_{\rho,i}=1$ on padded rows. This description works over dual numbers as well. The standard monomials in each row are a basis and the normal form of the next power gives its monic relation. Multiplication by $y$ gives $p_{\rho,i+1}\mid p_{\rho,i}$.

**Lemma 2.** On this homogeneous locus in $X$, including infinitesimal families, for every Horn index triple with $n=\ell(\lambda)$,

$$ \prod_{r\in K}p_{\lambda,r}(t)\ \mid\ \prod_{i\in I}p_{\mu,i}(t)\prod_{j\in J}p_{\nu,j}(t). $$

**Proof.** In Lemma 1 use the selected row relations of the two inputs. These are restrictions of chart sections obtained by subtracting the normal form of each boundary monomial, so Lemma 1 applies even to a nonreduced base. After factoring the row polynomials out of the determinants, the remaining polynomial is

$$ \frac{\det(z_j^{i_s-1})_{s,j}\det(z_j^{j_s-1})_{s,j}}{\prod_{i < j}(z_j-z_i)}=\sum_L c^{\pi(L)}_{\pi(I),\pi(J)}\det(z_j^{l_s-1})_{s,j}. $$

Here $`J=\{j_1 < \cdots < j_k\}`$, and $L$ ranges over increasing positive $k$-tuples with no upper bound. This is the Schur bialternant formula followed by the Schur product rule in $k$ variables. Write $`K=\{r_1 < \cdots < r_k\}`$. Extract from $ℛ(t)$ the coefficient of the tensor of standard monomials

$$ \bigotimes_{s=1}^k x^{\lambda_{r_s}-1}y^{r_s-1}. $$

All selected output widths are positive. The inverse factors preserve rows, so only $L=K$ and its identity permutation contribute. In a row with monic relation $p(x)$ of positive degree $d$, the coefficient of $x^{d-1}$ in $(t-x)^{-1}$ is $1/p(t)$, since modulo $p(x)$ the inverse equals

$$ \frac{p(t)-p(x)}{(t-x)p(t)}. $$

The extracted coefficient is therefore the nonzero index coefficient times the quotient of the two products in the assertion. Lemma 1 makes it a polynomial. The index coefficient is invertible over any complex base. Since the denominator is monic, multiplying the Laurent series identity through gives the polynomial divisibility even over a nonreduced base. ∎

**Consequences.** At a monomial triple in $X$, both inputs are contained as diagrams in the output, since the output ideal is contained in each input ideal by closedness. Hence $n=\ell(\lambda)$ suffices. Taking degrees gives all Horn inequalities. The Horn criterion then proves $c(T)>0$ whenever $p_{T}\in X$ (the empty case is immediate).

At a tight inequality the two monic products agree because their degrees are equal. In particular on a first-order homogeneous deformation, if the coefficient one below the leading term of $p_{\rho,i}$ is $-\epsilon q_{\rho,i}$, with $q_{\rho,i}=0$ on padded rows, then

$$ \sum_{r\in K}q_{\lambda,r}=\sum_{i\in I}q_{\mu,i}+\sum_{j\in J}q_{\nu,j}. $$

Consider the ambient tangent vector $D$ translating the first input in $x$ with velocity $b$, the second with velocity $-a$, and fixing the output. Translation in $x$ preserves homogeneity in $y$. Its three lists of $q$ are $b\mu,-a\nu,0$, respectively. Thus

$$ b\mu(I)-a\nu(J)\ne0\quad\text{at a tight inequality}\quad\Longrightarrow\quad D\notin T_{p_{T}}X. $$

One can therefore specify an equation in the ambient chart. Take the coefficient of $t^{-1}$ in the tensor coordinate from Lemma 2 using the normal-form lifts of the row relations. For a tight index triple it vanishes on $X$ and its derivative along $D$ is

$$ -c^{\pi(K)}_{\pi(I),\pi(J)}\big(b\mu(I)-a\nu(J)\big). $$

Indeed on the translated dual-number point the numerator in the quotient is a product of powers of $t-\epsilon b$ and $t+\epsilon a$, and the denominator is the same total power of $t$. Thus the obstruction comes from a regular equation before restriction to the homogeneous locus.

## 2. A tight inequality detecting relative translation

**Lemma 3.** If $a,b>0$ and $c(T)=1$, then for $T$ or its simultaneous transpose, in the rank given by the length of the corresponding output, some tight Horn inequality has $b\mu(I)-a\nu(J)\ne0$ in that orientation.

**Perturbations for both proofs.** Suppose the conclusion fails in both orientations. For sufficiently large positive integers $h,m$ the four triples

$$ U_\pm=\big((h\pm b)\mu,(h\mp a)\nu,h\lambda\big),\qquad W_\pm=\big((m\pm b)\mu^t,(m\mp a)\nu^t,m\lambda^t\big) $$

are Schur-positive. Indeed the sizes match, the factors multiplying the partitions are positive, every tight inequality remains an equality by the supposition, and all finitely many strict inequalities hold for large enough $h,m$. Apply the Horn criterion separately to the two ranks.

Write $R_j$ for the operation that repeats each row $j$ times in all three diagrams.
Both the flag proof and the [alternative eigenbasis proof](#alternative-eigenbasis-proof-of-lemma-3)
start with these four positive triples.

### Flag proof of Lemma 3 used in Lean

We test when a system of linear equations has only the zero solution. The link with the Schur coefficient comes from the nonvanishing and diagonal evaluations in [Belkale, *Geometric proof of a conjecture of Fulton*, v1, Definition 2.4, (2.2), (3.1)–(3.2) and §3.5, pp. 3–6](https://arxiv.org/pdf/math/0511664v1#page=6).

For a triple in a rectangle of height $r$ and width $w$, take three ordered bases of $ℂ^r$ and three of the dual of $ℂ^w$. Write the vectors as rows of matrices $A_s,B_s$, where $s$ indexes the three sides. Test a matrix $M$ of size $r\times w$ by setting the entries of $A_s M B_s^t$ equal to zero on each input diagram and outside the output diagram. Call the pair of lists transverse if the equations force $M=0$.

In Belkale's notation take $n=r+w$. The weights are the two inputs and the rotated complement of the output. The first $k$ covectors cut out a subspace of dimension $w-k$. Thus for a part of size $k$ the image of the corresponding basis vector must lie in the common kernel of these first $k$ covectors. The earlier basis vectors already satisfy that condition since the parts decrease. On the output side reverse both orders. This gives exactly the tests above. The size equality makes the product a class of top degree. Its intersection number is $c(T)$ by [Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, v3, (21)–(23), pp. 16–17 and Proposition 3, p. 22](https://arxiv.org/pdf/math/9908012v3#page=17).

**Why we can exchange the two lists of bases.** By
[Belkale, v1, §3.5](https://arxiv.org/pdf/math/0511664v1#page=6),
the pair $(A,B)$ is transverse exactly when the section indexed by $B$
is nonzero at $A$. The section space has dimension $c(T)$. The diagonal
evaluations give a transverse pair whenever $c(T)>0$.

Suppose $c(T)=1$ and both $(A,B)$ and $(A',B')$ are transverse.
The sections indexed by $B$ and $B'$ are nonzero, hence proportional.
The second is therefore nonzero at $A$ too. This is the
[recombination step](../../StanleyConj/SmoothHornSections.lean) that gives
transversality of $(A,B')$.

**Why the blocks can share a basis.** Two positive triples in the same
rectangle admit a [common second list](../../StanleyConj/SmoothHornFlagOpen.lean)
$B$. For each triple choose a transverse pair and fix its first list $A$.
At that pair the coefficient matrix has a left inverse. Keep this inverse
fixed and multiply it by the coefficient matrix as $B$ varies. The determinant
of the resulting square matrix, times the three basis determinants, is a
polynomial in $B$ that is nonzero at the chosen pair. The product of the
two polynomials takes a nonzero value over $ℂ$.

**Two splittings of one rectangle.** Let $D(p,q)$ replace each box by
a rectangle of height $p$ and width $q$. Set $r=\ell(\lambda)$ and
$w=\lambda_1$. The triple $`D(2\,m,2\,h)T`$ has multiplicity one by
stretching and conjugation. Construct two transverse pairs for it.

- Split the rows into the two triples $`2\,h\,W_\pm^t`$ with $`m\,r`$ rows each.
  Each input fits in its output by positivity. Interleave rows on each
  side in the original order, padding the lists with empty rows. Each
  positive row occurs with the required total multiplicity. Use a common
  second list and put the first bases in separate diagonal blocks. The
  two systems of equations determine the two row blocks separately.
- Split the columns using $`R_{2\,m}U_\pm`$ with $`h\,w`$ columns each.
  The transposed construction gives a transverse pair with the second
  bases in separate blocks.

**Counting in the upper right block.** Combine the first bases of the row
split with the second bases of the column split. The pair is transverse,
so even a matrix supported on a single block must vanish if it passes
all the tests. Restrict to the upper right block. It uses the plus
perturbation for rows and the minus perturbation for columns.
In the corresponding block orders the other entries vanish automatically.
The tests left are exactly those for

$$ \big(D(m+b,h-b)\mu,\ D(m-a,h+a)\nu,\ D(m,h)\lambda\big). $$

The output contributes one equation for each position outside its
diagram. Subtracting these equations from the number of unknowns
leaves its area. Each input contributes one more equation per box.
Thus the [excess of unknowns over equations](../../StanleyConj/SmoothHornCount.lean)
is

$$ mh(a+b)-(m+b)(h-b)a-(m-a)(h+a)b=ab(a+b)>0. $$

The system admits a nonzero solution, contradicting transversality. ∎

The Lean declarations are `UnionCorr.StanleySmooth.Horn.detecting_or_transpose` and `UnionCorr.StanleySmooth.Horn.obstruction_or_transpose` in [SmoothHornDetection.lean](../../StanleyConj/SmoothHornDetection.lean).

### Alternative eigenbasis proof of Lemma 3

This written proof uses the same perturbations and an invariant function on three eigenbases. For partitions $\alpha,\beta,\gamma$ of length at most $d$, use the irreducible polynomial representations $V_\rho$ of $G=GL_d(ℂ)$ with highest weights $\rho$. The space of invariant linear forms on

$$ V_\alpha\otimes V_\beta\otimes V_\gamma^\vee $$

has dimension $c^\gamma_{\alpha\beta}$. Evaluate a form on three independent translates of two highest vectors and the covector dual to the highest vector of $V_\gamma$ (zero on the other weight spaces). This gives a regular function of three invertible matrices. The realization is injective because the translates in each irreducible space span it. Choose unit vectors in invariant Hermitian metrics for the compact unitary group.

In this realization pointwise products add the three weights, with the output still dualized. Indeed the tensor of two highest vectors generates the Cartan component of weight the sum, and the tensor of the two dual covectors generates its dual by the lowest weight rule. Restrict the tensor product of the forms to these components. The reference vectors can be chosen compatibly by using the tensors of initial exterior products of the standard basis, one exterior product per column, and their duals. Since $G^3$ is irreducible, multiplication by a nonzero function is injective. In particular adding a Schur-positive triple componentwise can only increase or preserve the coefficient. The same holds for multiset union of rows by transposition.

**Nonvanishing at eigenbases.** Suppose $A+B=C$ are Hermitian matrices with decreasing spectra $\alpha,\beta,\gamma$. Fix ordered orthonormal eigenbases, one for each matrix. For some positive integer $s$, an invariant function for $(s\alpha,s\beta;s\gamma)$ is nonzero at these three bases. This is the moment map argument for flags in [Fulton, v3, §§7–8, especially (33), pp. 29–30](https://arxiv.org/pdf/math/9908012v3#page=30). Here is a proof in the tensor realization to specify the nonvanishing at these particular bases.

Let $v$ be the unit tensor at the prescribed eigenbases. For every Hermitian $H$, differentiating in the diagonal group action gives

```math
\left.\frac{d}{dt}\right|_{t=0}\lVert\exp(tH)v\rVert^2=2\mathrm{tr}(H(A+B-C))=0.
```

For an initial unit wedge the derivative is twice the trace on its span, by differentiating the Gram determinant. Summing over columns gives the eigenvalue coefficients, with the negative sign from the dual. The squared norm is convex in real $t$ by diagonalizing $H$. By polar decomposition the orbit therefore has norm at least one. Its Zariski closure misses zero, since a complex algebraic orbit is constructible and a dense open subset of its irreducible closure is also dense in the complex topology. Choose a polynomial equal to one on the closure and zero at zero. Average over the unitary group. The result is invariant under $G$ by Zariski density. Some positive homogeneous component of degree $s$ is nonzero at $v$. Polarize and restrict to the three Cartan powers. The evaluation there is the same nonzero value, as required.

The row multiset union of $W_+^t$ and $W_-^t$ is $`P:=R_{2\,m}T`$. Realize the two transposed triples by Hermitian sums, padding each block to $`m\,\ell(\lambda)`$. This is possible because each positive input fits in its output. Take the direct sum to get a Hermitian realization of $P$. Order the three eigenbases decreasingly, keeping each basis vector in one of the two blocks. Ties may be ordered arbitrarily.

The coefficient of $P$ and of every horizontal stretch of $P$ is one by the stretching theorem in the two orientations. On the other hand the triples $`R_{2\,m}U_\pm`$ are positive by transposition and addition. They add componentwise to $`2\,hP`$. Choose one nonzero invariant function for each. Their product $F$ is a nonzero invariant function for $`2\,hP`$.

At the chosen eigenbases $F$ must be nonzero. In fact the preceding nonvanishing argument gives a function $L$ for $sP$ nonzero there. The functions $F^s$ and $`L^{2\,h}`$ are both nonzero and proportional in the one-dimensional space for $`2\,h sP`$.

Now act by a scalar $z$ on the first Hermitian block and by the identity on the second. On the tensor for $`R_{2\,m}U_+`$ at these bases this acts by $z$ to the power

$$ (h+b)(m+b)a+(h-a)(m-a)b-hm(a+b)=ab(a+b)>0. $$

Indeed the entries on the first block of the first spectrum are the parts of $\mu$ each repeated $m+b$ times, multiplied for this tensor by $h+b$. The second spectrum has the two minus signs, and the output contributes with the dual sign. Ties cause no ambiguity since the new weights are constant on the old equal-eigenvalue blocks. An invariant form vanishes on a vector of this nontrivial character. The first factor of $F$ therefore vanishes at the chosen bases, a contradiction. ∎

## 3. Separation of supports inside the singular locus

On a chart let $X_0,Y_0$ be the matrices of multiplication by $x,y$. The form $`\omega_d=\mathrm{tr}(dX_0\wedge dY_0)`$ agrees on reduced configurations with the sum of the forms $dx_i\wedge dy_i$ at the points. To check this and nondegeneracy, frame the quotient vector space and record also its cyclic vector $v$, the image of 1. A commuting pair with cyclic vector gives the ideal as the kernel of evaluation on $v$, and this works in families on the open set where the chosen monomials on $v$ form a basis.

On the space of pairs of matrices, the trace form is symplectic by the perfect trace pairing. The tangent equation for a variation $(P,Q)$ is

$$ [P,Y_0]+[X_0,Q]=0. $$

Its solution space is the symplectic orthogonal of the simultaneous conjugation directions, by cyclicity of trace. Those directions lie in the solution space, so they are exactly the radical there. Adding the cyclic vector adds arbitrary vector variations to the radical. Each such variation is induced by a change of frame commuting with both matrices, since polynomial expressions in the pair applied to $v$ span the whole space. Thus the radical upstairs consists exactly of the frame directions. The form descends and is nondegenerate on the Hilbert scheme. In a simultaneous diagonal frame on the distinct locus it has the stated expression. Scaling $x$ by $z$ multiplies it by $z$.

On the product use $\omega=\omega_a+\omega_b-\omega_{N}$, with pullbacks implicit. The graph on distinct points is Lagrangian by the expression there. Consequently the ideal of $X$ is closed under Poisson brackets. Indeed, for two functions vanishing on $X$, their Hamiltonian fields are tangent on this dense graph, so their bracket vanishes there and hence on the reduced closure.

Let $s_\mu,s_\nu$ be the traces of multiplication by $y$ on the two
input quotients. The **relative trace** is $`b\,s_\mu-a\,s_\nu`$. On
$X$ the output cycle is the sum of the input cycles. If the output is
supported at a single ordinate $u$, these traces are $`a\,u`$ and $`b\,u`$,
so the relative trace is zero.

The next two arguments give the algebraic statements used in Lean.
For the conclusion, continue from [binary splitting](#binary-splitting-in-lean)
to [the induction](#4-smoothness-and-stanleys-product).
[The analytic versions](#analytic-versions-of-lemmas-4-and-5) also prove
proximity and a product decomposition of germs.

### Algebraic separation in Lean

Assume the relative translation $D$ lies outside the union tangent space
at the monomial point. Given a pair of tangent vectors with nonzero
pairing there, we seek another such pair at a fixed point on the same
chart with nonzero relative trace.

Write $\Omega$ for the matrix of the product trace form on the ambient chart coordinates. Choose chart equations whose differentials at zero form a basis of the annihilator of the product Hilbert tangent space. Let $C$ be their Jacobian matrix, and take $f$ in the union ideal with $df_0(D)\ne0$. Form the polynomial system

```math
A=\begin{pmatrix}\Omega&C^t\\C&0\end{pmatrix},\qquad Z=\det(A)\,\mathrm{adj}(A)\binom{\nabla f}{0}.
```

At zero the constraints are independent and the trace form is
nondegenerate on their common kernel. Thus $A(0)$ is invertible.
The adjugate gives the polynomial identity

$$ A Z=\det(A)^2\binom{\nabla f}{0}. $$

**Tangency on the disjoint graph.** Enlarge the union tangent space by all
the auxiliary coordinates. This space is isotropic for the pairing with
matrix $A$. The lower bound on the union dimension gives it at least half
the dimension of the augmented space.

Where $A$ is invertible, the enlarged space therefore equals its right
orthogonal. The displayed identity puts $Z$ in this orthogonal because
$df$ annihilates union tangents. Where $A$ is singular, the extra factor
$\det(A)$ makes $Z$ zero. In both cases the first component $H$ is tangent
along the disjoint graph. Differentiation along $H$ therefore preserves
its vanishing ideal.

**The derivative at the monomial point.** In border coordinates both multiplication matrices change under translation. If an excluded monomial has abscissa exponent $j$, its first correction at speed $v$ is $jv$ times the predecessor in the same row, provided that predecessor is standard. The correction is zero otherwise. The change of monomial basis contributes a commutator to each matrix. [The trace pairing](../../StanleyConj/SmoothHornTranslation.lean) cancels these commutators. With the translation vector in the first argument, the [polynomial field](../../StanleyConj/SmoothHornField.lean) therefore satisfies

```math
d(b\,s_\mu-a\,s_\nu)_0(H(0))=\omega(D,H(0))=\det(A(0))^2\,df_0(D)\ne0.
```

**Keeping the point fixed under scaling.** Let $R$ be doubling in the abscissa, diagonal with eigenvalues $c_i$ on the chart coordinates. For each moving coordinate replace $H$ by

```math
p\longmapsto R\,H(R^{-1}p)-c_iH(p).
```

The new field is still tangent. On the fixed locus its entry at index $j$ is the previous entry times $c_j-c_i$. This kills the entry at index $i$ and preserves previous zeros. Since the trace is invariant, its derivative at zero is multiplied by $1-c_i\ne0$. The [resulting field](../../StanleyConj/SmoothHornScale.lean) preserves the ideal of the fixed coordinate subspace.

**Keeping the pairing nonzero.** For a nonisotropic pair $v,w$, impose the equations of the union and fixed subspace on $p$ and the union tangent equations on $v,w$. The lifted field is

$$ (H(p),dH_p(v),dH_p(w)). $$

Differentiation by this field preserves the ideal of the equations by the product rule. It also preserves the radical. Indeed if $g^{n+1}$ lies in a stable ideal and $\delta$ is its derivation, then $g^n\delta g$ lies there as well. For $n>0$ this puts $(g\delta g)^n$ in the ideal. Induction on the exponent shows that $\delta(g\delta g)$ vanishes on the zero set. There it equals $(\delta g)^2$. The case $n=0$ is immediate by stability.

The product of the relative trace with $\omega(v,w)$ has nonzero derivative at the initial triple. It cannot vanish at all complex zeros of the incidence equations, by the Nullstellensatz and radical stability. This gives [the separated point](../../StanleyConj/SmoothHornSeparation.lean).

### Binary splitting in Lean

A point fixed by scaling $x$ has support on the $y$-axis. Otherwise its
finite support would contain an infinite scaling orbit. The
[fixed-point decomposition](../../StanleyConj/SmoothHornFixedDecomposition.lean)
therefore groups the support cycles by ordinate. Under doubling, the eigenspace with eigenvalue $2^j$ has dimension equal to the height of column $j$. For a single ordinate the translated ideal is monomial by nilpotence in each eigenspace. For several ordinates, split off one of them by the Chinese remainder theorem. Each column height adds under this split, and the output lengths of the two groups are positive.

The [étale comparison](../../StanleyConj/SmoothHornEtale.lean) lifts a tangent
vector over the dual numbers through each of the three disjoint-union
charts. The pullback of the reduced union remains reduced. The determinant
identifying the output basis with the two input bases is a non-zero-divisor
on the reduced union, and flatness preserves this property.

Restrict to the open set where each output block is disjoint from both
inputs of the other block. There the equations for the two smaller unions
hold wherever the determinant is invertible. We can cancel the determinant
in the coordinate ring **before** specializing to the dual numbers.
This [order of operations](../../StanleyConj/SmoothHornEtaleJet.lean#L62)
matters because the determinant may vanish at the point of interest.

Each of the three disjoint graphs adds its two local trace pairings.
Adding the two input identities and subtracting the output identity
expresses the global pairing as the sum of the two smaller pairings.
Thus isotropy on the two smaller unions implies isotropy at the split point.

### Analytic versions of Lemmas 4 and 5

**Lemma 4.** Suppose $p_{T}\in X$ is singular, and the relative translation vector $D$ of §1 is outside $T_{p_{T}}X$. Then arbitrarily near $p_{T}$ there are singular points of $X$ fixed by scaling $x$ whose output has at least two support points.

**Proof.** On the invariant affine monomial chart choose a function $f$ in the ideal of $X$ with $df(D)\ne0$ at $p_{T}$. Such a function exists by the definition of the Zariski tangent space. Take its component of degree one under scaling $x$, with the convention $f(z\cdot p)=z f(p)$. The ideal is stable, and this component retains the derivative since $D$ has point weight one. Let $\iota_{H_f}\omega=df$. The field $H_f$ commutes with scaling $x$ because the form and the function have the same character.

Its local holomorphic flow preserves $X$. Indeed the derivatives of local ideal generators along the field are linear combinations of these generators, so their values along a trajectory satisfy a homogeneous linear system. The inverse flow also preserves $X$, hence singular points map to singular points. The trajectory starting at $p_{T}$ remains fixed by scaling $x$, by equivariance and uniqueness of the local flow. Equivalently one can apply equivariance for the unit circle and use its Zariski density in the scaling torus.

The relative translation field satisfies

$$ \iota_D\omega=d(b s_\mu-a s_\nu) $$

on the distinct locus, hence everywhere. Therefore the derivative of $b s_\mu-a s_\nu$ on the trajectory at zero is $-df(D)\ne0$. The relative trace therefore becomes nonzero arbitrarily near the monomial point, which excludes a single support point. ∎

**Lemma 5.** Let a point of $X$ on the monomial chart of $T$ be fixed by scaling $x$. At each support ordinate $u$, its local triple is a translate of a monomial triple $T_u$ on the corresponding smaller union correspondence. The three original partitions are obtained by taking the multiset union of the rows of the respective local partitions. The germ of $X$ there is the product of the germs for these triples.

**Proof.** On the chart of $\rho$, write the ideal in $x$-degree $j\ge0$ as $x^j(p_j(y))$. Its monic polynomial has degree $\rho^t_{j+1}$ by the standard monomial basis, and $p_{j+1}\mid p_j$. At an ordinate $u$ all other factors are units, giving a translated monomial ideal with column heights $`\mathrm{ord}_u p_j`$. Their sums over $u$ give the original heights, which is exactly the assertion about rows.

For the germ, choose pairwise disjoint small analytic neighborhoods of the support points. A nearby finite scheme with the prescribed lengths in these neighborhoods is uniquely the disjoint union of its restrictions. This is a product decomposition in families, since the open and closed pieces of the finite family are flat summands. The lengths are locally constant and add correctly in each neighborhood by the cycle identity. In these product coordinates the disjoint graph is the product of the local disjoint graphs. Taking reduced closures gives the product assertion and membership of every local triple. Here the analytic closure agrees locally with the algebraic closure, since the graph is constructible. Translation in the plane preserves each union correspondence. This is also the disjoint-support argument of the project's *KTT tangent cones note*, proof of Proposition 1.3(iii), manuscript consulted 11 December 2026. ∎

## 4. Smoothness and Stanley's product

**Theorem.** At every triple of Schur multiplicity one, $X$ is smooth
at $p_{T}$ and its tangent cone is a linear space of dimension $`2\,N`$.

**Proof.** Statement $F_{K}$ [implies](../../StanleyConj/SmoothHornDetection.lean#L134) that
$p_{T}\in X$. It suffices to prove that the product trace form vanishes on
its Zariski tangent space. Indeed, an isotropic subspace of the product
Hilbert tangent space has dimension at most $`2\,N`$. The local dimension
is at least $`2\,N`$, so the local ring is regular. The associated graded
ring is the symmetric algebra of the cotangent space, with generators
given by the classes of linear chart coordinates. This gives exactly
the [linear tangent cone in (S)](../../StanleyConj/StanleySmoothDefs.lean#L48).

**Induction hypothesis.** For each positive output size, consider every
size-matched chart and every point of $X$ in it fixed by scaling $x$.
Prove two assertions together. The chart coefficient is positive.
If it equals one, the full tangent space at that point is isotropic.
The [formal induction](../../StanleyConj/SmoothHornInduction.lean#L146)
uses the following order.

1. **Split points.** Suppose there are at least two support ordinates.
   By [binary splitting](#binary-splitting-in-lean) both smaller output
   sizes are positive and strictly less than $N$. Induction gives positive
   coefficients for both triples. Column heights add on each side, so the
   original triple is their row union. By
   [Gutschwager, *Generalised Stretched Littlewood-Richardson Coefficients*, v3, Lemma 3.1, p. 4](https://arxiv.org/pdf/0904.4778v3#page=4),
   each coefficient is bounded above by $c(T)$. To see this, transpose
   the triples and [add a fixed pattern](../../StanleyConj/SchurLittlewoodRichardson.lean#L139)
   of the second to every pattern of the first. This map is injective.
   [Conjugation invariance](../../StanleyConj/SchurLittlewoodRichardson.lean#L55)
   gives the bound for the original triples. This proves positivity
   for the original chart. When $c(T)=1$, both smaller coefficients are
   positive integers at most one. Both are therefore one, so induction
   gives isotropy on both factors. The [étale comparison](../../StanleyConj/SmoothHornEtale.lean#L156)
   adds their tangent pairings.

2. **The monomial point at multiplicity one.** With an empty input the
   graph is a diagonal, including when $N=0$. Otherwise choose the
   orientation given by Lemma 3. Swapping coordinates transposes all three
   diagrams and [negates the trace form](../../StanleyConj/SmoothHornSwap.lean),
   so it preserves isotropy. By §1 the relative translation lies outside
   the union tangent space. If a pair of tangent vectors had nonzero
   pairing, [algebraic separation](#algebraic-separation-in-lean) would
   produce such a pair at a fixed point with nonzero relative trace.
   That point must split. Step 1 already proves isotropy there, a contradiction.

3. **Single support.** Translation takes the point to the monomial point
   of the same chart. Membership there gives positivity by §1. When the
   coefficient is one, step 2 and [translation invariance](../../StanleyConj/SmoothHornMove.lean#L442)
   give isotropy at the original point.

Only step 1 invokes the induction hypothesis. In particular, passing
from the monomial point to a split point of the same size in step 2
does not require another induction. This proves (S). ∎

### From the tangent cone to the hook product

**From (S) to 8.5.** Let $V_{T}$ be the tangent space of $H_a\times H_b\times H_{N}$ at $p_{T}$ and
let $G_{T}$ be the Macdonald coefficient. Each $H_d$ has a symplectic form. Write $\varepsilon_1$
and $\varepsilon_2$ for the characters by which the torus scales the two coordinates of the plane.
The torus scales the symplectic form by $\varepsilon_1+\varepsilon_2$. On $V_{T}$ use the form
$\omega_\mu+\omega_\nu-\omega_\lambda$ built from the forms on the three factors. The two
coordinates of a box have weights that add up to $\varepsilon_1+\varepsilon_2$, and the form
pairs a coordinate of weight $w$ only with coordinates of weight
$\varepsilon_1+\varepsilon_2-w$.

1. *The cone is linear.* By (S) the tangent cone is the tangent space of $X$ at $p_{T}$, a linear
   subspace of $V_{T}$ of dimension $2N$ stable under the torus.
2. *The cone is Lagrangian.* The union correspondence is Lagrangian for this form (Grojnowski,
   *Instantons and affine algebras I: the Hilbert scheme and vertex operators*, Math. Res. Lett. 3
   (1996), Lemma 1; Stroppel and Wehrhan, *Existence and orthogonality of stable envelopes for bow
   varieties*, arXiv:2312.03144v1, Proposition 7.4). Lean proves this at smooth points with no
   admitted results (`UnionCorr.StanleySmooth.tangentCone_lagrangian`).
3. *One hook for each box.* A torus-stable Lagrangian subspace of $V_{T}$ is cut out by linear
   equations whose weights are one of the two weights of each box. Its K-polynomial is therefore a
   product with one factor for each box, given by the upper or the lower hook of that box. Up to a
   signed monomial, this product is the value $[D]$ of a Stanley diagram $D$.
4. *Sign, monomial and weight.* Statement $F_{K}$ and steps 1–3 give $`G_{T}=\eta\,q^{i}t^{j}[D]`$ with
   $\eta=\pm1$ and integers $i$ and $j$. Inverting $q$ and $t$ multiplies $G_{T}$ by a monomial
   $\kappa_{T}$ that depends only on the partitions (I. G. Macdonald, *Symmetric Functions and Hall
   Polynomials*, 2nd ed., VI (8.5), p. 353). It multiplies $[D]$ by
   $`\kappa_{T}(t/q)^{-\mathrm{wt}(D)}`$, because an upper and a lower hook of the same box give
   monomials that differ by $t/q$. Comparing the two sides gives $j=-i$ and
   $`\mathrm{wt}(D)=2i`$. Moreover $G_{T}$ is a polynomial with value $c(T)=1$ at $q=t=0$, and $[D]$
   has value 1 there. On the line $q=t$ the monomial $(q/t)^{i}$ is 1, which gives $\eta=1$. On the
   line $q=2t$ it is $2^{i}$, which gives $i=0$. So $G_{T}=[D]$ and $D$ has weight zero.
5. *The Jack limit.* Specializing the Macdonald identity gives $`g_{\mu\nu;\lambda}=[D]_\alpha`$. A
   diagram of weight zero has $N$ lower hooks among its $2N$ boxes, so the other $N$ hooks are
   upper. This is Conjecture 8.5.

In Lean, the [smooth-point comparison](../../StanleyConj/StanleySmoothFinal.lean#L54)
uses $F_{K}$ to give a weight-zero Stanley diagram for the Macdonald coefficient.
The [Jack limit](../../StanleyConj/MacStanleyC1.lean#L258) then gives
[both clauses of Conjecture 8.5](../../StanleyConj/Conjectures.lean#L84).
In the [diagram convention](../../StanleyConj/StanleyDiagram.lean#L74), evaluating
the product flips the output states. [`SmoothHornFinal`](../../StanleyConj/SmoothHornFinal.lean)
also gives the common diagram and Mickler's equivalent formulation.
