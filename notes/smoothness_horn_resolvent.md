# Stanley 8.5 from the union correspondence and the Horn inequalities

**11 December 2026.** [The Lean proof](../StanleyConj/SmoothHornFinal.lean) establishes Statement (S), the common Jack and Macdonald diagram and both clauses of [Stanley's Conjecture 8.5, equation (58), p. 111](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=36). The proof uses [Statement $F_{K}$](../StanleyConj/UnionFKTheorem.lean). Its [eight published inputs](../HIGHLIGHTS.md#stanleys-conjecture-85) include the three used by that theorem.

There are three steps. First, a polynomial identity on the reduced union correspondence gives every Horn inequality at a monomial triple and a tangent equation whenever equality holds. Second, at multiplicity one at least one such equation in one of the two coordinate orientations detects a relative translation of the inputs. Third, the Hamiltonian of this equation separates supports inside the fixed locus of a coordinate scaling. A singular point would give smaller singular points of multiplicity one.

## Conventions and inputs

Work over $\mathbb C$. Write $H_d$ for the Hilbert scheme of $d$ points of the plane, with $H_0$ a point. For partitions $T=(\mu,\nu;\lambda)$ put $a=|\mu|$, $b=|\nu|$, $N=a+b=|\lambda|$ and $c(T)=c^\lambda_{\mu\nu}$. Let $X$ be the reduced closure in $H_a\times H_b\times H_{N}$ of the graph of union on disjoint supports. Its ideal on a monomial chart is the vanishing ideal used in [UnionChart.lean](../StanleyConj/UnionChart.lean#L180). By Fogarty's theorem, as stated in [Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, v2, Proposition 3.2.2, p. 8](https://arxiv.org/pdf/math/0010246v2#page=8), $H_d$ is smooth and irreducible of dimension $2\,d$. Thus $X$ has dimension $2\,N$ and the graph on distinct reduced points is dense.

Number rows from 1 and pad with zeros. The ideal of $\rho$ contains $x^{\rho_i}y^{i-1}$ for all $i$, and these monomials generate it. Denote the monomial triple by $p_{T}$. We use $F_{K}$ for

$$ c(T)>0\quad\Longrightarrow\quad p_{T}\in X, $$

as in [UnionCorr.StanleySmooth.onUnion_of_lrCoeff](../StanleyConj/StanleySmoothS.lean#L146). Indeed off the union the Macdonald pairing vanishes, whereas at $q=t=0$ it has value $c(T)$. The reverse implication will follow from the geometry alone.

For a $k$-subset $I=\{i_1<\cdots<i_k\}$ of $\{1,\ldots,n\}$ put $\pi(I)=(i_k-k,\ldots,i_1-1)$. Write $\rho(I)=\sum_{i\in I}\rho_i$. A Horn inequality here is

$$ \lambda(K)\le\mu(I)+\nu(J),\qquad c^{\pi(K)}_{\pi(I),\pi(J)}>0,\quad 1\le k<n. $$

We use [Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, v3, (10), Theorems 11–12, (18) and Theorem 17, pp. 5, 14–15, 32](https://arxiv.org/pdf/math/9908012v3#page=14). For partitions of length at most $n$ satisfying the size equality, these inequalities characterize positivity of the Littlewood–Richardson coefficient and equivalently existence of Hermitian matrices with spectra $\mu,\nu,\lambda$ such that the first two sum to the third. The involution on symmetric functions gives simultaneous conjugation invariance. [Gutschwager, v3, §2, p. 3](https://arxiv.org/pdf/0904.4778v3#page=3) records this known symmetry without proof. We also use [Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor products II*, v2, §6.1, p. 26](https://arxiv.org/pdf/math/0107011v2#page=26). They prove Fulton's conjecture that stretching every part by the same positive integer preserves multiplicity one. By transposing, repeating every row the same number of times also preserves multiplicity one.

## 1. A polynomial identity giving all Horn equations

On a chart let $R$ be the output tautological algebra, locally free of rank $N$. In its $k$-fold tensor power over the chart ring write $x_j,y_j$ for the two coordinate classes in slot $j$. Choose $k$ polynomials $f_i$ in the first input ideal and $k$ polynomials $g_i$ in the second, with coefficients regular on the chart. Use an indeterminate $t$ and independent variables $z_j$. Form the polynomial

$$ B(t,z)=\frac{\det(f_i(t,z_j))_{i,j=1}^k\,\det(g_i(t,z_j))_{i,j=1}^k}{\prod_{i<j}(z_j-z_i)}. $$

Each determinant is divisible by the Vandermonde, so $B$ still contains one Vandermonde factor. Division is performed before evaluation. Consider the Laurent expansion at infinity

$$ \mathcal R(t)= B(t,y_1,\ldots,y_k)\prod_{j=1}^k(t-x_j)^{-1}\quad\text{in } R^{\otimes k}((t^{-1})). $$

**Lemma 1.** On $X$ this series is a polynomial in $t$. All its negative coefficients vanish as sections, including after base change to dual numbers.

**Proof.** Each coefficient is regular since the inverse is expanded at infinity. On the dense graph of reduced points with all abscissas distinct and all ordinates distinct, evaluate on any ordered $k$-tuple of output points. Repetitions give zero by the remaining Vandermonde. Otherwise the denominator has simple roots. At each root $t=x_j$ the corresponding point is in one of the two inputs, so column $j$ of the corresponding determinant vanishes. The Vandermonde is nonzero at this tuple. Thus all poles cancel. These evaluations detect the full tensor algebra on that locus. The coefficients vanish everywhere on $X$ by local freeness and reducedness. This proves the base change assertion. ∎

For an ideal homogeneous in $y$ on the chart of $\rho$, write $p_{\rho,i}(x)$ for the monic polynomial defining row $i$. Thus the ideal in degree $i-1$ is generated by $p_{\rho,i}(x)y^{i-1}$ and $\deg p_{\rho,i}=\rho_i$, with $p_{\rho,i}=1$ on padded rows. This description works over dual numbers as well. The standard monomials in each row are a basis and the normal form of the next power gives its monic relation. Multiplication by $y$ gives $p_{\rho,i+1}\mid p_{\rho,i}$.

**Lemma 2.** On this homogeneous locus in $X$, including infinitesimal families, for every Horn index triple with $n=\ell(\lambda)$,

$$ \prod_{r\in K}p_{\lambda,r}(t)\ \mid\ \prod_{i\in I}p_{\mu,i}(t)\prod_{j\in J}p_{\nu,j}(t). $$

**Proof.** In Lemma 1 use the selected row relations of the two inputs. These are restrictions of chart sections obtained by subtracting the normal form of each boundary monomial, so Lemma 1 applies even to a nonreduced base. After factoring the row polynomials out of the determinants, the remaining polynomial is

$$ \frac{\det(z_j^{i_s-1})_{s,j}\det(z_j^{j_s-1})_{s,j}}{\prod_{i<j}(z_j-z_i)}=\sum_L c^{\pi(L)}_{\pi(I),\pi(J)}\det(z_j^{l_s-1})_{s,j}. $$

Here $J=\{j_1<\cdots<j_k\}$, and $L$ ranges over increasing positive $k$-tuples with no upper bound. This is the Schur bialternant formula followed by the Schur product rule in $k$ variables. Write $K=\{r_1<\cdots<r_k\}$. Extract from $\mathcal R(t)$ the coefficient of the tensor of standard monomials

$$ \bigotimes_{s=1}^k x^{\lambda_{r_s}-1}y^{r_s-1}. $$

All selected output widths are positive. The inverse factors preserve rows, so only $L=K$ and its identity permutation contribute. In a row with monic relation $p(x)$ of positive degree $d$, the coefficient of $x^{d-1}$ in $(t-x)^{-1}$ is $1/p(t)$, since modulo $p(x)$ the inverse equals

$$ \frac{p(t)-p(x)}{(t-x)p(t)}. $$

The extracted coefficient is therefore the nonzero index coefficient times the quotient of the two products in the assertion. Lemma 1 makes it a polynomial. The index coefficient is invertible over any complex base. Since the denominator is monic, multiplying the Laurent series identity through gives the polynomial divisibility even over a nonreduced base. ∎

**Consequences.** At a monomial triple in $X$, both inputs are contained as diagrams in the output, since the output ideal is contained in each input ideal by closedness. Hence $n=\ell(\lambda)$ suffices. Taking degrees gives all Horn inequalities and proves $c(T)>0$ whenever $p_{T}\in X$ (the empty case is immediate).

At a tight inequality the two monic products agree because their degrees are equal. In particular on a first-order homogeneous deformation, if the coefficient one below the leading term of $p_{\rho,i}$ is $-\epsilon q_{\rho,i}$, with $q_{\rho,i}=0$ on padded rows, then

$$ \sum_{r\in K}q_{\lambda,r}=\sum_{i\in I}q_{\mu,i}+\sum_{j\in J}q_{\nu,j}. $$

Consider the ambient tangent vector $D$ translating the first input in $x$ with velocity $b$, the second with velocity $-a$, and fixing the output. Translation in $x$ preserves homogeneity in $y$. Its three lists of $q$ are $b\mu,-a\nu,0$, respectively. Thus

$$ b\mu(I)-a\nu(J)\ne0\quad\text{at a tight inequality}\quad\Longrightarrow\quad D\notin T_{p_{T}}X. $$

One can therefore specify an equation in the ambient chart. Take the coefficient of $t^{-1}$ in the tensor coordinate from Lemma 2 using the normal-form lifts of the row relations. For a tight index triple it vanishes on $X$ and its derivative along $D$ is

$$ -c^{\pi(K)}_{\pi(I),\pi(J)}\big(b\mu(I)-a\nu(J)\big). $$

Indeed on the translated dual-number point the numerator in the quotient is a product of powers of $t-\epsilon b$ and $t+\epsilon a$, and the denominator is the same total power of $t$. Thus the obstruction comes from a regular equation before restriction to the homogeneous locus.

## 2. A tight inequality detecting relative translation

**Lemma 3.** If $a,b>0$ and $c(T)=1$, then for $T$ or its simultaneous transpose, in the rank given by the length of the corresponding output, some tight Horn inequality has $b\mu(I)-a\nu(J)\ne0$ in that orientation.

We give the invariant theory details. For partitions $\alpha,\beta,\gamma$ of length at most $d$, use the irreducible polynomial representations $V_\rho$ of $G=GL_d(\mathbb C)$ with highest weights $\rho$. The space of invariant linear forms on

$$ V_\alpha\otimes V_\beta\otimes V_\gamma^\vee $$

has dimension $c^\gamma_{\alpha\beta}$. Evaluate a form on three independent translates of two highest vectors and the covector dual to the highest vector of $V_\gamma$ (zero on the other weight spaces). This gives a regular function of three invertible matrices. The realization is injective because the translates in each irreducible space span it. Choose unit vectors in invariant Hermitian metrics for the compact unitary group.

In this realization pointwise products add the three weights, with the output still dualized. Indeed the tensor of two highest vectors generates the Cartan component of weight the sum, and the tensor of the two dual covectors generates its dual by the lowest weight rule. Restrict the tensor product of the forms to these components. The reference vectors can be chosen compatibly by using the tensors of initial exterior products of the standard basis, one exterior product per column, and their duals. Since $G^3$ is irreducible, multiplication by a nonzero function is injective. In particular adding a Schur-positive triple componentwise can only increase or preserve the coefficient. The same holds for multiset union of rows by transposition.

**Nonvanishing at eigenbases.** Suppose $A+B=C$ are Hermitian matrices with decreasing spectra $\alpha,\beta,\gamma$. Fix ordered orthonormal eigenbases, one for each matrix. For some positive integer $s$, an invariant function for $(s\alpha,s\beta;s\gamma)$ is nonzero at these three bases. This is the moment map argument for flags in [Fulton, v3, §§7–8, especially (33), pp. 29–30](https://arxiv.org/pdf/math/9908012v3#page=30). Here is a proof in the tensor realization to specify the nonvanishing at these particular bases.

Let $v$ be the unit tensor at the prescribed eigenbases. For every Hermitian $H$, differentiating in the diagonal group action gives

$$ \left.\frac{d}{dt}\right|_{t=0}\|\exp(tH)v\|^2=2\operatorname{tr}(H(A+B-C))=0. $$

For an initial unit wedge the derivative is twice the trace on its span, by differentiating the Gram determinant. Summing over columns gives the eigenvalue coefficients, with the negative sign from the dual. The squared norm is convex in real $t$ by diagonalizing $H$. By polar decomposition the orbit therefore has norm at least one. Its Zariski closure misses zero, since a complex algebraic orbit is constructible and a dense open subset of its irreducible closure is also dense in the complex topology. Choose a polynomial equal to one on the closure and zero at zero. Average over the unitary group. The result is invariant under $G$ by Zariski density. Some positive homogeneous component of degree $s$ is nonzero at $v$. Polarize and restrict to the three Cartan powers. The evaluation there is the same nonzero value, as required.

**Proof of Lemma 3.** Suppose the conclusion fails in both orientations. For sufficiently large positive integers $h,m$ the four triples

$$ U_\pm=\big((h\pm b)\mu,(h\mp a)\nu,h\lambda\big),\qquad W_\pm=\big((m\pm b)\mu^t,(m\mp a)\nu^t,m\lambda^t\big) $$

are Schur-positive. Indeed the sizes match, the factors multiplying the partitions are positive, every tight inequality remains an equality by the supposition, and all finitely many strict inequalities hold for large enough $h,m$. Apply the Horn criterion separately to the two ranks.

Write $R_j$ for repetition of each row $j$ times, on all three sides. The row multiset union of $W_+^t$ and $W_-^t$ is $P:=R_{2\,m}T$. Realize the two transposed triples by Hermitian sums, padding each block to $m\,\ell(\lambda)$. This is possible because each positive input fits in its output. Take the direct sum to get a Hermitian realization of $P$. Order the three eigenbases decreasingly, keeping each basis vector in one of the two blocks. Ties may be ordered arbitrarily.

The coefficient of $P$ and of every horizontal stretch of $P$ is one by the stretching theorem in the two orientations. On the other hand the triples $R_{2\,m}U_\pm$ are positive by transposition and addition. They add componentwise to $2\,hP$. Choose one nonzero invariant function for each. Their product $F$ is a nonzero invariant function for $2\,hP$.

At the chosen eigenbases $F$ must be nonzero. In fact the preceding nonvanishing argument gives a function $L$ for $sP$ nonzero there. The functions $F^s$ and $L^{2\,h}$ are both nonzero and proportional in the one-dimensional space for $2\,h sP$.

Now act by a scalar $z$ on the first Hermitian block and by the identity on the second. On the tensor for $R_{2\,m}U_+$ at these bases this acts by $z$ to the power

$$ (h+b)(m+b)a+(h-a)(m-a)b-hm(a+b)=ab(a+b)>0. $$

Indeed the entries on the first block of the first spectrum are the parts of $\mu$ each repeated $m+b$ times, multiplied for this tensor by $h+b$. The second spectrum has the two minus signs, and the output contributes with the dual sign. Ties cause no ambiguity since the new weights are constant on the old equal-eigenvalue blocks. An invariant form vanishes on a vector of this nontrivial character. The first factor of $F$ therefore vanishes at the chosen bases, a contradiction. ∎

### Flag proof of Lemma 3 used in Lean

The Lean proof uses the same four perturbations and replaces the eigenbasis argument by a test on linear maps. This version lets us use the nonvanishing and diagonal evaluations in [Belkale, *Geometric proof of a conjecture of Fulton*, v1, Definition 2.4, (2.2), (3.1)–(3.2) and §3.5, pp. 3–6](https://arxiv.org/pdf/math/0511664v1#page=6).

For a triple in a rectangle of height $r$ and width $w$, take three ordered bases of $\mathbb C^r$ and three of the dual of $\mathbb C^w$. Write the vectors as rows of matrices $A_s,B_s$, where $s$ indexes the three sides. Test a matrix $M$ of size $r\times w$ by setting the entries of $A_s M B_s^t$ equal to zero on each input diagram and outside the output diagram. Call the pair of lists transverse if the equations force $M=0$.

In Belkale's notation take $n=r+w$. The weights are the two inputs and the rotated complement of the output. The first $k$ covectors cut out a subspace of dimension $w-k$. Thus for a part of size $k$ the image of the corresponding basis vector must lie in the common kernel of these first $k$ covectors. The earlier basis vectors already satisfy that condition since the parts decrease. On the output side reverse both orders. This gives exactly the tests above. The size equality makes the product a class of top degree. Its intersection number is $c(T)$ by [Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, v3, (21)–(23), pp. 16–17 and Proposition 3, p. 22](https://arxiv.org/pdf/math/9908012v3#page=17).

By Belkale's §3.5, transversality means that the section indexed by $B$ is nonzero at $A$. The sections span a space of dimension $c(T)$ and the diagonal evaluations give a transverse pair whenever $c(T)>0$. When $c(T)=1$, any nonzero section spans. Hence if $(A,B)$ and $(A',B')$ are transverse then so is $(A,B')$. Also two positive triples in the same rectangle can use a common $B$. For each fix a transverse pair and keep its $A$. Multiply the coefficient matrix by a left inverse chosen at that pair. The determinant of this square product times the three basis determinants is a polynomial in $B$ nonzero at the chosen pair. The product of the two polynomials has a nonzero value over $\mathbb C$.

Write $D(p,q)$ for replacing each box by a rectangle of height $p$ and width $q$. Take $r=\ell(\lambda)$ and $w=\lambda_1$. The triple $D(2m,2h)T$ has multiplicity one by stretching and conjugation. Split its rows into the two triples $2h\,W_\pm^t$ with $mr$ rows each. Each input fits in its output by positivity. On each side independently interleave the rows in the original order, allowing empty rows at the ends of the two lists. Each positive row has the required total multiplicity. Using common second flags, put the first bases in separate diagonal blocks and interleave the rows. The resulting pair is transverse since the two sets of equations determine the two row blocks separately.

Independently, split the columns using $R_{2m}U_\pm$ with $hw$ columns each. Transposition gives a transverse pair with the second bases in separate blocks. Recombine the first bases of the row split with the second bases of the column split. Restrict the unknown matrix to its upper right block. Every tested entry outside that block vanishes automatically in the corresponding block orders. The remaining tests are precisely those of

$$ \big(D(m+b,h-b)\mu,\ D(m-a,h+a)\nu,\ D(m,h)\lambda\big). $$

The number of unknowns minus the number of equations is therefore

$$ mh(a+b)-(m+b)(h-b)a-(m-a)(h+a)b=ab(a+b)>0. $$

This contradicts transversality. The Lean declarations are `UnionCorr.StanleySmooth.Horn.detecting_or_transpose` and `UnionCorr.StanleySmooth.Horn.obstruction_or_transpose` in [SmoothHornDetection.lean](../StanleyConj/SmoothHornDetection.lean).

## 3. Separation of supports inside the singular locus

We record explicitly the symplectic and local properties of the Hilbert schemes used below. On a chart let $X_0,Y_0$ be the matrices of multiplication by $x,y$. The form $\omega_d=\operatorname{tr}(dX_0\wedge dY_0)$ agrees on reduced configurations with the sum of the forms $dx_i\wedge dy_i$ at the points. To check this and nondegeneracy, frame the quotient vector space and record also its cyclic vector $v$, the image of 1. A commuting pair with cyclic vector gives the ideal as the kernel of evaluation on $v$, and this works in families on the open set where the chosen monomials on $v$ form a basis.

On the space of pairs of matrices, the trace form is symplectic by the perfect trace pairing. The tangent equation for a variation $(P,Q)$ is

$$ [P,Y_0]+[X_0,Q]=0. $$

Its solution space is the symplectic orthogonal of the simultaneous conjugation directions, by cyclicity of trace. Those directions lie in the solution space, so they are exactly the radical there. Adding the cyclic vector adds arbitrary vector variations to the radical. Each such variation is induced by a change of frame commuting with both matrices, since polynomial expressions in the pair applied to $v$ span the whole space. Thus the radical upstairs consists exactly of the frame directions. The form descends and is nondegenerate on the Hilbert scheme. In a simultaneous diagonal frame on the distinct locus it has the stated expression. Scaling $x$ by $z$ multiplies it by $z$.

On the product use $\omega=\omega_a+\omega_b-\omega_{N}$, with pullbacks implicit. The graph on distinct points is Lagrangian by the expression there. Consequently the ideal of $X$ is closed under Poisson brackets. Indeed, for two functions vanishing on $X$, their Hamiltonian fields are tangent on this dense graph, so their bracket vanishes there and hence on the reduced closure.

**Lemma 4.** Suppose $p_{T}\in X$ is singular, and the relative translation vector $D$ of §1 is outside $T_{p_{T}}X$. Then arbitrarily near $p_{T}$ there are singular points of $X$ fixed by scaling $x$ whose output has at least two support points.

**Proof.** On the invariant affine monomial chart choose a function $f$ in the ideal of $X$ with $df(D)\ne0$ at $p_{T}$. Such a function exists by the definition of the Zariski tangent space. Take its component of degree one under scaling $x$, with the convention $f(z\cdot p)=z f(p)$. The ideal is stable, and this component retains the derivative since $D$ has point weight one. Let $\iota_{H_f}\omega=df$. The field $H_f$ commutes with scaling $x$ because the form and the function have the same character.

Its local holomorphic flow preserves $X$. Indeed the derivatives of local ideal generators along the field are linear combinations of these generators, so their values along a trajectory satisfy a homogeneous linear system. The inverse flow also preserves $X$, hence singular points map to singular points. The trajectory starting at $p_{T}$ remains fixed by scaling $x$, by equivariance and uniqueness of the local flow. Equivalently one can apply equivariance for the unit circle and use its Zariski density in the scaling torus.

Denote the two input traces of multiplication by $y$ by $s_\mu,s_\nu$. The relative translation field satisfies

$$ \iota_D\omega=d(b s_\mu-a s_\nu) $$

on the distinct locus, hence everywhere. Therefore the derivative of $b s_\mu-a s_\nu$ on the trajectory at zero is $-df(D)\ne0$. At any point of $X$ the output cycle is the sum of the input cycles by closedness of cycle addition. A single output support point of ordinate $u$ would give $s_\mu=au$ and $s_\nu=bu$, making this difference zero. This proves the lemma. ∎

**Lemma 5.** Let a point of $X$ on the monomial chart of $T$ be fixed by scaling $x$. At each support ordinate $u$, its local triple is a translate of a monomial triple $T_u$ on the corresponding smaller union correspondence. The three original partitions are obtained by taking the multiset union of the rows of the respective local partitions. The germ of $X$ there is the product of the germs for these triples.

**Proof.** On the chart of $\rho$, write the ideal in $x$-degree $j\ge0$ as $x^j(p_j(y))$. Its monic polynomial has degree $\rho^t_{j+1}$ by the standard monomial basis, and $p_{j+1}\mid p_j$. At an ordinate $u$ all other factors are units, giving a translated monomial ideal with column heights $\operatorname{ord}_u p_j$. Their sums over $u$ give the original heights, which is exactly the assertion about rows.

For the germ, choose pairwise disjoint small analytic neighborhoods of the support points. A nearby finite scheme with the prescribed lengths in these neighborhoods is uniquely the disjoint union of its restrictions. This is a product decomposition in families, since the open and closed pieces of the finite family are flat summands. The lengths are locally constant and add correctly in each neighborhood by the cycle identity. In these product coordinates the disjoint graph is the product of the local disjoint graphs. Taking reduced closures gives the product assertion and membership of every local triple. Here the analytic closure agrees locally with the algebraic closure, since the graph is constructible. Translation in the plane preserves each union correspondence. This is also the disjoint-support argument of the project's *KTT tangent cones note*, proof of Proposition 1.3(iii), manuscript consulted 11 December 2026. ∎

### Algebraic separation in Lean

The induction needs a point on the same chart with nonzero relative trace. It suffices to retain two tangent vectors with nonzero pairing. The following argument proves that assertion without the proximity assertion in Lemma 4.

Write $\Omega$ for the matrix of the product trace form on the ambient chart coordinates. Choose chart equations whose differentials at zero form a basis of the annihilator of the product Hilbert tangent space. Let $C$ be their Jacobian matrix, and take $f$ in the union ideal with $df_0(D)\ne0$. Form the polynomial system

$$ A=\begin{pmatrix}\Omega&C^t\\C&0\end{pmatrix},\qquad Z=\det(A)\,\operatorname{adj}(A)\binom{\nabla f}{0}. $$

At zero, independence of the constraints and nondegeneracy on their common kernel make $A$ invertible. Over the disjoint graph, enlarge the union tangent space by all the auxiliary coordinates. This enlarged space is isotropic for the pairing with matrix $A$. Its dimension is at least half the dimension of the augmented space by the lower bound on the union dimension. At any point with invertible $A$ it therefore equals its right orthogonal. Since $df$ annihilates union tangents, $Z$ lies in this enlarged space. At every other point $Z=0$. Thus its first component $H$ is tangent along the graph, and differentiation along $H$ preserves the vanishing ideal of the graph.

In border coordinates both multiplication matrices change under translation. If an excluded monomial has abscissa exponent $j$, its first correction at speed $v$ is $jv$ times the predecessor in the same row, provided that predecessor is standard. The correction is zero otherwise. The change of monomial basis contributes a commutator to each matrix. [The trace pairing](../StanleyConj/SmoothHornTranslation.lean) cancels these commutators. With the differential in the first argument the [polynomial field](../StanleyConj/SmoothHornField.lean) therefore satisfies

$$ d(b\,s_\mu-a\,s_\nu)_0(H(0))=\omega(D,H(0))=\det(A(0))^2\,df_0(D)\ne0. $$

Let $R$ be doubling in the abscissa, diagonal with eigenvalues $c_i$ on the chart coordinates. For each moving coordinate replace $H$ by

$$ p\longmapsto R\,H(R^{-1}p)-c_iH(p). $$

The new field is still tangent. On the fixed locus its entry at index $j$ is the previous entry times $c_j-c_i$. This kills the entry at index $i$ and preserves previous zeros. Since the trace is invariant, its derivative at zero is multiplied by $1-c_i\ne0$. The [resulting field](../StanleyConj/SmoothHornScale.lean) preserves the ideal of the fixed coordinate subspace.

For a nonisotropic pair $v,w$, impose the equations of the union and fixed subspace on $p$ and the union tangent equations on $v,w$. The lifted field is

$$ (H(p),dH_p(v),dH_p(w)). $$

Differentiation by this field preserves the ideal of the equations by the product rule. It also preserves the radical. Indeed if $g^{n+1}$ lies in a stable ideal and $\delta$ is its derivation, then $g^n\delta g$ lies there as well. For $n>0$ this puts $(g\delta g)^n$ in the ideal. Induction on the exponent shows that $\delta(g\delta g)$ vanishes on the zero set. There it equals $(\delta g)^2$. The case $n=0$ is immediate by stability.

The product of the relative trace with $\omega(v,w)$ has nonzero derivative at the initial triple. It cannot vanish at all complex zeros of the incidence equations, by the Nullstellensatz and radical stability. This gives [the separated point](../StanleyConj/SmoothHornSeparation.lean).

### Binary splitting in Lean

The [fixed-point decomposition](../StanleyConj/SmoothHornFixedDecomposition.lean) groups the support cycles by ordinate. Under doubling, the eigenspace with eigenvalue $2^j$ has dimension equal to the height of column $j$. For a single ordinate the translated ideal is monomial by nilpotence in each eigenspace. For several ordinates, split off one of them by the Chinese remainder theorem. Each column height adds under this split, and the output lengths of the two groups are positive.

The [étale comparison](../StanleyConj/SmoothHornEtale.lean) lifts a tangent vector over the dual numbers through each of the three disjoint-union charts. The pullback of the reduced union remains reduced, and flatness keeps the basis determinant regular. On the open set separating the opposite factors, the two smaller union equations hold on the disjoint graph. Cancelling the determinant gives them on the pullback, including on the lifted tangent vectors. The trace identity on the three disjoint graphs then adds the two smaller isotropy identities. At a single support point [ordinate translation](../StanleyConj/SmoothHornMove.lean) transfers isotropy from the monomial point.

In [the induction](../StanleyConj/SmoothHornInduction.lean) one proves positivity and isotropy at coefficient one simultaneously for all fixed points of a given positive output size. In a split each smaller coefficient is positive by induction and bounded above by the original coefficient by [Gutschwager, *Generalised Stretched Littlewood-Richardson Coefficients*, v3, Lemma 3.1, p. 4](https://arxiv.org/pdf/0904.4778v3#page=4). At multiplicity one both are therefore one. To establish isotropy at the origin, apply separation in the orientation supplied by Lemma 3. This point must split because its relative trace is nonzero. The smaller results give a contradiction. The single-ordinate case now follows by translation.

## 4. Smoothness and Stanley's product

**Theorem.** Every monomial triple on $X$ with $c(T)=1$ is smooth. Statement $F_{K}$ then gives (S) and Stanley's Conjecture 8.5.

**Proof.** Induct on $N$. With an empty input the graph is a diagonal, which is smooth. Otherwise use Lemma 3, exchanging the plane coordinates if necessary. This exchange transposes all three diagrams and is an automorphism of the correspondence. By Lemma 2 the vector $D$ is outside the tangent space.

If $p_{T}$ were singular, Lemmas 4 and 5 would give a singular point in the same chart with at least two smaller monomial factors. By §1 every local triple has positive Schur coefficient. Their simultaneous transposes add componentwise to $T^t$. By the injectivity under multiplication in §2, each factor has coefficient at most $c(T^t)=1$. Thus every factor has coefficient one. All have strictly smaller output size and are smooth by induction. Their product is smooth, contradicting the choice of the point.

Under $F_{K}$ every multiplicity-one triple belongs to $X$, proving (S). At a smooth point the associated graded ring of the local ring is the symmetric algebra on the cotangent space. The generators are the classes of linear chart coordinates, so the tangent cone is linearly isomorphic to affine space as required by [UnionCorr.StanleySmooth.StatementS](../StanleyConj/StanleySmoothDefs.lean#L48). The [smooth-point Macdonald formula](../StanleyConj/StanleySmoothFinal.lean#L55) gives a weight-zero Stanley diagram for the Macdonald pairing. The [Jack implication](../StanleyConj/StanleySmoothFinal.lean#L85) then gives the [two conclusions of 8.5](../StanleyConj/Conjectures.lean#L84). The norm-cleared Jack pairing is a product of one hook per box of the three diagrams, with exactly $N$ upper and $N$ lower hooks. In the [diagram convention](../StanleyConj/StanleyDiagram.lean#L74) the output states are flipped when evaluating the product, so weight zero makes the total number of lower hooks $N$. ∎

**Scope of the formalization.** In §1 [the polynomial calculation](../StanleyConj/SmoothHornTests.lean) specializes the output to the monomial diagram and tests just the input translations needed for the tangent obstruction. The full divisibility assertion for arbitrary homogeneous deformations is a written result. In §2 Lean uses the flag proof. In §3 it proves the algebraic separation and splitting statements above. The final Lean theorem is `UnionCorr.StanleySmooth.stanley1989_conj_8_5_c1_hook_product_holds`. Its exact hypotheses are those in [the original definition](../StanleyConj/Conjectures.lean#L84). The proof uses no assumption on normality, Gorensteinness or smoothness of any collision.
