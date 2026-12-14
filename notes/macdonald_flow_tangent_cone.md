# The cleared flow numerator as a class of the union tangent cone

**14 December 2026. Lean proof of (4), written argument and exact checks.** For a supported
triple, the signed sum on the flow polytope, evaluated at the physical
nodes, is the equivariant K-polynomial of the **same tangent cone** in
a different ambient representation, times a monomial depending only on
the first input. The change of ambient space comes from the relation
$xy^s\in I_\mu$, where $s:=\mu'_2$ is the capacity.

The margin projection of the polytope has a direct interpretation as
the weight polytope of an exterior algebra. The full flow polytope
also records the computation of the coefficients. The proof below
does not construct a toric degeneration or assign a monomial of the
cone ring to each lattice point.

## 1. The two formulas and the result

Take a triple $T=(\mu,\nu;\lambda)$ in row notation, with nonempty
inputs, $k:=|\mu|$, $N:=|\lambda|=k+|\nu|$ and positive ordinary
Littlewood–Richardson coefficient. Put $u:=t^{-1}$, $\beta:=qu$.
The plane acts with weights $q,u$. For a partition $\rho$ let
$a(\rho)$ be its total arm length and $b(\rho)$ its total leg
length plus its size. Write $\tau(k):=k(k+1)/2$.

Write $V_{T}$ for the tangent space of the ambient product of Hilbert
schemes at the monomial triple. Use the scheme-theoretic tangent
cone $\mathrm{TC}_{T}$ of the union correspondence in this space.
All K-polynomials below use the substitution convention of
[Claim K](grojnowski_union/k_theoretic_union_theorem.md#from-the-theorem-to-claim-k). A coordinate set equal to zero with
weight w contributes $1-w$. The chart version of Claim K in
[UnionCorr.unionMacAll](../StanleyConj/UnionFKTheorem.lean) includes
the ambient chart factor on the left. Passing to $V_{T}$ gives

```math
G_{T}=(-1)^N q^{a(\mu)+a(\nu)}t^{b(\lambda)} K_{V_{T}}(\mathrm{TC}_{T}). \tag{1}
```

Here $G_{T}:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}$.
Let $n$ be the number of growing columns of $\lambda/\nu$ and
$R:=k-\mu'_1$. Put $s:=\mu'_2$. Denote the signed **edge** sum
on the projected circulation polytope by

```math
\mathcal N_s(T):=\sum_{F\in\mathcal P_{n,R,s}\cap\mathbb Z^{\mathcal E}} W_\mu(F)Z^{r(F)} X^{c(F)}. \tag{2}
```

In (2), $\mathcal E$ is the set of forward edges, $r,c$ are the sink
and source margins and $Z,X$ are the physical nodes specified below.
Each forward point is counted once, regardless of the number of
return tables. Use the weights of `fd31fdf:notes/bdd_kernel_flows.md`,
§1, (1)–(2), assembled in `18994f9:notes/bdd_flow_precedents.md`,
§1. The other formula for the pairing we use is

```math
G_{T}=(B/A)\,C_{h,s}\,\mathcal N_s(T). \tag{3}
```

This is `f8eca6e:notes/bdd_triple_kernel.md`, §2, (3)–(4), with
the flow expansion above. Here $B/A$ is the reversed-hook and
interaction factor, and $C_{h,s}$ is the endpoint correction.
Their exact contributions are computed in §4. In particular
$\mathcal N_s(T)$ excludes both factors.

**Theorem.** There is a torus-equivariant linear map from $V_{T}$
to the representation $\mathcal V_s$ of §3 whose restriction to the
scheme-theoretic cone is a closed embedding. The cone has
codimension $k+n^2s$ there, and

```math
\boxed{\mathcal N_s(T)=q^{a(\mu)}t^{\tau(k)} K_{\mathcal V_s}(\mathrm{TC}_{T}).} \tag{4}
```

The support hypothesis is used to work at a point of the union and
apply the skew module description. The theorem applies to arbitrary
skew shapes under this hypothesis, including overlaps and squares.
It is an identity after specializing the node weights to the two
plane characters. The individual lattice variables need not act
independently on the cone.

The geometric input after (1) is *The union germ from the module of a
skew diagram*, `98eda0f:notes/bdd_module.md`, Theorem 1, Proposition 4,
Theorem 6 and Lemma 7. The new steps here are the truncation by the
second-column relation, the comparison of the ambient characters and
the exact monomial in (4). The named notes in other local branches
can be read with `git show <commit>:notes/<file>.md`.

## 2. The direct edges and the chain maps

Use physical column numbers starting at zero. For each growing column
i, write $V_i:=\nu'_{i+1}$, $L_i:=\lambda'_{i+1}$,
$h_i:=L_i-V_i$ and $w_i:=q^i u^{V_i}$. The physical nodes are
$Z_i:=\beta w_i$ and $X_j:=u^{-h_j}/w_j$. A direct clearing edge
from source j to sink i at level p has signed factor $-m_{ijp}$,
where

$$ m_{ijp}:=u^p Z_i X_j=q^{1+i-j}u^{V_i-L_j+1+p}. $$

Write $D_s$ for the direct sum of one line with this weight for
each $i,j$ and $0\le p < s$. In the unbounded flow expansion before
the margin cutoff, summing the binary direct choices multiplies the
series by the exterior Euler factor of $D_s$. Do this in independent
variables. At physical nodes a factor may vanish.

**Margin projection.** Give those lines the independent row and
column characters $Z_i X_j$, retaining the level as a label.
Ignoring the sign, the weights of the exterior algebra of this
representation are exactly the integral margins in the projection
of $\mathcal P_{n,R,s}$. Indeed the occupied levels form a table
of integers between zero and s, and every such table occurs. Any
projected integral flow admits an integral return table with those
bounds. Conversely send a table on direct edges alone and use the
same table for the return. The same construction with fractional
amounts proves equality of the convex polytopes. The exterior
multiplicities count masks, whereas (2) also involves the internal
flows and their signed factors.

**Geometric labels.** Put $W:=I_\nu/I_\lambda$ and write $A_x,B_y$
for multiplication by x and y. As a module over $\mathbb C[y]$,
W is a direct sum of chains of lengths $h_i$ with generator $e_i$
of weight $w_i$. Define

$$ H:=\mathrm{End}_{\mathbb C[y]}(W),\qquad H_s:=\ker(B_y^s:H\longrightarrow H),\qquad f_{ij}:=\min(h_i,h_j). $$

For maps we record the coefficient weight source divided by target.
A basis of H from chain i to chain j consists of the maps

$$ e_i\longmapsto y^{h_j-1-p}e_j,\qquad 0\le p < f_{ij}, $$

extended by zero on the other generators. The bound is exactly
the condition that $y^{h_i}$ kills the image. Multiplying by
$y^s$ kills this map precisely when $p < s$. A variation of $A_x$
has the extra factor q, so its coefficient weight is exactly
$m_{ijp}$. Consequently

```math
D_s=q H_s\oplus J_s,\qquad J_s:=\bigoplus_{i,j}\bigoplus_{f_{ij}\le p < s}\mathbb C_{m_{ijp}}. \tag{5}
```

The sites in $J_s$ have no corresponding chain map. They will be
added as zero coordinates. This is already meaningful for a vertical
strip with two-column first input. The matrix coefficients of the
determinant graph in `bdf12e8:notes/bdd_two_column_germ.md`, Theorems
1 and 4, have weights $\beta/m_{ijp}$. Their ordinary duals have
weights $m_{ijp}/\beta$, so the $\beta$-twisted duals have weights
$m_{ijp}$, with exactly the cutoff $\min(s,h_i,h_j)$.

## 3. Changing the ambient space of the actual cone

Set $E:=\mathrm{End}_{\mathbb C[x,y]}(W)$, $e:=\dim E$, and let

```math
I:=\mathrm{im}\big(H\xrightarrow{[\,\cdot\,,A_x]}qH\big),\qquad Q:=qH/I.
```

Thus I is the infinitesimal change of frame preserving $B_y$ and
has character $H-E$. The relation $xy^s\in I_\mu$ implies
$A_x B_y^s=0$ on W. Indeed the universal ideal of the first input
annihilates the skew module on the distinct-point locus of the
framed union. This extends by closure, as in the module note, §3,
Lemma 3. Commuting $B_y^s$ past every element of H now gives
$I\subseteq qH_s$.

Denote by $T_\mu$ the tangent space of the first Hilbert scheme.
By the module note, §§4–5, we can choose equivariant splittings with

$$ V_{T}\simeq C\oplus L_0\oplus T_\mu\oplus F,\qquad \mathrm{TC}_{T}\subseteq L_0\oplus T_\mu\oplus F. $$

Here C consists of the normal coordinates of the nested pair,
$L_0$ consists of free coordinates of dimension $2N-k-e$, and F
is the tangent to the transverse commuting slice. The formal
splittings give linear maps on tangent spaces and preserve the
maximal-ideal filtration, so this inclusion applies to the cone
with its scheme structure.

There is an equivariant splitting $`F\simeq Q\oplus\beta Q^*`$.
In fact varying only $A_x$ gives the subspace Q of F. Linearized
commutation asks that the variation belong to $qH$, and conjugations
that preserve $B_y$ give exactly I. To see the character of the
quotient put $D:=\mathrm{End}_{\mathbb C}(W)$. The commutator with
$B_y$ from D to $uD$ has kernel H and cokernel $`uH^*`$ by trace.
Thus $`H-uH^*=(1-u)D`$. Proposition 4 of the module note gives

```math
F=E+\beta E^*-(1-q)(1-u)D=Q+\beta Q^*.
```

**Removing high levels.** Work on the monomial basis chart of the
first Hilbert scheme. Subtracting the universal remainder of
$xy^s$ in that basis gives an element of the universal ideal.
Apply it to the two commuting matrices. This matrix equation
vanishes on the graph, hence on the transverse germ. Its differential
on Q, with the ideal and $B_y$ fixed, is

$$ [a]\longmapsto a B_y^s. $$

The coefficients of the remainder vanish at the monomial ideal,
which explains why they contribute nothing in this direction.
The kernel in Q is $qH_s/I$. Choose a torus-stable complement
of this kernel. The differential is injective there, so projecting
its target onto the image gives independent linear equations that
solve for those coordinates in terms of the others. The equations
can have other linear terms, including variations of the ideal.
An equivariant linear change makes them coordinate equations.
Their number and character are those of $P_s:=q(H/H_s)$.
The initial ideal contains all these linear terms. Dropping the
corresponding zero coordinates therefore embeds the same cone in

```math
V^-:=L_0\oplus T_\mu\oplus(qH_s/I)\oplus\beta Q^*.
```

**Adding the other levels.** Add $J_s$ and $`\beta I^*`$ as zero
coordinates. By (5) and the dual of the sequence defining Q, this
gives the representation in (4),

```math
\boxed{\mathcal V_s:=L_0\oplus T_\mu\oplus(D_s/I)\oplus uH^*.} \tag{6}
```

This construction uses choices of complements. The resulting
character is independent of them. In particular
$\dim\mathcal V_s=2N+k+n^2s$. Since the cone has dimension
$2N$, its new codimension is $k+n^2s$.

Write $\mathsf e(U):=\prod_{w\in U}(1-w)$, with multiplicities.
A zero ambient coordinate multiplies a K-polynomial by its Euler
factor. Writing $K^-:=K_{V^-}(\mathrm{TC}_{T})$, we obtain

```math
K_{V_{T}}(\mathrm{TC}_{T})=\mathsf e(C)\mathsf e(P_s)K^-,\qquad K_{\mathcal V_s}(\mathrm{TC}_{T})=\mathsf e(J_s)\mathsf e(\beta I^*)K^-. \tag{7}
```

All four Euler factors are nonzero. C and $P_s$ occur in the
ambient Hilbert tangent, which has no trivial weights. A trivial
$m_{ijp}$ requires $j=i+1$ and $L_j-V_i=p+1$, so it is below
both chain lengths and cannot occur in $J_s$. Finally H has no
weight $\beta$. A map of that weight would move a generator one
column left and one row down to row $V_i-1$, below the start
of the target chain since $V_{i-1}\ge V_i$.
This excludes a trivial weight in $`\beta I^*`$.

## 4. The exact endpoint identity

The factor that converts the cleared numerator into the pairing is

```math
\boxed{\frac BA C_{h,s}=(-1)^N q^{a(\nu)}t^{b(\lambda)-\tau(k)}\frac{\mathsf e(C)\mathsf e(P_s)}{\mathsf e(J_s)\mathsf e(\beta I^*)}.} \tag{8}
```

Together (1), (3), (7) and (8) prove (4). We verify (8) in detail
because a direct division by the Euler product of all slots fails
at horizontal overlaps.

**Binomials as characters.** For a virtual character, cancel equal
weights before applying $\mathsf e$. Let $\mathcal B$ be the
multiset of monomials w in the factors $w-1$ of B. They are the
reversed upper $q^{a+1}u^{-l}$ and lower $q^a u^{-l-1}$ hook
monomials, where a and l are the arm and leg. In a growing
column take upper on $\nu$ and lower on $\lambda$. Reverse these
choices in other columns. Set

$$ d:=\sum_{i < j}h_j,\qquad \mathcal A:=\sum_{i < j}(\beta-1)q^{j-i}\left(\sum_{r=1}^{L_i-L_j}u^{-r}-\sum_{r=1}^{V_i-V_j}u^{-r}\right), $$

where both indices run over growing columns. Then
$B=(-1)^k\mathsf e(\mathcal B)$ and $A=\beta^d\mathsf e(\mathcal A)$
by the definition of $F_b$ in the triple kernel note, §2. The
power of $\beta$ from each pair is $h_i-(h_i-h_j)=h_j$.

Let $T_0$ have all $m_{ijp}$ for $0\le p < h_j$. By equation (3)
of that note the correction is the Euler factor of
$T_0-T_0/\beta-D_s$. So the virtual character of the left side
of (8), apart from its signed monomial, is

```math
\mathcal B-\mathcal A+T_0-T_0/\beta-D_s. \tag{9}
```

Common levels in $T_0$ and $D_s$ have already cancelled. If a
weight $m_{ijp}$ is trivial, the overlap has length $p+1$.
The relation $A_x B_y^s=0$ implies that this is at most s.
Thus every trivial weight cancels. There is none in $T_0/\beta$,
since that would require $i=j$ and $p=h_j$.

For a cell z use the arm $a_\rho(z)$ and leg $l_\rho(z)$ relative
to $\rho$, allowing the leg to be negative outside the diagram.
Define the mixed character

$$ M:=\sum_{z\in\lambda}q^{a_\lambda(z)+1}u^{-l_\nu(z)}+\sum_{z\in\nu}q^{-a_\nu(z)}u^{l_\lambda(z)+1}. $$

By Lemma 7 of the module note, $`C=M-\beta E^*`$. Thus the virtual
character of the Euler quotient in (8) is

```math
C+P_s-J_s-\beta I^*=M+qH-\beta H^*-D_s. \tag{10}
```

**Comparing (9) and (10).** Invert every weight in the second
sum of M and call the result $M^\circ$. In this paragraph let
$[r]:=(1-u^r)/(1-u)$ for any integer r. For a growing column i
and a diagram $\rho$, write

$$ G_i(\rho):=\sum_{r=0}^{\rho'_{i+1}-1}q^{\rho_{r+1}-i-1}u^r. $$

The rows and columns in this sum are numbered from zero. The
partition parts on the right use one-based subscripts. Comparing
the hook choices gives

$$ \mathcal B-M^\circ=\sum_i(u^{-L_i}-\beta u^{-V_i})\big(G_i(\lambda)-G_i(\nu)\big). $$

For a row that first reaches column i, the first new term is
$u^r$. Each further box in column j changes the term by
$(1-q^{-1})q^{j-i}u^r$. The same increments hold in a row
already meeting i. Hence

$$ G_i(\lambda)-G_i(\nu)=u^{V_i}[h_i]+(1-q^{-1})\sum_{j>i}q^{j-i}u^{V_j}[h_j]. $$

Use the trace identity $`H-uH^*=(1-u)D`$ from §3. The extra
term in (10) after removing $M-D_s$ is simply $q(1-u)D$.
In $T_0-T_0/\beta-q(1-u)D$ the contribution from chain i to
chain j is

$$ R_{ij}:=\sum_{r=V_j}^{L_j-1} q^{i-j}(q u^{L_i-r}-u^{V_i-r-1}). $$

Indeed $T_0$ starts from the bottom generator of i, and multiplying
the whole source chain by $1-u$ leaves its two endpoints. For
$i=j$ this cancels $(u^{-h_i}-\beta)[h_i]$ in $\mathcal B-M^\circ$.

For $i < j$ put $a:=h_i$, $b:=h_j$ and $g:=q^{j-i}u^{V_j-V_i}$.
Then $R_{ij}=g^{-1}u^{-b}[b](\beta u^a-1)$. The contribution of
this pair to $\mathcal B-M^\circ-\mathcal A$, divided by g, is

$$ (1-q^{-1})(u^{-a}-\beta)[b]+(\beta-1)[b-a]. $$

On the other hand,

```math
(R_{ji}+R_{ij}^*)/g=(\beta u^b-1)u^{-a}[a]+(q^{-1}u^{-a}-u)[b].
```

These sum to zero by $[b-a]=u^{-a}([b]-[a])$ and
$(1-u^b)[a]=(1-u^a)[b]$. Consequently (9) minus (10) is

```math
M^\circ-M+\sum_{i < j}(R_{ij}-R_{ij}^*). \tag{11}
```

**Recovering the unit.** For a virtual character R with no trivial
weights, the Euler contribution of $`R-R^*`$ is
$(-1)^{\dim R}\det R$, by inverting each binomial. For $i < j$
the negative terms in $R_{ij}$ have nonzero q exponent and the
positive ones have $L_i-r\ge1$. Each pair of terms has rank zero
and determinant $\beta u^a$, so

$$ \det R_{ij}=(\beta u^a)^b. $$

Meanwhile the contribution of $M^\circ-M$ is

$$ (-1)^{|\nu|}q^{a(\nu)}u^{\sum_i\sum_{0\le r < V_i}(r-L_i)}, $$

where the last sum includes the unchanged columns. For each i
the inner sum equals $-\tau(L_i)+\tau(h_i)$. Adding
$\sum_{i < j}h_i h_j$ gives $-b(\lambda)+\tau(k)$. Finally
the power $\beta^d$ cancels the one from A, and the sign
$(-1)^k$ from B gives $(-1)^N$. This proves (8).

## 5. What the walls detect

A lower wall is $m_{iip}=\beta$ with $p=h_i < s$.
Its forced linear factors have levels at least $h_i$ in row
or column i. Taking the union of those sites over all short
columns gives precisely $J_s$, each labelled site once. Thus
the lower-wall product has a geometric realization by the added
zero coordinates. In particular its simultaneous divisibility
does not require coprimality of specialized factors.

An upper wall $m_{ij,p}=1$ means that $j=i+1$ and that the
physical columns overlap in $p+1$ rows. The corresponding block
of $A_x$ sends $e_i$ to $y^{h_j-1-p}e_j$. Composing on either
side with an element of H gives a map with source i or target j
killed by $y^{p+1}$. Therefore I is contained in the span of
the union of the upper double stars through their respective
levels. The zero coordinates $`\beta I^*`$ give a subcollection,
with multiplicities, of the factors $1-m/\beta$ up to units.
The subspace can be proper. The commutator argument alone
does not give the full upper-wall product.

For a vertical strip $A_x=0$ and $I=0$. If in addition all
$h_i\ge s$, then $J_s=0$. In this case the change of ambient
space only removes linear equations. For the two-column family,
the remaining determinant graph in the two-column germ note
can still have additional equations with independent linear
terms. Formula (6) does not require a minimal embedding.

The Jack specialization is a consequence of (4). Under
$q=1+\alpha\gamma$ and $t=1+\gamma$, the monomial in (4) has
constant term one. Set $c:=k+n^2s$. The coefficient
of $\gamma^c$ in the cleared sum is $(-1)^c$ times the
multidegree of this embedding at $(\alpha,-1)$, with all lower
terms zero. The sign uses the negative-exponential convention of
[mdegF](../StanleyConj/GenTangentConeDefs.lean). A single zero
coordinate of weight $q^a u^b$ contributes $b-a\alpha$ in degree
one. The order is exactly c for indeterminate $\alpha$. Indeed (8)
has order $2N-c$ by (7) and the absence of trivial weights.
The [pairing has order at least 2N](../StanleyConj/BddPairPolynomial.lean).
At $q=t$ the scalar product is the Hall product and monic Macdonald
functions specialize to Schur functions by triangularity and
orthogonality. The pairing is then the positive Schur coefficient
times three integral hook products, with exactly $2N$ simple
vanishing factors. Thus the leading coefficient is nonzero already
at $\alpha=1$ for the pairing. To recover the norm-cleared Jack pairing
$g_{\mu\nu;\lambda}$, restore (8) and take degree $2N$ in
the whole pairing. The endpoint ratio may have a pole.

## 6. Three corners and the Plücker cone

Consider $\mu=\nu=(2,1)$ and $\lambda=(3,2,1)$. The three
added cells are isolated, so $n=k=3$, $s=R=1$ and all
$h_i=1$. Here $I=J_s=P_s=0$ and $e=9$, so even the nested
normal C has dimension zero. We can keep the original ambient
space $V_{T}$. The formula simplifies to

```math
\mathcal N_1(T)=qt^6 K_{V_{T}}(\mathrm{TC}_{T}). \tag{12}
```

There is an independent way to compute the right side. The hook
germ in `b498edc:notes/bdd_hook_germ.md`, §1, Theorem 1, and
§§2–3, (8)–(9), gives the cone over the Grassmannian
$\mathrm{Gr}(3,6)$ and two free coordinates. In detail the hook
chart at these corners has matrices $A_x,B_y$, scalars of
weights $U:=q^2/u$, $V:=u^2/q$ and two free translations of
weights q and u. On the open chart with first scalar nonzero,
the Plücker coordinates are that scalar, the entries of the first
matrix, its signed complementary minors divided by the scalar,
and the signed determinant divided by its square. The change of
signs has no effect on the characters. Taking the reduced closure
gives the Plücker cone, also identified in
[S6Plucker](../StanleyConj/S6Plucker.lean). This presentation is
homogeneous in ordinary degree, so taking the tangent cone
preserves it. The two eliminated coefficients of the characteristic
polynomials have weights q and u. The ambient K-polynomial is
therefore $(1-q)(1-u)K_{\mathrm{Gr}}$, where the last numerator
is taken in the 20 Plücker coordinates.

One can compare both calculations with three independent weights
$w_1,w_2,w_3$ replacing the weights of the added cells. The
direct edge labels are $q w_i/w_j$. Starting with the first
Plücker coordinate of weight U, replacing a target index j by
a source index i multiplies its weight by $q w_i/(U w_j)$.
On the flow side the input is

$$ f_\mu=(t-1)(q-1)\big((qt^2-1)e_1-(t^3-1)\big) $$

by `8ee4644:notes/bdd_first_column.md`, §1, (1)–(2), at
$m=2$ with one remaining box. The first input has the common
factor $t-1$ and the duality on the one-box elementary function
contributes $(q-1)/(t-1)$.

The [checker](../tools/check_flow_tangent_cone.py) counts 26,732
forward points over 328 margins. It enumerates binary masks,
counts each with its multiplicity and uses conservation to recover
the other six amounts from the remaining margins. The constant
word requires all six to vanish. On the geometric side it verifies
the straightening of all 35 incomparable pairs of maximal minors
of a generic three by six matrix by direct expansion. Each
replacement strictly decreases the sorted list of column triples
in lexicographic order. Products supported on chains have distinct
diagonal leading monomials, since the sorted entries of each row
determine the chain. This proves they are a basis. Splitting the
chains according to whether they use a given triple computes the
numerator recursively. The two independent calculations give the
same 865-term Laurent polynomial in $q,u,w_1,w_2,w_3$, including
the factor $qt^6(1-q)(1-u)$ on the Grassmannian side.

At the physical corner weights $(u^2,qu,q^2)$ and $(q,t)=(2,3)$
the flow numerator is $11118272/27$. The endpoint factor $qt^4$
gives $G_{T}=66709632$, agreeing with
`99aefe1:notes/bdd_flow_examples.md`, §2. This example distinguishes
the dimension 14 of the flow polytope from the dimension 12 of
the cone and the dimension 9 of the margin-generating representation
$D_s$. The margin polytope itself has dimension five, since the
row and column totals coincide and the nine generators span that
hyperplane.

## 7. A two-by-two square on a wall

Take $\mu=(2,2)$, $\nu=(2)$ and $\lambda=(2,2,2)$. The two
chains both have length two. Here $s=2$ and $J_s=P_s=0$.
Between the two chains $A_x$ is a single identity map. The weight
$m_{0,1,1}=1$ occurs in $D_s$. Its direction belongs to I,
since rescaling one chain changes this map. Setting the direct
Euler factor to zero before clearing would lose the answer.

In fact $H$ consists of two by two matrices over
$\mathbb C[y]/(y^2)$. Commuting with the single off-diagonal
matrix unit gives the span of that matrix unit and a difference
of diagonal units, each with both allowed powers of y. Thus I
has weights $1,u^{-1},q,q/u$. The four added zero directions
in $`\beta I^*`$ have weights $\beta,\beta u,u,u^2$.
The upper wall at level one marks six slots, including two
copies of each diagonal weight. Only four are accounted for by I.

Here W is cyclic with annihilator $I_\mu$. Near a cyclic pair
the ideal is determined by the pair and a fixed cyclic vector
stays cyclic on an open neighbourhood. To describe the slice,
give the module a cyclic vector and use the monomial basis this
produces. The resulting framed chart is the Hilbert chart times
a choice of basis. Forgetting the vector is smooth of relative
dimension k. More explicitly, first-order variations of the ideal
come from the multiplication matrices of the universal quotient
in that basis. A variation with fixed ideal is a change of basis
since the quotient maps isomorphically onto the cyclic module.
Hence the transverse map to the Hilbert chart has invertible
differential. The framed cyclic locus is smooth by this description,
and the transverse graph is the graph of a formal isomorphism.
Its cone in the product of the two tangent spaces is linear with
normal representation $T_\mu$. The graph condition holds on
the entire cyclic chart by density of distinct-point ideals.

By (7) the resulting test of (4) is

```math
\mathcal N_2(T)=q^2t^{10}\,\mathsf e(T_\mu)(1-\beta)(1-\beta u)(1-u)(1-u^2). \tag{13}
```

The checker enumerates 194,878 forward points over 65 margins.
For each direct mask it distributes the remaining boundary
amounts between the two intermediate vertices. Conservation
determines the total on the two internal edges, which it splits
in every possible way. It uses the four word coefficients of
`fd31fdf:notes/bdd_kernel_flows.md`, §5, restoring the common
factor $q-1$. Multiplying both sides by the common block
denominator $2(1-z)^2(1+z)$ with $z:=t/q$ gives identical
Laurent polynomials. At $(q,t)=(2,3)$ the numerator is
$8377600/3$. The endpoint factor $18603/56$ gives
$G_{T}=927669600$.

The overlap kills all words of length below two in the operator
calculation. To test the sum including those words, the checker
also evaluates the same sum at the separated columns of
$(3,3,1,1)/(2,2)$ with the same first input. The endpoint
factor 57,024 gives 25,436,542,095,360 at $(2,3)$, agreeing
with the table in `99aefe1:notes/bdd_flow_examples.md`, §2.

## 8. Verification and limits

Run the checks together with

```sh
python3 -B tools/check_flow_tangent_cone.py --size 12
```

The first check covers all 8,583 nonempty skew pairs with output
size at most 12, including 1,526 containing a square. It allows
the empty inner diagram for the character calculations. For each
pair it compares the centralizer computed by linear equations with
the chain description of H, computes E from simultaneous commutation
and checks the two descriptions of F. For all 43,464 choices of s
between the maximum consecutive overlap and k, inclusive, it checks
the bounds on the orbit weights, the trivial weights and the sign
and both exponents in (8) by comparing signed binomial multiplicities.
These tests of the character identity do not require selecting a
supported first input. The two flow enumerations and their independent geometric
calculations are described in §§6–7.

The [Lean comparison](inprogress/flow-geometry/triangle.md)
proves (3) by identifying (2) with the cleared shift sum before
restoring the endpoint factor. It proves (8) from the prescribed
weight balance on Schur support and proves (4) for any such graded
presentation. [MacdonaldFlowAmbient](../StanleyConj/MacdonaldFlowAmbient.lean)
proves `MacdonaldFlow.Cone.ambientSpaceTheorem_holds` for the
hypotheses in §1. The [Lean construction](inprogress/flow-geometry/triangle.md#constructing-the-presentation)
proves the required weight bound directly on the framed chart.
It uses the differential of the same second-column relation
as in §3. It obtains the character in (6) by cancelling the frame
weight by weight. The signed Pieri sum in
[MacdonaldFlowPieri](../StanleyConj/MacdonaldFlowPieri.lean)
uses different weights from (2).
The geometric comparison (1) in Lean uses the two Haiman inputs
listed in [UnionFKTheorem](../StanleyConj/UnionFKTheorem.lean).

The [one-vertex resolution](macdonald_flow_resolution.md)
explains the internal weights and the cancellation outside the
margin polytope for the vertical-strip hook with $R=1$. It gives
the minimal Tor character for the three corners of §6. A complex
for the general block weights and for the change of frame in (6)
remains open.
