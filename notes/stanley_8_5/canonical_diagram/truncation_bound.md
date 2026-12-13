# Computing the common diagram from the unique LR tableau

**12 December 2026.** This is a written proof of a tableau formula.
The [Lean theorem](../../../StanleyConj/SmoothArmLeg.lean#L268) proves that the
counts are canonical by [a different finite calculation](arm_leg_counts.md).
The tableau recursion and the bound below have not been formalized.
For a direct calculation without any other LR coefficients, use the
[split and pivot rule](tableau_splits.md).

Let $T=(\mu,\nu;\lambda)$ have $c^\lambda_{\mu\nu}=1$. Take the unique
Littlewood–Richardson tableau of shape $\lambda/\mu$ and content $\nu$,
keeping the inner boundary $\mu$. Use the effective hook states in the
product, so the recorded states on $\lambda$ are flipped. Put $r=\ell(\lambda)$.

**Theorem.** For each hook length $h\ge1$, the polynomial

$$ U_h(y)=\sum_{a=0}^{h-1} n_U(a,h-1-a)y^a $$

is determined by the entries, column slacks and lattice-word slacks of the
unique tableau, each truncated at

```math
K_{r,h}=\max(2h+1,\,2h\Delta_r).
```

The integer $\Delta_r$ depends only on the number of rows and is specified
below. One can use the larger explicit bound $(2h+1)(r(r+3)/2)!$.

Truncation at $b$ means replacing $v$ by $\min(v,b)$. In particular, two
multiplicity-one tableaux with the same truncated data and the same number
of rows give identical counts at length $h$. For the empty triple all
counts vanish. The rule is local in the number of boxes moved and the
size of slack that can affect the answer. It may use widely separated rows
and its cost can grow with $r$.

The calculation has three steps. First count admissible changes to the
tableau. Then give each change a weight by moving boxes in the three
boundaries. Finally take out the contributions of shorter hooks. The
inputs are integer data, and the procedure uses polynomial arithmetic
over the rationals. It needs no Macdonald pairing or tangent space as input.
For the simplest instance, [the corner formula](#the-first-coefficient)
uses only changes that move a single box.

## 1. Changes to a single tableau

For $1\le j\le r$ write $x_{0j}=\mu_j$ and let $x_{ij}$ count the letters
$i$ in row $j$ for $1\le i\le j$. The boundary map $B$ reads the inner
shape, the content and the outer shape, in that order.

$$ Bx=\left((x_{0j})_j,\ \left(\sum_{j=i}^r x_{ij}\right)_i,\ \left(\sum_{i=0}^j x_{ij}\right)_j\right)=T. $$

Write $Ax$ for the list of all entries of $x$ and the following differences
for $1\le i\le j < r$.

$$ \sum_{p=0}^{i-1}x_{pj}-\sum_{p=0}^i x_{p,j+1},\qquad \sum_{q=i}^j x_{iq}-\sum_{q=i+1}^{j+1}x_{i+1,q}. $$

We count rows from the bottom in French notation. The first difference
measures room for strict increase up columns, the second for the
lattice-word condition. These are the LR triangles of
[Pak and Vallejo, *Combinatorics and geometry of Littlewood–Richardson cones*, 13 November 2003, §3, Lemma 3.1, pp. 5–6](https://www.math.ucla.edu/~pak/papers/liri91.pdf#page=5).
We include nonnegativity of the inner boundary and diagonal entries, which
holds for partition tableaux. Rows are weakly increasing, so the numbers
specify the filling.

Even the boundary gaps can be read from the truncated data. Denote the
two displayed slacks by $C_{ij}$ and $D_{ij}$ in order. For $1\le j < r$,

$$ \mu_j-\mu_{j+1}=C_{1j}+x_{1,j+1},\qquad \nu_j-\nu_{j+1}=D_{j,r-1}+x_{jr},\qquad \lambda_j-\lambda_{j+1}=C_{jj}+D_{jj}. $$

The final gaps to zero are $x_{0r}$, $x_{rr}$ and $\sum_{i=0}^r x_{ir}$.
These are sums of nonnegative terms, so truncating the summands and then
the sum at the same threshold gives exactly the truncated gap.

For an integer change $\delta$ of the three boundaries, preserving each
size, let

```math
N_x(\delta)=\#\{v\in\mathbb Z^{r(r+3)/2}:Bv=\delta,\ Av\ge -Ax\}.
```

If the new boundaries $(\alpha,\beta;\gamma)$ are partitions, adding $x$
is a bijection from these changes to their LR triangles. Thus the number is
$c^\gamma_{\alpha\beta}$. In the recursion only changes with
$\lVert\delta\rVert_1\le 2h$ occur. They can all be counted using bounded
integer changes to the original array.

### Why large slacks can be ignored

Let $I$ be the indices where $(Ax)_i=0$. The only real solution of
$Bv=0$ and $A_Iv\ge0$ is zero. Otherwise the rational inequalities admit
a nonzero rational solution, by fixing one nonzero coordinate to 1 or −1
and solving the resulting rational system. A sufficiently small positive
rational multiple added to $x$ preserves every inequality. Clearing
denominators gives two distinct integral tableaux of the same stretched
triple. This contradicts [Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor products II*, v2, §6.1, p. 26](https://arxiv.org/pdf/math/0107011v2#page=26).

Consequently the polyhedron

```math
Q_\delta=\{v:Bv=\delta,\ A_Iv\ge0\}
```

is empty or bounded. Indeed, a sequence of unbounded norm would yield a
nonzero homogeneous solution by normalizing and taking a subsequence.
This is useful in practice. Generate integer changes satisfying just the
tight conditions and test the remaining slacks afterwards.

Let $d=r(r+3)/2$ and let $\Delta_r$ be the largest absolute determinant
of a $d$-row square submatrix of the stacked matrix of $A$ and $B$.
It is at least one because $A$ includes the identity. At a vertex of
$Q_\delta$ choose $d$ independent tight rows to form a matrix $M$.
The corresponding right-hand side $b$ consists of entries of $\delta$
and zeros. For any row $w$ of $A$, the entries of $wM^{-1}$ are ratios
of row-replacement determinants to $\det M$. They have absolute value
at most $\Delta_r$. Hence, at every vertex and therefore throughout
$Q_\delta$,

$$ |wv|\le \Delta_r\lVert b\rVert_1\le 2h\Delta_r. $$

This bounds the entries of $v$ as well as the changes in every slack.
Replacing each slack by its truncated value leaves the tight system
unchanged and gives the same answer on that system. This proves the
claimed bound. The crude replacement $\Delta_r\le d!$ follows from the
determinant expansion since all matrix entries are $0,1,-1$.

**Consequence for stretching.** Fix $h$ and replace the three partitions
by their positive integer multiples by $s$. The unique tableau array is
$sx$ by the same stretching theorem. Once $s\ge K_{r,h}$, each truncated
entry or slack is either zero or the cutoff. Thus all hook counts of
length $h$ stabilize, and their stable values depend only on which
entries and inequalities were zero in the original tableau.

## 2. Weights from moving boxes

Work with formal vectors indexed by partitions, using $[\rho]$ for a
basis vector. Set $L=r+h$. Use the strictly decreasing row coordinates
$b_i=\rho_i+L-i$ for $1\le i\le L$, padding with zeros.

For $k\ge1$, the operator $R_k$ adds $k$ to one coordinate, sums over the
choices, discards collisions and sorts back into decreasing order with the
sign of the sorting permutation. Its transpose subtracts $k$ instead,
discarding negative results as well. Thus $R_kR_k^\mathsf{T}$ removes
$k$ boxes and adds back $k$ boxes, possibly elsewhere. To see the size
bound directly, decreasing one coordinate cannot increase any order
statistic, and the sum drops by $k$. Increasing one coordinate reverses
this argument.

Use these operators only on vectors reached from the three original
partitions within the degree budget $h$. Define $E_0=1$ and for $j>0$ put

$$ E_j=\frac1j\sum_{m=1}^j(1-y^m)\sum_{k\mid m} R_k R_k^\mathsf{T} E_{j-m}. $$

Every move of $k$ boxes costs at least $k$ units of degree. Thus the padding
suffices even when rows are created. A step of cost $m$ can change the
partition by at most $m$ box moves, measured by half the sum of absolute
row changes.

For each original shape $\rho$ let $\Pi_\rho$ retain the partitions
strictly below it in dominance order. Start with
$S_{\rho,0}=V_{\rho,0}=[\rho]$. For $1\le j\le h$ use

$$ Z_{\rho,j}=\sum_{m=1}^j E_m S_{\rho,j-m},\qquad S_{\rho,j}=-\Pi_\rho Z_{\rho,j},\qquad V_{\rho,j}=Z_{\rho,j}+S_{\rho,j}. $$

The projection is always relative to the starting partition. Combine
the input vectors $S$ and the output vector $V$ by

```math
f_j(y)=\sum_{i+k+l=j}\ \sum_{\alpha,\beta,\gamma} S_{\mu,i}(\alpha)S_{\nu,k}(\beta)V_{\lambda,l}(\gamma)\,N_x(\alpha-\mu,\beta-\nu,\gamma-\lambda).
```

In this sum drop all endpoints with more than $r$ rows. As proved below
the output coefficients vanish there, and inputs with more rows than the
output give zero by the LR rule. Every remaining boundary change satisfies
the bound of §1. In particular $f_0=1$.

Only row gaps through $2h+1$ matter. To see this, keep the original index
of each coordinate as it moves. Each displacement has absolute value at
most $h$. Two coordinates originally separated by more than $2h$ cannot
meet or exchange order. Shorter distances are determined exactly by the
truncated gaps and the index differences. The same test against zero
detects a negative coordinate. After sorting, the change in any row can
be read from its displacement and the distance from its original position
to the new position. Indeed, each sorted coordinate changes by at most $h$
since every unsorted one does. If the original coordinate $b_i$ lands in position
$j$, both $b_i$ and $b_j$ therefore lie within $h$ of its new value.
Their original distance is at most $2h$. All dominance tests use partial
sums of these row changes. Rows beyond $r$ were initially zero, so the
endpoint length test also uses only these data.

### Proof of the weights

Identify $[\rho]$ with the Schur function $s_\rho$. Multiplying the
bialternant numerator by the power sum $p_k$ increases one alternant
exponent by $k$, summed over all choices. This proves the rule for $R_k$
by expanding the determinant. Schur orthonormality makes the transpose
the Hall adjoint, which is $`k\,\partial/\partial p_k`$ by the diagonal
power-sum norms. These facts use I. G. Macdonald,
[*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995)](https://academic.oup.com/book/52932),
I (3.1), (4.7) and (4.8). Equivalently one can work in infinitely many
variables and pad only when evaluating a path.

Put $q=yz$ and $t=z$. The operator converting the Hall form into the
Macdonald form acts on a power-sum monomial $p_\eta$ by the scalar in
Macdonald VI (1.5) divided by the Hall norm, namely

$$ \prod_{k\in\eta}\frac{1-y^kz^k}{1-z^k}. $$

Its logarithmic derivative with respect to $z$, multiplied by $z$, has
coefficient at $z^m$ equal to $`(1-y^m)\sum_{k\mid m} k\,d_k(\eta)`$,
where $`d_k`$ is part multiplicity. The operator $`R_kR_k^\mathsf{T}`$
acts on $`p_\eta`$ by $`k\,d_k(\eta)`$. Comparing coefficients of the
differential equation proves that the change of form is
$`E(z)=\sum_j E_jz^j`$.

Monicity and triangularity in Macdonald VI (4.7) give
a leading term $s_\rho$ in $P_\rho$ and only strictly lower Schur terms,
since the Schur-to-monomial transition is unitriangular in dominance order.
Orthogonality to those lower Schur functions is
$\Pi_\rho E(z)P_\rho=0$. The constant matrix of $E$ is the identity.
Solving degree by degree gives exactly the two recursions for $S$ and
$V$, which represent $P_\rho$ and $E(z)P_\rho$. These expansions at the
origin are regular by the same unit constant matrix argument.

Moreover $V_{\lambda,j}(\gamma)=0$ unless $\gamma$ dominates $\lambda$.
Indeed $s_\gamma$ is a combination of $P_\tau$ with $\tau$ dominated
by $\gamma$. Only the $P_\lambda$ term can pair with $P_\lambda$.
Such a $\gamma$ has at most $r$ rows. This justifies the endpoint
restriction. The Schur product rule now proves

$$ \sum_{j=0}^h f_j(y)z^j\equiv\langle P_\mu P_\nu,P_\lambda\rangle_{yz,z}\pmod {z^{h+1}}. $$

## 3. Reading off the diagram

For $1\le j\le h$, in increasing order, compute

$$ L_j=j f_j-\sum_{i=1}^{j-1}L_i f_{j-i},\qquad U_j(y)=\frac{L_j-\sum_{d\mid j,\ d < j}d(1-y^{j/d})U_d(y^{j/d})}{j(1-y)}. $$

Indeed $L_j$ is the degree $j$ coefficient of $zF'/F$ for
$F=\sum_j f_j z^j$, with the derivative taken in $z$. In the
[multiplicity-one product](arm_leg_counts.md#why-the-counts-are-forced),
divide out the lower hook at every box. An upper hook at arm $a$ and
hook length $d$ contributes the ratio

$$ \frac{1-y^{a+1}z^d}{1-y^a z^d}. $$

Its contribution to $L_j$ is zero unless $d$ divides $j$, in which
case it is $d(1-y^{j/d})y^{aj/d}$. This proves the recursion, including
exact divisibility by $j(1-y)$. Consequently

$$ n_U(a,\ell)=[y^a]U_{a+\ell+1}(y),\qquad n_L(a,\ell)=m(a,\ell)-n_U(a,\ell). $$

Here $m$ counts all boxes of that type. In row $i$ of a shape $\rho$,
such a box occurs exactly when
$\rho_{i+\ell}\ge\rho_i-a>\rho_{i+\ell+1}$, with zero padding.
This last test also uses only truncated gaps. Assign upper hooks to the
indicated number of boxes in each class, then reverse the output labels.

### The first coefficient

For corners the entire calculation reduces to one-box moves. Write
$\rho^\uparrow$ and $\rho^\downarrow$ for the sets of partitions obtained
by moving one box to an earlier or a later row, respectively. The arrows
refer to dominance order. Moving to an earlier row increases dominance
and moves the box towards the bottom in French notation. Let
$b(\lambda)$ be the number of removable corners. Then

$$ n_U(0,0)=b(\lambda)+\sum_{\gamma\in\lambda^\uparrow}c^\gamma_{\mu\nu}-\sum_{\alpha\in\mu^\downarrow}c^\lambda_{\alpha\nu}-\sum_{\beta\in\nu^\downarrow}c^\lambda_{\mu\beta}. $$

Indeed $E_1=(1-y)R_1R_1^\mathsf{T}$. Returning the box gives the corner
multiplicity, and each genuine move has coefficient one. The input
projection retains moves to later rows with a minus sign, and the output
retains the diagonal and moves to earlier rows. Each coefficient here counts
admissible changes to the same unique tableau as in §1.
