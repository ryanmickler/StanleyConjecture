# The shifted strong Stanley conjecture

**12 December 2026** [The Lean theorem](../../StanleyConj/ShiftedStrongStanley.lean)
proves the monic form of Alexandersson–Mickler Conjecture 4.1. There
are two cases. In top degree use Stanley 8.5. In positive defect,
multiplicity one determines a unique common corner. Deleting it reduces
the problem to an ordinary multiplicity-one triple. The main geometric
step is to prescribe all hooks affected by the deletion in a single
ordinary diagram.

The proof has [three cited inputs](../progress/shifted_strong_stanley.md#published-inputs).
They are those of the ordinary proof, and only the simultaneous
prescription of hooks uses them. The Schur classification uses Molev's
double Littlewood–Richardson rule. The Jack deletion identity uses
Lassalle's theorem on the shift. Lean proves both,
[Molev's rule](bar_monomials_and_molev.md#2-molevs-rule) in
[ShiftedMolevRule](../../StanleyConj/ShiftedMolevRule.lean) and Lassalle's
theorem in [ShiftedJackLassalleProof](../../StanleyConj/ShiftedJackLassalleProof.lean).
We give the mathematical argument below, with links to the individual
formalizations.

## 1. Normalization

Use one-based row and column indices, with row one the longest row.
For each cell of arm $a$ and leg $\ell$ use the upper and lower hooks

$$ h^U:=(a+1)\alpha+\ell,\qquad h^L:=a\alpha+\ell+1. $$

Write $H_\rho$ for the product of the lower hooks of a partition $\rho$,
$`H'_\rho`$ for the upper product and $`j_\rho:=H_\rho H'_\rho`$.
Let $`P^\#_\rho`$ be the monic shifted Jack function with top part $`P_\rho`$,
and set $`J^\#_\rho:=H_\rho P^\#_\rho`$. For $T=(\mu,\nu;\lambda)$ set
$n:=|\lambda|$ and $d:=|\mu|+|\nu|-n$. For ordinary Jacks the norm formula is $`\langle J_\rho,J_\rho\rangle_\alpha=j_\rho`$
(Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed.,
VI (10.16), (10.21)–(10.22), [Lean proof](../../StanleyConj/JackLimitMain.lean)).
The two product coefficients and the norm-cleared quantity are

```math
P^\#_\mu P^\#_\nu=\sum_\lambda c^{\#,\lambda}_{\mu\nu}P^\#_\lambda,\qquad J^\#_\mu J^\#_\nu=\sum_\lambda d^{\#,\lambda}_{\mu\nu}J^\#_\lambda,
```

```math
G^\#(T):=j_\lambda d^{\#,\lambda}_{\mu\nu}=H_\mu H_\nu H'_\lambda c^{\#,\lambda}_{\mu\nu}.
```

In top degree $d=0$ this is the ordinary pairing
$g_{\mu\nu;\lambda}=\langle J_\mu J_\nu,J_\lambda\rangle$.
We call the triples with $d>0$ strictly shifted. Their multiplicity is the **monic** coefficient at one,
$`C(T):=c^{\#,\lambda}_{\mu\nu}(1)`$. We use the same notation at $d=0$,
where it is the usual Schur coefficient. When referring to a coefficient
by a triple, the third entry is always the output.

Alexandersson–Mickler, [*New cases of the Strong Stanley Conjecture*, v3](https://arxiv.org/pdf/2309.13870v3#page=23),
§4, Conjecture 4.1, p. 23, ask for one hook per box if $C(T)=1$,
with $n$ upper and $|\mu|+|\nu|$ lower hooks. The displayed change of
basis above their conjecture repeats the first input in the denominator.
The definition by multiplication gives $H_\mu H_\nu$ there, as in Alexandersson–Féray,
[*A positivity conjecture on the structure constants of shifted Jack functions*,
v1, §4, (4)–(5), p. 3](https://arxiv.org/pdf/1912.05203v1#page=3). The formulas below use that symmetric normalization.

**Normalization matters.** With the repeated denominator, the displayed
coefficient at one would instead be $C(T)H_\nu(1)/H_\mu(1)$. Take
$\mu=\lambda=(2)$ and $\nu=(1)$. Multiplication by the one-box shifted
Schur function has diagonal entry $|\lambda|=2$, since the sole cell
in the one-box tableau has label one and contributes two. Thus $C(T)=2$ and the printed quotient
is one. But $`G^\#(T)`$ at one is $2\cdot2\cdot1\cdot2=8$, while every
choice of one hook per cell gives $2\cdot1\cdot2=4$. This disproves
the literal asymmetric reading. The monic product determines
the symmetric reading uniquely.

**Theorem (shifted strong Stanley conjecture).** For the monic product,
$C(T)=1$ implies that $`G^\#(T)`$ is a product of one hook per cell of
the three diagrams, with exactly $n$ upper and $|\mu|+|\nu|$ lower hooks.
More precisely, if $d>0$, then $C(T)=1$ if and only if $d=1$ and
there is a common removable box $b$ such that the ordinary Schur
coefficient of the reduced triple is one,

```math
[s_{\lambda-b}]\,s_{\mu-b}s_{\nu-b}=1.
```

In that case the common removable box is unique. If $d<0$ the product
coefficient is zero by degree. For $d=0$ passage to the highest
homogeneous part gives the ordinary case of Stanley 8.5, proved in
[the smoothness argument](../stanley_8_5/smoothness_and_8_5.md#4-smoothness-and-stanleys-product).
Sections 2–4 prove the remaining assertions.

[ShiftedNormalization](../../StanleyConj/ShiftedNormalization.lean) proves
the monic product expansion, the formula for the norm-cleared coefficient
and the counterexample at one. In the formal statement, the shifted Schur
coefficient at one is defined by Molev’s specialized tableau formula in
§2. The identification with shifted Schur multiplication uses his
Corollary 3.3. We do not take a rational-function limit of shifted Jacks
inside Lean. The shifted Jack product itself uses
[degree projections](../../StanleyConj/ShiftedJack.lean) as in Mickler,
[*Congruences of shifted Jack Littlewood–Richardson coefficients*, v3,
§§2.1–2.3, pp. 5–7](https://arxiv.org/html/2606.17822v3#S2.SS1).

## 2. Which shifted Schur coefficients can equal one?

**Lemma.** If $d>0$ and $C(T)=1$, then $d=1$ and exactly one box
$b=(i,j)$ is removable from all three shapes. The corresponding
double Schur coefficient is $z_{i-j}-z_{i-j+1}$.

**Proof.** Use Molev, [*Littlewood–Richardson polynomials*, v3](https://arxiv.org/pdf/0704.0065v3#page=7),
(1.9), pp. 4–5, Theorem 2.1, (2.2), p. 7, and
[Corollary 3.3, (3.4), pp. 16–17](https://arxiv.org/pdf/0704.0065v3#page=16).
The tableau has shape $\mu$ and the barred entries give a chain from
$\nu$ to $\lambda$, each bar adding one box to the indicated row.
The entries are positive, weakly decreasing along rows and strictly
decreasing down columns. Read columns left to right, each from bottom
to top. The top entry of column $j$ is at most $\lambda'_j$. We
write $z_k$ for Molev's parameter $a_k$.

Let $\rho^q$ be the shape after the first $q$ columns, with
$\rho^0=\nu$. A column adds at most once per row, in increasing
order of row index. Thus it suffices to check that each column
ends in a partition. When adding to a row, any required addition
to the preceding row in that column has already taken place.
For an unbarred cell $(a,j)$ with entry $t$, the length in row $t$
is the same throughout that column. Its factor and specialization
at $z_k=-k$ are

$$ z_{t-\rho^{j-1}_t}-z_{t-j+a}\quad\longmapsto\quad \rho^{j-1}_t-j+a. $$

Boundedness forces row $t$ to reach length $j$ by the end of
column $j$. Indeed each later column can add at most one box to
that row, and a column beyond its final length cannot contain $t$.
Thus every such integer is strictly positive. There
are $|\lambda|-|\nu|$ bars and hence $d$ unbarred cells. If $C(T)=1$,
there is exactly one bounded tableau with its bars, and every
unbarred cell contributes one.

**All unbarred entries are in the first row.** Fix such an entry $t$
at $(a,j)$. Its current length is $\rho^{j-1}_t=\rho^j_t=j-a+1$.
Boundedness gives $\lambda_t\ge j$. If a later barred $t$ occurs,
let $k$ be its last column. At most one per column is possible, so

$$ k\le\lambda_t\le \rho^j_t+k-j=k-a+1. $$

If there is no later bar on $t$, we have $j\le\lambda_t=\rho^j_t$.
Either way $a=1$ and $\rho^{j-1}_t=\rho^j_t=j$.

**The height of column $j$ in the output is $t$.** If $t<\lambda'_j$,
we can increase the entry by one without changing the bars unless
the preceding top entry is also $t$. That entry could not be unbarred,
since then $\rho^{j-1}_t=j-1$. If it is barred, move its bar one
column to the right onto the chosen $t$. The only change to column
endpoints is a decrease of $\rho^{j-1}_t$ from $j$ to $j-1$. In column
$j-1$ no label exceeds $t$, so row $t+1$ at that endpoint still has
its length from before the addition to row $t$, at most $j-1$.
The change is legal. Both alternatives contradict uniqueness.

**Row $t$ starts and ends with length $j$.** We now know
$\lambda_{t+1} < j$. If $\nu_t < j$, move the last earlier bar on a $t$
to our cell. This decreases row $t$ from $j$ to $j-1$ at each
intervening endpoint. Row $t+1$ is always shorter than $j$, so the
result is legal. Thus $\nu_t=j$.

If $\lambda_t>j$, equality in the bound involving $k$ forces a barred
$t$ in every column from $j+1$ to $k$. Each is at the top by weak
row decrease. Move the bar at $j+1$ to $j$. This increases only
$\rho^j_t$, to $j+1$. For $t=1$ the change is legal. For $t>1$ the
only possible obstruction is $\rho^j_{t-1}=j$. Then column $j+1$
must add to row $t-1$ before adding to row $t$. Its second entry
must be $t-1$. The second entry of column $j$ is therefore also
$t-1$ by the row and column inequalities. It is barred, since only
top cells can be unbarred. But $`\rho^{j-1}_{t-1}\ge\rho^{j-1}_t=j`$,
so already $`\rho^j_{t-1}\ge j+1`$, a contradiction. This proves that
the move is legal and contradicts uniqueness. Hence $`\lambda_t=j`$,
and $(t,j)$ is removable from both $\nu$ and $\lambda$.

**The same corners occur in the other input.** The double Schur
coefficient before specialization is now a product of simple
differences $z_{t-j}-z_{t-j+1}$ over the unbarred entries.
Interchanging the two inputs gives the same polynomial by
commutativity. To detect a particular difference of index $r$, set

$$ z_m:=-m+𝟏_{m>r}. $$

Every simple difference is one except the one at $r$, which is zero.
Thus the two products have exactly the same set of indices. Distinct
removable boxes of $\lambda$ have distinct row minus column indices,
so each of these boxes is removable from $\mu$ too.

Conversely every common removable box $(t,j)$ forces the top cell of
column $j$ to be an unbarred $t$ in **any** bounded tableau. The column
has height $t$ and is bounded by $t$, so its entries are
$t,t-1,\ldots,1$, and no bar on $t$ is possible since
$\nu_t=\lambda_t$. Two common corners $(t,j)$ and $(s,k)$ with
$j < k$ would have $s < t$. The entry $s$ below the top in column $j$
would be barred, impossible since $\nu_s=\lambda_s=k$.
There is consequently one common corner and just one unbarred
cell. This proves the lemma. ∎

The last argument has a consequence for arbitrary multiplicity.
If $d=1$ and $b=(i,j)$ is a common removable box, every tableau
has its sole unbarred entry at the top of column $j$. Its factor
is $z_{i-j}-z_{i-j+1}$. Thus the double Schur coefficient is this
difference times $C(T)$, including when there are no tableaux.
The scalar can be identified directly in the tableau rule.

**Schur deletion.** Write $\eta,\beta,\gamma$ for the three shapes after
deleting $b$. The full column $j$ of the tableau has entries
$i,i-1,\ldots,1$. Replace it by $i-1,\ldots,1$ and change the fixed
length of row $i$ in every intermediate partition from $j$ to $j-1$.
All increments in rows other than $i$ are unchanged. Row $i$ never
increases. Its neighbors satisfy the partition inequalities by the
initial and final lengths. The columns to the left have height at
least $i$, and the output columns to the right have height at most
$i-1$. Strict column decrease and boundedness therefore give the two
row inequalities next to the replacement column in either direction.
The inverse operation restores that column and the fixed length.
This includes $i=1$, where the new column is empty.

The reduced tableaux have no unbarred entries, so their count is the
ordinary Schur coefficient by Molev, [Corollary 2.9, p. 13](https://arxiv.org/pdf/0704.0065v3#page=13).
In particular, for any multiplicity at defect one with a common corner,

```math
C(T)=[s_\gamma]\,s_\eta s_\beta.
```

[ShiftedTableau](../../StanleyConj/ShiftedTableau.lean) proves the bar moves.
[ShiftedMolevProof](../../StanleyConj/ShiftedMolevProof.lean) and
[ShiftedMolevRule](../../StanleyConj/ShiftedMolevRule.lean) prove the two
consequences of Molev's rule used here, the symmetry in the two inputs and
the value in top degree. The
[outline of this proof](bar_monomials_and_molev.md#2-molevs-rule) is in a
separate note. [ShiftedMolev](../../StanleyConj/ShiftedMolev.lean) proves finiteness,
positivity of each specialized factor and uniqueness of the corner.
[ShiftedSchurCut](../../StanleyConj/ShiftedSchurCut.lean) proves the bijection
and the equivalence in §1. Lean uses zero-based labels and coordinates.
Subtracting one from both coordinates leaves the difference index unchanged.

## 3. Deleting a common removable box

**Deletion identity.** Suppose $d=1$ and $b=(i,j)$ is removable from $\mu,\nu,\lambda$.
Set $\eta:=\mu-b$, $\beta:=\nu-b$, $\gamma:=\lambda-b$.
For a shape $\sigma$ with or without $b$ let $A(\sigma)$ multiply the
upper hooks in row $i$ and the lower hooks in column $j$, always omitting
$b$. Define $B(\sigma)$ by exchanging upper and lower. We claim

```math
G^\#(T)=\alpha\,\frac{A(\mu)A(\nu)B(\lambda)}{A(\eta)A(\beta)B(\gamma)}\,g_{\eta\beta;\gamma}. \qquad\text{(1)}
```

The identity has no multiplicity hypothesis. If $\nu$ is not
contained in $\lambda$, then $\beta$ is not contained in $\gamma$
either. Both sides vanish by interpolation and passage to top degree
as below. We can therefore suppose $\nu\subseteq\lambda$.

**A finite difference.** Work over $ℚ(\alpha)$ with at least
$|\mu|+|\nu|$ variables, padding every partition with zeros.
The shifted power sums

$$ p_k^*(\rho):=\sum_{a\ge1}\big((\rho_a-a/\alpha)^k-(-a/\alpha)^k\big) $$

have degree $k$ and leading term the ordinary power sum $p_k$.
Indeed the variables of shifted symmetry are $\rho_a-a/\alpha$.
In $N$ variables the first $N$ such generators freely generate the
shifted symmetric polynomials by the ordinary power sum theorem.
Subtract from each generator the constant

$$ u_k:=(j-i/\alpha)^k-(j-1-i/\alpha)^k. $$

Let $\Delta_b F$ be $F$ minus the result of making all these substitutions
in $F$. At any shape $\rho$ with removable box $b$, its value is
$F(\rho)-F(\rho-b)$. It lowers degree by at least one. On degree $m$,
its degree $m-1$ part is the derivative of the top part with respect to
$p_1$, since $u_1=1$ and the other substitutions lower degree by at least two.

For any $\theta$ of size at most $|\mu|$ containing $b$, the coefficient
of $`J^\#_\lambda`$ in
$`J^\#_\theta J^\#_\nu`$ is unchanged if the first factor is replaced by
$`\Delta_b J^\#_\theta`$. Indeed one can extract the coefficient by
triangular evaluation on the subdiagrams of $\lambda$. Outside the
interval from $\nu$ to $\lambda$ the second factor vanishes. Within it,
$b$ is removable and $`J^\#_\theta(\rho-b)=0`$ by extra vanishing.
This also treats an empty interval.

[ShiftedOneBox](../../StanleyConj/ShiftedOneBox.lean) proves extra vanishing
using the one-box Pieri identity and the action of multiplication by
the first power sum on shifted values. [ShiftedDifference](../../StanleyConj/ShiftedDifference.lean)
proves the degree calculation. In Lean the variables are translated by
$N/\alpha$ to match the interpolation nodes. [ShiftedJackTop](../../StanleyConj/ShiftedJackTop.lean)
uses Lassalle, [*A positivity conjecture for Jack polynomials*, v2,
§3, Theorem and Proposition 2, pp. 7–8](https://arxiv.org/pdf/math/0703487v2#page=7),
to identify the projected leading term. The paper derives the theorem from
identities for generalized binomial coefficients.
[ShiftedJackLassalleProof](../../StanleyConj/ShiftedJackLassalleProof.lean)
proves it from the integral shifted Macdonald functions
$`J^\#_\mu(q,t)`$ by setting $q=1+\alpha\varepsilon$ and
$t=1+\varepsilon$ and letting $\varepsilon\to 0$. The product with the
function of the one-box partition gives the limits of the values, by
induction on the number of boxes. The polynomials are determined by these
values through a linear system whose determinant stays nonzero in the
limit after scaling. Hence their coefficients have limits too, and the top
part is found from Knop's theorem for the Macdonald case. [ShiftedCutProjection](../../StanleyConj/ShiftedCutProjection.lean)
applies this to the product after the difference.

For $\theta=\mu$ the new product has degree at most $n$. Taking its top
part gives

```math
G^\#(T)=\langle (\partial_{p_1}J_\mu)J_\nu,J_\lambda\rangle_\alpha.
```

By adjunction $p_1^\perp=\alpha\partial_{p_1}$ and the ordinary one-box
Pieri rule, only deletions of a corner occur in the derivative. Each
deletion other than $b$ leaves a shape $\theta$ containing $b$.
For that shape the same finite difference lowers degree below $n$.
Thus its ordinary pairing vanishes. This argument needs no general
claim about the support of Jack products.

Write $`\psi'_{\sigma/\tau}`$ for the monic vertical Pieri coefficient
of Knop–Sahi, [*Difference equations and symmetric polynomials defined by their zeros*,
v1, Theorem 6.3, p. 12](https://arxiv.org/pdf/q-alg/9610017v1#page=12).
It multiplies the ratios of $h^L/h^U$ after and before adding the strip
at the old cells in affected columns but unaffected rows.
More explicitly, adjunction gives the derivative coefficient as
$`\langle J_\mu,p_1 J_\eta\rangle_\alpha/(\alpha j_\eta)`$.
Pieri gives $`[J_\mu]\,p_1 J_\eta=H_\eta\psi'_{\mu/\eta}/H_\mu`$.
Using $`j_\mu=H_\mu H'_\mu`$ we obtain

$$ [J_\eta]\partial_{p_1}J_\mu=\frac{H'_\mu}{\alpha H'_\eta}\psi'_{\mu/\eta}=\frac{A(\mu)}{A(\eta)}. $$

The factors in column $j$ change from upper to lower and the new upper
hook $\alpha$ cancels. Consequently

```math
G^\#(T)=\frac{A(\mu)}{A(\eta)}\,g_{\eta\nu;\lambda}.
```

**Changing the other two shapes.** Expand $J_\eta$ in products of
elementary symmetric functions and apply vertical Pieri successively.
Adding $b$ to every shape of a chain from $\beta$ to $\gamma$ gives a
bijection with the chains from $\nu$ to $\lambda$ with the same strip
sizes. Row $i$ and column $j$ are unchanged along both chains. The box
$b$ is addable throughout the first chain and removable throughout
the second.

Only hooks in row $i$ affect the ratio of the two Pieri products.
Column $j$ is absent from every strip. The ratios in row $i$ telescope,
since a cell there changes only in a step affecting its column.
Write $R(\sigma)$ for the product of $h^L/h^U$ in that row excluding
$b$. The ratio of products, with the larger shapes in the numerator, is
$R(\lambda)R(\beta)/(R(\nu)R(\gamma))$. This ratio holds termwise,
including after summing over all elementary products. The integral
pairing equals $`H_\nu H'_\lambda`$ times the coefficient of $`P_\lambda`$
in $`J_\eta P_\nu`$. Hence

```math
g_{\eta\nu;\lambda}=\frac{H_\nu H'_\lambda}{H_\beta H'_\gamma}\frac{R(\lambda)R(\beta)}{R(\nu)R(\gamma)}\,g_{\eta\beta;\gamma}=\alpha\,\frac{A(\nu)B(\lambda)}{A(\beta)B(\gamma)}\,g_{\eta\beta;\gamma}.
```

The last equality uses $H_\nu/H_\beta$ times $R(\beta)/R(\nu)$
to change the input row hooks to upper hooks. It uses
$`H'_\lambda/H'_\gamma`$ times $R(\lambda)/R(\gamma)$ to change the
output row hooks to lower hooks. The corner factors excluded from
$R$ are one on the input and $\alpha$ on the output.

[ShiftedDerivative](../../StanleyConj/ShiftedDerivative.lean) gives the
first ratio. [ShiftedCutPieri](../../StanleyConj/ShiftedCutPieri.lean)
and [ShiftedCutTransfer](../../StanleyConj/ShiftedCutTransfer.lean) prove the
chain comparison by induction with vertical Pieri. [ShiftedJackCut](../../StanleyConj/ShiftedJackCut.lean)
combines them in `ShiftedJack.pairing_common_corner`, proving (1).

## 4. Making the ordinary diagram compatible with the deletion

**Lemma (simultaneous row and column choices).** Let
$(\eta,\beta;\gamma)$ have ordinary Schur coefficient one and let
$b=(i,j)$ be addable to all three shapes. There is an ordinary diagram
for $g_{\eta\beta;\gamma}$ with the following choices in the pairing.

| Shape | Row $i$ | Column $j$ |
| --- | --- | --- |
| $\eta$ and $\beta$ | Upper | Lower |
| $\gamma$ | Lower | Upper |

In particular its prescribed factors have product $A(\eta)A(\beta)B(\gamma)$.
These are the factors to be cancelled in (1). The assertion specifies
the actual cells simultaneously. Divisibility of the product of hooks
would not on its own imply this assertion.

**Proof.** Row $i$ has length $w:=j-1$ and column $j$ has height
$h:=i-1$ in all three shapes. Their sets of cells are disjoint and may
be empty. The ordinary Littlewood–Richardson rule gives
$\eta,\beta\subseteq\gamma$.

**The ordinary input.** At the monomial triple of the three ideals
the union correspondence is smooth by
[Statement (S)](../../StanleyConj/SmoothHornFinal.lean#L29).
Write $V$ for the tangent space of the ambient product of Hilbert
schemes and $W$ for the tangent space of the correspondence. For each
arm and leg pair $(a,\ell)$ put

$$ u:=(a+1,-\ell),\qquad v:=(-a,\ell+1). $$

We label the equations by the weights of their coordinate functions,
using source exponent minus target exponent. Let $N$ count the cells
of type $(a,\ell)$ across all three shapes. The two weight spaces of
$V$ each have dimension $N$. The ordinary diagram can be chosen with
the following upper and lower counts in this class,

$$ n_{U}=N-\dim W_u,\qquad n_{L}=N-\dim W_v,\qquad n_{U}+n_{L}=N. $$

Indeed the Lagrangian identity gives $\dim W_u+\dim W_v=N$.
The [tangent multiplicity theorem](../../StanleyConj/SmoothOneHook.lean#L812)
and the [lower count formula](../../StanleyConj/HoneycombTangent.lean#L68)
give $n_{L}=\dim W_u$. The [canonical counts theorem](../../StanleyConj/SmoothArmLeg.lean#L268)
allows **any** assignment with those counts. Here and throughout
we count the hooks in the integral pairing. This includes the flip
of the output state in the library's diagram convention. The ordinary
results and their three published inputs are listed in the
[smoothness handoff](../progress/smoothness_clifford.md#remaining-admissions).

**Incidence at first order.** Write $I_\sigma$ for the monomial ideal
with standard monomials indexed by the diagram $\sigma$. In the union
correspondence the output ideal is contained in each input ideal. Let
$m$ be any monomial outside $\gamma$ and let $p$ be standard in both
the output and an input. The first-order coefficients of $p$ in the
reductions of $m$ agree between those charts on $W$. Indeed reduce
first modulo the output ideal and then modulo the input ideal. At the
monomial point the first reduction is zero and the second fixes every
common standard monomial. Differentiating this composite proves the
claim. [ShiftedIncidence](../../StanleyConj/ShiftedIncidence.lean) proves
it even for a source far beyond the boundary of the input.

**Three directions in the ambient space.** Fix $(a,\ell)$. Each
prescribed input row contains at most one cell of this type. The same
holds for the output column. For every such cell in row $r$ and column
$k$, use the [column tangent vector](../../StanleyConj/HoneycombColumn.lean)
of weight $u$ in that factor. Its border coefficient is one from the
monomial just beyond row $r$ to the last cell of column $k$. It vanishes
at sources of column at most $k+a$. This is a chart tangent since the
height loss from column $k$ to column $k+a$ is at most $\ell$.

Suppose a linear combination belongs to $W$. For an input row take
the common exterior source $b$ and the target at the end of the selected
cell’s column in that input. The target also belongs to the output.
At this source the output direction has coefficient zero, since its
column is $j$. Incidence therefore sets each input scalar to zero
separately, even when the inputs coincide. For the output direction
take the source just beyond the row of its selected cell. Its target,
the end of column $j$, belongs to the first input too. With that input
zero, incidence sets the output scalar to zero. Empty selections
contribute no directions.

[ShiftedProbes](../../StanleyConj/ShiftedProbes.lean) and
[ShiftedCapacity](../../StanleyConj/ShiftedCapacity.lean) thus give a
subspace disjoint from $W_u$ of dimension the prescribed upper count.
That count is at most $n_{U}$. Transpose all three diagrams. Swapping
coordinates sends the complementary tangent weight into the transposed
positive-first-coordinate weight. Applying the Lagrangian identity
on the transposed triple bounds its upper demand by $\dim W_u=n_{L}$.
This is exactly the original lower demand.

In each class choose a set of $n_{L}$ boxes containing all prescribed
lower boxes and disjoint from all prescribed upper boxes. This is
possible by the two bounds and disjointness of the affected row and
column. [ShiftedAssignment](../../StanleyConj/ShiftedAssignment.lean)
proves that the resulting assignment realizes the ordinary Jack and
Macdonald products simultaneously. ∎

**Conclusion of the theorem.** For a strictly shifted multiplicity-one
triple, §§2–3 give an ordinary multiplicity-one triple after deleting
$b$. Choose a diagram by the lemma. In (1) cancel its prescribed
factors and replace them by the same choices on the enlarged shapes.
Every other old cell is off the affected row and column and hence
has unchanged arm and leg. Use a lower hook on each new input corner
and an upper hook on the new output corner. These three factors
are $1,1,\alpha$, accounting for the prefactor in (1). The ordinary
diagram had $n-1$ hooks of each kind. The enlarged diagram therefore
has exactly $n$ upper and $n+1=|\mu|+|\nu|$ lower hooks, including
when the reduced triple consists of three empty shapes. ∎

## 5. Independent finite check

Run `python3 -B checks/shifted_schur.py --max-output 10` at the repository
root. [The script](../../checks/shifted_schur.py) compares the tableau
formula with triangular evaluation of the determinants in
Okounkov–Olshanski, [*Shifted Schur functions*, v1, (0.3), p. 3](https://arxiv.org/pdf/q-alg/9605042v1#page=3).
It also computes the ranks of the incidence equations directly from
monomial ideal generators and their relations.

The run on 12 December 2026 covered all ordered pairs of subdiagrams
of each output of size at most 10 with nonnegative defect. The two
computations agreed on 50,785 triples and enumerated 488,132 tableaux.
There were 333 positive-defect multiplicity-one triples, including 70
with a nonempty affected row and column after deletion. All 721 common
corner deletions at defect one preserved the coefficient. The 4,848
equations were independent within their respective triples.
