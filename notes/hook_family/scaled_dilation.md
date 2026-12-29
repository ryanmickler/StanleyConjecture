# Scaled dilation and the lowest power of u for hooks

Let one input of a triple be a hook. Its Macdonald coefficient has an
extension to a third variable $u$, which measures ordinary degree in the
equations of a tangent cone. This note computes the exact power of $u$
that divides the extension. It shows that the quotient is a nonnegative
combination of products of exactly $2N$ differences, each equal to $q-1$,
$s-1$ or $u-1$, where $N$ is the size of the output and $t=su$. At $u=1$ this
is the mixed difference expansion of the Macdonald coefficient.

**Status.** Theorems 1, 2 and 3 below are proved in Lean for every hook,
every second input and every output. They use
[six admitted published results](#admitted-inputs), of which three suffice
when the Littlewood–Richardson coefficient is greater than one. The two
[extensions](#two-extensions-without-a-lean-proof) near the end have
written proofs only. All statements concern the total coefficient. They
leave the positivity of its individual Schubert contributions open.

## The results

Fix a triple $T=(\mu,\nu;\lambda)$ with the hook $\nu=(1+r,1^l)$. Put
$N:=|\lambda|$ and let $c$ be the Littlewood–Richardson coefficient of $T$.
Suppose $c>0$. Then $\lambda/\mu$ is a union of ribbons
([support criterion](refined_equivariant.md#the-three-multiplicities)).
Let $h,v$ be the numbers of horizontal and vertical edges between adjacent
cells of $\lambda/\mu$, and put

$$ a:=r-h,\qquad b:=l-v,\qquad p:=a+b+1. $$

The numbers $a,b$ are nonnegative, $p$ is the number of ribbons, and
$c=\binom{a+b}{b}$. In particular $c=1$ exactly when $a=0$ or $b=0$.

The *saturated coefficient* $`G^{\mathrm{sat}}_{T}(q,t,u)`$ is defined in
[(2)](#the-saturated-coefficient) below. Take $q,s,u$ independent, set
$t:=su$, and write

$$ F_{T}(q,s,u):=G^{\mathrm{sat}}_{T}(q,su,u). $$

At $u=1$ this is the Macdonald coefficient, $F_{T}(q,s,1)=G_{T}(q,s)$.
For $c=0$ we take $F_{T}=0$.

**Theorem 1 (exact power and expansion).** Let $c>0$. The largest power
of $u$ dividing $F_{T}$ has exponent

```math
m_{T}:=\begin{cases}
N+(a+1)b & c>1,
\\ N & c=1 .
\end{cases}
```

After removing it, the coefficient has an expansion

```math
u^{-m_{T}}F_{T}(q,s,u)
  =\sum_{i+j+k=2N}(q-1)^i(s-1)^j(u-1)^k H_{i,j,k}(q,s,u),
\qquad H_{i,j,k}\in ℕ[q,s,u].
\qquad\text{(1)}
```

Moreover $F_{T}(0,0,u)=c u^{m_{T}}$.

At $u=1$ only the terms with $k=0$ remain, and (1) becomes the expansion
of $G_{T}(q,s)$ in products of $2N$ differences $q-1$ and $s-1$. The two
cases of $m_{T}$ agree when $b=0$. They differ when $a=0$ and $b>0$,
because the definition uses a different presentation at $c=1$.

**Theorem 2 (independent ratios).** For $c>1$ the lengths of the ribbons
and the gaps between them can be replaced by $2p-1$ independent variables
$\zeta$. The coefficient is then a common Laurent monomial in $u,\zeta$,
given explicitly in (10), times a polynomial with a mixed difference
expansion of order $2N$ in all the variables $q,s,u,\zeta$. The value of
the polynomial at $q=s=0$ is $c$, independently of $u$ and $\zeta$. The
formula is (11).

**Theorem 3 (order in the physical differences).** Keep the ratios
$\zeta$ independent. The polynomial of Theorem 2 lies in the power
$2N-(p^2+1)$ of the ideal $(q-1,s-1,u-1)$ and in no higher power. For
$c=1$ the corresponding power is $2N$. This is (12).

For $c>1$ Theorems 2 and 3 together say where the $2N$ differences come
from. Each summand of (11) has $2N-(p^2+1)$ factors that involve only
$q,s,u$. The other $p^2+1$ factors contain a ratio. They vanish at
$q=s=u=1$ only after setting $\zeta=1$.

### Two examples

**One box.** For $T=(\varnothing,(1);(1))$ we have $N=c=1$, $p=1$ and
$m_{T}=1$. The Macdonald coefficient is $(1-q)(1-t)$, and

$$ F_{T}=u(uq-1)(s-1),\qquad uq-1=u(q-1)+(u-1). $$

The factor $uq-1$ vanishes at $q=u=1$ but not at $q=1$ alone. This is why
the difference $u-1$ is needed in (1). In $q-1$ and $s-1$ alone the order
of $u^{-1}F_{T}$ is one.

**The staircase of size six.** Let $T=((2,1),(2,1);(3,2,1))$. The skew
shape consists of three separated boxes. Hence $N=6$, $h=v=0$, $a=b=1$,
$p=3$ and $c=2$. Theorem 1 gives

$$ m_{T}=6+2\cdot1=8,\qquad F_{T}(0,0,u)=2u^8. $$

There are 42 summands in (11). Each has $2N=12$ differences, of which two
come from the linear equations and $p^2+1=10$ from the matrices. The
order in Theorem 3 is therefore 2. Exactly two of the 42 summands are
nonzero at $q=s=0$. An [independent computation](#exact-checks) confirms
the value at $u=1$, the exponent 8, the value at $q=s=0$ and the
nonnegativity of (1) for this triple.

## The saturated coefficient

For a diagram $\rho$ let $n(\rho)$ be the sum of the leg lengths of its
cells and $\rho'$ its transpose.

**Higher multiplicity.** Let $c>1$, so $a,b>0$. Consider pairs of square
matrices of size $p$ and the variety

```math
Z_{a,b}=\{(A,B):AB=BA=0,\ \mathrm{rank}\,A\le a,\ \mathrm{rank}\,B\le b\}.
```

The torus acts on the matrix entries and on a finite set $E$ of linear
equations through characters $\chi_e$. Each $\chi_e$ is $u$ times a
Laurent monomial in $q,t$, so $u$ gives every matrix entry and every
linear equation degree one. Let $K(Z_{a,b})$ be the K-polynomial, that is,
the numerator of the multigraded Hilbert series of $Z_{a,b}$. Define

```math
G^{\mathrm{sat}}_{T}
 :=(-1)^N q^{C_{T}}t^{D_{T}}\prod_{e\in E}(1-\chi_e)\, K(Z_{a,b}),
\quad C_{T}:=n(\mu')+n(\nu'),\quad D_{T}:=N+n(\lambda).
\qquad\text{(2)}
```

**Multiplicity one.** Let $c=1$. The union tangent cone of $T$ is then a
linear space cut out by $2N$ equations. Use (2) with these $2N$ equations
for $E$ and with 1 in place of $K(Z_{a,b})$.

**Where the matrices come from.** For $c>1$ the union tangent cone is, up
to free variables and linear equations, the tangent cone of the
[hook germ](refined_equivariant.md#from-the-tangent-cone-to-matrices)
$Y_{a,b}$. The germ consists of two matrices $A,B$ of size $p$ and two
scalar coordinates $U,V$, the pivots. The pivots form a regular sequence,
and setting them to zero gives $Z_{a,b}$. Definition (2) sets the pivots
to zero **before** passing to the tangent cone. Equivalently, in the
deformation of the germ to its tangent cone, take the closure of the
section $U=V=0$ over the nonzero values of the deformation parameter. This
closure is what “saturated” refers to. Restoring the two pivots as free
variables contributes 1 to the K-polynomial. Regularity and Claim K on
the physical plane show that (2) is the Macdonald coefficient at $u=1$.

**Comparison with ordinary dilation.** If all entries of $A$ and $B$ have
degree one, the equations of the germ force the pivots to have degrees
$1+a-b$ and $1+b-a$
([entryDegree_wY](../../StanleyConj/HookRibbonNodalCircular.lean)). For
$a=b$ these are both one, and (2) is the character of the original
tangent cone under ordinary dilation. For unequal positive ranks (2) is a
different extension of the Macdonald coefficient. The two agree at $u=1$
and need not agree for independent $u$.

**Sources.** Definition (2) is (5) of *Positivity with dilation for hook
coefficients*, §4 (unpublished, `hook_dilation_bdd.md` at `96cd4bf`). For the
saturation and the uncut cone at $c=1$ see *The correction module on the
tangent cone for every hook*, §§6–7 (unpublished, `hook_pivots.md` at
`96cd4bf`). The substitution
$t=su$ gives the matrix parameters $Q:=uq$ and $S:=s$. In the
[weighted chamber](refined_equivariant.md#which-characters-are-allowed)
of the parent note the same letters refer to a different substitution.

## Outline of the proof

1. **Intervals.** The K-polynomial of $Z_{a,b}$ is a sum over the facets
   $F$ of a simplicial complex. Each facet contributes a monomial times
   $p^2+1$ differences. Together with the linear equations this gives
   $2N$ differences per facet.
2. **Signs.** After the substitution $t=su$ every difference can be
   oriented so that it has the form $v-1$ with $v$ an ordinary monomial.
   The Macdonald coefficient is a polynomial with value $c$ at the
   origin. This forces all the monomials in front to be ordinary and the
   common sign to be positive.
3. **The common minimum.** It remains to find the largest power of $u$
   dividing all summands. One diagram does not determine it. Varying the
   ribbon lengths and gaps with $a,b$ fixed shows that $c$ facets attain
   the minimum of every exponent at once.
4. **The staircase.** One diagram with the given ranks has no gaps and
   no long ribbons. Its exponents can be computed directly, and by step 3
   they give the minimum for all diagrams of these ranks.

The argument does not use a formula for the matrix factor as a rational
function.

## Why the scaled differences are positive

**The two kinds of characters.** By the
[ordering of the endpoints](refined_equivariant.md#ordering-the-endpoints)
and [normalSign_hook](../../StanleyConj/HookRibbonBalance.lean), every
matrix entry and every linear equation has one of two types of character.
Here $i,j$ are nonnegative integers depending on the coordinate $e$. The
last column defines an *oriented character* $v_e$.

```math
\begin{array}{c|c|c}
 & \chi_e & v_e\text{ at }t=su\\ \hline
\text{upper} & u q^{i+1}t^j & \chi_e=q^{i+1}s^j u^{j+1}
\\ \text{lower} & u q^{-i}t^{-j-1} & \chi_e^{-1}=q^i s^{j+1}u^j .
\end{array}
```

A lower character contains at least one inverse power of $t$, which
contributes at least one inverse power of $u$ when $t=su$. This cancels
the dilation weight $u$. So every $v_e$ is an ordinary monomial, and at
$u=1$ it still involves $q$ or $s$.

**The contribution of a facet.** Consider the squarefree initial ideal of
$Z_{a,b}$ and its [interval partition](refined_equivariant.md#how-an-interval-gives-one-positive-summand).
A *site* is a matrix entry or a linear equation. The linear equations
belong to no face. The interval $[D(F),F]$ of a facet $F$ contributes

$$ \prod_{e\in D(F)}\chi_e\prod_{e\notin F}(1-\chi_e). $$

Outside $F$ there are $p^2+1$ matrix sites and $2N-p^2-1$ linear
equations, so $2N$ sites in total. The number $L$ of lower sites among
them is the same for every $F$. Indeed let $n_-$ be the number of lower
linear equations and $H:=\binom{p+1}2$. Among the $p^2$ lower matrix
sites every facet contains $\binom p2+b$, which gives $L=n_-+H-b$. At
$c=1$ use a single empty interval whose $2N$ sites are the linear
equations, and let $L$ be the number of lower ones.

**Collecting the monomials.** Let $O_-(F)$ be the set of lower sites
outside $F$. Keeping $q,t,u$ independent, define integers $A_{F},B_{F}$ by

```math
q^{A_{F}}t^{B_{F}}u^{|D(F)|+L}
 :=q^{C_{T}}t^{D_{T}}
     \prod_{e\in D(F)}\chi_e\prod_{e\in O_-(F)}\chi_e .
```

For an upper site $1-\chi_e=-(v_e-1)$, and for a lower one
$1-\chi_e=\chi_e(v_e-1)$. After setting $t=su$ and including the monomial
of (2), the contribution of $F$ is

```math
\varepsilon q^{A_{F}}s^{B_{F}}u^{B_{F}+|D(F)|+L}
  \prod_{e\notin F}(v_e-1),
\qquad \varepsilon:=(-1)^{N+L}.
\qquad\text{(3)}
```

**The exponents are nonnegative.** Set $u=1$. Suppose the smallest
$A_{F}$ were negative. Take the coefficient of that power of $q$ and put
$s=1/2$. Only the facets attaining the minimum contribute, and at $q=0$
each of their $2N$ factors is strictly negative. The coefficient would be
nonzero with sign $\varepsilon$, contradicting the
[polynomiality of the Macdonald coefficient](../../StanleyConj/MacPairPolynomial.lean).
So $A_{F}\ge0$ for all $F$. Exchanging $q$ and $s$ gives $B_{F}\ge0$.

**The sign is positive.** The
[value of the Macdonald coefficient at the origin](../../StanleyConj/MacAtZero.lean)
is $c$. Evaluating (3) there gives

```math
0 < c=G_{T}(0,0)=\varepsilon\,\#\{F:A_{F}=B_{F}=0\}.
\qquad\text{(4)}
```

Hence $\varepsilon=1$. All exponents in (3) are now nonnegative,
including that of $u$. Finally, for a monomial $v=xy$ use

$$ xy-1=x(y-1)+(x-1) $$

repeatedly. This writes each $v_e-1$ as a combination of $q-1$, $s-1$ and
$u-1$ with coefficients in $ℕ[q,s,u]$. It proves an expansion of total
difference degree $2N$ for $F_{T}$ itself, before dividing by a power of
$u$.

This part of the argument applies to any triple of positive multiplicity
whose cone has a presentation with intervals and characters of this form,
even if the numbers of lower sites outside the facets differ by even
integers. Whether every triple has such a presentation is open.

## Counting the lower directions

The exponent of $u$ in (3) involves $L$. We show $L=N$. Let $n_-$ count
the lower linear equations outside the matrix germ, also when $a$ or $b$
is zero. Let $M$ be the number of boxes of $\mu$ whose row and column
both meet $\lambda/\mu$.

By [hookNormalWts](../../StanleyConj/HookRibbonBalance.lean) the hook
contributes $l$ lower equations, and each of the $|\mu|-M$ other boxes of
$\mu$ contributes one. The remaining lower equations correspond to pairs
of skew boxes in [NormalPair](../../StanleyConj/HookRibbonNormal.lean).
Order the skew boxes by increasing content (column minus row), from upper
left to lower right. Each ribbon is then a path of right and down steps.
For $x$ before $y$ the lower pairs are of two kinds, where all neighbours
are taken in the skew shape.

1. The box $x$ has no lower neighbour and $y$ has one.
2. The box $x$ has a right neighbour and $y$ is the last box of a ribbon.

**The number of these pairs is $`M+h-\binom p2`$.** Represent a column
meeting $\lambda/\mu$ by its bottom skew box $x$ and a row by its leftmost
skew box $z$. The column and the row meet in a box of $\mu$ exactly when
$x$ precedes $z$. So there are $M$ such pairs $(x,z)$. For a pair of the
first kind let $z$ be the box directly below $y$. This is a bijection
onto the pairs $(x,z)$ in which $z$ does not start a ribbon. The pairs
$(x,z)$ in which $z$ starts a ribbon after $x$ must be subtracted.

* Suppose $x$ has a right neighbour. Each later ribbon has one first box,
  to be subtracted, and one last box, counted in the second kind. These
  cancel. The last box of the ribbon of $x$ itself remains. The net
  contribution is one for each of the $h$ boxes $x$ of this type.
* Suppose $x$ is the last box of its ribbon. It gives no pair of the
  second kind. One is subtracted for each later ribbon, which is
  $\binom p2$ in total.

Using $N=|\mu|+p+h+v$ and $l=b+v$ we obtain

$$ n_-=l+(|\mu|-M)+M+h-\binom p2=N-H+b. $$

For $c>1$ this gives $L=n_-+H-b=N$.

**Multiplicity one.** The matrix germ now contributes linear equations.
If $a=0$, it is a graph with free coordinates $B,U$, where
$V=(-1)^p\det B$ and $`A=(-1)^p U\,\mathrm{adj}(B)`$. For $p>1$ the lower
equations are those of the $\binom p2$ lower entries of $A$ and that of the
pivot $V$. If $b=0$, the free coordinates are $A,V$, and the equations of
$B,U$ have $H$ lower characters, all from $B$. The
[characters of the pivots](../../StanleyConj/HookRibbonBalance.lean) have
opposite orientations. At $p=1$ the linear equations give the same counts.
In each case the germ contributes $H-b$ lower equations. So $L=N$ again.
There is a single interval, and (3) and (4) give Theorem 1 with $m_{T}=N$.

## A common minimum for every choice of spans and gaps

From here on $a,b>0$. Fix one interval partition for these ranks. It
depends only on $a,b$ and can be used for every diagram with these
ranks.

**Coordinates.** Index the ribbons from right to left, starting at zero.
The [universal nodes](../../StanleyConj/HookRibbonUniversal.lean) $X_i,Y_i$
satisfy

```math
X_i/Y_i=Q L_i,\qquad Y_i/X_{i+1}=S W_i,\qquad
\chi_{A_{ij}}=X_j/Y_i,\qquad
\chi_{B_{ji}}=(Q/S)/\chi_{A_{ij}}.
```

The *span* variable $L_i$ records the length of ribbon $i$, and the *gap*
variable $W_i$ records the space between ribbons $i$ and $i+1$. Write $z$
for the list of all $2p-1$ of them. Multiplying consecutive ratios shows
that every oriented matrix character is an ordinary monomial involving
$Q$ or $S$. For $i\ge j$ the character of $A_{ij}$ has one more $Q$ than
$S$. For $i < j$ its inverse has one more $S$ than $Q$. For $B_{ji}$ the
roles of $Q$ and $S$ are exchanged.

**The matrix part of the exponents.** For each facet put

```math
Q^{R_{F}}S^{T_{F}} z^{d_{F}}
 :=\prod_{e\in D(F)}\chi_e
   \prod_{\substack{e\in O_-(F)\\e\text{ a matrix site}}}\chi_e.
\qquad\text{(5)}
```

The integers $R_{F},T_{F}$ and the vector $d_{F}$ depend on $F$ and not on
the diagram. They may be negative. Replacing $(Q,S)$ by $(uq,t/u)$ with
$z$ fixed multiplies every matrix character by $u$. Comparing powers of
$u$ gives

$$ R_{F}-T_{F}=|D(F)|+H-b. \qquad\text{(6)} $$

**All profiles occur.** At $u=1$ write $z_j=q^{x_j}t^{y_j}$. For a span,
$x_j$ and $y_j$ are the width and the height of the ribbon, each minus
one. For a gap they count the empty columns and the empty rows between
two ribbons. *Every* pair of nonnegative integer vectors $x,y$ occurs for
some triple with the given $a,b$. To construct it, draw the ribbons in
order of increasing content as paths with the prescribed numbers of right
and down steps. Between two ribbons move right and down by one plus the
prescribed gap counts, and translate the result into the first quadrant.
Number the columns from zero. In an occupied row the right endpoint plus
one is the length of the row in $\lambda$, and the left endpoint is its
length in $\mu$. Fill each
empty row between two ribbons with equal rows of $\mu$ and $\lambda$, of
length between the left endpoint of the ribbon below and the right
endpoint plus one of the ribbon above. Take the hook with $r=a+h$ and
$l=b+v$. The support criterion holds.

**Every pair of minima meets in $c$ facets.** The linear equations and
the monomial of (2) add the same amount to the exponents of all facets.
So the facets that minimize $A_{F}$ and $B_{F}$ are respectively

```math
I(x):=\mathop{\mathrm{arg\,min}}_{F}(R_{F}+x\cdot d_{F}),\qquad
J(y):=\mathop{\mathrm{arg\,min}}_{F}(T_{F}+y\cdot d_{F}).
```

By (4), applied to the triple with profile $x,y$, both minima of
$A_{F}$ and $B_{F}$ are zero and

$$ |I(x)\cap J(y)|=c\qquad\text{for every }x,y. \qquad\text{(7)} $$

**One facet minimizes everything.** Choose a nonnegative integer vector
$w$ such that at $x=w$ and at $y=w$ facets with distinct vectors $d_{F}$
never tie. This excludes finitely many affine hyperplanes. Choose
$F_{\star}\in I(w)\cap J(w)$ and write $R_{\star},T_{\star},d_{\star}$ for
its data.

* Every $F$ in $J(w)$ has $d_{F}=d_{\star}$. Since $F_{\star}$ lies in
  $I(w)$, it also has $R_{F}\ge R_{\star}$.
* For any $x$, the set $I(x)$ contains some $F\in J(w)$ by (7). The value
  at $F_{\star}$ of the function defining $I(x)$ is at most its value at
  $F$. Hence $F_{\star}\in I(x)$ for every $x$.
* Exchanging the two roles gives $F_{\star}\in J(y)$ for every $y$.

Taking the zero vector and then large multiples of each coordinate
vector, we obtain for every facet $F$

$$ R_{F}\ge R_{\star},\qquad T_{F}\ge T_{\star},\qquad d_{F}\ge d_{\star}\quad\text{coordinatewise}. $$

By (7) the set $I(w)\cap J(w)$ has $c$ members, and all of them have the
data $R_{\star},T_{\star},d_{\star}$. They belong to every intersection in
(7). By cardinality they are exactly the facets that contribute at the
origin, for **every** diagram with these ranks.

## Evaluating the minimum on the staircase

Write $\delta_p:=(p,p-1,\ldots,1)$ and consider the triple

$$ (\delta_{p-1},(a+1,1^b);\delta_p). $$

Its skew shape consists of $p$ single boxes on consecutive diagonals, so
all spans and gaps are 1. Every row and column of $\delta_{p-1}$ meets the
skew shape, and there are no pairs of skew boxes that contribute
equations. The lower equations at $u=1$ are those of the hook, with
characters $t^{-1},\ldots,t^{-b}$. Since $n(\delta_p)=\binom{p+1}3$, the
condition $A_{F}=B_{F}=0$ of (4) gives

```math
R_{\star}=-\binom p3-\binom{a+1}2,\qquad
T_{\star}=-\binom{p+1}3-H+\binom{b+1}2,\qquad R_{\star}-T_{\star}=H+ab.
```

With (6) we get the size of the lower endpoint for each of the $c$
minimizing facets,

$$ |D(F_{\star})|=(a+1)b. \qquad\text{(8)} $$

For the example with $p=3$ and $a=b=1$ this reads $R_{\star}=-2$,
$T_{\star}=-9$ and $|D(F_{\star})|=2$.

Return to an arbitrary triple with the same ranks. Write
$\Delta R_{F}:=R_{F}-R_{\star}$, and similarly $\Delta T_{F}$ and
$\Delta d_{F}$. All these are nonnegative. At $u=1$

$$ A_{F}=\Delta R_{F}+x\cdot\Delta d_{F},\qquad B_{F}=\Delta T_{F}+y\cdot\Delta d_{F}. $$

Subtract (6) for $F_{\star}$ from (6) for $F$ and use (8). The exponent of
$u$ in (3) is

```math
B_{F}+|D(F)|+N
 =N+(a+1)b+\Delta R_{F}+y\cdot\Delta d_{F}\ \ge\ m_{T}.
\qquad\text{(9)}
```

A facet can have $|D(F)|$ smaller than $(a+1)b$. By (9) the additional
power $u^{B_{F}}$ produced by $t=su$ makes up for the difference.

*Proof of Theorem 1 for c > 1.* Divide (3) by $u^{m_{T}}$. By (9) the
exponents remain nonnegative. Expanding the $2N$ factors $v_e-1$ as
before gives (1). At $q=s=0$ exactly the $c$ minimizing facets contribute,
each with value 1 after division. This gives $F_{T}(0,0,u)=c u^{m_{T}}$
and shows that no higher power of $u$ divides $F_{T}$. ∎

## The equivariant coefficient

The spans and gaps entered only through the matrix factor. We can
therefore vary them independently of the diagram. Let $\zeta_j$ be the
ratio of a span or gap variable to its physical value,

$$ z_j=q^{x_j}t^{y_j}\zeta_j . $$

The characters of the linear equations keep their physical values. The
physical coefficient is the case $\zeta=1$. The exponents of the common
monomial are the entries of $d_{\star}$,

```math
(d_{\star})_{L_i}=-(a+1)-i(p-1-i)\quad(0\le i < p),\qquad
(d_{\star})_{W_{k-1}}=-k(p-k)\quad(1\le k < p).
\qquad\text{(10)}
```

**Proof of (10).** Start from the staircase and change one horizontal
exponent $x_j$ from 0 to 1. By (4) the smallest $A_{F}$ is zero before and
after. So the entry $(d_{\star})_j$ is minus the change of the exponent of
$q$ outside the matrix factor. Number the rows upwards from zero.

* *A gap.* Insert an empty column to the left of the rightmost $k$ ribbons. The
  bottom $k$ rows of $\mu$ grow by one. Since $n(\mu')$ is the sum of
  $\binom{\mu_j}2$ over the rows, $C_{T}$ increases by $kp-k(k+1)/2$. The
  $k$ boxes of $\mu$ in the new column have arms $0,\ldots,k-1$, and their
  [lower characters](../../StanleyConj/GenMixedTanChar.lean) contribute
  $-k(k-1)/2$. No pairs of skew boxes contribute. The total change is
  $k(p-k)$.
* *A span.* Widen ribbon $i$ by one cell. The rows of $\mu$ below row $i$
  grow by one, and the arm of the hook grows from $a$ to $a+1$. So $C_{T}$
  increases by $ip-i(i+1)/2+a+1$. All rows and columns of $\mu$ still meet
  the skew shape. The new lower pairs start at the left cell of the
  widened ribbon and end at the last cell of a ribbon $j$ with
  $0\le j\le i$. Their exponents of $q$ are $j-i$, with sum $-i(i+1)/2$.
  The total change is $a+1+i(p-1-i)$. ∎

Put $P_{F}:=\Delta R_{F}+y\cdot\Delta d_{F}$, and include the ratios $\zeta$
in the oriented characters $v_e$ of the matrix sites. Equations (3), (5)
and (9) give the **interval formula**

```math
u^{-m_{T}}\zeta^{-d_{\star}}G^{\mathrm{sat}}_{T}(q,su,u,\zeta)
 =\sum_{F} q^{A_{F}}s^{B_{F}}u^{P_{F}}\zeta^{\Delta d_{F}}
          \prod_{e\notin F}(v_e-1).
\qquad\text{(11)}
```

Each monomial on the right has nonnegative exponents, and each $v_e$ is an
ordinary monomial involving $q$ or $s$. Expanding the factors gives a
mixed difference expansion of order $2N$ in $q,s,u,\zeta$ with coefficients
in $ℕ[q,s,u,\zeta]$. At $q=s=0$ the right side equals $c$. This proves
Theorem 2. The monomial $\zeta^{-d_{\star}}$ is 1 on the physical graph
$\zeta=1$.

## Order with independent ratios

Write $\widehat G$ for the polynomial (11). Let $J:=(q-1,s-1,u-1)$ in the
polynomial ring over $ℚ$ in all the variables $q,s,u,\zeta$. The *order*
of a nonzero polynomial at $J$ is the largest $d$ for which it lies in
$J^d$. For every triple with a hook input and $c>0$,

```math
\mathrm{ord}_{J}\widehat G=
\begin{cases}
  2N & c=1,
\\ 2N-(p^2+1) & c>1 .
\end{cases}
\qquad\text{(12)}
```

**Lower bound.** The factors $v_e-1$ of the linear equations lie in $J$
and are common to all summands of (11). There are $2N$ of them at $c=1$
and $2N-(p^2+1)$ at $c>1$, since each facet omits exactly $p^2+1$ matrix
sites.

**Upper bound.** Restrict to the line $q=s=u=1+\epsilon$ with every ratio
equal to a fixed rational number greater than one. The factor of a linear
equation becomes $`(1+\epsilon)^d-1`$ with $d>0$, which has leading term
$d\epsilon$. The two endpoints of a matrix site are distinct nodes, so
its oriented character contains at least one ratio. Hence $v_e-1$ is
strictly positive at $\epsilon=0$, and so are the monomials in (11). After
removing the linear factors, the sum therefore has a nonzero constant
term in $\epsilon$. If $\widehat G$ were in the next power of $J$, its
restriction to the line would be divisible by one more power of
$\epsilon$. ∎

In particular, for $c>1$ the polynomial $\widehat G$ has no expansion of
degree $2N$ in the three differences $q-1,s-1,u-1$ alone, even with
signed coefficients in $q,s,u,\zeta$. Equation (11) reaches degree $2N$
by using differences of the ratios. On setting $\zeta=1$ the matrix
factors also vanish at $q=s=u=1$, and Theorem 1 applies. Equation (12)
is a statement with the ratios indeterminate. The order can be larger at
particular values.

## Two extensions without a Lean proof

These have written proofs only. The theorems above do not use them.

**Other scalings.** Let $\alpha\ge0$ and $\gamma\ge1$ be integers. Then
$`G^{\mathrm{sat}}_{T}(q u^\alpha,s u^\gamma,u)`$ has the same lowest power
$`m_{T}`$ of $u$ and an expansion of the form (1). To see this, substitute
$q u^\alpha$ for $q$ and $s u^{\gamma-1}$ for $s$ in (1) and expand the
new differences. The value at $q=s=0$ does not change. This includes the
simultaneous scaling of both plane variables.

**Independent characters of the linear equations.** Multiply each oriented
character $v_e$ of a linear equation by its own variable $\eta_e$. For a
lower equation this multiplies $\chi_e$ by $\eta_e^{-1}$. After multiplying
the left side of (11) by the product of the $\eta_e$ over the lower
equations, the same proof gives a mixed difference expansion that also
uses the differences $\eta_e-1$. It covers $c=1$, where there are no
matrix variables. It does not give positivity in arbitrary characters of
the full symmetry group of the tangent cone.

## Proof status

Import `StanleyConj.HookRibbonScaledOrder` and open `SymFun.HookRibbon.Scaled`.
The theorems hold for all partitions $\mu,\lambda$ and all natural $r,l$,
with second input `hookShape r l`. They take no hypothesis on an interval
partition or a choice of equations.

| Declaration | Statement |
| --- | --- |
| [`coefficient_physical`](../../StanleyConj/HookRibbonScaled.lean) | The saturated coefficient restricts to the Macdonald coefficient at $u=1$, $\zeta=1$. This includes $c=0$. |
| `scaled_expansion` | Equation (1). One polynomial over ℕ records all the $H_{i,j,k}$. |
| `scaled_strong` | The expansion together with the value $c$ at $q=s=0$. |
| `exact_lowest` | For $c>0$ the coefficient is $u^{m_{T}}$ times a polynomial not divisible by $u$. |
| `equivariant_strong` | Theorem 2. |
| [`ratioExponent_span`, `ratioExponent_gap`](../../StanleyConj/HookRibbonScaledRatio.lean) | Equation (10). |
| [`equivariant_order`](../../StanleyConj/HookRibbonScaledOrder.lean) | Equation (12). |
| `not_full_physical_order` | For $c>1$ the polynomial $\widehat G$ does not lie in $J^{2N}$. |

Declarations without a link are in the file of the last link above them.

### Admitted inputs

The theorems in the table use published results that the library states
without a proof. They are listed with their sources in the
[parent note](refined_equivariant.md#lean-statements-and-checks). The
scaled proof adds none.

| Part of the proof | Admitted inputs |
| --- | --- |
| Theorems 1–3 for all hooks | all six below |
| The case $c>1$: `Partition.normalized_formula`, `Diagram.generic_order`, equation (10) | Haiman's flatness and fibre theorems, and the irreducibility of nested pairs of Gangopadhyay, Rasul and Sebastian with our translation to charts |
| The case $c=1$ with a linear presentation supplied: `smooth_strong` | Haiman's two theorems |
| Existence of the linear presentation: `exists_linear` | Haiman's two theorems and the Horn inputs of Fulton, of Belkale and of Knutson, Tao and Woodward |
| The count $L=N$: `Diagram.lower_eq` | none |

### Where each step is in Lean

1. **Geometry.** [Diagram.physical](../../StanleyConj/HookRibbonScaledDiagram.lean)
   identifies the matrix section with the Macdonald coefficient at $u=1$.
   It uses the regular sections, Claim K, the squarefree initial ideal and
   the interval partition of the [hook construction](refined_equivariant.md#lean-statements-and-checks).
   The grading is given by the characters of the matrix entries. The proof
   does not identify it with ordinary dilation of the tangent cone.
2. **Signs and exponents.** [Partition.plane_bounds](../../StanleyConj/HookRibbonScaledIntervals.lean)
   proves (4) for each diagram.
3. **The count.** [Diagram.lower_eq](../../StanleyConj/HookRibbonScaledCount.lean)
   proves $L=N$ in a different way from the count above. It computes the
   difference between the numbers of lower and upper equations. In
   [pair_sum](../../StanleyConj/HookRibbonScaledPairs.lean) the terms with
   two edges cancel, and the pairs contribute $h-v$. The hook and the other
   boxes bring the difference to $b-a$. The total number $2N-p^2-1$ then
   determines the lower count.
4. **The common minimum.** [realize](../../StanleyConj/HookRibbonScaledRealization.lean)
   constructs a diagram for every pair of profiles, and
   [common_minimum](../../StanleyConj/HookRibbonScaledMinimum.lean) finds a
   simultaneous minimizer. [Partition.origin_eq and Partition.origin_least](../../StanleyConj/HookRibbonScaledLeading.lean)
   show that every facet contributing at the origin minimizes all
   exponents.
5. **The staircase.** [Partition.minimum_dilation](../../StanleyConj/HookRibbonScaledLowest.lean)
   computes $R_{\star}-T_{\star}$, and
   [Partition.difference and Partition.restriction_card](../../StanleyConj/HookRibbonScaledRestriction.lean)
   prove (6) and (8).
6. **The ratios.** The common exponents are defined by
   [one-step changes of the staircase](../../StanleyConj/HookRibbonScaledEquivariant.lean).
   [Partition.normalized_formula](../../StanleyConj/HookRibbonScaledExpansion.lean)
   is (11) for every interval partition, written with the factors $1-v_e$.
   There are $2N$ of them, so the product is the same. `strong_of_sum`
   deduces the expansion and the value at $q=s=0$.
7. **Multiplicity one.** [smooth_strong and exists_linear](../../StanleyConj/HookRibbonScaledSmooth.lean)
   apply to every triple with $c=1$, including those without a hook input.
   Here $L=N$ follows from the weight of a Stanley diagram of the
   Lagrangian tangent cone.
8. **The order.** [OrderIdeal](../../StanleyConj/HookRibbonScaledOrderIdeal.lean)
   proves the test on a line and
   [OrderSites](../../StanleyConj/HookRibbonScaledOrderSites.lean) the
   positivity at the matrix sites. `Partition.factored` and
   `Diagram.generic_order` treat $c>1$, and `smooth_generic_order` treats
   $c=1$.

### Exact checks

Run `sage -python -B notes/hook_family/check_scaled_staircase.py` from the
repository root. The [script](check_scaled_staircase.py) treats the example
$((2,1),(2,1);(3,2,1))$ without using the circular complex. It computes a
Gröbner basis of the equations of $Z_{1,1}$ in the degree reverse
lexicographic order and the multigraded K-polynomial of its initial ideal.
It confirms that (2) at $u=1$ is the Macdonald coefficient computed from
symmetric functions, that the lowest power of $u$ is 8 with value $2u^8$
at $q=s=0$, and that $u^{-8}F_{T}$ has nonnegative coefficients and lowest
degree 12 when written in the differences $q-1,s-1,u-1$.
