# From the Macdonald coefficient to the hook window

The [comparison with Jack](examples.md) explains why
the constant term gives Stanley 8.3 and what remains to prove for BDD.
This calculation keeps both Macdonald parameters throughout.

## 1. Scope and notation

**12 December 2026.** This guide adapts Sections 2–4 of the hook
calculation at `95456f6`. The [fan argument](hook_family_nonnegativity.md)
starts with the window obtained here. The equation numbers agree
with the original calculation.

In this guide $k\ge 2$ denotes the **size** of the hook.
We write $\xi=(2,1^{k-2})$, call the other input $\nu$, and assume
$N=|\nu|+k=|\lambda|$. Let $J$ denote the integral Macdonald form.

$$ G_{\xi\nu;\lambda}:=\langle J_\xi J_\nu,J_\lambda\rangle_{q,t}. \qquad\text{(1)} $$

In Lean and the fan argument, the other input is `μ`, the hook
is the second input `hook21 k`, and its size is `k + 2`. Thus each
appearance of $k$ in formulas (2)–(6) below translates to `k + 2`.
The library uses $1-q^a t^b$ for an ordinary hook. Reversing all
hooks changes the window sign by $(-1)^{n^2+1}$ and leaves the
whole Macdonald coefficient unchanged.

[`UnionCorr.Hook21Mac.macPair_hook21_eq_window`](../../StanleyConj/Hook21BddResidue.lean)
proves the factorization on every vertical strip in at least
three columns with no `sorry` dependencies. The proof uses the
combined exterior and observer product in (4). The separate
identification of the reassigned physical boxes in `Zeta.MacLink`
is unnecessary for this argument.

## 2. The two Pieri steps

[`UnionCorr.Hook21.one_lt_lrCoeff_hook21_iff`](../../StanleyConj/Hook21Schur.lean)
shows that multiplicity greater than one occurs exactly on
vertical strips in at least three columns. Outside this range
there are zero or one Schur contributions after subtraction of
the column term. The [geometric argument](../../StanleyConj/BddSmallMultiplicity.lean)
gives either a zero Macdonald coefficient or one Stanley diagram.
Every [normalized hook](../../StanleyConj/BddNonneg.lean) then belongs to
$ℕ[\alpha,\gamma]$. The geometric argument uses the external
inputs listed in the [progress note](../progress/bdd_hook21.md).

Now suppose $\lambda/\nu$ is a vertical strip. Reverse every
physical hook, writing $L=q^a t^{l+1}-1$ and $U=q^{a+1}t^l-1$
at arm $a$ and leg $l$. There are $2N$ signs. With $P$ monic,
vertical Pieri gives

$$ P_\xi=e_1e_{k-1}-\frac{(t^k-1)(q-1)}{(qt^{k-1}-1)(t-1)}e_k. \qquad\text{(2)} $$

Indeed $P_{(1^{k-1})}=e_{k-1}$. Adding one cell yields $\xi$
with weight one or a full column with weight the ratio of $L/U$
at legs $k-1$ and zero, both with arm zero. We use Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995),
[VI (6.23)–(6.24)(iv), pp. 340–341](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=351)
and the integral form and norm in
[VI (8.1)–(8.7), pp. 352–353](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=363).

A row or column is active if it meets the strip. Apply $e_{k-1}$
first. In each of the $n$ active columns the added cells form one
interval of rows. A legal choice of the last cell is exactly the
bottom cell of one of these intervals. At $q=t$ all strip weights
and the correction in (2) equal one, giving multiplicity $n-1$.

Let $D$ denote the product of the old lower hooks of $\nu$ and
the new upper hooks of $\lambda$, switching both types in an active
column on an inactive row. This is the result of multiplying the
endpoint hooks by the single-strip weight. Such a switched cell is
present at both endpoints. Its Pieri ratios telescope in either
two-step chain as well. Let $Z$ be the sum of the weights of the
$n$ chains divided by the single-strip weight.

The lower hooks of $\xi$ have product

$$ (qt^{k-1}-1)(t-1)\prod_{r=1}^{k-2}(t^r-1). $$

Consequently the full Macdonald coefficient equals

$$ D\cdot (q-1)\prod_{r=1}^{k-2}(t^r-1)\left((qt^{k-1}-1)\frac{t-1}{q-1} Z-(t^k-1)\right). \qquad\text{(3)} $$

## 3. The lattice and the physical hooks

Index the added intervals from left to right by $0\le i < n$.
Interval $i$ occupies column $c_i$ and rows $a_i$ through $b_i$
counted from the top. Put $h_i:=b_i-a_i+1$ and

$$ B:=t/q,\qquad x_i:=q^{1-c_i}t^{b_i},\qquad y_i:=q^{-c_i}t^{a_i},\qquad M_{ij}:=x_j/y_i. $$

Only ratios matter. For the polynomial calculation use independent
variables $l_i,w_i$ for the monomials of the height excess and the
gaps. The physical substitutions are

$$ \frac{x_i}{y_i}=q l_i,\qquad l_i=t^{h_i-1},\qquad \frac{y_{i-1}}{x_i}=t w_i,\qquad w_i=q^{c_i-c_{i-1}-1}t^{a_{i-1}-b_i-1}\quad(i>0\text{ for the gaps}). $$

In this section $l_i$ denotes a monomial. Put $e_{ij}:=1$ when
$i\ge j$ and $e_{ij}:=-1$ when $i < j$. The lattice monomial
and its alternative are

$$ A_{ij}:=M_{ij}^{e_{ij}},\qquad A'_{ij}:=(B M_{ij})^{e_{ij}}. $$

These are all ordinary monomials with nonnegative exponents in
$q,t,l_i,w_i$. Indeed $M_{ij}$ for $i\ge j$ is a consecutive
product of ratios above including at least one $q l_s$. For $i < j$
its inverse includes at least one $t w_s$. Set

$$ U^+:=\prod_{i,j}(A_{ij}-1),\qquad d:=B^n\prod_i M_{ii}=t^n\prod_i l_i,\qquad p:=d/B. $$

The pivot monomial for its lower hook is $p$. On the physical
strip we have $d=t^k$ and $p=qt^{k-1}$.

[`macPair_vertical`](../../StanleyConj/Hook21BddPieri.lean) proves (3)
by isolating the switched product and the lower hooks of the hook
input. Its `chainRatio` includes the scalar $(t-1)/(q-1)$.

**Physical product.** The factor $U^+$ divides $D$ as a subproduct.
For $i\ge j$ take the new upper hook at $(a_i,c_j)$, and for
$i < j$ take the old lower hook at $(b_j,c_i)$. The arm and leg
give exactly $A_{ij}-1$ in both cases. The chosen cells are
distinct within each endpoint. None has the switch defining $D$.
We therefore have $n^2$ factors, including all diagonals.

Here the lattice records monomials and their values, separately
from the physical Stanley diagram. For $n\ge3$ the manuscript
represents the first diagonal by the box $b_0$ of the hook
input of leg $h_0-1$. Its upper hook equals the top hook of
the leftmost added interval. The other $h_0-1$ upper hooks in
that interval have legs $0,\ldots,h_0-2$. In the physical diagram
they come from the corresponding upper hooks in the first column
of $\xi$ instead. The lower hooks of legs $0,\ldots,h_0-1$ in the
first column, including the original lower hook of $b_0$, are
replaced by lower hooks of the same legs in $\lambda$. The corner of $\lambda$ then has its observer value.
Equivalently the two lists of values agree by the following
product split.

$$ F^+\cdot 𝒪^+=\frac{D}{U^+}(q-1)\prod_{r=1}^{k-2}(t^r-1),\qquad 𝒪^+=(q-1)(t-1)\prod_{i=1}^{n-3}(t^{h_0+i}-1). \qquad\text{(4)} $$

The observer factor $𝒪^+$ uses the two corner observers
and the first-column boxes of legs $h_0-1+i$ for $1\le i\le n-3$.
These factors occur on the right since $h_0+n-3\le k-2$.
The remaining factors form the exterior factor $F^+$ in reversed
hooks. For $n=2$ we simply use the combined product in (4), without
the separate observer convention.

[`square_product` and `outside_mul_square`](../../StanleyConj/Hook21BddSquare.lean)
give the subproduct identity in (4) directly. The `n²` positions
are distinct since one component index is determined by the column
and the other by the input row length. The two endpoint diagrams
have $2N-k$ boxes together. The complement of the square gains
$k-1$ hooks in (4), giving $2N-n^2-1$ physical factors.
[`outside_normalized`](../../StanleyConj/Hook21BddSquare.lean) proves their
normalized sign and the count.

## 4. The residue sum and the residual unit

Put $\omega(z):=(1-Bz)/(1-z)$. It satisfies
$\omega(z)\omega(1/(Bz))=B$. The physical ratio $Z$ satisfies

$$ \frac{t-1}{q-1}Z=B^{-(n-1)}𝔤_n,\qquad 𝔤_n:=\sum_j\prod_i\omega(M_{ij})\prod_{i\ne j}\omega(x_i/x_j). \qquad\text{(5)} $$

This is the term-by-term computation in Mickler's
`wall_factorization_2.tex`, `thm:family` in the conventions above.
For the chain ending at the bottom of interval $j$, the earlier
additions in its own column contribute

$$ \frac{\omega(M_{jj})}{\omega(q)}=\frac{q-1}{t-1}\omega(M_{jj}). $$

This telescopes the $h_j-1$ changes of leg at the last step. For
$i>j$ the rows of interval $i$ contribute only at that step.
The changed leg in column $c_j$ gives the product

$$ \frac{\omega(M_{ij})}{\omega(M_{ij}/t^{h_i})}=B^{-1}\omega(M_{ij})\omega(x_i/x_j). $$

For $i < j$ the bottom row of interval $j$ is unchanged at the
first step. In column $c_i$ its upper monomial before that step
is $1/(B M_{ij})$, and afterwards it is $x_i/x_j$. This gives

$$ \frac{\omega(x_i/x_j)}{\omega(1/(B M_{ij}))}=B^{-1}\omega(M_{ij})\omega(x_i/x_j). $$

Inactive rows have already been included in $D$. The row of the last cell changes in the second step, and
every other active row changes in the first. Hence no other
cell contributes a ratio. This proves (5). For $n=1$ it gives zero in (3), since
$M_{00}=qt^{k-1}$ and $BM_{00}=t^k$.

For $n\ge2$ define the signed polynomial to be tested by

$$ P_n^+:=U^+\left((p-1)B^{-(n-1)}𝔤_n-(d-1)\right). \qquad\text{(6)} $$

Thus $G_{\xi\nu;\lambda}=F^+𝒪^+ P_n^+$ by (3)–(5).
Here $P_n^+=(-1)^{n^2+1}P^{\rm Mac}$ in the window draft. In the
notation of `wall_factorization.tex`, `eq:stanleydef`, the residual
unit is $-B^{-(n-1)}$ and the active factor is $G^{\rm act}_{*,n-1}$.
Their product is $P^{\rm Mac}$. Indeed the two completion terms
combine to $-B^{n-1}(1-d)$ before multiplication by the overall
factor in that definition. Formula (6) accounts for the residual
unit inside the signed expression. Its sign proof does not expand
that Laurent monomial separately.

### How the Lean calculation obtains (5)

[`pieri_interactions`](../../StanleyConj/Hook21BddRows.lean) works with
the row-pair version of Macdonald VI (6.13), p. 336.
Let $r$ be the row of the last box added. Every pair avoiding
$r$ has the same contribution in the two-step product as in the
single-strip coefficient. For a pair involving $r$ the ratio
is one when the other row does not grow. The remaining factors
are indexed by growing rows and grouped by strip component.

[`chainRatio_eq_residue`](../../StanleyConj/Hook21BddResidue.lean)
telescopes each interval. The column of the last box contributes
the diagonal factor. Each other column contributes two factors of
$\omega$ and one $q/t$. Summing gives `PieriResidue_holds`.
The count of diagonal exponents in `diagonal_product` and
`pivot_product` then gives (6) in the library convention.
