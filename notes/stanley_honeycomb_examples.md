# How to draw the Stanley diagram

For a triple $T=(\mu,\nu;\lambda)$ with Schur coefficient one, which boxes
should get lower hooks? Fix one arm and leg. A **new independent column**
gives a lower hook. A dependent column, including a zero column, gives
an upper hook. The work is to build the matrix whose columns we test.

![Three scans of the class (1,1). The products read LLU, LUU and ULU.](figures/honeycomb/mixed.svg)

In French notation the longest row is at the bottom. Only the boxes
of type $(1,1)$ are labelled here. Reading $\mu,\nu,\lambda$ in order
gives **LLU**, **LUU** and **ULU**. The first two triples have
the same inputs. Transposing the output changes the number of lower
hooks. In the last triple the first box already has zero image.
Thus even when there is one lower hook, the prescribed scan can put it
in different places.

**[Open the interactive examples](stanley_honeycomb_explorer.html)** in
a local browser. On GitHub, download the HTML file and open it. It works
offline. Select a box, read off its row equation and watch the rank as
you scan the three shapes. Switch to **Diagram** to reverse the output
letters. All the calculations also appear below.

| Start here | What to look for |
| --- | --- |
| [The rule on one page](#the-rule-on-one-page) | How a hook class gives a matrix |
| [1. One row](#1-one-row) | A first split and its two products |
| [2. One column](#2-one-column) | The output sign and a different placement with the same product |
| [3. Two equal rows](#3-two-equal-rows) | A unique tableau, its hive, a full cut tree and all twelve hooks |
| [4. Three equal rows](#4-three-equal-rows) | How a signed transpose changes the mixed class |
| [5. A dependent first box](#5-a-dependent-first-box) | Why the first lower hook can occur on the second input |
| [Verification](#verification) | Exact checks and the scope of the Lean theorem |

For the general argument see [why the rule works](stanley_honeycomb_proof.md).
The [formula note](stanley_honeycomb_formula.md) includes the shortcuts
using primitive roots. These examples use just binary cuts.

## The rule on one page

### Two ways of reading a letter

A box $(i,j)$ is in row $i$ counted upwards and column $j$ counted
from the left, both starting at zero. Its arm $a$ counts boxes to its
right. Its leg $\ell$ counts boxes above it in the same column of the
same shape. In the product, a green L selects a lower hook and a blue U
an upper hook.

| Effective letter | Jack hook | Macdonald hook |
| --- | --- | --- |
| L | $\ell+1+a\alpha$ | $1-q^a t^{\ell+1}$ |
| U | $\ell+(a+1)\alpha$ | $1-q^{a+1}t^\ell$ |

Write $[D_{T}]$ for the product of the selected factors. In the Macdonald
case the rule gives $G_{T}(q,t)=[D_{T}]$, where $G_{T}$ is the norm-cleared
pairing of the integral forms. For Jack the same diagram gives
$g_{\mu\nu;\lambda}=\langle J_\mu J_\nu,J_\lambda\rangle$.
To get the coefficient $g^\lambda_{\mu\nu}$ divide by the squared norm
$j_\lambda$ of the output.

The **physical diagram** $D_{T}$ records the product letters on the inputs
and their opposites on the output. We draw the two inputs above a bar
and the output below it. To evaluate the norm-cleared product, exchange
L and U below the bar and multiply one factor for every box. See
[HookState and StanleyDiagram.value](../StanleyConj/StanleyDiagram.lean).
In the product there are $|\lambda|$ lower and $|\lambda|$ upper hooks.
In the physical diagram, the two inputs together have as many lower
letters as the output. That is weight zero.

### Start from a tree of cuts

Write $A=((1),\varnothing;(1))$ and $B=(\varnothing,(1);(1))$.
Build a triple by adding corresponding row widths, denoted by $+$, or by
transposing all three shapes, denoted by a superscript $t$. The leaves
are $A,B$ and the empty triple. To evaluate a given triple, read its tree
from the leaves up. Every multiplicity-one triple admits such a tree.
Section 3 shows how the entries of a tableau can exhibit the cuts.

One way to find a tree by hand starts from the partitions alone.
A sum of row widths takes the multiset union of the column heights.
Distribute the columns of each shape between two children. Sort each
child's columns by height. Require both outputs to be nonempty and
each output size to equal the sum of its two input sizes. Try to build
each child recursively. A failed branch means trying another distribution.
Also try the same operation on the three transposes. Each split decreases
the output size, and one never needs two consecutive transposes. The
[existence theorem](stanley_honeycomb_proof.md#1-why-the-recursion-has-an-input)
guarantees success at multiplicity one. This finite search can be slow.
A supplied hive often makes a successful split easy to see.

### Keep rows, then select boxes

For each side write $d_i$ for its row lengths, extended by zeros. Write
$x_i,y_i,z_i$ for row coordinates on $\mu,\nu,\lambda$, respectively.
These are distinct even when the shapes coincide. Fix $(a,\ell)$ and set

$$ b_i=d_i-d_{i+\ell},\qquad c_i=d_i-d_{i+\ell+1}. $$

1. Keep the coordinate if $b_i\le a$. These coordinates span $E$.
2. A kept row supplies a box to the scan precisely if $a<c_i$. Its
   column is $j=d_i-a-1$. Indeed the conditions say exactly that
   $d_{i+\ell+1}\le j<d_{i+\ell}$.
3. Keep the other eligible coordinates when computing relations. They
   can enter the equations even though no box in them is scanned.

Use one common padding bound throughout the tree, large enough for
both orientations. The output size $|\lambda|$ suffices. In the final
tables we remove all three lists of
rows beyond the height of $\lambda$. These padded coordinates are
free in $H$ and contribute equally to the dimensions of $E$ and $H$.
At intermediate nodes a zero width on one child still has its coordinate.

### Calculate the relation space

Compute $H_{T}(a,\ell)\subseteq E_{T}(a,\ell)$ over $\mathbb Q$. Omitted
coordinates are zero. A free coordinate can take any value.

- **Leaf.** At $(0,0)$ impose $x_0+z_0=0$ for $A$, or $y_0+z_0=0$
  for $B$. Use $H=E$ for other classes and for the empty triple.
- **Horizontal sum.** For $T=V+W$, try every distribution of the arm
  between the two children. Take intersections in the common padded
  coordinates, then span their union.

  $$ H_{T}(a,\ell)=\sum_{b=0}^a \bigl(H_{V}(b,\ell)\cap H_{W}(a-b,\ell)\bigr). $$

- **Transpose.** For $T=V^t$ compute $H_{V}(\ell,a)$. Make a matrix $M$
  whose rows are kept rows of $T$ and whose columns are kept rows of
  $V$, hence columns of $T$. Place $+1$ on an input box with arm at
  least $a$ and leg at least $\ell$, and $-1$ on such an output box.
  All other entries, including those between different sides, are zero.
  Require one equation per basis vector $v$ of the child space.

  $$ H_{T}(a,\ell)=\{u\in E_{T}(a,\ell):u^{\mathsf T}Mv=0\text{ for every }v\in H_{V}(\ell,a)\}. $$

### Scan columns of the equations

Choose independent equations for $H$ inside $E$ and write them as $Fu=0$.
The map $F$ identifies $E/H$ with its image. The image of a row unit
vector is the corresponding **column of $F$**. For each exact box visit
its column, going through $\mu,\nu,\lambda$ in that order and upwards
within each shape. Write L if the rank increases and U otherwise.

The exact boxes span $E/H$ by the [row difference argument](../StanleyConj/HoneycombBasis.lean).
For $N$ boxes in the class the result is therefore

$$ n_L=\operatorname{rank}F=\dim E-\dim H,\qquad n_U=N-n_L. $$

Changing the basis of equations multiplies $F$ on the left by an invertible
matrix. All the rank decisions stay the same. The [independence theorem](../StanleyConj/HoneycombProduct.lean)
also covers changing the entire tree or the padding.

## 1. One row

Take $R=A+B=((1),(1);(2))$. The skew shape is one box, filled with 1.
Write $x=x_0$, $y=y_0$ and $z=z_0$. The corner class has three boxes.
At arm zero there is only one intersection to take.

$$ H_{R}(0,0)=\ker(x+z)\cap\ker(y+z)=\operatorname{span}\{(1,1,-1)\}. $$

| Box | Column in the two equations | Rank after adding it | Hook |
| --- | --- | --- | --- |
| $\mu(0,0)$ | $(1,0)$ | 1 | L |
| $\nu(0,0)$ | $(0,1)$ | 2 | L |
| $\lambda(0,1)$ | $(1,1)$ | 2 | U |

At $(1,0)$ the two summands are the planes $\ker(x+z)$ and
$\ker(y+z)$. Their sum is the whole space. The only box, $\lambda(0,0)$,
has zero image and contributes U. The product labels are L, L and UU.
The recorded diagram has four lower letters.

The two lower corner hooks contribute 1 in Jack and $(1-t)^2$ in
Macdonald. The two upper hooks give the rest.

$$ g_{(1),(1);(2)}=2\alpha^2,\qquad G_{R}(q,t)=(1-t)^2(1-q)(1-q^2). $$

![One row and one column with product letters and recorded output letters.](figures/honeycomb/small.svg)

## 2. One column

Take $C=R^t=((1),(1);(1,1))$. With padding to two rows, the new
corner equation comes from the vector $(1,1,-1)$ above. On the first
two sides the signed pairing reads $x_0$ and $y_0$. On the output both
boxes lie in column zero. Its sign is negative and the vector entry
is $-1$. These signs give

$$ H_{C}(0,0)=\ker(x_0+y_0+z_0+z_1). $$

The three exact corners give identical columns. Their product letters
are L, U, U. The bottom output box also enters this equation even though
it belongs to a different class.

For $(0,1)$ the transposed child space is $H_{R}(1,0)=E_{R}(1,0)$.
Only the bottom output box enters the incidence matrix. The equation is
$z_0=0$, and that box contributes L. The recorded output is L above U.

$$ g_{(1),(1);(1,1)}=2\alpha^2,\qquad G_{C}(q,t)=(1-q)^2(1-t)(1-t^2). $$

The two examples have **equal Jack pairings**. Their Macdonald pairings
already differ at $(q,t)=(2,3)$, giving 12 and 16. This is one reason to
keep track of which pairing a uniqueness statement concerns.

There is freedom even for a fixed triple. Exchange the two corner
letters on the inputs of $C$. The product still contains the same two
factors and the output is unchanged. The scan chooses the first input
because it is visited first. [The count criterion](../StanleyConj/HoneycombCuts.lean)
allows every permutation within an effective hook class.

## 3. Two equal rows

Take $T=((2,1),(2,1);(3,3))$. Read each row from right to left,
starting with the bottom row and working upwards. The bottom right
entry must be 1 by the lattice-word condition. The box above it is 2
by strict increase up that column. The remaining entry is 1. This
proves uniqueness.

### Read the cut tree from the filling

Write zero for each grey box of the inner shape. From the bottom the
rows are `[0,0,1]` and `[0,1,2]`. Counting the zeros, ones and twos in
each row gives $(2,1)$ and $(1,1,1)$, omitting trailing zeros.
For the hive, begin with `[0]`. Add the
partial sums of each new count row to the preceding hive row, repeating
the last entry of that preceding row once. For example, the second step
adds $(1,2,3)$ to $(2,3,3)$.

![The unique filling gives a six-vertex hive. Vertexwise addition of P, Q and C gives this hive.](figures/honeycomb/hives.svg)

The three smaller hives give the following boundaries. The three edge
lists in this convention are the successive differences down the left
edge, across the bottom and down the right edge.

| Part | Input $\mu$ | Input $\nu$ | Output $\lambda$ | Built from |
| --- | --- | --- | --- | --- |
| $P$ | $(1,1)$ | $\varnothing$ | $(1,1)$ | $(A+A)^t$ |
| $Q$ | $\varnothing$ | $(1,1)$ | $(1,1)$ | $(B+B)^t$ |
| $C$ | $(1)$ | $(1)$ | $(1,1)$ | $(A+B)^t$ |

For example the differences on the large hive are $(2,1)$ down the left,
$(2,1)$ along the bottom, and $(3,3)$ down the right. Write $S=P+Q$.
The column heights of each input are 2 and 1. The output has three
columns of height 2. Give the two tall input columns and two output
columns to $S$. The remaining columns form $C$. Within $S$, match
one output column with each input column to obtain $P$ and $Q$.
Adding corresponding widths verifies $T=S+C$. These additions and
transpositions alone certify the cut tree. No further LR test is needed.

![The binary tree T is S plus C. Its three column subtrees are transposes of sums of one-box leaves.](figures/honeycomb/tree.svg)

### Draw the dual honeycomb

The six numbers in the large hive also give a picture in the plane
$u+v+w=0$. Use the edge differences of each little triangle. Read
$u$ down and left, $v$ to the right and $w$ up and left. Their sum is
zero because the three steps form a circuit. This is the correspondence
of Knutson and Tao, [*The honeycomb model of GLₙ(ℂ) tensor products I.
Proof of the saturation conjecture*, v4, Appendix 2, Proposition 4,
p. 34](https://arxiv.org/pdf/math/9807160v4#page=34), with the apex
set to zero. We read the output in the opposite direction to the right
boundary differences, hence the minus sign on its parts.

![The four hive triangles give two distinct vertices connected by one segment. Two output rays coincide.](figures/honeycomb/honeycomb.svg)

The top triangle gives $p=(2-0,3-2,0-3)=(2,1,-3)$. The middle and
lower right triangles give the same point. The lower left triangle
gives $r=(3-2,5-3,2-5)=(1,2,-3)$. The heavy edge from 2 to 5 is dual
to the segment joining $r$ and $p$, with constant coordinate $w=-3$.
The other two internal edges have length zero in the honeycomb.
The double ray represents the two equal output parts.

The addition $T=P+Q+C$ takes place at corresponding positions of the
grid. For example, the top triangles give

$$ (1,0,-1)+(0,1,-1)+(1,0,-1)=(2,1,-3). $$

At the lower left triangle only the last summand changes, to $(0,1,-1)$.
Adding corresponding coordinates explains the cut in the picture. Simply
superimposing the three drawings would give a different operation.

### Compute the mixed class by hand

Take $(a,\ell)=(1,1)$. The width tests for all nonempty rows are

| Coordinate | $d_i$ | $b_i$ | $c_i$ | Decision |
| --- | ---: | ---: | ---: | --- |
| $x_0,y_0$ | 2 | 1 | 2 | Scan column 0 |
| $x_1,y_1$ | 1 | 1 | 1 | Keep, no box |
| $z_0$ | 3 | 0 | 3 | Scan column 1 |
| $z_1$ | 3 | 3 | 3 | Omit |

This gives five kept coordinates and three boxes. To distribute arm
one we need just arms zero and one at leg one on the children. Use the
common order $(x_0,x_1,y_0,y_1,z_0,z_1)$. All three children have
width at most one, so their spaces at arm one are the whole six-dimensional
space. At arm zero the transpose rule gives

| Space | Equations in the six coordinates |
| --- | --- |
| $H_{P}(0,1)$ | $x_1=z_1=0$ and $x_0+z_0=0$ |
| $H_{Q}(0,1)$ | $y_1=z_1=0$ and $y_0+z_0=0$ |
| $H_{C}(0,1)$ | $x_0=y_0=z_0=z_1=0$ |

For the first line, $H_{A+A}(1,0)$ is the sum of two copies of
$\ker(x_0+z_0)$. Its nonzero incidence block in the transpose is
$\operatorname{diag}(1,-1)$. A vector with entries $(1,-1)$ on
$x_0,z_0$ gives the new equation $x_0+z_0=0$. The width test omits
$x_1,z_1$ and the empty input gives free $y$ coordinates. Exchanging
inputs gives the second line. Section 2 gave the third.

At $S$ the intersection for arm zero and the sum for arm one are

$$ H_{S}(0,1)=\operatorname{span}\{(1,0,1,0,-1,0)\},\qquad H_{S}(1,1)=\{z_1=0\}. $$

Indeed at arm one the two terms are the first two spaces in the table.
Each has dimension three and their intersection has dimension one.
Both lie in $z_1=0$, so their five-dimensional sum fills that hyperplane.

At $T$ the two ways to spend the arm give

$$ H_{T}(1,1)=\bigl(H_{S}(0,1)\cap H_{C}(1,1)\bigr)+\bigl(H_{S}(1,1)\cap H_{C}(0,1)\bigr). $$

The first term is the line above. The second term consists of the
two free coordinates $x_1,y_1$. Thus $\dim H=3$ and $\dim E=5$.
On the kept coordinates use the equations

$$ x_0+z_0=0,\qquad y_0+z_0=0. $$

The three scanned columns are $(1,0),(0,1),(1,1)$ in that order.
This is the rank calculation from Example 1 in a new hook class.
The two input boxes contribute L, the output box U. Their contribution
to the Jack product is $(\alpha+2)^2(2\alpha+1)$.

### Finish the product

At $(0,0)$ the three column subtrees give the equations

$$ x_0+x_1+z_0+z_1=0,\qquad y_0+y_1+z_0+z_1=0,\qquad x_0+y_0+z_0+z_1=0. $$

The first three exact columns, $x_0,x_1,y_0$, are independent. The last
two add no rank. At $(0,1)$ the only kept coordinate $z_0$ is forced
to zero by the intersection. For positive arm at leg zero each column
subtree has full space at arm one, and the sum at $S$ of the two
different corner hyperplanes is full. At $(2,1)$ use arm one on both
$S$ and $C$ to obtain all of $E$. Here is the complete calculation.
Letters in every table are in scan order, before reversing the output.

| $(a,\ell)$ | $\dim E$ | $\dim H$ | Product letters | Jack factors |
| --- | ---: | ---: | --- | --- |
| $(0,0)$ | 6 | 3 | LLLUU | $\alpha^2$ |
| $(0,1)$ | 1 | 0 | L | $2$ |
| $(1,0)$ | 6 | 6 | U | $2\alpha$ |
| $(1,1)$ | 5 | 3 | LLU | $(\alpha+2)^2(2\alpha+1)$ |
| $(2,0)$ | 6 | 6 | U | $3\alpha$ |
| $(2,1)$ | 5 | 5 | U | $3\alpha+1$ |

![The hook class in each of the twelve boxes, then the effective labels, then the recorded diagram.](figures/honeycomb/diagram.svg)

There are six effective lower hooks. In the physical diagram the two
inputs have three and two lower letters, respectively, and the output
has five. Hence the weight is zero. Multiplying the six lines gives

$$ g_{(2,1),(2,1);(3,3)}=12\alpha^4(\alpha+2)^2(2\alpha+1)(3\alpha+1). $$

$$ G_{T}(q,t)=(1-t)^3(1-q)^2(1-t^2)(1-q^2)(1-qt^2)^2(1-q^2t)(1-q^3)(1-q^3t). $$

At $\alpha=1$ the first expression is $1296=3\cdot3\cdot144$, the
product of the three ordinary hook products. At $(q,t)=(2,3)$ the
second gives $98\,269\,248$.

## 4. Three equal rows

Transpose $T$ to get $T^t=((2,1),(2,1);(2,2,2))$. The mixed class
$(1,1)$ is unchanged as a pair. Its two input boxes are still at
$(0,0)$. The exact output box is now at $(1,0)$.

The new kept rows are all three rows of each padded input and the
first two output rows. Only the four rows $x_0,y_0,z_0,z_1$ have
nonzero entries in the incidence matrix. In the child, the columns
that can contribute are $x_0,y_0,z_0$. Projecting the mixed relation
space of Example 3 onto them gives the line spanned by $(1,1,-1)$.

![The signed matrix maps the child vector (1,1,−1) to four ones. The resulting single equation involves both output rows.](figures/honeycomb/matrix.svg)

The new equation is $x_0+y_0+z_0+z_1=0$. Row $z_0$ contributes
to the pairing because its left box has arm 1 and leg 2. It does
not contribute to the scan for leg 1. The three exact columns,
$x_0,y_0,z_1$, are all 1. The rank sequence is $0,1,1,1$.
The product letters are **LUU**. The contribution to the Jack
product is $(\alpha+2)(2\alpha+1)^2$.

| $(a,\ell)$ | $\dim E$ | $\dim H$ | Product letters |
| --- | ---: | ---: | --- |
| $(0,0)$ | 9 | 7 | LLUUU |
| $(0,1)$ | 4 | 3 | L |
| $(0,2)$ | 3 | 2 | L |
| $(1,0)$ | 9 | 9 | U |
| $(1,1)$ | 8 | 7 | LUU |
| $(1,2)$ | 5 | 4 | L |

The total number of lower hooks is again six. The physical output
reads UU, LU, LL from bottom to top. The two inputs together have
three lower letters, matching the three on the output. Multiplying gives

$$ g_{(2,1),(2,1);(2,2,2)}=12\alpha^4(\alpha+2)(2\alpha+1)^2(\alpha+3). $$

One can check the transpose directly on the six lines. Match each
$(a,\ell)$ with $(\ell,a)$ in Example 3. The numbers of upper and lower
letters exchange. Thus $G_{T^t}(q,t)=G_{T}(t,q)$. The Jack product is the
one in Example 3 evaluated at $1/\alpha$ and multiplied by $\alpha^{12}$,
one factor of $\alpha$ per box. This comparison uses the counts, so it
does not require transposing the positions of the letters.

## 5. A dependent first box

Change the second input of Example 3 to $(2,2)$ and add a last row
of length one to the output. Write $V=((2,1),(2,2);(3,3,1))$. The
unique filling, with the inner boxes included, is `[[0,0,1],[0,1,2],[2]]`.
The bottom entry forces a 2 above it. A second 2 immediately afterwards
would violate the lattice-word condition, so the next letter is 1.
The last box takes the remaining 2.

Keep $S$ from Example 3 and replace $C$ with

$$ W=(A+B+B)^t=((1),(1,1);(1,1,1)),\qquad V=S+W. $$

Use the first three row coordinates on all three shapes. At leg one,
$H_{S}(0,1)$ still contains the line from Example 3, now with three
additional free coordinates $x_2,y_2,z_2$. Also $H_{S}(1,1)$ still has
the sole constraint $z_1=0$.

To compute $H_{W}(0,1)$, first consider the row triple $A+(B+B)$ at
$(1,0)$. The repeated leaf gives $H_{B+B}(1,0)=\ker(y_0+z_0)$.
Giving the full arm to $A$ already gives this plane in the sum.
The other summand lies inside it. In the transpose the two eligible
output rows both pair against the same output column, with a minus
sign. Thus the constraints for $H_{W}(0,1)$ are

$$ x_0=y_1=z_2=0,\qquad y_0+z_0+z_1=0. $$

At $(1,1)$ the space for $W$ is full. The split therefore adds the
line and the three free coordinates from $S$ to the intersection of
the displayed space with $z_1=0$. The resulting kept coordinates are
$x_0,x_1,x_2,y_0,y_2,z_0,z_2$. The only equation in them is

$$ y_0+z_0=0. $$

Indeed the intersection supplies $x_1,x_2,y_2$ and the direction
$y_0=-z_0$. The first summand adds $z_2$ and an independent direction
in $x_0$. The space has dimension six in seven coordinates.

| Box of type $(1,1)$ | Image | Rank change | Effective | Physical |
| --- | ---: | --- | --- | --- |
| $\mu(0,0)$ | 0 | 0 → 0 | U | U |
| $\nu(0,0)$ | 1 | 0 → 1 | L | L |
| $\lambda(0,1)$ | 1 | 1 → 1 | U | L |

The count is the same as in Example 4. The scan gives **ULU** because
the first coordinate does not occur in the equation. Moving the L to
the first box would also give a common product. The stated order and
rank test specify which representative we call $D_{V}$.

| $(a,\ell)$ | $\dim E$ | $\dim H$ | Product letters |
| --- | ---: | ---: | --- |
| $(0,0)$ | 9 | 6 | LLLUU |
| $(0,1)$ | 4 | 2 | LL |
| $(1,0)$ | 9 | 9 | UU |
| $(1,1)$ | 7 | 6 | ULU |
| $(2,1)$ | 9 | 9 | U |
| $(2,2)$ | 8 | 7 | L |

The last line of the table comes from the bottom left box of the output.
Its lower hook of type $(2,2)$ gives $2\alpha+3$ and $1-q^2t^3$.
The complete products are

$$ g_{(2,1),(2,2);(3,3,1)}=16\alpha^4(\alpha+2)(2\alpha+1)^2(3\alpha+1)(2\alpha+3). $$

$$ G_{V}(q,t)=(1-t)^3(1-q)^2(1-t^2)^2(1-q^2)^2(1-qt^2)(1-q^2t)^2(1-q^3t)(1-q^2t^3). $$

## The five physical diagrams

A slash separates successive rows, starting at the bottom. These are the recorded
letters of $D_{T}$. When evaluating a hook product, exchange L and U in
the output only. Keep every letter in its original box.

| Example | $\mu$ | $\nu$ | $\lambda$ |
| --- | --- | --- | --- |
| 1 | `L` | `L` | `LL` |
| 2 | `L` | `U` | `U/L` |
| 3 | `LL/L` | `LL/U` | `LLU/LLL` |
| 4 | `LL/L` | `UU/U` | `UU/LU/LL` |
| 5 | `UL/L` | `LL/UL` | `ULU/LLL/L` |

## Verification

The [LaTeX source](figures/honeycomb/figures.tex) uses the French
tableaux, hook colours and fraction layout of Mickler's
`hidden_structure_2/wall_factorization.tex` (vertical Pieri example,
lines 764–791) and the Latin Modern fonts of `gkm/c3.tex`, both at
`0b204e6` in the Stanley research repository. To rebuild the figures
with pdfLaTeX and Poppler, run `python3 scripts/render_stanley_honeycomb.py`.
The optional `--fonts` flag uses fontTools to refresh the two font
subsets in the offline explorer.

For a single query on the hive of Example 3, run this from the repository
root.

```sh
echo '[[0],[2,3],[3,5,6]]' | python3 -B scripts/stanley_honeycomb_pair.py 1 1
```

The program prints `upper lower` followed by `1 2`. The same calculation
from the unique filling uses the tableau option.

```sh
echo '[[0,0,1],[0,1,2]]' | python3 -B scripts/stanley_honeycomb_pair.py 1 1 --tableau
```

The [example checker](../scripts/check_stanley_honeycomb_examples.py)
enumerates the possible fillings of the specified shape and content
in each example. It evaluates the displayed binary cuts with a common
square bound, compares the entire relation space with the implementation
that uses primitive roots, and checks the scan and the physical labels.
The Sage check multiplies the hook factors selected by the scan.
It converts Sage's integral forms to the power sum basis and checks
both scalar products over rational function fields. It also constructs
Macdonald integral forms by Gram–Schmidt at $(q,t)=(2,3)$.

```sh
python3 -B scripts/check_stanley_honeycomb_examples.py
sage -python -B scripts/check_stanley_honeycomb_examples.py --sage
```

Both checks passed on the five examples, covering 22 nonempty classes
and 46 physical letters. The first command also checks that the data
in the HTML reader are current. Here are numerical values for checking
the examples by hand.

| Example | Jack at $\alpha=1$ | Macdonald at $(q,t)=(2,3)$ |
| --- | ---: | ---: |
| 1 | 2 | 12 |
| 2 | 2 | 16 |
| 3 | 1296 | 98269248 |
| 4 | 1296 | 272116416 |
| 5 | 8640 | 23326972416 |

The general identities are the content of
[`honeycomb_formula`](../StanleyConj/HoneycombProduct.lean) and
[`Cuts.common`](../StanleyConj/HoneycombCuts.lean), with the
[eight published inputs](progress/arm_leg_counts.md#transitive-admissions)
used by smoothness. The code that extracts cuts from a tableau or hive
is separate from the Lean proof about every valid tree of cuts.
