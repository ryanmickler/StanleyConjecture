# The factorization of a Macdonald coefficient with a hook input

Let $\mu=(r+1,1^l)$ be a hook with arm r and leg l. Lean writes the Macdonald
coefficient

```math
G_T(q,t):=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}
```

of every triple $T=(\mu,\nu;\lambda)$ as an explicit product of binomials
times one rational function, the **active factor**. The factorization uses no
hypotheses and no admitted results. When one of the two active ranks a and b
of $\lambda/\nu$ is at most one, Lean also expands the active factor as a sum
of monomials times binomials. For these triples this proves the mixed
difference expansion of $G_T$, Ben Dali and D'Adderio's Conjecture 3 and
Stanley's Conjecture 8.3, all without admitted results. The case includes every
hook with $r\le1$ or $l\le1$, and so the whole L family $\nu=(2,1^k)$.

For the remaining ranks the active factor argument is incomplete in Lean (§6).
The [geometric proof](refined_equivariant.md#the-physical-coefficient-for-every-hook)
covers every hook input with three admitted results. It does not use the
active factor.

## 1. The results

Let $\nu\subseteq\lambda$ with $N:=|\lambda|=|\nu|+r+l+1$. The coefficient
$G_T$ is zero unless $\lambda/\nu$ contains no square of four cells. Then the
edge-connected components of $\lambda/\nu$ are ribbons. Let p be their number
and define the **active ranks** a and b by two counts:

- $\lambda/\nu$ meets $a+l+1$ rows;
- $\lambda/\nu$ meets $b+r+1$ columns.

Then $a+b+1=p$, and $G_T=0$ unless $a,b\ge0$. Indeed distinct components
meet disjoint sets of rows and of columns, and a ribbon with c cells meets
$c+1$ rows and columns in all. Since p is at most the number of rows met,
$b\le l$. Since p is at most the number of columns met, $a\le r$.

A **hook expansion of order d** of x is a mixed difference expansion of order
d of $(-1)^dx$ with coefficients in $ℕ[q,t]$:

```math
(-1)^d\,x=\sum_{j=0}^{d}(q-1)^j(t-1)^{d-j}H_j(q,t),\qquad H_j\inℕ[q,t].
```

A binomial $1-q^ut^v$ with $u,v\ge0$ has a hook expansion of order one, a
monomial has one of order zero, products add the orders and sums keep them
(`SymFun.HookRibbon.HasHookExpansion`, in `MixedDifferenceHooks`). A hook
expansion of order 2N of $G_T$ is its integral mixed difference expansion.
It implies Conjecture 3 of Ben Dali and D'Adderio, *Macdonald characters from
a new formula for Macdonald polynomials*, arXiv:2404.03904v2, (35)–(36), pp.
18–19, for the same triple (`HasHookExpansion.bddNonneg_div`).

| Result | Lean declaration | Hypotheses |
| --- | --- | --- |
| The integral form of a hook as an alternating sum of products $e_sg_j$ | `hookSum_holds` | none |
| $G_T$ is a product of binomials times the active factor of rank a | `macPair_eq_outer_mul_activeFactor` | `HookSum`, proved by `hookSum_holds` |
| The product has a hook expansion of order $2N-p^2-1$ | `ribbonFactorizationExpansion_holds` | none |
| The exchange of the ranks a and b | `activeFactor_dual` | none |
| The active factor has a hook expansion of order $p^2+1$ when $\min(a,b)\le1$ | `activeExpansion_of_min_le_one` | none |
| Mixed difference expansion and Conjecture 3 when $\min(a,b)\le1$ | `mixedDifference_hook_of_rows_or_cols`, `bdd_hook_of_rows_or_cols` | none |
| The same for every triple when $r\le1$ or $l\le1$ | `mixedDifference_hook_of_arm_or_leg_le_one`, `bdd_hook_of_arm_or_leg_le_one` | none |
| The same for the L family, every triple | `mixedDifference_L_family`, `bdd_L_family` | none |
| The same when $\lambda/\nu$ has at most four components | `mixedDifference_hook_of_card_components_le_four`, `bdd_hook_of_card_components_le_four` | none |
| Stanley's Conjecture 8.3 in these cases | `stanley_8_3_hook_of_arm_or_leg_le_one`, `stanley_8_3_hook_of_rows_or_cols` | none |
| Every hook input via the active factor | `hook_mixedDifference_of_geTwo`, `bdd_hook_inputs_of_geTwo` | `ActiveExpansionGeTwo` |
| The expansion of the active factor from the circular complex | `Circular.universalActiveExpansion_of_circular` | the face identity `Circular.CircularFaceIdentity a b` and a shelling |

All names are in `SymFun.HookRibbon`. The results with no hypotheses use only
the axioms `propext`, `Classical.choice` and `Quot.sound` and assume only
`IsMacdonaldP` for the Macdonald polynomials.

## 2. The active factor

Number the components from left to right by $b=0,\ldots,p-1$. Component b
has a first cell, in its top row $i_b$ and column $\nu_{i_b}$, and a last
cell, in its bottom row $e_b$ and column $\lambda_{e_b}-1$. Rows are counted
upwards from zero, as in French notation. The **nodes** are

```math
X_b:=q^{-\nu_{i_b}}t^{i_b},\qquad Y_b:=q^{-\lambda_{e_b}}t^{e_b}.
```

Then $X_b/(qY_b)$ and $Y_b/(tX_{b+1})$ are monomials in q and t with
nonnegative exponents (`PhysicalNodes`). They measure the span of component
b and the gap after it. Put $\beta:=q/t$ and

```math
g(v):=\frac{1-\beta v}{1-v},\qquad \omega(v):=\frac{1-v/\beta}{1-v}.
```

For $0\le d\le p$ the **subset sum** is

```math
\chi_d:=\beta^{\binom d2}\sum_{|I|=d}\ \prod_{i\in I,\,j\notin I}g(X_i/X_j)
\prod_{i\in I,\,j}\omega(X_i/Y_j),
```

over subsets I of $`\{0,\ldots,p-1\}`$ (`chi`). The **unit factor** U is the
product of the $p^2$ binomials $1-X_i/Y_j$ for $i\le j$ and $1-Y_j/X_i$ for
$i>j$ (`unitFactor`). With the node product $D:=\prod_bX_b/(\beta Y_b)$
(`nodeProd`), the **active factor of rank a** is

```math
A_{p,a}:=U\sum_{d=0}^{a}(-1)^{a-d}\bigl(1-\beta^dD\bigr)\chi_d
```

(`activeFactor`). It is $(-1)^{p^2+1}$ times the factor $P_{p,a}$ of Codex,
`bdd_hook_ribbons.md`, §3, (2) (unpublished, `52e4bc7`).

**Theorem 1** (`macPair_eq_outer_mul_activeFactor`). If $\lambda/\nu$ has no
square of four cells, $|\lambda|=|\nu|+r+l+1$ and $0\le a < p$, then

```math
G_T=\prod_{i=1}^{r}(1-q^i)\prod_{i=1}^{l}(1-t^i)\cdot
\mathrm{outer}(\nu,\lambda)\cdot A_{p,a}.
```

Otherwise $G_T=0$. The factor $\mathrm{outer}(\nu,\lambda)$ is a product of
$|\lambda|+|\nu|-p^2$ binomials $1-q^ut^v$ with $u,v\ge0$ (§3, step 4). So the
factors before $A_{p,a}$ have $2N-p^2-1$ binomials in all.

The factorization is (2) in §3 of the same unpublished note. The proof below
replaces the common denominator and the residue calculation of that section.

## 3. The proof of the factorization

In this section b denotes a top row and e a bottom row of $\lambda/\nu$. The
Macdonald polynomials enter only through the Pieri rules of Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.24), pp.
340–341. Write $b_\sigma(i,c)$ for the ratio of the lower to the upper hook
of the cell $(i,c)$ of $\sigma$, and 1 for a cell outside $\sigma$ (VI
(6.20), p. 340).

1. **The path formula** (`vPieriCoeff_mul_hPieriCoeff`, in `HookRibbonPath`).
   Let $\nu\subseteq\rho\subseteq\lambda$ with $\rho/\nu$ a vertical strip and
   $\lambda/\rho$ a horizontal strip. Let I be the set of top rows b whose
   first cell $(b,\nu_b)$ is not in $\rho$ and J the set of the other top rows.
   Then the product of the two Pieri coefficients is

```math
\psi'_{\rho/\nu}\,\varphi_{\lambda/\rho}=K\prod_{b\in I}
\frac{\prod_eb_\lambda(e,\nu_b)}{\prod_eb_\nu(b,\lambda_e-1)}
\prod_{b\in I,\,j\in J}\frac{b_\rho(b,\nu_j)}{b_\rho(j,\nu_b)},
```

   with e over the bottom rows and K independent of $\rho$ (`pathBase`). The
   factors are collected column by column. In a column c with a horizontal
   edge to column $c-1$, $b_\rho(i,c)=b_\nu(i,c-1)$ for every row i that meets
   $\rho/\nu$. In a column c that meets $\lambda/\rho$,
   $b_\rho(i,c)=b_\lambda(i+1,c)$ for every active row i that is not a top
   row. The remaining products telescope over each component. The
   combinatorics of the rows and columns is in `HookRibbonStrip`.
2. **Nodes** (`Mid.path_nodes`, in `HookRibbonNodes`). In terms of the nodes
   the product is $K\beta^{\binom{|I|}2}$ times the summand of $\chi_{|I|}$ at
   I. The $p^2$ hooks of step 5 give the unit factor at the nodes
   (`unitFactor_nodes`), and $\beta^dD=q^{|\lambda/\nu|-s}t^s$ when $s+d$ is
   the number of active rows (`pow_mul_nodeProd`).
3. **The sum over paths** (`pieriSum_eq`, in `HookRibbonPieri`). The diagrams
   $\rho$ with $|\rho/\nu|=s$ correspond to the sets I of size $n-s$, where n
   is the number of active rows (`Mid.eq_of_skip`, `exists_mid`). So the
   double Pieri sum over these $\rho$ is $K\chi_{n-s}$.
4. **The hook as an alternating sum** (`hookSum_holds`, in `HookRibbonSum`).

```math
J_{(r+1,1^l)}=\prod_{i=1}^{r}(1-q^i)\prod_{i=1}^{l}(1-t^i)
\sum_{i=0}^{r}(-1)^i\bigl(1-q^{r-i}t^{l+1+i}\bigr)e_{l+1+i}\,g_{r-i}.
```

   The coefficient of $P_\lambda$ on the right is an alternating combination
   of double Pieri sums over $\lambda/\varnothing$. A nonempty diagram is a
   single component over $\varnothing$, so $p=1$ and the combination vanishes
   unless the rank is zero (step 6). Rank zero forces $\lambda$ to be the
   hook, and there only $i=0$ remains (`eq_hookShape_of_ne`). This identity is (1) of
   `bdd_hook_ribbons.md` in the dual form. The proof by double Pieri
   sums is new.
5. **The outside factor** (`macC_mul_pathBase`, `outer_hasHookExpansion`, in
   `HookRibbonOuter`). Multiplied by the lower hooks of $\nu$ and the upper
   hooks of $\lambda$, K becomes a product with one Macdonald hook at each
   cell of $\nu$ and of $\lambda$. The hooks at $(e,\nu_b)$ in $\lambda$ for
   $e\le b$ and at $(b,\lambda_e-1)$ in $\nu$ for $b < e$ are the $p^2$ factors
   of U. The others are $\mathrm{outer}(\nu,\lambda)$.
6. **Assembly** (`HookRibbonFactor`). Pairing step 4 with $J_\nu$ and
   $J_\lambda$ gives the alternating sum of steps 1–3 over the products
   $e_{l+1+i}g_{r-i}$. Here $|\rho/\nu|=l+1+i$, so $d=a-i$ in step 3, and
   $1-q^{r-i}t^{l+1+i}=1-\beta^dD$ by step 2. The terms are those of
   $A_{p,a}$. For $a\ge p$ the coefficient vanishes, since the full
   alternating sum of the $\chi_d$ is zero (`sum_chi_eq_zero`, §4). For
   $a < 0$ there are no terms.

## 4. The exchange of the ranks

**Theorem 2** (`activeFactor_dual`, in `HookRibbonDual`). At distinct nodes,
with $b=p-1-a$,

```math
A_{p,a}(\beta;X,Y)=A_{p,b}(\beta^{-1};X,\beta Y).
```

Exchanging q and t replaces $\beta$ by $\beta^{-1}$ and maps the physical
nodes $(X,\beta Y)$ to physical nodes. So an expansion of rank b gives one of
rank a (`ActiveExpansion.dual`). The proof uses two identities.

- `sum_chi_eq_zero`: $\sum_{d=0}^{p}(-1)^d(1-\beta^dD)\chi_d=0$. The
  generating function of the $\chi_d$ is a ratio of the determinant of
  $`X_i^j(1-c\,\beta^jh_i)`$ to the Vandermonde determinant, where
  $h_i=\prod_k\omega(X_i/Y_k)$. At $c=1$ and $c=\beta$ these are two maximal
  minors of one $p\times(p+1)$ matrix. The coefficients of
  $\prod_k(1-x/(\beta Y_k))$ give a linear relation among its columns, and the
  extreme coefficients give the ratio D of the two minors.
- `chi_compl`, the identity below, by passing to complements of subsets.

```math
\chi_{p-e}(\beta;X,Y)=\chi_p(\beta;X,Y)\,\chi_e(\beta^{-1};X,\beta Y).
```

The symmetry corresponds to transposing the three diagrams. The proof does
not use this.

## 5. Expansions of the active factor

`ActiveExpansion p a` says that $A_{p,a}$ has a hook expansion of order
$p^2+1$ at all physical nodes. With Theorem 1 it gives the expansion of $G_T$
(`hook_mixedDifference_of_factorization_of_active`).

**Rank zero.** $A_{p,0}=U(1-D)$ is a product of $p^2+1$ binomials in
ordinary monomials. By Theorem 2 this also gives rank $p-1$.

**Rank one** (`activeExpansion_one`, in `Hook21Mixed`). The proof is the
balanced cone expansion of the L family, extended by Codex to every
$p\ge2$ (`bdd_hook_fan.md` and `bdd_hook_ribbons.md`, §4, unpublished,
`52e4bc7`). The active factor of rank one is a signed product of hook binomials
times a path series. The series is a finite sum over the cones of one generic
subdivision of a lattice path polytope and over the lattice representatives of
each cone (`Hook21BddRibbon`, `Hook21BddRibbonCone`). After the negative rays
are reversed, every term is a monomial with nonnegative exponents times
$p^2+1$ binomials (`UnionCorr.Zeta.HookFan.ConeSum.hookExpansion`). The
subdivision and the balance of each full cone are those of the proof for the
L family in [the nonnegativity note](hook_family_nonnegativity.md), §§4–6. The
proof of Conjecture 3 for the L family is due to GPT Astra 6.2. Mickler found
the form of $G_T$ in that family.

With Theorem 2 the two ranks give `activeExpansion_of_min_le_one`. Since
$a+b=p-1$, this covers every triple with at most four components.

## 6. Ranks at least two

The remaining case is `ActiveExpansionGeTwo`, the expansion of $A_{p,a}$ for
$2\le a\le b$. The first case is $p=5$ with $a=b=2$. It is not proved in Lean,
and no result for general hook inputs depends on it.

A written proof by GPT Astra 6.3 covers every rank (*Integral mixed
differences for every hook by a shelling of the circular complex*, Theorem 8,
unpublished, `6a9e64d`). It uses the variety $Z_{a,b}$ and the
[circular complex](circular_complex.md) $\Delta$ of the geometric proof in the
following steps.

1. A character identity writes $A_{p,a}$ as a signed Laurent monomial times
   the K-polynomial of $Z_{a,b}$.
2. The squarefree initial ideal of $Z_{a,b}$ gives the K-polynomial as a sum
   over the faces of $\Delta$.
3. A shelling partitions the faces into Boolean intervals.
4. Each interval contributes one monomial times $p^2+1$ binomials, and the
   monomial has nonnegative exponents.

The theorem `Circular.universalActiveExpansion_of_circular` deduces the
expansion from the combination of steps 1 and 2, `Circular.CircularFaceIdentity a b`,
and a shelling. The result has q, t and the shapes of the ribbons as
independent variables. Lean proves the shelling for all ranks
([circularShelling_holds](../../StanleyConj/HookRibbonIntervalPartitions.lean))
and step 4. It also proves step 2
([chainOrder_squarefreeInitial_holds](../../StanleyConj/HookRibbonNonnegativity.lean)).
The character identity of step 1 is not proved in Lean.

**The exponents in step 4** (`LeadingTerm.shift_nonneg_of_powerSeries`,
`activeFactor_lsPoint_mem`). For each variable w, send w to X in the Laurent
series ℚ((X)), t to 1/3 and every other variable to 1/2. At this point each
product of binomials is a power series with a positive constant term. Each
summand of $A_{p,a}$ is a product of factors $1-m$ or $(1-m)/(1-m')$ with
ordinary monomials $m$ and $m'$. So $A_{p,a}$ is a power series there. If some
exponent of w were negative, the coefficient of the least power of X in the sum
over the facets would be a positive rational and also zero.

## 7. Sources

- The factorization and the rank one expansion for hooks follow Codex,
  `bdd_hook_ribbons.md` and `bdd_hook_fan.md` (unpublished, 12 December 2026,
  `52e4bc7`). The path formula, the alternating sum by double Pieri sums, the
  factorization of the outside factor by cells, the exchange of ranks and the
  bound on the exponents were found for the Lean proof.
- The Pieri coefficients are those of Macdonald's book (§3). Lean proves them
  from `IsMacdonaldP`.
- The facet sum of the written proof agrees with $A_{p,a}$ at random residues
  modulo $2^{61}-1$, with all variables independent, for $(p,a)=(3,1)$,
  $(4,1)$, $(4,2)$, $(5,1)$, $(5,2)$, $(6,2)$ and $(6,3)$ (23 December 2026,
  unpublished script).
