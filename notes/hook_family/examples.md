# From Macdonald to Jack for the hook family

**What does the second parameter add?** Ben Dali and D’Adderio ask
for nonnegative integer coefficients of a polynomial in $\alpha,\gamma$.
Stanley asks for the same property of its constant term in $\gamma$.
This term is exactly the integral Jack pairing. For a fixed triple,
[simultaneous inversion](#what-the-jack-term-determines) also fixes
the coefficient of $\gamma$ from the Jack term. At $\gamma^2$ these
data alone no longer suffice in general.

Both results hold in this library when one input is $\nu=(2,1^k)$,
for every $k\ge 0$. Combining the Macdonald expansion at higher multiplicity
with Jack double Pieri gives a [proof of Stanley 8.3 without admissions](../../StanleyConj/Hook21Combined.lean). The [case table](#one-case-split-two-proofs)
compares the arguments by skew shape.

## Normalize before specializing

Let $T=(\mu,\nu;\lambda)$ and $N=|\lambda|=|\mu|+|\nu|$. If the
sizes disagree, both pairings vanish by homogeneity. Write $J_\rho$
for the integral form indexed by the partition $\rho$ in the
indicated scalar product. Define the Macdonald coefficient and the
normalized forms by

$$ G_{T}(q,t):=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t},\qquad 𝔍_\rho:=\frac{J_\rho}{(1-t)^{|\rho|}}. $$

[Ben Dali and D’Adderio, *Macdonald characters from a new formula for
Macdonald polynomials*, arXiv:2404.03904v2, (35)–(36) and Conjecture 3,
pp. 18–19](https://arxiv.org/pdf/2404.03904v2#page=19) use
$q=1+\alpha\gamma$ and $t=1+\gamma$. The three partitions have
$2\cdot N$ boxes altogether. Thus the total divisor is
$(1-t)^{2\cdot N}=\gamma^{2\cdot N}$. Write

$$ B_{T}(\alpha,\gamma):=\left.\langle 𝔍_\mu 𝔍_\nu,𝔍_\lambda\rangle_{q,t}\right|_{q=1+\alpha\gamma,\ t=1+\gamma}=\frac{G_{T}(1+\alpha\gamma,1+\gamma)}{\gamma^{2\cdot N}}. $$

For **every triple**, [`SymFun.bddPair_polynomial_with_jack_specialization`](../../StanleyConj/BddPairPolynomial.lean#L166)
proves that $B_{T}$ is a polynomial over $ℚ$ and that

$$ B_{T}(\alpha,0)=g_{\mu\nu;\lambda}(\alpha):=\langle J_\mu J_\nu,J_\lambda\rangle_\alpha. $$

In particular, the Jack pairing occurs at degree $2\cdot N$ in $\gamma$
in the **original** Macdonald coefficient and at degree zero in the **normalized**
coefficient. Setting $q=t=1$ before division would lose this coefficient
for $N>0$. The product coefficient in the integral Jack basis is
$g^\lambda_{\mu\nu}=g_{\mu\nu;\lambda}/j_\lambda$, where
$j_\lambda=\langle J_\lambda,J_\lambda\rangle_\alpha$.
[Stanley, *Some combinatorial properties of Jack symmetric functions*,
Adv. Math. 77 (1989), Conjecture 8.3, p. 110](https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf#page=35)
concerns the pairing before dividing by this squared norm.

| Claim | Polynomial required | Lean witness |
| --- | --- | --- |
| [Ben Dali–D’Adderio (BDD), Conjecture 3](../../StanleyConj/Hook21BddTarget.lean#L77) | $B_{T}\in ℕ[\alpha,\gamma]$ | [`SymFun.BddNonneg`](../../StanleyConj/BddNonneg.lean) uses `MvPolynomial (Fin 2) ℕ` |
| [Stanley, Conjecture 8.3](../../StanleyConj/Hook21Combined.lean) | $g_{\mu\nu;\lambda}\in ℕ[\alpha]$ | [`SymFun.NatPoly`](../../StanleyConj/NatPoly.lean) uses `Polynomial ℕ` |

Lean works in the rational function field with
$\alpha=(1-q)/(1-t)$ and $\gamma=t-1$. The two changes of variables
are inverse. In particular, the polynomial representing the normalized
coefficient is unique. In matching degree
[`SymFun.jack_nonneg_of_bdd`](../../StanleyConj/BddJackSpecialization.lean)
proves the implication from BDD to Stanley 8.3 by taking the constant term.
The independent Jack proof has [different assumptions](#proof-status-and-reading-order).

## Six hooks and four coefficients

Each [normalized Macdonald hook](../../StanleyConj/BddNonneg.lean)
has the form $D_{a,b}:=(1-q^a t^b)/(1-t)$. For a box of arm $A$
and leg $\ell$, the upper hook uses $(a,b)=(A+1,\ell)$ and the
lower hook uses $(a,b)=(A,\ell+1)$. Expanding two geometric sums gives

$$ D_{a,b}=\alpha\sum_{i=0}^{a-1}q^i+q^a\sum_{j=0}^{b-1}t^j,\qquad D_{a,b}(\alpha,0)=a\alpha+b. $$

Every summand has nonnegative coefficients after substitution. For
example, $D_{1,1}=\alpha+1+\alpha\gamma$. The Jack hook is $\alpha+1$.

Take $\mu=(1)$, $\nu=(2)$ and $\lambda=(2,1)$. The figure shows the
hook chosen at each box and its Jack limit. On the output these are the
hooks after multiplication by the norm, opposite to the hook choices of
the Stanley diagram.

![The six Macdonald factors and their normalized Jack limits](../../docs/six-hooks.svg)

Multiplying the six factors, then dividing by $\gamma^6$, gives

$$ G_{T}=(1-q)^2(1-t)^2(1-q^2)(1-qt^2). $$

$$ B_{T}=\alpha^3(2+\alpha\gamma)\bigl(\alpha+2+(1+2\alpha)\gamma+\alpha\gamma^2\bigr). $$

The two conjectures agree on the first entry of this table. BDD also
requires the other three entries to have nonnegative integer coefficients.

| Power of $\gamma$ | Coefficient in $B_{T}$ |
| --- | --- |
| 0 | $2\alpha^3(\alpha+2)=g_{(1),(2);(2,1)}$ |
| 1 | $\alpha^3(\alpha^2+6\alpha+2)$ |
| 2 | $\alpha^4(3+2\alpha)$ |
| 3 | $\alpha^5$ |

## What the Jack term determines

For **every matching triple**, simultaneous inversion determines the
coefficient of $\gamma$ from the constant term and the diagrams. This
section is a written deduction from Lean results. Neither hook proof
uses it.

Write $g_i:=[\alpha^i]g_{\mu\nu;\lambda}(\alpha)$ and
$h_i:=[\alpha^i\gamma]B_{T}(\alpha,\gamma)$ for $0\le i\le2N+1$.
Take $g_i=0$ outside the support, including $i=-1$. Let $A$ be
$N$ plus the sum of arm lengths in all three diagrams and let $B$
be $N$ plus the sum of leg lengths. Then

$$ 2h_i=(A-i+1)g_{i-1}+(B-2N+i)g_i. $$

Thus Stanley 8.3 for one triple gives the BDD signs through order one
for that triple. For the six hooks above, $N=3$, $A=5$, $B=4$ and
the only nonzero Jack coefficients are $g_3=4$ and $g_4=2$.
For instance $2h_4=2\cdot4+2\cdot2=12$. The formula gives
$h_3=2$, $h_4=6$, $h_5=1$, as in the table.

**Why the formula holds.** Macdonald, *Symmetric Functions and Hall
Polynomials*, 2nd ed. (1995), [VI (8.5), p. 353](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=364)
gives the factor for each integral form under inversion.
[VI (2.3), p. 309](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=320)
gives the factor $(t/q)^N$ for the scalar product in degree $N$.
Combining these gives the identity in
[`SymFun.macPair_map_inversion`](../../StanleyConj/WeightZero.lean#L86),

$$ G_{T}(q,t)=q^At^B G_{T}(q^{-1},t^{-1}). $$

Since [`SymFun.macPair_integral`](../../StanleyConj/MacPairIntegral.lean#L256)
gives an integer polynomial, the identity bounds the two degrees
by $A,B$. Put $C_{ij}:=[X^iY^j]G_{T}(1+X,1+Y)$. Substitution sends
$X^iY^j$ to $\alpha^i\gamma^{i+j}$ before division, so $C_{ij}=0$
for $i+j<2N$, $C_{i,2N-i}=g_i$ and $C_{i,2N+1-i}=h_i$. Inversion gives

$$ G_{T}(1+X,1+Y)=\sum_{i,j}C_{ij}(-X)^i(-Y)^j(1+X)^{A-i}(1+Y)^{B-j}. $$

At $X^iY^{2N+1-i}$ the right side contributes $-h_i$ from
degree $2N+1$. From degree $2N$ it contributes the two terms
in the formula, by taking a single $X$ or $Y$ from the last two
factors. Both multipliers are nonnegative whenever the corresponding
$g$ coefficient is nonzero, by the degree bounds. This proves the
sign implication. Integrality follows directly from $h_i=C_{i,2N+1-i}$.

**Why the quadratic term needs more.** For the triple
$\mu=\nu=(2,1)$, $\lambda=(3,2,1)$ we have $N=6$ and $A=B=12$.
Consider the auxiliary polynomial

$$ D(q,t):=q^2t^2(q-1)^6(t-1)^6(q-t)^2. $$

It obeys the same inversion identity and vanishes on $q=t$.
Adding any integer multiple of $D$ to $G_{T}$ would preserve these
constraints and the first two normalized coefficients, since

$$ \gamma^{-12}D(1+\alpha\gamma,1+\gamma)=\gamma^2\alpha^6(\alpha-1)^2(1+\alpha\gamma)^2(1+\gamma)^2. $$

Each copy decreases the coefficient of $\alpha^7\gamma^2$ by two.
The modified polynomial tests the limits of this argument. The
[Macdonald proof](#how-the-macdonald-proof-controls-the-higher-coefficients)
establishes the signs for the actual Macdonald coefficient.

To check both examples in the power-sum basis, run
`sage -python -B scripts/check_bdd_hook_comparison.py`.
The [script](../../scripts/check_bdd_hook_comparison.py) also checks the
six factors and all four rows of the coefficient table.

## One case split, two proofs

Let $c=c^\lambda_{\mu\nu}$ be the Schur Littlewood–Richardson
coefficient. A vertical strip adds at most one box in each row.
Call a column *active* if it contains an added box. On a vertical
strip of $k+2$ boxes in $n$ active columns, the Schur double Pieri
rule gives $n$ choices for the last box and subtracts one column term.
Hence $c=n-1$. [`Hook21.one_lt_lrCoeff_hook21_iff`](../../StanleyConj/Hook21Schur.lean)
proves that $c>1$ occurs exactly on such strips with $n\ge 3$.
Lean calls this condition `LShaped`.

| Shape of $\lambda/\mu$ | $c$ | [Macdonald proof](../../StanleyConj/Hook21BddTarget.lean) | [Independent Jack proof](../../StanleyConj/Hook21Target.lean) |
| --- | --- | --- | --- |
| Vertical strip in one column | 0 | Vanishing | Pieri cancellation |
| Vertical strip in two columns | 1 | One Stanley diagram | [Cancel Pieri denominators against hooks](../../StanleyConj/Hook21TwoCol.lean) |
| Vertical strip in at least three columns | $n-1$ | Disjoint lattice sums | Signed multidegree |
| One horizontal domino and a box in each of $k$ other rows | 1 | One Stanley diagram | [Switch hook states](../../StanleyConj/Hook21Domino.lean) |
| All other cases | 0 | Vanishing | [No Pieri term](../../StanleyConj/Hook21Zero.lean) |

In the first four rows, $\mu\subseteq\lambda$ and the skew shape has $k+2$ boxes.
For $\mu=\nu=(2,1)$ the outputs $(2,1,1,1,1)$, $(2,2,1,1)$, $(3,2,1)$,
$(4,2)$ and $(5,1)$ are examples of the five rows, with $c=0,1,2,1,0$. At $c\le 1$, the
[Macdonald argument](../../StanleyConj/BddSmallMultiplicity.lean)
applies to arbitrary inputs. At $c>1$ both proofs use the hook shape.

For $c>1$, the path on the left followed by the dotted arrow proves
Jack nonnegativity without admissions. The path on the right gives the
independent geometric argument.

```mermaid
flowchart TD
    S["Vertical strip in at least three columns"]
    S --> M["Macdonald double Pieri formula"]
    S --> J["Jack fixed-point formula"]
    M --> H["Window as a rational path series"]
    J --> C["Window as a signed multidegree"]
    H --> F["Partition lattice points and balance signs"]
    C --> D["Add top-dimensional components"]
    F --> B["Nonnegative coefficients in α and γ"]
    D --> A["Nonnegative coefficients in α"]
    B -.->|Set γ = 0| A
```

## Why the multidegree is enough for Jack

At $c>1$, the [Jack link](../../StanleyConj/ZetaTarget.lean) factors the
pairing into exterior hooks, observer hooks and the window contribution.

$$ g_{\mu\nu;\lambda}=F_{T}^{J}\cdot 𝒪^{J}\cdot P_{C},\qquad C:=n-1. $$

The first two factors are products of linear hooks. The third,
[`PCat`](../../StanleyConj/ZetaLink.lean), evaluates the signed multidegree
of the window at the strip weights. For a homogeneous prime ideal with
a positive grading and a chamber separating the two signs,
[`Geo.degeneration_nonneg`](../../StanleyConj/GeoDegeneration.lean)
uses bounds $d_+,d_-$ on the dimensions of the positive and
negative coordinate sections. The whole variety has dimension
$d_++d_-$. In a monomial degeneration, each top-dimensional
component must therefore have exactly $d_+$ free positive coordinates
and $d_-$ free negative coordinates. The multidegree adds their contributions
with positive integer multiplicities.

For this window [`Geo.classP_nonneg`](../../StanleyConj/GeoTheorem1.lean)
gives $\binom{n+1}{2}-1$ factors from positive coordinates and
$\binom{n}{2}+2$ from negative coordinates in each product.
After the sign correction all $n^2+1$ factors give nonnegative linear
hooks. This proves the Jack sign.

### What changes in the full numerator

An intersection can have too small a dimension to affect the multidegree
and still change higher coefficients of a $K$-polynomial. For an
illustration, take complementary coordinate planes $L,M$ in affine
four-space with all four coordinates of weight $t$. They meet at the
origin. The exact sequence for their union subtracts the Hilbert series
of the origin once. Multiplying by the common denominator gives

$$ 𝒦(L\cup M)=(1-t)^4\left(\frac{2}{(1-t)^2}-1\right)=2(1-t)^2-(1-t)^4. $$

After division by $(1-t)^2$ and substitution $t=1+\gamma$ the result
is $2-\gamma^2$. The two components give the correct constant term 2.
The intersection gives the negative quadratic coefficient. This
reducible example illustrates the limitation of the additivity argument.
The example lies outside the hook family.

## How the Macdonald proof controls the higher coefficients

**1. Separate the physical hooks.** The [double Pieri calculation](double_pieri.md)
gives an exact identity in $q,t$ on the same vertical strips.

$$ G_{T}=\underbrace{F_{T}^{\mathrm{Mac}}\cdot 𝒪^{\mathrm{Mac}}}_{\text{outside product}}\ \underbrace{U_{\mathrm{res}}\cdot G^{\mathrm{act}}_{*,n-1}}_{P^{\mathrm{Mac}}},\qquad U_{\mathrm{res}}:=-(t/q)^{-(n-1)}. $$

Here $F_{T}^{\mathrm{Mac}}$ is the exterior factor and
$𝒪^{\mathrm{Mac}}$ is the observer factor. Together they contain
$2\cdot N-n^2-1$ physical hooks. [`macPair_hook21_eq_window`](../../StanleyConj/Hook21BddResidue.lean)
uses their combined value `outsideProduct`. This avoids a separate
reassignment of physical boxes in `MacLink`. The residual unit $U_{\mathrm{res}}$
and the active factor $G^{\mathrm{act}}_{*,n-1}$ stay together as `PMacF`.
The proof establishes positivity for their normalized product.

**2. Count every lattice point once.** Put $m=n-1$. The
[labels of the path series](hook_family_nonnegativity.md#2-the-rational-function-to-expand)
form an index set $ℒ$ of size $n^2+1+2\cdot m$. After physical
substitution, each label $z$ has a monomial $h_z=q^{a_z}t^{b_z}$
with nonnegative exponents. Its character $\chi_z$ is $h_z$ for a
positive label and $h_z^{-1}$ for a negative label. In Lean's
ordinary hook convention [`PMacF_eq_pathSeries`](../../StanleyConj/Hook21BddLabels.lean)
gives

$$ P^{\mathrm{Mac}}=(-1)^m\left(\prod_{z\in ℒ}(1-h_z)\right)H. $$

The [path calculation](hook_family_nonnegativity.md#3-an-identity-on-a-path)
identifies $H$ with a sum over lattice points. The two exponents
in a lattice point's weight are linear on each cone of a subdivision. The
[partition](../../StanleyConj/Hook21BddPartition.lean) uses a generic
displacement to assign a point on a shared face to exactly one cone.
Write $F$ for the labels of the rays of a full-dimensional cone.
Summing along its rays gives terms of the form

$$ \frac{q^A t^B}{\prod_{z\in F}(1-\chi_z)}. $$

Here $A,B$ are the integer exponents of a lattice representative in a half-open
parallelepiped. There may be several representatives per cone. This
partition avoids any subtraction for overlaps.

**3. Check signs and exponents separately.** Each full support has
$2\cdot m$ labels. The [balance lemma](../../StanleyConj/Hook21BddBalance.lean)
gives $m$ of each sign. For each reversed label the identity

$$ 1-h_z=-h_z(1-h_z^{-1}) $$

cancels a denominator and contributes one minus sign. These $m$
signs cancel the common $(-1)^m$. The remaining factors $h_z$
correct the potentially negative powers in $q^A t^B$. For a
representative with coordinates $0\le u_z\le1$, let $F_+$ and
$F_-$ denote the positive and negative labels in $F$, respectively.
The corrected exponent vector is

$$ (A',B')=\sum_{z\in F_+}u_z(a_z,b_z)+\sum_{z\in F_-}(1-u_z)(a_z,b_z). $$

The bounds give nonnegativity. [The integral lift](../../StanleyConj/Hook21BddMonomial.lean)
gives integrality even when the coordinates $u_z$ are fractional.
[`cone_term`](../../StanleyConj/Hook21BddFan.lean) therefore reduces each
normalized window summand to

$$ q^{A'}t^{B'}\prod_{z\notin F}D_{a_z,b_z}. $$

All factors belong to $ℕ[\alpha,\gamma]$. The $n^2+1$
binomials outside the support and the $2\cdot N-n^2-1$ physical hooks
account for exactly $2\cdot N$ factors of $1-t$ in the normalization.
At $\gamma=0$ the monomial becomes 1 and every binomial becomes a
linear Jack hook. This recovers the Jack pairing after summing.
The argument does not identify individual cones with geometric
components or require a Stanley diagram for every summand.

### The first higher multiplicity

Take $\mu=\nu=(2,1)$ and $\lambda=(3,2,1)$, a vertical strip in three
columns. Here
$N=6$, $n=3$ and $c=m=2$.

* The Macdonald calculation starts with 14 labels. Each support
  uses four, two of each sign. This leaves ten normalized window
  binomials. Two more physical hooks give twelve in all.
* The Jack multidegree has five factors of each sign before the
  sign correction. These give ten linear window factors, plus
  two physical hooks outside.

The counts refer to different sets. Macdonald balance counts the
four **denominator labels**. The Jack calculation counts the ten
**window factors**. The agreement of the total degrees alone would
say nothing about the corrected monomials or the higher powers of
$\gamma$.

## Proof status and reading order

The table lists the transitive `sorry` dependencies of the Macdonald
proof and the independent Jack proof by Schur multiplicity $c$.

| Schur multiplicity | Macdonald | Independent Jack |
| --- | --- | --- |
| $c\le 1$ | [Five cited results](../progress/bdd_hook21.md#proof-dependencies-and-checks) in the geometric argument | No admissions |
| $c>1$ | [No admissions](../../StanleyConj/Hook21BddTarget.lean#L60) | [Three published results, each with local arguments](#published-inputs-of-the-independent-jack-proof) |

The [second Jack proof](../../StanleyConj/Hook21Combined.lean) combines the
two entries with no admissions. It uses the direct Jack calculation when
$c\le 1$ and specializes the Macdonald expansion when $c>1$. Lean checks
this theorem and the independent geometric proof separately.

The theorem without admissions is `UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds`
in `Hook21Combined`. The independent geometric proof is
`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_geometric_window`
in `Hook21Target`. The three-column statement has the same pair of names with
`at_l_shaped_triples` in place of `for_nu_eq_2_1k`, in `Hook21Combined` and `ZetaTarget`. Before
the renaming of 17 December 2026, `…_holds` was the geometric proof, and the proof without admissions
was `…_of_bdd_and_pieri` and `…_at_l_shaped_triples_of_bdd`.

For the full Macdonald proof, read [the Pieri calculation](double_pieri.md)
and then the [path and balance proof map](hook_family_nonnegativity.md#lean-proof-map).
The Pieri guide uses $k$ for the hook **size**. Its $k$ is $k+2$ in
this guide and in Lean. For the independent Jack proof, start with
[the five cases](../../StanleyConj/Hook21Target.lean), then follow the
[window link](../../StanleyConj/ZetaTarget.lean). The
[dependency snapshot](../../scripts/highlights.expected) records the
assumptions checked by Lean.

### Published inputs of the independent Jack proof

The independent Jack proof has three admissions, all in the case $c>1$. None assumes a case of
Conjecture 8.3. Each is a published result in a translation that uses arguments from our notes.

* [Nested pairs in two charts](../../StanleyConj/WGANested.lean). Gangopadhyay, Rasul and Sebastian
  [prove irreducibility for a smooth projective surface](https://arxiv.org/pdf/2209.09003v2#page=8)
  in Theorem 3.8. The window germ note, Proposition 5.2, restricts to pairs supported in the
  affine plane. [Haiman's Proposition 2.1](https://math.berkeley.edu/~mhaiman/ftp/hilb-qtcat/discrete-math.pdf#page=6)
  gives the charts in which irreducibility becomes primeness of the vanishing ideal.
* [Product of stratum classes](../../StanleyConj/UnionJackTheorem.lean). Costello and Grojnowski
  [state the Fock space product](https://arxiv.org/pdf/math/0310189v1#page=18) in Theorems 6.1.1–6.1.2.
  Mozgovoy uses its equivariant form on Nakajima monomials in the
  [proof of Theorem 1.4](https://arxiv.org/pdf/2612.06115v1#page=8). The union note, Theorem A.2,
  proves the binomial formula for stratum closures. Lean admits its fixed-point restrictions.
* [Jack fixed-point formula](../../StanleyConj/UnionJackTheorem.lean).
  Nakajima gives the monic and integral forms in [Theorem 3.18 and the discussion after
  Corollary 3.20](https://arxiv.org/pdf/1401.6782v1#page=21). Proposition A.5 and Theorem A.6
  of the union note identify Nakajima's map, after exchanging the coordinate weights, with the
  library's map from symmetric functions to classes (`psiMap`) composed with the twist
  $`p_k\mapsto\alpha\,p_k`$.

The proof also uses additivity and positivity of
[multidegrees](../../StanleyConj/GeoExternal.lean), which are
[Theorems 1.7.1 and D](https://arxiv.org/pdf/math/0110058v3#page=17) of Knutson and Miller. Lean
proves the forms needed here in
[`GeoMultidegreeProofs.lean`](../../StanleyConj/GeoMultidegreeProofs.lean). A homogeneous ideal has
the same multidegree as its monomial initial ideal. The proof of positivity splits a monomial ideal
$M$ into $M+(x)$ and $(M:x)$ until only ideals generated by variables remain. The multidegree of
such an ideal is a product of weights. Lean also proves the
[commutative algebra of the charts](../grojnowski_union/affine_calculations.md#commutative-algebra-from-the-stacks-project).

### Lean modules whose names begin with `Hook21`

Several groups of Lean modules begin with `Hook21` and do different jobs. The table says
which proof each group belongs to. It was computed from the import lines of `main` at
`faf321b` (17 December 2026): a module belongs to a proof when the module that proves that
proof's theorem imports it, directly or through other modules. The four `Hook21Core*` modules
added since by the core formula work were checked on the same rule on the branch of PR #55 at
`3337f5d` (18 December 2026).

| Modules | Content | Imported by |
| --- | --- | --- |
| `Hook21Pieri`, `Hook21TwoCol` | The Jack double Pieri formula and the two-column case with $c_T=1$ | the independent Jack proof and the Macdonald proof |
| `Hook21Zero`, `Hook21Domino`, `Hook21Target` | The one-column and vanishing cases, the horizontal domino, and the independent Jack proof of Conjecture 8.3 | the independent Jack proof only |
| `Hook21Schur`, `Hook21MacBox`, `Hook21MacDefs`, `Hook21MacFamily`, `Hook21MacPieri` | Schur multiplicities and the Macdonald form of double Pieri | the Macdonald proof |
| `Hook21Bdd*` (51 modules, declarations in `UnionCorr.Zeta` and its sub-namespace `HookFan`, and in `UnionCorr.Hook21Mac`) | The balanced window expansion and the Macdonald proof of Ben Dali and D’Adderio’s Conjecture 3 | the Macdonald proof. `Hook21BddSupport` is the one module `Hook21BddTarget` does not import |
| `Hook21Combined` | Conjecture 8.3 for $\nu=(2,1^k)$ without admissions | imports both proofs |
| `Hook21MacKAux`, `Hook21MacKChain`, `Hook21MacKLink` | The $K$-theoretic Macdonald form of `jackLink`, described in [the equivariant Macdonald coefficient](../geometric_symmetries/equivariant_macdonald.md) | neither proof |
| `Hook21CoreObserver`, `Hook21CoreFormula` | The observer factor of the core at the zeta characters, and the core formula for $\nu=(2,1^k)$ from the explicit hypothesis `CoreEquivariantK n`, described in [the equivariant Macdonald coefficient](../geometric_symmetries/equivariant_macdonald.md) | neither proof |
| `Hook21CoreChain`, `Hook21CoreGrading` | The chain of tangent-cone isomorphisms at the core, and a grading at the core that proves `CoreEquivariantK n` for every n ≥ 3. With it Lean states the core formula with no hypothesis on the core (`UnionCorr.Zeta.coreFormula_exists`), described in [the equivariant Macdonald coefficient](../geometric_symmetries/equivariant_macdonald.md) | neither proof |
| `Hook21Flow*` (23 modules, declarations in `MacdonaldFlow.Hook`) | The flow polytope of the hook, described in the [flow polytope notes](../inprogress/macdonald_flow_polytope/progress.md). These modules take the hook as the first input $\mu$, where the proofs above take it as $\nu$ | neither proof |
