# The K-theoretic Grojnowski union theorem

**This is Grojnowski's result, not ours.** Grojnowski announced the union theorem in 1996
(Math. Res. Lett. 3, §3, Theorems 2 and 7). The theorem below is its form in the equivariant
K-theory of the Hilbert schemes of the plane, which his cohomological statement strongly
suggests. We do not claim it. See
[Grojnowski's theorem and the K-theoretic version](#grojnowskis-theorem-and-the-k-theoretic-version).

**Proved in Lean, up to two theorems of Haiman.** The union correspondence note (Mickler,
unpublished, `union_correspondence_note.tex` in the private research repository, commit
`a0b4982`, 9 December 2026; *the note* below) writes down the
K-theoretic form in Appendix C, where it is called Statement F_K, and gives a proof in
Appendix F, Theorem F.2. The Lean theorem is
[`UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`](../../StanleyConj/UnionFKTheorem.lean#L108).

## The statement

Write $H_n$ for the Hilbert scheme of $n$ points of $ℂ^2$. The torus
$(ℂ^\times)^2$ scales the coordinates $x$ and $y$. Write $u$ and $v$ for the characters of
the coordinate functions $x$ and $y$, and $\epsilon_1$ and $\epsilon_2$ for the
corresponding weights. The formulas below use $q=u$ and $t=v^{-1}$. The fixed points of the
torus on $H_n$ are the monomial ideals $I_\rho$, one for each partition $\rho$ of $n$, where
$I_\rho$ is spanned by the monomials $x^{j-1}y^{i-1}$ such that $(i,j)$ is not a box of
$\rho$. Here $(i,j)$ is the box in row $i$ and column $j$, with rows counted upwards. For
$r,s\ge 0$ the **union correspondence**

$$ 𝔏_{r,s}\subset H_r\times H_s\times H_{r+s} $$

is the closure of the set of triples $(Z_1,Z_2,Z_1\cup Z_2)$ with $Z_1$ and $Z_2$ disjoint.
In terms of ideals, these are the triples $(I_1,I_2,I_1\cap I_2)$ with
$I_1+I_2=ℂ[x,y]$. Fix a triple $T=(\mu,\nu;\lambda)$ of partitions with
$N=|\mu|+|\nu|=|\lambda|$, a *matching triple*, and write $I_{T}$ for the fixed point
$(I_\mu,I_\nu,I_\lambda)$.

**Classes.** A class is a finitely supported function on partitions with values in
$ℚ(q,t)$. By localization, an element of the localized torus-equivariant K-theory of the
Hilbert schemes $H_n$ is determined by its restrictions to the fixed points $I_\rho$, which
form such a function. For a box $b$ write $a(b)$ and $\ell(b)$ for its arm and leg. The
cotangent Euler factor at $I_\rho$ ([`eulerK`](../../StanleyConj/UnionFK.lean#L57)) is

```math
E_\rho:=\prod_{b\in\rho}\bigl(1-q^{-(a(b)+1)}t^{-\ell(b)}\bigr)\bigl(1-q^{a(b)}t^{\ell(b)+1}\bigr),
```

the restriction to $I_\rho$ of the class of the skyscraper sheaf of $I_\rho$. The class
$\delta_\rho$ of the point $I_\rho$ ([`fixedClassK`](../../StanleyConj/UnionFK.lean#L83))
has the value $E_\rho$ at $\rho$ and zero elsewhere.

**Convolution.** Let $V_{T}$ be the tangent space of $H_{|\mu|}\times H_{|\nu|}\times H_N$
at $I_{T}$, and $`\mathrm{TC}_{T}\subset V_{T}`$ the tangent cone of $𝔏$ at
$I_{T}$. Write $K^\vee_{T}$ for the K-polynomial of $`\mathrm{TC}_{T}`$ divided by that of
$V_{T}$, both computed in the affine space of Haiman's chart coordinates at $I_T$
([Step 4](#4-the-ambient-denominator-in-lean)) and evaluated at $u=q$, $v=t^{-1}$
([`corrRestrK`](../../StanleyConj/UnionFK.lean#L69)). Off $𝔏$ the cone is empty and
$K^\vee_{T}=0$, and $K^\vee_{(\mu,\nu;\lambda)}:=0$ when $|\mu|+|\nu|\ne|\lambda|$. The convolution
$a\star b$ ([`corrProdK`](../../StanleyConj/UnionFK.lean#L76)) is the localization formula,
equation (C.4) of the note, for pulling $a$ and $b$ back to $𝔏$ and pushing the
product forward to $H_N$,

```math
(a\star b)(\lambda)=\sum_{\mu,\nu}\left(\frac tq\right)^N K^\vee_{(\mu,\nu;\lambda)}\,\frac{a(\mu)\,b(\nu)}{E_\mu E_\nu},
```

where $N=|\lambda|$.

The kernel of this convolution is $e^{-N\beta}[𝒪_{𝔏}]^\vee$, the dual of
the structure sheaf of $𝔏$ twisted by the character $e^{-N\beta}$, where $\beta$
is the sum of the two weights of the torus.

**The fixed-point map.** Let $J_\rho$ be Macdonald's integral form and let $A(\rho)$ and
$L(\rho)$ be the sums of the arm lengths and of the leg lengths of the boxes of $\rho$.
These are $n(\rho')$ and $n(\rho)$ in Macdonald's notation. The map $\iota$
([`toSymK`](../../StanleyConj/UnionFK.lean#L89)) sends $\delta_\rho$ to
$`n_\rho\,J_\rho`$, where

$$ n_\rho:=(-1)^{|\rho|}q^{-A(\rho)}t^{-|\rho|}. $$

Composed with the substitution $p_k\mapsto p_k/(1-t^{-k})$, it is Haiman's identification
of the fixed-point classes with modified Macdonald polynomials (Lemma C.1 of the note).

**Theorem (Grojnowski, in K-theory).** For all classes $a$ and $b$,

```math
\iota(a\star b)=\iota(a)\,\iota(b).
```

In words, under Haiman's identification the multiplication of symmetric functions is
induced by the dual structure sheaf of the union correspondence.

## Grojnowski's theorem and the K-theoretic version

Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex operators*,
Math. Res. Lett. 3 (1996), 275–291 ([arXiv:alg-geom/9506020](https://arxiv.org/abs/alg-geom/9506020)),
§3, defines the union correspondence for a smooth projective surface $X$ and states that it
is Lagrangian (Lemma 1). Its class defines a product on $\bigoplus_n H(\mathrm{Hilb}^n X)$
for any of the "reasonable" cohomology theories of his §2, a list that includes ordinary
cohomology and topological K-theory. Theorem 2 (pp. 282–283) states that this product and
the dual coproduct make the sum a commutative and cocommutative Hopf algebra. The remark
after it proposes to prove this on the symmetric product stacks, whose theory is
essentially the $S_n$-equivariant K-theory of $X^n$, and footnote 3 states the
corresponding Fock space structure on $\bigoplus_n K_{S_n}(X^n)$. The identification with a
Fock space, and so with symmetric functions, is stated only in cohomology (Proposition 6 and
Theorem 7, p. 285, with middle-degree Borel–Moore homology when $X$ is affine). The paper is
an announcement. It gives no proofs, and no longer version has been found.

**Why this correspondence.** Since the work on the pivot congruences (Mickler, *Congruences
of shifted Jack Littlewood–Richardson coefficients*,
[arXiv:2606.17822v3](https://arxiv.org/abs/2606.17822v3)) we had imagined some kind of union
correspondence behind the Littlewood–Richardson coefficients. On 6 December 2026,
in a conversation with Claude, we took up Grojnowski's correspondence, and his theorem made
it the most likely candidate. Since its class induces the product of symmetric functions,
each coefficient should be an invariant of the correspondence at the torus-fixed point of
its triple. The guide describes this in
[How the geometry was found](../../HIGHLIGHTS.md#how-the-geometry-was-found).

The cohomological statement is repeated without proof by Lehn
([arXiv:math/9803091](https://arxiv.org/abs/math/9803091), Introduction, p. 2), by Costello
and Grojnowski ([arXiv:math/0310189v1](https://arxiv.org/abs/math/0310189v1), §6.1,
Theorems 6.1.1–6.1.2, credited to Grojnowski), and by Mozgovoy
([arXiv:2612.06115v1](https://arxiv.org/abs/2612.06115v1), proof of Theorem 1.4, p. 8), who
uses the equivariant form $p_\lambda\star p_\mu=p_{\lambda\cup\mu}$ on Nakajima monomials
and cites Grojnowski §3.

**The Grojnowski union theorem.** For the plane, in equivariant cohomology, with the
fixed-point classes identified with Jack polynomials, Grojnowski's product statement is
Statement F of the union note. We call it the Grojnowski union theorem. In Lean it is
[`UnionCorr.statementF`](../../StanleyConj/UnionJackTheorem.lean), deduced from Claim K by
[the Jack limit](#the-jack-limit). It is equivalent to the Jack equality
[`UnionCorr.unionJack`](../../StanleyConj/UnionJackTheorem.lean),
$`g_{\mu\nu;\lambda}=(-1)^N[\mathrm{TC}_{T}]`$, where
$`[\mathrm{TC}_{T}]`$ is the multidegree of the tangent cone, its equivariant cohomology class
written in $\epsilon_1$ and $\epsilon_2$, evaluated at $(\epsilon_1,\epsilon_2)=(\alpha,-1)$.

Appendix A of the note proves Statement F in another way, from two inputs. The first is the
product formula for strata. For a partition $d$ with $d_k$ parts equal to $k$, let $`𝔑_d`$ be the
closure of the locus in $`H_{|d|}`$ of subschemes whose support has multiplicities $d$. Theorem A.2
of the note proves

```math
[𝔑_d]\star[𝔑_e]=\prod_k\binom{d_k+e_k}{d_k}\,[𝔑_{d+e}].
```

Costello and Grojnowski (arXiv:math/0310189v1, Theorem 6.1.2) state the corresponding Fock space
product. The formula says that the map $\Psi$ from symmetric functions to classes given by
$`\Psi(p_d)=\prod_k d_k!\,[𝔑_d]`$ is multiplicative. The second input is Nakajima's fixed-point
formula for Jack polynomials (arXiv:1401.6782v1, Theorem 3.18), which Theorem A.6 of the note
translates into a formula for $\Psi$. Neither input is proved in Lean. They are stated there, and
Lean proves the following deductions with the inputs as hypotheses. None has an admitted input.

| Statement | Lean declaration in `UnionCorr` |
| --- | --- |
| The product formula for strata (input) | [`costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes`](../../StanleyConj/UnionPsi.lean) |
| The fixed-point formula for $\Psi$ (input) | [`nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi`](../../StanleyConj/UnionPsi.lean) |
| $\Psi$ is multiplicative, from the first input | [`statementFPsi_of_GrojnowskiProduct`](../../StanleyConj/UnionPsiProofs.lean) |
| Statement F, from both inputs | [`statementF_of_GrojnowskiProduct`](../../StanleyConj/UnionPsiProofs.lean) |
| The Jack equality, from both inputs and $`[V_{T}]\ne 0`$ | [`unionJack_of_GrojnowskiProduct`](../../StanleyConj/UnionPsiProofs.lean) |

The docstrings of the two inputs compare them with the published results.

The Lean statement records classes by their restrictions to the fixed points. That the
restriction of the class of $𝔏$ to $I_T$ is the class of $`\mathrm{TC}_{T}`$ in $V_T$ is
property (C4) of the note. It is Anderson and Fulton, *Equivariant Cohomology in Algebraic
Geometry*, Cambridge Stud. Adv. Math. 210, Cambridge University Press, 2024, §17.4,
Proposition 4.1, proved there by the deformation to the normal cone. It applies because
$`H_{|\mu|}\times H_{|\nu|}\times H_N`$ is smooth and its tangent weights at $I_T$ are nonzero.
The proposition was read in the authors' draft of 31 August 2021, p. 339. The pivot congruences
of the note's appendix use the K-theoretic form of (C4), for which no published proof at these
points was found; the docstring of
[`UnionCorr.wallConeK_pivot_of_edge`](../../StanleyConj/UnionMacWalls.lean#L303) gives the
status.

No proof of the equivariant Grojnowski union theorem for the plane has been found in print.
The nearest proved
result found is in Chávez Sarmiento, *The Hilbert–Chow algebra of a proper surface and
Grojnowski calculus*, Harvard doctoral dissertation (2024). For the Chow groups of the
Hilbert schemes of a proper surface, without a torus action, it proves that the union
product is associative, commutative and unital (Theorem 2.3.1), and that the classes
attached to a curve give a ring homomorphism from symmetric functions (Theorem 3.4.2).

**K-theory.** Taken literally, Grojnowski's Theorem 2 makes the topological K-theory of the
Hilbert schemes of a projective surface a Hopf algebra through the union correspondence. It
says nothing about equivariant K-theory of the Hilbert schemes of the plane or about
Macdonald polynomials, and it does not identify the product with multiplication of
symmetric functions. Haiman identifies the equivariant K-theory of each $H_n$ with the
symmetric functions of degree $n$, sending the class of $I_\mu$ to the modified Macdonald
polynomial, one $n$ at a time and with no product between different $n$ (Haiman,
*Combinatorics, symmetric functions and Hilbert schemes*, Current Developments in
Mathematics 2002, §5.4.3).

On the symmetric product side the product is induction from $S_r\times S_s$ to
$S_{r+s}$, as in Grojnowski's footnote 3. Wang ([arXiv:math/9907151](https://arxiv.org/abs/math/9907151))
and Krug ([arXiv:1501.07253](https://arxiv.org/abs/1501.07253)) prove this structure there.
Moving it to the Hilbert schemes needs the kernel of the induction functor under the
equivalence of Bridgeland, King and Reid and Haiman. That kernel is described as unknown or
open by Wang ([arXiv:math/9912104](https://arxiv.org/abs/math/9912104), Remark 14), by
Cautis and Licata ([arXiv:1009.5147](https://arxiv.org/abs/1009.5147), §8.2, when both
factors have more than one point), and by Krug ([arXiv:1405.1006](https://arxiv.org/abs/1405.1006),
§1.3, and [arXiv:1612.04348](https://arxiv.org/abs/1612.04348), Remark 3.12). The case $s=1$
is in print in K-theory, with other normalizations (Schiffmann and Vasserot, arXiv:0905.2555,
Lemma 4.3 and Corollary 4.4; Feigin and Tsymbaliuk, arXiv:0904.1679, Lemma 6.5).
Multiplication by a power sum is realized through flag correspondences (Neguț,
arXiv:1209.4242) and through the elliptic Hall algebra (Schiffmann and Vasserot,
Proposition 4.10), not through the union correspondence. Zhou
([arXiv:1803.06080](https://arxiv.org/abs/1803.06080), Problem 4, pp. 55–56) expects a
quantized form of the work of Costello and Grojnowski to describe the equivariant K-theory
of the Hilbert schemes of the plane.

Theorem F.1 of the union note identifies the kernel of the restriction functor with the
structure sheaf of $𝔏_{r,s}$ and shows that $𝔏_{r,s}$ is Cohen–Macaulay.
Theorem F.2 deduces the K-theoretic statement above by passing to adjoints.

**Credit.** The theorem is Grojnowski's. His cohomological statement strongly suggests the
K-theoretic form, and we do not claim the result. The only fact recorded here is
bibliographic: as far as the searches below found, the union note is the first place where
the K-theoretic form, the identification of the union product in equivariant K-theory with
multiplication of symmetric functions, is written down. The name records that the result is
Grojnowski's.

**Searches.** Searches on 6, 9 and 13 December 2026 covered the arXiv, forward citations of
Grojnowski's paper, of Costello and Grojnowski and of Cautis and Licata (through Semantic
Scholar), and web searches. Grojnowski's Theorem 2, the remark after it and footnote 3 were
checked in the text on 13 December, and §3 with Lemma 1 on 6 December. The other locations
are as reported by an automated literature search and were not checked by us. Not
consulted: Nakajima, *Lectures on Hilbert schemes of points on surfaces* (1999),
Chapters 8–9, and Qin's book (AMS Surveys 228), of which only a review was read.

## From the theorem to Claim K

Write $`G_{T}:=\langle J_\mu\,J_\nu,J_\lambda\rangle_{q,t}`$ for the Macdonald coefficient.
**Claim K** is the formula for $G_{T}$ at a point of the correspondence,

```math
\boxed{G_{T}=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}\,K^\vee_{T}}
```

and off the correspondence $G_{T}=0$. The deduction below is Proposition C.2,
(i) ⇒ (ii) ⇒ (iii), p. 36, of the note. It needs only the theorem on two fixed classes,
orthogonality and the norm formula. Lean proves that the theorem is equivalent to Claim K at
all matching triples, proves Claim K directly, and deduces the theorem by the implication
(iii) ⇒ (i) ([How the theorem is proved](#how-the-theorem-is-proved)).

### 1. Evaluate the product on two fixed classes

In the convolution formula only the pair $(\mu,\nu)$ contributes. The values of the two
fixed classes cancel both input Euler factors.

```math
(\delta_\mu\star\delta_\nu)(\lambda)=\left(\frac tq\right)^N K^\vee_{T}\,\frac{E_\mu E_\nu}{E_\mu E_\nu}=\left(\frac tq\right)^N K^\vee_{T}.
```

This is a **value** at the output point. To obtain the **coefficient** of $\delta_\lambda$,
divide by $\delta_\lambda(\lambda)=E_\lambda$. This is why one Euler factor remains.

### 2. Read off the coefficient of the integral form

Let $c^\lambda_{\mu\nu}(q,t)$ denote the coefficient of $J_\lambda$ in $`J_\mu\,J_\nu`$, as in
the note. Apply
the theorem to the two fixed classes and compare the coefficients of $J_\lambda$ on both
sides of

```math
\iota(\delta_\mu\star\delta_\nu)=\iota(\delta_\mu)\,\iota(\delta_\nu).
```

Step 1 gives the left coefficient. The right coefficient comes from multiplying
$`n_\mu\,J_\mu`$ by $`n_\nu\,J_\nu`$.

```math
\frac{n_\lambda}{E_\lambda}\left(\frac tq\right)^N K^\vee_{T}=n_\mu n_\nu\,c^\lambda_{\mu\nu}(q,t).
```

The signs and powers of $t$ cancel in $`n_\lambda/(n_\mu\,n_\nu)`$ because the sizes add.
This gives Proposition C.2(ii).

$$ c^\lambda_{\mu\nu}(q,t)=q^{A(\mu)+A(\nu)-A(\lambda)}\left(\frac tq\right)^N\frac{K^\vee_{T}}{E_\lambda}. $$

### 3. Pair with the output and cancel the norm

Write $j_\lambda:=\langle J_\lambda,J_\lambda\rangle_{q,t}$. Orthogonality removes every
term of the product except the one indexed by $\lambda$. Thus
$`G_{T}=c^\lambda_{\mu\nu}(q,t)\,j_\lambda`$.

The remaining scalar is $j_\lambda/E_\lambda$. Macdonald, *Symmetric Functions and Hall
Polynomials*, 2nd ed. (1995), VI (6.19), p. 339, and (8.7), p. 353, give the
[integral norm](../../StanleyConj/MacSkewDuality.lean#L766)

```math
j_\lambda=\prod_{b\in\lambda}\bigl(1-q^{a(b)+1}t^{\ell(b)}\bigr)\bigl(1-q^{a(b)}t^{\ell(b)+1}\bigr).
```

Compare its two factors per box with those of the
[Euler factor](../../StanleyConj/UnionFK.lean#L57) $E_\lambda$. For a box of arm $a$
and leg $\ell$, both products contain $`1-q^a\,t^{\ell+1}`$. The other Euler factor is

$$ 1-q^{-(a+1)}t^{-\ell}=-q^{-(a+1)}t^{-\ell}\left(1-q^{a+1}t^\ell\right). $$

The factor in parentheses is the other norm factor. Multiplying over the $N$ boxes gives
equation (C.1) and its reciprocal form.

$$ E_\lambda=(-1)^N q^{-A(\lambda)-N}t^{-L(\lambda)}j_\lambda,\qquad \frac{j_\lambda}{E_\lambda}=(-1)^N q^{A(\lambda)+N}t^{L(\lambda)}. $$

Substitute into the coefficient from Step 2.

```math
G_{T}=\underbrace{q^{A(\mu)+A(\nu)-A(\lambda)}}_{\text{fixed classes}}\,\underbrace{t^N q^{-N}}_{\text{convolution}}\,\underbrace{(-1)^N q^{A(\lambda)+N}t^{L(\lambda)}}_{\text{norm divided by Euler class}}\,K^\vee_{T}.
```

The output arm sum cancels, as do the two powers $q^{\pm N}$. The sign comes from the $N$
inverted Euler factors. What remains is Proposition C.2(iii), with exactly the signed
monomial of Claim K.

$$ G_{T}=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}K^\vee_{T}. $$

### 4. The ambient denominator in Lean

The note takes the cone inside $V_{T}$. Lean computes two K-polynomials in the larger space
of chart coordinates. Denote these by $K_{\mathrm{chart}}$, evaluated at $(q,t^{-1})$. The
[relative restriction](../../StanleyConj/UnionFK.lean#L69) is

$$ K^\vee_{T}:=\frac{K_{\mathrm{chart}}(\mathrm{TC}_{T})}{K_{\mathrm{chart}}(V_{T})}. $$

To see why this ratio occurs, choose coordinates of definite torus weights adapted to
$V_{T}$. The [chart equations](../../StanleyConj/SmoothOneHook.lean#L289) hold on the
union, so [taking lowest forms](../../StanleyConj/SmoothOneHook.lean#L305) places the cone
inside $V_{T}$. Each extra coordinate is zero on both the cone and $V_{T}$. For a
coordinate of character $w$, the Hilbert series stays the same while the numerator acquires
a factor $1-w$. These common factors form the
[tangent-space numerator](../../StanleyConj/TangentSpaceProof.lean#L517). Cancelling them
leaves the K-polynomial in $V_{T}$.

The [ambient factor is nonzero](../../StanleyConj/UnionFKProofs.lean#L460) in
$ℚ(q,t)$. Multiplying through gives the Lean statement
[`UnionCorr.UnionMacAll`](../../StanleyConj/UnionFK.lean#L117), which Lean proves as
`UnionCorr.unionMacAll`.

```math
G_{T}\,K_{\mathrm{chart}}(V_{T})=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}K_{\mathrm{chart}}(\mathrm{TC}_{T}).
```

The Euler factor $E_\lambda$ already cancelled against the norm in Step 3.
[Outside the union](../../StanleyConj/UnionFKProofs.lean#L413) a defining equation has a
nonzero constant term, so its lowest form is a unit. The numerator vanishes and the same
identity forces $G_{T}=0$.

### Example with a positive sign

For $T=((1),(1);(2))$, Example 2.5 of the note (pp. 4–5) gives a chart calculation. Write
$(x_i,y_i)$ for the two points, $i=1,2$. Near the ideal $(x^2,y)$, a length-two subscheme
has ideal

$$ \bigl(x^2-\sigma_1 x+\sigma_2,\ y-\eta_0-\eta_1 x\bigr). $$

For distinct $x_1,x_2$, the quadratic has roots $x_1,x_2$ and the line passes through both
points. Thus $\sigma_1=x_1+x_2$, $\sigma_2=x_1 x_2$ and $y_i=\eta_0+\eta_1 x_i$. The graph
extends over $x_1=x_2$ with free coordinates $(x_1,x_2,\eta_0,\eta_1)$. It is smooth, so
its tangent cone at the origin is the space cut out by the four linear terms

$$ \sigma_1=x_1+x_2,\qquad \sigma_2=0,\qquad y_1=\eta_0,\qquad y_2=\eta_0. $$

With $u$, $v$, $\epsilon_1$ and $\epsilon_2$ as in [the statement](#the-statement), each
equation of character $w$ contributes $1-w$ to the K-polynomial. The four characters are $u,u^2,v,v$. Here $N=2$ and the prefactor in Claim K
is $t^2$, so

$$ G_{T}=t^2(1-q)(1-q^2)(1-t^{-1})^2=(1-q)(1-q^2)(1-t)^2. $$

Equivalently, the coefficient of $J_{(2)}$ in $J_{(1)}^2$ is $(1-t)/(1-qt)$.
Multiplication by the norm $j_{(2)}=(1-q^2)(1-qt)(1-q)(1-t)$ gives the same product. The
multidegree is the product of the four additive weights, $2\epsilon_1^2\epsilon_2^2$. The
[Jack formula](../../HIGHLIGHTS.md#the-geometry-the-union-correspondence) substitutes
$(\alpha,-1)$ and multiplies by $(-1)^N$, giving $2\alpha^2$.

### Example with a negative sign

Take $\mu=(1)$, $\nu=(2)$ and $\lambda=(3)$. The input arm sums are zero and one, the
output leg sum is zero, and $N=3$. The prefactor is therefore $`-q\,t^3`$. In Example 2.6
of the note (p. 5), keep the point $(x_1,y_1)$ and the length-two ideal above. Near
$(x^3,y)$ the output ideal has the form

$$ \bigl(x^3-\pi_1 x^2+\pi_2 x-\pi_3,\ y-\chi_0-\chi_1 x-\chi_2 x^2\bigr). $$

The cubic is the product of $x-x_1$ and the quadratic. The polynomial giving $y$ agrees
with the line modulo the quadratic and takes the value $y_1$ at $x_1$. These equations give
a graph over $(x_1,\sigma_1,\sigma_2,\chi_0,\chi_1,\chi_2)$. Their linear parts are

```math
\begin{aligned} \pi_1&=x_1+\sigma_1, & \pi_2&=\sigma_2, & \pi_3&=0,\\ \eta_0&=\chi_0, & \eta_1&=\chi_1, & y_1&=\chi_0. \end{aligned}
```

The slope equation has character $vu^{-1}$ because a slope is a change in $y$ divided by a
change in $x$. The six characters in order are $u,u^2,u^3,v,vu^{-1},v$, giving

$$ 𝒦_{V_T}(\mathrm{TC}_{T})=(1-u)(1-u^2)(1-u^3)(1-v)^2(1-vu^{-1}). $$

At $u=q$ and $v=t^{-1}$ the last three factors satisfy

$$ -qt^3(1-t^{-1})^2(1-q^{-1}t^{-1})=(1-t)^2(1-qt). $$

The cone formula therefore predicts

$$ G_{T}=(1-q)(1-q^2)(1-q^3)(1-t)^2(1-qt). $$

The product calculation in the same example confirms this. The coefficient of $J_{(3)}$ in
$`J_{(1)}\,J_{(2)}`$ is $(1-t)/(1-q^2t)$. The three boxes of $(3)$ have arms 2, 1 and 0 and
legs zero, so the [norm formula](../../StanleyConj/Macdonald.lean#L69) gives

```math
j_{(3)}=(1-q^3)(1-q^2t)\,(1-q^2)(1-qt)\,(1-q)(1-t).
```

Multiplying by the coefficient cancels $1-q^2t$ and gives exactly the predicted Macdonald coefficient.
Both the minus sign and the inversion of $t$ matter.

The product of the six additive weights is $6\epsilon_1^3\epsilon_2^2(\epsilon_2-\epsilon_1)$.
At $(\alpha,-1)$ it equals $-6\alpha^3(\alpha+1)$. This time $(-1)^N=-1$, so the integral
Jack pairing is $6\alpha^3(\alpha+1)$.

### The deduction in Lean

| Calculation | Lean proof in `UnionCorr` |
| --- | --- |
| Evaluate on fixed classes | [`FKProofs.corrProdK_fixedClassK`](../../StanleyConj/UnionFKProofs.lean#L192) and [`FKProofs.toSymK_fixedClassK`](../../StanleyConj/UnionFKProofs.lean#L181) |
| Pass from the theorem to the product coefficient | [`FKProofs.normK_eq_mul`](../../StanleyConj/UnionFKProofs.lean#L85) and [Proposition C.2(i) ⇒ (ii)](../../StanleyConj/UnionFKProofs.lean#L209) |
| Pair with the output | [`FKProofs.macPair_of_basis`](../../StanleyConj/UnionFKProofs.lean#L325) |
| Compute the signed monomial | [`eulerK_eq`](../../StanleyConj/UnionFKProofs.lean#L38), [`macMono_eq`](../../StanleyConj/UnionFKProofs.lean#L61) and [`FKProofs.coefK_mul`](../../StanleyConj/UnionFKProofs.lean#L314) |
| Separate Claim K on the union from vanishing off it | [Proposition C.2 and the support calculation](../../StanleyConj/TangentSpaceProof.lean#L557) |

The [equivalence](../../StanleyConj/UnionFKProofs.lean#L433) holds in both directions and
has no admitted inputs. With the theorem as a hypothesis, its forward implication (`.mp`)
gives Claim K at every matching triple.

```lean
import StanleyConj.TangentSpaceProof

open UnionCorr

example (hF : union_correspondence_k_product_eq_macdonald_j_product) : UnionMacAll :=
  (union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds
    (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly)
    MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds).mp hF
```

## How the theorem is proved

The note proves the theorem globally. Theorem F.1 shows, by the argument of Bridgeland,
King and Reid applied to the restriction from $S_N$ to $S_r\times S_s$, that the kernel of
the restriction functor on the Hilbert schemes is the structure sheaf of
$𝔏_{r,s}$. Theorem F.2 passes to the adjoint functor, induction, whose kernel has
the class $e^{-N\beta}[𝒪_{𝔏}]^\vee$. Induction is multiplication of
symmetric functions under the Frobenius characteristic, which gives the theorem.

Lean proves the theorem one triple at a time. It proves Claim K at every matching triple
([`UnionCorr.unionMacAll`](../../StanleyConj/UnionFKTheorem.lean#L60)) without assuming the
theorem, and then deduces the theorem by Proposition C.2, (iii) ⇒ (i)
([proof](../../StanleyConj/UnionFKTheorem.lean#L108)). The local calculation at a triple
computes one torus character in two ways. It is the pointwise form of Theorem F.1: the
derived fibre of the kernel at $I_{T}$, its derived restriction to the point $I_T$, has as
homology the Tor groups of the local ring of $𝔏$ at $I_T$ against the residue field.

### The fixed-point reduction

Both sides of the theorem are bilinear, so it suffices to take $a=\delta_\mu$ and
$b=\delta_\nu$. Two numbers in $ℚ(q,t)$ are compared at each triple.

**Geometric coefficient.** In $\delta_\mu\star\delta_\nu$ the two input values cancel the
two input Euler factors. Expanding in fixed classes divides by $E_\lambda$. Passing to the
$J$ basis contributes $n_\lambda/(n_\mu n_\nu)$. Thus the geometric coefficient
([`FKProofs.coefK`](../../StanleyConj/UnionFKProofs.lean)) is

$$ q^{A(\mu)+A(\nu)-A(\lambda)} \left(\frac{t}{q}\right)^N \frac{K^\vee_{T}}{E_\lambda}. $$

**Shifted product coefficient.** The Lean proof compares the geometric coefficient with a
coefficient of the shifted integral Macdonald functions $`J^\#_\rho`$, the integral form of
the interpolation Macdonald polynomials of Knop, Sahi and Okounkov, in the normalization of
Mickler, *Congruences of shifted Jack Littlewood–Richardson coefficients*
([arXiv:2606.17822v3](https://arxiv.org/abs/2606.17822v3), §3). Their vanishing at the
partitions $\rho\ne\kappa$ with $|\rho|\le|\kappa|$ shows that the coefficient is zero when
$\mu$ or $\nu$ does not lie in $\lambda$ ([nested reduction](../../StanleyConj/UnionFKNested.lean)).
Define $`d^\rho_{\mu\nu}`$ by

```math
J^\#_\mu J^\#_\nu = \sum_{|\rho|\le N} d^\rho_{\mu\nu}\,J^\#_\rho.
```

Taking degree $N$ gives the product of the ordinary integral forms. Consequently
$d^\lambda_{\mu\nu}=c^\lambda_{\mu\nu}(q,t)$ when $|\lambda|=|\mu|+|\nu|$
([top-degree argument](../../StanleyConj/UnionFKNested.lean)).

The [coefficient theorem](../../StanleyConj/UnionFKTheorem.lean#L49),
`UnionCorr.coefK_eq_shiftedLR`, equates these numbers at every triple with
$|\lambda|=|\mu|+|\nu|$. It makes no assertion about lower degrees of the shifted product.

### One character, two computations

**Terms used in the steps.** The *ordered cover* of $H_n$ is Haiman's isospectral Hilbert
scheme $X_n\to H_n$. A point of $X_n$ is a point of $H_n$ together with a list
$(p_1,\dots,p_n)$ of points of the plane whose multiset is its support, counted with
multiplicity. Over a chart of $H_n$ the coordinate ring of $X_n$ is the *ordered algebra*.
The *triple chart* is the product of Haiman's charts at $I_\mu$, $I_\nu$ and $I_\lambda$. A
*collision* is a point of the triple chart at which the supports of the two inputs meet.
When both inputs are nonempty, $I_T$ is a collision. The *ordered complex* is built from the
Koszul resolution of the diagonal that identifies the $N$ output points with the $N$ input
points, by taking invariants under $S_{|\mu|}\times S_{|\nu|}$, which permutes the points of
each of the two *input blocks*. A *regular principal free open* is a principal open subset
of the triple chart that is regular and over which the ordered algebras are free. The
[affine calculations](affine_calculations.md) give the details.

For two nonempty inputs, the two calculations below compute the same alternating trace on
the homology of the ordered complex. One uses the tangent cone and the other the Hall
pairing.

```mermaid
flowchart TD
    R["Ordered resolution of the local union ring"] --> T["Alternating Tor character"]
    T --> J["Finite differences of jet traces"]
    J --> K["Union numerator divided by ambient numerator"]
    T --> H["Permutation average and Hall pairing"]
    F["Haiman's monomial fibre formula"] --> H
    H --> M["Normalized Macdonald coefficient"]
    K --> C["Geometric coefficient equals top-degree shifted coefficient"]
    M --> C
    U["Empty input gives the unit"] --> C
    C --> A["Claim K at every matching triple"]
    A --> P["The theorem, by Proposition C.2"]
```

1. **Resolve the union locally.** Haiman's flatness theorem makes the ordered input and
   output algebras free on a common chart. Every prime of the triple chart on the cycle locus
   has height at least $2N$, which gives acyclicity. At a collision the bound is $2N+1$,
   which rules out additional associated primes there. This gives a
   [projective resolution](../../StanleyConj/UnionFKLocalRestriction.lean). Its zeroth
   homology has the [union ideal as its annihilator](../../StanleyConj/UnionKernelUnion.lean).
   This is an equality of ideals on the regular principal free open, including collisions.
   The [details](affine_calculations.md#scheme-theoretic-comparison-and-projective-resolution)
   explain why equality after taking radicals alone would not suffice.
2. **Compute the geometric trace.** Write $`\mathrm{Tr}_{\mathrm{Tor}}`$ for the alternating
   trace on the derived fibre. Applying the same
   [finite differences](affine_calculations.md#finite-jets) to the local resolution and to
   both cone characters shows that $`\mathrm{Tr}_{\mathrm{Tor}}`$ times the chart K-polynomial
   of $V_T$ is the chart K-polynomial of the cone, with the chart K-polynomials as in
   [Step 4](#4-the-ambient-denominator-in-lean).

   [Cancelling the nonzero ambient factor](../../StanleyConj/UnionFKJetComparison.lean)
   gives $`\mathrm{Tr}_{\mathrm{Tor}}=K^\vee_{T}`$, also at a collision.
3. **Compute the character by the Hall pairing.** The
   [fixed complex](../../StanleyConj/UnionFixedKernelCharacter.lean) has the same
   alternating trace on terms and homology. Averaging over permutations of the two input
   blocks gives the fibre Frobenius series. Duality evaluates the inputs at $(q^{-1},t)$
   and the output at $(q,t^{-1})$. The
   [Hall calculation](../../StanleyConj/UnionFKHallComparison.lean) supplies the
   normalization relating that trace to the Macdonald coefficient.
4. **Compare at one triple.**
   [`coefK_eq_shiftedLR_of_tor_restriction`](../../StanleyConj/UnionFKDerivedRestriction.lean)
   turns the trace identity into the coefficient equality. If either input is empty,
   [the diagonal calculation](../../StanleyConj/UnionFKDiagonal.lean) gives the same
   Kronecker delta on both sides, and no resolution chart is needed.

### Off the union

Outside the union, some [defining equation](../../StanleyConj/UnionFKProofs.lean) has
nonzero constant term. Its lowest homogeneous part is a unit, so the tangent cone is empty.
The equation itself is a unit in the ambient local ring, so the local union ring and all
its derived fibre groups are zero. The same pointwise comparison then proves
[`offUnionVanish`](../../StanleyConj/UnionFKOffUnion.lean), the vanishing assertion of
Corollary F.3. This proof uses the two inputs below through the ordered resolution and the
Hall pairing. The vanishing of the derived fibre replaces the finite-jet calculation.

## The Jack limit

**Theorem.** For every matching triple $T=(\mu,\nu;\lambda)$, at
$(\epsilon_1,\epsilon_2)=(\alpha,-1)$,

```math
g_{\mu\nu;\lambda}(\alpha)\,[V_{T}]=(-1)^N\,[\mathrm{TC}_{T}],
```

where both multidegrees are taken in the affine space of the chart coordinates at $I_{T}$. This is
[`UnionCorr.unionJack`](../../StanleyConj/UnionJackTheorem.lean), proved as
`UnionCorr.JackFromFK.unionJack_from_fk` in
[`UnionJackFromFK.lean`](../../StanleyConj/UnionJackFromFK.lean). It is the limit of Claim K at
$q=1+\alpha\varepsilon$ and $t=1+\varepsilon$ as $\varepsilon\to 0$. The first three steps of the
proof have no admitted inputs.

1. **The lowest moment.** Let $I$ be a proper homogeneous ideal of codimension $c$, with
   K-polynomial $`\sum_\gamma K_\gamma e^{\gamma}`$. The moments
   $`\sum_\gamma K_\gamma\gamma^{k}`$ vanish for $k$ below $c$, and the moment of degree $c$ is
   $(-1)^c c!$ times the multidegree of $I$, which is nonzero
   ([`Geo.MultidegreeProofs.codim_moment_and_positivity`](../../StanleyConj/GeoMultidegreeProofs.lean)).
2. **The limit of a K-polynomial.** The character $a\epsilon_1+b\epsilon_2$ takes the value
   $`u^{a}v^{b}=(1+\alpha\varepsilon)^{a}(1+\varepsilon)^{-b}`$. The coefficient of $\varepsilon^k$ is
   a polynomial of degree $k$ in $a$ and $b$ with leading part $(\alpha a-b)^k/k!$. By Step 1, the
   K-polynomial of $I$ is therefore $\varepsilon^c$ times a power series whose constant term is
   $(-1)^c$ times the multidegree at $(\alpha,-1)$ (`UnionCorr.JackFromFK.kEval_limit`).
3. **The dimension of the cone.** If $I_{T}$ is on $𝔏$, then $`\mathrm{TC}_{T}`$ has dimension
   $2N$ (`UnionCorr.JackFromFK.krullDim_tangentCone_unionIdeal`). The local ring $R$ of $𝔏$ at
   $I_{T}$ has dimension $2N$. The length of $`R/\mathfrak m^{n+1}`$ is a polynomial in $n$ of
   degree $\dim R$ for large $n$. The length is also the sum of the Hilbert function of the tangent
   cone in degrees at most $n$, and this sum is bounded above and below by multiples of $n^d$, where
   $d$ is the dimension of the cone. Hence the two dimensions agree. The statement on the length is
   Stacks Project, Tag 00KQ, proved in Lean in Axiom Math Stacks.
4. **Comparison.** Let $c$ be the codimension of $V_{T}$ in the chart space. Then
   $`\mathrm{TC}_{T}`$ has codimension $c+2N$. The Macdonald coefficient divided by
   $`\varepsilon^{2N}`$ tends to the Jack pairing, and the monomial in Claim K tends to $1$. The
   coefficients of $`\varepsilon^{c+2N}`$ on the two sides of Claim K give the theorem. If $I_{T}$ is
   not on $𝔏$, the cone is empty and Claim K gives $G_{T}=0$, so both sides of the theorem vanish.

Statement F follows from the theorem and $[V_{T}]\ne 0$ (`UnionCorr.unionJackImpliesF`).

## Published inputs

These are the two published results that the theorem, the coefficient theorem, Claim K and
the vanishing off the union assume without Lean proof, directly or through lemmas. Haiman's
Theorem 1 says that the isospectral Hilbert scheme is normal, Cohen–Macaulay and Gorenstein. By the fact recorded
in his §3.10, a finite morphism onto a smooth scheme of the same dimension is flat exactly
when its source is Cohen–Macaulay, and §5.1 draws this conclusion for the ordered cover.
Theorem 6 of the same paper is the isomorphism with the $S_n$-Hilbert scheme, not the
flatness statement. Only flatness enters the geometric
trace comparison. The two identifications of jets with cones have no admissions.

| Source | Input in Lean |
| --- | --- |
| [Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*, v2, Theorem 1, §3.8, p. 19](https://arxiv.org/pdf/math/0010246v2#page=19), with [§3.10, p. 24](https://arxiv.org/pdf/math/0010246v2#page=24) and [§5.1, p. 57](https://arxiv.org/pdf/math/0010246v2#page=57) | [Flatness of the ordered cover over a Hilbert chart](../../StanleyConj/UnionProcesiFreeOpen.lean), `UnionCorr.Isospectral.haiman2001_theorem_1_orderedChart_flat`. The total space is reduced before base change. Individual fibres can have nilpotents. |
| [Haiman, v2, §3.9, (53), (55)–(56) and Theorem 2, pp. 22–23](https://arxiv.org/pdf/math/0010246v2#page=22) | [The Frobenius series of the monomial fibre is the modified Macdonald polynomial](../../StanleyConj/UnionFKHaimanCited.lean), `UnionCorr.haiman2001_theorem_2_monomial_fibre`. The Hall pairing and the coefficient comparison are proved in Lean. |

For the ambient chart, [the proof of Stacks 00TS](../../StanleyConj/WGASmoothAtRegular.lean)
gives a smooth principal neighborhood of each regular closed point
([affine calculations](affine_calculations.md#commutative-algebra-from-the-stacks-project)).

## Lean declarations

| Result | Lean declaration | Import | Admitted inputs |
| --- | --- | --- | --- |
| The theorem | [`UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds`](../../StanleyConj/UnionFKTheorem.lean#L108) | `StanleyConj.UnionFKTheorem` | Haiman, Theorems 1 and 2 |
| Equality of the two coefficients in top degree | [`UnionCorr.coefK_eq_shiftedLR`](../../StanleyConj/UnionFKTheorem.lean#L49) | `StanleyConj.UnionFKTheorem` | Haiman, Theorems 1 and 2 |
| Claim K at every matching triple | [`UnionCorr.unionMacAll`](../../StanleyConj/UnionFKTheorem.lean#L60) | `StanleyConj.UnionFKTheorem` | Haiman, Theorems 1 and 2 |
| Claim K at triples on the correspondence | [`UnionCorr.unionMac`](../../StanleyConj/UnionFKTheorem.lean#L70) | `StanleyConj.UnionFKTheorem` | Haiman, Theorems 1 and 2 |
| Vanishing of the Macdonald coefficient off the correspondence | [`UnionCorr.offUnionVanish`](../../StanleyConj/UnionFKOffUnion.lean#L96) | `StanleyConj.UnionFKOffUnion` | Haiman, Theorems 1 and 2 |
| Tor character equals the normalized cone restriction | [`UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK`](../../StanleyConj/UnionFKJetComparison.lean) | `StanleyConj.UnionFKJetComparison` | Haiman, Theorem 1 |
| The theorem is equivalent to Claim K at every triple | [`UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds`](../../StanleyConj/UnionFKProofs.lean#L433) | `StanleyConj.UnionFKProofs` | none |
| The tangent cone has dimension $2N$ on the correspondence | [`UnionCorr.JackFromFK.krullDim_tangentCone_unionIdeal`](../../StanleyConj/UnionJackFromFK.lean) | `StanleyConj.UnionJackFromFK` | none |
| The limit of a K-polynomial | [`UnionCorr.JackFromFK.kEval_limit`](../../StanleyConj/UnionJackFromFK.lean) | `StanleyConj.UnionJackFromFK` | none |
| The Jack equality at every matching triple | [`UnionCorr.unionJack`](../../StanleyConj/UnionJackTheorem.lean) | `StanleyConj.UnionJackTheorem` | Haiman, Theorems 1 and 2 |
| The union theorem in cohomology, for Jack polynomials | [`UnionCorr.statementF`](../../StanleyConj/UnionJackTheorem.lean) | `StanleyConj.UnionJackTheorem` | Haiman, Theorems 1 and 2 |

```lean
import StanleyConj.UnionFKTheorem

#check UnionCorr.coefK_eq_shiftedLR
#check UnionCorr.unionMacAll
#check UnionCorr.union_correspondence_k_product_eq_macdonald_j_product_holds
```

Statement (S) and Conjecture 8.5 use the theorem through the membership criterion
`UnionCorr.StanleySmooth.onUnion_of_lrCoeff`: at matching sizes, a nonzero Schur
Littlewood–Richardson coefficient puts $I_{T}$ on $𝔏$
([Statement (S) and Conjecture 8.5](../stanley_8_5/smoothness_and_8_5.md)). The lemmas
about Haiman's charts used there are listed in the
[affine calculations](affine_calculations.md#chart-interfaces).

## Checks

The proof merged in [PR #7](https://github.com/ryanmickler/StanleyConjecture/pull/7). The
present proof order, through `coefK_eq_shiftedLR_of_tor_restriction` and `unionMacAll`, is
from commit `707a9712774da8c59750a129c4dd7b901c84f464`. At that commit:

- `lake build` passed (9,242 jobs), including the downstream proof of Statement (S).
- `#print axioms` and `#sorry_deps` (from `tools/SorryDeps.lean`) on 24 declarations, among
  them the six chart lemmas, found only the two Haiman admissions above.
  `UnionCorr.UnionResolutionChart.torEuler_eq_fixedHomology` and
  `UnionCorr.UnionResolutionChart.torEuler_eq_corrRestrK_iff_mul_kTS` then used only a
  Stacks Project admission, which Lean now proves.
- `lake env leanchecker -v` replayed the 16 changed modules.
- The deduction example in [The deduction in Lean](#the-deduction-in-lean) elaborated with
  `lake env lean`, and `#sorry_deps` confirmed that it uses only the standard axioms. For
  Example 2.6, Lean checked the two scalar simplifications over a field with nonzero
  denominators. The cone polynomial and the product coefficient there are taken from the
  note.

The Jack limit was checked on 28 December 2026. `#sorry_deps` found no admissions below
`krullDim_tangentCone_unionIdeal` and `kEval_limit`, and only the two Haiman admissions below
`unionJack` and `statementF`. The three modules `UnionJackFromFK`, `UnionJackTheorem` and
`TangentSpaceProof` passed the kernel replay.

The current dependency record of each declaration is in
[`scripts/highlights.expected`](../../scripts/highlights.expected), which CI compares with
the output of `scripts/Highlights.lean`.
