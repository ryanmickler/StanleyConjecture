# From F_K to Claim K

Assume that the fixed-point map $\iota$ takes convolution along the union
correspondence to multiplication of symmetric functions. This is **Statement F_K**.
Applying it to two fixed classes determines a single Macdonald pairing.

Fix $T=(\mu,\nu;\lambda)$ with $N=|\mu|+|\nu|=|\lambda|$. Write $J_\rho$ for
Macdonald's integral form at $(q,t)$, and let

$$ G_{T}:=\langle J_\mu J_\nu,J_\lambda\rangle_{q,t}. $$

For a diagram $\rho$, let $A(\rho)$ and $L(\rho)$ be the sums of the arm
lengths and leg lengths of its boxes. These are $n(\rho')$ and $n(\rho)$
in the manuscript. Let $`\mathrm{TC}_{T}`$ be the tangent cone to the union
correspondence at the monomial triple, inside the tangent space $`V_{T}`$
of the product of the three Hilbert schemes.

**Claim K** gives the pairing at a point on the correspondence.

```math
\boxed{G_{T}=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}\,\mathcal K_{V_T}(\mathrm{TC}_{T})\big|_{u=q,\,v=t^{-1}}}
```

Off the correspondence the cone is empty and $G_{T}=0$. Write $K^\vee_{T}$
for the evaluated cone factor, with value zero off the correspondence.

The argument is Proposition C.2, (i) ⇒ (ii) ⇒ (iii), p. 36, of
`union_correspondence_note.tex` (commit `a0b4982`, 9 December 2026).
Corollary F.3, p. 48, applies it to Theorem F.2. The [proof of F_K](proof_map.md#proof-map-for-statement-f_k)
explains the geometry behind the hypothesis. The deduction below needs only
the fixed-point product, orthogonality and the norm formula.

## 1. Evaluate the product on two fixed classes

Let $I_\rho$ be the fixed monomial ideal with diagram $\rho$, and let
$E_\rho$ be its cotangent Euler factor.
The fixed class $\delta_\rho$ has value $E_\rho$ at $\rho$ and zero elsewhere.
In the convolution formula (C.4) only the pair $(\mu,\nu)$ contributes.
The values of the two fixed classes cancel both input Euler factors.

```math
(\delta_\mu\star\delta_\nu)(\lambda)=\left(\frac tq\right)^N K^\vee_{T}\,\frac{E_\mu E_\nu}{E_\mu E_\nu}=\left(\frac tq\right)^N K^\vee_{T}.
```

This is a **value** at the output point. To obtain the **coefficient**
of $\delta_\lambda$, divide by $\delta_\lambda(\lambda)=E_\lambda$.
This is why one Euler factor remains.

## 2. Read off the coefficient of the integral form

The normalization in Lemma C.1 is

$$ \iota(\delta_\rho)=n_\rho J_\rho,\qquad n_\rho:=(-1)^{|\rho|}q^{-A(\rho)}t^{-|\rho|}. $$

Let $c^\lambda_{\mu\nu}$ denote the coefficient of $J_\lambda$ in
$`J_\mu\,J_\nu`$. Apply F_K to the two fixed classes and compare the
coefficient of $J_\lambda$ on both sides of the resulting identity.

```math
\iota(\delta_\mu\star\delta_\nu)=\iota(\delta_\mu)\,\iota(\delta_\nu).
```

Step 1 gives the left coefficient. The right coefficient comes from
multiplying $`n_\mu\,J_\mu`$ by $`n_\nu\,J_\nu`$.

```math
\frac{n_\lambda}{E_\lambda}\left(\frac tq\right)^N K^\vee_{T}=n_\mu n_\nu\,c^\lambda_{\mu\nu}.
```

The signs and powers of $t$ cancel in $`n_\lambda/(n_\mu\,n_\nu)`$ because
the sizes add. This gives Proposition C.2(ii).

$$ c^\lambda_{\mu\nu}=q^{A(\mu)+A(\nu)-A(\lambda)}\left(\frac tq\right)^N\frac{K^\vee_{T}}{E_\lambda}. $$

## 3. Pair with the output and cancel the norm

Write $j_\lambda:=\langle J_\lambda,J_\lambda\rangle_{q,t}$.
Orthogonality removes every term of the product except the one indexed
by $\lambda$. Thus $`G_{T}=c^\lambda_{\mu\nu}\,j_\lambda`$.

The remaining scalar is $j_\lambda/E_\lambda$. Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.19),
p. 339, and (8.7), p. 353, give the [integral norm](../../StanleyConj/MacSkewDuality.lean#L766).
Compare its two factors per box with those of the [Euler class](../../StanleyConj/UnionFK.lean#L57).
For a box of arm $a$ and leg $\ell$, both products contain
$`1-q^a\,t^{\ell+1}`$. The other Euler factor is

$$ 1-q^{-(a+1)}t^{-\ell}=-q^{-(a+1)}t^{-\ell}\left(1-q^{a+1}t^\ell\right). $$

The factor in parentheses is the other norm factor. Multiplying over the
$N$ boxes gives equation (C.1) and its reciprocal form.

$$ E_\lambda=(-1)^N q^{-A(\lambda)-N}t^{-L(\lambda)}j_\lambda,\qquad \frac{j_\lambda}{E_\lambda}=(-1)^N q^{A(\lambda)+N}t^{L(\lambda)}. $$

Substitute into the coefficient from Step 2.

```math
G_{T}=\underbrace{q^{A(\mu)+A(\nu)-A(\lambda)}}_{\text{fixed classes}}\,\underbrace{t^N q^{-N}}_{\text{convolution}}\,\underbrace{(-1)^N q^{A(\lambda)+N}t^{L(\lambda)}}_{\text{norm divided by Euler class}}\,K^\vee_{T}.
```

The output arm sum cancels, as do the two powers $q^{\pm N}$.
The sign comes from the $N$ inverted Euler factors. What remains is
Proposition C.2(iii), with exactly the signed monomial of Claim K.

$$ G_{T}=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}K^\vee_{T}. $$

## 4. Locate the ambient denominator in Lean

The manuscript takes the cone inside $V_{T}$. Lean computes two
K-polynomials in the same larger space of chart coordinates. Denote
these by $K_{\mathrm{chart}}$, evaluated at $(q,t^{-1})$.
The [relative restriction](../../StanleyConj/UnionFK.lean#L69) is

$$ K^\vee_{T}:=\frac{K_{\mathrm{chart}}(\mathrm{TC}_{T})}{K_{\mathrm{chart}}(V_{T})}. $$

To see why this ratio occurs, choose coordinates of definite torus
weights adapted to $V_{T}$. The [chart equations](../../StanleyConj/SmoothOneHook.lean#L289)
hold on the union, so [taking lowest forms](../../StanleyConj/SmoothOneHook.lean#L305)
places the cone inside $V_{T}$.
Each extra coordinate is zero on both the cone and $V_{T}$. For a coordinate
of character $w$, the Hilbert series stays the same while the numerator
acquires a factor $1-w$. These common factors form the
[tangent-space numerator](../../StanleyConj/TangentSpaceProof.lean#L513).
Cancelling them leaves the K-polynomial in $V_{T}$.

The [ambient factor is nonzero](../../StanleyConj/UnionFKProofs.lean#L460)
in $\mathbb Q(q,t)$. Multiplying through gives the precise Lean statement
[`UnionCorr.UnionMacAll`](../../StanleyConj/UnionFK.lean#L115).

```math
G_{T}\,K_{\mathrm{chart}}(V_{T})=(-1)^N q^{A(\mu)+A(\nu)}t^{L(\lambda)+N}K_{\mathrm{chart}}(\mathrm{TC}_{T}).
```

The Euler factor $E_\lambda$ already cancelled against the norm in Step 3.
[Outside the union](../../StanleyConj/UnionFKProofs.lean#L413) a defining
equation has a nonzero constant term, so its lowest form is a unit.
The numerator vanishes and the same identity forces $G_{T}=0$.

## Example with a positive sign

For $T=((1),(1);(2))$, Example 2.5 of `union_correspondence_note.tex`
(9 December 2026, pp. 4–5) gives a chart calculation. Write $(x_i,y_i)$
for the two points, $i=1,2$. Near the ideal $(x^2,y)$, a length-two
subscheme has ideal

$$ \bigl(x^2-\sigma_1 x+\sigma_2,\ y-\eta_0-\eta_1 x\bigr). $$

For distinct $x_1,x_2$, the quadratic has roots $x_1,x_2$ and the line
passes through both points. Thus $\sigma_1=x_1+x_2$, $\sigma_2=x_1 x_2$
and $y_i=\eta_0+\eta_1 x_i$. The graph extends over $x_1=x_2$ with free
coordinates $(x_1,x_2,\eta_0,\eta_1)$. It is smooth, so its tangent cone
at the origin is the space cut out by the four linear terms

$$ \sigma_1=x_1+x_2,\qquad \sigma_2=0,\qquad y_1=\eta_0,\qquad y_2=\eta_0. $$

Let $u,v$ be the characters of the two coordinate directions and
$\epsilon_1,\epsilon_2$ their additive weights. Each equation of
character $w$ contributes $1-w$ to the K-polynomial. The four characters
are $u,u^2,v,v$. Here $N=2$ and the prefactor in Claim K is $t^2$, so

$$ G_{T}=t^2(1-q)(1-q^2)(1-t^{-1})^2=(1-q)(1-q^2)(1-t)^2. $$

Equivalently, the coefficient of $J_{(2)}$ in $J_{(1)}^2$ is
$(1-t)/(1-qt)$. Multiplication by the norm
$j_{(2)}=(1-q^2)(1-qt)(1-q)(1-t)$ gives the same product.
The multidegree is the product of the four additive weights,
$2\epsilon_1^2\epsilon_2^2$. The [Jack formula](../../HIGHLIGHTS.md#the-geometry-the-union-correspondence)
substitutes $(\alpha,-1)$ and multiplies by $(-1)^N$, giving $2\alpha^2$.

## Example with a negative sign

Take $\mu=(1)$, $\nu=(2)$ and $\lambda=(3)$. The input arm sums are
zero and one, the output leg sum is zero, and $N=3$. The prefactor is
therefore $`-q\,t^3`$. In Example 2.6 of the same note (p. 5), keep the
point $(x_1,y_1)$ and the length-two ideal above. Near $(x^3,y)$ the
output ideal has the form

$$ \bigl(x^3-\pi_1 x^2+\pi_2 x-\pi_3,\ y-\chi_0-\chi_1 x-\chi_2 x^2\bigr). $$

The cubic is the product of $x-x_1$ and the quadratic. The polynomial
giving $y$ agrees with the line modulo the quadratic and takes the
value $y_1$ at $x_1$. These equations give a graph over
$(x_1,\sigma_1,\sigma_2,\chi_0,\chi_1,\chi_2)$. Their linear parts are

```math
\begin{aligned} \pi_1&=x_1+\sigma_1, & \pi_2&=\sigma_2, & \pi_3&=0,\\ \eta_0&=\chi_0, & \eta_1&=\chi_1, & y_1&=\chi_0. \end{aligned}
```

The slope equation has character $vu^{-1}$ because a slope is a change
in $y$ divided by a change in $x$. The six characters in order are
$u,u^2,u^3,v,vu^{-1},v$, giving

$$ \mathcal K_{V_T}(\mathrm{TC}_{T})=(1-u)(1-u^2)(1-u^3)(1-v)^2(1-vu^{-1}). $$

At $u=q$ and $v=t^{-1}$ the last three factors satisfy

$$ -qt^3(1-t^{-1})^2(1-q^{-1}t^{-1})=(1-t)^2(1-qt). $$

The cone formula therefore predicts

$$ G_{T}=(1-q)(1-q^2)(1-q^3)(1-t)^2(1-qt). $$

Check this against the product calculation in the same example.
The coefficient of $J_{(3)}$ in $`J_{(1)}\,J_{(2)}`$ is
$(1-t)/(1-q^2t)$. The three boxes of $(3)$ have arms 2, 1 and 0
and legs zero, so the [norm formula](../../StanleyConj/Macdonald.lean#L69) gives

```math
j_{(3)}=(1-q^3)(1-q^2t)\,(1-q^2)(1-qt)\,(1-q)(1-t).
```

Multiplying by the coefficient cancels $1-q^2t$ and gives exactly the
predicted pairing. Both the minus sign and the inversion of $t$ matter.

The product of the six additive weights is
$6\epsilon_1^3\epsilon_2^2(\epsilon_2-\epsilon_1)$.
At $(\alpha,-1)$ it equals $-6\alpha^3(\alpha+1)$.
This time $(-1)^N=-1$, so the integral Jack pairing is $6\alpha^3(\alpha+1)$.

## Follow the implication in Lean

| Calculation | Lean proof in `UnionCorr` |
| --- | --- |
| Evaluate on fixed classes | [`FKProofs.corrProdK_fixedClassK`](../../StanleyConj/UnionFKProofs.lean#L192) and [`FKProofs.toSymK_fixedClassK`](../../StanleyConj/UnionFKProofs.lean#L181) |
| Pass from F_K to the product coefficient | [`FKProofs.normK_eq_mul`](../../StanleyConj/UnionFKProofs.lean#L85) and [Proposition C.2(i) ⇒ (ii)](../../StanleyConj/UnionFKProofs.lean#L209) |
| Pair with the output | [`FKProofs.macPair_of_basis`](../../StanleyConj/UnionFKProofs.lean#L325) |
| Compute the signed monomial | [`eulerK_eq`](../../StanleyConj/UnionFKProofs.lean#L38), [`macMono_eq`](../../StanleyConj/UnionFKProofs.lean#L61) and [`FKProofs.coefK_mul`](../../StanleyConj/UnionFKProofs.lean#L314) |
| Separate Claim K on the union from vanishing off it | [Proposition C.2 and the support calculation](../../StanleyConj/TangentSpaceProof.lean#L562) |

The [equivalence](../../StanleyConj/UnionFKProofs.lean#L433) works in both
directions. With F_K as a hypothesis, `.mp` gives Claim K at every matching
triple. Lean proves this implication without any `sorry`.

```lean
import StanleyConj.TangentSpaceProof

open UnionCorr

example (hF : union_correspondence_k_product_eq_macdonald_j_product) : UnionMacAll :=
  (union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_at_every_triple_holds
    (tangentSpaceKNonzero_of_kPoly tangentSpaceKPoly)
    MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds).mp hF
```

The [Lean proof of `unionMacAll`](../../StanleyConj/UnionFKTheorem.lean#L57)
starts from the coefficient comparison. It does not assume F_K.
The [proof of F_K](../../StanleyConj/UnionFKTheorem.lean#L97) then uses `.mpr`.
The [two cited admissions](proof_map.md#published-inputs)
enter that proof. They are unnecessary when F_K is given.
