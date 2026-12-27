# Rectangular output and unions with a rectangle

Lean proves explicit formulas, with no admitted results, for the Jack pairings of two families
of triples: those whose output is a rectangle, and those whose output is the union of the first
input with a rectangle. When such a pairing is nonzero, it is the value of two explicit Stanley
diagrams of weight zero. At $\alpha=1$ that value is the product of the hook lengths, so the Schur
coefficient of the triple is one.

## Rectangular output

Let $\lambda = (r^s)$ have width $r$ and height $s$. The integral pairing
of the product $`J_\mu\,J_\nu`$ with $J_\lambda$ is nonzero exactly when $\nu$ fits inside $\lambda$ and
$\mu$ is the diagram obtained by rotating the remaining cells through 180°.
For these inputs the pairing factors into four hook products.

```math
g_{\mu\nu;\lambda} := \langle J_\mu\,J_\nu, J_\lambda\rangle = c_\mu(\alpha)\,c'_\nu(\alpha)\,h_1^\lambda(\mu)\,h_2^\lambda(\nu)
```

Here $c_\mu$ and $c'_\nu$ are the lower and upper hook products. With rows and
columns numbered from zero, the factor of $h_1^\lambda(\mu)$ at cell $(i,j)$ is
the leg in $\mu$ plus $`\left(r-j\right)\,\alpha`$. The factor of $h_2^\lambda(\nu)$ is $`s-i+j\,\alpha`$.

W. Cai and N. Jing, *Jack vertex operators and realization of Jack functions*,
[arXiv:1108.2007v2](https://arxiv.org/pdf/1108.2007v2#page=13), Theorem 4.7,
pp. 13–14, use a horizontal Pieri expansion. The Lean proof uses vertical
Pieri and induction on columns. See
[`SymFun.CaiJing.cai_jing_1108_2007v2_thm_4_7_rectangular_pairing`](../../../StanleyConj/CaiJingRectangle.lean#L548).

**Two explicit Stanley diagrams.** P. Alexandersson and R. Mickler,
*New cases of the Strong Stanley Conjecture*,
[arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=4), Theorem 1.6,
equations (5)–(6), p. 4, specify the hooks for this pairing. The
[Lean construction](../../../StanleyConj/AlexanderssonMicklerRectangle.lean#L193)
`SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_thm_1_6_rectangular_diagram`
proves that both assignments have weight zero and give the same integral pairing.

| Diagram | Hook choice on $\mu$ | Hook choice on $\nu$ | Output cells $(i,j)$ with hook choice L |
|---|---|---|---|
| `rectangularDiagram` | L | U | Those with $(s-1-i,j)\in\mu$ |
| `swappedRectangularDiagram` | U | L | Those with $(s-1-i,j)\in\nu$ |

Every other output cell has the hook choice U. The pairing uses the opposite hook at
each output cell. Dividing by the squared norm $j_\lambda$ leaves the recorded
output hooks in the denominator. Write $\Delta_\rho$ for their product in the diagram
whose hook choices on the output are determined by $\rho$. Lean proves both expressions from
[Corollary 2.8 and equation (21), pp. 14–15](https://arxiv.org/pdf/2309.13870v3#page=14).

```math
g^\lambda_{\mu\nu} = \frac{g_{\mu\nu;\lambda}}{j_\lambda} = \frac{c_\mu(\alpha)\,c'_\nu(\alpha)}{\Delta_\mu} = \frac{c'_\mu(\alpha)\,c_\nu(\alpha)}{\Delta_\nu}
```

## Union with a rectangle

Let $R = (r^s)$ and let $\mu$ be any partition. Put
$\lambda := \mu \cup R$ and $\sigma := \mu \cap R$. Write $\bar\sigma$ for
the rotation of $R\setminus\sigma$ through 180°. Lean proves that the
integral pairing with output $\lambda$ is nonzero exactly when the second
input is $\bar\sigma$.

The [rectangular union proof](../../../StanleyConj/AlexanderssonMicklerUnion.lean#L237)
`SymFun.AlexanderssonMickler.alexandersson_mickler_2309_13870v3_cor_3_6_rectangular_union`
uses P. Alexandersson and R. Mickler, *New cases of the Strong Stanley
Conjecture*, [arXiv:2309.13870v3](https://arxiv.org/pdf/2309.13870v3#page=22),
Corollary 3.6 and Figure 26, pp. 22–23. Let $K$ be the smallest rectangle
containing the skew shape $\lambda/\mu$. Translate $K$ and $\mu\cap K$ to the origin to
obtain $(k^\ell)$ and $\mu_2$. The Jack coefficient satisfies

```math
g^{\lambda}_{\mu\bar\sigma} = F\,g^{(k^\ell)}_{\mu_2\bar\sigma}
```

The factor $F$ uses lower hooks to the left of $K$ and upper hooks below
it, with the hooks of $\mu$ in the numerator and those of $\lambda$ in the
denominator. All other exterior hooks cancel. If $R$ is already contained in
$\mu$, then $K$ is empty and $F=1$.

Following R. Mickler, *The Stanley conjecture revisited*,
[arXiv:2401.01582v3](https://arxiv.org/pdf/2401.01582v3#page=11), Corollary 2.11,
p. 11, we first apply [windowing](../../../StanleyConj/JackWindow.lean), which Lean proves in this
case by vertical Pieri induction on the common initial rows and columns. We then apply
Cai–Jing inside $K$. [Extending the two diagrams](../../../StanleyConj/JackWindowDiagram.lean)
gives two explicit weight-zero assignments for the same integral pairing,
proving [Alexandersson–Mickler Theorem 1.7, p. 4](https://arxiv.org/pdf/2309.13870v3#page=4)
in [`alexandersson_mickler_2309_13870v3_thm_1_7_rectangular_union`](../../../StanleyConj/AlexanderssonMicklerUnion.lean#L316).

### Example

Take $\mu=(4,2,2,1,1)$ and $R=(3^4)$. The union $\lambda=(4,3,3,3,1)$
adds the four cells marked +. Rotating them by 180° gives $\nu=(2,1,1)$.
This is [Mickler, *The Stanley conjecture revisited*, v3, Example 1.16,
p. 7](https://arxiv.org/pdf/2401.01582v3#page=7).

![The outlined two-by-three rectangle contains two cells of μ and the four added cells. The dotted cells cancel.](../../../docs/rectangular-union.svg)

The smallest rectangle $K$ has two columns and three rows. Translating its
intersection with $\mu$ to the origin gives $\mu_2=(1,1)$. In the exterior
ratio $F$, take the three L hooks on the left and the two U hooks below
from each diagram. The dotted cells have identical hooks and cancel.
The first fraction comes from the three hooks to the left of the window.
The second comes from the two hooks below it.

```math
F = \frac{2(\alpha+4)(\alpha+3)}{(2\alpha+4)(2\alpha+3)(2\alpha+2)}\,\frac{2\alpha(3\alpha+2)}{(3\alpha+3)(2\alpha+3)}.
```

The resulting identity is for the **coefficient** in the integral Jack basis.

```math
g^{(4,3,3,3,1)}_{(4,2,2,1,1),(2,1,1)} = F\,g^{(2,2,2)}_{(1,1),(2,1,1)}.
```
