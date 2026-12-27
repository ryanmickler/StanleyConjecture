# The Petersen triple

The triple $T_\star=((2,1),(2,1);(3,2,1))$ is the smallest triple with Schur coefficient
greater than one. Its coefficient is two. This note gives Mickler's 26-term Stanley sum for
its Jack pairing, the two families of larger triples for which Mickler conjectures the same
sum, and one pivot congruence at $T_\star$. The guide summarizes them in
[Mickler's 26-term Petersen sum](../../HIGHLIGHTS.md#micklers-26-term-petersen-sum) and
[Pivot congruences](../../HIGHLIGHTS.md#pivot-congruences).

## The 26-term sum

Lean proves the following formula of Mickler, stated in
[*The Stanley conjecture revisited*, arXiv:2401.01582v3, Eq. (48)](https://arxiv.org/pdf/2401.01582v3#page=20).
This form is [*Hidden Structure of Jack Littlewood–Richardson Coefficients*,
arXiv:2605.10608v1, Observation 1.9, Eq. (15)](https://arxiv.org/pdf/2605.10608v1#page=4).

```math
\left\langle J_{(2,1)}J_{(2,1)}, J_{(3,2,1)}\right\rangle_\alpha = 7[D_{\varnothing}]_\alpha - 2\sum_{b\in B}[D_{\{b\}}]_\alpha + \sum_{\{b,c\}\in E(\Theta)}[D_{\{b,c\}}]_\alpha.
```

Here $D_\varnothing$ is the [reference diagram](../../StanleyConj/S6DirectStanleySum.lean) at the
right of the figure. The ten vertices of the Petersen graph $\Theta$ at the left, which form the
set $B$, are ten flips of it. Nine of them exchange U and L at the box with the same name. The
tenth, $\tilde b_3$, exchanges U and L at the three boxes `b₃`, `c₁` and `c₆`. For $F\subseteq B$,
the diagram $D_{F}$ is obtained from $D_\varnothing$ by the flips in $F$. The set $E(\Theta)$
consists of the [fifteen edges](../../StanleyConj/S6StanleySumsData.lean#L384) of the graph.

![The Petersen graph with vertices labelled by ten boxes, and the reference diagram](../../docs/petersen.svg)

Mickler defines the ten flips in [*Hidden Structure*, v1, equations
(12)–(16), pp. 4–5](https://arxiv.org/pdf/2605.10608v1#page=4). The flip $\tilde b_3$ changes
`b₃` and `c₁` from U to L and `c₆` from L to U, and its diagram has coefficient $-2$. The edge
from $\tilde b_3$ to $c_2$ gives the diagram in which `c₂` changes to L as well, with coefficient
$+1$. The sum has $1+10+15=26$ diagrams, and its coefficients add up to
$7-20+15=2$, the Schur coefficient. Its value is the polynomial of
[Mickler, *The Stanley conjecture revisited*, v3, Example 1.2](https://arxiv.org/pdf/2401.01582v3#page=2).

$$ g_{21,21;321} = 6\alpha^4(2+\alpha)(1+2\alpha)(2+11\alpha+2\alpha^2). $$

| Result at the Petersen triple | Lean declaration | Status |
|---|---|---|
| The 26 terms evaluate to the integral Jack pairing. | [`jackPair_eq_petersenJackValue`](../../StanleyConj/S6DirectStanleySum.lean) | Proved by double Pieri and an exact polynomial identity. |
| The same sum, with the hook choices on the output read as hooks in the denominator, gives the coefficient of `J_λ` in `J_μ J_ν`. | [`micklerWindow_zero`](../../StanleyConj/S6MicklerWindows.lean) | Proved at zero parameters in both window families, with division by the Jack norm of `λ`. |
| The same 26 diagrams give a Macdonald Stanley sum with Laurent coefficients and the diagram-weight factor. | [`phiPetersen_represents`](../../StanleyConj/S6DirectStanleySum.lean) | Proved by double Pieri and an exact polynomial identity after `t = s² q`. |

The declarations are in the namespace `MacStanleySums.C2`. These evaluations use no `sorry`
and do not use the chamber identifications of
[the chambers for C = 2](../geometric_symmetries/c2_chambers.md). A second Stanley sum, with 27 terms,
also gives the Jack pairing and the Macdonald coefficient at the same triple
(`jackPair_eq_directJackValue` and `c2PaperSum_holds`). Mickler's seven-parameter identity
([*Hidden Structure*, Conjecture 1.7, Eq. (11)](https://arxiv.org/pdf/2605.10608v1#page=4))
remains open in Lean for arbitrary parameters.

## The seven-parameter window families

*Hidden Structure* states its seven-parameter identity for the union of two families of
windows of $T_\star$ ([v1, Eq. (25), p. 8](https://arxiv.org/pdf/2605.10608v1#page=8)).
The figure draws them as in the paper. On the left is the family with the extra row block
$r_2$, and on the right the family with the extra column block $n_4$.

![The two seven-parameter window families of the Petersen triple, each drawn as the two inputs over the output in French notation](../../docs/window-families.svg)

A row labelled by a parameter stands for that many rows, and a column labelled by a
parameter for that many columns. The sand cells are the twelve boxes of $T_\star$, named as
in [the 26-term sum](#the-26-term-sum). The blue and green cells are the
exterior cells, with hook choices U and L. Their hooks give the exterior factor $F_W$, with
the hooks of the output in the denominator. The grey cells have no factor. With every
parameter equal to zero both families give $T_\star$, and the
[window with 13 output boxes](#a-window-with-13-output-boxes) belongs to the first family.

For arbitrary nonnegative parameters, set `w = n₁ + n₂ + 2` and `d = n₁ + 2`.
In the table, `x^h` means `h` rows of width `x`, listed from bottom to top as drawn.

| Partition | Extra rows, row blocks from the bottom | Extra columns, row blocks from the bottom |
|---|---|---|
| `μ` | `w^(r₂+1), d^m₂, (d−1)^(r₁+1), 1^m₁` | `w, d^m₂, (d−1)^(r₁+1), 1^m₁` |
| `ν` | `2, 1^(r₂+r₁+1+m₃)` | `2+n₄, 1^(r₁+1+m₃)` |
| `λ` | `(w+1)^(r₂+1), d^(m₂+r₁+1), 1^(m₁+m₃+1)` | `w+n₄+1, d^(m₂+r₁+1), 1^(m₁+m₃+1)` |

[`MicklerPetersenWindowConjecture`](../../StanleyConj/S6MicklerWindows.lean) states the identity
for both families, and [`windowShape` and `windowMarks`](../../StanleyConj/S6MicklerWindows.lean)
give the shapes and the marked cells. Run `python3 scripts/render_window_family.py` from the
repository root to draw the figure. The script first checks, for every choice of the
parameters in {0, 1, 2}, that the drawn diagrams expand to the partitions in the table.

## A window with 13 output boxes

The first family contains the triple

$$ T_{13} := \bigl((3,2,2,1),(2,1,1,1);(4,3,3,1,1,1)\bigr), $$

with parameters `(m₁,m₂,m₃,n₁,n₂,r₁,r₂) = (1,0,1,1,0,1,0)`. Mickler's *Macdonald
Littlewood–Richardson coefficients via congruences* (`wall_factorization_2.tex`, 7 December
2026, Example 2.20 and Figure 1, pp. 8–9) calls it $E_3$. Its Schur coefficient is two. Twelve
of its boxes correspond to the boxes of $T_\star$, and the other fourteen are exterior.

The conjectured formula applies the 26 flip sets to the twelve boxes and computes each hook in
the larger partition. For example, the upper hook at `c₄` is $4\alpha+5$ in $T_{13}$ and
$3\alpha+2$ in $T_\star$. Each of the 26 products is multiplied by the same fourteen exterior
hooks, with the opposite hooks on the output throughout. For example, the second box in the
bottom row of the output is exterior and has the hook choice L. Its arm and leg are both two, so
it contributes the upper hook $3\alpha+2$.

The [Sage check](../../checks/stanley_examples.py) reads the diagrams and hook choices from
[`S6MicklerWindows.lean`](../../StanleyConj/S6MicklerWindows.lean). For $T_{13}$ and for
$T_\star$ the formula agrees with double Pieri and with an independent calculation by Jack
orthogonality, as exact polynomials in $\alpha$. Lean proves the case of $T_\star$ only. Run
`lake build StanleyConj.S6MicklerWindows` followed by
`sage -python -B checks/stanley_examples.py` from the repository root. The script also checks the
[six-hook example](../hook_family/examples.md#six-hooks-and-four-coefficients), the
[pivot](#a-pivot-at-the-petersen-triple) and the
[union with a rectangle](../stanley_8_5/cases/rectangles.md#example).

[`checks/mickler_windows.py`](../../checks/mickler_windows.py) tests the same formula at 21 members
of the first family and 30 of the second, with parameters in {0, 1} and output size at most 9,
against Sage's integral Jack basis over the field of rational functions in $\alpha$.

## A pivot at the Petersen triple

Keep $\mu=\nu=(2,1)$ and move the last box of the bottom row of $(3,2,1)$ to a new fourth row.
The output becomes $(2,2,1,1)$. The arm of the bottom-left box decreases from 2 to 1 and its leg
increases from 2 to 3, so its lower hook before the move equals its upper hook after the move.
Both are $1-q^2t^3$, or $2\alpha+3$ for Jack.

Write $G_\lambda$ and $g_\lambda$ for the Macdonald coefficient and the integral Jack pairing
with these inputs. We abbreviate $(3,2,1)$ to `321` and $(2,2,1,1)$ to
`2211`. The output statistics $n(\lambda)$ are 4 and 7. In [Mickler, *Congruences
of shifted Jack Littlewood–Richardson coefficients*, v3, §3.4, Example 5](https://arxiv.org/html/2606.17822v3#S3.SS4),
cancelling the common input powers of $t$ gives

$$ t^{-4}G_{321}\equiv t^{-7}G_{2211}\pmod{1-q^2t^3}. $$

Lean derives the [congruence of the ordinary Macdonald coefficients](../../StanleyConj/UnionMacWalls.lean#L108)
from the shifted theorem for triples with $|\mu|+|\nu|=|\lambda|$. For Jack,
[Mickler, *Hidden Structure*,
v1, equations (2)–(3)](https://arxiv.org/pdf/2605.10608v1#page=1) gives

$$ g_{321}-g_{2211}=2\alpha^4(1+2\alpha)(3+2\alpha)(\alpha^2+6\alpha-4). $$

At $\alpha=-3/2$ the common Jack hook $2\alpha+3$ vanishes, and both values are $1215/4$.
The move changes the Schur coefficient from two to one. The
[diagram for `2211`, equation (106)](https://arxiv.org/pdf/2605.10608v1#page=36)
has the hook choice U on every box, so the pairing uses six upper input hooks and
six lower output hooks.
