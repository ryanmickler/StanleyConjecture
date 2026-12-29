# The margin kernel and the component characters

19 December 2026. Written deductions from the project's written theorems.
The geometry uses Claim K and the slice construction as in the
[ambient theorem](../../inprogress/macdonald_flow_polytope/ambient_theorem.md), §§1–4.
The [Lean formalization](formalization.md) proves the component identity
for the constructed grading. The Newton polytope assertions and
the exposed coefficient calculation are written arguments only.

## The common formula

Take nonempty μ and ν with $c^λ_{μν}>0$. Index the n growing
columns by their actual zero-based positions i. Set

```math
k:=|μ|,\qquad R:=k-μ'_1,\qquad s:=μ'_2,\qquad u:=1/t,\qquad β:=qu.
```

The two column lengths and their difference are

```math
V_i:=ν'_{i+1},\qquad L_i:=λ'_{i+1},\qquad h_i:=L_i-V_i.
```

Define the physical nodes and levels by

```math
Z_i:=q^{1+i}u^{1+V_i},\qquad X_i:=q^{-i}u^{-L_i},\qquad
m_{ijp}:=u^p Z_i X_j.
```

Use independent nodes first. Let $ℬ_{n,s}$ consist of margins of
integer n by n tables with entries in $[0,s]$. For the signed weights
of the ambient note (2), put

```math
A_{μ,n}(r,c):=\sum_{x:\,(r(x),c(x))=(r,c)}W_μ(x),\qquad
𝒩_{μ,n}(Z,X)=\sum_{(r,c)\in ℬ_{n,s}} A_{μ,n}(r,c)\,Z^r X^c.
```

Here x ranges over the forward lattice points of $𝒫_{n,R,s}$.
The table only certifies feasibility. Counting each return table would
change the coefficient. This is the margin sum of
`f8eca6e:notes/bdd_triple_kernel.md`, §§1–4, (1), (4)–(6).
See also `MacdonaldFlow.fibreWeight` and `MacdonaldFlow.sum_by_margins`.
For $ζ_{ij}:=Z_i X_j$, multiplying the ζ entries with any table of
these margins gives the same monomial. This is the multiplicative
kernel of the hook case.

Write $`W:=I_ν/I_λ=\bigoplus_A W_A`$ for the skew module split by
edge-connected components. Give component A weight $w_A$. If i belongs
to A, use $w_A Z_i$ and $X_i/w_A$ at the physical nodes. Each margin
then has component exponent $`d_A:=\sum_{i\in A}(r_i-c_i)`$.
A common scalar acts trivially. Write $𝒩(w)$ for this evaluation.

## The component identity

Let $`K_{\rm sl}`$ denote the numerator of the transverse slice before
the flow change of ambient space. Use the matrix coefficient convention
source weight divided by target weight. With H the vertical centralizer,
E the simultaneous centralizer and $H_s$ the part killed by $y^s$, put

```math
D_s:=\sum_{i,j,\,0\le p < s}m_{ijp}\,w_{A(i)}/w_{A(j)},\qquad
J_s:=D_s-qH_s,\quad P_s:=q(H-H_s),\quad U:=β(H-E)^*.
```

These are characters with multiplicities. Let $𝖾$ multiply one minus
each weight, and $M_μ:=q^{a(μ)}t^{k(k+1)/2}$ with a the sum of arms.
Then

```math
𝖾(P_s)\,𝒩(w)=M_μ\,𝖾(J_s)\,𝖾(U)\,K_{\rm sl}(w). \qquad\text{(1)}
```

The component torus fixes the two multiplication matrices under
conjugation. Choose complements by weight spaces as in
`98eda0f:notes/bdd_module.md`, §4 and §6, Theorem 8. Insert arbitrary
nonnegative column gaps between successive components. This extends
the lower rows of both partitions by the same amounts, preserves the
skew module and the Littlewood–Richardson multiplicity (the skew Schur
function factors by components), and specializes successive ratios
of right to left characters to independent powers of q. The common
slice specializes to the slice of each new diagram. The weights of all
the displayed spaces specialize as well. Apply the ambient theorem
(4), (7) to each diagram, cancelling its nested normal Euler factor.
This gives (1) on the grid with exactly the same monomial $M_μ$.
A Laurent polynomial over $ℚ(q,t)$ vanishing on this grid is zero by
successive univariate interpolation. This proves (1).

The flow ambient has numerator $𝒩(w)/M_μ$. For the Hilbert ambient
choose the trivial extra action on the nested normals C as in
[the tests](formalization.md). Then $`K_V(w)=𝖾(C)K_{\rm sl}(w)`$.
In the normalization of the ambient note (1), (3), (8), this gives

```math
D_T K_V(w)=E_s(T)\,\frac{R_s(w)}{R_s(1)}\,𝒩(w),\qquad
R_s(w):=\frac{𝖾(P_s)}{𝖾(J_s)𝖾(U)},\quad E_s(T):=(B/A)C_{h,s}.
```

The correction depends on the choice on C. Independent column scalings
within a connected component need not preserve horizontal multiplication.

## No cancellation at the vertices

Let $n_A$ count growing columns in A and let $e_A$ be its coordinate
vector. Newton polytopes below use component exponents over $ℚ(q,t)$.
Sums over distinct components are ordered Minkowski sums. Then

```math
\mathrm{Newt}_w\,𝒩=\sum_{A\ne B}s n_A n_B[0,e_A-e_B]. \qquad\text{(2)}
```

The table description gives containment. To prove equality, keep q
fixed and set $u=(1+ε)/q$. For each site put $D:=i-j+L_j-V_i-p$.
Call a site internal if i and j belong to the same component. Let d
count internal sites with $`0\le p < s`$ and $D=0$. Put
$`H_ρ:=\prod_{b\in ρ}(1-q^{\mathrm{hook}(b)})`$. Then

```math
[ε^d]𝒩=(-1)^k c^λ_{μν} H_μ
\prod_{\substack{\mathrm{internal}\\D=0}}(j-i-1_{p\ge h_j})
\prod_{\mathrm{other\ sites}}(1-q^D w_{A(i)}/w_{A(j)}). \qquad\text{(3)}
```

Here $`1_{p\ge h_j}`$ is an indicator. Both products use levels below
s. All lower coefficients vanish.

First insert sufficiently large gaps so no cross-component site below
s has D zero. In the physical formula (4) at `f8eca6e`,
$A=1$ and $B=(-1)^k H_ν H_λ$ at $q=t$. The integral forms become
$H_ρ s_ρ$, so the value of $A G_T/B$ is the scalar in (3).
For each pair the reciprocal of the correction (3) at that commit is

```math
\frac{\prod_{0\le p < h_j}(1-m_{ijp}/β)\prod_{h_j\le p < s}(1-m_{ijp})}
{\prod_{s\le p < h_j}(1-m_{ijp})}.
```

In the denominator D is positive for $`i\ge j`$. For $i < j$ it is
negative since $`L_j-V_i\le s`$ by $xy^s W=0$. Thus levels at least s
cancel at the limit. At a zero of D the exponent of $1+ε$ in m is
$1+i-j$. The linear factor from the numerator has coefficient $j-i$
below height $h_j$ and $j-i-1$ otherwise. Neither can vanish in its
range. In the first case $i=j$ would give $p=h_j$. In the second,
$j=i+1$ would give $p=L_j-V_i-1 < h_j$. This proves (3) on the
large-gap grid and hence coefficientwise by interpolation. Every
cross-component factor contributes its full segment in (3), proving
(2) by multiplicativity of Newton polytopes.

## Exposed coefficients

Order the components by distinct integer weights $ξ_A$. The term
maximizing the ξ grading in the numerator, divided by

```math
\prod_{ξ_{A(i)}>ξ_{A(j)}}\prod_{0\le p < s}
(-m_{ijp}\,w_{A(i)}/w_{A(j)}),
```

is independent of the order. This also works for independent nodes
with arbitrary groups of matched indices, interpreting a missing
top term as zero.

Use the elementary operator expansion at `f8eca6e`, §3 (6).
Scale $w_A$ by $z^{ξ_A}$ and let z tend to infinity. For each shift
path with final counts $a_j$, a dominating slot contributes an extra
$β^{-1}$ precisely for $p < a_j$. At a step selecting a set I,
each selected j in a lower group and unselected l in a higher group
contributes β from $g(X_j/X_l)$. If both are selected the same β
comes from the cross pairs in the prefactor $`β^{\binom{|I|}{2}}`$.
All other cross ratios tend to 1. Thus each shift of j contributes
one β per column in higher groups, cancelling exactly the extra
inverse factors. Only within-group operators and slots remain.
Equivalently expand each elementary function on the union of the
group alphabets and apply the smaller cleared kernels groupwise.
This gives a formula for any exposed face by allowing ties and
treating each tied class as one group.

## The oriented slice polytope

With the convention of (1) we obtain

```math
\mathrm{Newt}_w K_{\rm sl}=
\sum_{A\ne B}\dim\mathrm{Hom}_{ℂ[x,y]}(W_B,W_A)[0,e_A-e_B]. \qquad\text{(4)}
```

Indeed let $`f_{AB}:=\sum_{i\in A,j\in B}\min(h_i,h_j)`$.
At character $w_A/w_B$ the multiplicity difference for P and J is
$f_{AB}-s n_A n_B$. For U the multiplicity is $f_{AB}$ minus the
Hom dimension in (4), since dualization reverses direction.
Add support functions in (1) and use (2). The same formula holds
for $K_V$ with trivial extra action on C. Taking the width in a gap
direction recovers the sum of the two Hom dimensions of the module
note, Theorem 8. The two endpoints individually retain the direction.

## Exact checks

Run `sage -python -B checks/check_flow_margin_kernel.py`. The
[script](../../../checks/check_flow_margin_kernel.py) uses μ = (2,2),
the four input coefficients in `fd31fdf:notes/bdd_kernel_flows.md`,
§5 (13), and the shift formula. It checks (3), the common normalized
vertex coefficient and the support functions in (2), (4). It obtains
the slice by exact division in (1) and computes the centralizers by
linear equations. This tests consequences of (1). The five independent
cone calculations are in [formalization.md](formalization.md).

| ν | λ | d | Range in w for 𝒩 | Range in w for the slice |
|---|---|---|---|---|
| (2) | (3,2,1) | 3 | [−4,4] | [−2,1] |
| (2,1) | (3,3,1) | 3 | [−4,4] | [−1,2] |
| (2,1) | (3,2,1,1) | 2 | [−4,4] | [−2,2] |

All passed in Sage 10.9. In the first two rows w scales the singleton.
For the first L, maps to a singleton factor through the one-dimensional
top and maps from it land in the two-dimensional socle. Rotation
exchanges these dimensions. In the last row w and v scale the right
and middle singletons. The flow polygon has vertices ±(4,0), ±(0,4)
and ±(4,−4). No assertion about saturation of the support is needed.
