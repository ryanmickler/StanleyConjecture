# Stanley sums from the tangent cone

**Lean proof.** The theorem on the class of the tangent cone uses no admitted result. Its
consequences for Jack functions use Theorems 1 and 2 of Haiman,
[arXiv:math/0010246v2](https://arxiv.org/abs/math/0010246v2), which Lean admits.

Every Jack pairing $\langle J_\mu J_\nu,J_\lambda\rangle_\alpha$ is a combination of products of
hooks with integer coefficients. The products are the values of Stanley diagrams, and the
coefficients come from a degeneration of a tangent cone to a union of coordinate subspaces. The
guide summarizes the result in [Jack Stanley sums](../../HIGHLIGHTS.md#jack-stanley-sums).

## The theorem

Let $T=(\mu,\nu;\lambda)$ be a triple of partitions with $|\lambda|=|\mu|+|\nu|$. Let $V_T$ be the
tangent space of the product of the three Hilbert schemes of points of the plane at the monomial
point $I_T$ of T. It has dimension $4|\lambda|$. Let $\mathrm{TC}_T$ be the tangent cone at $I_T$
of the union correspondence, a subscheme of $V_T$.

The torus of the plane acts on $V_T$, and so do the dilations. Write $\varepsilon_1$ and
$\varepsilon_2$ for the characters of the torus and $\sigma$ for the character of the dilations. For
a box b of μ, ν or λ with arm a and leg l in its own partition, put

$$ U_b=(a+1)\varepsilon_1-l\varepsilon_2,\qquad L_b=a\varepsilon_1-(l+1)\varepsilon_2. $$

The weights of the torus on $V_T$ are $U_b$ and $-L_b$ for the $2|\lambda|$ boxes b. Write $[X]$ for
the equivariant class of a cone X in $V_T$. It is a polynomial in $\varepsilon_1$, $\varepsilon_2$
and $\sigma$, also called the multidegree.

**Theorem.** There are nonnegative integers $c_A$, for the sets A of boxes of the three partitions,
with

$$ [\mathrm{TC}_T]=\sum_A c_A\prod_{b\in A}(U_b+\sigma)\prod_{b\notin A}(-L_b+\sigma). $$

The Lean theorem is
[`UnionCorr.StanleySum.stanleyDegeneration_holds`](../../StanleyConj/StanleySumDegeneration.lean).
The integers need not be unique, since different boxes can have the same weights.

The statement is Theorem 1.2 (i)–(ii) of an unpublished note of 8 December 2026
(`stanley_sums_note.tex`). For a torus that preserves the symplectic form, it is due to Maulik and
Okounkov ([arXiv:1211.1287v3](https://arxiv.org/abs/1211.1287v3), Lemma 3.4.3) and to Stroppel and
Wehrhan ([arXiv:2312.03144v1](https://arxiv.org/abs/2312.03144v1), Propositions 7.4 and 7.5 with
Lemmas 7.6 and 7.7). The torus of the plane multiplies the form by the character
$\varepsilon_1+\varepsilon_2$. The proof below is ours. It follows their idea of degenerating one
pair of coordinates at a time, and it replaces their geometric arguments by commutative algebra.

## Consequences

Write $c_T$ for the Schur coefficient of T, and $[D]$ for the value of a Stanley diagram D, a product
of one hook for each box. Setting $\varepsilon_1=\alpha$, $\varepsilon_2=-1$ and $\sigma=0$ sends
$U_b$ to the upper hook $(a+1)\alpha+l$ of b and $L_b$ to the lower hook $a\alpha+l+1$. So each
set A gives the value of a diagram $D(A)$, up to sign. All the statements below are in
[`StanleySumDegeneration.lean`](../../StanleyConj/StanleySumDegeneration.lean).

**Every Jack pairing is a Stanley sum.** There are integers $c_D$ with

$$ \langle J_\mu J_\nu,J_\lambda\rangle_\alpha=\sum_D c_D[D],\qquad \sum_D c_D=c_T. $$

The coefficient $c_D$ is nonnegative if the weight of D is even and nonpositive if it is odd
(`jack_stanley_sum_with_sign_rule_exists_holds`).

**The general structure conjecture.** Mickler conjectured in
[arXiv:2401.01582v3](https://arxiv.org/abs/2401.01582v3), Conjecture 1.7, that every Jack pairing is
a Stanley sum in which the weights satisfy $\sum_D c_D\mathrm{wt}(D)=0$. The previous statement
proves the conjecture without this condition
(`mickler_2401_01582v3_conj_1_7_general_structure_jack_without_weight_holds`). If the three
partitions contain boxes with arm and leg (1, 0), (0, 1) and (0, 0), the weights can be corrected, and
the full conjecture holds
(`mickler_2401_01582v3_conj_1_7_general_structure_jack_at_three_boxes`). It is open in general.

**A plane on which the class is a product.** If $\varepsilon_1+\varepsilon_2+2\sigma=0$, then
$U_b+\sigma$ and $-L_b+\sigma$ differ only in sign. All terms of the sum are then proportional, and
(`kappaZeroClass_holds`)

$$ [\mathrm{TC}_T]=(-1)^{|\lambda|}c_T\prod_b\frac{(2a+1)\varepsilon_1-(2l+1)\varepsilon_2}{2}. $$

This formula is used to
[deduce the factorization of King, Tollu and Toumazet from Geometric KTT](../geometric_ktt/geometric_ktt.md#geometric-ktt-implies-the-numerical-theorem).

**Example.** Let $T=((2,1),(2,1);(3,2,1))$, with $c_T=2$. In
[Mickler's 26-term sum](petersen_triple.md#the-26-term-sum) one diagram has coefficient 7, ten
have coefficient −2 and fifteen have coefficient 1. The coefficients add up to 7 − 20 + 15 = 2.

## The proof

Let ω be the symplectic form on $V_T$ that is the sum of the forms of the two input Hilbert schemes
minus the form of the output. A cone is isotropic if ω vanishes on the tangent spaces at its
smooth points.

1. **The tangent cone is isotropic.** At a triple of ideals $(I_1,I_2,I_1\cap I_2)$ with
   $I_1$ and $I_2$ of disjoint support, ω vanishes on the tangent space of the union correspondence.
   Such triples are dense. The torus preserves the correspondence, and ω has weight
   $\varepsilon_1+\varepsilon_2$. So the 1-form obtained from ω and the vector field of the horizontal
   scaling vanishes on the correspondence too. The tangent cone is a limit of the correspondence
   under dilations. Step 2, applied to this 1-form, shows that ω vanishes on it.
2. **A limit of isotropic cones is isotropic.** Give each coordinate $x_i$ a weight, so that two
   coordinates that ω pairs have weights with a fixed sum N. The initial ideal of an ideal I
   describes the limit of its zero set under the corresponding one-parameter group. If ω vanishes on
   the zero set of I, then ω vanishes on the limit, and so does the Hamiltonian function of the
   one-parameter group. In the proof, a component of the limit gives a discrete valuation ring O with
   a nonzero element t of its maximal ideal, and the coordinates of the original cone are
   $t^{w_i}x_i$ with $x_i$ in O and $w_i$ the weight of $x_i$. Two kinds of derivations of the
   quotients of O by powers of its maximal ideal give the two conclusions.
3. **Degenerate one pair of coordinates at a time.** Choose coordinates $x_b$, $y_b$ of $V_T$ with
   weights $U_b$ and $-L_b$ in which ω is $\sum_b dx_b\wedge dy_b$. For one box b, take weight 2 on
   $x_b$, weight 0 on $y_b$ and weight 1 on the others. The Hamiltonian function is a multiple of
   $x_b y_b$, because the terms of the other boxes cancel. So $x_b y_b$ vanishes on the limit. The
   class of the cone does not change.
4. **Read off the class.** After this has been done for every box, every $x_b y_b$ vanishes on the
   cone. The cone has dimension $2|\lambda|$, half the dimension of $V_T$. So each component of this
   dimension is a coordinate subspace, on which exactly one of $x_b$ and $y_b$ vanishes for every b.
   The class is additive over these components, and $c_A$ is the multiplicity of the
   subspace where $x_b=0$ for b in A and $y_b=0$ for the other boxes.

If $I_T$ is not on the union correspondence, the tangent cone is empty and all $c_A$ are zero.

## The Lean files

| Step | File | Main theorem |
| --- | --- | --- |
| The local statement in a discrete valuation ring | [`LagrangianValuation`](../../StanleyConj/LagrangianValuation.lean) | `residue_eq_zero_of_forall_derivation` |
| A discrete valuation ring at a component of the limit | [`LagrangianDVR`](../../StanleyConj/LagrangianDVR.lean) | `exists_dvr_of_mem_minimalPrimes` |
| The condition that a bilinear form vanishes on tangent vectors | [`LagrangianNull`](../../StanleyConj/LagrangianNull.lean) | `IsNullOn` |
| The family that degenerates a variety to its initial ideal | [`LagrangianRees`](../../StanleyConj/LagrangianRees.lean) | `exists_rees` |
| Step 2 | [`LagrangianLimit`](../../StanleyConj/LagrangianLimit.lean) | `isNullOn_of_mem_minimalPrimes_initSpan` |
| Step 1 | [`LagrangianUnion`](../../StanleyConj/LagrangianUnion.lean) | `isNullOn_of_mem_minimalPrimes_tangentConeIdeal` |
| Steps 3 and 4, for any Lagrangian cone | [`LagrangianMultidegree`](../../StanleyConj/LagrangianMultidegree.lean) | `exists_mdeg_eq_sum` |
| The coordinates of step 3 | [`LagrangianDarboux`](../../StanleyConj/LagrangianDarboux.lean) | `exists_darboux_presentation` |
| The theorem and its consequences | [`StanleySumDegeneration`](../../StanleyConj/StanleySumDegeneration.lean) | `stanleyDegeneration_holds` |

The consequences also use [`StanleySumCor`](../../StanleyConj/StanleySumCor.lean), which deduces them
from the theorem, and [`jackAtOne_holds`](../../StanleyConj/StanleySumJackAtOne.lean), the value of
the Jack pairing at $\alpha=1$.
