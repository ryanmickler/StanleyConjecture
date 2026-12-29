# Bar monomials and Molev's rule

Lean proves two published theorems on shifted functions that this library used to admit. The first,
of Naqvi, Sahi and Sergel, is an input of the interpolation proof that the shifted Jack coefficients
are integer Laurent polynomials in $\alpha$. The second is the part of Molev's double
Littlewood–Richardson rule used for the
[shifted strong Stanley conjecture](shifted_strong_stanley.md#2-which-shifted-schur-coefficients-can-equal-one).
Both proofs were completed on 28 December 2026 and use no admitted result.

## 1. The bar monomial theorem

Put $r=1/\alpha$ and fix $N>0$. For a composition $\gamma\in ℕ^N$ let $\bar\gamma$ be the point with
coordinates $`\gamma_i+r\,k_i`$. Here $k_i$ is the number of indices that come after $i$ when the entries
of $\gamma$ are sorted in weakly decreasing order, and equal entries keep their order. For a partition
$\kappa$ with at most $N$ rows, $\bar\kappa_i=\kappa_i+r(N-1-i)$ for $i=0,\ldots,N-1$. Let $S$ be the
sign change $(Sf)(x)=f(-x)$.

**Theorem.** There is a $ℚ(\alpha)$-linear operator $\Xi$ on polynomials in $N$ variables with the
following two properties.

1. All coefficients of $\Xi(x^\eta)$ are polynomials in $r$ with coefficients in $ℕ$.
2. Let $f$ be symmetric and homogeneous of degree $d$. Let $g$ be a symmetric polynomial of degree at
   most $d$ whose part of degree $d$ is $f$, and suppose that $g(\bar\kappa)=0$ for every partition
   $\kappa$ with at most $N$ rows and $|\kappa| < d$. Then $`S\,\Xi\,S f=g`$.

**Source.** Y. Naqvi, S. Sahi and E. Sergel, *Interpolation polynomials, bar monomials, and their
positivity*, [arXiv:2104.08598v1](https://arxiv.org/pdf/2104.08598v1#page=9), Proposition 3.5, p. 9,
and Theorem C, pp. 2 and 11.

**Proof.** The polynomial $\Xi(x^\eta)$ is the bar monomial $`\bar x^{\eta}`$. For $\eta\neq 0$ let $m$
be the largest entry of $\eta$ and $k$ the first index with $\eta_k=m$. Let $l$ be the number of
$j>k$ with $\eta_j=m$ plus the number of $j < k$ with $\eta_j=m-1$. Let $`\eta^*`$ be $\eta$ with
$\eta_k$ replaced by $m-1$. Let $P[\eta]$ be the set of compositions obtained from $`\eta^*`$ by moving
$t>0$ boxes from entry $k$ to another entry $j$, where $\eta_j+t+1\le m$ if $j>k$ and
$\eta_j+t+1 < m$ if $j < k$. We define the bar monomials by $`\bar x^{0}=1`$ and

```math
\bar x^{\eta}=\bigl(x_k+m-1+r(N-1-l)\bigr)\,\bar x^{\eta^*}+r\sum_{\gamma\in P[\eta]}\bar x^{\gamma}.
```

This is (4.9) of the source. The paper defines $\Xi$ with nonsymmetric Jack polynomials and proves (4.9)
as Theorem 4.19, p. 18. We start from (4.9) and do not use Jack polynomials.

Let $\Phi(\eta)=(\eta_1,\ldots,\eta_{N-1},\eta_0+1)$. Let $s_i$ exchange the entries $i$ and $i+1$ of a
composition, or the variables $x_i$ and $x_{i+1}$. Set

```math
\Phi^+f=x_{N-1}\,f(x_{N-1}+1,x_0,\ldots,x_{N-2}),\qquad \sigma_i^+f=s_if+r\,\frac{s_if-f}{x_i-x_{i+1}}.
```

1. *Positivity and top part.* The compositions on the right have size $|\eta|-1$. By induction the
   coefficients of $`\bar x^{\eta}`$ are in $ℕ[r]$, and its part of highest degree is $x^\eta$.
2. *Uniqueness.* A polynomial of degree at most $d$ is zero if it vanishes at $-\bar\gamma$ for every
   composition with $|\gamma|\le d$. To prove this, clear denominators in $r$ and set $r=0$. The points
   become $-\gamma$, and the statement over $ℚ$ follows by induction on $N$ and $d$.
3. *Recursions.* The operator $\Phi^+$ sends $`\bar x^{\eta}`$ to $`\bar x^{\Phi(\eta)}`$, and
   $`\sigma_i^+`$ sends it to $`\bar x^{s_i\eta}`$. The proof is by induction on $|\eta|$. As in §4 of the
   source, it compares the index $k$, the number $l$ and the set $P[\eta]$ for $\eta$, $\Phi(\eta)$ and
   $s_i\eta$.
4. *Vanishing.* The same induction shows that $`\bar x^{\eta}`$ vanishes at $-\bar\gamma$ for
   $|\gamma| < |\eta|$. If $f$ vanishes at these points for $|\gamma| < d$, then so does
   $`\sigma_i^+f`$, and $\Phi^+f$ vanishes at them for $|\gamma| < d+1$. Every $\eta\neq 0$ is obtained
   from a smaller composition by $\Phi$ and exchanges $s_i$. For $\eta_i=\eta_{i+1}$ the relation for
   $`\sigma_i^+`$ follows from the uniqueness in step 2.
5. *Symmetric polynomials.* If $f$ is symmetric, then $`\sigma_i^+`$ fixes $\Xi f$ for every $i$, so
   $\Xi f$ is symmetric. The difference of $`S\,\Xi\,S f`$ and $g$ has degree less than $d$ and vanishes
   at $\bar\gamma$ for all $|\gamma| < d$. It is zero by step 2. ∎

**A sign slip in the source.** The operator $\partial_i$ of (2.14) satisfies $\partial_i x_i=-1$, but
the proof of Lemma 4.16, p. 17, uses the value $1$. The exceptional terms are printed as
$`-r\,\bar x^{\eta^*}`$ in Lemma 4.14, p. 16, and $`+r\,\bar x^{\eta^*}`$ in Lemma 4.16. They should be
$`+\bar x^{\eta^*}`$ and $`-r\,\bar x^{\eta^*}`$. The first is multiplied by $r$ in Lemma 4.17, where the
two terms cancel, so Lemma 4.17, Theorem 4.19 and Theorem C hold as stated. We refer here to v1 and have
not compared the published version.

| Statement | Lean declaration |
| --- | --- |
| The theorem | [`ShiftedJack.naqvi_sahi_sergel_2104_08598v1_thm_c_bar_monomials`](../../StanleyConj/ShiftedJackCited.lean) |
| Its proof | [`ShiftedJack.NSSProof.barMonomialTheorem_holds`](../../StanleyConj/ShiftedJackNSSProof.lean) |
| Integer Laurent polynomials by interpolation | [`ShiftedJack.pairing_laurent_by_interpolation`](../../StanleyConj/ShiftedJackMain.lean) |

## 2. Molev's rule

Let $z=(z_k)$ be a sequence of integers indexed by $ℤ$. For diagrams $\mu$, $\nu$ and $\lambda$ let
$`C^\lambda_{\mu\nu}(z)`$ be the sum (2.2) of Molev over the barred reverse tableaux of shape $\mu$ that
lead from $\nu$ to $\lambda$ and are bounded by $\lambda$. Each unbarred entry contributes a factor
$z_p-z_q$. [§2 of the note on the shifted conjecture](shifted_strong_stanley.md#2-which-shifted-schur-coefficients-can-equal-one)
gives the definition.

**Theorem.**

1. For every $z$, $`C^\lambda_{\mu\nu}(z)=C^\lambda_{\nu\mu}(z)`$.
2. If $|\lambda|=|\mu|+|\nu|$, then $`C^\lambda_{\mu\nu}(z)`$ is the Littlewood–Richardson coefficient of
   $\mu$, $\nu$ and $\lambda$. There are no unbarred entries in this case, and the sum does not depend on
   $z$. Lean states this part for $z_k=-k$, which gives the shifted Schur functions.

**Source.** A. I. Molev, *Littlewood–Richardson polynomials*,
[arXiv:0704.0065v3](https://arxiv.org/pdf/0704.0065v3#page=7), Theorem 2.1, (2.2) and the remark on
symmetry after it, p. 7, and Corollary 2.9, p. 13.

**Proof.** Fix $n$ and consider diagrams with at most $n$ rows. Let $s_\rho(x\Vert b)$ be the double Schur
polynomial in $n$ variables with parameters $b=(b_k)$, defined as a sum over reverse tableaux by (1.9) of
the source. For two sequences $a$ and $b$ define $`c^\lambda_{\mu\nu}(a,b)`$ by

```math
s_\mu(x\Vert b)\,s_\nu(x\Vert a)=\sum_\lambda c^\lambda_{\mu\nu}(a,b)\,s_\lambda(x\Vert a).
```

Let the $a_k$ be independent variables, and let $a_\rho$ be the point with coordinates $a_{i-\rho_i}$ for
$i=1,\ldots,n$. Write $|a_\rho|$ for the sum of its coordinates. Multiplication by $x_1+\cdots+x_n$ gives
the recurrence (2.5),

```math
\bigl(|a_\lambda|-|a_\nu|\bigr)\,c^\lambda_{\mu\nu}=\sum_{\nu^+}c^\lambda_{\mu\nu^+}-\sum_{\lambda^-}c^{\lambda^-}_{\mu\nu},
```

where $\nu^+$ runs over the diagrams obtained by adding a box to $\nu$, and $\lambda^-$ over those obtained
by removing a box from $\lambda$.

1. *Initial values.* The polynomial $`s_\mu(x\Vert a)`$ vanishes at $a_\rho$ unless $\mu\subseteq\rho$.
   Hence $`c^\nu_{\mu\nu}(a,b)=s_\mu(a_\nu\Vert b)`$. These values and the recurrence determine all the
   coefficients.
2. *Columns.* For a set of rows $S$, a column of a barred tableau with entries $S$ defines an operator on
   the space with basis the diagrams $\nu$. Let $C_h(b)$ be the sum of these operators over all $S$ with
   $h$ elements. It commutes with the operator $P$ of multiplication by $x_1+\cdots+x_n$ in the basis
   $`s_\nu(x\Vert a)`$, and its diagonal entries are $`s_{(1^h)}(a_\nu\Vert b)`$. By step 1 it is
   multiplication by $`s_{(1^h)}(x\Vert b)`$. Therefore any two of these operators commute. The same
   holds for the sums over the sets $S$ contained in the first $m$ rows, for each $m$.
3. *A determinant.* Let $\mu'$ be the conjugate partition. Consider the determinant of the operators
   $`C_{\mu'_i+j-i}`$ for $`1\le i,j\le\mu_1`$, where the indices of the parameters in column $j$ are
   shifted by $1-j$. Its expansion is a sum over permutations and sequences of column sets. The terms
   whose column sets form a reverse tableau of shape $\mu$ have the identity permutation. The other terms
   cancel in pairs. For such a term take the largest $t$ at which the tableau condition fails. By step 2
   the sums over the rows with index less than $t$ commute, and exchanging the two columns concerned changes
   the sign. What remains is the sum over all barred reverse tableaux of shape $\mu$, bounded or not.
4. *Molev's Lemma 2.4.* The sum in step 3 commutes with $P$, so it satisfies the recurrence.
   It also has the same values for $\lambda=\nu$. Hence it is $`c^\lambda_{\mu\nu}(a,b)`$.
5. *Specialization.* Set $b=a$. A tableau that is not bounded by $\lambda$ has a factor zero, and the sum
   is $`C^\lambda_{\mu\nu}(a)`$. It is symmetric because the product of polynomials is commutative. The
   identity holds for independent variables, hence for all integers $z_k$. For $a=0$ the double Schur
   polynomials are Schur polynomials, which gives the second statement. ∎

**Difference from the source.** Molev proves the formula in step 4 by the method of Molev and Sagan,
*A Littlewood–Richardson rule for factorial Schur functions*,
[arXiv:q-alg/9707028v1](https://arxiv.org/pdf/q-alg/9707028v1#page=11), Propositions 3.5 and 3.6, p. 10.
They verify the recurrence with a bijection on barred tableaux. Steps 2 and 3 replace this bijection. The
other steps are those of the source.

| Statement | Lean declaration |
| --- | --- |
| The theorem | [`ShiftedJack.Molev.molev_0704_0065v3_thm_2_1_double_lr`](../../StanleyConj/ShiftedMolev.lean) |
| The recurrence | [`ShiftedJack.Molev.Proof.doubleLRCoeff_rec`](../../StanleyConj/ShiftedMolevProof.lean) |
| Column operators commute, step 2 | [`ShiftedJack.Molev.Proof.colOp_comm`](../../StanleyConj/ShiftedMolevRule.lean) |
| The determinant, step 3 | [`ShiftedJack.Molev.Proof.detColOp_eq_unboundedLR`](../../StanleyConj/ShiftedMolevRule.lean) |
| Lemma 2.4, step 4 | [`ShiftedJack.Molev.Proof.unboundedLR_eq_doubleLRCoeff`](../../StanleyConj/ShiftedMolevRule.lean) |
| Bounded tableaux, step 5 | [`ShiftedJack.Molev.Proof.unboundedLR_eq_sum_valid`](../../StanleyConj/ShiftedMolevRule.lean) |

## 3. Consequences for the library

* `ShiftedJack.pairing_laurent_by_interpolation` has no admitted input. The second proof of the same
  statement, by Jack characters, still uses a cited theorem of Ben Dali.
* The classification of the shifted Schur coefficients equal to one (`ShiftedJack.Molev.defect`,
  `ShiftedJack.Molev.strict`, `ShiftedJack.Molev.deletion` and `ShiftedJack.Molev.strict_iff`) has no
  admitted input.
* The shifted strong Stanley conjecture depends on three cited results, the same as
  [Conjecture 8.5](../stanley_8_5/smoothness_and_8_5.md).

We checked these dependencies with `#sorry_deps` from
[`tools/SorryDeps.lean`](../../tools/SorryDeps.lean).
