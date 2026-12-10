import StanleyConj.WGALowAux
import StanleyConj.WGALowReg
import StanleyConj.WGALowTensor

/-!
# The algebraic window germ theorem: Lemma 4.4 on lowest forms

Proves Lemma 4.4 (`lem:low`) of `window_germ_algebraic.tex` on the ideals of lowest forms: a
nonzerodivisor modulo `in(I)`, two ideals in disjoint sets of variables, and a regular sequence of
linear forms. The statements `LowFormAdd`, `LowFormDisjoint` and `LowFormRegular` are in
`WGALowDefs.lean`. The lemmas are in
`WGALowAux.lean` (part (a)), `WGALowTensor.lean` (part (b)) and `WGALowReg.lean` (part (c)).

For a polynomial `g`, `ord(g)` is `lowDeg g`, `in(g)` is `lowForm g`, and for an ideal `I`,
`in(I)` is `tangentConeIdeal I`. The part of degree `k` of `g` is `homogeneousComponent k g`,
written `[g]_k` below, and `𝔪^{≥k}` is the ideal `degGe k` of the polynomials with no term of
degree less than `k`.

* `lowFormAdd`: Lemma 4.4 (a).
* `lowFormDisjoint`: Lemma 4.4 (b).
* `lowFormRegular`: Lemma 4.4 (c).

**Sources.** `window_germ_algebraic.tex` (version of 8 December 2026, ours, unpublished, called
the note below), Lemma 4.4 (`lem:low`): statement lines 599–613 and proof lines 615–654.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

open StairTC StairTC.FreeAux

/- Proof (source). Lemma 4.4 (a) of the window germ note, proof lines 616–627. The hypothesis
$f\ne0$ is not used.

The ideal $\operatorname{in}(I)+(\operatorname{in}(f))$ is contained in
$\operatorname{in}(I+(f))$, since $I\subseteq I+(f)$ and $f\in I+(f)$. For the other inclusion
let $g\in I+(f)$, and write $g=a+hf$ with $a\in I$. We show the following statement $(\ast)$ by
induction on $n\ge0$: if $a\in I$, $h\in\mathfrak m^{\ge j}$, $a+hf\in\mathfrak m^{\ge k}$ and
$k<j+\operatorname{ord}(f)+n$, then $[a+hf]_k\in\operatorname{in}(I)+(\operatorname{in}(f))$.
Applied with $j=0$, $k=\operatorname{ord}(g)$ and $n=\operatorname{ord}(g)+1$ it gives
$\operatorname{in}(g)=[g]_{\operatorname{ord}(g)}\in\operatorname{in}(I)+(\operatorname{in}(f))$
(`Low.homogeneousComponent_mem_sup`).

Let $e:=j+\operatorname{ord}(f)$. Then $hf\in\mathfrak m^{\ge e}$, so
$a=(a+hf)-hf\in\mathfrak m^{\ge\min(k,e)}$.
\begin{itemize}
\item If $k<e$ (this includes $n=0$), then $[hf]_k=0$ and $[a+hf]_k=[a]_k\in\operatorname{in}(I)$,
  since $a\in I\cap\mathfrak m^{\ge k}$.
\item If $k=e$, then $[a+hf]_k=[a]_k+[h]_j\operatorname{in}(f)$
  (`Low.homogeneousComponent_add_mul`), and $[a]_k\in\operatorname{in}(I)$.
\item If $k>e$, then $[a+hf]_e=0$, so
  $\operatorname{in}(f)[h]_j=-[a]_e\in\operatorname{in}(I)$, and $[h]_j\in\operatorname{in}(I)$
  because $\operatorname{in}(f)$ is a nonzerodivisor modulo $\operatorname{in}(I)$. There is an
  $a'\in I\cap\mathfrak m^{\ge j}$ with $[a']_j=[h]_j$ (`Low.exists_of_mem_tangentConeIdeal`, the
  statement of the note, lines 594–597, that a homogeneous element of $\operatorname{in}(I)$ is
  the lowest form of an element of $I$). Then $a+hf=(a+a'f)+(h-a')f$ with $a+a'f\in I$ and
  $h-a'\in\mathfrak m^{\ge j+1}$, and $(\ast)$ for $n-1$ applies with $j+1$ in place of $j$.
\end{itemize}

The note inducts on $\operatorname{ord}(g)-\operatorname{ord}(hf)$, with the exact orders of $g$
and $h$. Here $j$ is a lower bound for the order of $h$ and $k$ a lower bound for the order of
$a+hf$, and the statement is about the part of degree $k$, which is $0$ or the lowest form. The
note's two cases at $k=e$ (the part of degree $e$ is $0$ or not) become the cases $k>e$ and
$k=e$. -/
/-- **Lemma 4.4 (a)** of the window germ note. Let `I` be an ideal of a polynomial ring and
`f ≠ 0` a polynomial such that `in(f)` is a nonzerodivisor modulo `in(I)`. Then
`in(I + (f)) = in(I) + (in(f))`. -/
theorem lowFormAdd : LowFormAdd := by
  intro σ I f _ hreg
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    exact Low.homogeneousComponent_mem_sup I f hreg (lowDeg (a + h * f) + 1) a h 0
      (lowDeg (a + h * f)) ha (fun _ _ => Nat.zero_le _) (mem_degGe_lowDeg _) (by omega)
  · refine sup_le (Ideal.span_mono (Set.image_mono (SetLike.coe_subset_coe.2 le_sup_left)))
      ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span ⟨f, Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), rfl⟩

/- Proof (source). Lemma 4.4 (b) of the window germ note, proof lines 629–648. Write
$J:=I_1\mathbb C[x,y]+I_2\mathbb C[x,y]$ and
$\mathfrak t:=\operatorname{in}(I_1)\mathbb C[x,y]+\operatorname{in}(I_2)\mathbb C[x,y]$. For
linear maps $\alpha$ on $\mathbb C[x]$ and $\beta$ on $\mathbb C[y]$ let $\alpha\otimes\beta$ be
the linear map on $\mathbb C[x,y]$ with $x^ay^b\mapsto\alpha(x^a)\beta(y^b)$ (`Low.tens`); then
$(\alpha\otimes\beta)(pq)=\alpha(p)\beta(q)$ for $p\in\mathbb C[x]$, $q\in\mathbb C[y]$.

The ideal $\mathfrak t$ is contained in $\operatorname{in}(J)$: for $a\in I_1$ the image of
$\operatorname{in}(a)$ in $\mathbb C[x,y]$ is the lowest form of the image of $a$, which lies in
$J$, and the same holds for $I_2$ (`Low.rename_lowForm_mem`).

For the other inclusion let $g\in J$ and $d:=\operatorname{ord}(g)$. We show
$[g]_d\in\mathfrak t$ (`Low.homogeneousComponent_mem_of_mem`). Choose linear maps $\pi_1$ on
$\mathbb C[x]$ and $\pi_2$ on $\mathbb C[y]$ that vanish on $\operatorname{in}(I_1)$ and on
$\operatorname{in}(I_2)$, with $p-\pi_1(p)\in\operatorname{in}(I_1)$ and
$q-\pi_2(q)\in\operatorname{in}(I_2)$ for all $p$, $q$: the projections onto linear complements
of $\operatorname{in}(I_1)$ and $\operatorname{in}(I_2)$ (`Low.exists_proj`). Then
$F-(\pi_1\otimes\pi_2)(F)\in\mathfrak t$ for every $F$, by
$pq-\pi_1(p)\pi_2(q)=(p-\pi_1(p))q+\pi_1(p)(q-\pi_2(q))$ (`Low.sub_tens_mem`). So it suffices to
show $(\pi_1\otimes\pi_2)([g]_d)=0$. On monomials one checks
\[
  (\pi_1\otimes\pi_2)([F]_d)=\sum_{i+j=d}\big((\pi_1\circ[\,\cdot\,]_i)\otimes
  (\pi_2\circ[\,\cdot\,]_j)\big)(F)
\]
(`Low.tens_homogeneousComponent`). Fix $i+j=d$. For $a\in I_1\cap\mathfrak m^{\ge i}$,
$[a]_i\in\operatorname{in}(I_1)$, so $\pi_1([a]_i)=0$. Hence there is a linear map $\Phi_i$ on
$\mathbb C[x]$ that vanishes on $I_1$ and has $\Phi_i(p)=\pi_1([p]_i)$ for
$p\in\mathfrak m^{\ge i}$: the map $a+p\mapsto\pi_1([p]_i)$ on $I_1+\mathfrak m^{\ge i}$ is well
defined by what was just said, and it extends to $\mathbb C[x]$ (`Low.exists_extend`). In the same
way there is $\Psi_j$ on $\mathbb C[y]$ that vanishes on $I_2$ and has $\Psi_j(q)=\pi_2([q]_j)$
for $q\in\mathfrak m^{\ge j}$. The maps $(\pi_1\circ[\,\cdot\,]_i)\otimes(\pi_2\circ[\,\cdot\,]_j)$
and $\Phi_i\otimes\Psi_j$ agree on every monomial $x^ay^b$ with $|a|+|b|\ge d$: if $|a|\ge i$ and
$|b|\ge j$ this is the property of $\Phi_i$ and $\Psi_j$; if $|a|<i$, then $|b|>j$, so
$[y^b]_j=0$ and $\Psi_j(y^b)=\pi_2([y^b]_j)=0$, and both sides are $0$; the case $|b|<j$ is the
same with the roles exchanged. So they agree on $g\in\mathfrak m^{\ge d}$ (`Low.tens_congr_on`).
Finally $\Phi_i\otimes\Psi_j$ vanishes on $J$, because $\Phi_i$ vanishes on $I_1$ and $\Psi_j$ on
$I_2$ (`Low.tens_eq_zero_of_mem`). So every term of the sum is $0$ at $g$.

The note uses graded complements $V_1$, $V_2$ and the truncation map
$\rho=\rho_1\otimes\rho_2$ with $N=d+1$, built by the explicit reduction of the note. Here the
complements need not be graded, and in place of $\rho$ there is, for each $i+j=d$, the map
$\Phi_i\otimes\Psi_j$; the maps $\Phi_i$ and $\Psi_j$ are obtained by extending a linear map from
a subspace, which is the step that replaces the construction of $\rho_1$ and $\rho_2$. With
graded complements and $N=d+1$, the map $p\mapsto[\rho_1(p)]_i$ is such a $\Phi_i$. -/
/-- **Lemma 4.4 (b)** of the window germ note. Let `I₁ ⊆ ℂ[x]` and `I₂ ⊆ ℂ[y]` be ideals in two
disjoint sets of variables. Then `in(I₁ ℂ[x,y] + I₂ ℂ[x,y]) = in(I₁) ℂ[x,y] + in(I₂) ℂ[x,y]`. -/
theorem lowFormDisjoint : LowFormDisjoint := by
  intro σ τ I₁ I₂
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    exact Low.homogeneousComponent_mem_of_mem I₁ I₂ hg (mem_degGe_lowDeg g)
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact Low.rename_lowForm_mem _ Sum.inl a (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      exact Low.rename_lowForm_mem _ Sum.inr a (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ ha))

/- Proof (source). Lemma 4.4 (c) of the window germ note, proof lines 650–653. Write
$T:=\operatorname{in}(I)$ and $T\mathbb C[x,s]$ for its extension. The hypothesis that the
$\lambda_i$ are linear forms is not used: the statement holds for any $\lambda_i\in\mathbb C[x]$.

Regular sequence. Fix $j\le r$ and let $\phi_j$ be the substitution $s_i\mapsto-\lambda_i$ for
$i<j$, the identity on the other variables (`Low.subst`). It fixes $\mathbb C[x]$, maps $\ell_i$
to $0$ for $i<j$ and fixes $\ell_j$. Every $g$ has
$g-\phi_j(g)\in(\ell_i:i<j)$ (`Low.sub_subst_mem`, by induction on $g$ from
$s_i-\phi_j(s_i)=\ell_i$), so $g\in T\mathbb C[x,s]+(\ell_i:i<j)$ if and only if
$\phi_j(g)\in T\mathbb C[x,s]$ (`Low.mem_sup_iff_subst_mem`). Let
$\ell_jg\in T\mathbb C[x,s]+(\ell_i:i<j)$. Then $\ell_j\phi_j(g)\in T\mathbb C[x,s]$. Write a
polynomial $h$ as $\sum_bh_bs^b$ with $h_b\in\mathbb C[x]$; then $h\in T\mathbb C[x,s]$ if and
only if every $h_b\in T$. The coefficient of $s^{b+e_j}$ in $(s_j+\lambda_j)h$ is
$h_b+\lambda_jh_{b+e_j}$, so if it lies in $T$ and $h_{b+e_j}\in T$, then $h_b\in T$. Since
$h_{b+Ne_j}=0$ for $N$ greater than the degree of $h$, descending induction gives $h_b\in T$ for
all $b$ (`Low.mem_map_inl_of_monic_mul_mem`). With $h=\phi_j(g)$ this gives
$\phi_j(g)\in T\mathbb C[x,s]$, so $g\in T\mathbb C[x,s]+(\ell_i:i<j)$
(`Low.isNonzerodivisorMod_linForm`).

Isomorphism. The homomorphism $\mathbb C[x,s]\to(\mathbb C[x]/T)[s_{r+1},\dots,s_M]$ with
$x_a\mapsto x_a$, $s_i\mapsto-\lambda_i$ for $i\le r$ and $s_k\mapsto s_k$ for $k>r$ vanishes on
$T$ and on the $\ell_i$ (`Low.fwd0_eq_zero`). The homomorphism in the other direction is the
map $\mathbb C[x]/T\to\mathbb C[x,s]/(T,\ell_1,\dots,\ell_r)$ on coefficients, with
$s_k\mapsto s_k$ for $k>r$ (`Low.bwd`). The two composites are the identity on the generators:
on $s_i$, $i\le r$, because $-\lambda_i-s_i=-\ell_i$ (`Low.quotEquiv`).

The note obtains the regularity of $\ell_{j+1}$ from the isomorphism modulo
$\ell_1,\dots,\ell_j$, where $\ell_{j+1}$ is a polynomial of degree $1$ in $s_{j+1}$ with leading
coefficient $1$. Here the substitution $\phi_j$ is used directly in $\mathbb C[x,s]$, and the
degree-$1$ argument is made on the coefficients in $\mathbb C[x]$ of the monomials in $s$. -/
/-- **Lemma 4.4 (c)** of the window germ note. Let `I ⊆ ℂ[x]` be an ideal, `s_1, …, s_M` further
variables, and `ℓ_i = s_i + λ_i` for `i ≤ r`, with linear forms `λ_i ∈ ℂ[x]`. Then
`ℓ_1, …, ℓ_r` is a regular sequence modulo `in(I) ℂ[x,s]`, and
`ℂ[x,s]/(in(I), ℓ_1, …, ℓ_r) ≅ (ℂ[x]/in(I))[s_{r+1}, …, s_M]`, by `s_i ↦ -λ_i` for `i ≤ r`. -/
theorem lowFormRegular : LowFormRegular := by
  intro ξ ι r I lam _
  refine ⟨fun j => Low.isNonzerodivisorMod_linForm _ lam j,
    Low.quotEquiv (tangentConeIdeal I) lam, ?_, ?_, ?_⟩
  · intro a
    rw [Low.quotEquiv_mk]
    simp [Low.fwd0]
  · intro i
    rw [Low.quotEquiv_mk]
    simp [Low.fwd0]
  · intro k
    rw [Low.quotEquiv_mk]
    simp [Low.fwd0]

end WGA

end UnionCorr
