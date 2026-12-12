import StanleyConj.UnionYnClassDEP
import StanleyConj.UnionYnDetColonN

/-!
# `DetColon`: proved, and deduced from two published statements

`detColon n` is `detColonN n` (`UnionYnDetColonN.lean`), a proof with no `sorry` that does not use
the two published statements below. This file states them as `Prop`s, cites each as a `sorry`
theorem, and proves `DetColon n` from them (`detColon_of_published`). This is the proof of
Proposition 3.1 of `union_correspondence_note.tex`.

**Sources.**
* `union_correspondence_note.tex` (note of 6 and 7 December 2026, Appendix F of 9 December 2026),
  proof of Proposition 3.1.
* [DEP80] C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. 56 (1980), 129–165 (GDZ scan).
* [BC03] W. Bruns, A. Conca, *Gröbner bases and determinantal ideals*, arXiv:math/0302058v3
  (TeX source `AMSAlWinSin.tex` of the arXiv submission).

Let `B` be the generic `n × n` matrix over `ℂ`, `𝔭 = minorIdeal n` the ideal of its minors of size
`n − 1`, and `F_k = ∑_{c + 2d ≥ k} 𝔭^c det(B)^d` (`Fk n k`). The note deduces `DetColon n` (if
`det(B) · h ∈ F_{k+2}` then `h ∈ F_k`) from the description of the symbolic powers of `𝔭` and
from the order of vanishing along `𝔭`. The two published statements are:

* `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n`: `𝔭^{(p)} = F_p`
  ([DEP80], Theorem 7.1 (2));
* `bruns_conca_math_0302058v3_sec_2_order_additive_minors n`: the order along `𝔭` is additive
  ([BC03], §2, third paragraph).

`detColon_of_published` proves `DetColon n` for `n ≥ 2` from them. The remaining step,
`ord(det B) = 2`, is proved here: `det B ∈ F_2` from the definition, and `det B ∉ F_3` by the
substitution `B ↦ t · 1`, under which the minors of size `n − 1` become multiples of `t^{n−1}` and
`det B` becomes `t^n`.
-/

open MvPolynomial Geo

namespace UnionCorr

noncomputable section

open YnClass

/-- For any ideal `P`, the set of `f` such that `s f ∈ P^p` for some `s ∉ P`.
When `P` is prime this is its `p`-th symbolic power [DEP80, §7, p. 158], the kernel of
`R → R_P / P^p R_P` (Stacks Project, Definition 10.64.1, tag 0313). If `P` is prime and
`R` is a domain, this kernel is `P^p R_P ∩ R` as in [BC03, §2]. -/
def symbPow {R : Type*} [CommRing R] (P : Ideal R) (p : ℕ) : Set R :=
  {f | ∃ s ∉ P, s * f ∈ P ^ p}

/-- **Published input [DEP80, Thm 7.1 (2)], in the square case and for minors of size `n − 1`.**

[DEP80], Theorem 7.1 (2), p. 158: for `F` an integral domain, the generic `n × m` matrix `X` with
`m ≥ n` and the ideal `I_k` of its minors of size `k`, `I_k^{(p)} = ∑ I_k^{p_1} ⋯ I_{k+l−1}^{p_l}`,
the sum over the `p_1, …, p_l ≥ 0` with `k + l − 1 ≤ n` and `p_1 + 2 p_2 + ⋯ + l p_l ≥ p`. The
symbolic power is `symbPow`, the definition of [DEP80] §7.

The Lean statement is the case `F = ℂ`, `m = n`, `k = n − 1 ≥ 1`. Then `l ≤ 2`, `I_n = (det B)`
and the sum is `Fk n p`. The same formula over a field is [BC03], Proposition 2.2. The record of
the reading is in the docstring of
`de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors_holds`. -/
def de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors (n : ℕ) : Prop :=
  ∀ p : ℕ, symbPow (minorIdeal n) p = (Fk n p : Set (BRing n))

/-- **Published input [BC03, §2]: the order along `𝔭` is additive.**

[BC03], §2, third paragraph (before Lemma 2.1, unnumbered). For the prime `𝔭 = I_t` of the regular
ring `A = K[X]`, with `P = A_𝔭` and `𝔮 = 𝔭P`, they set `v_𝔭(x) = max {i : x ∈ 𝔮^i}`, state that
the associated graded ring of `P` is a polynomial ring over `P/𝔮`, hence
`v_𝔭(xy) = v_𝔭(x) + v_𝔭(y)`, and that `𝔭^{(i)} = {x ∈ A : v_𝔭(x) ≥ i}`.

The Lean statement is the case `K = ℂ`, `X = B`, `t = n − 1`, in terms of `symbPow`, which equals
`𝔭^i P ∩ A`: if `f ∈ 𝔭^{(i)} ∖ 𝔭^{(i+1)}` and `g ∈ 𝔭^{(j)} ∖ 𝔭^{(j+1)}`, then
`fg ∉ 𝔭^{(i+j+1)}`. The record of the reading is in the docstring of
`bruns_conca_math_0302058v3_sec_2_order_additive_minors_holds`. -/
def bruns_conca_math_0302058v3_sec_2_order_additive_minors (n : ℕ) : Prop :=
  ∀ (f g : BRing n) (i j : ℕ), f ∈ symbPow (minorIdeal n) i → f ∉ symbPow (minorIdeal n) (i + 1) →
    g ∈ symbPow (minorIdeal n) j → g ∉ symbPow (minorIdeal n) (j + 1) →
      f * g ∉ symbPow (minorIdeal n) (i + j + 1)

namespace DetColonProof

variable {n : ℕ}

/-- The substitution `B ↦ t · 1` of the entries of the generic matrix. -/
def diagSubst (n : ℕ) : BRing n →ₐ[ℂ] Polynomial ℂ :=
  aeval fun ij : Fin n × Fin n => if ij.1 = ij.2 then Polynomial.X else 0

theorem mapMatrix_Bgen :
    (diagSubst n).toRingHom.mapMatrix (Bgen n) =
      Matrix.diagonal fun _ => (Polynomial.X : Polynomial ℂ) := by
  ext j i
  simp [RingHom.mapMatrix_apply, Bgen, Matrix.diagonal_apply, diagSubst, aeval_X]

theorem diagSubst_det : diagSubst n (Bgen n).det = Polynomial.X ^ n := by
  have h := RingHom.map_det (diagSubst n).toRingHom (Bgen n)
  rw [mapMatrix_Bgen, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  simpa using h

theorem diagSubst_adjugate (i j : Fin n) :
    diagSubst n ((Bgen n).adjugate i j) ∈
      Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n - 1)} := by
  have h := congrFun (congrFun (RingHom.map_adjugate (diagSubst n).toRingHom (Bgen n)) i) j
  rw [mapMatrix_Bgen, Matrix.adjugate_diagonal] at h
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at h
  rw [h, Matrix.diagonal_apply]
  split_ifs with hij
  · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    exact Ideal.mem_span_singleton_self _
  · exact zero_mem _

theorem map_minorIdeal_le :
    Ideal.map (diagSubst n) (minorIdeal n) ≤
      Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n - 1)} := by
  rw [minorIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨ij, rfl⟩, rfl⟩
  exact diagSubst_adjugate ij.1 ij.2

theorem exponent_le (hn : 2 ≤ n) (e : ℕ) : n + 1 ≤ (n - 1) * (3 - 2 * e) + n * e := by
  rcases e with _ | _ | e
  · omega
  · omega
  · have h : 3 - 2 * (e + 2) = 0 := by omega
    rw [h, Nat.mul_zero, Nat.zero_add]
    calc n + 1 ≤ n * 2 := by omega
      _ ≤ n * (e + 2) := Nat.mul_le_mul_left _ (by omega)

theorem map_FkTerm_le (hn : 2 ≤ n) (e : ℕ) :
    Ideal.map (diagSubst n) (FkTerm n 3 e) ≤
      Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)} := by
  rw [FkTerm, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_pow,
    diagSubst_det]
  calc _ ≤ Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n - 1)} ^ (3 - 2 * e) *
          Ideal.span {(Polynomial.X ^ n) ^ e} :=
        Ideal.mul_mono_left (Ideal.pow_right_mono map_minorIdeal_le _)
    _ = Ideal.span {(Polynomial.X : Polynomial ℂ) ^ ((n - 1) * (3 - 2 * e) + n * e)} := by
        rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, ← pow_mul,
          ← pow_mul, ← pow_add]
    _ ≤ _ := by
        rw [Ideal.span_singleton_le_span_singleton]
        exact pow_dvd_pow _ (exponent_le hn e)

theorem Fk_three_le (hn : 2 ≤ n) :
    Fk n 3 ≤ Ideal.comap (diagSubst n) (Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (n + 1)}) :=
  iSup_le fun e => Ideal.map_le_iff_le_comap.mp (map_FkTerm_le hn e)

/-- `det B ∉ F_3` for `n ≥ 2`: under `B ↦ t · 1` it becomes `t^n`, and `F_3` goes into `(t^{n+1})`. -/
theorem det_not_mem_Fk_three (hn : 2 ≤ n) : (Bgen n).det ∉ Fk n 3 := by
  intro h
  have h1 := Fk_three_le hn h
  rw [Ideal.mem_comap, diagSubst_det, Ideal.mem_span_singleton] at h1
  have h2 := Polynomial.natDegree_le_of_dvd h1 (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow] at h2
  omega

/-- `det B ∈ F_2`: it is the summand `𝔭^0 det(B)^1`. -/
theorem det_mem_Fk_two : (Bgen n).det ∈ Fk n 2 := by
  refine (le_iSup (FkTerm n 2) 1) ?_
  show (Bgen n).det ∈ minorIdeal n ^ (2 - 2 * 1) * Ideal.span {(Bgen n).det ^ 1}
  have h1 : (1 : BRing n) ∈ minorIdeal n ^ (2 - 2 * 1) := by simp [Ideal.one_eq_top]
  have h2 := Ideal.mul_mem_mul h1 (Ideal.mem_span_singleton_self ((Bgen n).det ^ 1))
  simpa using h2

end DetColonProof

open DetColonProof in
/- Proof (source). `union_correspondence_note.tex`, proof of Prop. 3.1:
"Let $\ord$ be the order of vanishing along these matrices. It is a valuation, because the local
ring of $\CC[B]$ at $\fp$ is regular, and $\ord(\det B)=2$. … By \cite{DEP80} … the $k$-th symbolic
power of $\fp$ is spanned by the products of minors in which a minor of size $n-1$ counts $1$ and
the determinant counts $2$, with total at least $k$. Hence $F_k=\{f:\ \ord(f)\ge k\}$ … The kernel
is $F_k\cap(\det B)=\det(B)F_{k-2}$."

The Lean proof. By `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors`, $f\in\fp^{(p)}$ iff $f\in F_p$. First,
$\det B\in F_2$, the summand $\fp^0\det(B)^1$; and $\det B\notin F_3$: the substitution
$B\mapsto t\cdot 1$ sends each minor of size $n-1$ to $0$ or $t^{n-1}$ and $\det B$ to $t^n$, so it
sends $\fp^{c}\det(B)^e$ with $c=\max(3-2e,0)$ into $(t^{(n-1)c+ne})\subseteq(t^{n+1})$ for $n\ge2$,
while $t^n\notin(t^{n+1})$. Now let $\det(B)h\in F_{k+2}$ and suppose $h\notin F_k$. Since
$F_0=\CC[B]$, there is a least $m$ with $h\notin F_m$, and $1\le m\le k$, $h\in F_{m-1}$. By
`bruns_conca_math_0302058v3_sec_2_order_additive_minors` with $f=\det B$, $i=2$, $g=h$, $j=m-1$, we get
$\det(B)h\notin F_{m+2}$. But $m+2\le k+2$, so $F_{k+2}\subseteq F_{m+2}$, a contradiction.

Departure from the note: the note states $\ord(\det B)=2$ without proof; here it is proved from
`de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors` and the substitution $B\mapsto t\cdot1$. The regularity of the local ring is
not used directly; it is inside the cited additivity. -/
/-- **`DetColon n` from the two published statements**, for `n ≥ 2`: if `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n` and
`bruns_conca_math_0302058v3_sec_2_order_additive_minors n` hold, then `det(B) · h ∈ F_{k+2}` implies `h ∈ F_k` for every `k`. -/
theorem detColon_of_published (n : ℕ) (hn : 2 ≤ n) (hD : de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n)
    (hA : bruns_conca_math_0302058v3_sec_2_order_additive_minors n) : DetColon n := by
  classical
  intro k h hdh
  by_contra hk
  have hmem : ∀ (p : ℕ) (x : BRing n), x ∈ symbPow (minorIdeal n) p ↔ x ∈ Fk n p :=
    fun p x => by rw [hD p]; exact Iff.rfl
  have hex : ∃ j, h ∉ Fk n j := ⟨k, hk⟩
  have hm : h ∉ Fk n (Nat.find hex) := Nat.find_spec hex
  have hmk : Nat.find hex ≤ k := Nat.find_min' hex hk
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    apply hm
    rw [h0, Fk_zero]
    exact Submodule.mem_top
  have hprev : h ∈ Fk n (Nat.find hex - 1) := by
    by_contra hc
    exact Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) hc
  have key := hA (Bgen n).det h 2 (Nat.find hex - 1) ((hmem _ _).2 det_mem_Fk_two)
    (fun h3 => det_not_mem_Fk_three hn ((hmem _ _).1 h3)) ((hmem _ _).2 hprev)
    (fun h' => hm (by
      rw [show Nat.find hex = Nat.find hex - 1 + 1 by omega]
      exact (hmem _ _).1 h'))
  apply key
  rw [hmem]
  exact Fk_anti (by omega) hdh

/-! ## The two published statements, cited -/

/-- **Cited result: De Concini–Eisenbud–Procesi, Theorem 7.1 (2), square case, minors of size
`n − 1`.**

**Status.** Published. Not a result of ours. Left as a cited `sorry`.

**Source.** C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
Invent. Math. 56 (1980), 129–165. [Theorem 7.1(2), printed p. 158](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0056/LOG_0016.pdf#page=31)
(PDF page 31 of the GDZ scan).
* Setting, p. 129: "Let F be a commutative ring and fix integers m ≥ n ≥ 1."
  `R = F[{X_ij}_{1≤i≤n, 1≤j≤m}]`, `X = (X_ij)` "the generic n × m matrix over F"; `I_k` is the
  ideal of the minors of size `k`.
* §7, p. 158: for a prime `P`, `P^{(n)} = {f | there exists s ∉ P with s f ∈ P^n}`, verbatim as a
  display.
* Theorem 7.1, as printed: "If F is an integral domain, then" … 2)
  `I_k^{(p)} = Σ_{γ_k(σ) ≥ p} D_σ = Σ I_k^{p_1} I_{k+1}^{p_2} ⋯ I_{k+l−1}^{p_l}`, "where the second
  sum extends over all the sequences of nonnegative integers p_1, …, p_l with" `k + l − 1 ≤ n` and
  `p_1 + 2p_2 + ⋯ + l p_l ≥ p`.

**Translation to `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n` (`∀ p, symbPow (minorIdeal n) p = Fk n p`).**
* `F = ℂ` (an integral domain), `m = n`, `X = B = Bgen n`, `R = BRing n = ℂ[B]`.
* `k = n − 1`, which is `≥ 1` because the theorem has the hypothesis `n ≥ 2`. `I_{n−1}` is
  `minorIdeal n`, the ideal generated by the entries of `adj(B)`, which are the minors of size
  `n − 1` with signs.
* The symbolic power is `symbPow`, DEP's definition word for word.
* `k + l − 1 ≤ n` gives `l ≤ 2`. `I_n = (det B)` for the square matrix. So the second sum is
  `Σ_{p_1 + 2p_2 ≥ p} 𝔭^{p_1} det(B)^{p_2}`. Since `𝔭^{p_1} ⊆ 𝔭^{max(p − 2p_2, 0)}` when
  `p_1 + 2p_2 ≥ p`, this equals `Σ_e 𝔭^{max(p − 2e, 0)} det(B)^e`, which is `Fk n p`
  (`⨆ e, FkTerm n p e` with `FkTerm n p e = 𝔭^{p − 2e} · (det B^e)`, natural subtraction).
* `p = 0` is included; both sides are then the whole ring.
* Differences: only the special case `F = ℂ`, `m = n`, `k = n − 1` and only the second equality
  of 2) are stated. The Lean statement follows from the printed theorem.

The same formula over a field is Bruns–Conca, arXiv:math/0302058v3, Proposition 2.2 (TeX source
lines 944–951, `\label{symb}`).

**Check.** Checked on 8 December 2026 and again on 9 December 2026 against the page images of
pp. 129 and 158 of the GDZ scan
(PDF pages 2 and 31). -/
theorem de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors_holds (n : ℕ) (hn : 2 ≤ n) : de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n := by
  sorry

/-- **Cited result: Bruns–Conca, §2, additivity of the order along the ideal of minors.**

**Status.** Published. Not a result of ours. Left as a cited `sorry`.

**Source.** W. Bruns, A. Conca, *Gröbner bases and determinantal ideals*, arXiv:math/0302058v3
(11 August 2003), §2 "Powers and products of determinantal ideals", p. 11, the third paragraph of
§2 (TeX source lines 839–857 of
`AMSAlWinSin.tex`). The numbering
is that of v3, with sections and results numbered `[section]`: Lemma 2.1 is on p. 12 (TeX line 892)
and Proposition 2.2 on p. 13 (TeX line 944). Setting (p. 1, TeX line 194): "Let K be a field and
X an m × n matrix of indeterminates"; `I_t` is the ideal of the `t`-minors. As printed (formulas
transcribed, quotations verbatim):
* "The ideal 𝔭 = I_t is a prime ideal in the regular ring A = K[X]."
* With `P = A_𝔭` and `𝔮 = 𝔭P`: `v_𝔭(x) = max{i : x ∈ 𝔮^i}` for `x ∈ P`, `x ≠ 0`.
* The associated graded ring `⊕ 𝔮^i/𝔮^{i+1}` "is a polynomial ring over the field P/𝔮", and
  "This implies v_𝔭(xy) = v_𝔭(x) + v_𝔭(y) for all x, y ∈ P".
* "By definition, the ith symbolic power is" `𝔭^{(i)} = 𝔭^i P ∩ A`, and
  `𝔭^{(i)} = {x ∈ A : v_𝔭(x) ≥ i}`.

**Translation to `bruns_conca_math_0302058v3_sec_2_order_additive_minors n`.** `K = ℂ`, `m = n`, `X = B = Bgen n`, `A = BRing n`,
`t = n − 1` (the theorem has `n ≥ 2`, so `t ≥ 1`), `𝔭 = minorIdeal n`, generated by the entries of
`adj(B)`, which are the `(n−1)`-minors multiplied by signs `±1`.
* `symbPow 𝔭 i = {f | ∃ s ∉ 𝔭, s f ∈ 𝔭^i}` equals `𝔭^i P ∩ A`: an element `x` of the domain `A`
  lies in `𝔭^i A_𝔭` iff `s x ∈ 𝔭^i` for some `s ∉ 𝔭`.
* Hence `f ∈ 𝔭^{(i)}` and `f ∉ 𝔭^{(i+1)}` say `v_𝔭(f) = i`; likewise `v_𝔭(g) = j`. Additivity gives
  `v_𝔭(f g) = i + j`, so `f g ∉ 𝔭^{(i+j+1)}`, which is the Lean conclusion.
* Differences: only the additivity of `v_𝔭` and the description of `𝔭^{(i)}` are used, in the
  square case `m = n` with `t = n − 1` over `ℂ`. Bruns–Conca assert the polynomial-ring structure
  of the associated graded ring without proof in this paragraph (they say they use only that it
  is a domain). The Lean statement follows from the printed statements.

**Check.** Checked on 9 December 2026 against the TeX source, lines 194, 820–857, 892 and 944,
and against pp. 1, 11, 12 and 13 of the arXiv v3 PDF (https://arxiv.org/pdf/math/0302058v3). The
page of the published version (NATO volume) was not opened. -/
theorem bruns_conca_math_0302058v3_sec_2_order_additive_minors_holds (n : ℕ) (hn : 2 ≤ n) : bruns_conca_math_0302058v3_sec_2_order_additive_minors n := by
  sorry

/-- **`DetColon n` for `n ≥ 2`**: for the generic `n × n` matrix `B`, `det(B) · h ∈ F_{k+2}` implies
`h ∈ F_k` for every `k`. It is `detColonN` (`UnionYnDetColonN.lean`), proved by highest weight
vectors for `GL_n × GL_n` with no `sorry`. It does not use the two published statements of this
file or `detColon_of_published`. -/
theorem detColon (n : ℕ) (hn : 2 ≤ n) : DetColon n :=
  detColonN n hn

end

end UnionCorr
