import StanleyConj.TangentSpaceProof

/-!
# Statement F_K, Claim K and the vanishing off `𝔏`

This file states Statement F_K, that the product induced by the class of the union correspondence
in `K`-theory is the product of Macdonald's integral forms, as a result of ours left as `sorry`, and
derives Claim K and the vanishing of `G_T` off `𝔏` from it. The sources are
`union_correspondence_note.tex` (`stanley/hidden_structure_2/`, version of 7–8 December 2026),
Appendix C and Appendix F, and `positivity_notes.md` §75 (version of 9 December 2026), ours and
unpublished. The record of the decision to leave it as `sorry` is the next paragraph, which is
cited by the docstring of the theorem.

It is added to Lean as a `sorry` of our own result once the referee passes it. Both referees of
`positivity_notes.md` §75 passed it on 9 December 2026 (notes 75.7).

* `union_correspondence_k_product_eq_macdonald_j_product_holds :
  union_correspondence_k_product_eq_macdonald_j_product` (`UnionFK.lean`), left as `sorry`: a
  result of our own notes, see its docstring.
* `unionMac : UnionMac` (Claim K, `UnionConjectures.lean`) and `offUnionVanish : OffUnionVanish`,
  from the theorem above and the proved equivalence
  `union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish`
  (`TangentSpaceProof.lean`; `union_correspondence_note.tex`, Prop. C.2).
-/

namespace UnionCorr

/-- **Statement F_K** (union note, Appendix C), left as `sorry`.

*Ours, not published.* `stanley/hidden_structure_2/positivity_notes.md`, §75, Theorem 75.5, in
the version of 9 December 2026 (working tree of branch `claude/elated-dijkstra-f20401`,
uncommitted; the copy in the main checkout is the same). It is deduced there from Theorem 75.1 (the
kernel of `Ψ′ ∘ Res^{S_N}_{S_r × S_s} ∘ Φ_N` is an invertible Cohen–Macaulay sheaf on `𝔏_{r,s}`)
and Proposition 75.4 (that kernel is `𝒪_𝔏`). The typeset version is Appendix F of
`union_correspondence_note.tex` ("The kernel of restriction: proof of Statement F_K and of
Claim K", written 9 December 2026 from §75 with the referees' repairs; committed as `a0b4982` on
branch `claude/elated-dijkstra-f20401`, not pushed): Theorem F.1 (the kernel `W_{r,s}` is `𝒪_𝔏`,
and `𝔏` is Cohen–Macaulay), Theorem F.2 ("Statement F_K holds") and Corollary F.3 (Claim K at
every triple, and `I_T ∈ 𝔏` whenever `G_T ≠ 0`). Two referee passes read §75 of the notes, and a
third read the typeset Appendix F (9 December 2026, notes 75.7, "Third referee": Theorem F.1
correct after the listed repairs, which are applied, Theorem F.2 and Corollary F.3 correct). It
stays `sorry` (see the module docstring). The proof needs Haiman's isospectral
Hilbert scheme and the Bridgeland–King–Reid equivalence, which are not in Mathlib.

*The statement as printed.* Theorem 75.5: "Statement F_K of the union note (Appendix "The
K-theoretic form of Statement F") holds: under Haiman's identification, the multiplication of
symmetric functions is induced by the class `e^{−Nβ} [𝒪_𝔏]^∨` of `K_𝕋(H_r × H_s × H_N)`." Statement
F_K in `union_correspondence_note.tex`, Appendix C (version of 7–8 December 2026): "The map `ι` is
multiplicative: `ι(a ⋆ b) = ι(a) ι(b)` for all `a`, `b`". There `a ∈ 𝒜_r`, `b ∈ 𝒜_s` are functions
on the partitions of `r` and `s` with values in `ℚ(q, t)`, `N = r + s`,
`(a ⋆ b)(λ) = Σ_{μ ⊢ r, ν ⊢ s} (t/q)^N K^∨_{(μ,ν;λ)} a(μ) b(ν) / (E_μ E_ν)` (note (C.4)), and
`ι(δ_λ) = n_λ J_λ` with `δ_λ` the function with the value `E_λ` at `λ` and `0` elsewhere.

*The Lean statement and the differences.* `union_correspondence_k_product_eq_macdonald_j_product`:
for every family `P` with
`IsMacdonaldP macQ macT P` and all finitely supported `a b : YoungDiagram → QQt`,
`toSymK P (corrProdK a b) = toSymK P a * toSymK P b`.
- `a`, `b` range over finitely supported functions on all partitions, so over `⊕_k 𝒜_k`, and
  `corrProdK` is the bilinear extension of `⋆`. It has the factor `(t/q)^{|λ|}`, and `corrRestrK`
  is `0` unless `|λ| = |μ| + |ν|`.
- `K^∨_T` is `corrRestrK`: the `K`-polynomial of the tangent cone in the chart space divided by that
  of the tangent space `V_T` of the chart, at `u = q`, `v = 1/t`. That is the note's
  `𝒦(TC)|_{u = q, v = t⁻¹}` in `V_T` (conventions of `UnionChart.lean`). It is `0` when
  `I_T ∉ 𝔏`, as in the note.
- `E_λ` is `eulerK`, `n_λ` is `normK`, `toSymK P a = Σ_λ a(λ)/E_λ · n_λ J_λ`: the note's `ι`.
  Haiman's identification is `π⁻¹ ∘ Φ` with the automorphism `π` of note Lemma C.1, which is not
  formalized. The Lean statement is the note's form with `ι`.

*Published inputs and what was read* (9 December 2026, by the author of the notes and by two
referee passes):
- M. Haiman, *Hilbert schemes, polygraphs, and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. 14 (2001), arXiv:math/0010246v2: Lemma 3.3.1 (pp. 9–10),
  Proposition 3.7.3, Theorem 1 as restated in §3.8, Proposition 3.6.3. Read.
- M. Haiman, *Combinatorics, symmetric functions, and Hilbert schemes*, Current Developments in
  Mathematics 2002: Corollary 5.3.3 (`Φ = Rf_* ρ^*` is an equivalence
  `D(H_n) → D_{S_n}(ℂ^{2n})`), Theorem 5.4.3 with (91) and (100) (`R(n, 0) = ℂ[x, y]`). Read.
- Bridgeland–King–Reid: read only as quoted in that survey (Theorem 5.3.2). Peskine–Szpiro's
  acyclicity lemma, the Auslander–Buchsbaum formula, Briançon's theorem: not opened.
- Steps with no source opened: the kernel of an adjoint of an integral functor between smooth
  varieties that are not proper, for a kernel whose support is proper over both factors; the
  character `e^{−nβ}` of the canonical bundle of `H_n` (derived by a referee from Haiman,
  Prop. 3.6.3); the localization formula (C.2) and (C4) of the union note; that composites of
  integral functors through `D_{S_r × S_s}(ℂ^{2N})` are integral; that Tor-amplitude at closed
  points gives a local free complex of that length.

*Checks.* Two independent referee passes, 9 December 2026 (notes 75.7): Theorem 75.1 correct after
repairs (applied), Proposition 75.4 correct, Theorem 75.5 correct as written, with no leftover
sign, monomial, twist or inversion (the second pass computed `r = s = 1` by hand at both fixed
points). Union note Prop. C.2 checked line by line in both passes. Computation: the containment
criterion of Theorem 75.1 (iv) at the fixed points agrees with `f^λ_{μν} ≠ 0` at all 115 triples
with `|λ| ≤ 5` and `|μ| ≤ |ν|` (`code/positivity_s75_cluster_containment.py`).

*Literature.* Not found in the literature searched: a search of arXiv abstracts and HTML, and
Cautis–Licata arXiv:1009.5147 §8 read in full. Nearest: Krug arXiv:1405.1006 §1 (only the
support of the kernel); W. Wang arXiv:math/9912104 Remark 14 (the matching called open);
Cautis–Licata §8.2 (the kernel for `k > 1` called unknown). The case `s = 1` is in
Schiffmann–Vasserot arXiv:0905.2555, Lemma 4.3 and Corollary 4.4, and Feigin–Tsymbaliuk
arXiv:0904.1679, Lemma 6.5 (read in that search only). Citation indexes were not searched. -/
theorem union_correspondence_k_product_eq_macdonald_j_product_holds :
    union_correspondence_k_product_eq_macdonald_j_product := sorry

/-- **Claim K** (`union_correspondence_note.tex` eq. (2.2)): for every Macdonald family and every
triple with `|λ| = |μ| + |ν|` and `I_T ∈ 𝔏`,
`G_T 𝒦(V_T) = (-1)^N ∏_{b∈μ} q^{arm b} ∏_{b∈ν} q^{arm b} ∏_{b∈λ} t^{leg b + 1} 𝒦(TC_T)` at
`u = q`, `v = 1/t`, in the chart space. From
`union_correspondence_k_product_eq_macdonald_j_product_holds` by Prop. C.2 (i) ⇒ (iii) of the
same note, proved as
`union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish`. -/
theorem unionMac : UnionMac :=
  (union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish.mp
    union_correspondence_k_product_eq_macdonald_j_product_holds).1

/-- For every Macdonald family and every triple with `|λ| = |μ| + |ν|` and `I_T ∉ 𝔏`, `G_T = 0`.
From `union_correspondence_k_product_eq_macdonald_j_product_holds` by
`union_correspondence_note.tex`, Prop. C.2 (i) ⇒ (iii). -/
theorem offUnionVanish : OffUnionVanish :=
  (union_correspondence_k_product_eq_macdonald_j_product_iff_claim_k_and_off_union_vanish.mp
    union_correspondence_k_product_eq_macdonald_j_product_holds).2

end UnionCorr
