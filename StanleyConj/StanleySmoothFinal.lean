import StanleyConj.SmoothOneHook
import StanleyConj.StanleySmoothS

/-!
# Stanley's Conjecture 8.5 from smoothness, with no hypothesis besides (S)

Statement (S) (`StatementS`) says that the union correspondence `𝔏` is smooth at `I_T` whenever
`c^λ_{μν} = 1`. `StanleySmoothS.lean` proves
`stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_smoothness :
StanleyDegeneration → StatementS → stanley1989_conj_8_5_c1_hook_product`, where
`StanleyDegeneration` (Theorem 1.2 (i)–(ii) of `stanley_sums_note.tex`) is used only to see that
at a smooth point the normal weights of the tangent cone are one weight `U_b` or `-L_b` for each
box (`KTCLinear`). Here `KTCLinear` comes from `ktcLinear_of_lagrangian` (`SmoothOneHook.lean`),
which uses `tangentCone_lagrangian` (`SmoothOneHook.lean`, section `Lagrangian`: at a smooth
point of `𝔏` the tangent cone is Lagrangian for `ω_μ + ω_ν - ω_λ`, the case of a smooth point of
Grojnowski's Lemma 1 with Proposition 7.4 of Stroppel–Wehrhan). It is proved with no `sorry`
(`unionDimLowerBound`, proved in `UnionDimLowerBound.lean`). The rest of the proof is that of
`macdonald_weight_zero_diagram_value_of_stanley_degeneration_and_mac_at_zero_and_smooth_triple`.

**Sources.**
* `stanley85_from_smoothness_note.tex` (`stanley/hidden_structure_2/`, version of 9 December
  2026), Theorem 1.3 and Corollary 1.4, ours and unpublished.
* `stanley_sums_note.tex` (`stanley/hidden_structure_2/`, version of 8 December 2026), Theorem 1.2.
* I. Grojnowski, *Instantons and affine algebras I: the Hilbert scheme and vertex operators*,
  Math. Res. Lett. 3 (1996), p. 282, Lemma 1, and C. Stroppel, T. Wehrhan, *Existence and
  orthogonality of stable envelopes for bow varieties*, arXiv:2312.03144v1, §7.4, Proposition 7.4
  (see `SmoothOneHook.lean`).

* `macdonald_weight_zero_diagram_value_of_smooth_triple`: at one triple with `c^λ_{μν} = 1` at
  which `𝔏` is smooth, the Macdonald coefficient is `[D]` with Macdonald hooks for a Stanley
  diagram `D` of weight `0`.
* `macdonald_c1_diagram_value_exists_of_smoothness`,
  `stanley1989_conj_8_5_c1_hook_product_of_smoothness`: (S) implies
  `macdonald_c1_diagram_value_exists` and `stanley1989_conj_8_5_c1_hook_product`.

**`sorry`s reached** (checked with `#sorry_deps` on 9 December 2026):
`union_correspondence_k_product_eq_macdonald_j_product_holds` (ours, left as `sorry`, see its
docstring; reached through `unionMac`), and nothing else.
`WGA.tangentChart` and `WGA.initialChart` reach no `sorry`.
-/

open SymFun StanleyDiagram

namespace UnionCorr

namespace StanleySmooth

open StanleySum KTT

/-- **`stanley85_from_smoothness_note.tex`, Theorem 1.3, at one triple, from the Lagrangian
tangent cone.** For a Macdonald family `Q`: if `c^λ_{μν} = 1` and
`𝔏` is smooth at `I_T`, then the Macdonald coefficient `⟨J_μ J_ν, J_λ⟩_{q,t}` is `[D]` with
Macdonald hooks for a Stanley diagram `D` of weight `0`. Here `D = D(A)` with `A` the set of boxes
of `ktcLinear_of_lagrangian`, Claim K is `unionMac`, and `MacAtZero` is `macAtZero`. -/
theorem macdonald_weight_zero_diagram_value_of_smooth_triple (Q : YoungDiagram → SymFun QQt)
    (hQ : IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram) (hc1 : lrCoeff μ ν lam = 1)
    (h : ∃ d, SmoothAtDim (μ, ν, lam) d) :
    ∃ D : StanleyDiagram μ ν lam,
      weight D = 0 ∧ macPair macQ macT Q μ ν lam = value (macHook macQ macT) D := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc1).symm
  obtain ⟨d, hd⟩ := h
  obtain ⟨A, hL⟩ := ktcLinear_of_lagrangian hs hd
  have hon : OnUnion μ ν lam := LinCone.onUnion_of_smoothAtDim hd
  have hK := claimKWeakAt_of_unionMac unionMac Q hQ μ ν lam hs hon
  obtain ⟨hw, hG⟩ :=
    macPair_eq_value_and_weight_zero_of_ktcLinear macAtZero Q hQ μ ν lam A hc1 hL hK
  exact ⟨diagOf A, hw, hG⟩

/-- **(S) implies the Macdonald `c = 1` statement** (`stanley85_from_smoothness_note.tex`,
Corollary 1.4, Macdonald form), with no other hypothesis: for every Macdonald family and every
triple with `c^λ_{μν} = 1`, `⟨J_μ J_ν, J_λ⟩_{q,t}` is `[D]` with Macdonald hooks for a Stanley
diagram `D` (`macdonald_c1_diagram_value_exists`). -/
theorem macdonald_c1_diagram_value_exists_of_smoothness (hSm : StatementS) :
    macdonald_c1_diagram_value_exists := by
  intro Q hQ μ ν lam hc1
  obtain ⟨D, -, hD⟩ :=
    macdonald_weight_zero_diagram_value_of_smooth_triple Q hQ μ ν lam hc1 (hSm μ ν lam hc1)
  exact ⟨D, hD⟩

/-- **(S) implies Stanley's Conjecture 8.5** with both sentences
(`stanley85_from_smoothness_note.tex`, Corollary 1.4), through
the Macdonald form and the Jack limit
(`stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists`), with no other
hypothesis. -/
theorem stanley1989_conj_8_5_c1_hook_product_of_smoothness (hSm : StatementS) :
    stanley1989_conj_8_5_c1_hook_product :=
  stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists
    (macdonald_c1_diagram_value_exists_of_smoothness hSm)

end StanleySmooth

end UnionCorr
