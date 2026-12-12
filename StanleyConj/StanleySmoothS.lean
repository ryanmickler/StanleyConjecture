import StanleyConj.StanleySmoothJack
import StanleyConj.StanleySmoothMac
import StanleyConj.UnionFKTheorem
import StanleyConj.MacStanleyC1
import StanleyConj.MacAtZero

/-!
# Stanley's Conjecture 8.5 from smoothness alone

`stanley/hidden_structure_2/stanley85_from_smoothness_note.tex` (9 December 2026), Theorem 1.3
(with its Claim K hypothesis supplied by `unionMac`) and Corollary 1.4: if the union
correspondence `𝔏` is smooth at `I_T` for every triple with `c^λ_{μν} = 1` (statement (S),
`StatementS`), then Stanley's Conjecture 8.5 holds with both sentences, and so does its Macdonald
form. Statement (W) and the splitting argument of `positivity_notes.md` §59 are not used: the count
of upper and lower hooks comes from the symmetry `(q, t) ↦ (1/q, 1/t)` of the Macdonald coefficient
(note, Proposition 1.2).

* `macdonald_weight_zero_diagram_value_of_stanley_degeneration_and_mac_at_zero_and_smooth_triple`:
  at one triple with `c^λ_{μν} = 1` at which `𝔏` is smooth, the Macdonald coefficient is `[D]`
  with Macdonald hooks for a Stanley diagram `D` of weight `0`.
* `macdonald_c1_diagram_value_exists_of_stanley_degeneration_and_mac_at_zero_and_smoothness`,
  `stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_mac_at_zero_and_smoothness`:
  (S) implies `macdonald_c1_diagram_value_exists` and `stanley1989_conj_8_5_c1_hook_product`,
  with `MacAtZero` as a hypothesis.
* `macdonald_c1_diagram_value_exists_of_stanley_degeneration_and_smoothness`,
  `stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_smoothness`: the same with
  `MacAtZero` proved (`macAtZero`, `MacAtZero.lean`).
* `onUnion_of_lrCoeff_ne_zero`, `onUnion_of_lrCoeff`: `union_correspondence_note.tex`,
  Corollary F.3, last sentence.

**Hypotheses of
`stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_smoothness`.**
`StanleyDegeneration` (Theorem 1.2 (i)–(ii) of `stanley_sums_note.tex`, refereed; at a smooth
point it is used only to see that the normal weights of the tangent space are one weight `U_b` or
`-L_b` for each box) and (S). The proof of (S) in `SmoothHornFinal.lean`
uses the Horn inequalities and the fixed-point induction of
`notes/smoothness_horn_resolvent.md`, §§1–4 (11 December 2026).

**Admitted inputs.** The proof of `unionMac` in `UnionFKTheorem.lean` uses
Haiman (2001), Theorems 1 and 2, and Stacks Project Lemma 10.140.2
(00TS), (1) ⇒ (4). The Jack argument through `StanleySmoothJack`
also uses two admissions in `UnionJackTheorem.lean`. The first gives the product of stratum
classes from the union note, Theorem A.2. The second combines Nakajima's fixed-point theorem
with the note's identification of his map with `Ψ ∘ ς` (Proposition A.5 and Theorem A.6).
See the docstrings of `costello_grojnowski_math_0310189v1_thm_6_1_2_product_of_stratum_classes_holds`
and `nakajima_1401_6782v1_thm_3_18_jack_fixed_point_class_via_psi_holds`.
`WGA.initialChart` and `tangentSpaceKPoly` reach no `sorry`
(`TangentSpaceProof.lean`).
-/

open SymFun StanleyDiagram

namespace UnionCorr

namespace StanleySmooth

open StanleySum KTT

/-- **`stanley85_from_smoothness_note.tex`, Theorem 1.3, at one triple.** Given
`StanleyDegeneration` and `MacAtZero`, for a Macdonald family `Q`: if `c^λ_{μν} = 1` and `𝔏` is
smooth at `I_T` (`SmoothAtDim` for some `d`), then the Macdonald coefficient
`⟨J_μ J_ν, J_λ⟩_{q,t}` is `[D]` with Macdonald hooks for a Stanley diagram `D` of weight `0`.
Here `D = D(A₀)` with `A₀` the set of boxes of `StanleyDegeneration` at `T` (`degClass_single`),
and Claim K is `unionMac`. -/
theorem macdonald_weight_zero_diagram_value_of_stanley_degeneration_and_mac_at_zero_and_smooth_triple
    (hS : StanleyDegeneration) (hZ : MacAtZero) (Q : YoungDiagram → SymFun QQt)
    (hQ : IsMacdonaldP macQ macT Q) (μ ν lam : YoungDiagram)
    (hc1 : lrCoeff μ ν lam = 1) (h : ∃ d, SmoothAtDim (μ, ν, lam) d) :
    ∃ D : StanleyDiagram μ ν lam,
      weight D = 0 ∧ macPair macQ macT Q μ ν lam = value (macHook macQ macT) D := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc1).symm
  obtain ⟨c, hc⟩ := hS μ ν lam hs
  obtain ⟨A₀, hA₀, hA⟩ := degClass_single hs h hc
  have hL := ktcLinear_of_smooth hs h hc hA₀ hA
  obtain ⟨d, hd⟩ := h
  have hon : OnUnion μ ν lam := LinCone.onUnion_of_smoothAtDim hd
  have hK := claimKWeakAt_of_unionMac unionMac Q hQ μ ν lam hs hon
  obtain ⟨hw, hG⟩ :=
    macPair_eq_value_and_weight_zero_of_ktcLinear hZ Q hQ μ ν lam A₀ hc1 hL hK
  exact ⟨diagOf A₀, hw, hG⟩

/-- **(S) implies the Macdonald `c = 1` statement** (note, Corollary 1.4, Macdonald form). Given
`StanleyDegeneration` and `MacAtZero`, statement (S) (`StatementS`) implies
`macdonald_c1_diagram_value_exists`: for a Macdonald family and every triple with
`c^λ_{μν} = 1`, the Macdonald coefficient `⟨J_μ J_ν, J_λ⟩_{q,t}` is the value of some Stanley
diagram with Macdonald hooks. -/
theorem macdonald_c1_diagram_value_exists_of_stanley_degeneration_and_mac_at_zero_and_smoothness
    (hS : StanleyDegeneration) (hZ : MacAtZero) (hSm : StatementS) :
    macdonald_c1_diagram_value_exists := by
  intro Q hQ μ ν lam hc1
  obtain ⟨D, -, hD⟩ :=
    macdonald_weight_zero_diagram_value_of_stanley_degeneration_and_mac_at_zero_and_smooth_triple
      hS hZ Q hQ μ ν lam hc1 (hSm μ ν lam hc1)
  exact ⟨D, hD⟩

/-- **(S) implies Stanley's Conjecture 8.5** with both sentences (note, Corollary 1.4), given
`StanleyDegeneration` and `MacAtZero`, through the Macdonald form and the Jack limit
(`stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists`). No statement (W)
is used. -/
theorem stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_mac_at_zero_and_smoothness
    (hS : StanleyDegeneration) (hZ : MacAtZero) (hSm : StatementS) :
    stanley1989_conj_8_5_c1_hook_product :=
  stanley1989_conj_8_5_c1_hook_product_of_macdonald_c1_diagram_value_exists
    (macdonald_c1_diagram_value_exists_of_stanley_degeneration_and_mac_at_zero_and_smoothness hS hZ
      hSm)

/-- **`union_correspondence_note.tex`, Corollary F.3, last sentence**: given `MacAtZero`, if
`c^λ_{μν} ≠ 0` and `|λ| = |μ| + |ν|`, then `I_T ∈ 𝔏`. By `MacAtZero` the Macdonald coefficient
is regular at `q = t = 0` with the value `c^λ_{μν} ≠ 0`, so it is not `0`, and by `offUnionVanish`
(proved independently in `UnionFKOffUnion.lean`) it is `0` when
`I_T ∉ 𝔏`. For the converse at matching sizes (Remark F.4 (a)), see
`Horn.positive_of_onUnion` in `SmoothHornSupport.lean`. -/
theorem onUnion_of_lrCoeff_ne_zero (hZ : MacAtZero) {μ ν lam : YoungDiagram}
    (hs : lam.size = μ.size + ν.size) (hc : lrCoeff μ ν lam ≠ 0) : OnUnion μ ν lam := by
  by_contra hon
  obtain ⟨Q, hQ⟩ := SymFun.macdonald1995_vi_eq_4_7_existence
  have h0 := offUnionVanish Q hQ μ ν lam hs hon
  obtain ⟨p, r, hr, hpr, hval⟩ := hZ Q hQ μ ν lam
  rw [h0, zero_mul] at hpr
  have hp : p = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QQt (by rw [map_zero]; exact hpr.symm)
  rw [hp, map_zero] at hval
  rcases mul_eq_zero.1 hval.symm with h | h
  · exact hc h
  · exact hr h

/-- **(S) implies the Macdonald `c = 1` statement**, with `MacAtZero` proved: given
`StanleyDegeneration`, statement (S) implies `macdonald_c1_diagram_value_exists`. -/
theorem macdonald_c1_diagram_value_exists_of_stanley_degeneration_and_smoothness
    (hS : StanleyDegeneration) (hSm : StatementS) :
    macdonald_c1_diagram_value_exists :=
  macdonald_c1_diagram_value_exists_of_stanley_degeneration_and_mac_at_zero_and_smoothness hS
    macAtZero hSm

/-- **(S) implies Stanley's Conjecture 8.5** with both sentences
(`stanley85_from_smoothness_note.tex`, Corollary 1.4), with `MacAtZero` proved. The hypotheses
are `StanleyDegeneration` and (S). -/
theorem stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_smoothness
    (hS : StanleyDegeneration) (hSm : StatementS) :
    stanley1989_conj_8_5_c1_hook_product :=
  stanley1989_conj_8_5_c1_hook_product_of_stanley_degeneration_and_mac_at_zero_and_smoothness hS
    macAtZero hSm

/-- **`union_correspondence_note.tex`, Corollary F.3, last sentence**, with `MacAtZero` proved: if
`c^λ_{μν} ≠ 0` and `|λ| = |μ| + |ν|`, then `I_T ∈ 𝔏`. -/
theorem onUnion_of_lrCoeff {μ ν lam : YoungDiagram} (hs : lam.size = μ.size + ν.size)
    (hc : lrCoeff μ ν lam ≠ 0) : OnUnion μ ν lam :=
  onUnion_of_lrCoeff_ne_zero macAtZero hs hc

end StanleySmooth

end UnionCorr
