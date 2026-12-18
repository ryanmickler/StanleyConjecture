import StanleyConj.ZetaCharBalance
import StanleyConj.ZetaTCYClass
import StanleyConj.UnionYnClassDEP
import StanleyConj.KTTSchurTC
import StanleyConj.UnionDetColon
import StanleyConj.KTTHookModel
import StanleyConj.WGAAssembly

/-!
# Stanley's Conjecture 8.3 at the L-shaped triples

* `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_geometric_window`: for `ν = (2, 1^k)` and every
  triple with `λ/μ` a vertical strip of `k + 2` boxes in at least three columns (`c_T ≥ 2`), the
  integral Jack pairing `g_T = g_{μν;λ} = ⟨J_μ J_ν, J_λ⟩_α` is a polynomial in `α` with nonnegative integer
  coefficients.
* `jackLink`: the Jack link `g_T = F^J_T · O^J · P_C` at every L-shaped triple (zeta report
  Theorem 6.1).

The Jack proof uses the signed multidegree of the window. In a monomial
degeneration its top-dimensional components contribute products of linear
weights with positive multiplicities. Intersections of lower dimension
do not contribute to that degree. The full Macdonald coefficient can detect
those intersections. `Hook21BddTarget` uses a disjoint partition of lattice
points to compute all degrees. See `notes/hook_family/examples.md`.

Both theorems discharge the intermediate geometric hypotheses. They are
`stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w` and
`jackLink_of_wga` at the window germ theorem `WGA.windowGermTCw` (`WGAAssembly.lean`). The
conditional forms record the inputs of
`stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_all_inputs` (`ZetaClass.lean`):
* `jackLink_of_three` and
  `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_det_colon`
  assume `WindowGermTCw` (window germ note Thm 1.3 with the weights of the free factor),
  `KTT.HookModel` (KTT note Lemma 2.1, for tangent cones) and `DetColon n` for `n ≥ 3`
  (`F_{k+2} : det B ⊆ F_k` in `ℂ[B]`);
* `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_dep_symbolic_power_and_minor_order_additive`
  replaces `DetColon n` by `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n` and `bruns_conca_math_0302058v3_sec_2_order_additive_minors n`, from which it is proved
  (`detColon_of_published`);
* `jackLink_of_two` and
  `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model`
  assume `WindowGermTCw` and `KTT.HookModel`, and `jackLink_of_wga` and
  `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w` assume
  `WindowGermTCw` alone, since `KTT.hookModel` (`KTTHookModel.lean`) is proved.

The other inputs of `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_all_inputs` are
proved: `CharBalance` (`Balance.charBalance`), `TCYClass` (`tcYClass`, `ZetaTCYClass.lean`),
`SchurTCw` (`schurTCw`, `KTTSchurTC.lean`), and `YnClassEq n` for `n ≥ 3` from `DetColon n`
(`ynClassEq_of_detColon`, `UnionYnClassDEP.lean`). The final theorem has five transitive
admissions. Two are the theorems of Knutson and Miller on multidegrees.
Three include arguments from our notes. The window germ note, Proposition 5.2, restricts
irreducibility of the nested Hilbert scheme to pairs in two charts (`WGANested.lean`).
The union note gives the product of stratum classes and the translation of Nakajima's
fixed-point theorem (Theorems A.2 and A.6, `UnionJackTheorem.lean`).

The notes are in `stanley/hidden_structure_2/`: the zeta report `zeta_symmetry_report.md`, the
window germ note `window_germ_note.tex` and the KTT note `ktt_tangent_cones_note.tex`.
-/

namespace UnionCorr

namespace Zeta

/-- **The Jack link `g_T = F_T · O · P_C`** at every L-shaped triple, from three hypotheses:
`WindowGermTCw`, `KTT.HookModel`, and `DetColon n` for every `n ≥ 3`. -/
theorem jackLink_of_three (hW : WGA.WindowGermTCw) (hM : KTT.HookModel)
    (hD : ∀ n, 3 ≤ n → DetColon n) : JackLink :=
  jackLink_of hW hM schurTCw tcYClass (fun n hn => ynClassEq_of_detColon n hn (hD n hn))
    Balance.charBalance

/-- **Stanley's Conjecture 8.3 at the L-shaped triples** (`c_T ≥ 2` for `ν = (2, 1^k)`), from three
hypotheses: `WindowGermTCw`, `KTT.HookModel`, and `DetColon n` for every `n ≥ 3`. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_det_colon
    (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hD : ∀ n, 3 ≤ n → DetColon n) :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples :=
  stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_all_inputs hW hM schurTCw tcYClass
    (fun n hn => ynClassEq_of_detColon n hn (hD n hn)) Balance.charBalance

/-- **Stanley's Conjecture 8.3 at the L-shaped triples**, from the two results of our notes
`WindowGermTCw` and `KTT.HookModel`, and from two published statements on the symbolic powers of
the ideal of the minors of size `n − 1`: `de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors` (De Concini–Eisenbud–Procesi 1980,
Thm 7.1 (2)) and `bruns_conca_math_0302058v3_sec_2_order_additive_minors` (Bruns–Conca, §2). `DetColon` is proved from the last two
(`detColon_of_published`). -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_dep_symbolic_power_and_minor_order_additive
    (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hP : ∀ n, 3 ≤ n → de_concini_eisenbud_procesi1980_thm_7_1_part_2_symbolic_power_minors n)
    (hA : ∀ n, 3 ≤ n → bruns_conca_math_0302058v3_sec_2_order_additive_minors n) :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples :=
  stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_det_colon
    hW hM fun n hn => detColon_of_published n (by omega) (hP n hn) (hA n hn)

/-- **The Jack link `g_T = F_T · O · P_C`** at every L-shaped triple, from the two results of our
notes `WindowGermTCw` and `KTT.HookModel`. `DetColon n` is `detColon`, proved with no `sorry`
(`UnionYnDetColonN.lean`). -/
theorem jackLink_of_two (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) : JackLink :=
  jackLink_of_three hW hM fun n hn => detColon n (by omega)

/-- **Stanley's Conjecture 8.3 at the L-shaped triples** (`c_T ≥ 2` for `ν = (2, 1^k)`), from the two
results of our notes `WindowGermTCw` and `KTT.HookModel`. The four remaining admissions
are the two multidegree results and the two inputs to `unionJack`. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model
    (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples :=
  stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model_and_det_colon
    hW hM fun n hn => detColon n (by omega)

/-- **The Jack link at every L-shaped triple**, from `WindowGermTCw` alone (`KTT.hookModel`,
`KTTHookModel.lean`, proves KTT Lemma 2.1 for tangent cones). -/
theorem jackLink_of_wga (hW : WGA.WindowGermTCw) : JackLink :=
  jackLink_of_two hW KTT.hookModel

/-- **Stanley's Conjecture 8.3 at the L-shaped triples** (`c_T ≥ 2` for `ν = (2, 1^k)`), from the
window germ theorem `WindowGermTCw` alone. The four remaining admissions are the two multidegree
results and the two inputs to `unionJack`. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w
    (hW : WGA.WindowGermTCw) : stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples :=
  stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w_and_hook_model hW
    KTT.hookModel

/-- **The Jack link at L-shaped triples** (zeta report, Theorem 6.1).
The integral Jack pairing is the product of the exterior hooks `extProdJ`,
the observer hooks `obsJ` and the signed window multidegree `PCat` evaluated
at the strip characters. The window germ input is `WGA.windowGermTCw`. -/
theorem jackLink : JackLink :=
  jackLink_of_wga WGA.windowGermTCw

/-- **Stanley's Conjecture 8.3 at L-shaped triples.** For `ν = (2, 1^k)` and a
vertical strip `λ/μ` of `k+2` boxes in at least three columns, the integral
Jack pairing belongs to `ℕ[α]`. The sign counts in `Geo.classP_nonneg` give
products of linear hooks in the window. The exterior and observer hooks
are already nonnegative. This proof uses the two external results and
three admissions with local arguments described above.
`stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_holds` (`Hook21Combined`) proves the
same statement without admissions. This proof was named `…_at_l_shaped_triples_holds` before
the rename of the two proofs. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_geometric_window :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples :=
  stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_window_germ_tc_w WGA.windowGermTCw

end Zeta

end UnionCorr
