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

Both theorems assemble the inputs of `jackLink_of` (`ZetaClass.lean`). The first is
`stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link` applied to `jackLink`. The
conditional form `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_all_inputs`
(`ZetaClass.lean`) takes the same inputs as hypotheses and has no user in Lean.
Each input is proved, with the admissions listed below:
`WindowGermTCw` (`WGA.windowGermTCw`, `WGAAssembly.lean`; window germ note Thm 1.3 with the
weights of the free factor), `KTT.HookModel` (`KTT.hookModel`, `KTTHookModel.lean`; KTT note
Lemma 2.1 for tangent cones), `CharBalance` (`Balance.charBalance`), `TCYClass` (`tcYClass`,
`ZetaTCYClass.lean`), `SchurTCw` (`schurTCw`, `KTTSchurTC.lean`), and `YnClassEq n` for `n ≥ 3`,
from `DetColon n` (`ynClassEq_of_detColon`, `UnionYnClassDEP.lean`; `detColon`,
`UnionDetColon.lean`, is proved with no `sorry`). `jackLink_of_two` takes `WindowGermTCw` and
`KTT.HookModel` as hypotheses, as `ZetaCore.lean` uses it.

The final theorem has five transitive admissions. Two are the theorems of Knutson and Miller on
multidegrees. Three include arguments from our notes. The window germ note, Proposition 5.2,
restricts irreducibility of the nested Hilbert scheme to pairs in two charts (`WGANested.lean`).
The union note gives the product of stratum classes and the translation of Nakajima's
fixed-point theorem (Theorems A.2 and A.6, `UnionJackTheorem.lean`). The admission on nested
pairs in charts enters through `WGA.windowGermTCw`. Given `WindowGermTCw` as a hypothesis, as in
`jackLink_of_two`, four admissions remain: the two multidegree results and the two inputs to
`unionJack`.

The notes are in `stanley/hidden_structure_2/`: the zeta report `zeta_symmetry_report.md`, the
window germ note `window_germ_note.tex` and the KTT note `ktt_tangent_cones_note.tex`.
-/

namespace UnionCorr

namespace Zeta

/-- **The Jack link `g_T = F_T · O · P_C`** at every L-shaped triple, from the two results of our
notes `WindowGermTCw` and `KTT.HookModel`. `DetColon n` is `detColon` (`UnionDetColon.lean`),
which is `detColonN` of `UnionYnDetColonN.lean` and uses no `sorry`. -/
theorem jackLink_of_two (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) : JackLink :=
  jackLink_of hW hM schurTCw tcYClass
    (fun n hn => ynClassEq_of_detColon n hn (detColon n (by omega))) Balance.charBalance

/-- **The Jack link at L-shaped triples** (zeta report, Theorem 6.1).
The integral Jack pairing is the product of the exterior hooks `extProdJ`,
the observer hooks `obsJ` and the signed window multidegree `PCat` evaluated
at the strip characters. The window germ input is `WGA.windowGermTCw`, and `KTT.hookModel`
(`KTTHookModel.lean`) proves KTT Lemma 2.1 for tangent cones. -/
theorem jackLink : JackLink :=
  jackLink_of_two WGA.windowGermTCw KTT.hookModel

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
  Assembly.stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link jackLink

end Zeta

end UnionCorr
