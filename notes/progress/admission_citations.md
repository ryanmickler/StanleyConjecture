# Admission citations and attribution

On 12 December 2026, branch `codex/admission-citations` started from `main` at
`28375a8`. The goal was to check all 19 direct admissions against the cited versions
and correct the description of each input in Lean and the reader guides.

## Scope and findings

This branch owns the docstring changes in `StanleyConj/`, the corresponding passages
in `README.md`, `RESULTS.md`, `HIGHLIGHTS.md` and `formalization.yaml`, the blueprint
overview and three union proof fragments, and the provenance labels in `tools/DepGraph.lean`.
It changes no library statement, proof or import.

The strict report has 16 external results and three admissions with local arguments.
Only the nested-pair classification changed.

* [Nested pairs in charts](../../StanleyConj/WGANested.lean) use Gangopadhyay, Rasul and
  Sebastian, Theorem 3.8, and Haiman, Proposition 2.1. The restriction to two charts is
  in `window_germ_algebraic.tex` (8 December 2026), proof of Proposition 5.2.
* The [two inputs for the Jack equality](../../StanleyConj/UnionJackTheorem.lean) use
  `union_correspondence_note.tex` (7 December 2026), Appendix A. Theorem A.2 proves
  the stratum product by a dimension count. Proposition A.5 uses the single-part case
  of A.2. Theorem A.6 translates Nakajima's fixed-point identity.

## Verification

The documentation and generator changes are in `07e50c8`.

* Elaborated 21 distinct library modules with Lean 4.33.1, including all 12 containing
  admissions, using `lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false` with a
  private copy of the cached library and pinned dependencies. Compared the 17 edited
  library files with `28375a8` after stripping docstrings. All matched.
* Ran `python3 scripts/sorry_report.py --strict` with the fresh Lean warning locations
  converted to Lake's log format. All names and statements matched the baseline.
  All 19 entries have sources. None is wholly our own or unclassified.
* Compared `#print axioms` and `#sorry_deps` with the baseline for the 19 admissions
  and six results in [the snapshot](../../scripts/highlights.expected). The hook and
  L-shaped cases each reach six external and three mixed admissions. Both 8.5 results
  reach eight external inputs. `UnionCorr.unionJack` uses the two mixed inputs from
  Appendix A. Statement F_K reaches three external inputs. The two L-shaped variants
  assuming the window germ theorem each use the multidegree results and the two inputs
  to `unionJack`. Running `scripts/Highlights.lean` reproduced the full snapshot.
* `scripts/audit.sh`, `tools/check_layers.sh`, `git diff --check` and validation against
  the v0.4 metadata schema passed. The Markdown headings and equations are unchanged.
* Rebuilt the dependency graph with `lean tools/DepGraph.lean`. All 19 classifications
  agree with the report. The 655 declarations and 2,628 dependency edges are unchanged.
  The reduced graph rendered with `tred` and `dot`. The blueprint built with
  `plastex -c plastex.cfg web.tex`. All 308 distinct reference targets resolve, and
  all 19 admission labels in the generated HTML agree with the report.

## Handoff

There is no local blocker. The next steps are PR review and the full CI build and
`leanchecker` run. This branch has no dependency on the outstanding GitHub math or
Stanley diagram PRs. Keep the mixed admission names in `tools/DepGraph.lean` consistent
with the strict report when an input is proved or its provenance changes.
