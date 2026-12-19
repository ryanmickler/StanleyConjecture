# Facets and codegree of the flow polytope: progress

**Goal.** Prove in Lean, without admissions, the facet theorem and the codegree theorem for
the flow polytope 𝒫_{n,R,s} found on 18 December 2026 from Copilot's data in
`notes/inprogress/macdonald_flow_polytope/ehrhart_conjectures.md` on the branch
`copilot/flow-polytope-ehrhart` (commit `07f28f4`).

**Branch.** `claude/flow-facets-codegree-aeab96`, based on `origin/main` at `7ba9bad`.

**Files owned.** `StanleyConj/MacdonaldFlowStrictCuts.lean`,
`StanleyConj/MacdonaldFlowCodegree.lean`, `StanleyConj/MacdonaldFlowFacets.lean`,
`checks/check_flow_facets_codegree.py`, `notes/flow_polytope/` and this folder.

## Done

* `MacdonaldFlowStrictCuts`: flow formulas at the intermediate vertices, counts of internal
  edges, the cut identity for tables and the strict cut criterion.
* `MacdonaldFlowCodegree`: `MacdonaldFlow.exists_isStrictInteriorPoint_iff` and
  `MacdonaldFlow.isLeast_codegree`, with no admissions. Checked with
  `lake env lean StanleyConj/MacdonaldFlowCodegree.lean` (no errors, no warnings).

## Next

* `MacdonaldFlowFacets`: the description by the family 𝓛, the witnesses, the count.
* Check script, result note, HIGHLIGHTS, full build and checks, PR.
