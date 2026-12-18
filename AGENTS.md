# Stanley Conjecture contributor instructions

## Autoformalization

### Statements and proofs

- Start from the exact source statement and its proof. Check the hypotheses,
  quantifiers, and conclusion before implementing. Map the source's objects to
  existing Lean declarations and check conventions that affect the statement,
  such as row and column indexing, parameter inversions, and normalization.
- Reuse definitions and proved lemmas from the library and Mathlib. Keep the
  result at the scope justified by the proof. Put results specific to the
  `(2, 1^k)` family or CASE2 in the corresponding family modules. General
  modules must be able to build independently of the family modules, as
  checked by `tools/check_layers.sh`.
- State an open claim as a `def … : Prop` and pass it as an explicit hypothesis
  to downstream results. Give the proof a separate theorem. Report precisely
  which implication, equivalence, or special case Lean established.

### Result names

- Follow the namespace and naming pattern of nearby declarations. Use
  descriptive names for mathematical objects, intermediate results, and
  consequences. Keep established declaration names and reuse the project's
  terminology.
- For a numbered result from the literature, follow the existing pattern of
  author and year or versioned arXiv identifier, result kind and number, and
  a short mathematical description. Examples include
  `stanley1989_conj_8_3_nonnegativity`,
  `macdonald1995_vi_eq_6_19_norm_formula`, and
  `mickler_2606_17822v3_thm_2_mac_lr_laurent`. Use the numbering of the cited
  version. Where an established pattern pairs a named `Prop` with its proof,
  use `_holds` for the theorem proving it. Use suffixes such as `_iff` and
  `_of_…` to make the relationship clear when they fit the local pattern.

### Docstrings and citations

Write a Lean `/-- … -/` docstring when introducing a theorem, lemma, or
mathematical definition, including named intermediate results. Update it when
the statement changes.

State the mathematical claim in the language of the project. Mention any
hypothesis that affects how the result can be used. For a key proof step,
explain briefly how it advances the argument. For example, in the work on
the K-theoretic Grojnowski union theorem (`F_K`), say whether an ideal equality holds over
an arbitrary affine base, on a free chart, or only after passing to the
radical.

When a result uses the literature, check the result and hypotheses in the
cited version. Give the authors, title, edition or version, and exact theorem,
proposition, or equation. Include the page and a stable reference when
available. For unpublished work, give the manuscript or note, label or
section, and the version, date, or commit used. Attribute the published input
precisely and describe any further deduction proved here. Say when the source
states a result without a proof or when an attribution was checked only through
a secondary source.

### Admissions and proof status

Use `sorry` for a genuinely external published input whose Lean proof is
outside the current effort. State the input faithfully and prove any local
translation or consequence separately when possible. Results of Ryan's papers
and our notes are proof targets. Until proved, use explicit hypotheses for
them. An admission of our own result requires Ryan's explicit decision, as
recorded for the K-theoretic Grojnowski union theorem (Statement `F_K`). Keep definitions
free of admissions, and avoid `admit` and user-declared axioms.

Preserve the docstring markers recognized by `scripts/sorry_report.py`.

| Kind | Marker and attribution |
| --- | --- |
| External published input | Start with `**Cited theorem.**` and give a `**Source.**` paragraph. Preserve existing `**Cited**` or `**External**` markers when revising a declaration. |
| Published result with our part | Use separate `**Published:**` and `**Ours:**` paragraphs to identify the cited input and our translation or deduction. |
| Explicitly authorized unpublished result | Use `*Ours, not published.*` and cite Ryan's decision and the proof or notes when available. |

For each admitted declaration, give the exact source and location, state the
claim in the source's conventions, and explain the translation to Lean. Spell
out changes in assumptions, scope, normalization, or mathematical objects. Say
which source passages or proof steps were checked, how, and when. See
`StanleyConj/GeoExternal.lean`, `StanleyConj/UnionJackTheorem.lean`, and
`StanleyConj/UnionFKTheorem.lean` for the three kinds of admission.

Run `python3 scripts/sorry_report.py --strict` when changing an admission or
its provenance. The report inventories direct uses of `sorry`. Use
`#print axioms` and `#sorry_deps` to check the axioms and transitive admissions
of results you report. Name any remaining admissions and classify their
provenance in a handoff. A build verifies elaboration under those dependencies.

## Mathematical writing

- Lead progress reports and replies with the result, the scope of the check,
  and what the outcome establishes. Use the manuscript's labels, the Lean
  declaration name, or an established name from the literature. If a new name
  is necessary, identify it as ours.
- Use plain, literal language. Write “has” or “admits” for a structure and
  describe the actual mathematical operation. Avoid using “carries,” “peels,”
  and “survives” as metaphors. Omit rhetorical flourishes, praise, and signposts
  such as “Recall” or “The following makes this precise.” Refer to authors by
  surname or use singular “they” when their pronouns are unknown.
- State the hypotheses and conclusion in complete sentences. Give the exact
  correction term or describe the precise difference when a formula needs
  qualification. Use separate sentences or conjunctions in prose. Keep proofs
  focused on the identities and deductions that establish the claim.
- Introduce an object and its definition together, as in “the module consisting
  of …”. Use `:=` for a definition and `=` for an identity. Reuse established
  notation, show the parameters an object depends on, and explain each symbol at
  its first use in a section or standalone reply. Refer back to an existing
  definition when it is needed later.
- Place the reference next to the authors' names and give the exact theorem,
  proposition, or equation where it is used. State what the source proves in
  its own conventions and identify any further deduction made here.
- In Jack LR notation, `g_{μν;λ}` is the norm-cleared pairing
  `⟨J_μ J_ν, J_λ⟩`, and `g^λ_{μν}` is the coefficient `g_{μν;λ}/j_λ`.
  Call `G_T(q,t) := ⟨J_μ J_ν, J_λ⟩_{q,t}` the Macdonald coefficient, and
  its normalizations the normalized Macdonald coefficient. On the Macdonald
  side, say “pairing” only for the scalar product `⟨·,·⟩_{q,t}` itself.
  Use the established upper and lower hooks and window notation. For the
  Macdonald wall-factorization manuscript, keep physical Stanley diagrams and
  lattice diagrams distinct, name the exterior factor, observer factor,
  residual unit, and active factor separately, and present Jack as the
  degeneration of the Macdonald construction.

## Figures and diagrams

- Match the source paper's fonts, mathematical notation, line weights, colours
  and diagram layout as closely as possible. Check its TeX source when available.
  Apply the same conventions to plots, worked examples and interactive views.
- Show only what the reader needs to see the mathematical point. Keep necessary
  labels, scales and keys. Put explanations in the caption or surrounding text.
  Omit decorative frames, repeated headings and redundant legends.
- Use **French notation** for Young diagrams and tableaux. Put the longest row
  at the bottom. Count rows upwards and columns to the right. An arm counts
  boxes to the right and a leg counts boxes above. In zero-based code, row
  zero is the bottom row. Preserve the mathematical indices and reading order
  when mapping stored rows to screen coordinates.
- For Stanley diagrams, follow the vertical Pieri example in
  `hidden_structure_2/wall_factorization.tex` and the typography of `gkm/c3.tex`.
  Use Latin Modern, adjoining square `ytableau` cells and small upright letters.
  Use green for L (RGB 153, 211, 80) and blue for U (RGB 80, 153, 211).
  Draw the two inputs above the bar and the output below it. Distinguish the
  recorded letters from the product letters, which exchange L and U on the
  output. See
  [the figure source](notes/stanley_8_5/canonical_diagram/figures/figures.tex).

## Math in Markdown and chat

- Use `$$ … $$` on one line for simple displays, with blank lines on both sides.
  In chat, indent displays under list items. For repository files, follow
  the GitHub rules below.
- Keep inline `$…$` to at most 60 characters and display longer formulas.
  Put spaces or suitable punctuation outside the delimiters and keep the
  formula flush against them. An opening delimiter can follow a space,
  `(`, `[`, an emphasis mark, or the start of a line. A closing delimiter can
  precede a space, the end of a line, or one of `. , ; : ! ? ) ] -`.
- Use plain numerals or Unicode for short expressions when they read clearly.
  In inline TeX, brace capital subscripts on capital letters (`$K_{B}$`), use
  explicit spacing in products, and put words in `\text{…}`. Keep
  brackets balanced and use commands such as `\lVert`, `\rVert`, and `\rvert`
  for bars. Prefer a single letter, a subscript, or explicit TeX notation in
  inline math. For a leading parenthesis, use a command or exponent in the
  formula, or write a plain list such as `$(s, t)$`. Put trailing punctuation
  outside the closing delimiter.
- Before returning a Markdown note, check for long inline formulas and display
  lines that touch prose.

### GitHub rendering

- For repository Markdown, preserve the TeX through GitHub’s Markdown parser.
  Use ordinary dollar delimiters for simple expressions. When punctuation
  could be interpreted as Markdown, use GitHub’s protected inline form
  (``$`J_\mu\,J_\nu`$``) or a fenced `math` block for a display. This
  overrides the one-line display rule for those blocks. In particular,
  protect thin spaces, escaped braces, number signs and matrix or alignment
  row breaks. Put spaces around less-than signs, as in `k < n`. GitHub
  can drop the upper bound when it reads `<n` as markup. Keep math out of
  link labels. In lists, use a short protected inline expression or move
  the display outside the list.
- Use supported commands such as `\mathrm{tr}` for named operators and
  `\lVert` and `\rVert` for norms. GitHub rejects `\operatorname`.
  See [GitHub’s math syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions).
- Write letters in special alphabets as Unicode characters inside the
  math, for example `$𝔏$`, `$ℂ^2$`, `$𝒪$`, `$𝖳$` and `$𝐱$`. GitHub
  renders math as MathML, and Chrome and other Chromium-based browsers
  ignore the fonts that `\mathfrak`, `\mathbb`, `\mathcal`, `\mathsf`
  and `\mathbf` request, so `$\mathfrak L$` shows as a plain L. These
  browsers also omit the frame of `\boxed` and the brace of `\underbrace`.
- After pushing changes to Markdown equations, run
  `python3 scripts/check_markdown_math.py` on the pushed revision. Open each
  changed page in GitHub’s **Preview** and compare the affected expressions
  with the source. Check products, subscripts, set braces, alignment, and
  matrix rows. Fix raw TeX, rendering errors and lost notation before marking
  the PR ready. Record the revision and checks in the PR. A local MathJax
  run alone cannot detect Markdown rewriting or GitHub’s command restrictions.

## Research sources and verification

- Sketch the mathematical argument and identify what needs verification before
  substantial proof changes. Keep edits focused on the proof effort and preserve
  the source's notation and conventions.
- In the companion Stanley research repository, use `gkm/c3.tex` for the daddy and
  K-transform work and `hidden_structure_2/wall_factorization.tex` for fractional
  subdivision and Macdonald wall factorization. Use the relevant manuscript
  section for notation and claim status.
- Record whether a claim has a written proof, an exact computational check, or a
  Lean proof. For a Sage or Python check, record the script, invocation, and
  range of inputs checked. Keep reproducible scripts in the relevant repository.

## Lean toolchain and local checks

- `lean-toolchain` pins Lean 4 to `leanprover/lean4:v4.34.0-rc2`. `lakefile.toml`
  pins Mathlib to `16edf57de7933555826307a3d81b4391a3657a09` to match Axiom
  Math Stacks. `lake-manifest.json` records the exact dependency revisions.
  This pin preserves the monomial-first `MvPolynomial.coeff m p` used by the
  library. The Lake configuration turns
  off `autoImplicit` and `relaxedAutoImplicit`. Use the pinned toolchain and
  dependency revisions in each worktree.
- In a fresh worktree, use `lake exe cache get` to fetch cached Mathlib builds
  and `lake build` to build the library. See `README.md` for the build commands.
  While working, build the affected modules and record the command and outcome.
  Run `lake build` before submitting new Lean results and use `#sorry_deps`
  from `tools/SorryDeps.lean` to report transitive admissions.

## Continuous integration and pull requests

- Land every new Lean result through a pull request into `main`. Commit the
  result and its prerequisites on a topic branch, push that branch, and open
  or update its PR. Coordinate umbrella imports so the library build includes
  the new modules.
- `.github/workflows/ci.yml` runs on PR updates, pushes to `main`, and manual
  dispatch. A new PR run cancels the previous run for that PR. The **Audit**
  job runs `scripts/audit.sh` for axioms, local paths, and the `sorry` inventory,
  then runs `tools/check_layers.sh` to enforce the general and family import
  boundaries. On a PR it also runs `scripts/check_notes_updated.sh`, which
  warns when the PR changes no file under `notes/`.
- **Lean changes** runs `scripts/check_lean_changed.sh`. On a PR, the build and
  the kernel replay run only when the PR changes a `.lean` file, the Lake
  configuration, `scripts/sorry_report.py`, `scripts/highlights.expected`,
  `scripts/replay.py` or the workflow. Pushes to `main` and manual runs always
  build.
- **Build and check** builds `StanleyConj` with the pinned toolchain and audits
  axioms against the allowlist in the workflow. It starts from the cached build
  of the latest `main` commit, which only runs on `main` save, so a PR compiles
  only the modules it changes and the modules that import them. It runs
  `scripts/sorry_report.py --strict`,
  publishes the report as an artifact, and compares the output of
  `scripts/Highlights.lean` with `scripts/highlights.expected`. If a PR
  intentionally changes a highlighted result's proof dependencies, update
  the status and snapshot with the proof change.
- **Kernel replay** splits the compiled library, including the umbrella,
  across eight jobs. Each job uses the same build artifact and calls
  `leanchecker`’s `replayFromImports` on one module per process.
  After `lake build`, run `python3 scripts/replay.py 0 8` to reproduce
  the first job locally. Use indices 0 through 7 for the full check.
  Add `--list` to inspect a job’s modules without replaying them.
- **CI passed** requires the change detection and the audit, and, when Lean files
  changed, the build and every replay job. The checked-in ruleset
  `.github/rulesets/main.json` specifies PRs, an up-to-date branch, and that
  passing check for the default branch. Wait for **CI passed**, then use
  **Squash and merge** by default. Use a squash commit message that summarizes
  the full PR. The separate **Docs** workflow builds API documentation on
  `main` or manual dispatch. The Docs workflow is independent of the merge check.

### Notes and the guide

Each PR decides whether the notes under `notes/` and `HIGHLIGHTS.md` need a
change. Update the notes in the same PR when it does any of the following.

- It proves a result or changes a proof. Update the main note of the result
  in its area's folder: the statement, the proof outline, the Lean
  declarations and the admitted inputs. `notes/README.md` lists the folders
  and their notes. Add a note, or a folder for a new area, when there is
  none, and list it in `notes/README.md`.
- It advances unfinished work. Update the effort's `progress.md` under
  `notes/inprogress/` with what changed, the verification commands and their
  outcomes, and the next step.
- It renames, moves or removes a declaration or a file that a note names.

A PR that does none of these, such as a fix to CI, can leave the notes
unchanged. The **Audit** job warns when a PR changes no file under `notes/`.

Update `HIGHLIGHTS.md` in the same PR when the PR does any of the following.

- It proves, restates or retracts a result that the guide describes, or
  proves a result that belongs there.
- It changes the status of such a result, its admitted inputs or its
  explicit hypotheses.
- It renames, moves or removes a declaration, file or heading that the
  guide links.

Update `README.md` only when a main result or its admitted inputs change.
Update `scripts/docs_index.html` when it names a changed declaration; the
**Docs** build fails on a missing name. In the PR description, list the notes
and guide sections that changed, or say why neither needs a change.

### Pull request descriptions

Write a detailed description for every PR, including drafts and changes to
documentation or infrastructure. Use `.github/pull_request_template.md` and
fill in each applicable section even when opening the PR from the CLI. Update
the description when the diff or verification status changes.

Explain the motivation and each substantive change at the file or module level.
For Lean work, give the fully qualified declarations, the mathematical claims
and their scope, the proof approach, and any changes to existing statements or
dependencies. Cite the sources used and list remaining hypotheses and direct
or transitive `sorry` dependencies. State which checks ran and what they found.
Link prerequisite PRs and identify the parts that need particular review.

## Parallel proof work

- Use a named topic branch and a separate Git worktree for each concurrent proof
  effort. Confirm the branch, checkout, and files you own before editing. Keep
  one active writer per worktree and preserve existing changes. Claude Code and
  Codex can use the same worktree in sequence when handing off an effort.
- Base a topic branch on a commit containing its prerequisites. Keep changes to
  a shared definition or theorem statement in a focused commit owned by one
  effort. Dependent efforts can incorporate that commit in their own branches.
- Coordinate changes to the umbrella import `StanleyConj.lean`, `HIGHLIGHTS.md`,
  and the proof-dependency snapshot in `scripts/` with whoever is integrating
  the results.

## Progress and handoffs

- Keep the notes of each unfinished effort in its own folder
  `notes/inprogress/<effort>/` on its topic branch. The folder's `progress.md`
  records the goal, branch, files owned, completed work, blockers, and next
  step. Research notes of the effort go in the same folder. Update and commit
  `progress.md` when a dependency is ready, a statement changes, or work
  reaches a blocker or handoff.
- When an effort finishes, move its proved results into the notes of their
  result area, listed in `notes/README.md`, and remove the effort's folder.
  Git history and the merged PR keep its record.
- For each result offered to another effort, give the fully qualified Lean
  declaration, import module, exact code commit, verification command and
  outcome, and remaining `sorry` dependencies. Cite the relevant manuscript
  section or published result when applicable.
- Read the relevant notes when starting or resuming work and before taking a
  dependency. In linked worktrees of the same clone, read a committed note from
  another branch with `git show <branch>:notes/inprogress/<effort>/progress.md`.
