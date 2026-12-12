# API documentation memory use

Branch `codex/docgen-memory` starts at `423f42d`. The fix in `b890a58` owns
`.github/workflows/docs.yml` and `scripts/build_docs.py`. It changes no Lean
source, toolchain, dependency pin in the main project, or proof check.

## Failure and fix

The [Docs run on 28375a8](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49001315015)
and the [run on 423f42d](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49006969580)
exhausted memory in `srcUri.github` jobs for Mathlib and other dependencies.
The previous action requested the recursive `:docs` build with two threads
and 12 GiB of swap.

The workflow now builds [doc-gen4 v4.33.1](https://github.com/leanprover/doc-gen4/tree/e2af49a7b7e5e1a9224008c1f15e7aa4f58a4015)
separately. Its `genCore` command selects imported modules by prefix. The
script loads `StanleyConj` once, fills the source URLs in the temporary
database and calls `fromDb` on just that database. It verifies coverage
against `StanleyConj.lean` and all `StanleyConj/**/*.lean` files, checks the
search index and checks each module's GitHub link. Dependency imports go
to the [hosted Mathlib API](https://leanprover-community.github.io/mathlib4_docs/).
Those external pages track upstream. Project source links use the build commit.

## Verification and handoff

On 12 December 2026, `lake --no-build build StanleyConj` confirmed that the
cached Lean 4.33.1 library was up to date. After `lake build doc-gen4` in a
separate checkout of the generator, the local check was

```sh
python3 scripts/build_docs.py /path/to/doc-gen4/.lake/build/bin/doc-gen4 /path/to/new-site
```

The site contained 592 project modules, 12,472 searchable declarations and
232 redirects to dependency modules. Every declaration anchor resolved.
Eight optional equation calculations reached the generator's heartbeat
limit. The affected definitions are present. `actionlint` 1.7.12, the source
audit, import-layer check and `git diff --check` passed.

The [branch Docs run](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49008574593)
tests the generator and the `github-pages` artifact without publishing.
The next step is to review the artifact and PR. A push to `main` publishes
the site when Pages is enabled and its source is **GitHub Actions**.
Keep the generator pin aligned with `lean-toolchain` on upgrades and
recheck its command-line arguments and SQLite schema.
