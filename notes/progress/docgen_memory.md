# API documentation memory use

The goal was to publish a searchable Lean API within the GitHub runner's
memory limit. Branch `codex/docgen-memory` started at `423f42d`. The fix in
`b890a58` changed `.github/workflows/docs.yml` and `scripts/build_docs.py`.
[PR #23](https://github.com/ryanmickler/StanleyConjecture/pull/23) landed
the same tree on `main` as `e220ed9`. This follow-up adds only the verification
record. The fix left Lean sources, project dependencies and proof checks
unchanged.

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

The [manual run on b890a58](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49008574593)
passed in 7 minutes 45 seconds. It uploaded the `github-pages` artifact and
skipped deployment. The local site and the downloaded artifact both covered
592 project modules. All 12,472 search entries had matching HTML anchors
and all 30,228 local file references resolved. All 232 dependency redirects
targeted modules in the hosted Mathlib index. Eight optional equation
calculations reached the generator's heartbeat limit. The definitions and
source links are present. `actionlint` 1.7.12, `scripts/audit.sh`,
`tools/check_layers.sh` and `git diff --check` passed.

On pushes to `main`, GitHub Pages publishes the site using GitHub Actions.
The [first run on main](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49008726112)
built the site in 7 minutes 53 seconds. The next push cancelled the run
during deployment. The [live API](https://ryanmickler.github.io/StanleyConjecture/docs/)
already served the index and the [Stanley 8.3 example](https://ryanmickler.github.io/StanleyConjecture/docs/StanleyConj/Hook21Target.html#UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_holds)
with a source link pinned to `e220ed9`.

The [run on be754e7](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49009568987)
built the API in 5 minutes 52 seconds and published it in 10 seconds.
Its artifact covered 596 project modules. All 12,508 search entries and
30,383 local file references resolved. The public search index and the
[GeoOrbitRank page](https://ryanmickler.github.io/StanleyConjecture/docs/StanleyConj/GeoOrbitRank.html)
matched the downloaded files byte for byte. No deployment blocker remains.

Keep the generator pin aligned with `lean-toolchain` on upgrades and
recheck its command-line arguments and the SQLite `modules` table.
