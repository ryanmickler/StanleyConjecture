# Split kernel replay across CI jobs

The change starts on `codex/stanley-ec-integration` ([#28](https://github.com/ryanmickler/StanleyConjecture/pull/28))
and applies to the dependent [#33](https://github.com/ryanmickler/StanleyConjecture/pull/33)
and [#34](https://github.com/ryanmickler/StanleyConjecture/pull/34).
It changes `.github/workflows/ci.yml`, `scripts/replay.py`, `scripts/Replay.lean`
and the contributor instructions. The library, proof dependencies and
axiom allowlist are unchanged.

## Failure and scope

[The build on #28](https://github.com/ryanmickler/StanleyConjecture/actions/runs/49059412233/job/150907283498)
finished all 9,544 Lake jobs and reached the four-hour job limit during
kernel replay. The runners for #33 and #34 lost contact during the Lean
action. Their build logs were unavailable, so the failing stage is unknown.

## Implementation

The build job publishes the compiled project and package libraries as
one compressed artifact for the current run. Eight jobs read the same
artifact. The sorted module list includes the umbrella and is split by
index modulo the number of jobs. Every source must have a compiled object.
Each job logs the module name and starts a fresh Lean process for it.

The bundled checker treats a command-line module as a prefix.
`scripts/Replay.lean` calls its `replayFromImports` function directly to
check exactly one module. See Lean’s checker sources for
[4.33.1](https://github.com/leanprover/lean4/blob/v4.33.1/src/lean/LeanChecker.lean)
and [4.34.0-rc2](https://github.com/leanprover/lean4/blob/v4.34.0-rc2/src/lean/LeanChecker.lean).
The required **CI passed** job checks the results of the audit, build
and entire replay matrix.

## Checks before pushing

- After `lake build`, use `python3 scripts/replay.py 0 8 --list` through
  `python3 scripts/replay.py 7 8 --list`. The combined assignments matched
  the source lists at `cbac109` (679), `1233e20` (682) and `2ec1988` (682),
  with each name occurring once. For the first revision the list test
  used placeholder objects in a temporary directory.
- On both toolchains, `python3 scripts/replay.py 0 341` and
  `python3 scripts/replay.py 1 682` replayed three modules including the
  umbrella. After extracting the Stacks build archive in a fresh directory,
  the umbrella and `StanleyConj.WGAFlatStacks` replayed without Lake or
  dependency source checkouts.
- Invalid shard arguments, a missing umbrella and an invalid compiled object
  all failed. The final shell step accepted only three successes in the 64
  combinations of success, failure, cancellation and skipped jobs.
  `scripts/audit.sh`, `tools/check_layers.sh` and `git diff --check` passed
  on the base PR.

The next check is the complete GitHub-hosted replay for each PR. A new
build is needed to rerun a shard once the one-day artifact expires.
