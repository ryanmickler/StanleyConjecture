import LeanChecker

/-!
# Kernel replay for one CI module

The `leanchecker` executable expands each argument as a module prefix.
Calling its per-module entry point directly lets us check the umbrella
`StanleyConj` without also replaying all its children in the same job.
-/

#eval show IO Unit from do
  let some target ← IO.getEnv "REPLAY_MODULE"
    | throw <| IO.userError "Set REPLAY_MODULE using scripts/replay.py"
  replayFromImports target.toName
