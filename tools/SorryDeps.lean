import StanleyConj
import Lean

/-!
# Which `sorry`s does a theorem rest on?

Run from the repository root:

    PATH=$HOME/.elan/bin:$PATH lake env lean tools/SorryDeps.lean

`#sorry_deps c` walks the dependency closure of the constant `c` (types and values, Mathlib
included) and lists the declarations whose own type or value mentions `sorryAx`, that is, those
containing a literal `sorry`. `#print axioms` only says whether `sorryAx` is reachable; this says
from where.
-/

open Lean Meta Elab Command in
elab "#sorry_deps " id:ident : command => do
  let env ← getEnv
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[name]
  let mut sorryDecls : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let consts : Array Name := ci.type.getUsedConstants ++
        (((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[])
      if consts.contains ``sorryAx then sorryDecls := sorryDecls.push n
      for c in consts do
        if !visited.contains c then stack := stack.push c
  logInfo m!"{name}: declarations containing sorry: {sorryDecls}"

-- congruences.tex, Theorem 2
#sorry_deps MacCongruence.mickler_2606_17822v3_thm_2_mac_lr_laurent
#sorry_deps MacCongruence.mickler_2606_17822v3_thm_2_pivot_congruence_lambda
#sorry_deps MacCongruence.mickler_2606_17822v3_thm_2_pivot_congruence_nu
#sorry_deps MacCongruence.mickler_2606_17822v3_thm_2_pivot_congruence_mu
-- congruences.tex, Theorem 3 and Proposition 6 (numbering of arXiv:2606.17822v3)
#sorry_deps MacCongruence.mickler_2606_17822v3_thm_3_laurent_shift_iff
#sorry_deps MacCongruence.mickler_2606_17822v3_prop_6_skew_laurent
-- Macdonald existence and uniqueness
#sorry_deps SymFun.macdonald1995_vi_eq_4_7_exists_unique
-- the Matveev–Wei rule from Matveev–Wei's printed formula (stage 6a)
#sorry_deps mw_rule_of_mwFormula
-- control: depends on a different sorry
#sorry_deps MacCongruence.shiftedLR_eq_zero_of_not_le
