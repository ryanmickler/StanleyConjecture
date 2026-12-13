# Hook nonnegativity and regular closed points

Branch `codex/hook-proof-and-00ts` starts at `cbac109`, the head of PR #28.

## Stanley 8.3 for one hook input

`StanleyConj.BddJackSpecialization` proves `SymFun.jack_nonneg_of_bdd` in
matching degree. The substitution sends the two coordinates to α and ε.
Reduction modulo ε preserves natural coefficients. In
`StanleyConj.Hook21Combined` this proves nonnegativity for vertical strips
in at least three columns. `StanleyConj.Hook21Target` supplies the other
four cases to both proofs.

`UnionCorr.Zeta.stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k_of_bdd_and_pieri`
has no admissions. The original theorem ending in `_holds` still uses
the geometric window at higher multiplicities. Its dependencies are
[listed in the highlights](../../HIGHLIGHTS.md#conjecture-83-for-ν--2-1k).

`lake build StanleyConj.Hook21Combined`, `lake build` and `lake env leanchecker -v`
on both targets and both new modules passed. `#print axioms` and `#sorry_deps`
give only the three standard axioms and no admissions for the combined proof.
`lake env lean scripts/Highlights.lean` added three results without changing
the dependencies of any existing result.

## Regular closed points

The next step is to replace the admission of Stacks 00TS, (1) ⇒ (4) in
`WGAFlatStacks` and recheck its uses in the geometric proof and Statement F_K.
