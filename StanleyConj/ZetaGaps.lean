import StanleyConj.ZetaBasic

/-!
# The column gap counts are nonnegative

This file proves `McolNonneg` of `ZetaDefs.lean`: `c_{j+1} - c_j - 1 ≥ 0`, because the strip
columns are listed in strictly increasing order (`compCol_strictMono`). The statement is
elementary and no source is used.
-/

namespace UnionCorr

namespace Zeta

/- Proof. `compCol` is the order embedding of `Fin (m+1)` onto the strip columns, so
`c_j < c_{j+1}` and $\mathrm{mcol}_j = c_{j+1} - c_j - 1 \ge 0$. -/
/-- `McolNonneg`: for all `μ`, `λ` with `m + 1` strip columns and every `j < m`, the column
gap count `mcol_j = c_{j+1} - c_j - 1` is nonnegative. -/
theorem mcolNonneg : McolNonneg := by
  intro μ lam m hn j
  have h := compCol_strictMono μ lam hn (Fin.castSucc_lt_succ (i := j))
  unfold mcol
  omega

end Zeta

end UnionCorr
