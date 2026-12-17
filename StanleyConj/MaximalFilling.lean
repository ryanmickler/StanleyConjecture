import StanleyConj.Conjectures

/-!
# The maximal filling case of Conjecture 8.5: Stanley (1989), Proposition 8.6

Stanley's Proposition 8.6 assumes `c^λ_{μν} = 1` and that the unique Littlewood–Richardson
tableau `T` of shape `λ/μ` and weight `ν` fills every column of `λ/μ` with `1, 2, …, n_C` from
its top cell. Equivalently (Stanley, loc. cit.), for every `k ≥ 1` the number of columns of
`λ/μ` of length `k` is `ν_k - ν_{k+1}`; this is `IsMaximalFilling`, stated as
`ν_{k+1} = #{columns of λ/μ of length > k}`. Then `T` is determined by `λ` and `μ`: the entry
of the cell `(i, j)` of `λ/μ` is `i + 1 - μ'_{j+1}` (rows and columns numbered from `0`).

With `c_j` the largest entry of column `j` of `T` (the length of column `j` of `λ/μ`) and
`r_i` the largest entry of row `i` of `T` (`0` for an empty row), Proposition 8.6 gives
`⟨J_μ J_ν, J_λ⟩_α = [D]` for the Stanley diagram `D` with
* a cell `(i, j)` of `λ` in state `U` if `0 < c_j` and `r_i ≤ c_j`, and in state `L` otherwise;
* a cell `(i, j)` of `μ` in the state of the cell `(i + c_j, j)` of `λ`;
* every cell of `ν` in state `U`.
This is the form of Mickler, arXiv:2401.01582 v3, Theorem 1.11 ("Maximal Filling Case"); in
Stanley's formulation a cell of `λ` in state `U` takes the lower hook.

`macdonald_maximal_filling_diagram_formula` is the same statement with Macdonald hooks and the
Macdonald coefficient. It is stated here, not proved.

**Sources.**
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77 (1989),
  Proposition 8.6, whose proof is a sketch.
* R. Mickler, *The Stanley conjecture revisited*, arXiv:2401.01582v3, Theorem 1.11.
* `lean/stanley/maximal_filling_proof.md` (version of 5 December 2026), ours and unpublished: the
  proof of the Macdonald statement. Its cancellation identity is proved in `MaxFillCancel.lean`.
-/

open SymFun StanleyDiagram

noncomputable section

namespace YoungDiagram

/-- `c_j`: the length of column `j` of `λ/μ`, which is the largest entry of column `j` of the
maximal filling (`0` for an empty column). -/
def colDiff (lam μ : YoungDiagram) (j : ℕ) : ℕ := lam.colLen j - μ.colLen j

/-- `r_i`: the largest entry of row `i` of the maximal filling of `λ/μ`, which sits in the last
cell `(i, λ_{i+1} - 1)` of the row; `0` if row `i` of `λ/μ` is empty. -/
def rowMax (lam μ : YoungDiagram) (i : ℕ) : ℕ :=
  if μ.rowLen i < lam.rowLen i then i + 1 - μ.colLen (lam.rowLen i - 1) else 0

/-- The maximal filling condition: for every `k`, `ν_{k+1}` is the number of columns of `λ/μ`
of length greater than `k`. -/
def IsMaximalFilling (μ ν lam : YoungDiagram) : Prop :=
  ∀ k : ℕ, ν.rowLen k = ((Finset.range (lam.rowLen 0)).filter fun j => k < colDiff lam μ j).card

/-- The state of a cell `(i, j)` of `λ` in the maximal filling diagram: `U` if `0 < c_j` and
`r_i ≤ c_j`, and `L` otherwise. -/
def maxFillState (lam μ : YoungDiagram) (c : ℕ × ℕ) : HookState :=
  if 0 < colDiff lam μ c.2 ∧ rowMax lam μ c.1 ≤ colDiff lam μ c.2 then .U else .L

end YoungDiagram

open YoungDiagram

/-- The Stanley diagram of Proposition 8.6: a cell `(i, j)` of `μ` takes the state of the cell
`(i + c_j, j)` of `λ`, every cell of `ν` is in state `U`, and a cell of `λ` has the state
`maxFillState`. -/
def maxFillDiagram (μ ν lam : YoungDiagram) : StanleyDiagram μ ν lam :=
  (fun c => maxFillState lam μ (c.1.1 + colDiff lam μ c.1.2, c.1.2), fun _ => .U,
    fun c => maxFillState lam μ c.1)

/-- **Stanley (1989), Proposition 8.6** (Jack case), in the form of Mickler, arXiv:2401.01582 v3,
Theorem 1.11 ("Maximal Filling Case"). For every Jack family `P` over `ℚ(α)` and all partitions
`μ, ν, λ` with `c^λ_{μν} = 1` and `IsMaximalFilling μ ν λ`, `⟨J_μ J_ν, J_λ⟩_α = [D]` with Jack
hooks, for the Stanley diagram `D = maxFillDiagram μ ν λ`. -/
def mickler_2401_01582v3_thm_1_11_maximal_filling_jack : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 → IsMaximalFilling μ ν lam →
      jackPair jackAlpha P μ ν lam = value (jackHook jackAlpha) (maxFillDiagram μ ν lam)

/-- **Proposition 8.6, Macdonald case**: for every Macdonald family `P` over `ℚ(q,t)` and all
partitions `μ, ν, λ` with `c^λ_{μν} = 1` and `IsMaximalFilling μ ν λ`,
`⟨J_μ J_ν, J_λ⟩_{q,t} = [D]` with Macdonald hooks, for `D = maxFillDiagram μ ν λ`. -/
def macdonald_maximal_filling_diagram_formula : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P →
    ∀ μ ν lam : YoungDiagram, lrCoeff μ ν lam = 1 → IsMaximalFilling μ ν lam →
      macPair macQ macT P μ ν lam = value (macHook macQ macT) (maxFillDiagram μ ν lam)
