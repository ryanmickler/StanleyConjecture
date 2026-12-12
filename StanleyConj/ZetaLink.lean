import StanleyConj.ZetaGaps
import StanleyConj.KTTYPt
import StanleyConj.GenCharacters
import StanleyConj.GenWindowGerm

/-!
# The geometric link `g_T = F_T · O · P_C` and Stanley's Conjecture 8.3 for `ν = (2, 1^k)`:
definitions and statements

For `ν = (2, 1^k)` and `λ/μ` a vertical strip of `k + 2` boxes in `n ≥ 3` columns, the Jack
coefficient `g_T` is the product `F_T · O · P_C` of the exterior factor `F_T`, the observer factor
`O` and the class `P_C` of the variety `𝒫` at the zeta characters of `ZetaDefs.lean`. This file
defines the objects of this identity and states its steps and consequences, among them Stanley's
Conjecture 8.3 for these triples. The statements are proved in `ZetaLinkTable.lean`
(`ExtWeightsTable`), `ZetaLinkSign.lean` (`ExtSign`), `ZetaClass.lean` (`ClassStrip`),
`ZetaAssembly.lean` (`JackLink` from `ClassStrip`, and the L-shaped Conjecture 8.3 from
`JackLink`), `ZetaCore.lean` (`CoreStaircase`), `ZetaReversal.lean` (`ClassPReversal`) and
`ZetaLinkGap.lean` (`GapNonneg`), and put together in `ZetaTarget.lean`.

**Sources.** All the files are in `stanley/hidden_structure_2/` except the last.
* `zeta_symmetry_report.md` (ours, report of 8 December 2026, refereed the same day, correct after
  repairs; "the zeta report" in this file), Theorems 5.1 and 6.1 and Corollary 5.2.
* `staircase.tex` (ours, unpublished, version of 5 December 2026), Definition 3.6 (L-shaped
  triples and their core), Definition 3.8 (the exterior factor) and Definition 4.6 (the observer
  factor).
* `window_germ_note.tex` (ours, note of 8 December 2026), Theorem 1.3 and Proposition 2.1.
* `ktt_tangent_cones_note.tex` (ours, note of 8 December 2026; "the KTT note"), Lemmas 2.1, 2.2.
* `union_correspondence_note.tex` (ours, note of 6 and 7 December 2026, Appendix F of 9 December;
  "the union note"), Corollary 6.3.
* `wall_factorization_2.tex` (ours, unpublished, version of 7 December 2026): the identity is
  not derived from its pivot congruences.
* `lean/stanley/zeta_lean_proposal.md` (version 2): the statements as formalized, with the
  exterior factor from the states of `staircase.tex` and `stripHom` in the link.

Conventions as in `ZetaDefs.lean`: components `a = 0, …, C` by increasing column, in column `c_a`,
rows `f_a … ℓ_a` (`0`-based); the papers' `γ = c + 1`, `τ = f + 1`, `ϱ = ℓ + 1`.

* **Objects**: `LShaped`, `stripRow`, the core boxes (`coreLam`, `coreMu`, `nuB`), the exterior
  states, `extWeights` (the weights of the hooks of `F_T · O`, Theorem 5.1), `extProdJ`, `obsJ`
  (the Jack values of `F_T` and `O`), `PCat` (`P_C` at the characters `stripHom`), the character
  `eqChar` (of `E_T`). The characters `Char`, `ex`, `conj`, `qChar`, `tanChar` and the weights `uW`,
  `lW` are in `GenCharacters.lean` (namespace `UnionCorr`).
* **Results of our notes with the weights**: `WGA.WindowGermTCw` (window germ note Thm 1.3 with
  the weights of the free factor, from the proof of its Prop. 2.1; stated in
  `GenWindowGerm.lean`, proved as `WGA.windowGermTCw`), `SchurTCw`
  (KTT note Lemma 2.2 with the weights, proved as `schurTCw`), `TCYNoLinear` (proved as
  `tcYNoLinear` in `ZetaStripVertex.lean`), `TCYClass` (union note, proof of Cor. 6.3 (ii), (iii), proved as
  `tcYClass`).
* **Statements**: `EqCharFormula` (Theorem 5.1, Step 1), `ExtWeightsTable` (Steps 2–4),
  `ClassStrip` (Cor. 5.2 (1)), `ExtSign` (Cor. 5.2 (2) with the hook values), `CoreStaircase` and
  `JackWindowing` (`g_T = F_T [g_{T'}]`, an intermediate result that follows from the link),
  `JackLink` (Theorem 6.1), `GapNonneg`,
  `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples`, `ClassPReversal`, and the target
  `stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k`. The link is derived from the zeta
  construction, not from the pivot congruences of `wall_factorization_2.tex`.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical

/-! ## L-shaped triples, strip rows, core boxes -/

/-- An L-shaped triple (`staircase.tex` Def. `def:Lcore`): `ν = (2, 1^k)` and `λ/μ` a vertical
strip of `k + 2` boxes in `n ≥ 3` columns. -/
def LShaped (μ lam : YoungDiagram) (k : ℕ) : Prop :=
  KTT.IsVerticalStrip μ lam ∧ lam.size = μ.size + (k + 2) ∧ 3 ≤ (KTT.stripCols μ lam).card

/-- A strip row: a row that meets `λ/μ`. -/
def stripRow (μ lam : YoungDiagram) (r : ℕ) : Prop := μ.rowLen r < lam.rowLen r

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The core boxes of `λ`: `c_00 = (ℓ_0, c_0)` and `c_ij = (f_i, c_j)` for `j ≤ i`, `i ≥ 1`. -/
def coreLam : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.2 ≤ p.1 ∧ (p.1 : ℕ) ≠ 0).image
      (fun p => ((firstRow μ lam hn p.1).toNat, compCol μ lam hn p.2)) ∪
    (if h : 0 < n then {((lastRow μ lam hn ⟨0, h⟩).toNat, compCol μ lam hn ⟨0, h⟩)} else ∅)

/-- The core boxes of `μ`: `a_ji = (ℓ_j, c_i)` for `i < j`. -/
def coreMu : Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).image
    (fun p => ((lastRow μ lam hn p.2).toNat, compCol μ lam hn p.1))

/-- `|V_0|`, the number of boxes of the first component. -/
def v0 : ℕ := if h : 0 < n then (compLen μ lam hn ⟨0, h⟩).toNat else 0

/-- The row of `b_i` in `ν = (2, 1^k)`: the box of the first column with leg `|V_0| - 1 + i`
(leg of `(r, 0)` is `k - r`). -/
def nuBRow (k i : ℕ) : ℕ := k + 1 - v0 μ lam hn - i

/-! ## The exterior diagram (`def:F`) and the hooks of `F_T · O` -/

/-- State `U` of an exterior box of `μ`: in a strip column and a row that is not a strip row. -/
def stateUMu (c : ℕ × ℕ) : Prop := c.2 ∈ KTT.stripCols μ lam ∧ ¬ stripRow μ lam c.1

/-- State `U` of an exterior box of `λ`: as for `μ`, or in `V_0 \ {c_00}` (column `c_0`, rows
`f_0 ≤ r < ℓ_0`). -/
def stateULam (c : ℕ × ℕ) : Prop :=
  stateUMu μ lam c ∨
    ∃ h : 0 < n, c.2 = compCol μ lam hn ⟨0, h⟩ ∧ (firstRow μ lam hn ⟨0, h⟩).toNat ≤ c.1 ∧
      c.1 < (lastRow μ lam hn ⟨0, h⟩).toNat

/-- The exterior boxes of `ν = (2, 1^k)`: the boxes `(r, 0)`, `1 ≤ r ≤ k`, whose leg `k - r` is not
in `[|V_0| - 1, |V_0| + C - 3] = [|V_0| - 1, |V_0| + n - 4]` (the core boxes `b_0, …, b_{C-2}`, with
`C = n - 1`); state `U` when the leg is less than `|V_0| - 1`, state `L` when it is at least
`|V_0| + C - 2 = |V_0| + n - 3`. -/
def nuExt (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 k).filter fun r => k - r < v0 μ lam hn - 1 ∨ v0 μ lam hn + n - 3 ≤ k - r

/-- **The weights of the hooks of `F_T · O`** (zeta report Theorem 5.1, with the states of
`staircase.tex` Def. `def:F`): an exterior box of `μ` or `ν` gives `U_b` in state `U` and `-L_b` in
state `L`; an exterior box of `λ` gives the weight of the opposite state; the observers `c_00`,
`b_*` give `ε₁`, `ε₂`, and `b_1, …, b_{C-2}` give `-L_b`. -/
def extWeights (k : ℕ) : Multiset (TBasis →₀ ℤ) :=
  ((μ.cells \ coreMu μ lam hn).val.map fun c => if stateUMu μ lam c then uW μ c else lW μ c) +
  ((lam.cells \ coreLam μ lam hn).val.map fun c =>
      if stateULam μ lam hn c then lW lam c else uW lam c) +
  ((nuExt μ lam hn k).val.map fun r =>
      if k - r < v0 μ lam hn - 1 then uW (hook21 k) (r, 0) else lW (hook21 k) (r, 0)) +
  {wt2 1 0, wt2 0 1} +
  ((Finset.Icc 1 (n - 3)).val.map fun i => lW (hook21 k) (nuBRow μ lam hn k i, 0))

/-- **`F^J_T`**, the Jack value of the exterior factor: the product of the hooks of the exterior
boxes in their states (`jackUpper` for `U`, `jackLower` for `L`; a box of `λ` the opposite). -/
def extProdJ (k : ℕ) : RatFunc ℚ :=
  (∏ c ∈ μ.cells \ coreMu μ lam hn,
      if stateUMu μ lam c then jackUpper jackAlpha μ c else jackLower jackAlpha μ c) *
  (∏ c ∈ lam.cells \ coreLam μ lam hn,
      if stateULam μ lam hn c then jackLower jackAlpha lam c else jackUpper jackAlpha lam c) *
  (∏ r ∈ nuExt μ lam hn k,
      if k - r < v0 μ lam hn - 1 then jackUpper jackAlpha (hook21 k) (r, 0)
      else jackLower jackAlpha (hook21 k) (r, 0))

/-- **`O^J`**, the Jack value of the observer factor `(1 - q)(1 - t) ∏_{i=1}^{C-2} h^L_ν(b_i)`
(`staircase.tex` Def. `def:observer`): `α · 1 · ∏ (lower hooks of b_1, …, b_{C-2})`, with
`C - 2 = n - 3`. -/
def obsJ (k : ℕ) : RatFunc ℚ :=
  jackAlpha * ∏ i ∈ Finset.Icc 1 (n - 3), jackLower jackAlpha (hook21 k) (nuBRow μ lam hn k i, 0)

/-- **`P_C` at the zeta characters of `T`** (`zetaHom`, the papers' `M_ab`): `ε_n [𝒫]` at
`zetaHom`, evaluated at `ε₁ = α`, `ε₂ = -1` (`evalJack`), where `ε_n = (-1)^{C(n,2)}` (`eps n`)
and `[𝒫] = classP n` is the multidegree of `𝒫` in `𝕍'`. By `classP_eq_eps_PC` this is `P_C` at
the zeta characters, and by `GapCounts` the papers' `P_C` at the gap counts.
The class computed from the germ theorems is at the characters `stripHom`; the two agree by
`ClassPReversal` and `ZetaTranspose`. -/
def PCat : RatFunc ℚ := (eps n : RatFunc ℚ) * evalJack (linMap (zetaHom μ lam hn) (classP n))

/-- **The core coefficient `[g_{T'}]` as a function of the zeta characters** (`n = m + 1`). The
Jack windowing of *The Stanley conjecture revisited* (Conjecture `conj:jackwindowing`) re-embeds
the rule of the windowed triple `T'` with the hooks of `T`; for an L-shaped triple the windowed
core is the staircase `T_n`, and the hooks of its boxes in `T` are given by the zeta characters
`φ` of `T`. So `[g_{T'}]` is `O · P_C` at `φ`: the observers `c_00`, `b_*` give `α · 1`, the
observer `b_i` (`1 ≤ i ≤ C - 2 = m - 2`) has lower hook `|V_0| + i`, read off
`φ(t_00) = M_00 = q t^{|V_0| - 1}` as `-evalJack (wt2 1 (i + 1) - φ(t_00))`, and `P_C` is
`ε [D_n]` at `φ`. -/
def coreJ (m : ℕ) (φ : Wt (m + 1) →+ (TBasis →₀ ℤ)) : RatFunc ℚ :=
  jackAlpha * (∏ i ∈ Finset.Icc 1 (m - 2), -evalJack (lin (wt2 1 ((i : ℤ) + 1) - φ (tt 0 0)))) *
    ((eps (m + 1) : RatFunc ℚ) * evalJack (linMap φ (classP (m + 1))))

/-! ## Characters (`Char`, `ex`, `conj`, `qChar`, `tanChar`: `GenCharacters.lean`) -/

/-- The linear forms of weight `w0` in an ideal (for the weights `w`). -/
def linFormsWt {σ : Type*} (J : Ideal (MvPolynomial σ ℂ)) (w : σ → TBasis →₀ ℤ)
    (w0 : TBasis →₀ ℤ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  J.restrictScalars ℂ ⊓ MvPolynomial.homogeneousSubmodule σ ℂ 1 ⊓
    MvPolynomial.weightedHomogeneousSubmodule ℂ w w0

/-- **`E_T` as formalized**: the character, for the weights `wT μ ν lam`, of the degree-1 part of
the ideal `tangentConeIdeal (unionIdeal μ ν lam)` of `TC_T` in the chart variables. These linear
forms include the linear equations of `V_T` in the chart space (`ZetaClass.lean`), so this is not
the character of the linear forms on `V_T` that vanish on `T_{I_T}𝔏`. -/
def eqChar (μ ν lam : YoungDiagram) : Char :=
  ∑ w0 ∈ Finset.univ.image (wT μ ν lam),
    (Module.finrank ℂ (linFormsWt (tangentConeIdeal (unionIdeal μ ν lam)) (wT μ ν lam) w0) : ℤ) •
      ex w0

/-- The first boxes `F` and the last boxes `L` of the components. -/
def firstBoxes : Finset (ℕ × ℕ) :=
  Finset.univ.image fun a : Fin n => ((firstRow μ lam hn a).toNat, compCol μ lam hn a)

/-- See `firstBoxes`. -/
def lastBoxes : Finset (ℕ × ℕ) :=
  Finset.univ.image fun a : Fin n => ((lastRow μ lam hn a).toNat, compCol μ lam hn a)

/-- Formula (E) of the zeta report: `u + Σ_{j=1}^{k} v^j + ch(T_μ) + uv Q_W - (1-u)(1-v) Q_W conj Q_μ
+ u (1-v) Q_W conj Q_W - u Q_F conj Q_L`, with `W = λ/μ`. -/
def formulaE (k : ℕ) : Char :=
  let u := ex (wt2 1 0)
  let v := ex (wt2 0 1)
  let QW := qChar (lam.cells \ μ.cells)
  u + ∑ j ∈ Finset.Icc 1 k, v ^ j + tanChar μ + u * v * QW
    - (1 - u) * (1 - v) * QW * conj (qChar μ.cells)
    + u * (1 - v) * QW * conj QW - u * qChar (firstBoxes μ lam hn) * conj (qChar (lastBoxes μ lam hn))

end

/-- The reversal-transposition of the characters: `row_a ↦ col_{a.rev}`, `col_b ↦ row_{b.rev}`,
`β ↦ β`; so `t_ab ↦ t_{b.rev, a.rev}`. -/
noncomputable def rhoStar (n : ℕ) : Wt n →+ Wt n :=
  (Finsupp.linearCombination ℤ fun b : GBasis n => match b with
    | .row a => Geo.col a.rev
    | .col b => Geo.row b.rev
    | .beta => bet).toAddMonoidHom

/-! ## Results of our notes with the weights

The window germ statement `WindowGermTCw` (window germ note Theorem 1.3 with the weights of the
free factor), a statement for general triples, is `WGA.WindowGermTCw` in `GenWindowGerm.lean`. -/

/-- **KTT note Lemma 2.2 at `y_T` with the weights** (proved as `schurTCw`, `KTTSchurTC.lean`):
`KTT.SchurTC` with
the character of the free factor `ℂ^{ϱ² + 2ϱn}`, the entries of `B₁₁`, `B₁₂`, `B₂₁`:
`v · (Q_W conj Q_W - Q_L conj Q_F)`. -/
def SchurTCw : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), 2 ≤ n →
    KTT.IsVerticalStrip μ lam → lam.size = μ.size + (k + 2) →
    ∀ ι : Window.Skew μ lam ≃ Fin (k + 2),
      ∃ (L : Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n) → TBasis →₀ ℤ)
        (e : (MvPolynomial (YCoord (k + 2)) ℂ ⧸ tcAt (Yideal (k + 2)) (KTT.yPtY μ lam ι)) ≃ₐ[ℂ]
          (MvPolynomial (YCoord n ⊕ Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n)) ℂ ⧸
            tangentConeIdeal (YLideal n ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n)))),
        IsLinearIso e ∧
        ∑ j, ex (L j) = ex (wt2 0 1) * (qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells))
          - qChar (lastBoxes μ lam hn) * conj (qChar (firstBoxes μ lam hn))) ∧
        IsEquivariant (fun m => KTT.hookHom μ lam ι (wY m)) (wYL (KTT.stripHom μ lam hn) L) e

/-- **No linear form in the tangent cone of `Y_n`** (union note, proof of Cor. 6.3 (ii)).
For `n ≥ 3`, every homogeneous linear form in the tangent cone ideal of `Y_n` at `0` is zero,
so `T_0 Y_n = V'_n ⊕ ℂ`. See `tcYNoLinear` in `ZetaStripVertex.lean`. The proof of the class
formula in `ZetaClass.lean` is independent of this result. -/
def TCYNoLinear : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ f ∈ tangentConeIdeal (Yideal n), f.IsHomogeneous 1 → f = 0

/-- **`[TC_0 Y_n] = [Y_n] = [𝒫]` at any characters** (union note, proof of Cor. 6.3 (iii);
proved as `tcYClass`, `ZetaTCYClass.lean`, and `projT_mdeg_TCY` is the case `φ = stairHom n`):
for `n ≥ 3`, given `YnClassEq n`, and for every map `φ` of the characters with no total-degree
part, the restriction to `𝕋` of the multidegree of the tangent cone of `Y_n` at `0`, for the
weights `φ ∘ wY`, is the restriction of `[𝒫]` at `φ`. -/
def TCYClass : Prop :=
  ∀ n : ℕ, 3 ≤ n → YnClassEq n → ∀ φ : Wt n →+ (TBasis →₀ ℤ), (∀ γ, φ γ TBasis.deg = 0) →
    projT (mdeg (refineW TBasis.deg (fun m => φ (wY m))) (tangentConeIdeal (Yideal n))) =
      projT (linMap φ (classP n))

/-! ## Statements -/

/-- **Theorem 5.1, Step 1**, as formalized: `eqChar μ (hook21 k) lam = formulaE μ lam hn k` for every
`L`-shaped triple. As formalized it is false, because `eqChar` also counts the linear equations of
`V_T` in the chart space (`ZetaClass.lean`), and no theorem uses it. -/
def EqCharFormula : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n),
    LShaped μ lam k → eqChar μ (hook21 k) lam = formulaE μ lam hn k

/-- **Theorem 5.1, Steps 2–4**: formula (E) is the sum of the weights of the hooks of `F_T · O`. -/
def ExtWeightsTable : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n),
    LShaped μ lam k → formulaE μ lam hn k = ((extWeights μ lam hn k).map ex).sum

/-- **Corollary 5.2 (1)** of the zeta report, at `ε₁ = α`, `ε₂ = -1`: for every L-shaped triple,
`[TC_T] = [V_T] · [𝒫]|_{stripHom} · ∏_{w ∈ extWeights} w` in the chart space, where `extWeights`
are the weights of the hooks of `F_T · O`. -/
def ClassStrip : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), LShaped μ lam k →
    evalJack (classTC μ (hook21 k) lam) =
      evalJack (classTS μ (hook21 k) lam) * evalJack (linMap (KTT.stripHom μ lam hn) (classP n)) *
        ((extWeights μ lam hn k).map fun w => evalJack (lin w)).prod

/-- **Corollary 5.2 (2)** of the zeta report with the hook values: for every L-shaped triple,
`(-1)^{|λ|} ε_n ∏_{w ∈ extWeights} w(α, -1) = F^J_T · O^J`, where `ε_n = (-1)^{C(n,2)}`
(`eps n`). -/
def ExtSign : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), LShaped μ lam k →
    (-1) ^ lam.size * (eps n : RatFunc ℚ) *
        ((extWeights μ lam hn k).map fun w => evalJack (lin w)).prod =
      extProdJ μ lam hn k * obsJ μ lam hn k

/-- **The core coefficient at the core**: at the staircase triple `T_n = (δ_m, (2, 1^{m-1}); δ_{m+1})`,
`n = m + 1 ≥ 3`, the core coefficient at its own zeta characters is `g_{T_n}` (there `F = 1`). This
pins down the meaning of `[g_{T'}]` in `JackWindowing`. -/
def CoreStaircase : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (m : ℕ) (hn : (KTT.stripCols (stair m) (stair (m + 1))).card = m + 1), 2 ≤ m →
      jackPair jackAlpha P (stair m) (hook21 (m - 1)) (stair (m + 1)) =
        coreJ m (zetaHom (stair m) (stair (m + 1)) hn)

/-- **Jack windowing for the family, `g_T = F_T [g_{T'}]`** (the form of *The Stanley conjecture
revisited*, Conjecture `conj:jackwindowing`, for the windowing moves of an L-shaped triple down to
its staircase core): `g_T` is the exterior factor `F^J_T` times the core coefficient at the zeta
characters of `T`. Derived from the zeta construction (the germ theorems, Theorem 5.1 of the zeta
report and the class of `Y_n`), not from the pivot congruences of `wall_factorization_2.tex`. -/
def JackWindowing : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (μ lam : YoungDiagram) (k m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1), LShaped μ lam k →
      jackPair jackAlpha P μ (hook21 k) lam = extProdJ μ lam hn k * coreJ m (zetaHom μ lam hn)

/-- **Theorem 6.1, the Jack identity**: `g_T = F^J_T · O^J · P_C` at every L-shaped triple, with
`P_C` at the zeta characters of `T`. It is `JackWindowing` with `coreJ = O^J · P_C` unfolded.
Derived from the zeta construction, not from the pivot congruences of `wall_factorization_2.tex`
(whose main theorem states the same identity with a proof through the double Pieri rule). -/
def JackLink : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), LShaped μ lam k →
      jackPair jackAlpha P μ (hook21 k) lam = extProdJ μ lam hn k * obsJ μ lam hn k * PCat μ lam hn

/-- **The lattice hooks are nonnegative at a strip**: under `stripHom` and `evalJack` every lattice
hook `hookOf m` is a polynomial in `α` with coefficients in `ℕ`. -/
def GapNonneg : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), LShaped μ lam k →
    ∀ m : Coord n, ∃ f : Polynomial ℕ,
      Polynomial.aeval jackAlpha f = evalJack (lin (KTT.stripHom μ lam hn (hookOf m)))

/-- **`P_C` at the characters `stripHom` is `P_C` at the gap counts**: the reversal-transposition
`row_a ↦ col_{a.rev}`, `col_b ↦ row_{b.rev}`, `β ↦ β` fixes `[𝒫]` (it is induced by
`(A, B) ↦ (J Aᵀ J, J Bᵀ J)` with `J` the reversal matrix). With `ZetaTranspose` it identifies
`PCat` with `P_C` at the zeta characters. -/
def ClassPReversal : Prop :=
  ∀ n : ℕ, linMap (rhoStar n) (classP n) = classP n

/-- **Stanley's Conjecture 8.3 at the L-shaped triples**: for every family `P` of Jack
`P`-functions and every L-shaped triple `(μ, (2, 1^k); λ)`, `g_T = ⟨J_μ J_ν, J_λ⟩` is the value at
`α` of a polynomial with coefficients in `ℕ`. -/
def stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (μ lam : YoungDiagram) (k : ℕ), LShaped μ lam k →
      ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = jackPair jackAlpha P μ (hook21 k) lam

/-- **Stanley's Conjecture 8.3 for `ν = (2, 1^k)`**: for every family `P` of Jack `P`-functions
and all `μ`, `λ`, `k`, `g_T = ⟨J_μ J_{(2,1^k)}, J_λ⟩` is the value at `α` of a polynomial with
coefficients in `ℕ`. -/
def stanley1989_conj_8_3_nonnegativity_for_nu_eq_2_1k : Prop :=
  ∀ P : YoungDiagram → SymFun (RatFunc ℚ), IsJackP jackAlpha P →
    ∀ (μ lam : YoungDiagram) (k : ℕ),
      ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = jackPair jackAlpha P μ (hook21 k) lam

end Zeta

end UnionCorr
