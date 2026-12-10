import StanleyConj.KTTDefs

/-!
# The zeta characters and the windowing moves: definitions and statements

For a vertical strip `λ/μ` with `n` columns, the zeta characters of the papers are characters of
the torus `𝕋` of the plane on the cokernel and the kernel of `y` on `I_μ/I_λ`. This file defines
them as the homomorphism `zetaHom` from the lattice `Wt n` to the weights of `𝕋`, and states how
`zetaHom` changes when a row, a column or a box that does not meet the strip is removed (the
moves of windowing), that the gap counts of the strip determine it, and the positions of the
components. The statements are proved in `ZetaBasic.lean`, `ZetaGaps.lean` and `ZetaMoves.lean`,
and used in `ZetaLink.lean` and the files that prove it.

**Sources.**
* `stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026, refereed
  the same day, correct after repairs), §2 (the group) and §3 (the zeta characters).
* `stanley/hidden_structure_2/positivity_notes.md` (ours, §54 and §55 of 8 December 2026),
  §54.1 items 1 and 2, and §55, Proposition 55.1 (not refereed, checked exactly on all vertical
  strips with `|λ| ≤ 18`).
* `stanley/hidden_structure_2/zeta_formalization_brief.md` (ours, 8 December 2026), items A1–A6,
  and `lean/stanley/zeta_lean_proposal.md` (version 2), §0: the statements as they are
  formalized.
* `stanley/hidden_structure_2/ktt_tangent_cones_note.tex` (ours, note of 8 December 2026), formula
  (2.2) and Cor. 2.4. Its Lean counterpart is the namespace `KTT`.
* "The papers" are `stanley/hidden_structure_2/staircase.tex` (ours, unpublished, version of
  5 December 2026), Lemma 11.2 (gap counts), and `wall_factorization_2.tex` (ours, unpublished,
  version of 7 December 2026).

Conventions. The components `V_0, …, V_C` of a vertical strip `λ/μ` (one for each column that
meets the strip, `n = C + 1`) are indexed by increasing column, as in the papers (`compCol`; the
KTT files use decreasing column). Component `a` lies in column `c_a`, from the row `f_a = μ.colLen c_a`
to the row `ℓ_a = λ.colLen c_a - 1`, rows and columns from `0`; the papers' `γ_a = c_a + 1`,
`τ_a = f_a + 1`, `ϱ_a = ℓ_a + 1`. Weights are `wt2 a b = a ε₁ + b ε₂`, with `q = e^{ε₁}`, `t = e^{-ε₂}`.

The torus. `Wt n`, free on `row_a`, `col_b` (`a, b < n`) and `β`, with `t_ab = row_a + col_b`
(`Geo.tt`), is the lattice of characters of the diagonal
torus `(ℂ^×)ⁿ × (ℂ^×)ⁿ × ℂ^×` of `GL_n × GL_n × ℂ^×`. Its image is a maximal torus of the group
`𝒢_n = ((GL_n × GL_n × ℂ^×)/ℂ^×) ⋊ ℤ_2` of `positivity_notes.md` §54.1, item 1, which acts on `𝕍'`
and on `Y_n` with the weights `Geo.wP` and `wY` (`UnionCorr.Zeta.Group.actP_diagonal` and
`UnionCorr.Zeta.Group.actY_diagonal`, in `ZetaGroup.lean`). The characters of this maximal torus
are the elements of `Wt n` that are trivial on the scalars `(u, u⁻¹, 1)`, which act trivially
(`UnionCorr.Zeta.Group.actP_scalar`). They form the sublattice spanned by the `t_ab` and `β`. The
zeta characters are characters of the torus `𝕋` of the papers. By §54.1, item 2, `𝕋` maps into the
maximal torus of `𝒢_n`, and the pull-backs of the characters `t_ab` to `𝕋` are the papers' `M_ab`,
which are the values of `zetaHom` on the `t_ab`. The map from `𝕋` to the maximal torus is not
constructed in Lean, and that `Wt n` is the whole character group of the diagonal torus is not
stated in Lean.

* `zetaHom`: `t_ab ↦ M_ab = q^{γ_a - γ_b + 1} t^{ϱ_b - τ_a}`, `β ↦ ε₁ + ε₂`.
* Statements (all integers only, all proved in `ZetaBasic.lean` and `ZetaMoves.lean`): `ZetaTt`,
  `ZetaTranspose` (the one transposition
  against formula (2.2) of the KTT note, `KTT.stripHom`), `ZetaHp`, `StripPositions`, `GapCounts`,
  `MoveRow`, `MoveCol`, `MoveBox` (Proposition 55.1 (a), in the direction of removal), `ZetaBasis`
  (55.1 (c)), `ZetaFormula` (55.1 (b)), `ZetaInjective` (55.1 (d), first half).
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

noncomputable section

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The column `c_a` of the `a`-th component, in increasing order. -/
def compCol (a : Fin n) : ℕ := (KTT.stripCols μ lam).orderEmbOfFin hn a

/-- The first row `f_a` of the `a`-th component. -/
def firstRow (a : Fin n) : ℤ := μ.colLen (compCol μ lam hn a)

/-- The last row `ℓ_a` of the `a`-th component. -/
def lastRow (a : Fin n) : ℤ := (lam.colLen (compCol μ lam hn a) : ℤ) - 1

/-- The number of boxes `k_a = |V_a|` of the `a`-th component. -/
def compLen (a : Fin n) : ℤ := lastRow μ lam hn a - firstRow μ lam hn a + 1

/-- **The zeta characters**: `row_a ↦ (c_a + 1) ε₁ + f_a ε₂`, `col_b ↦ -c_b ε₁ - ℓ_b ε₂`,
`β ↦ ε₁ + ε₂`, so that `t_ab ↦ (c_a - c_b + 1) ε₁ + (f_a - ℓ_b) ε₂`, the papers' `M_ab`. The
images of `row_a` and `col_b` are `q χ(f_a)` and `1/χ(ℓ_b)`, where `χ(r) = q^{c} t^{-r}` is the
character `e^{c ε₁ + r ε₂}` of the box in row `r` of the column `c` of the component. The papers'
`ζ^r_a = (q/t) χ(f_a)` and `ζ^c_b = t/χ(ℓ_b)` differ from them by the common factor `t^{±1}`,
which changes no `M_ab`. Here
`row_a`, `col_b` and `β` are characters of the diagonal torus of `GL_n × GL_n × ℂ^×`, the `t_ab` and
`β` are characters of its image, the maximal torus of the group `𝒢_n` (module docstring,
`UnionCorr.Zeta.Group.actP_diagonal`), and their images under `zetaHom` are characters of `𝕋`. -/
def zetaHom : Wt n →+ (TBasis →₀ ℤ) :=
  KTT.gHom (fun a => wt2 ((compCol μ lam hn a : ℤ) + 1) (firstRow μ lam hn a))
    (fun b => wt2 (-(compCol μ lam hn b : ℤ)) (-lastRow μ lam hn b)) (wt2 1 1)

/-- The gap counts between the components `j` and `j + 1` (`j : Fin m`, `n = m + 1`, the papers'
index `j + 1`): the columns strictly between `c_j` and `c_{j+1}`, and the rows strictly between
`ℓ_{j+1}` and `f_j`. -/
def mcol {m : ℕ} (hn : (KTT.stripCols μ lam).card = m + 1) (j : Fin m) : ℤ :=
  (compCol μ lam hn j.succ : ℤ) - compCol μ lam hn j.castSucc - 1

/-- The row gap count between the components `j` and `j + 1` (`j : Fin m`, `n = m + 1`): the
number `f_j - ℓ_{j+1} - 1` of rows strictly between `ℓ_{j+1}` and `f_j`. -/
def mrow {m : ℕ} (hn : (KTT.stripCols μ lam).card = m + 1) (j : Fin m) : ℤ :=
  firstRow μ lam hn j.castSucc - lastRow μ lam hn j.succ - 1

end

/-- Removing a column: `(removeRow ρᵀ c)ᵀ`. -/
noncomputable def removeCol (ρ : YoungDiagram) (c : ℕ) : YoungDiagram :=
  (Window.removeRow ρ.transpose c).transpose

/-- A homomorphism `Wt n → ℤ` (a cocharacter) with given values on `row_i`, `col_j` and `0` on `β`. -/
noncomputable def coHom {n : ℕ} (rw cw : Fin n → ℤ) : Wt n →+ ℤ :=
  (Finsupp.linearCombination ℤ fun b : GBasis n => match b with
    | .row i => rw i
    | .col j => cw j
    | .beta => (0 : ℤ)).toAddMonoidHom

/-- The cocharacter `κ_{j+1}` of a column or row move (`j : Fin m`, `n = m + 1`):
`t_ab ↦ [a ≥ j+1] - [b ≥ j+1]`. -/
noncomputable def kappaCo {m : ℕ} (j : Fin m) : Wt (m + 1) →+ ℤ :=
  coHom (fun a => if j.succ ≤ a then 1 else 0) (fun b => -(if j.succ ≤ b then 1 else 0))

/-- The cocharacter `λ_i` of a box move: `t_ab ↦ [a ≥ i] - [b > i]`. -/
noncomputable def lamCo {n : ℕ} (i : Fin n) : Wt n →+ ℤ :=
  coHom (fun a => if i ≤ a then 1 else 0) (fun b => -(if i < b then 1 else 0))

/-! ## Statements -/

/-- For all `a, b`, `zetaHom(t_ab) = (c_a - c_b + 1) ε₁ + (f_a - ℓ_b) ε₂`, the papers' `M_ab`. -/
def ZetaTt : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) (a b : Fin n),
    zetaHom μ lam hn (tt a b) =
      wt2 ((compCol μ lam hn a : ℤ) - compCol μ lam hn b + 1)
        (firstRow μ lam hn a - lastRow μ lam hn b)

/-- **The one transposition**: in the papers' indices, `M_ab` is `t_{b' a'}(T)` of formula (2.2)
of `ktt_tangent_cones_note.tex` (`KTT.stripHom`), with `a' = a.rev`, `b' = b.rev` the indices of
`KTT.stripCol` (decreasing column). -/
def ZetaTranspose : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) (a b : Fin n),
    zetaHom μ lam hn (tt a b) = KTT.stripHom μ lam hn (tt b.rev a.rev)

/-- For a vertical strip of `s = |λ| - |μ|` boxes, `zetaHom(h_p) = ε₁ + (1 - s) ε₂`, that is
`e^{h_p} = q t^{s-1}`, where `h_p = Σ_i t_ii - (n - 1) β` (`hookLp n`) is the lower hook of the
pivot. -/
def ZetaHp : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n),
    KTT.IsVerticalStrip μ lam →
    zetaHom μ lam hn (hookLp n) = wt2 1 (1 - ((lam.size - μ.size : ℕ) : ℤ))

/-- **Positions** (`zeta_formalization_brief.md` item A1, first half): for a vertical strip with
`n = m + 1` components, `f_a ≤ ℓ_a` and `ℓ_{j+1} < f_j`, every row strictly between `ℓ_{j+1}` and
`f_j` has `μ_r = λ_r`, and every column that does not meet the strip has `μ'_c = λ'_c`. -/
def StripPositions : Prop :=
  ∀ (μ lam : YoungDiagram) (m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1),
    KTT.IsVerticalStrip μ lam →
    (∀ a : Fin (m + 1), firstRow μ lam hn a ≤ lastRow μ lam hn a) ∧
    (∀ j : Fin m, lastRow μ lam hn j.succ < firstRow μ lam hn j.castSucc) ∧
    (∀ (j : Fin m) (r : ℕ), lastRow μ lam hn j.succ < r → (r : ℤ) < firstRow μ lam hn j.castSucc →
      μ.rowLen r = lam.rowLen r) ∧
    (∀ c, c ∉ KTT.stripCols μ lam → μ.colLen c = lam.colLen c)

/-- The column gap counts are nonnegative. With `StripPositions` (`compLen ≥ 1`, `mrow ≥ 0` for a
vertical strip), all gap counts are natural numbers. -/
def McolNonneg : Prop :=
  ∀ (μ lam : YoungDiagram) (m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1) (j : Fin m),
    0 ≤ mcol μ lam hn j

/-- **Gap counts** (`staircase.tex`, Lemma 11.2; `zeta_formalization_brief.md` item A3):
`M_aa = q t^{k_a - 1}` and
`1/M_{j, j+1} = q^{mcol} t^{mrow + 1}`. -/
def GapCounts : Prop :=
  ∀ (μ lam : YoungDiagram) (m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1),
    (∀ a : Fin (m + 1), zetaHom μ lam hn (tt a a) = wt2 1 (-(compLen μ lam hn a - 1))) ∧
    (∀ j : Fin m, -zetaHom μ lam hn (tt j.castSucc j.succ) =
      wt2 (mcol μ lam hn j) (-(mrow μ lam hn j + 1)))

/-- **Removing a row** that does not meet the strip (Prop. 55.1 (a), `R_j` in reverse): the strip
columns do not change, and `M_ab(T) = M_ab(T') · t^{[a ≥ j] - [b ≥ j]}`, where the components
`a ≥ j` are those above the row, `ℓ_a < r`. -/
def MoveRow : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) (r : ℕ),
    KTT.IsVerticalStrip μ lam → μ.rowLen r = lam.rowLen r →
    ∃ hn' : (KTT.stripCols (Window.removeRow μ r) (Window.removeRow lam r)).card = n,
      ∀ a b : Fin n,
        zetaHom μ lam hn (tt a b) =
          zetaHom (Window.removeRow μ r) (Window.removeRow lam r) hn' (tt a b) -
            ((if lastRow μ lam hn a < r then 1 else 0) - (if lastRow μ lam hn b < r then 1 else 0) : ℤ)
              • wt2 0 1

/-- **Removing a column** that does not meet the strip (Prop. 55.1 (a), `K_j` in reverse):
`M_ab(T) = M_ab(T') · q^{[a ≥ j] - [b ≥ j]}`, where the components `a ≥ j` are those to the right
of the column, `c < c_a`. -/
def MoveCol : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) (c : ℕ),
    KTT.IsVerticalStrip μ lam → μ.colLen c = lam.colLen c →
    ∃ hn' : (KTT.stripCols (removeCol μ c) (removeCol lam c)).card = n,
      ∀ a b : Fin n,
        zetaHom μ lam hn (tt a b) =
          zetaHom (removeCol μ c) (removeCol lam c) hn' (tt a b) +
            ((if c < compCol μ lam hn a then 1 else 0) - (if c < compCol μ lam hn b then 1 else 0) : ℤ)
              • wt2 1 0

/-- **Removing a box of a component** (Prop. 55.1 (a), `L_i` in reverse): for a component `i` with
at least two boxes, the triple `T''` of Cor. 2.4 of `ktt_tangent_cones_note.tex` (rows `f_i` of
`μ` and `f_i + 1` of `λ`
removed) has the same strip columns, and `M_ab(T) = M_ab(T'') · t^{[a ≥ i] - [b > i]}`. -/
def MoveBox : Prop :=
  ∀ (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) (i : Fin n),
    KTT.IsVerticalStrip μ lam → 2 ≤ compLen μ lam hn i →
    ∃ hn' : (KTT.stripCols (Window.removeRow μ (μ.colLen (compCol μ lam hn i)))
        (Window.removeRow lam (μ.colLen (compCol μ lam hn i) + 1))).card = n,
      ∀ a b : Fin n,
        zetaHom μ lam hn (tt a b) =
          zetaHom (Window.removeRow μ (μ.colLen (compCol μ lam hn i)))
              (Window.removeRow lam (μ.colLen (compCol μ lam hn i) + 1)) hn' (tt a b) -
            ((if i ≤ a then 1 else 0) - (if i < b then 1 else 0) : ℤ) • wt2 0 1

/-- **The basis of cocharacters** (Prop. 55.1 (c)): the `λ_i` and `κ_{j+1}` pair with the
characters `t_ii` and `-t_{j, j+1}` by the identity matrix, vanish on `β`, and every `t_ab` is an
integer combination of the `t_ii` and `t_{j, j+1}`. Restricted to the span of the `t_ab`, the
`2n - 1` cocharacters form the basis dual to the `t_ii` and the `-t_{j, j+1}`. On all of `Wt n`,
of rank `2n + 1`, they and the homomorphism `row_a ↦ 1`, `col_b ↦ -1`, `β ↦ 0` (which vanishes
on every `t_ab`) form a basis of the homomorphisms that vanish on `β`. -/
def ZetaBasis : Prop :=
  ∀ m : ℕ,
    (∀ i i' : Fin (m + 1), lamCo i (tt i' i') = if i = i' then 1 else 0) ∧
    (∀ (i : Fin (m + 1)) (j : Fin m), lamCo i (-tt j.castSucc j.succ) = 0) ∧
    (∀ (j : Fin m) (i : Fin (m + 1)), kappaCo j (tt i i) = 0) ∧
    (∀ j j' : Fin m, kappaCo j (-tt j'.castSucc j'.succ) = if j = j' then 1 else 0) ∧
    (∀ i : Fin (m + 1), lamCo i bet = 0) ∧ (∀ j : Fin m, kappaCo j bet = 0) ∧
    (∀ a b : Fin (m + 1), tt a b ∈ AddSubgroup.closure
      (Set.range (fun i : Fin (m + 1) => tt i i) ∪ Set.range (fun j : Fin m => tt j.castSucc j.succ)))

/-- **The formula** (Prop. 55.1 (b)): for a vertical strip with `n = m + 1` components and all
`a, b`, `zetaHom(t_ab) = (a - b + 1) ε₁ + (b - a) ε₂ + Σ_i λ_i(t_ab) (1 - k_i) ε₂
+ Σ_j κ_{j+1}(t_ab) (mcol_j ε₁ - mrow_j ε₂)`. Multiplicatively,
`M_ab(T) = q^{a-b+1} t^{a-b} · ∏_i (t^{k_i - 1})^{λ_i(t_ab)}
· ∏_j (q^{mcol_j} t^{mrow_j})^{κ_{j+1}(t_ab)}`: the staircase array times the factors of the
moves, with the gap counts as exponents. -/
def ZetaFormula : Prop :=
  ∀ (μ lam : YoungDiagram) (m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1),
    KTT.IsVerticalStrip μ lam → ∀ a b : Fin (m + 1),
      zetaHom μ lam hn (tt a b) =
        wt2 ((a : ℤ) - b + 1) ((b : ℤ) - a) +
          ∑ i : Fin (m + 1), lamCo i (tt a b) • wt2 0 (-(compLen μ lam hn i - 1)) +
          ∑ j : Fin m, kappaCo j (tt a b) • wt2 (mcol μ lam hn j) (-mrow μ lam hn j)

/-- **Injectivity** (Prop. 55.1 (d), first half): two vertical strips with the same number of
columns have the same zeta characters exactly when they have the same gap counts. -/
def ZetaInjective : Prop :=
  ∀ (μ lam μ' lam' : YoungDiagram) (m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1)
    (hn' : (KTT.stripCols μ' lam').card = m + 1),
    KTT.IsVerticalStrip μ lam → KTT.IsVerticalStrip μ' lam' →
    ((∀ a b : Fin (m + 1), zetaHom μ lam hn (tt a b) = zetaHom μ' lam' hn' (tt a b)) ↔
      (∀ i, compLen μ lam hn i = compLen μ' lam' hn' i) ∧
        (∀ j, mcol μ lam hn j = mcol μ' lam' hn' j) ∧ (∀ j, mrow μ lam hn j = mrow μ' lam' hn' j))

end Zeta

end UnionCorr
