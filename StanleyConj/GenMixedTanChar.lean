import StanleyConj.GenTanChar

/-!
# The mixed character of two partitions

For two partitions `ν`, `λ` write `Q_ρ = Σ_{(r, c) ∈ ρ} u^c v^r` (`qChar`). `mixedChar_eq` is the
identity

`Σ_{(r, c) ∈ λ} u^{c + 1 - ν_r} v^{λ'_c - r} + Σ_{(r, c) ∈ ν} u^{λ_r - c} v^{r + 1 - ν'_c}
  = conj Q_ν + uv Q_λ - (1-u)(1-v) Q_λ conj Q_ν`.

For a box of `ν ⊆ λ` the two exponents are `(-a_ν, l_λ + 1)` and `(a_λ + 1, -l_ν)`: the arm of one
partition with the leg of the other. For `ν = λ` the identity is `tanChar_eq`. It is used for
the weights normal to the chart of a hook triple (`HookRibbonNormal.lean`), where the weights
of the boxes of `ν` in a row or a column without a box of `λ/ν` are of this form.

**Proof.** The induction of `GenTanChar.lean` on the first row applies without change: its
algebraic step `step_alg` does not relate the row sums `Σ_{c < λ_t} u^c` and
`Σ_{c < ν_t} u^{-c}`, so one can be taken for `λ` and the other for `ν`. No source is used. The
identity is the character of the `Ext` groups of two monomial ideals, and we do not use that
interpretation.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace TanChar

open Classical Table

noncomputable section

/-- The weight `(c + 1 - ν_r) ε₁ + (λ'_c - r) ε₂` at a box `(r, c)`. For a box of `ν ⊆ λ` with
arm `a_ν` in `ν` and leg `l_λ` in `λ` it is `-a_ν ε₁ + (l_λ + 1) ε₂`. -/
def mixL (ν lam : YoungDiagram) (c : ℕ × ℕ) : TBasis →₀ ℤ :=
  wt2 ((c.2 : ℤ) + 1 - ν.rowLen c.1) ((lam.colLen c.2 : ℤ) - c.1)

/-- The weight `(λ_r - c) ε₁ + (r + 1 - ν'_c) ε₂` at a box `(r, c)`. For a box of `ν ⊆ λ` with
arm `a_λ` in `λ` and leg `l_ν` in `ν` it is `(a_λ + 1) ε₁ - l_ν ε₂`. -/
def mixU (ν lam : YoungDiagram) (c : ℕ × ℕ) : TBasis →₀ ℤ :=
  wt2 ((lam.rowLen c.1 : ℤ) - c.2) ((c.1 : ℤ) + 1 - ν.colLen c.2)

/-- `Σ_{c < ρ_t} u^{-c} v^{-l_c}` for the legs `l_c` of the boxes of the row `t`, from the
geometric sums of `GenTanChar`. -/
theorem sum_leg_neg (ρ : YoungDiagram) (t : ℕ) :
    (1 - M 0 1) * Bt ρ t + cRr ρ t =
      ∑ c ∈ Finset.range (ρ.rowLen t), M (-(c : ℤ)) (-(ρ.leg (t, c) : ℤ)) := by
  rw [Bt, cRr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [geom_vinv, sub_add_cancel]

/-- `Σ_{c < ρ_t} u^c v^{l_c + 1}` for the legs `l_c` of the boxes of the row `t`, from the
geometric sums of `GenTanChar`. -/
theorem sum_leg_pos (ρ : YoungDiagram) (t : ℕ) :
    M 0 1 * Rr ρ t - (1 - M 0 1) * At ρ t =
      ∑ c ∈ Finset.range (ρ.rowLen t), M (c : ℤ) ((ρ.leg (t, c) : ℤ) + 1) := by
  rw [At, Rr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [geom_v, M_mul, show M (0 + (c : ℤ)) (1 + 0) = M c 1 from M_congr (by ring) (by ring),
    sub_sub_cancel]

variable (ν lam : YoungDiagram)

/-- The mixed weights of the boxes of the row `t`: `mixL` on the boxes of `λ` and `mixU` on the
boxes of `ν`. -/
def mrow (t : ℕ) : Char :=
  ∑ c ∈ Finset.range (lam.rowLen t), ex (mixL ν lam (t, c)) +
    ∑ c ∈ Finset.range (ν.rowLen t), ex (mixU ν lam (t, c))

/-- The mixed weights of the row `t` from the geometric sums: the row sums of `λ` enter with the
legs in `λ`, and those of `ν` with the legs in `ν`. -/
theorem mrow_eq (t : ℕ) :
    mrow ν lam t = M (lam.rowLen t) 0 * ((1 - M 0 1) * Bt ν t + cRr ν t) +
      M (1 - (ν.rowLen t : ℤ)) 0 * (M 0 1 * Rr lam t - (1 - M 0 1) * At lam t) := by
  rw [sum_leg_neg, sum_leg_pos, Finset.mul_sum, Finset.mul_sum, mrow]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun c hc => ?_
    have h1 := colLen_sub ν t c hc
    have h2 := (lt_rowLen_iff ν t c).1 (Finset.mem_range.1 hc)
    rw [M_mul, mixU]
    exact M_congr (by ring) (by dsimp only; omega)
  · refine Finset.sum_congr rfl fun c hc => ?_
    have h1 := colLen_sub lam t c hc
    have h2 := (lt_rowLen_iff lam t c).1 (Finset.mem_range.1 hc)
    rw [M_mul, mixL]
    exact M_congr (by ring) (by dsimp only; omega)

/-- The mixed weights of the boxes of the rows `r` with `t ≤ r < N`. -/
def mT (N t : ℕ) : Char := ∑ r ∈ Finset.Ico t N, mrow ν lam r

/-- The mixed identity for the partitions `(λ_t, λ_{t+1}, …)` and `(ν_t, ν_{t+1}, …)`, by
descending induction on `t` with the step `step_alg` of `GenTanChar`. -/
theorem mT_eq (N : ℕ) (hl : lam.colLen 0 ≤ N) (hn : ν.colLen 0 ≤ N) (d t : ℕ) (h : t + d = N) :
    mT ν lam N t = cQt ν t + M 1 0 * M 0 1 * Qt lam t -
      (1 - M 1 0) * (1 - M 0 1) * Qt lam t * cQt ν t := by
  induction d generalizing t with
  | zero =>
    have h0 : lam.rowLen t = 0 := by
      have := (lt_rowLen_iff lam t 0).not.2 (by omega)
      omega
    have h0' : ν.rowLen t = 0 := by
      have := (lt_rowLen_iff ν t 0).not.2 (by omega)
      omega
    have hT : mT ν lam N t = 0 := by rw [mT, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have hQ : Qt lam t = 0 := by rw [Qt, h0, Finset.range_zero, Finset.sum_empty]
    have hc : cQt ν t = 0 := by rw [cQt, h0', Finset.range_zero, Finset.sum_empty]
    rw [hT, hQ, hc]
    ring
  | succ d ih =>
    have hlt : t < N := by omega
    have hT : mT ν lam N t = mrow ν lam t + mT ν lam N (t + 1) := by
      rw [mT, mT, Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hv : M 0 1 * M 0 (-1) = 1 := by
      rw [M_mul, one_eq]
      exact M_congr (by ring) (by ring)
    exact step_alg (M 1 0) (M 0 1) (M 0 (-1)) (M (lam.rowLen t) 0) (M (1 - (ν.rowLen t : ℤ)) 0)
      (Rr lam t) (cRr ν t) (At lam t) (Bt ν t) (Qt lam (t + 1)) (cQt ν (t + 1)) _ _ _ _ _ hv
      (geom_u _) (geom_uinv _) (At_eq lam t) (Bt_eq ν t) (Qt_eq lam t) (cQt_eq ν t)
      (mrow_eq ν lam t) hT (ih (t + 1) (by omega))

/-- **The mixed character of two partitions.** For all partitions `ν`, `λ`,
`Σ_{b ∈ λ} e^{mixL b} + Σ_{b ∈ ν} e^{mixU b} = conj Q_ν + uv Q_λ - (1-u)(1-v) Q_λ conj Q_ν`,
where `mixL (r, c) = (c + 1 - ν_r) ε₁ + (λ'_c - r) ε₂` and
`mixU (r, c) = (λ_r - c) ε₁ + (r + 1 - ν'_c) ε₂`. For `ν = λ` this is `tanChar_eq`. No containment
of `ν` in `λ` is assumed. -/
theorem mixedChar_eq :
    ∑ c ∈ lam.cells, ex (mixL ν lam c) + ∑ c ∈ ν.cells, ex (mixU ν lam c) =
      conj (qChar ν.cells) + ex (wt2 1 0) * ex (wt2 0 1) * qChar lam.cells -
        (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar lam.cells * conj (qChar ν.cells) := by
  have hl : lam.colLen 0 ≤ max (lam.colLen 0) (ν.colLen 0) := le_max_left _ _
  have hn : ν.colLen 0 ≤ max (lam.colLen 0) (ν.colLen 0) := le_max_right _ _
  have hT : ∑ c ∈ lam.cells, ex (mixL ν lam c) + ∑ c ∈ ν.cells, ex (mixU ν lam c) =
      mT ν lam (max (lam.colLen 0) (ν.colLen 0)) 0 := by
    rw [sum_cells_rows lam hl, sum_cells_rows ν hn, mT, ← Finset.range_eq_Ico,
      ← Finset.sum_add_distrib]
    rfl
  have hQ (ρ : YoungDiagram) : qChar ρ.cells = Qt ρ 0 := by
    rw [qChar_eq, sum_cells_cols ρ le_rfl, Qt]
    rfl
  have hc : conj (qChar ν.cells) = cQt ν 0 := by
    rw [hQ ν, Qt, cQt, conj_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conj_sum]
    exact Finset.sum_congr rfl fun j _ => conj_M _ _
  rw [hc, hQ lam, hT]
  exact mT_eq ν lam _ hl hn _ 0 (zero_add _)

end

end TanChar

end UnionCorr
