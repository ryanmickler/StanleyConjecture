import StanleyConj.GenCharacters

/-!
# The character of the tangent space of the Hilbert scheme at a monomial ideal

`tanChar_eq`: for every partition `ρ`,
`ch(T_ρ) = conj Q_ρ + uv Q_ρ - (1-u)(1-v) Q_ρ conj Q_ρ`, with
`ch(T_ρ) = Σ_{b ∈ ρ} (u^{a+1} v^{-l} + u^{-a} v^{l+1})` (`tanChar`) and
`Q_ρ = Σ_{(r, c) ∈ ρ} u^c v^r` (`qChar`). It is used in `ZetaCharBalance.lean` and
`WGAStage2.lean`.

**Sources.** Both are ours and unpublished, in `stanley/hidden_structure_2/`:
`window_germ_algebraic.tex` (version of 8 December 2026), Appendix A, Proposition A.2, the identity
(E5), and "fact 4" of `zeta_symmetry_report.md` (version of 8 December 2026), proof of Theorem 5.1,
Step 1. The formula for `ch(T_ρ)` as a sum over the boxes is Nakajima, *Lectures on Hilbert schemes
of points on surfaces*, Proposition 5.8 (see `GenCharacters.lean`).

The proof is by removing the first row (an induction on the first row `t` of the partition
`(ρ_t, ρ_{t+1}, …)`), not by adding a cell as in the appendix.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace TanChar

open Classical Table

noncomputable section

/-! ## Finite geometric sums -/

theorem tele (f : ℤ → Char) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f ((i : ℤ) + 1) - f i) = f n - f 0 := by
  have h := Finset.sum_range_sub (fun i : ℕ => f (i : ℤ)) n
  simpa using h

/-- `(1 - u) Σ_{c < n} u^c = 1 - u^n`. -/
theorem geom_u (n : ℕ) : (1 - M 1 0) * ∑ c ∈ Finset.range n, M (c : ℤ) 0 = 1 - M n 0 := by
  rw [Finset.mul_sum]
  simp only [one_sub_u_mul]
  have h := tele (fun x => M x 0) n
  rw [one_eq, ← neg_sub (M (n : ℤ) 0), ← h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => (neg_sub _ _).symm

/-- `(1 - u) Σ_{c < n} u^{-c} = u^{1-n} - u`. -/
theorem geom_uinv (n : ℕ) :
    (1 - M 1 0) * ∑ c ∈ Finset.range n, M (-(c : ℤ)) 0 = M (1 - (n : ℤ)) 0 - M 1 0 := by
  rw [Finset.mul_sum]
  simp only [one_sub_u_mul]
  have h := tele (fun x => M (1 - x) 0) n
  rw [show M (1 : ℤ) 0 = M (1 - 0) 0 from M_congr (by ring) rfl, ← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  · exact M_congr (by ring) rfl
  · exact M_congr (by ring) rfl

/-- `(1 - v) Σ_{j < m} u^a v^{j+1} = u^a v - u^a v^{m+1}`. -/
theorem geom_v (a : ℤ) (m : ℕ) :
    (1 - M 0 1) * ∑ j ∈ Finset.range m, M a ((j : ℤ) + 1) = M a 1 - M a ((m : ℤ) + 1) := by
  rw [Finset.mul_sum]
  simp only [one_sub_v_mul]
  have h := tele (fun x => M a (x + 1)) m
  rw [show M a 1 = M a (0 + 1) from M_congr rfl (by ring), ← neg_sub (M a ((m : ℤ) + 1)), ← h,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => (neg_sub _ _).symm

/-- `(1 - v) Σ_{j < m} u^a v^{-(j+1)} = u^a v^{-m} - u^a`. -/
theorem geom_vinv (a : ℤ) (m : ℕ) :
    (1 - M 0 1) * ∑ j ∈ Finset.range m, M a (-((j : ℤ) + 1)) = M a (-(m : ℤ)) - M a 0 := by
  rw [Finset.mul_sum]
  simp only [one_sub_v_mul]
  have h := tele (fun x => M a (-x)) m
  rw [show M a 0 = M a (-0) from M_congr rfl (by ring), ← h]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  exact M_congr rfl (by ring)

/-! ## Sums over the boxes by columns -/

theorem lt_rowLen_iff (ρ : YoungDiagram) (r c : ℕ) : c < ρ.rowLen r ↔ r < ρ.colLen c := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]

/-- A sum over the boxes of a partition, by columns. -/
theorem sum_cells_cols {A : Type*} [AddCommMonoid A] (ρ : YoungDiagram) {C : ℕ}
    (hC : ρ.rowLen 0 ≤ C) (g : ℕ × ℕ → A) :
    ∑ b ∈ ρ.cells, g b = ∑ c ∈ Finset.range C, ∑ r ∈ Finset.range (ρ.colLen c), g (r, c) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ρ.cells) (t := Finset.range C) (g := Prod.snd)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    have h : ρ.cells.filter (fun b => b.2 = c) =
        (Finset.range (ρ.colLen c)).image fun r => (r, c) := by
      ext ⟨r, c'⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩
        exact ⟨r, YoungDiagram.mem_iff_lt_colLen.1 h1, rfl, rfl⟩
      · rintro ⟨r', h1, rfl, rfl⟩
        exact ⟨YoungDiagram.mem_iff_lt_colLen.2 h1, rfl⟩
    rw [h, Finset.sum_image fun a _ b _ hab => (Prod.mk.inj hab).1]
  · rintro ⟨r, c⟩ hb
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at hb
    rw [Finset.mem_range]
    exact lt_of_lt_of_le hb ((ρ.rowLen_anti 0 r (Nat.zero_le r)).trans hC)

/-! ## The partition `(ρ_t, ρ_{t+1}, …)` -/

variable (ρ : YoungDiagram)

/-- `Σ_{c < ρ_t} u^c`. -/
def Rr (t : ℕ) : Char := ∑ c ∈ Finset.range (ρ.rowLen t), M (c : ℤ) 0

/-- `Σ_{c < ρ_t} u^{-c}`. -/
def cRr (t : ℕ) : Char := ∑ c ∈ Finset.range (ρ.rowLen t), M (-(c : ℤ)) 0

/-- `Q` of the partition `(ρ_t, ρ_{t+1}, …)`, by columns. -/
def Qt (t : ℕ) : Char :=
  ∑ c ∈ Finset.range (ρ.rowLen t), ∑ j ∈ Finset.range (ρ.colLen c - t), M (c : ℤ) (j : ℤ)

/-- `conj Q` of the partition `(ρ_t, ρ_{t+1}, …)`. -/
def cQt (t : ℕ) : Char :=
  ∑ c ∈ Finset.range (ρ.rowLen t), ∑ j ∈ Finset.range (ρ.colLen c - t), M (-(c : ℤ)) (-(j : ℤ))

/-- `v Q` of the partition `(ρ_{t+1}, …)`, summed over the columns `c < ρ_t`. -/
def At (t : ℕ) : Char :=
  ∑ c ∈ Finset.range (ρ.rowLen t), ∑ j ∈ Finset.range (ρ.leg (t, c)), M (c : ℤ) ((j : ℤ) + 1)

/-- `v⁻¹ conj Q` of the partition `(ρ_{t+1}, …)`, summed over the columns `c < ρ_t`. -/
def Bt (t : ℕ) : Char :=
  ∑ c ∈ Finset.range (ρ.rowLen t), ∑ j ∈ Finset.range (ρ.leg (t, c)),
    M (-(c : ℤ)) (-((j : ℤ) + 1))

/-- The tangent weights of the boxes of the row `t`. -/
def rowT (t : ℕ) : Char :=
  ∑ c ∈ Finset.range (ρ.rowLen t), (ex (uW ρ (t, c)) + ex (lW ρ (t, c)))

theorem colLen_sub (t c : ℕ) (hc : c ∈ Finset.range (ρ.rowLen t)) :
    ρ.colLen c - t = ρ.leg (t, c) + 1 := by
  have h := (lt_rowLen_iff ρ t c).1 (Finset.mem_range.1 hc)
  simp only [YoungDiagram.leg]
  omega

theorem Qt_eq (t : ℕ) : Qt ρ t = Rr ρ t + At ρ t := by
  rw [Qt, Rr, At, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [colLen_sub ρ t c hc, Finset.sum_range_succ', add_comm]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]

theorem cQt_eq (t : ℕ) : cQt ρ t = cRr ρ t + Bt ρ t := by
  rw [cQt, cRr, Bt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [colLen_sub ρ t c hc, Finset.sum_range_succ', add_comm]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero]

theorem leg_eq_zero (t c : ℕ) (hc : c ∉ Finset.range (ρ.rowLen (t + 1))) : ρ.leg (t, c) = 0 := by
  have h := (lt_rowLen_iff ρ (t + 1) c).not.1 (fun h => hc (Finset.mem_range.2 h))
  simp only [YoungDiagram.leg]
  omega

theorem At_eq (t : ℕ) : At ρ t = M 0 1 * Qt ρ (t + 1) := by
  have hsub : Finset.range (ρ.rowLen (t + 1)) ⊆ Finset.range (ρ.rowLen t) :=
    Finset.range_subset_range.2 (ρ.rowLen_anti t (t + 1) (Nat.le_succ t))
  rw [At, Qt, Finset.mul_sum, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    have hl : ρ.leg (t, c) = ρ.colLen c - (t + 1) := by
      simp only [YoungDiagram.leg]
      omega
    rw [hl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M_mul]
    exact M_congr (by ring) (by ring)
  · intro c _ hc
    rw [leg_eq_zero ρ t c hc, Finset.range_zero, Finset.sum_empty]

theorem Bt_eq (t : ℕ) : Bt ρ t = M 0 (-1) * cQt ρ (t + 1) := by
  have hsub : Finset.range (ρ.rowLen (t + 1)) ⊆ Finset.range (ρ.rowLen t) :=
    Finset.range_subset_range.2 (ρ.rowLen_anti t (t + 1) (Nat.le_succ t))
  rw [Bt, cQt, Finset.mul_sum, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    have hl : ρ.leg (t, c) = ρ.colLen c - (t + 1) := by
      simp only [YoungDiagram.leg]
      omega
    rw [hl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [M_mul]
    exact M_congr (by ring) (by ring)
  · intro c _ hc
    rw [leg_eq_zero ρ t c hc, Finset.range_zero, Finset.sum_empty]

/-- The tangent weights of the row `t` from the geometric sums. -/
theorem rowT_eq (t : ℕ) :
    rowT ρ t = M (ρ.rowLen t) 0 * ((1 - M 0 1) * Bt ρ t + cRr ρ t) +
      M (1 - (ρ.rowLen t : ℤ)) 0 * (M 0 1 * Rr ρ t - (1 - M 0 1) * At ρ t) := by
  have h1 : (1 - M 0 1) * Bt ρ t + cRr ρ t =
      ∑ c ∈ Finset.range (ρ.rowLen t), M (-(c : ℤ)) (-(ρ.leg (t, c) : ℤ)) := by
    rw [Bt, cRr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [geom_vinv, sub_add_cancel]
  have h2 : M 0 1 * Rr ρ t - (1 - M 0 1) * At ρ t =
      ∑ c ∈ Finset.range (ρ.rowLen t), M (c : ℤ) ((ρ.leg (t, c) : ℤ) + 1) := by
    rw [At, Rr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [geom_v, M_mul, show M (0 + (c : ℤ)) (1 + 0) = M c 1 from M_congr (by ring) (by ring),
      sub_sub_cancel]
  rw [h1, h2, Finset.mul_sum, Finset.mul_sum, rowT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have ha : (ρ.arm (t, c) : ℤ) = (ρ.rowLen t : ℤ) - c - 1 := by
    have h := Finset.mem_range.1 hc
    simp only [YoungDiagram.arm]
    omega
  rw [M_mul, M_mul]
  congr 1
  · show M ((ρ.arm (t, c) : ℤ) + 1) (-(ρ.leg (t, c) : ℤ)) = _
    exact M_congr (by rw [ha]; ring) (by ring)
  · show M (-(ρ.arm (t, c) : ℤ)) ((ρ.leg (t, c) : ℤ) + 1) = _
    exact M_congr (by rw [ha]; ring) (by ring)

/-! ## The induction on the first row -/

/-- The step of the induction, in a commutative ring. -/
theorem step_alg {K : Type*} [CommRing K] (u v vi U W R cR A B Q' cQ' T T' row Q cQ : K)
    (hv : v * vi = 1) (h2 : (1 - u) * R = 1 - U) (h3 : (1 - u) * cR = W - u)
    (hA : A = v * Q') (hB : B = vi * cQ') (hQ : Q = R + A) (hcQ : cQ = cR + B)
    (hrow : row = U * ((1 - v) * B + cR) + W * (v * R - (1 - v) * A)) (hT : T = row + T')
    (ih : T' = cQ' + u * v * Q' - (1 - u) * (1 - v) * Q' * cQ') :
    T = cQ + u * v * Q - (1 - u) * (1 - v) * Q * cQ := by
  subst hA hB hQ hcQ hrow hT ih
  linear_combination ((1 - u) * (1 - v) * Q' * cQ' - cQ') * hv +
    (cR + (1 - v) * vi * cQ') * h2 + ((1 - v) * v * Q' - v * R) * h3

/-- The tangent weights of the boxes of the rows `r ≥ t`. -/
def Tt (t : ℕ) : Char := ∑ r ∈ Finset.Ico t (ρ.colLen 0), rowT ρ r

theorem Tt_eq (d t : ℕ) (h : t + d = ρ.colLen 0) :
    Tt ρ t = cQt ρ t + M 1 0 * M 0 1 * Qt ρ t - (1 - M 1 0) * (1 - M 0 1) * Qt ρ t * cQt ρ t := by
  induction d generalizing t with
  | zero =>
    have h0 : ρ.rowLen t = 0 := by
      have := (lt_rowLen_iff ρ t 0).not.2 (by omega)
      omega
    have hT : Tt ρ t = 0 := by rw [Tt, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    have hQ : Qt ρ t = 0 := by rw [Qt, h0, Finset.range_zero, Finset.sum_empty]
    have hc : cQt ρ t = 0 := by rw [cQt, h0, Finset.range_zero, Finset.sum_empty]
    rw [hT, hQ, hc]
    ring
  | succ d ih =>
    have hlt : t < ρ.colLen 0 := by omega
    have hT : Tt ρ t = rowT ρ t + Tt ρ (t + 1) := by
      rw [Tt, Tt, Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hv : M 0 1 * M 0 (-1) = 1 := by
      rw [M_mul, one_eq]
      exact M_congr (by ring) (by ring)
    exact step_alg (M 1 0) (M 0 1) (M 0 (-1)) (M (ρ.rowLen t) 0) (M (1 - (ρ.rowLen t : ℤ)) 0)
      (Rr ρ t) (cRr ρ t) (At ρ t) (Bt ρ t) (Qt ρ (t + 1)) (cQt ρ (t + 1)) _ _ _ _ _ hv
      (geom_u _) (geom_uinv _) (At_eq ρ t) (Bt_eq ρ t) (Qt_eq ρ t) (cQt_eq ρ t) (rowT_eq ρ t) hT
      (ih (t + 1) (by omega))

/- Proof (source). The statement is Proposition A.2 of
`stanley/hidden_structure_2/window_germ_algebraic.tex` (ll. 957--959):

\begin{proposition}\label{prop:E5}
$T^{\rm L}_\mu=T^{\rm R}_\mu$ for every partition $\mu$.
\end{proposition}

with (ll. 935--942) $Q_\rho=\sum_{(r,c)\in B_\rho}u^cv^r$, $\kappa:=(1-u)(1-v)$,
$T^{\rm L}_\rho:=\conj(Q_\rho)+uv\,Q_\rho-\kappa\,Q_\rho\conj(Q_\rho)$,
$T^{\rm R}_\rho:=\sum_{b\in B_\rho}\big(u^{a+1}v^{-l}+u^{-a}v^{l+1}\big)$.

The Lean proof departs from the appendix, which adds one cell at a time (ll. 961--1011). Mathlib
has no induction on the cells of a Young diagram, so the Lean proof removes the first row. It is
the following.

For $t\ge 0$ let $\rho^{(t)}=(\rho_t,\rho_{t+1},\dots)$, with columns $\rho'_c-t$ for
$c<\rho_t$. Its cell $(r-t,c)$ has the arm and the leg of the cell $(r,c)$ of $\rho$. Write
$Q_t:=Q_{\rho^{(t)}}=\sum_{c<\rho_t}u^c\sum_{j<\rho'_c-t}v^j$ (`Qt`) and
$T_t:=T^{\rm R}_{\rho^{(t)}}=\sum_{r\ge t}\sum_{c<\rho_r}(u^{a+1}v^{-l}+u^{-a}v^{l+1})$ (`Tt`).
We prove $T_t=\conj(Q_t)+uvQ_t-\kappa Q_t\conj(Q_t)$ by descending induction on $t$ (`Tt_eq`);
both sides are $0$ for $t\ge\ell(\rho)$, and $t=0$ is the claim.

Let $R:=\sum_{c<\rho_t}u^c$. Separating $j=0$, and because $\rho'_c=t+1$ for
$\rho_{t+1}\le c<\rho_t$,
$$Q_t=R+vQ_{t+1},\qquad \conj(Q_t)=\conj(R)+v^{-1}\conj(Q_{t+1})$$
(`Qt_eq`, `At_eq`, `cQt_eq`, `Bt_eq`). The cell $(t,c)$ has the arm $\rho_t-c-1$ and the leg
$l_c=\rho'_c-t-1$. By finite geometric sums (`geom_v`, `geom_vinv`),
$$(1-v)\,vQ_{t+1}=\sum_{c<\rho_t}u^c(v-v^{l_c+1}),\qquad
(1-v)\,v^{-1}\conj(Q_{t+1})=\sum_{c<\rho_t}u^{-c}(v^{-l_c}-1),$$
so the tangent weights of the row $t$ are (`rowT_eq`)
$$\sum_{c<\rho_t}\big(u^{\rho_t-c}v^{-l_c}+u^{c+1-\rho_t}v^{l_c+1}\big)
=u^{\rho_t}\big((1-v)v^{-1}\conj(Q_{t+1})+\conj(R)\big)
+u^{1-\rho_t}\big(vR-(1-v)vQ_{t+1}\big).$$
With $(1-u)R=1-u^{\rho_t}$ and $(1-u)\conj(R)=u^{1-\rho_t}-u$ (`geom_u`, `geom_uinv`),
\begin{align*}
&\conj(Q_t)+uvQ_t-\kappa Q_t\conj(Q_t)-\big(\conj(Q_{t+1})+uvQ_{t+1}-\kappa Q_{t+1}\conj(Q_{t+1})\big)\\
&=\conj(R)+uvR-(1-v)(1-u^{\rho_t})\conj(R)+(1-v)v^{-1}u^{\rho_t}\conj(Q_{t+1})
-(1-v)\,v\,u^{1-\rho_t}Q_{t+1},
\end{align*}
and this minus the weights of the row $t$ is
$v(1-u^{\rho_t})\conj(R)-vR(u^{1-\rho_t}-u)=v(1-u)R\conj(R)-v(1-u)R\conj(R)=0$
(`step_alg`). -/
/-- **The character of the tangent space of the Hilbert scheme at `I_ρ`**
(`window_germ_algebraic.tex`, Proposition A.2, the identity (E5); fact 4 of
`zeta_symmetry_report.md`):
`ch(T_ρ) = conj Q_ρ + uv Q_ρ - (1-u)(1-v) Q_ρ conj Q_ρ`. -/
theorem tanChar_eq (ρ : YoungDiagram) :
    tanChar ρ = conj (qChar ρ.cells) + ex (wt2 1 0) * ex (wt2 0 1) * qChar ρ.cells -
      (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar ρ.cells * conj (qChar ρ.cells) := by
  have hT : tanChar ρ = Tt ρ 0 := by
    rw [tanChar, sum_cells_rows ρ le_rfl, Tt, ← Finset.range_eq_Ico]
    rfl
  have hQ : qChar ρ.cells = Qt ρ 0 := by
    rw [qChar_eq, sum_cells_cols ρ le_rfl, Qt]
    rfl
  have hc : conj (qChar ρ.cells) = cQt ρ 0 := by
    rw [hQ, Qt, cQt, conj_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [conj_sum]
    exact Finset.sum_congr rfl fun j _ => conj_M _ _
  rw [hc, hQ, hT]
  exact Tt_eq ρ _ 0 (zero_add _)

end

end TanChar

end UnionCorr
