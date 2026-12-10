import StanleyConj.ZetaBasic
import StanleyConj.WindowRows

/-!
# The zeta characters under the windowing moves: `MoveRow`, `MoveCol`, `MoveBox`

This file proves the statements `MoveRow`, `MoveCol` and `MoveBox` of `ZetaDefs.lean`: how the zeta
characters of a vertical strip change when a row, a column or a box that does not meet the strip is
removed. They are Proposition 55.1 (a) of `stanley/hidden_structure_2/positivity_notes.md`
(version of 10 December 2026, ours and unpublished, §55.2), in the direction of removal.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

open KTT (wt2_add wt2_neg wt2_zsmul)

/-! ## Column lengths after removing a row or a column -/

/-- A column length is determined by the cells of the column. -/
theorem colLen_eq' {μ : YoungDiagram} {j L : ℕ} (h : ∀ i, (i, j) ∈ μ ↔ i < L) :
    μ.colLen j = L :=
  eq_of_forall_lt_iff fun i => by rw [← YoungDiagram.mem_iff_lt_colLen, h]

/-- The column lengths of `removeRow ρ r`: a column that reaches the row `r` loses one box. -/
theorem colLen_removeRow (ρ : YoungDiagram) (r c : ℕ) :
    (Window.removeRow ρ r).colLen c = if r < ρ.colLen c then ρ.colLen c - 1 else ρ.colLen c := by
  apply colLen_eq'
  intro i
  rw [YoungDiagram.mem_iff_lt_rowLen, Window.RowsAux.rowLen_removeRow]
  split_ifs <;>
    (rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; try omega)

/-- The column lengths of `removeCol ρ c`: column `x` of `ρ` for `x < c`, column `x + 1`
otherwise. -/
theorem colLen_removeCol (ρ : YoungDiagram) (c x : ℕ) :
    (removeCol ρ c).colLen x = if x < c then ρ.colLen x else ρ.colLen (x + 1) := by
  rw [removeCol, YoungDiagram.colLen_transpose, Window.RowsAux.rowLen_removeRow]
  simp only [YoungDiagram.rowLen_transpose]

/-- The increasing enumerations of two equal finite sets agree. -/
theorem orderEmb_congr {s s' : Finset ℕ} (h : s = s') {n : ℕ} (hn : s.card = n)
    (hn' : s'.card = n) (a : Fin n) : s.orderEmbOfFin hn a = s'.orderEmbOfFin hn' a := by
  subst h
  rfl

/-! ## `MoveRow` -/

/- Proof (source). `positivity_notes.md`, §55.2, ll. 6793--6794 (proof of Proposition 55.1 (a),
the move R_j):

R_j replaces τ_a, ϱ_a by τ_a + 1, ϱ_a + 1 for a < j, so M_ab is multiplied
by t^{[b<j]−[a<j]}, and [b < j] − [a < j] = [a ≥ j] − [b ≥ j].

In TeX, in the direction of removal and as the Lean proof goes. Let $\mu_r = \lambda_r$ and let
$\mu^-$, $\lambda^-$ be $\mu$, $\lambda$ without the row $r$. For every column $c$,
$r < \mu'_c \iff c < \mu_r \iff c < \lambda_r \iff r < \lambda'_c$, and
$(\rho^-)'_c = \rho'_c - [r < \rho'_c]$ for $\rho = \mu, \lambda$. So
$\mu'_c < \lambda'_c \iff (\mu^-)'_c < (\lambda^-)'_c$: the strip columns are the same, and
$f^-_a = f_a - [r < \lambda'_{c_a}] = f_a - 1 + [\ell_a < r]$,
$\ell^-_b = \ell_b - 1 + [\ell_b < r]$. Then
$f_a - \ell_b = f^-_a - \ell^-_b - ([\ell_a < r] - [\ell_b < r])$.

The Lean proof does not use that $\lambda/\mu$ is a vertical strip, and it allows a row $r$
below the last row of $\lambda$. -/
/-- `MoveRow` (Prop. 55.1 (a), `R_j` in reverse): removing a row `r` with `μ_r = λ_r` from a
vertical strip keeps the number `n` of strip columns, and
`zetaHom(t_ab)(T) = zetaHom(t_ab)(T') - ([ℓ_a < r] - [ℓ_b < r]) ε₂` for all `a, b`, where `T'` is
the pair without row `r`. -/
theorem moveRow : MoveRow := by
  intro μ lam n hn r _ hr
  have hlt : ∀ c, r < μ.colLen c ↔ r < lam.colLen c := by
    intro c
    rw [← YoungDiagram.mem_iff_lt_colLen, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hr]
  have hS : KTT.stripCols (Window.removeRow μ r) (Window.removeRow lam r) =
      KTT.stripCols μ lam := by
    ext c
    rw [mem_stripCols_iff, mem_stripCols_iff, colLen_removeRow, colLen_removeRow]
    have := hlt c
    split_ifs <;> omega
  have hc : ∀ (hn' : (KTT.stripCols (Window.removeRow μ r) (Window.removeRow lam r)).card = n)
      (a : Fin n), compCol (Window.removeRow μ r) (Window.removeRow lam r) hn' a =
        compCol μ lam hn a := fun hn' a => orderEmb_congr hS hn' hn a
  refine ⟨by rw [hS]; exact hn, fun a b => ?_⟩
  rw [zetaTt μ lam n hn a b, zetaTt _ _ n _ a b, wt2_zsmul, eq_sub_iff_add_eq, wt2_add]
  simp only [firstRow, lastRow, hc, colLen_removeRow]
  have h1 := hlt (compCol μ lam hn a)
  have h2 := hlt (compCol μ lam hn b)
  congr 1
  · ring
  · split_ifs <;> push_cast <;> omega

/-! ## `MoveCol` -/

/- Proof (source). `positivity_notes.md`, §55.2, ll. 6792--6793 (proof of Proposition 55.1 (a),
the move K_j):

K_j replaces γ_a by γ_a + 1 for a ≥ j and changes no τ, ϱ, so M_ab is multiplied
by q^{[a≥j]−[b≥j]}.

In TeX, in the direction of removal and as the Lean proof goes. Let $\mu'_c = \lambda'_c$ and let
$\mu^-$, $\lambda^-$ be $\mu$, $\lambda$ without the column $c$, so that
$(\rho^-)'_x = \rho'_x$ for $x < c$ and $(\rho^-)'_x = \rho'_{x+1}$ for $x \ge c$. Put
$g(x) := x - [x > c]$. The column $c$ does not meet the strip, $g$ is strictly increasing on the
columns $\ne c$, and $(\rho^-)'_{g(x)} = \rho'_x$ for $x \ne c$. So the strip columns of
$(\mu^-, \lambda^-)$ are the $g(c_a)$, in increasing order, with the same $f_a$, $\ell_a$, and
$c_a - c_b = g(c_a) - g(c_b) + [c < c_a] - [c < c_b]$.

The Lean proof does not use that $\lambda/\mu$ is a vertical strip. -/
/-- `MoveCol` (Prop. 55.1 (a), `K_j` in reverse): removing a column `c` with `μ'_c = λ'_c` from a
vertical strip keeps the number `n` of strip columns, and
`zetaHom(t_ab)(T) = zetaHom(t_ab)(T') + ([c < c_a] - [c < c_b]) ε₁` for all `a, b`, where `T'` is
the pair without column `c`. -/
theorem moveCol : MoveCol := by
  intro μ lam n hn c _ hc
  have hcn : c ∉ KTT.stripCols μ lam := by
    rw [mem_stripCols_iff]
    omega
  have hne : ∀ a, compCol μ lam hn a ≠ c := fun a e => hcn (e ▸ compCol_mem μ lam hn a)
  let g : ℕ → ℕ := fun x => if x < c then x else x - 1
  have hg : ∀ x, g x = if x < c then x else x - 1 := fun _ => rfl
  have hcol : ∀ (ρ : YoungDiagram) (x : ℕ), x ≠ c → (removeCol ρ c).colLen (g x) = ρ.colLen x := by
    intro ρ x hx
    rw [colLen_removeCol, hg]
    by_cases h : x < c
    · rw [if_pos h, if_pos h]
    · have h1 : ¬ x - 1 < c := by omega
      have h2 : x - 1 + 1 = x := by omega
      rw [if_neg h, if_neg h1, h2]
  have hS : KTT.stripCols (removeCol μ c) (removeCol lam c) = (KTT.stripCols μ lam).image g := by
    ext x
    rw [Finset.mem_image]
    constructor
    · intro h
      rw [mem_stripCols_iff, colLen_removeCol, colLen_removeCol] at h
      by_cases hx : x < c
      · rw [if_pos hx, if_pos hx] at h
        exact ⟨x, (mem_stripCols_iff _ _ _).2 h, by rw [hg, if_pos hx]⟩
      · rw [if_neg hx, if_neg hx] at h
        refine ⟨x + 1, (mem_stripCols_iff _ _ _).2 h, ?_⟩
        rw [hg, if_neg (by omega)]
        omega
    · rintro ⟨y, hy, rfl⟩
      have hyc : y ≠ c := fun e => hcn (e ▸ hy)
      rw [mem_stripCols_iff] at hy ⊢
      rw [hcol μ y hyc, hcol lam y hyc]
      exact hy
  have hinj : Set.InjOn g (KTT.stripCols μ lam) := by
    intro x hx y hy hxy
    have hxc : x ≠ c := fun e => hcn (e ▸ hx)
    have hyc : y ≠ c := fun e => hcn (e ▸ hy)
    rw [hg, hg] at hxy
    split_ifs at hxy <;> omega
  have hn' : (KTT.stripCols (removeCol μ c) (removeCol lam c)).card = n := by
    rw [hS, Finset.card_image_of_injOn hinj, hn]
  have hcomp : ∀ a, compCol (removeCol μ c) (removeCol lam c) hn' a = g (compCol μ lam hn a) := by
    have hu := Finset.orderEmbOfFin_unique hn' (f := fun a => g (compCol μ lam hn a))
      (fun a => by
        rw [hS]
        exact Finset.mem_image_of_mem _ (compCol_mem μ lam hn a))
      (fun a b hab => by
        have h1 := compCol_strictMono μ lam hn hab
        have h2 := hne a
        have h3 := hne b
        show g _ < g _
        rw [hg, hg]
        split_ifs <;> omega)
    intro a
    exact (congrFun hu a).symm
  refine ⟨hn', fun a b => ?_⟩
  rw [zetaTt μ lam n hn a b, zetaTt _ _ n hn' a b, wt2_zsmul, wt2_add]
  simp only [firstRow, lastRow, hcomp]
  rw [hcol μ _ (hne a), hcol lam _ (hne b)]
  have h2 := hne a
  have h3 := hne b
  congr 1
  · rw [hg, hg]
    split_ifs <;> push_cast <;> omega
  · ring

/-! ## `MoveBox` -/

/- Proof (source). `positivity_notes.md`, §55.2, ll. 6794--6796 (proof of Proposition 55.1 (a),
the move L_i):

L_i replaces ϱ_i by ϱ_i + 1 and
τ_a, ϱ_a by τ_a + 1, ϱ_a + 1 for a < i, so M_ab is multiplied by t^{[b≤i]−[a<i]}, and
[b ≤ i] − [a < i] = [a ≥ i] − [b > i].

In TeX, in the direction of removal and as the Lean proof goes. Let $k_i \ge 2$, $F := f_i$,
$\mu'' := \mu$ without the row $F$ and $\lambda'' := \lambda$ without the row $F + 1$, so that
$(\mu'')'_x = \mu'_x - [F < \mu'_x]$ and $(\lambda'')'_x = \lambda'_x - [F + 1 < \lambda'_x]$. In a
vertical strip $\lambda'_c \le \mu'_{c'}$ for $c' < c$. So for a column $x$:
if $x < c_i$ then $\lambda'_x \ge \mu'_x \ge \lambda'_{c_i} \ge F + 2$ and both lengths decrease
by $1$; if $x = c_i$ then $\mu'_x = F$ does not change and $\lambda'_x \ge F + 2$ decreases by $1$;
if $x > c_i$ then $\mu'_x \le \lambda'_x \le \mu'_{c_i} = F$ and neither changes. In each case
$\mu'_x < \lambda'_x \iff (\mu'')'_x < (\lambda'')'_x$, so the strip columns are the same,
$f''_a = f_a - [a < i]$, $\ell''_b = \ell_b - [b \le i]$, and
$f_a - \ell_b = f''_a - \ell''_b - ([i \le a] - [i < b])$.

The Lean proof is this one. -/
/-- `MoveBox` (Prop. 55.1 (a), `L_i` in reverse): for a component `i` of a vertical strip with at
least two boxes, removing row `f_i` from `μ` and row `f_i + 1` from `λ` keeps the number `n` of
strip columns, and `zetaHom(t_ab)(T) = zetaHom(t_ab)(T'') - ([i ≤ a] - [i < b]) ε₂` for all
`a, b`, where `T''` is the resulting pair. -/
theorem moveBox : MoveBox := by
  intro μ lam n hn i hs hk
  have hk' : μ.colLen (compCol μ lam hn i) + 2 ≤ lam.colLen (compCol μ lam hn i) := by
    simp only [compLen, lastRow, firstRow] at hk
    omega
  generalize hF : μ.colLen (compCol μ lam hn i) = F at hk' ⊢
  have hle : ∀ x, μ.colLen x ≤ lam.colLen x := KTT.colLen_le_of_le hs.1
  have hlo : ∀ x, x < compCol μ lam hn i → F + 2 ≤ μ.colLen x := fun x hx =>
    le_trans hk' (colLen_le_of_lt hs hx)
  have hhi : ∀ x, compCol μ lam hn i < x → lam.colLen x ≤ F := fun x hx =>
    hF ▸ colLen_le_of_lt hs hx
  have hS : KTT.stripCols (Window.removeRow μ F) (Window.removeRow lam (F + 1)) =
      KTT.stripCols μ lam := by
    ext x
    rw [mem_stripCols_iff, mem_stripCols_iff, colLen_removeRow, colLen_removeRow]
    have h0 := hle x
    rcases lt_trichotomy x (compCol μ lam hn i) with h | h | h
    · have := hlo x h
      split_ifs <;> omega
    · rw [h]
      split_ifs <;> omega
    · have := hhi x h
      split_ifs <;> omega
  have hc : ∀ (hn' : (KTT.stripCols (Window.removeRow μ F)
      (Window.removeRow lam (F + 1))).card = n) (a : Fin n),
      compCol (Window.removeRow μ F) (Window.removeRow lam (F + 1)) hn' a =
        compCol μ lam hn a := fun hn' a => orderEmb_congr hS hn' hn a
  have hpos : ∀ a : Fin n,
      (a < i → F + 2 ≤ μ.colLen (compCol μ lam hn a)) ∧
      (a = i → μ.colLen (compCol μ lam hn a) = F ∧ F + 2 ≤ lam.colLen (compCol μ lam hn a)) ∧
      (i < a → lam.colLen (compCol μ lam hn a) ≤ F) := by
    intro a
    refine ⟨fun h => hlo _ (compCol_strictMono μ lam hn h), fun h => ?_,
      fun h => hhi _ (compCol_strictMono μ lam hn h)⟩
    rw [h]
    exact ⟨hF, hk'⟩
  refine ⟨by rw [hS]; exact hn, fun a b => ?_⟩
  rw [zetaTt μ lam n hn a b, zetaTt _ _ n _ a b, wt2_zsmul, eq_sub_iff_add_eq, wt2_add]
  simp only [firstRow, lastRow, hc, colLen_removeRow]
  congr 1
  · ring
  · obtain ⟨a1, a2, a3⟩ := hpos a
    obtain ⟨b1, b2, b3⟩ := hpos b
    have ha := hle (compCol μ lam hn a)
    have hb := hle (compCol μ lam hn b)
    rcases lt_trichotomy a i with h | h | h <;> rcases lt_trichotomy b i with h' | h' | h'
    all_goals
      first
        | have a1' := a1 h
        | have a2' := a2 h
        | have a3' := a3 h
    all_goals
      first
        | have b1' := b1 h'
        | have b2' := b2 h'
        | have b3' := b3 h'
    all_goals
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff] at h h' ⊢
      split_ifs <;> push_cast <;> omega

end Zeta

end UnionCorr
