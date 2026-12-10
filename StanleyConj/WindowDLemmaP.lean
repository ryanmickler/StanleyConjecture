import StanleyConj.WindowDDefs

/-!
# Lemma P of §65.6, and the transposition symmetry of `E` and `F`

Lemma P: `P_μ(z) = (-z) ∏_{b ∈ μ} κ(d(b) - z)`, in multiset form
`gens(μ) + Σ_{b ∈ μ} {d(b), d(b) + β} = rels(μ) + {0} + Σ_{b ∈ μ} {d(b) + ε₁, d(b) + ε₂}`.
Here `κ(t) = (t + ε₁)(t + ε₂)/(t (t + β))` with `β = ε₁ + ε₂` and `d(b)` is the degree of a box
(`WindowDBasic.lean`), and `gens μ`, `rels μ`, `P μ` are in `WindowDDefs.lean`. The file also
proves that the divisors of `E` and `F` of the conjugate pair `(μ', λ')` are those of `E` and
`F` with `ε₁ ↔ ε₂`.

The proof here is not the induction over the boxes of `positivity_notes.md`: both sides are
brought to the form `Σ_{i ≤ ℓ} [μ_i ε₁ + i ε₂] - Σ_{i < ℓ} [μ_i ε₁ + (i + 1) ε₂]`
(`ℓ = ℓ(μ)`), the generators and relations of a resolution of `I_μ` that need not be minimal.

**Sources.** `stanley/hidden_structure_2/positivity_notes.md` (ours, §65 of 8 December 2026),
§65.6, Lemma P.
-/

namespace UnionCorr.Windowing

open Finset YoungDiagram

/-- The divisor of `P_μ` in terms of all the rows `i ≤ ℓ(μ)`. -/
lemma toDiv_P_rows (μ : YoungDiagram) :
    (P μ).toDiv = ∑ i ∈ range (μ.colLen 0 + 1), dirac ((μ.rowLen i : ℤ), (i : ℤ)) -
      ∑ i ∈ range (μ.colLen 0), dirac ((μ.rowLen i : ℤ), ((i + 1 : ℕ) : ℤ)) := by
  set g : ℕ → Div := fun r => dirac ((μ.rowLen r : ℤ), (r : ℤ)) -
    (if 0 < r then dirac ((μ.rowLen (r - 1) : ℤ), (r : ℤ)) else 0) with hg
  have h1 : (P μ).toDiv = ∑ r ∈ genRows μ, g r := by
    simp only [Ratio.toDiv, P, gens, rels, cnt_map_finset, hg, sum_sub_distrib, sum_filter]
  rw [h1, genRows, sum_filter_of_ne]
  · simp only [hg, sum_sub_distrib]
    congr 1
    rw [sum_range_succ']
    simp
  · intro r _ hne
    by_contra hc
    push_neg at hc
    apply hne
    have hr : 0 < r := Nat.pos_of_ne_zero hc.1
    have : μ.rowLen r = μ.rowLen (r - 1) :=
      le_antisymm (μ.rowLen_anti _ _ (Nat.sub_le r 1)) hc.2
    simp [hg, hr, this]

/-- The divisor of `(-z) ∏_{b ∈ μ} κ(d(b) - z)` in terms of all the rows `i ≤ ℓ(μ)`. -/
lemma sum_kd_cells (μ : YoungDiagram) :
    dirac 0 + ∑ b ∈ μ.cells, kd (deg b) =
      ∑ i ∈ range (μ.colLen 0 + 1), dirac ((μ.rowLen i : ℤ), (i : ℤ)) -
        ∑ i ∈ range (μ.colLen 0), dirac ((μ.rowLen i : ℤ), ((i + 1 : ℕ) : ℤ)) := by
  rw [sum_cells μ _ le_rfl]
  have hrow : ∀ i ∈ range (μ.colLen 0), ∑ j ∈ range (μ.rowLen i), kd (deg (i, j)) =
      (dirac ((μ.rowLen i : ℤ), (i : ℤ)) - dirac ((μ.rowLen i : ℤ), ((i + 1 : ℕ) : ℤ))) +
        (dirac ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) - dirac ((0 : ℤ), (i : ℤ))) := by
    intro i _
    have := sum_kd_range (i : ℤ) (μ.rowLen i)
    simp only [deg]
    rw [this]; push_cast; abel
  have htel := Finset.sum_range_sub (fun i : ℕ => dirac ((0 : ℤ), (i : ℤ))) (μ.colLen 0)
  rw [sum_congr rfl hrow, sum_add_distrib, htel, sum_range_succ, rowLen_eq_zero le_rfl]
  simp only [Nat.cast_zero]
  have h0 : (0 : LinForm) = ((0 : ℤ), (0 : ℤ)) := rfl
  rw [h0, sum_sub_distrib]
  abel

/-- **Lemma P** (`positivity_notes.md`, §65.6) in divisor form: the divisor of `P_μ` is that of
`(-z) ∏_{b ∈ μ} κ(d(b) - z)`. -/
theorem toDiv_P (μ : YoungDiagram) : (P μ).toDiv = dirac 0 + ∑ b ∈ μ.cells, kd (deg b) := by
  rw [toDiv_P_rows, sum_kd_cells]

/- Proof (source). Lemma P of `positivity_notes.md` §65.6:
$P_\mu(z) = (-z)\prod_{b\in\mu}\kappa(d(b)-z)$, that is, as multisets of points,
$\mathrm{gens}(\mu) + \sum_{b\in\mu}\{d(b), d(b)+\beta\}
 = \mathrm{rels}(\mu) + \{0\} + \sum_{b\in\mu}\{d(b)+\varepsilon_1, d(b)+\varepsilon_2\}$.

Let $\ell = \ell(\mu)$ and write $[v]$ for the divisor of the linear form $v$. Both sides,
as divisors, equal
$D := \sum_{i=0}^{\ell} [\mu_i\varepsilon_1 + i\varepsilon_2]
     - \sum_{i=0}^{\ell-1} [\mu_i\varepsilon_1 + (i+1)\varepsilon_2]$.
For the generators and relations: a row $r$ with $0 < r \le \ell$ that is not a generator row
has $\mu_r = \mu_{r-1}$, and its two terms $[\mu_r\varepsilon_1 + r\varepsilon_2]$ and
$[\mu_{r-1}\varepsilon_1 + r\varepsilon_2]$ cancel; the generator rows give
$\mathrm{gens}(\mu)$ and, for $r > 0$, $\mathrm{rels}(\mu)$. For the right side: the boxes of
row $i$ give $\sum_{j<\mu_i}\kappa(j\varepsilon_1 + i\varepsilon_2) =
[\mu_i\varepsilon_1 + i\varepsilon_2] - [i\varepsilon_2] + [(i+1)\varepsilon_2]
- [\mu_i\varepsilon_1 + (i+1)\varepsilon_2]$ (telescoping in $j$), the sum over $i < \ell$ of
$[(i+1)\varepsilon_2] - [i\varepsilon_2]$ is $[\ell\varepsilon_2] - [0]$, the point $0$
cancels $-[0]$, and $[\ell\varepsilon_2] = [\mu_\ell\varepsilon_1 + \ell\varepsilon_2]$
since $\mu_\ell = 0$. (§65.6 proves the identity by induction over the boxes instead.) -/
/-- **Lemma P** (`positivity_notes.md` §65.6), multiset form:
`gens(μ) + Σ_{b ∈ μ} {d(b), d(b) + β} = rels(μ) + {0} + Σ_{b ∈ μ} {d(b) + ε₁, d(b) + ε₂}`. -/
theorem lemmaP (μ : YoungDiagram) :
    gens μ + ∑ b ∈ μ.cells, ({deg b, deg b + beta} : Multiset LinForm) =
      rels μ + {0} + ∑ b ∈ μ.cells, ({deg b + eps1, deg b + eps2} : Multiset LinForm) := by
  apply cnt_injective
  have h := toDiv_P μ
  simp only [Ratio.toDiv, P] at h
  rw [sub_eq_iff_eq_add] at h
  simp only [map_add, map_sum, cnt_pair, cnt_singleton, h, kd, sum_add_distrib,
    sum_sub_distrib]
  abel

/-- **Lemma P** (`positivity_notes.md` §65.6), as quotients of functions of `z` recorded by
points: `P_μ ≈ (-z) · ∏_{b ∈ μ} κ(d(b) - z)`, where the point `0` stands for `-z` and
`kappa (d(b))` records `κ(d(b) - z) = (d(b) + ε₁ - z)(d(b) + ε₂ - z)/((d(b) - z)(d(b) + β - z))`. -/
theorem lemmaP_ratio (μ : YoungDiagram) :
    P μ ≈ (⟨{0}, 0⟩ : Ratio) * ∏ b ∈ μ.cells, kappa (deg b) := by
  rw [Ratio.equiv_iff_toDiv, Ratio.toDiv_mul, Ratio.toDiv_prod, toDiv_P, Ratio.toDiv_mk]
  simp [toDiv_kappa]

/-- The divisor of `E(T)` is `Σ_{s ∈ S} lcD` at `d(s)` of the divisor of
`(-z) ∏_{b ∈ μ} κ(d(b) - z)`, by Lemma P. -/
theorem toDiv_E (μ lam : YoungDiagram) :
    (E μ lam).toDiv = ∑ s ∈ skew μ lam, lcD (dirac 0 + ∑ b ∈ μ.cells, kd (deg b)) (deg s) := by
  rw [E, Ratio.toDiv_prod]
  simp only [Ratio.toDiv_lc, toDiv_P]

/-! ### Transposition -/

/-- The degree of the transposed box `(c, r)` is the degree of `(r, c)` with `ε₁ ↔ ε₂`. -/
lemma deg_swap (x : ℕ × ℕ) : deg x.swap = (deg x).swap := rfl

lemma sum_transpose {M : Type*} [AddCommMonoid M] (μ : YoungDiagram) (f : ℕ × ℕ → M) :
    ∑ x ∈ μ.transpose.cells, f x = ∑ x ∈ μ.cells, f x.swap := by
  apply sum_nbij' Prod.swap Prod.swap <;> simp

/-- A box `(i, j)` lies in `λ'/μ'` (conjugate partitions) exactly when `(j, i)` lies in
`λ/μ`. -/
lemma mem_skew_transpose {μ lam : YoungDiagram} {x : ℕ × ℕ} :
    x ∈ skew μ.transpose lam.transpose ↔ x.swap ∈ skew μ lam := by
  simp [mem_skew]

/-- A sum of `f` over the boxes of `λ'/μ'` (conjugate partitions) is the sum of `f` at the
transposed boxes over `λ/μ`. -/
lemma sum_skew_transpose {M : Type*} [AddCommMonoid M] (μ lam : YoungDiagram)
    (f : ℕ × ℕ → M) :
    ∑ x ∈ skew μ.transpose lam.transpose, f x = ∑ x ∈ skew μ lam, f x.swap := by
  apply sum_nbij' Prod.swap Prod.swap <;> simp [mem_skew_transpose]

lemma rowsOf_skew_transpose (μ lam : YoungDiagram) :
    rowsOf (skew μ.transpose lam.transpose) = colsOf (skew μ lam) := by
  ext i; simp only [mem_rowsOf, mem_colsOf, mem_skew_transpose, Prod.swap_prod_mk]

lemma colsOf_skew_transpose (μ lam : YoungDiagram) :
    colsOf (skew μ.transpose lam.transpose) = rowsOf (skew μ lam) := by
  ext i; simp only [mem_rowsOf, mem_colsOf, mem_skew_transpose, Prod.swap_prod_mk]

lemma toDiv_P_transpose (μ : YoungDiagram) :
    (P μ.transpose).toDiv = swapD (P μ).toDiv := by
  rw [toDiv_P, toDiv_P, sum_transpose, swapD_add, swapD_sum, swapD_dirac]
  simp only [deg_swap, swapD_kd]
  rfl

/-- The divisor of `E(T')` for the conjugate pair `T' = (μ', λ')` is the divisor of `E(T)` with
`ε₁ ↔ ε₂`. -/
lemma toDiv_E_transpose (μ lam : YoungDiagram) :
    (E μ.transpose lam.transpose).toDiv = swapD (E μ lam).toDiv := by
  rw [E, E, Ratio.toDiv_prod, Ratio.toDiv_prod, sum_skew_transpose, swapD_sum]
  simp only [Ratio.toDiv_lc, toDiv_P_transpose, deg_swap, lcD_swapD]

lemma hL_transpose (ρ : YoungDiagram) (x : ℕ × ℕ) : hL ρ.transpose x.swap = (hU ρ x).swap := by
  simp [hL, hU]

lemma hU_transpose (ρ : YoungDiagram) (x : ℕ × ℕ) : hU ρ.transpose x.swap = (hL ρ x).swap := by
  simp [hL, hU]

lemma Fd_transpose (μ lam : YoungDiagram) (x : ℕ × ℕ) :
    Fd μ.transpose lam.transpose x.swap = swapD (Fd μ lam x) := by
  simp only [Fd, rowsOf_skew_transpose, colsOf_skew_transpose, dL, dU, hL_transpose,
    hU_transpose, Prod.fst_swap, Prod.snd_swap, swapD_add]
  rw [add_comm]
  congr 1 <;> split_ifs <;> first | rfl | rw [swapD_sub, swapD_dirac, swapD_dirac]

/-- For `μ ≤ λ`, the divisor of `F(T')` for the conjugate pair `T' = (μ', λ')` is the divisor of
`F(T)` with `ε₁ ↔ ε₂`. -/
lemma toDiv_F_transpose {μ lam : YoungDiagram} (hle : μ ≤ lam) :
    (F μ.transpose lam.transpose).toDiv = swapD (F μ lam).toDiv := by
  rw [toDiv_F (YoungDiagram.transpose_mono hle), toDiv_F hle, sum_transpose, swapD_sum]
  simp only [Fd_transpose]

end UnionCorr.Windowing
