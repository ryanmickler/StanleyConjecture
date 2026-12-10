import StanleyConj.ZetaAssembly
import StanleyConj.ZetaTarget

/-!
# The core coefficient at the staircase: `JackWindowing → CoreStaircase`

This file proves that Jack windowing implies the core coefficient at the staircase triple, and
that the core coefficient and Jack windowing follow from the two germ results of our notes.

**Sources.** As in `ZetaLink.lean`: `zeta_symmetry_report.md` (ours, report of 8 December 2026) and
`staircase.tex` (ours, unpublished, version of 5 December 2026), in `stanley/hidden_structure_2/`.

The statements are those of `ZetaLink.lean`, unchanged. Proved here:

* `coreStaircase_of_jackWindowing : JackWindowing → CoreStaircase`: `JackWindowing` at the staircase
  triple `T_n = (δ_m, (2, 1^{m-1}); δ_{m+1})`, `n = m + 1 ≥ 3`, where the exterior factor
  `F^J_{T_n}` is `1`;
* `coreStaircase_of_two`, `windowing_of_two`: `CoreStaircase`, and `JackWindowing ∧ CoreStaircase`,
  from the two results of our notes `WindowGermTCw` and `KTT.HookModel` (`jackLink_of_two`,
  `jackWindowing_of_jackLink`).

The auxiliary lemmas, in the namespace `Zeta.Core`, compute the data of the strip `δ_{m+1}/δ_m`.
The cells of `stair n` are the `(i, j)` with `i + j < n`, so `δ_{m+1}/δ_m` is the antidiagonal
`i + j = m`, with one box in each of the columns `0, …, m`. Its component `a` is the box `(m - a, a)`:
`compCol a = a`, `firstRow a = lastRow a = m - a`, `compLen a = 1`, and `|V_0| = 1`. Every box of
`δ_m` is a core box `a_ji`, every box of `δ_{m+1}` is a core box `c_00` or `c_ij`, and no box of
`ν = (2, 1^{m-1})` is exterior; so the three products of `extProdJ` are empty.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace Core

open StairTC.WeightsAux (mem_stair colLen_stair rowLen_stair)

/-- The columns of `δ_{m+1}/δ_m` are `0, …, m`. -/
theorem stripCols_stair (m : ℕ) :
    KTT.stripCols (stair m) (stair (m + 1)) = Finset.range (m + 1) := by
  ext c
  simp only [KTT.stripCols, Finset.mem_image, Finset.mem_sdiff, mem_stair, Finset.mem_range]
  constructor
  · rintro ⟨⟨r, c'⟩, ⟨h1, h2⟩, rfl⟩
    simp only at h1 h2 ⊢
    omega
  · intro hc
    exact ⟨(m - c, c), ⟨by simp only; omega, by simp only; omega⟩, rfl⟩

variable {m : ℕ} (hn : (KTT.stripCols (stair m) (stair (m + 1))).card = m + 1)

/-- The `a`-th component of `δ_{m+1}/δ_m` lies in the column `a`. -/
theorem compCol_stair (a : Fin (m + 1)) : compCol (stair m) (stair (m + 1)) hn a = a := by
  have h := Finset.orderEmbOfFin_unique hn (f := fun x : Fin (m + 1) => (x : ℕ))
    (fun x => by rw [stripCols_stair]; exact Finset.mem_range.2 x.2) Fin.val_strictMono
  unfold compCol
  exact (congrFun h a).symm

/-- The first row of the `a`-th component of `δ_{m+1}/δ_m` is `f_a = m - a`. -/
theorem firstRow_stair (a : Fin (m + 1)) :
    firstRow (stair m) (stair (m + 1)) hn a = (m : ℤ) - a := by
  unfold firstRow
  rw [compCol_stair, colLen_stair]
  have := a.2
  omega

/-- The last row of the `a`-th component of `δ_{m+1}/δ_m` is `ℓ_a = m - a`. -/
theorem lastRow_stair (a : Fin (m + 1)) :
    lastRow (stair m) (stair (m + 1)) hn a = (m : ℤ) - a := by
  unfold lastRow
  rw [compCol_stair, colLen_stair]
  have := a.2
  omega

/-- Every component of `δ_{m+1}/δ_m` has one box. -/
theorem compLen_stair (a : Fin (m + 1)) : compLen (stair m) (stair (m + 1)) hn a = 1 := by
  unfold compLen
  rw [firstRow_stair, lastRow_stair]
  ring

/-- The first component `V_0` of `δ_{m+1}/δ_m` has one box: `|V_0| = 1`. -/
theorem v0_stair : v0 (stair m) (stair (m + 1)) hn = 1 := by
  unfold v0
  rw [dif_pos (Nat.succ_pos m), compLen_stair]
  rfl

theorem toNat_sub {a b : ℕ} (h : b ≤ a) : ((a : ℤ) - ((a - b : ℕ) : ℤ)).toNat = b := by
  have : (a : ℤ) - ((a - b : ℕ) : ℤ) = (b : ℤ) := by omega
  rw [this, Int.toNat_natCast]

/-- Every box of `δ_m` is a core box: the box `(r, c)`, `r + c < m`, is `a_ji = (ℓ_j, c_i)` with
`i = c < j = m - r`. -/
theorem sdiff_coreMu_stair : (stair m).cells \ coreMu (stair m) (stair (m + 1)) hn = ∅ := by
  rw [Finset.sdiff_eq_empty_iff_subset]
  intro c hc
  rw [mem_stair] at hc
  unfold coreMu
  rw [Finset.mem_image]
  refine ⟨(⟨c.2, by omega⟩, ⟨m - c.1, by omega⟩), ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_iff_val_lt_val]
    omega
  · simp only [lastRow_stair, compCol_stair]
    rw [toNat_sub (by omega)]

/-- Every box of `δ_{m+1}` is a core box: the box `(m, 0)` is `c_00 = (ℓ_0, c_0)`, and the box
`(r, c)`, `r + c ≤ m`, `r < m`, is `c_ij = (f_i, c_j)` with `j = c ≤ i = m - r`, `i ≥ 1`. -/
theorem sdiff_coreLam_stair :
    (stair (m + 1)).cells \ coreLam (stair m) (stair (m + 1)) hn = ∅ := by
  rw [Finset.sdiff_eq_empty_iff_subset]
  intro c hc
  rw [mem_stair] at hc
  unfold coreLam
  rw [dif_pos (Nat.succ_pos m), Finset.mem_union]
  by_cases hr : c.1 = m
  · right
    rw [Finset.mem_singleton, lastRow_stair, compCol_stair]
    ext
    · simp only [Fin.val_zero, Nat.cast_zero, sub_zero, Int.toNat_natCast]
      exact hr
    · simp only [Fin.val_zero]
      omega
  · left
    rw [Finset.mem_image]
    refine ⟨(⟨m - c.1, by omega⟩, ⟨c.2, by omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    · simp only [firstRow_stair, compCol_stair]
      rw [toNat_sub (by omega)]

/-- No box of `ν = (2, 1^{m-1})` is exterior: with `|V_0| = 1` and `n = m + 1`, the leg `m - 1 - r`
of `(r, 0)`, `1 ≤ r ≤ m - 1`, lies in `[0, m - 2] = [|V_0| - 1, |V_0| + n - 4]`. -/
theorem nuExt_stair : nuExt (stair m) (stair (m + 1)) hn (m - 1) = ∅ := by
  unfold nuExt
  rw [v0_stair, Finset.filter_eq_empty_iff]
  intro r hr
  rw [Finset.mem_Icc] at hr
  omega

/-- The Jack value of the exterior factor of the staircase triple
`T_n = (δ_m, (2, 1^{m-1}); δ_{m+1})` is `F^J_{T_n} = 1`. -/
theorem extProdJ_stair : extProdJ (stair m) (stair (m + 1)) hn (m - 1) = 1 := by
  unfold extProdJ
  rw [sdiff_coreMu_stair, sdiff_coreLam_stair, nuExt_stair]
  simp

/-- The staircase triple `(δ_m, (2, 1^{m-1}); δ_{m+1})`, `m ≥ 2`, is L-shaped. -/
theorem lShaped_stair (hm : 2 ≤ m) : LShaped (stair m) (stair (m + 1)) (m - 1) := by
  refine ⟨⟨?_, fun r => ?_⟩, ?_, ?_⟩
  · rw [← YoungDiagram.cells_subset_iff]
    intro c hc
    rw [mem_stair] at hc ⊢
    omega
  · rw [rowLen_stair, rowLen_stair]
    omega
  · rw [StairTC.stair_size_succ]
    omega
  · rw [stripCols_stair, Finset.card_range]
    omega

end Core

/- Proof (source). The docstring of `CoreStaircase` in `ZetaLink.lean`: "at the staircase triple
$T_n$ … the core coefficient at its own zeta characters is $g_{T_n}$ (there $F = 1$)". In TeX:

Let $m\ge2$ and $T_n=(\delta_m,(2,1^{m-1});\delta_{m+1})$, $n=m+1$. The cells of $\delta_N$ are
the $(i,j)$ with $i+j<N$, so $\delta_{m+1}/\delta_m=\{(i,j):i+j=m\}$, one box in each column
$0,\dots,m$. Hence $\delta_{m+1}/\delta_m$ is a vertical strip of $m+1=(m-1)+2$ boxes in
$n=m+1\ge3$ columns, and $T_n$ is L-shaped.
The component $a$ is the box $(m-a,a)$: $c_a=a$, $f_a=\ell_a=m-a$, and $|V_0|=1$.
(a) A box $(r,c)$ of $\delta_m$ has $c<m-r\le m$, and it is the core box
$a_{ji}=(\ell_j,c_i)$ with $i=c$, $j=m-r$.
(b) A box $(r,c)$ of $\delta_{m+1}$ has $r+c\le m$. If $r=m$, then $c=0$ and it is
$c_{00}=(\ell_0,c_0)=(m,0)$. If $r<m$, it is $c_{ij}=(f_i,c_j)$ with $i=m-r\ge1$ and $j=c\le i$.
(c) The box $(r,0)$ of $\nu=(2,1^{m-1})$, $1\le r\le m-1$, has leg $m-1-r\in[0,m-2]
=[|V_0|-1,\,|V_0|+n-4]$, so it is a core box $b_i$.
So the three products defining $F^J_{T_n}$ are empty and $F^J_{T_n}=1$. By `JackWindowing` at
$T_n$, $g_{T_n}=F^J_{T_n}\cdot\mathrm{coreJ}_m(\zeta_{T_n})=\mathrm{coreJ}_m(\zeta_{T_n})$.
The Lean proof is this one: `Core.lShaped_stair` is the first paragraph, `Core.compCol_stair`,
`Core.firstRow_stair`, `Core.lastRow_stair`, `Core.v0_stair` the second, and
`Core.sdiff_coreMu_stair`, `Core.sdiff_coreLam_stair`, `Core.nuExt_stair` are (a), (b), (c). -/
/-- `JackWindowing` implies `CoreStaircase`: at the staircase triple
`T_n = (δ_m, (2, 1^{m-1}); δ_{m+1})`, `n = m + 1 ≥ 3`, `g_{T_n}` is the core coefficient `coreJ`
at the zeta characters of `T_n`, since `F^J_{T_n} = 1`. -/
theorem coreStaircase_of_jackWindowing (hJ : JackWindowing) : CoreStaircase := by
  intro P hP m hn hm
  rw [hJ P hP (stair m) (stair (m + 1)) (m - 1) m hn (Core.lShaped_stair hm),
    Core.extProdJ_stair, one_mul]

/- Proof (source). `jackLink_of_two` (`ZetaTarget.lean`) gives `JackLink` from `WindowGermTCw` and
`KTT.HookModel`; `jackWindowing_of_jackLink` (`ZetaAssembly.lean`) gives `JackWindowing`, and
`coreStaircase_of_jackWindowing` gives `CoreStaircase`. In TeX: $g_T=F^J_T\,O^J\,P_C(T)$ for every
L-shaped $T$ (Theorem 6.1), hence $g_T=F^J_T\cdot\mathrm{coreJ}_m(\zeta_T)$, and at $T=T_n$, where
$F^J_{T_n}=1$, $g_{T_n}=\mathrm{coreJ}_m(\zeta_{T_n})$. -/
/-- `CoreStaircase` from the two results of our notes `WindowGermTCw` and `KTT.HookModel`: at the
staircase triple `T_n`, `n = m + 1 ≥ 3`, `g_{T_n}` is the core coefficient at its zeta
characters. -/
theorem coreStaircase_of_two (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) : CoreStaircase :=
  coreStaircase_of_jackWindowing (jackWindowing_of_jackLink (jackLink_of_two hW hM))

/-- **Jack windowing and the core coefficient at the staircase**, from the two results of our notes
`WindowGermTCw` and `KTT.HookModel`. -/
theorem windowing_of_two (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) :
    JackWindowing ∧ CoreStaircase :=
  ⟨jackWindowing_of_jackLink (jackLink_of_two hW hM), coreStaircase_of_two hW hM⟩

end Zeta

end UnionCorr
