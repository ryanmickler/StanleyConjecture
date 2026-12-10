import StanleyConj.ZetaLink
import StanleyConj.UnionStaircaseTC

/-!
# `GapNonneg`: the lattice hooks at a strip are polynomials in `α` with coefficients in `ℕ`

This file proves `GapNonneg` of `ZetaLink.lean`: under `stripHom` and `evalJack`, every lattice hook
at a vertical strip is a polynomial in `α` with coefficients in `ℕ`. The gap counts of the strip
are nonnegative, so the weights of the hooks have nonnegative coefficients. The statement is ours
(`ZetaLink.lean`, whose Sources paragraph lists the notes), and the proof is elementary.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

open KTT (gHom_row gHom_col gHom_bet wt2_add wt2_neg wt2_zsmul)

namespace Gap

/-- The `ε₁`-coefficient of `wt2 a b = a ε₁ + b ε₂` is `a`. -/
theorem wt2_e1 (a b : ℤ) : wt2 a b TBasis.e1 = a := by
  simp [wt2]

/-- The `ε₂`-coefficient of `wt2 a b = a ε₁ + b ε₂` is `b`. -/
theorem wt2_e2 (a b : ℤ) : wt2 a b TBasis.e2 = b := by
  simp [wt2]

/-- At `ε₁ = α`, `ε₂ = -1`, the linear form `a ε₁ + b ε₂` takes the value `a α - b`. -/
theorem evalJack_lin_wt2 (a b : ℤ) :
    evalJack (lin (wt2 a b)) = (a : RatFunc ℚ) * jackAlpha - (b : RatFunc ℚ) := by
  rw [evalJack_lin, wt2_e1, wt2_e2]

/-- `a α - b` with `a ≥ 0`, `b ≤ 0` is a polynomial in `α` with coefficients in `ℕ`. -/
theorem exists_poly (a b : ℤ) (ha : 0 ≤ a) (hb : b ≤ 0) :
    ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = evalJack (lin (wt2 a b)) := by
  refine ⟨Polynomial.C a.toNat * Polynomial.X + Polynomial.C (-b).toNat, ?_⟩
  rw [evalJack_lin_wt2]
  have h1 : ((a.toNat : ℤ) : RatFunc ℚ) = (a : RatFunc ℚ) := by rw [Int.toNat_of_nonneg ha]
  have h2 : (((-b).toNat : ℤ) : RatFunc ℚ) = ((-b : ℤ) : RatFunc ℚ) := by
    rw [Int.toNat_of_nonneg (by omega)]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, eq_natCast, map_natCast]
  rw [← Int.cast_natCast (R := RatFunc ℚ) a.toNat, ← Int.cast_natCast (R := RatFunc ℚ) (-b).toNat,
    h1, h2]
  push_cast
  ring

theorem stripCol_anti (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    {i j : Fin n} (h : i < j) : KTT.stripCol μ lam hn j < KTT.stripCol μ lam hn i := by
  unfold KTT.stripCol
  exact ((KTT.stripCols μ lam).orderEmbOfFin hn).strictMono (Fin.rev_lt_rev.mpr h)

/-- With `c_i = KTT.stripCol i` (components by decreasing column),
`stripHom(t_ij) = (c_j - c_i + 1) ε₁ + (μ'_{c_j} - λ'_{c_i} + 1) ε₂`. -/
theorem stripHom_tt (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (i j : Fin n) : KTT.stripHom μ lam hn (tt i j) =
      wt2 ((KTT.stripCol μ lam hn j : ℤ) - KTT.stripCol μ lam hn i + 1)
        ((μ.colLen (KTT.stripCol μ lam hn j) : ℤ) - lam.colLen (KTT.stripCol μ lam hn i) + 1) := by
  rw [tt, map_add, KTT.stripHom, gHom_row, gHom_col, wt2_neg, wt2_add]
  congr 1 <;> ring

end Gap

open Gap

/- Proof (source). `zeta_lean_proposal_check.md`, ll. 128--130 (point B), copied:

- (i, j) ↦ (C−j, C−i) preserves i ≥ j, so `isPlus` means the same in both conventions, and `GapNonneg`
  holds in the Lean indices: for i ≥ j, stripHom(t_ij) = (1 + c_j − c_i) ε₁ + (r_j − r_i − k_i + 1) ε₂ has
  first coefficient ≥ 1 and second ≤ 0 by `StripOrder`.

In TeX, for all the hooks: with $c_i$ the strip columns in decreasing order, $r_i=\mu'_{c_i}$,
$r_i+k_i=\lambda'_{c_i}$, the character is $t_{ij}\mapsto a\,\varepsilon_1+b\,\varepsilon_2$,
$a=1+c_j-c_i$, $b=r_j-r_i-k_i+1$, and $a\varepsilon_1+b\varepsilon_2\mapsto a\alpha-b$.
For $j\le i$: $a\ge1$ and $b\le0$ ($k_i\ge1$ for $j=i$; `StripOrder`, $r_j+k_j\le r_i$, for
$j<i$); the hooks are $t_{ij}\mapsto a\alpha+(-b)$ and $t_{ij}-\beta\mapsto(a-1)\alpha+(1-b)$.
For $i<j$: $c_j<c_i$, so $a\le0$, and $r_i+k_i\le r_j$ by `StripOrder`, so $b\ge1$; the hooks are
$-t_{ij}\mapsto(-a)\alpha+b$ and $\beta-t_{ij}\mapsto(1-a)\alpha+(b-1)$. The pivot:
$h_p\mapsto\varepsilon_1+(1-s)\varepsilon_2\mapsto\alpha+(s-1)$, $s=k+2$ (`stripHookLp`).

The Lean proof is this one. Of `LShaped` it uses that `λ/μ` is a vertical strip. -/
/-- `GapNonneg`: for every L-shaped triple with `n` strip columns, every lattice hook `hookOf m`
of `Wt n`, sent through `stripHom` and evaluated at `ε₁ = α`, `ε₂ = -1`, is a polynomial in `α`
with coefficients in `ℕ`. -/
theorem gapNonneg : GapNonneg := by
  intro μ lam k n hn hL m
  obtain ⟨hs, hsize, -⟩ := hL
  have hcol : ∀ i : Fin n, μ.colLen (KTT.stripCol μ lam hn i) < lam.colLen (KTT.stripCol μ lam hn i) :=
    fun i => (mem_stripCols_iff μ lam _).1 (KTT.stripCol_mem μ lam hn i)
  have hord : ∀ i j : Fin n, i < j →
      lam.colLen (KTT.stripCol μ lam hn i) ≤ μ.colLen (KTT.stripCol μ lam hn j) := fun i j hij =>
    KTT.stripOrder μ lam hs _ (KTT.stripCol_mem μ lam hn i) _ (KTT.stripCol_mem μ lam hn j)
      (stripCol_anti μ lam hn hij)
  cases m with
  | A i j =>
    show ∃ f : Polynomial ℕ, _ = evalJack (lin (KTT.stripHom μ lam hn (hookU i j)))
    unfold hookU
    split_ifs with hji
    · rw [stripHom_tt]
      apply exists_poly
      · rcases hji.eq_or_lt with rfl | hlt
        · omega
        · have := stripCol_anti μ lam hn hlt
          omega
      · rcases hji.eq_or_lt with rfl | hlt
        · have := hcol j
          omega
        · have := hord j i hlt
          have := hcol j
          have := hcol i
          omega
    · push_neg at hji
      rw [map_neg, stripHom_tt, wt2_neg]
      have := stripCol_anti μ lam hn hji
      have := hord i j hji
      apply exists_poly <;> omega
  | B j i =>
    show ∃ f : Polynomial ℕ, _ = evalJack (lin (KTT.stripHom μ lam hn (hookL i j)))
    have hbet : KTT.stripHom μ lam hn bet = wt2 1 1 := by rw [KTT.stripHom, gHom_bet]
    unfold hookL
    split_ifs with hji
    · rw [map_sub, hbet, stripHom_tt, sub_eq_add_neg, wt2_neg, wt2_add]
      apply exists_poly
      · rcases hji.eq_or_lt with rfl | hlt
        · omega
        · have := stripCol_anti μ lam hn hlt
          omega
      · rcases hji.eq_or_lt with rfl | hlt
        · have := hcol j
          omega
        · have := hord j i hlt
          have := hcol j
          have := hcol i
          omega
    · push_neg at hji
      rw [map_sub, hbet, stripHom_tt, sub_eq_add_neg, wt2_neg, wt2_add]
      have := stripCol_anti μ lam hn hji
      have := hord i j hji
      apply exists_poly <;> omega
  | Bp =>
    show ∃ f : Polynomial ℕ, _ = evalJack (lin (KTT.stripHom μ lam hn (hookLp n)))
    rw [KTT.stripHookLp μ lam n hn hs]
    apply exists_poly <;> omega

end Zeta

end UnionCorr
