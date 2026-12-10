import StanleyConj.ZetaLinkStrip

/-!
# `ExtSign`: the sign of the product of the weights of the hooks of `F_T · O`

This file proves `ExtSign` of `ZetaLink.lean`: the sign of the product of the weights of the hooks
of `F_T · O` at an L-shaped triple. `F_T` is the exterior factor and `O` the observer factor
(`staircase.tex`, version of 5 December 2026, ours and unpublished, Def. `def:F`, `def:observer`;
their Jack values are `extProdJ` and `obsJ` of `ZetaLink.lean`). `V_0` is the
first component of the strip (the one in the leftmost strip column), `|V_0| = v0` its number of
boxes, and `c_00` its last box. The core boxes are those of `coreMu`, `coreLam` and the boxes
`b_0, …, b_{C-2}` of `ν` (`ZetaLink.lean`). A box is exterior when it is not a core box, and
`nuExt` is the set of the rows of the exterior boxes of `ν`.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace Link

open Classical Gap

/-! ## The values of the weights -/

theorem evalJack_uW (ρ : YoungDiagram) (c : ℕ × ℕ) :
    evalJack (lin (uW ρ c)) = jackUpper jackAlpha ρ c := by
  rw [uW, evalJack_lin_wt2, jackUpper]
  push_cast
  ring

theorem evalJack_lW (ρ : YoungDiagram) (c : ℕ × ℕ) :
    evalJack (lin (lW ρ c)) = -jackLower jackAlpha ρ c := by
  rw [lW, evalJack_lin_wt2, jackLower]
  push_cast
  ring

/-! ## Signs in products -/

theorem prod_ite_neg_right {ι R : Type*} [CommRing R] (S : Finset ι) (p : ι → Prop)
    [DecidablePred p] (f g : ι → R) :
    ∏ c ∈ S, (if p c then f c else -g c) =
      (-1) ^ (S.filter fun c => ¬ p c).card * ∏ c ∈ S, if p c then f c else g c := by
  have h : ∀ c, (if p c then f c else -g c) =
      (if ¬ p c then (-1 : R) else 1) * if p c then f c else g c := by
    intro c
    by_cases hc : p c <;> simp [hc]
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem prod_ite_neg_left {ι R : Type*} [CommRing R] (S : Finset ι) (p : ι → Prop)
    [DecidablePred p] (f g : ι → R) :
    ∏ c ∈ S, (if p c then -f c else g c) =
      (-1) ^ (S.filter p).card * ∏ c ∈ S, if p c then f c else g c := by
  have h : ∀ c, (if p c then -f c else g c) =
      (if p c then (-1 : R) else 1) * if p c then f c else g c := by
    intro c
    by_cases hc : p c <;> simp [hc]
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem prod_neg' {ι R : Type*} [CommRing R] (S : Finset ι) (g : ι → R) :
    ∏ c ∈ S, -g c = (-1) ^ S.card * ∏ c ∈ S, g c := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => (neg_one_mul _).symm

/-! ## The counts -/

variable {μ lam : YoungDiagram} {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The exterior boxes of `μ` in state `L`, those in state `U` and the core boxes are the boxes of
`μ`. -/
theorem count_mu (hs : KTT.IsVerticalStrip μ lam) :
    ((μ.cells \ coreMu μ lam hn).filter fun c => ¬ stateUMu μ lam c).card +
      ((μ.cells \ coreMu μ lam hn).filter fun c => stateUMu μ lam c).card + n.choose 2 = μ.size := by
  rw [add_comm (Finset.card _), Finset.card_filter_add_card_filter_not,
    Finset.card_sdiff_of_subset (coreMu_subset hn hs), card_coreMu hn hs]
  have : (coreMu μ lam hn).card ≤ μ.cells.card := Finset.card_le_card (coreMu_subset hn hs)
  rw [card_coreMu hn hs] at this
  show μ.cells.card - n.choose 2 + n.choose 2 = μ.cells.card
  omega

/-- The exterior boxes of `λ` in state `U` are those of `μ` in state `U` and the boxes of
`V_0 \ {c_00}`. -/
theorem count_lam (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    ((lam.cells \ coreLam μ lam hn).filter fun c => stateULam μ lam hn c).card =
      ((μ.cells \ coreMu μ lam hn).filter fun c => stateUMu μ lam c).card +
        (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1 - μ.colLen (compCol μ lam hn ⟨0, h0⟩)) := by
  have hset : ((lam.cells \ coreLam μ lam hn).filter fun c => stateULam μ lam hn c) =
      ((μ.cells \ coreMu μ lam hn).filter fun c => stateUMu μ lam c) ∪
        (Finset.Ico (μ.colLen (compCol μ lam hn ⟨0, h0⟩))
          (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1)).image
            fun r => (r, compCol μ lam hn ⟨0, h0⟩) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ico, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨⟨hcl, -⟩, hU | ⟨_, h1, h2, h3⟩⟩
      · left
        exact ⟨⟨(mem_iff_of_not_stripRow hs.1 hU.2).2 hcl,
          fun hc => hU.2 (stripRow_of_mem_coreMu μ lam hn hc)⟩, hU⟩
      · right
        rw [firstRow_toNat] at h2
        rw [lastRow_toNat] at h3
        exact ⟨c.1, ⟨h2, h3⟩, by rw [← h1]⟩
    · rintro (⟨⟨hcm, -⟩, hU⟩ | ⟨r, ⟨h2, h3⟩, rfl⟩)
      · exact ⟨⟨hs.1 hcm, fun hc => hU.2 (stripRow_of_mem_coreLam μ lam hn hc)⟩, Or.inl hU⟩
      · refine ⟨⟨?_, ?_⟩, Or.inr ⟨h0, rfl, ?_, ?_⟩⟩
        · rw [YoungDiagram.mem_iff_lt_colLen]
          omega
        · intro hc
          rcases (mem_coreLam μ lam hn h0 _).1 hc with ⟨i, j, -, hi, heq⟩ | heq
          · simp only [Prod.mk.injEq] at heq
            have hlt : (⟨0, h0⟩ : Fin n) < i := by
              rw [Fin.lt_def]
              exact Nat.pos_of_ne_zero hi
            have := colLen_le_of_lt hn hs hlt
            have := colLen_lt μ lam hn i
            omega
          · simp only [Prod.mk.injEq] at heq
            omega
        · rw [firstRow_toNat]
          exact h2
        · rw [lastRow_toNat]
          exact h3
  rw [hset, Finset.card_union_of_disjoint, Finset.card_image_of_injective _
    (fun a b hab => (Prod.mk.inj hab).1), Nat.card_Ico]
  rw [Finset.disjoint_left]
  intro c hc hc'
  rw [Finset.mem_filter] at hc
  rw [Finset.mem_image] at hc'
  obtain ⟨r, hr, rfl⟩ := hc'
  rw [Finset.mem_Ico] at hr
  exact hc.2.2 (stripRow_of_mem (c := compCol μ lam hn ⟨0, h0⟩) hr.1 (by omega))

/-- The strip has at least `|V_0| + n - 1` boxes. -/
theorem size_ge (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    lam.colLen (compCol μ lam hn ⟨0, h0⟩) - μ.colLen (compCol μ lam hn ⟨0, h0⟩) + (n - 1) ≤
      lam.size - μ.size := by
  have h1 : lam.size - μ.size = (lam.cells \ μ.cells).card :=
    (Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hs.1)).symm
  rw [h1, KTT.card_skew_eq_sum,
    ← Finset.add_sum_erase _ _ (compCol_mem μ lam hn ⟨0, h0⟩)]
  apply Nat.add_le_add_left
  have h2 : ((KTT.stripCols μ lam).erase (compCol μ lam hn ⟨0, h0⟩)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (compCol_mem μ lam hn ⟨0, h0⟩), hn]
  have h3 := Finset.card_nsmul_le_sum ((KTT.stripCols μ lam).erase (compCol μ lam hn ⟨0, h0⟩))
    (fun c => lam.colLen c - μ.colLen c) 1 (fun c hc => by
      have := (mem_stripCols_iff μ lam c).1 (Finset.mem_of_mem_erase hc)
      show 1 ≤ lam.colLen c - μ.colLen c
      omega)
  rw [h2, smul_eq_mul, mul_one] at h3
  exact h3

/-- For `n ≥ 1` strip columns, `|V_0| = λ'_{c_0} - μ'_{c_0}`, the length of the first strip
column in `λ` minus that in `μ`. -/
theorem v0_eq (h0 : 0 < n) : v0 μ lam hn =
    lam.colLen (compCol μ lam hn ⟨0, h0⟩) - μ.colLen (compCol μ lam hn ⟨0, h0⟩) := by
  have := colLen_lt μ lam hn ⟨0, h0⟩
  unfold v0
  rw [dif_pos h0]
  unfold compLen lastRow firstRow
  omega

/-- For `3 ≤ n`, `1 ≤ v0 μ lam hn` and `v0 μ lam hn + n ≤ k + 3`, the number of the exterior boxes
of `ν = (2, 1^k)` in state `L` (the rows `r` of `nuExt μ lam hn k` with `¬ (k - r < v0 - 1)`), plus
`v0 μ lam hn + n`, is `k + 3`. -/
theorem count_nu (k : ℕ) (h3 : 3 ≤ n) (hv : 1 ≤ v0 μ lam hn) (hk : v0 μ lam hn + n ≤ k + 3) :
    ((nuExt μ lam hn k).filter fun r => ¬ (k - r < v0 μ lam hn - 1)).card + v0 μ lam hn + n =
      k + 3 := by
  have hset : ((nuExt μ lam hn k).filter fun r => ¬ (k - r < v0 μ lam hn - 1)) =
      Finset.Icc 1 (k + 3 - v0 μ lam hn - n) := by
    ext r
    simp only [nuExt, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hset, Nat.card_Icc]
  omega

end Link

open Link Gap

open Classical in
/- Proof (source). `zeta_symmetry_report.md`, Corollary 5.2 (2), l. 438, and its proof,
ll. 440--444, copied:

2. (−1)^N ε (−1)^{n_L} = 1, with ε = (−1)^{n(n−1)/2}.

*Proof of (2).* The exterior diagram has weight 0 (`staircase.tex`, Proposition "the exterior factor is
the composite of the moves"), so the numbers of exterior boxes in state L in μ ⊔ ν and in λ are equal, and
the number of lower hooks shown by the exterior boxes is the number of the exterior boxes of λ, which is
N − n(n+1)/2. The observers show C − 1 lower hooks. So n_L ≡ N + n(n+3)/2 modulo 2, and
n(n−1)/2 + n(n+3)/2 = n(n+1) is even. ∎

`zeta_lean_proposal_check.md`, l. 23: "(−1)^{N + n(n−1)/2 + n_L} = 1, n_L the number of weights of
the form −L_b".

The Lean proof departs from this: it counts the weights $-L_b$ directly and does not use that the
exterior diagram has weight $0$. In TeX, the count used here. Under $\varepsilon_1\mapsto\alpha$, $\varepsilon_2\mapsto-1$:
$U_b\mapsto h^U(b)$, $-L_b\mapsto-h^L(b)$, $\varepsilon_1\mapsto\alpha$,
$\varepsilon_2\mapsto-1$. So the product of the evaluated weights is $(-1)^{n_L}F^J_T\,O^J$,
with $n_L$ the number of weights $-L_b$ and $\varepsilon_2$. Let $u$ be the number of boxes of
$\mu$ in a strip column and a row that is not a strip row. These boxes are the boxes of $\lambda$
with the same property, and none is a core box (core boxes lie in strip rows). Hence
$$n_L=\Bigl(|\mu|-\tbinom n2-u\Bigr)+\bigl(u+|V_0|-1\bigr)+\bigl(k-|V_0|-n+3\bigr)+1+(n-3)
=|\mu|+k-\tbinom n2,$$
the five terms being: exterior boxes of $\mu$ in state $L$; exterior boxes of $\lambda$ in state
$U$ ($u$ and $V_0\setminus\{c_{00}\}$); exterior boxes of $\nu$ in state $L$ (legs
$\ge|V_0|+n-3$, with $|V_0|+n-1\le k+2$); the weight $\varepsilon_2$; the observers
$b_1,\dots,b_{C-2}$. With $N=|\mu|+k+2$: $N+\binom n2+n_L=2(|\mu|+k+1)$. -/
/-- `ExtSign` (Corollary 5.2 (2) of `zeta_symmetry_report.md` with the hook values): for every
L-shaped triple with `n` strip columns,
`(-1)^{|λ|} ε_n ∏_{w ∈ extWeights} w(α, -1) = F^J_T · O^J`, where `ε_n = (-1)^{C(n,2)}`. -/
theorem extSign : ExtSign := by
  intro μ lam k n hn hL
  obtain ⟨hs, hsize, h3⟩ := hL
  rw [hn] at h3
  have h0 : 0 < n := by omega
  -- the product of the evaluated weights
  have hpair : ((({wt2 1 0, wt2 0 1} : Multiset (TBasis →₀ ℤ))).map
      fun w => evalJack (lin w)).prod = jackAlpha * (-1 : RatFunc ℚ) := by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
      Multiset.prod_singleton, evalJack_lin_wt2, evalJack_lin_wt2]
    simp
  have hprod : ((extWeights μ lam hn k).map fun w => evalJack (lin w)).prod =
      (∏ c ∈ μ.cells \ coreMu μ lam hn,
        if stateUMu μ lam c then jackUpper jackAlpha μ c else -jackLower jackAlpha μ c) *
      (∏ c ∈ lam.cells \ coreLam μ lam hn,
        if stateULam μ lam hn c then -jackLower jackAlpha lam c else jackUpper jackAlpha lam c) *
      (∏ r ∈ nuExt μ lam hn k,
        if k - r < v0 μ lam hn - 1 then jackUpper jackAlpha (hook21 k) (r, 0)
        else -jackLower jackAlpha (hook21 k) (r, 0)) *
      (jackAlpha * (-1 : RatFunc ℚ)) *
      ∏ i ∈ Finset.Icc 1 (n - 3), -jackLower jackAlpha (hook21 k) (nuBRow μ lam hn k i, 0) := by
    unfold extWeights
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def, hpair,
      apply_ite (fun w => evalJack (lin w)), evalJack_uW, evalJack_lW]
    rfl
  rw [hprod, prod_ite_neg_right, prod_ite_neg_left, prod_ite_neg_right, prod_neg',
    Nat.card_Icc, extProdJ, obsJ]
  -- the counts
  have hv0 := v0_eq (μ := μ) (lam := lam) hn h0
  have hc0 := colLen_lt μ lam hn ⟨0, h0⟩
  have hge := size_ge hn hs h0
  have c1 := count_mu hn hs
  have c2 := count_lam hn hs h0
  have c3 := count_nu hn k h3 (by omega) (by omega)
  have hsign : (-1 : RatFunc ℚ) ^ lam.size * ((-1 : RatFunc ℚ) ^ n.choose 2) *
      (-1) ^ ((μ.cells \ coreMu μ lam hn).filter fun c => ¬ stateUMu μ lam c).card *
      (-1) ^ ((lam.cells \ coreLam μ lam hn).filter fun c => stateULam μ lam hn c).card *
      (-1) ^ ((nuExt μ lam hn k).filter fun r => ¬ (k - r < v0 μ lam hn - 1)).card *
      (-1) * (-1) ^ (n - 3 + 1 - 1) = 1 := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_add]
    apply Even.neg_one_pow
    refine ⟨μ.size + k + 1, ?_⟩
    omega
  have heps : ((eps n : ℤ) : RatFunc ℚ) = (-1) ^ n.choose 2 := by
    simp [eps]
  rw [heps]
  linear_combination
    ((∏ c ∈ μ.cells \ coreMu μ lam hn,
        if stateUMu μ lam c then jackUpper jackAlpha μ c else jackLower jackAlpha μ c) *
      (∏ c ∈ lam.cells \ coreLam μ lam hn,
        if stateULam μ lam hn c then jackLower jackAlpha lam c else jackUpper jackAlpha lam c) *
      (∏ r ∈ nuExt μ lam hn k,
        if k - r < v0 μ lam hn - 1 then jackUpper jackAlpha (hook21 k) (r, 0)
        else jackLower jackAlpha (hook21 k) (r, 0)) *
      (jackAlpha * ∏ i ∈ Finset.Icc 1 (n - 3),
        jackLower jackAlpha (hook21 k) (nuBRow μ lam hn k i, 0))) * hsign

end Zeta

end UnionCorr
