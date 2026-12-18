import StanleyConj.ZetaLinkTable
import StanleyConj.ZetaLinkGap
import StanleyConj.ZetaReversal
import StanleyConj.ZetaBasic
import StanleyConj.GeoIdentification
import StanleyConj.UnionJackTheorem
import StanleyConj.TangentSpaceProof

/-!
# Assembly: from `ClassStrip` to the L-shaped Conjecture 8.3, and `JackLink → JackWindowing`

This file assembles the proof of Stanley's Conjecture 8.3 at the L-shaped triples from the
statement `JackLink`, and the proof of `JackLink` from `ClassStrip`.

**Sources.** `stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026,
called the zeta report), Theorem 6.1. R. P. Stanley, *Some combinatorial properties of Jack
symmetric functions*, Adv. Math. 77 (1989), Conjecture 8.3.

The statements are those of `ZetaLink.lean`, unchanged. Proved here, each from explicit hypotheses:

* `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link`:
  `JackLink → stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples` (from `Geo.PC_nonneg`,
  `gapNonneg`, `classPReversal`, `zetaHom_eq`, and the hooks of `F^J_T`, `O^J`);
* `jackLink_of_classStrip : ClassStrip → JackLink`
  (`stanley/hidden_structure_2/zeta_symmetry_report.md`, Theorem 6.1; from `unionJack`,
  `tangentSpaceNonzero`, `extSign`, `classPReversal`);
* `jackWindowing_of_jackLink : JackLink → JackWindowing` (unfolding, with `gapCounts`).
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace Assembly

open Classical Gap Link

open KTT (gHom_row gHom_col gHom_bet wt2_add wt2_neg)

/-! ## `zetaHom` is `stripHom` after the reversal-transposition -/

theorem linMap_comp' {G G' G'' : Type*} (ρ : (G' →₀ ℤ) →+ (G'' →₀ ℤ))
    (ρ' : (G →₀ ℤ) →+ (G' →₀ ℤ)) (x : MvPolynomial G ℚ) :
    linMap ρ (linMap ρ' x) = linMap (ρ.comp ρ') x := by
  have h : (linMap ρ).comp (linMap ρ') = linMap (ρ.comp ρ') := by
    apply MvPolynomial.algHom_ext
    intro b
    simp only [AlgHom.comp_apply, linMap, aeval_X, AddMonoidHom.comp_apply]
    exact linMap_lin ρ _
  exact AlgHom.congr_fun h x

/-- `zetaHom = stripHom ∘ ρ*` on all of `Wt n`, where `ρ*` is the reversal-transposition
`rhoStar`. -/
theorem zetaHom_eq (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n) :
    zetaHom μ lam hn = (KTT.stripHom μ lam hn).comp (rhoStar n) := by
  apply Finsupp.addHom_ext
  intro b k
  have h1 : (Finsupp.single b k : Wt n) = k • Finsupp.single b 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, map_zsmul, map_zsmul]
  congr 1
  cases b with
  | row a =>
    show zetaHom μ lam hn (row a) = KTT.stripHom μ lam hn (rhoStar n (row a))
    rw [Reversal.rhoStar_row, zetaHom, KTT.stripHom, gHom_row, gHom_col]
    simp only [KTT.stripCol, Fin.rev_rev, compCol, firstRow]
  | col a =>
    show zetaHom μ lam hn (col a) = KTT.stripHom μ lam hn (rhoStar n (col a))
    rw [Reversal.rhoStar_col, zetaHom, KTT.stripHom, gHom_row, gHom_col, wt2_neg]
    simp only [KTT.stripCol, Fin.rev_rev, compCol, lastRow]
  | beta =>
    show zetaHom μ lam hn bet = KTT.stripHom μ lam hn (rhoStar n bet)
    rw [Reversal.rhoStar_bet, zetaHom, KTT.stripHom, gHom_bet, gHom_bet]

/-- `[𝒫]` at the zeta characters is `[𝒫]` at the characters `stripHom` (`classPReversal`). -/
theorem linMap_zetaHom_classP (μ lam : YoungDiagram) {n : ℕ}
    (hn : (KTT.stripCols μ lam).card = n) :
    linMap (zetaHom μ lam hn) (classP n) = linMap (KTT.stripHom μ lam hn) (classP n) := by
  rw [zetaHom_eq, ← linMap_comp', classPReversal n]

theorem PCat_eq (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n) :
    PCat μ lam hn =
      (eps n : RatFunc ℚ) * evalJack (linMap (KTT.stripHom μ lam hn) (classP n)) := by
  rw [PCat, linMap_zetaHom_classP]

/-! ## Polynomials in `α` with coefficients in `ℕ` -/

/-- A polynomial in `α` with coefficients in `ℕ`. -/
def IsNat (x : RatFunc ℚ) : Prop := ∃ f : Polynomial ℕ, Polynomial.aeval jackAlpha f = x

/-- The product of two polynomials in `α` with coefficients in `ℕ` is one. -/
theorem IsNat.mul {x y : RatFunc ℚ} (hx : IsNat x) (hy : IsNat y) : IsNat (x * y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f * g, map_mul _ _ _⟩

/-- The sum of two polynomials in `α` with coefficients in `ℕ` is one. -/
theorem IsNat.add {x y : RatFunc ℚ} (hx : IsNat x) (hy : IsNat y) : IsNat (x + y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨f + g, map_add _ _ _⟩

/-- Every natural number is a polynomial in `α` with coefficients in `ℕ`. -/
theorem IsNat.natCast (k : ℕ) : IsNat (k : RatFunc ℚ) :=
  ⟨Polynomial.C k, by simp⟩

/-- `α` is a polynomial in `α` with coefficients in `ℕ`. -/
theorem IsNat.alpha : IsNat jackAlpha := ⟨Polynomial.X, by simp⟩

/-- A finite product of polynomials in `α` with coefficients in `ℕ` is one. -/
theorem IsNat.prod {ι : Type*} (S : Finset ι) (f : ι → RatFunc ℚ) (h : ∀ i ∈ S, IsNat (f i)) :
    IsNat (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsNat.natCast 1
  | insert _ _ ha ih =>
    rw [Finset.prod_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A finite sum of polynomials in `α` with coefficients in `ℕ` is one. -/
theorem IsNat.sum {ι : Type*} (S : Finset ι) (f : ι → RatFunc ℚ) (h : ∀ i ∈ S, IsNat (f i)) :
    IsNat (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using IsNat.natCast 0
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isNat_jackUpper (ρ : YoungDiagram) (c : ℕ × ℕ) : IsNat (jackUpper jackAlpha ρ c) := by
  unfold jackUpper
  have h : ((ρ.arm c : RatFunc ℚ) + 1) = ((ρ.arm c + 1 : ℕ) : RatFunc ℚ) := by push_cast; ring
  rw [h]
  exact (IsNat.natCast _).add ((IsNat.natCast _).mul IsNat.alpha)

theorem isNat_jackLower (ρ : YoungDiagram) (c : ℕ × ℕ) : IsNat (jackLower jackAlpha ρ c) := by
  unfold jackLower
  exact ((IsNat.natCast _).add (by simpa using IsNat.natCast 1)).add
    ((IsNat.natCast _).mul IsNat.alpha)

theorem isNat_extProdJ (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (k : ℕ) : IsNat (extProdJ μ lam hn k) := by
  unfold extProdJ
  refine ((IsNat.prod _ _ fun c _ => ?_).mul (IsNat.prod _ _ fun c _ => ?_)).mul
    (IsNat.prod _ _ fun r _ => ?_)
  all_goals split_ifs
  all_goals first | exact isNat_jackUpper _ _ | exact isNat_jackLower _ _

theorem isNat_obsJ (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (k : ℕ) : IsNat (obsJ μ lam hn k) := by
  unfold obsJ
  exact IsNat.alpha.mul (IsNat.prod _ _ fun i _ => isNat_jackLower _ _)

/-- For `n ≥ 2`, `ε_n [𝒫]` is a combination, with coefficients in `ℕ`, of products of lattice
hooks, where `ε_n = (-1)^{C(n,2)}` (`eps n`) and `[𝒫] = classP n`. This is `PC_nonneg`,
transferred from `SymFrac n` to polynomials by `classP_eq_eps_PC`. -/
theorem eps_classP_eq {n : ℕ} (h2 : 2 ≤ n) :
    ∃ c : Finset (Coord n) × Finset (Coord n) → ℕ,
      (eps n : MvPolynomial (GBasis n) ℚ) * classP n =
        ∑ p : Finset (Coord n) × Finset (Coord n),
          (c p : ℚ) • ((∏ m ∈ p.1, lin (hookOf m)) * ∏ m ∈ p.2, lin (hookOf m)) := by
  obtain ⟨c, -, hc⟩ := PC_nonneg h2
  refine ⟨c, ?_⟩
  apply IsFractionRing.injective (MvPolynomial (GBasis n) ℚ) (SymFrac n)
  rw [← hc, map_mul, classP_eq_eps_PC h2, map_intCast, ← mul_assoc, ← Int.cast_mul,
    Theorem1.eps_mul_eps, Int.cast_one, one_mul]

/-- **`P_C` at the zeta characters of an L-shaped triple is a polynomial in `α` with coefficients
in `ℕ`**: `PC_nonneg`, `gapNonneg`, `classPReversal`. -/
theorem isNat_PCat (μ lam : YoungDiagram) (k : ℕ) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (hL : LShaped μ lam k) : IsNat (PCat μ lam hn) := by
  have h3 : 3 ≤ n := hn ▸ hL.2.2
  obtain ⟨c, hc⟩ := eps_classP_eq (n := n) (by omega)
  have h : PCat μ lam hn = evalJack (linMap (KTT.stripHom μ lam hn)
      ((eps n : MvPolynomial (GBasis n) ℚ) * classP n)) := by
    rw [PCat_eq, map_mul, map_mul, map_intCast, map_intCast]
  rw [h, hc, map_sum, map_sum]
  refine IsNat.sum _ _ fun p _ => ?_
  rw [smul_eq_C_mul, map_mul, map_mul, MvPolynomial.algHom_C, AlgHom.commutes, map_natCast,
    map_mul, map_mul, map_prod, map_prod, map_prod, map_prod]
  refine (IsNat.natCast _).mul ((IsNat.prod _ _ fun m _ => ?_).mul (IsNat.prod _ _ fun m _ => ?_))
  all_goals
    rw [linMap_lin]
    exact gapNonneg μ lam k n hn hL m

/-! ## `JackLink → stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples` -/

/- Proof (source). `zeta_lean_proposal_check.md`, point B (ll. 128--130) and the docstrings of
`PCat`, `GapNonneg`, `ClassPReversal` in `ZetaLink.lean`. In TeX:

By `JackLink`, $g_T=F^J_T\cdot O^J\cdot P_C(T)$ with
$P_C(T)=\varepsilon\,[\mathcal P]\big|_{\zeta_T}$, the class at the zeta characters,
$\varepsilon_1=\alpha$, $\varepsilon_2=-1$.
(a) $F^J_T$ and $O^J$ are products of Jack hooks $l+(a+1)\alpha$ and $l+1+a\alpha$ with
$a,l\in\mathbb N$.
(b) $\zeta_T=\mathrm{strip}_T\circ\rho^*$ on the whole lattice (`zetaHom_eq`), and
$\rho^*[\mathcal P]=[\mathcal P]$ (`classPReversal`), so
$[\mathcal P]\big|_{\zeta_T}=[\mathcal P]\big|_{\mathrm{strip}_T}$.
(c) By `classP_eq_eps_PC` and `PC_nonneg` ($n\ge2$),
$\varepsilon[\mathcal P]=\sum_p c_p\prod_{m\in p_1}h_m\prod_{m\in p_2}h_m$ with $c_p\in\mathbb N$
and $h_m$ the lattice hooks, an identity of polynomials since
$\mathbb Q[\Gamma]\to\mathrm{Frac}$ is injective.
(d) By `gapNonneg`, each $h_m$ at $\mathrm{strip}_T$, $\varepsilon_1=\alpha$, $\varepsilon_2=-1$
is in $\mathbb N[\alpha]$.
So $g_T\in\mathbb N[\alpha]$. The Lean proof is this one. -/
/-- `JackLink` implies Stanley's Conjecture 8.3 at the L-shaped triples: if
`g_T = F^J_T · O^J · P_C` at every L-shaped triple, then `g_T` is a polynomial in `α` with
coefficients in `ℕ` there. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link (hJ : JackLink) :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples := by
  intro P hP μ lam k hL
  rw [hJ P hP μ lam k _ rfl hL]
  exact ((isNat_extProdJ μ lam rfl k).mul (isNat_obsJ μ lam rfl k)).mul (isNat_PCat μ lam k rfl hL)

/-! ## `ClassStrip → JackLink` -/

/- Proof (source). `zeta_symmetry_report.md`, Theorem 6.1, ll. 586--593, copied:

**Theorem 6.1. [proved here, given the cited statements]** For every L-shaped triple T,

    g_T(α) = (−1)^N [TC_T]                                   [UC (2.1)]
           = (−1)^N [TC_0 Y_n]_{φ_T} · ∏_{w ∈ E_T} w            [KTT Theorem 2.3 (iii); T_{I_T}𝔏 has the equations E_T]
           = (−1)^N ε P_C(T) · (−1)^{n_L} F^J_T O^J            [Section 6.1, Corollary 3.2, Theorem 5.1]
           = F^J_T · O^J · P_C(T)                              [Corollary 5.2 (2)]

at ε₁ = α, ε₂ = −1.

The Lean proof follows these four lines, in the chart space as in `StairTC.stair_jack`: the first
line is `unionJack`, $[TC_T]=(-1)^N g_T\,[V_T]$, with $[V_T]\ne0$ (`tangentSpaceNonzero`); the
second line is the hypothesis `ClassStrip`,
$[TC_T]=[V_T]\cdot[\mathcal P]\big|_{\mathrm{strip}_T}\cdot\prod_{w\in E_T}w$; the third and fourth
are `extSign`, $(-1)^N\varepsilon\prod_w w=F^J_TO^J$, and
$P_C(T)=\varepsilon[\mathcal P]\big|_{\zeta_T}=\varepsilon[\mathcal P]\big|_{\mathrm{strip}_T}$
(`PCat_eq`, from `classPReversal`). `classP_eq_eps_PC` is not needed, because `PCat` is defined as
$\varepsilon[\mathcal P]$ at the zeta characters. -/
/-- **Theorem 6.1** of `zeta_symmetry_report.md` from `ClassStrip`: Corollary 5.2 (1) implies
`JackLink`, that is, `g_T = F^J_T · O^J · P_C` at every L-shaped triple, with `P_C` at the zeta
characters of `T`. -/
theorem jackLink_of_classStrip (hC : ClassStrip) : JackLink := by
  intro P hP μ lam k n hn hL
  have hsize : lam.size = μ.size + (hook21 k).size := by
    rw [Hook21.hook21_size_eq]; exact hL.2.1
  have hU := unionJack P hP μ (hook21 k) lam hsize
  have hT := tangentSpaceNonzero μ (hook21 k) lam hsize
  have hC' := hC μ lam k n hn hL
  have hS := extSign μ lam k n hn hL
  rw [PCat_eq]
  have h1 : (-1) ^ lam.size * jackPair jackAlpha P μ (hook21 k) lam =
      evalJack (linMap (KTT.stripHom μ lam hn) (classP n)) *
        ((extWeights μ lam hn k).map fun w => evalJack (lin w)).prod := by
    apply mul_right_cancel₀ hT
    rw [← hU, hC']
    ring
  have hsq : ((-1 : RatFunc ℚ) ^ lam.size) * (-1) ^ lam.size = 1 := by
    rw [← mul_pow]; norm_num
  have heps : (eps n : RatFunc ℚ) * (eps n : RatFunc ℚ) = 1 := by
    rw [← Int.cast_mul, Theorem1.eps_mul_eps, Int.cast_one]
  have hg : jackPair jackAlpha P μ (hook21 k) lam =
      (-1) ^ lam.size * (evalJack (linMap (KTT.stripHom μ lam hn) (classP n)) *
        ((extWeights μ lam hn k).map fun w => evalJack (lin w)).prod) := by
    rw [← h1, ← mul_assoc, hsq, one_mul]
  rw [← hS, hg]
  linear_combination (-((-1 : RatFunc ℚ) ^ lam.size *
    evalJack (linMap (KTT.stripHom μ lam hn) (classP n)) *
    ((extWeights μ lam hn k).map fun w => evalJack (lin w)).prod)) * heps

/-! ## `JackLink → JackWindowing` -/

open StairTC.WeightsAux (rowLen_hook21 colLen_hook21) in
/-- For an L-shaped triple with `n = m + 1` strip columns and `1 ≤ i ≤ m - 2`, the Jack lower
hook of the box `b_i = (nuBRow i, 0)` of `ν = (2, 1^k)` is `-evalJack(ε₁ + (i + 1) ε₂ - M_00)`,
where `M_00 = zetaHom(t_00)`. Both equal `|V_0| + i`, with `|V_0|` the number of boxes of the
first component. -/
theorem obs_term (μ lam : YoungDiagram) (k m : ℕ) (hn : (KTT.stripCols μ lam).card = m + 1)
    (hL : LShaped μ lam k) (i : ℕ) (hi : i ∈ Finset.Icc 1 (m - 2)) :
    jackLower jackAlpha (hook21 k) (nuBRow μ lam hn k i, 0) =
      -evalJack (lin (wt2 1 ((i : ℤ) + 1) - zetaHom μ lam hn (tt 0 0))) := by
  obtain ⟨hs, hsize, -⟩ := hL
  rw [Finset.mem_Icc] at hi
  have h0 : 0 < m + 1 := by omega
  have hv0 := v0_eq (μ := μ) (lam := lam) hn h0
  have hc0 := colLen_lt μ lam hn ⟨0, h0⟩
  have hge := size_ge hn hs h0
  have hcl : compLen μ lam hn 0 =
      (lam.colLen (compCol μ lam hn ⟨0, h0⟩) : ℤ) - μ.colLen (compCol μ lam hn ⟨0, h0⟩) := by
    show lastRow μ lam hn ⟨0, h0⟩ - firstRow μ lam hn ⟨0, h0⟩ + 1 = _
    unfold lastRow firstRow
    ring
  rw [(gapCounts μ lam m hn).1 0, sub_eq_add_neg, wt2_neg, wt2_add, evalJack_lin_wt2]
  unfold jackLower YoungDiagram.arm YoungDiagram.leg nuBRow
  simp only
  have hr0 : ¬ (k + 1 - v0 μ lam hn - i = 0) := by omega
  have hrk : k + 1 - v0 μ lam hn - i ≤ k := by omega
  rw [rowLen_hook21, colLen_hook21, if_pos rfl, if_neg hr0, if_pos hrk]
  have hleg : ((k + 1 - (k + 1 - v0 μ lam hn - i) - 1 : ℕ) : ℤ) =
      (i : ℤ) + compLen μ lam hn 0 - 1 := by
    rw [hcl]; omega
  have hleg' : ((k + 1 - (k + 1 - v0 μ lam hn - i) - 1 : ℕ) : RatFunc ℚ) =
      (((i : ℤ) + compLen μ lam hn 0 - 1 : ℤ) : RatFunc ℚ) := by
    rw [← hleg, Int.cast_natCast]
  rw [hleg']
  push_cast
  ring

/- Proof (source). Docstring of `JackLink` in `ZetaLink.lean`: "It is `JackWindowing` with
`coreJ = O^J · P_C` unfolded." In TeX: with $n=m+1$,
$$\mathrm{coreJ}_m(\zeta_T)=\alpha\prod_{i=1}^{m-2}\bigl(-(\varepsilon_1+(i+1)\varepsilon_2
-\zeta_T(t_{00}))\bigr)\cdot\varepsilon[\mathcal P]\big|_{\zeta_T},$$
and $\zeta_T(t_{00})=\varepsilon_1-(|V_0|-1)\varepsilon_2$ (`gapCounts`), so the $i$-th factor is
$-(i+|V_0|)\varepsilon_2\mapsto i+|V_0|$, the lower hook $l+1$ of the box $b_i$ of the first column
of $\nu$, of leg $l=|V_0|-1+i$ and arm $0$ (its row $k+1-|V_0|-i$ is $\ge1$ because
$|V_0|+n-1\le k+2$). Hence $\mathrm{coreJ}_m(\zeta_T)=O^J\cdot P_C(T)$. -/
/-- `JackLink` implies `JackWindowing`: if `g_T = F^J_T · O^J · P_C` at every L-shaped triple,
then `g_T = F^J_T · coreJ_m(ζ_T)` there, with `n = m + 1` strip columns and `coreJ` the core
coefficient `[g_{T'}]` of `ZetaLink.lean` at the zeta characters `ζ_T = zetaHom`. -/
theorem jackWindowing_of_jackLink (hJ : JackLink) : JackWindowing := by
  intro P hP μ lam k m hn hL
  rw [hJ P hP μ lam k (m + 1) hn hL, mul_assoc]
  congr 1
  unfold obsJ PCat coreJ
  have hm : m + 1 - 3 = m - 2 := by omega
  rw [hm]
  congr 2
  exact Finset.prod_congr rfl fun i hi => obs_term μ lam k m hn hL i hi

end Assembly

export Assembly (stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link
  jackLink_of_classStrip jackWindowing_of_jackLink)

end Zeta

end UnionCorr
