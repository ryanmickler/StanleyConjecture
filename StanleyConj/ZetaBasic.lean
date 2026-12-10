import StanleyConj.ZetaDefs
import StanleyConj.KTTStrip

/-!
# The zeta characters: `ZetaTt`, `ZetaTranspose`, `ZetaHp`, `ZetaBasis`, `GapCounts`,
`ZetaFormula`, `ZetaInjective`, `StripPositions`

Proofs of the statements of `ZetaDefs.lean` that do not involve a move: the values of the zeta
characters `zetaHom` on the characters `t_ab` (`ZetaTt`, `ZetaTranspose`, `ZetaHp`), the gap counts
(`GapCounts`), the cocharacters (`ZetaBasis`), the formula in terms of the moves (`ZetaFormula`),
the injectivity on gap counts (`ZetaInjective`) and the positions of the components of a vertical
strip (`StripPositions`). The statements for the moves are proved in `ZetaMoves.lean`.

**Sources.**
* `stanley/hidden_structure_2/positivity_notes.md` (ours, §55 of 8 December 2026), §55.1 and
  Proposition 55.1 (b), (c), (d).
* `stanley/hidden_structure_2/staircase.tex` (ours, unpublished), Lemma 11.2 (gap counts).
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

open KTT (gHom_row gHom_col gHom_bet wt2_add wt2_neg wt2_zsmul)

/-! ## Auxiliary lemmas -/

/-- The two coordinates of `wt2 a b` determine it. -/
theorem wt2_inj {a b c d : ℤ} (h : wt2 a b = wt2 c d) : a = c ∧ b = d := by
  have h1 := DFunLike.congr_fun h TBasis.e1
  have h2 := DFunLike.congr_fun h TBasis.e2
  simp [wt2, Finsupp.single_apply] at h1 h2
  exact ⟨h1, h2⟩

theorem coHom_tt {n : ℕ} (rw cw : Fin n → ℤ) (a b : Fin n) :
    coHom rw cw (tt a b) = rw a + cw b := by
  simp [coHom, tt, row, col]

theorem coHom_bet {n : ℕ} (rw cw : Fin n → ℤ) : coHom rw cw (bet : Wt n) = 0 := by
  simp [coHom, bet]

/-- A column meets the strip exactly when it is longer in `λ` than in `μ`. -/
theorem mem_stripCols_iff (μ lam : YoungDiagram) (c : ℕ) :
    c ∈ KTT.stripCols μ lam ↔ μ.colLen c < lam.colLen c := by
  unfold KTT.stripCols
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨r, c'⟩, h, rfl⟩
    rw [KTT.mem_skew_iff] at h
    show μ.colLen c' < lam.colLen c'
    omega
  · intro h
    exact ⟨(μ.colLen c, c), (KTT.mem_skew_iff _ _ _ _).2 ⟨le_rfl, h⟩, rfl⟩

/-- The column `c_a` of each component meets the strip. -/
theorem compCol_mem (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (a : Fin n) : compCol μ lam hn a ∈ KTT.stripCols μ lam :=
  Finset.orderEmbOfFin_mem _ hn _

/-- The columns `c_0 < c_1 < ⋯ < c_{n-1}` of the components are strictly increasing. -/
theorem compCol_strictMono (μ lam : YoungDiagram) {n : ℕ}
    (hn : (KTT.stripCols μ lam).card = n) : StrictMono (compCol μ lam hn) :=
  ((KTT.stripCols μ lam).orderEmbOfFin hn).strictMono

/-- Every column that meets the strip is the column `c_a` of some component `a`. -/
theorem exists_compCol (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    {c : ℕ} (hc : c ∈ KTT.stripCols μ lam) : ∃ a, compCol μ lam hn a = c := by
  have h := Finset.range_orderEmbOfFin (KTT.stripCols μ lam) hn
  have hc' : c ∈ Set.range ((KTT.stripCols μ lam).orderEmbOfFin hn) := by
    rw [h]
    exact hc
  exact hc'

/-- `KTT.stripOrder` for any two columns: in a vertical strip, `c' < c` implies
`λ'_c ≤ μ'_{c'}`. -/
theorem colLen_le_of_lt {μ lam : YoungDiagram} (hs : KTT.IsVerticalStrip μ lam) {c' c : ℕ}
    (hcc : c' < c) : lam.colLen c ≤ μ.colLen c' := by
  by_contra hlt
  push_neg at hlt
  have h1 : (μ.colLen c', c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 hlt
  have h2 : (μ.colLen c', c') ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    exact lt_irrefl _
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  have := hs.2 (μ.colLen c')
  omega

/-- A property of the elements of `Fin (m + 1)` that does not change from `j` to `j + 1` holds
for all of them or for none. -/
theorem fin_prop_all {m : ℕ} (P : Fin (m + 1) → Prop) (h : ∀ j : Fin m, P j.castSucc ↔ P j.succ)
    (a b : Fin (m + 1)) (ha : P a) : P b := by
  have h0 : ∀ c, P c ↔ P 0 := by
    intro c
    induction c using Fin.induction with
    | zero => rfl
    | succ j ih => rw [← h j, ih]
  exact (h0 b).2 ((h0 a).1 ha)

/-! ## `ZetaTt`, `ZetaTranspose`, `ZetaHp` -/

/- Proof (source). `positivity_notes.md`, §55.1, ll. 6718--6720 (a definition there):

The zetas of T are the characters ζ^r_i = q^{γ_i} t^{−τ_i} and ζ^c_j = q^{1−γ_j} t^{ϱ_j} of 𝕋, and
M_ab(T) := ζ^r_a ζ^c_b = q^{γ_a−γ_b+1} t^{ϱ_b−τ_a}.

In TeX, in the conventions of `ZetaDefs.lean`:
$t_{ab} = \mathrm{row}_a + \mathrm{col}_b \mapsto
((c_a + 1)\varepsilon_1 + f_a \varepsilon_2) + (-c_b \varepsilon_1 - \ell_b \varepsilon_2)
= (c_a - c_b + 1)\varepsilon_1 + (f_a - \ell_b)\varepsilon_2$.

The Lean proof is this computation. -/
/-- `ZetaTt`: for all `a, b`, `zetaHom(t_ab) = (c_a - c_b + 1) ε₁ + (f_a - ℓ_b) ε₂`, the papers'
`M_ab`. -/
theorem zetaTt : ZetaTt := by
  intro μ lam n hn a b
  rw [tt, map_add, zetaHom, gHom_row, gHom_col, wt2_add]
  congr 1
  ring

/- Proof (source). `zeta_lean_proposal_check.md`, "Version 2", V2.1, row `ZetaTranspose`:

agrees, and it holds on the basis, not only on the tt a b: zetaHom (row_a) = stripHom (col_{a.rev})
= wt2 (c_a + 1) f_a and zetaHom (col_b) = stripHom (row_{b.rev}) = wt2 (−c_b) (−ℓ_b), because
`stripCol i` is `compCol i.rev`.

The Lean proof compares the two values of $t_{ab}$ and of $t_{b'a'}$, with
`stripCol b.rev = compCol b`. -/
/-- `ZetaTranspose`: `zetaHom(t_ab) = stripHom(t_{b.rev, a.rev})` for all `a, b`, where
`KTT.stripHom` indexes the components by decreasing column. -/
theorem zetaTranspose : ZetaTranspose := by
  intro μ lam n hn a b
  rw [zetaTt μ lam n hn a b, tt, map_add, KTT.stripHom, gHom_row, gHom_col, wt2_neg, wt2_add]
  simp only [KTT.stripCol, Fin.rev_rev, compCol, firstRow, lastRow]
  congr 1 <;> ring

/- Proof (source). `zeta_lean_proposal_check.md`, "Version 2", V2.1, row `ZetaHp`:

Σ_a (1, f_a − ℓ_a) − (n − 1)(1, 1) = (1, 1 − s).

In TeX, as the Lean proof goes: by `zetaTranspose`,
$\sum_a \zeta(t_{aa}) = \sum_a \mathrm{strip}(t_{a'a'}) = \sum_a \mathrm{strip}(t_{aa})$ with
$a' = n - 1 - a$, and both homomorphisms send $\beta$ to $\varepsilon_1 + \varepsilon_2$. So
$\zeta(h_p) = \mathrm{strip}(h_p)$, which is `KTT.stripHookLp`. -/
/-- `ZetaHp`: for a vertical strip of `s = |λ| - |μ|` boxes, `zetaHom(h_p) = ε₁ + (1 - s) ε₂`,
where `h_p = Σ_i t_ii - (n - 1) β` is the lower hook of the pivot. -/
theorem zetaHp : ZetaHp := by
  intro μ lam n hn hs
  rw [← KTT.stripHookLp μ lam n hn hs, hookLp, map_sub, map_sub, map_sum, map_sum, map_zsmul,
    map_zsmul]
  congr 1
  · exact Fintype.sum_equiv Fin.revPerm _ _ fun i => zetaTranspose μ lam n hn i i
  · rw [zetaHom, KTT.stripHom, gHom_bet, gHom_bet]

/-! ## `ZetaBasis` -/

/- Proof (source). `positivity_notes.md`, §55.2, ll. 6807--6813 (proof of Proposition 55.1 (c)):

(c) ⟨t_ii, λ_{i′}⟩ = [i ≥ i′] − [i > i′] = [i = i′] and ⟨t_ii, κ_j⟩ = 0;
⟨−t_{j−1,j}, κ_{j′}⟩ = [j ≥ j′] − [j − 1 ≥ j′] = [j = j′] and
⟨−t_{j−1,j}, λ_i⟩ = [j > i] − [j − 1 ≥ i] = 0. With t_ab = z^c_b − z^r_a, every t_ab is a sum of
consecutive differences, with signs, of the chain z^r_C, z^c_C, z^r_{C−1}, …, z^r_0, z^c_0, and
these differences are the t_ii and the −t_{j−1,j}. So the 2n − 1 characters span the group
of characters generated by the t_ab, of rank 2n − 1, and the pairing matrix is the
identity.

The Lean proof computes the four pairings in this way. For the last part it uses
$t_{a,j+1} = t_{a,j} + t_{j,j+1} - t_{jj}$: the set of the $b$ with $t_{ab}$ in the subgroup
generated by the $t_{ii}$ and the $t_{j,j+1}$ contains $a$, and it contains $j$ exactly when it
contains $j + 1$. -/
/-- `ZetaBasis` (Prop. 55.1 (c)): `λ_i(t_{i'i'}) = δ_{ii'}`, `λ_i(-t_{j,j+1}) = 0`,
`κ_{j+1}(t_ii) = 0`, `κ_{j+1}(-t_{j',j'+1}) = δ_{jj'}`, all the `λ_i`, `κ_{j+1}` vanish on `β`,
and every `t_ab` lies in the subgroup generated by the `t_ii` and the `t_{j,j+1}`. -/
theorem zetaBasis : ZetaBasis := by
  intro m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i'
    rw [lamCo, coHom_tt]
    split_ifs <;> omega
  · intro i j
    rw [map_neg, lamCo, coHom_tt]
    have h1 := Fin.coe_castSucc j
    have h2 := Fin.val_succ j
    simp only [Fin.le_def, Fin.lt_def]
    split_ifs <;> omega
  · intro j i
    rw [kappaCo, coHom_tt]
    ring
  · intro j j'
    rw [map_neg, kappaCo, coHom_tt]
    have h1 := Fin.coe_castSucc j'
    have h2 := Fin.val_succ j'
    have h3 := Fin.val_succ j
    simp only [Fin.le_def, Fin.ext_iff]
    split_ifs <;> omega
  · intro i
    exact coHom_bet _ _
  · intro j
    exact coHom_bet _ _
  · intro a b
    set S := AddSubgroup.closure
      (Set.range (fun i : Fin (m + 1) => tt i i) ∪
        Set.range (fun j : Fin m => tt j.castSucc j.succ)) with hS
    have hd : ∀ i, tt i i ∈ S := fun i => AddSubgroup.subset_closure (Or.inl ⟨i, rfl⟩)
    have hs : ∀ j : Fin m, tt j.castSucc j.succ ∈ S := fun j =>
      AddSubgroup.subset_closure (Or.inr ⟨j, rfl⟩)
    refine fin_prop_all (fun b => tt a b ∈ S) (fun j => ?_) a b (hd a)
    have e : tt a j.succ =
        tt a j.castSucc + (tt j.castSucc j.succ - tt j.castSucc j.castSucc) := by
      simp only [tt]
      abel
    have e' : tt a j.castSucc =
        tt a j.succ - (tt j.castSucc j.succ - tt j.castSucc j.castSucc) := by
      rw [e]
      abel
    constructor
    · intro h
      show tt a j.succ ∈ S
      rw [e]
      exact S.add_mem h (S.sub_mem (hs j) (hd j.castSucc))
    · intro h
      show tt a j.castSucc ∈ S
      rw [e']
      exact S.sub_mem h (S.sub_mem (hs j) (hd j.castSucc))

/-! ## `GapCounts` -/

/- Proof (source). `staircase.tex`, Lemma "gap counts", ll. 2946--2948 (the part of the proof for
the two displayed differences):

By Proposition~\ref{prop:rankone}, $\log_\Mt\zr_i=-z^{\mathrm r}_i$ and
$\log_\Mt\zc_j=z^{\mathrm c}_j$, so $\log_\Mt M_{ij}=t_{ij}$. The two displayed differences
follow from the definitions, with $\varrho_i-\tau_i=|V_i|-1$.

In the conventions of `ZetaDefs.lean`: by `zetaTt`,
$\zeta(t_{aa}) = \varepsilon_1 + (f_a - \ell_a)\varepsilon_2$ with $\ell_a - f_a = k_a - 1$, and
$-\zeta(t_{j,j+1}) = (c_{j+1} - c_j - 1)\varepsilon_1 - (f_j - \ell_{j+1})\varepsilon_2$.

The Lean proof is this computation. It does not use that $\lambda/\mu$ is a vertical strip. -/
/-- `GapCounts` (`staircase.tex`, Lemma 11.2): for `n = m + 1` components,
`zetaHom(t_aa) = ε₁ - (k_a - 1) ε₂` and `-zetaHom(t_{j,j+1}) = mcol_j ε₁ - (mrow_j + 1) ε₂`, that
is `M_aa = q t^{k_a - 1}` and `1/M_{j,j+1} = q^{mcol_j} t^{mrow_j + 1}`. -/
theorem gapCounts : GapCounts := by
  intro μ lam m hn
  refine ⟨fun a => ?_, fun j => ?_⟩
  · rw [zetaTt μ lam _ hn a a]
    congr 1
    · ring
    · rw [compLen]
      ring
  · rw [zetaTt μ lam _ hn, wt2_neg]
    congr 1
    · rw [mcol]
      ring
    · rw [mrow]
      ring

/-! ## `ZetaFormula` -/

/- Proof (source). `positivity_notes.md`, §55.2, ll. 6802--6805 (proof of Proposition 55.1 (b)):

(b) The triple with the positions of 𝒮_C moved by γ_0 − 1 columns and τ_C − 1 rows has the
homomorphism φ_{𝒮_C}. The positions of T are obtained from it by m^col_j moves K_j, m^row_j
moves R_j and ℓ_i moves L_i, in any order, and the changes of the positions under the
moves commute. So (b) follows from (a).

The Lean proof departs from it: it does not use the moves. In TeX: the right-hand side is the
value at $t_{ab}$ of the homomorphism
$G := G_0 + \sum_i \langle\,\cdot\,, \lambda_i\rangle\,(-(k_i - 1))\varepsilon_2
 + \sum_j \langle\,\cdot\,, \kappa_{j+1}\rangle\,(m^{\mathrm{col}}_j\varepsilon_1 - m^{\mathrm{row}}_j\varepsilon_2)$
of $\Gamma$, where $G_0(\mathrm{row}_a) = (a + 1)\varepsilon_1 - a\varepsilon_2$ and
$G_0(\mathrm{col}_b) = -b\varepsilon_1 + b\varepsilon_2$. By `zetaBasis` and `gapCounts`,
$G(t_{ii}) = \varepsilon_1 - (k_i - 1)\varepsilon_2 = \zeta(t_{ii})$ and
$G(t_{j,j+1}) = \varepsilon_2 - m^{\mathrm{col}}_j\varepsilon_1 + m^{\mathrm{row}}_j\varepsilon_2
 = \zeta(t_{j,j+1})$. The two homomorphisms agree on the subgroup generated by these elements,
which contains every $t_{ab}$ by `zetaBasis`. The hypothesis that $\lambda/\mu$ is a vertical
strip is not used. -/
/-- `ZetaFormula` (Prop. 55.1 (b)): for a vertical strip with `n = m + 1` components,
`zetaHom(t_ab) = (a - b + 1) ε₁ + (b - a) ε₂ + Σ_i λ_i(t_ab) (1 - k_i) ε₂
+ Σ_j κ_{j+1}(t_ab) (mcol_j ε₁ - mrow_j ε₂)`. -/
theorem zetaFormula : ZetaFormula := by
  intro μ lam m hn _ a b
  obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := zetaBasis m
  have h2' : ∀ (i : Fin (m + 1)) (j : Fin m), lamCo i (tt j.castSucc j.succ) = 0 := by
    intro i j
    have := h2 i j
    rwa [map_neg, neg_eq_zero] at this
  have h4' : ∀ j j' : Fin m,
      kappaCo j (tt j'.castSucc j'.succ) = -(if j = j' then 1 else 0) := by
    intro j j'
    have := h4 j j'
    rwa [map_neg, neg_eq_iff_eq_neg] at this
  let G0 : Wt (m + 1) →+ (TBasis →₀ ℤ) :=
    KTT.gHom (fun a => wt2 ((a : ℤ) + 1) (-(a : ℤ))) (fun b => wt2 (-(b : ℤ)) b) (wt2 1 1)
  let G : Wt (m + 1) →+ (TBasis →₀ ℤ) :=
    G0 + ∑ i : Fin (m + 1),
        (zmultiplesHom (TBasis →₀ ℤ) (wt2 0 (-(compLen μ lam hn i - 1)))).comp (lamCo i) +
      ∑ j : Fin m,
        (zmultiplesHom (TBasis →₀ ℤ) (wt2 (mcol μ lam hn j) (-mrow μ lam hn j))).comp (kappaCo j)
  have hG : ∀ x, G x = G0 x + ∑ i : Fin (m + 1), lamCo i x • wt2 0 (-(compLen μ lam hn i - 1)) +
      ∑ j : Fin m, kappaCo j x • wt2 (mcol μ lam hn j) (-mrow μ lam hn j) := by
    intro x
    simp only [G, AddMonoidHom.add_apply, AddMonoidHom.finset_sum_apply, AddMonoidHom.comp_apply,
      zmultiplesHom_apply]
  have hle : AddSubgroup.closure
      (Set.range (fun i : Fin (m + 1) => tt i i) ∪
        Set.range (fun j : Fin m => tt j.castSucc j.succ)) ≤
      AddMonoidHom.eqLocus (zetaHom μ lam hn) G := by
    rw [AddSubgroup.closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · show zetaHom μ lam hn (tt i i) = G (tt i i)
      rw [hG, (gapCounts μ lam m hn).1 i]
      simp only [h1, h3, zero_smul, Finset.sum_const_zero, add_zero, ite_smul, one_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [tt, map_add, gHom_row, gHom_col, wt2_add, wt2_add]
      congr 1 <;> ring
    · show zetaHom μ lam hn (tt j.castSucc j.succ) = G (tt j.castSucc j.succ)
      have hz := (gapCounts μ lam m hn).2 j
      rw [neg_eq_iff_eq_neg] at hz
      rw [hG, hz]
      simp only [h2', h4', zero_smul, Finset.sum_const_zero, add_zero, neg_smul, ite_smul,
        one_smul, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [tt, map_add, gHom_row, gHom_col, wt2_add, wt2_neg, wt2_neg, wt2_add]
      congr 1
      · simp only [Fin.coe_castSucc, Fin.val_succ]
        push_cast
        ring
      · simp only [Fin.coe_castSucc, Fin.val_succ]
        push_cast
        ring
  have hab : zetaHom μ lam hn (tt a b) = G (tt a b) := hle (h7 a b)
  rw [hab, hG]
  congr 2
  rw [tt, map_add, gHom_row, gHom_col, wt2_add]
  congr 1 <;> ring

/-! ## `ZetaInjective` -/

/- Proof (source). `positivity_notes.md`, §55.2, ll. 6815--6816 (proof of Proposition 55.1 (d),
first sentence):

(d) By (c) the gap counts are the exponents of the characters M_ii and 1/M_{j−1,j}, so the
map is injective, and its values satisfy the three conditions.

In TeX, as the Lean proof goes: if the arrays agree, then by `gapCounts` the values
$\varepsilon_1 - (k_i - 1)\varepsilon_2$ at $t_{ii}$ and
$m^{\mathrm{col}}_j\varepsilon_1 - (m^{\mathrm{row}}_j + 1)\varepsilon_2$ at $-t_{j,j+1}$ agree,
so the gap counts agree. If the gap counts agree, the right-hand sides of `zetaFormula` agree. -/
/-- `ZetaInjective` (Prop. 55.1 (d), first half): two vertical strips with the same number
`m + 1` of components have the same values `zetaHom(t_ab)` for all `a, b` exactly when they have
the same `k_a`, `mcol_j` and `mrow_j`. -/
theorem zetaInjective : ZetaInjective := by
  intro μ lam μ' lam' m hn hn' hs hs'
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_, fun j => ?_⟩
    · have e := h i i
      rw [(gapCounts μ lam m hn).1 i, (gapCounts μ' lam' m hn').1 i] at e
      have := (wt2_inj e).2
      omega
    · have e := congrArg Neg.neg (h j.castSucc j.succ)
      rw [(gapCounts μ lam m hn).2 j, (gapCounts μ' lam' m hn').2 j] at e
      exact (wt2_inj e).1
    · have e := congrArg Neg.neg (h j.castSucc j.succ)
      rw [(gapCounts μ lam m hn).2 j, (gapCounts μ' lam' m hn').2 j] at e
      have := (wt2_inj e).2
      omega
  · rintro ⟨h1, h2, h3⟩ a b
    rw [zetaFormula μ lam m hn hs a b, zetaFormula μ' lam' m hn' hs' a b]
    simp only [h1, h2, h3]

/-! ## `StripPositions` -/

/- Proof (source). `positivity_notes.md`, §55.1, ll. 6707--6710 states the positions without
proof:

Its components V_0, …, V_C are ordered by increasing column; V_i
lies in column γ_i and in the rows τ_i, …, ϱ_i. So
    1 ≤ γ_0 < γ_1 < … < γ_C,     1 ≤ τ_C ≤ ϱ_C < τ_{C−1} ≤ ϱ_{C−1} < … < τ_0 ≤ ϱ_0.

In TeX: (1) A column $c$ meets the strip exactly when $\mu'_c < \lambda'_c$, so
$f_a = \mu'_{c_a} \le \lambda'_{c_a} - 1 = \ell_a$. (2) For $c' < c$ suppose
$r := \mu'_{c'} < \lambda'_c$. Then $(r, c) \in \lambda$ and $(r, c') \notin \mu$, so
$\mu_r \le c' < c < \lambda_r$, against the definition of a vertical strip. With $c' = c_j$,
$c = c_{j+1}$ this is $\ell_{j+1} < f_j$. (3) Let $\ell_{j+1} < r < f_j$ and suppose
$\mu_r < \lambda_r$. Then the box $(r, c)$ with $c := \mu_r$ is in $\lambda/\mu$, so $c = c_i$ for
some $i$ and $\mu'_c \le r < \lambda'_c$. If $c \le c_j$ then $f_j = \mu'_{c_j} \le \mu'_c \le r$.
If $c \ge c_{j+1}$ then $r < \lambda'_c \le \lambda'_{c_{j+1}} = \ell_{j+1} + 1$. So
$c_j < c_i < c_{j+1}$, and no $i$ lies strictly between $j$ and $j + 1$. (4) If
$\mu'_c \ne \lambda'_c$ then $\mu'_c < \lambda'_c$ since $\mu \subseteq \lambda$, and $c$ meets
the strip.

The Lean proof is this one. -/
/-- `StripPositions`: for a vertical strip with `n = m + 1` components, `f_a ≤ ℓ_a`,
`ℓ_{j+1} < f_j`, every row strictly between `ℓ_{j+1}` and `f_j` has `μ_r = λ_r`, and every column
that does not meet the strip has `μ'_c = λ'_c`. -/
theorem stripPositions : StripPositions := by
  intro μ lam m hn hs
  refine ⟨fun a => ?_, fun j => ?_, fun j r h1 h2 => ?_, fun c hc => ?_⟩
  · have h := (mem_stripCols_iff μ lam _).1 (compCol_mem μ lam hn a)
    simp only [firstRow, lastRow]
    omega
  · have hlt : compCol μ lam hn j.castSucc < compCol μ lam hn j.succ :=
      compCol_strictMono μ lam hn (Fin.castSucc_lt_succ (i := j))
    have h := colLen_le_of_lt hs hlt
    have h' := (mem_stripCols_iff μ lam _).1 (compCol_mem μ lam hn j.succ)
    simp only [firstRow, lastRow]
    omega
  · by_contra hne
    have hle : μ.rowLen r ≤ lam.rowLen r := by
      by_contra hlt
      push_neg at hlt
      have h3 : (r, lam.rowLen r) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 hlt
      have h4 : (r, lam.rowLen r) ∈ lam := hs.1 h3
      rw [YoungDiagram.mem_iff_lt_rowLen] at h4
      exact lt_irrefl _ h4
    have h3 : (r, μ.rowLen r) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    have h4 : (r, μ.rowLen r) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      exact lt_irrefl _
    rw [YoungDiagram.mem_iff_lt_colLen] at h3 h4
    obtain ⟨i, hi⟩ := exists_compCol μ lam hn
      ((mem_stripCols_iff μ lam (μ.rowLen r)).2 (by omega))
    simp only [firstRow, lastRow] at h1 h2
    rw [← hi] at h3 h4
    have h5 : j.castSucc < i := by
      by_contra hge
      push_neg at hge
      have := μ.colLen_anti _ _ ((compCol_strictMono μ lam hn).monotone hge)
      omega
    have h6 : i < j.succ := by
      by_contra hge
      push_neg at hge
      have := lam.colLen_anti _ _ ((compCol_strictMono μ lam hn).monotone hge)
      omega
    have e1 := Fin.coe_castSucc j
    have e2 := Fin.val_succ j
    rw [Fin.lt_def] at h5 h6
    omega
  · have h := KTT.colLen_le_of_le hs.1 c
    rw [mem_stripCols_iff] at hc
    omega

end Zeta

end UnionCorr
