import StanleyConj.ZetaAssembly
import StanleyConj.WindowCor
import StanleyConj.GenTangentConeClass

/-!
# `ClassStrip` (zeta report, Corollary 5.2 (1)) from the germ hypotheses

This file proves that the class of the tangent cone at an L-shaped triple is the product of the
class of the tangent space, the class of `𝒫` through `stripHom` and the product of the weights of
the free factors.

**Sources.** `stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026,
called the zeta report), Corollary 5.2 (1).

`classStrip_of`: for every L-shaped triple, at `ε₁ = α`, `ε₂ = -1`,
`[TC_T] = [V_T] · [𝒫]|_{stripHom} · ∏_{w ∈ extWeights} w`, from

* `WindowGermTCw`, `KTT.HookModel`, `SchurTCw` (the three stable isomorphisms of tangent cones),
* `TCYClass` and `YnClassEq` (the class of `TC_0 Y_n`),
* `CharBalance` (defined here, proved in `ZetaCharBalance.lean`): the identity of characters
  `ch(V_T) + ch(gl_s) = ch(ℂ^{2m+s}) + ch(ℂ^{s-1}) + ch(V'_n ⊕ ℂ) + ch(ℂ^{ϱ²+2ϱn}) + (E)`,
* the proved `extWeightsTable` and `tangentSpaceKPoly` (proved in `TangentSpaceProof.lean`).

`EqCharFormula` is not used. As stated in `ZetaLink.lean` it is false: `eqChar` counts the linear
forms of the ideal of `TC_T` in the chart space `A_T`, and these include the linear equations of
`V_T` in `A_T` (`checks/zeta_chart_count.py`).

**Method.** Each of the three isomorphisms gives an equality of Hilbert functions in the grading
by `𝕋` and the total degree (`hilb_eq_of_isEquivariant`), hence an identity
`∏ (weights of the target space) · [source] = ∏ (weights of the source space) · [target]` of
classes (`class_of_hilb_eq`). The three identities and `tangentSpaceKPoly` give
`R · [TC_T] = ∏_{V_T ⊕ gl_s} w · [V_T] · [TC_0 Y_n]` with `R` the product of the weights of the
free factors and of `V'_n ⊕ ℂ`. `CharBalance` and `extWeightsTable` say that the multiset of the
weights of `V_T ⊕ gl_s` is that of `R` plus `extWeights`. The weights are refined by the total
degree, so no product vanishes, and `R` cancels before the restriction to `𝕋`.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace ClassAux

open Classical StairTC

noncomputable section

set_option linter.unusedSectionVars false

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-! ## Products of refined weights, classes from Hilbert functions, one step of the chain

`PW`, `class_of_hilb_eq`, `dropDeg`, `isEquivariant_refine`, `class_step`, `class_step_lin` are in
`GenTangentConeClass.lean` (namespace `UnionCorr`). -/

/-! ## Weights without a total-degree part -/

theorem gHom_deg {n : ℕ} (rw cw : Fin n → TBasis →₀ ℤ) (bw : TBasis →₀ ℤ)
    (hr : ∀ i, rw i TBasis.deg = 0) (hc : ∀ j, cw j TBasis.deg = 0) (hb : bw TBasis.deg = 0)
    (γ : Wt n) : KTT.gHom rw cw bw γ TBasis.deg = 0 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single b k =>
    rcases b with i | j | _ <;>
      simp [KTT.gHom, Finsupp.linearCombination_single, hr, hc, hb]

/-- The weight `wt2 a b = a ε₁ + b ε₂` has no total-degree part. -/
theorem wt2_deg (a b : ℤ) : wt2 a b TBasis.deg = 0 := by simp [wt2]

/-- The weight `cellWt c` of a box has no total-degree part. -/
theorem cellWt_deg (c : ℕ × ℕ) : cellWt c TBasis.deg = 0 := by simp [cellWt]

/-- Every value of the characters `KTT.stripHom` has no total-degree part. -/
theorem stripHom_deg (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)
    (γ : Wt n) : KTT.stripHom μ lam hn γ TBasis.deg = 0 :=
  gHom_deg _ _ _ (fun i => by simp [wt2_deg]) (fun j => wt2_deg _ _) (wt2_deg _ _) γ

/-- Every value of the weights `KTT.hookHom` of `Y_s` at `y_T` has no total-degree part. -/
theorem hookHom_deg (μ lam : YoungDiagram) {s : ℕ} (ι : Window.Skew μ lam ≃ Fin s) (γ : Wt s) :
    KTT.hookHom μ lam ι γ TBasis.deg = 0 :=
  gHom_deg _ _ _ (fun i => by simp [cellWt_deg]) (fun j => by simp [wt2_deg, cellWt_deg])
    (wt2_deg _ _) γ

/-- The weights `stairL n i` of the factor `ℂ^{n-1}` have no total-degree part. -/
theorem stairL_deg (n : ℕ) (i : Fin (n - 1)) : stairL n i TBasis.deg = 0 := by
  unfold stairL
  split_ifs <;> exact wt2_deg _ _

/-! ## Characters supported on weights without a total-degree part -/

/-- A character all of whose weights have no total-degree part. -/
def Deg0 (χ : Char) : Prop := ∀ w ∈ χ.coeff.support, w TBasis.deg = 0

/-- The sum of two characters whose weights have no total-degree part has the same property. -/
theorem Deg0.add {χ ψ : Char} (h1 : Deg0 χ) (h2 : Deg0 ψ) : Deg0 (χ + ψ) := by
  intro w hw
  rw [AddMonoidAlgebra.coeff_add] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
  exacts [h1 w h, h2 w h]

/-- If the weights of `χ` have no total-degree part, neither do those of `-χ`. -/
theorem Deg0.neg {χ : Char} (h1 : Deg0 χ) : Deg0 (-χ) := by
  intro w hw
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hw
  exact h1 w hw

/-- The difference of two characters whose weights have no total-degree part has the same
property. -/
theorem Deg0.sub {χ ψ : Char} (h1 : Deg0 χ) (h2 : Deg0 ψ) : Deg0 (χ - ψ) := by
  rw [sub_eq_add_neg]
  exact h1.add h2.neg

/-- The product of two characters whose weights have no total-degree part has the same
property. -/
theorem Deg0.mul {χ ψ : Char} (h1 : Deg0 χ) (h2 : Deg0 ψ) : Deg0 (χ * ψ) := by
  intro w hw
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset χ ψ hw)
  rw [Finsupp.add_apply, h1 a ha, h2 b hb, add_zero]

/-- The character `e^w` of a weight `w` with no total-degree part satisfies `Deg0`. -/
theorem deg0_ex {w : TBasis →₀ ℤ} (h : w TBasis.deg = 0) : Deg0 (ex w) := by
  intro w' hw'
  have := Finsupp.support_single_subset hw'
  rw [Finset.mem_singleton] at this
  rw [this, h]

theorem deg0_sum {ι : Type*} (S : Finset ι) (f : ι → Char) (h : ∀ i ∈ S, Deg0 (f i)) :
    Deg0 (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    intro w hw
    simp at hw
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The character `Q_S = Σ_{b ∈ S} e^{cellWt b}` of a set of boxes satisfies `Deg0`. -/
theorem deg0_qChar (S : Finset (ℕ × ℕ)) : Deg0 (qChar S) :=
  deg0_sum _ _ fun c _ => deg0_ex (cellWt_deg c)

/-- If the weights of `χ` have no total-degree part, neither do those of `conj χ` (all weights
negated). -/
theorem deg0_conj {χ : Char} (h : Deg0 χ) : Deg0 (conj χ) := by
  intro w hw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
  rw [Finsupp.neg_apply, h a ha, neg_zero]

/-- The coefficient of `e^a` in the character of a multiset of weights is the multiplicity. -/
theorem char_apply (M : Multiset (TBasis →₀ ℤ)) (a : TBasis →₀ ℤ) :
    ((M.map ex).sum : Char).coeff a = M.count a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons w M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih,
      Multiset.count_cons]
    by_cases h : a = w
    · subst h
      simp [ex, add_comm]
    · simp [ex, h, Finsupp.single_apply, Ne.symm h]

/-- A multiset of weights is determined by its character. -/
theorem multiset_eq_of_char {M N : Multiset (TBasis →₀ ℤ)}
    (h : ((M.map ex).sum : Char) = (N.map ex).sum) : M = N := by
  ext a
  have := congrArg (fun χ : Char => χ.coeff a) h
  simp only [char_apply] at this
  exact_mod_cast this

/-- The sum `Σ_x e^{f x}` over a finite type is the character of the multiset of the weights
`f x`. -/
theorem sum_ex_eq {ι : Type*} [Fintype ι] (f : ι → TBasis →₀ ℤ) :
    ∑ x, ex (f x) = (((Finset.univ : Finset ι).val.map f).map ex).sum := by
  rw [Multiset.map_map]
  rfl

/-- The weights of a family with a character without total-degree parts have none. -/
theorem deg_of_char {ι : Type*} [Fintype ι] (f : ι → TBasis →₀ ℤ) (χ : Char)
    (h : ∑ x, ex (f x) = χ) (hχ : Deg0 χ) (j : ι) : f j TBasis.deg = 0 := by
  apply hχ
  rw [← h, Finsupp.mem_support_iff, sum_ex_eq, char_apply]
  have : f j ∈ (Finset.univ : Finset ι).val.map f :=
    Multiset.mem_map_of_mem f (Finset.mem_univ_val j)
  exact_mod_cast (Multiset.count_pos.mpr this).ne'

/-! ## The tangent cone of `Y_s × ℂ^d` at a point `(q, 0)` -/

/-- The tangent cone of `Y_s × ℂ^d` at the point `(q, 0)` has the ideal `tangentConeIdeal` of the
ideal of `Y_s` translated by `q` and extended to the coordinates of `Y_s × ℂ^d`. -/
theorem tcAt_YLideal (s d : ℕ) (q : YCoord s → ℂ) :
    tcAt (YLideal s d) (Sum.elim q 0) =
      tangentConeIdeal (((Yideal s).map (Window.transl q)).map (rename Sum.inl)) := by
  unfold tcAt YLideal
  congr 1
  rw [Ideal.map_mapₐ, Ideal.map_mapₐ]
  congr 1
  apply MvPolynomial.algHom_ext
  intro m
  simp [Window.transl]

/-! ## Products over multisets of weights -/

/-- The product of the weights of a multiset, refined by the total degree. -/
def PM (M : Multiset (TBasis →₀ ℤ)) : MvPolynomial TBasis ℚ :=
  (M.map fun w => lin (addDeg w)).prod

theorem PM_add (M N : Multiset (TBasis →₀ ℤ)) : PM (M + N) = PM M * PM N := by
  rw [PM, Multiset.map_add, Multiset.prod_add]
  rfl

theorem PW_eq_PM (w : σ → TBasis →₀ ℤ) : PW w = PM ((Finset.univ : Finset σ).val.map w) := by
  rw [PM, Multiset.map_map]
  rfl

theorem evalJack_PM (M : Multiset (TBasis →₀ ℤ)) :
    evalJack (PM M) = (M.map fun w => evalJack (lin w)).prod := by
  rw [PM, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  simp [evalJack_lin, addDeg]

end

end ClassAux

open ClassAux StairTC Classical in
/-- **The balance of characters** (zeta report, proof of Theorem 5.1, Step 1, ll. 483--502: the
five facts and "(E) follows by substitution"; proved as `Balance.charBalance`,
`ZetaCharBalance.lean`). For an L-shaped triple, the character of `V_T ⊕ gl_s` is the sum of the
characters of
the free factor `ℂ^{2m+s}` of `WindowGermTCw`, of the free factor `ℂ^{s-1}` of `KTT.HookModel`
(`stairL`), of `V'_n ⊕ ℂ` through `stripHom`, of the free factor `ℂ^{ϱ²+2ϱn}` of `SchurTCw`, and
of formula (E). It is an identity of Laurent polynomials in `u`, `v` that involves no variety: it
follows from `ch(T_ρ) = conj Q_ρ + uv Q_ρ - (1-u)(1-v) Q_ρ conj Q_ρ` for `ρ = μ, λ` (fact 4,
`window_germ_algebraic.tex`, Appendix A), the tangent weights of `(2, 1^k)` (fact 5) and the
weights of `V'_n ⊕ ℂ`. Checked exactly at the 358 L-shaped triples with `|λ| ≤ 12`
(`checks/zeta_char_balance.py`). -/
def CharBalance : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n), LShaped μ lam k →
    ((vtWts μ (hook21 k) lam).map ex).sum +
        ∑ p : Window.Skew μ lam × Window.Skew μ lam, ex (Window.glWt μ lam p) =
      (tanChar μ + (1 - (1 - ex (wt2 1 0)) * (1 - ex (wt2 0 1)) * qChar μ.cells) *
          conj (qChar (lam.cells \ μ.cells))) +
        ∑ i : Fin (k + 2 - 1), ex (stairL (k + 2) i) +
        ∑ m : YCoord n, ex (KTT.stripHom μ lam hn (wY m)) +
        ex (wt2 0 1) * (qChar (lam.cells \ μ.cells) * conj (qChar (lam.cells \ μ.cells))
          - qChar (lastBoxes μ lam hn) * conj (qChar (firstBoxes μ lam hn))) +
        formulaE μ lam hn k

open ClassAux StairTC Classical in
/- Proof (source). `zeta_symmetry_report.md`, Corollary 5.2 (1), l. 436, and Theorem 6.1, l. 589,
copied:

1. [TC_T] = [TC_0 Y_n]_{φ_T} · ∏_{w ∈ E_T} w, and at ε₁ = α, ε₂ = −1 the product of the w is
   (−1)^{n_L} F^J_T O^J, with n_L the number of lower hooks among the 2N − n² − 1 hooks of F_T · O.

           = (−1)^N [TC_0 Y_n]_{φ_T} · ∏_{w ∈ E_T} w            [KTT Theorem 2.3 (iii); T_{I_T}𝔏 has the equations E_T]

The report gives no further proof of (1). The Lean proof is the following, in the chart space and
in the grading by $\mathbb T$ and the total degree $d$ (every weight $w$ below is $w+d$, so no
linear form $w+d$ is $0$). It departs from the report in that it does not use the linear forms of
the ideal of $TC_T$ (`EqCharFormula`) nor "the class of a cone in a subspace": the free factors
are cancelled as products of weights.

For a cone $C\subset\mathbb C^\sigma$ write $[C]$ for its class and
$\Pi_\sigma=\prod_{v\in\sigma}(w_v+d)$. If the coordinate rings of two cones
$C\subset\mathbb C^\sigma$, $C'\subset\mathbb C^\tau$ are isomorphic by a map that sends each
coordinate to a form of the same weight and degree, the Hilbert functions agree, so
$\Pi_\tau\cdot\mathcal K(C)=\Pi_\sigma\cdot\mathcal K(C')$ and
$\Pi_\tau[C]=\Pi_\sigma[C']$ (`class_of_hilb_eq`); a free factor $\mathbb C^\delta$ of $C'$ does
not change $[C']$ (`kPoly_map_rename_inl`). A linear $\mathbb T$-equivariant isomorphism onto a
$\mathbb T$-stable cone is of this kind (`isEquivariant_refine`). The three hypotheses give
$$\Pi_{\mathcal A}\Pi_{L}\,[TC_T]=\Pi_{A_T}\Pi_{\mathfrak{gl}_s}\,[TC_{a_T}\mathcal A_s],\qquad
\Pi_{Y_s}\Pi_{\mathbb C^{s-1}}\,[TC_{a_T}\mathcal A_s]=\Pi_{\mathcal A}\,[TC_{y_T}Y_s],\qquad
\Pi_{Y_n}\Pi_{L'}\,[TC_{y_T}Y_s]=\Pi_{Y_s}\,[TC_0Y_n],$$
(`WindowGermTCw`, `KTT.HookModel` with
$TC_{(y_T,0)}(Y_s\times\mathbb C^{s-1})=TC_{y_T}Y_s\times\mathbb C^{s-1}$, `SchurTCw`), and
$\Pi_{A_T}=\Pi_{V_T}[V_T]$ (`tangentSpaceKPoly`, cited). Hence
$$\Pi_{\mathcal A}\Pi_{Y_s}\cdot\Pi_L\Pi_{\mathbb C^{s-1}}\Pi_{Y_n}\Pi_{L'}\,[TC_T]
=\Pi_{\mathcal A}\Pi_{Y_s}\cdot\Pi_{V_T}\Pi_{\mathfrak{gl}_s}\,[V_T]\,[TC_0Y_n].$$
By `CharBalance`, the characters of $L$ and $L'$, and `extWeightsTable`, the multiset of the
weights of $V_T\oplus\mathfrak{gl}_s$ is that of
$L\oplus\mathbb C^{s-1}\oplus(V'_n\oplus\mathbb C)\oplus L'$ plus `extWeights` (a multiset of
weights is determined by its character, `multiset_eq_of_char`). So
$\Pi_{V_T}\Pi_{\mathfrak{gl}_s}=\Pi_L\Pi_{\mathbb C^{s-1}}\Pi_{Y_n}\Pi_{L'}\prod_{w\in E}(w+d)$,
and cancelling the nonzero products gives
$[TC_T]=\prod_{w\in E}(w+d)\cdot[V_T]\cdot[TC_0Y_n]$. At $d=0$, $\varepsilon_1=\alpha$,
$\varepsilon_2=-1$, with `TCYClass` and `YnClassEq`, this is `ClassStrip`. -/
/-- **Corollary 5.2 (1)** of the zeta report (`ClassStrip`) from `WindowGermTCw`,
`KTT.HookModel`, `SchurTCw`, `TCYClass`, `YnClassEq n` for `n ≥ 3`, and `CharBalance`: for every
L-shaped triple, at `ε₁ = α`, `ε₂ = -1`, `[TC_T] = [V_T] · [𝒫]|_{stripHom} · ∏_{w ∈ extWeights} w`
in the chart space. -/
theorem classStrip_of (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw) (hTC : TCYClass)
    (hY : ∀ n, 3 ≤ n → YnClassEq n) (hB : CharBalance) : ClassStrip := by
  intro μ lam k n hn hL
  obtain ⟨hs, hsize, h3⟩ := id hL
  have hn3 : 3 ≤ n := hn ▸ h3
  have hsizeν : lam.size = μ.size + (hook21 k).size := by rw [Hook21.hook21_size_eq]; exact hsize
  have hcard : Fintype.card (Window.Skew μ lam) = k + 2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hs.1)]
    show lam.size - μ.size = k + 2
    omega
  let ι : Window.Skew μ lam ≃ Fin (k + 2) := Fintype.equivFinOfCardEq hcard
  obtain ⟨LW, eW, hLW0, hLWch, heW⟩ := hW μ (hook21 k) lam hs.1 hsizeν
  obtain ⟨eM, hlM, heM⟩ := hM μ lam k hs.1 hsize ι
  obtain ⟨LS, eS, hlS, hLSch, heS⟩ := hS μ lam k n hn (by omega) hs hsize ι
  -- the weights have no total-degree part
  have hstrip0 : ∀ m : YCoord n, KTT.stripHom μ lam hn (wY m) TBasis.deg = 0 :=
    fun m => stripHom_deg μ lam hn _
  have hhook0 : ∀ m : YCoord (k + 2), KTT.hookHom μ lam ι (wY m) TBasis.deg = 0 :=
    fun m => hookHom_deg μ lam ι _
  have hLS0 : ∀ j, LS j TBasis.deg = 0 :=
    deg_of_char LS _ hLSch ((deg0_ex (wt2_deg 0 1)).mul
      (((deg0_qChar _).mul (deg0_conj (deg0_qChar _))).sub
        ((deg0_qChar _).mul (deg0_conj (deg0_qChar _)))))
  have hT0 : ∀ v, Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam) v TBasis.deg = 0 := by
    rintro (v | p)
    · exact wT_deg _ _ _ v
    · exact Window.glWt_deg μ lam p
  -- the three steps
  obtain ⟨hIS, hclS⟩ := class_step_lin (fun m => KTT.hookHom μ lam ι (wY m))
    (fun m => KTT.stripHom μ lam hn (wY m)) LS hhook0 hstrip0 hLS0
    (tcAt (Yideal (k + 2)) (KTT.yPtY μ lam ι)) (Yideal n)
    (isHomogeneousIdeal_tangentConeIdeal _ _ hstrip0 _
      (isHomogeneousIdeal_comp wY (KTT.stripHom μ lam hn) (Yideal n) (Yideal_homogeneous n)))
    _ rfl eS hlS heS
  obtain ⟨-, hclH⟩ := class_step_lin (Window.wA μ (hook21 k) lam)
    (fun m => KTT.hookHom μ lam ι (wY m)) (stairL (k + 2)) (Window.wA_deg μ (hook21 k) lam) hhook0
    (stairL_deg (k + 2))
    (tangentConeIdeal (Window.Aideal μ (hook21 k) lam))
    ((Yideal (k + 2)).map (Window.transl (KTT.yPtY μ lam ι))) hIS
    _ (tcAt_YLideal (k + 2) (k + 2 - 1) (KTT.yPtY μ lam ι)) eM hlM heM
  obtain ⟨hIW, hclW⟩ := class_step (Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam))
    (Window.wA μ (hook21 k) lam) LW hT0 (Window.wA_deg μ (hook21 k) lam) hLW0
    _ (Window.Aideal μ (hook21 k) lam) (Window.TCA_homogeneous μ (hook21 k) lam) _ rfl eW heW
  -- the class of `TC_T × gl_s` is `classTC`
  have hσ' : refineW TBasis.deg (Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam)) =
      Sum.elim (wT' μ (hook21 k) lam) (refineW TBasis.deg (Window.glWt μ lam)) := by
    funext v; rcases v with v | p <;> rfl
  have hU : IsHomogeneousIdeal (wT' μ (hook21 k) lam)
      (tangentConeIdeal (unionIdeal μ (hook21 k) lam)) := by
    rw [tangentConeIdeal_map_rename_inl] at hIW
    have h2 := KPolyFinite.isHomogeneousIdeal_comap_rename Sum.inl _ _ hIW
    rw [Window.comap_map_rename_inl] at h2
    exact h2
  have hmT : mdeg (refineW TBasis.deg (Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam)))
      (tangentConeIdeal ((unionIdeal μ (hook21 k) lam).map (rename Sum.inl))) =
      classTC μ (hook21 k) lam := by
    rw [tangentConeIdeal_map_rename_inl, hσ', mdeg_eq_mdegF,
      kPoly_map_rename_inl _ _ (Window.wT'_glWt_positive μ (hook21 k) lam) _ hU]
    rfl
  rw [hmT, PW_sum] at hclW
  -- `∏_{A_T} w = ∏_{V_T} w · [V_T]`
  have hVT : ∀ v ∈ (vtWts μ (hook21 k) lam).map addDeg, v ≠ 0 := by
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hv
    exact addDeg_ne_zero _ (vtWts_mem μ (hook21 k) lam γ hγ).1
  have hV := congrArg mdegF (tangentSpaceKPoly μ (hook21 k) lam)
  rw [mdegF_altSumM _ hVT _ (kTS_finite _ _ _),
    mdegF_altSumM _ (wT'_ne_zero _ _ _) _ delta0_support_finite, mdegF_delta0, mul_one] at hV
  have hT : PW (wT μ (hook21 k) lam) =
      PM (vtWts μ (hook21 k) lam) * classTS μ (hook21 k) lam := by
    rw [PW_eq, PM]
    rw [Multiset.map_map] at hV
    exact hV.symm
  -- the balance of the weights
  have hbalM : vtWts μ (hook21 k) lam +
        (Finset.univ : Finset (Window.Skew μ lam × Window.Skew μ lam)).val.map (Window.glWt μ lam) =
      (Finset.univ : Finset (Fin (2 * μ.size + (hook21 k).size))).val.map LW +
        (Finset.univ : Finset (Fin (k + 2 - 1))).val.map (stairL (k + 2)) +
        (Finset.univ : Finset (YCoord n)).val.map (fun m => KTT.stripHom μ lam hn (wY m)) +
        (Finset.univ : Finset (Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n))).val.map LS +
        extWeights μ lam hn k := by
    apply multiset_eq_of_char
    simp only [Multiset.map_add, Multiset.sum_add, ← sum_ex_eq]
    rw [hB μ lam k n hn hL, hLWch, hLSch, extWeightsTable μ lam k n hn hL]
  have hbal : PM (vtWts μ (hook21 k) lam) * PW (Window.glWt μ lam) =
      PW LW * PW (stairL (k + 2)) * PW (fun m => KTT.stripHom μ lam hn (wY m)) * PW LS *
        PM (extWeights μ lam hn k) := by
    simp only [PW_eq_PM, ← PM_add]
    rw [hbalM]
  -- cancellation
  have hR : PW (Window.wA μ (hook21 k) lam) * PW (fun m => KTT.hookHom μ lam ι (wY m)) *
      (PW LW * PW (stairL (k + 2)) * PW (fun m => KTT.stripHom μ lam hn (wY m)) * PW LS) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (PW_ne_zero _ (Window.wA_deg μ (hook21 k) lam))
        (PW_ne_zero _ hhook0))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (PW_ne_zero _ hLW0) (PW_ne_zero _ (stairL_deg _)))
        (PW_ne_zero _ hstrip0)) (PW_ne_zero _ hLS0))
  have hfin : classTC μ (hook21 k) lam =
      PM (extWeights μ lam hn k) * classTS μ (hook21 k) lam *
        mdeg (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
          (tangentConeIdeal (Yideal n)) := by
    apply mul_left_cancel₀ hR
    rw [hT] at hclW
    unfold tcAt at hclS
    linear_combination
      (PW (stairL (k + 2)) * PW (fun m => KTT.stripHom μ lam hn (wY m)) * PW LS *
        PW (fun m => KTT.hookHom μ lam ι (wY m))) * hclW +
      (PW (fun m => KTT.stripHom μ lam hn (wY m)) * PW LS *
        (PM (vtWts μ (hook21 k) lam) * classTS μ (hook21 k) lam) *
        PW (Window.glWt μ lam)) * hclH +
      (PM (vtWts μ (hook21 k) lam) * classTS μ (hook21 k) lam * PW (Window.glWt μ lam) *
        PW (Window.wA μ (hook21 k) lam)) * hclS +
      (classTS μ (hook21 k) lam * PW (Window.wA μ (hook21 k) lam) *
        PW (fun m => KTT.hookHom μ lam ι (wY m)) *
        mdeg (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
          (tangentConeIdeal (Yideal n))) * hbal
  rw [hfin, map_mul, map_mul, evalJack_PM, evalJack_eq_projT (mdeg _ _),
    hTC n hn3 (hY n hn3) (KTT.stripHom μ lam hn) (stripHom_deg μ lam hn), ← evalJack_eq_projT]
  ring

/-! ## The chain -/

/-- **Theorem 6.1 of the zeta report from the hypotheses**: `JackLink`
(`g_T = F^J_T · O^J · P_C` at every L-shaped triple) follows from `WindowGermTCw`,
`KTT.HookModel`, `SchurTCw`, `TCYClass`, `YnClassEq n` for `n ≥ 3`, and `CharBalance`. -/
theorem jackLink_of (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw) (hTC : TCYClass)
    (hY : ∀ n, 3 ≤ n → YnClassEq n) (hB : CharBalance) : JackLink :=
  jackLink_of_classStrip (classStrip_of hW hM hS hTC hY hB)

/-- **Jack windowing for the family from the hypotheses**: `JackWindowing`
(`g_T = F^J_T · coreJ_m(ζ_T)` at every L-shaped triple with `n = m + 1` strip columns, where
`coreJ` is the core coefficient `[g_{T'}]` of `ZetaLink.lean` and `ζ_T = zetaHom`) follows from
`WindowGermTCw`, `KTT.HookModel`, `SchurTCw`, `TCYClass`, `YnClassEq n` for `n ≥ 3`, and
`CharBalance`. -/
theorem jackWindowing_of (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw)
    (hTC : TCYClass) (hY : ∀ n, 3 ≤ n → YnClassEq n) (hB : CharBalance) : JackWindowing :=
  jackWindowing_of_jackLink (jackLink_of hW hM hS hTC hY hB)

/- Proof (source). The chain `classStrip_of` (Corollary 5.2 (1)), `jackLink_of_classStrip`
(Theorem 6.1), `stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link`; the proofs
are above each of these. In TeX:
$[TC_T]=[V_T]\,[\mathcal P]\big|_{\mathrm{strip}_T}\prod_{w\in E_T}w$, hence
$g_T=F^J_T\,O^J\,P_C(T)$, hence $g_T\in\mathbb N[\alpha]$. `EqCharFormula`, `KTT.VertexCone` and
`TCYNoLinear` are not used. -/
/-- **Stanley's Conjecture 8.3 at the L-shaped triples, from the hypotheses**: the three germ
statements `WindowGermTCw`, `KTT.HookModel`, `SchurTCw`, the class of `TC_0 Y_n` (`TCYClass`,
`YnClassEq`), and the identity of characters `CharBalance`. Cited inputs: those of `unionJack`,
`tangentSpaceKPoly`, and those of `Geo.PC_nonneg`. -/
theorem stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_all_inputs
    (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw) (hTC : TCYClass)
    (hY : ∀ n, 3 ≤ n → YnClassEq n) (hB : CharBalance) :
    stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples :=
  stanley1989_conj_8_3_nonnegativity_at_l_shaped_triples_of_jack_link
    (jackLink_of hW hM hS hTC hY hB)

end Zeta

end UnionCorr
