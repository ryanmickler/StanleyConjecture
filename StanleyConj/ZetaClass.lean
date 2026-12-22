import StanleyConj.ZetaAssembly
import StanleyConj.WindowCor
import StanleyConj.GenTangentConeClass
import StanleyConj.GenLinearCone
import StanleyConj.SmoothIsotropic

/-!
# The chain of tangent-cone isomorphisms at an L-shaped triple, and `ClassStrip`

This file composes the three isomorphisms of tangent cones at an L-shaped triple (`lShapedChain`),
deduces the `K`-polynomial of the tangent cone (`altSumM_kTC_eq`), and proves that its class is the
product of the class of the tangent space, the class of `𝒫` through `stripHom` and the product of
the weights `extWeights` (`ClassStrip`, zeta report, Corollary 5.2 (1)).

**Sources.** `stanley/hidden_structure_2/zeta_symmetry_report.md` (ours, report of 8 December 2026,
called the zeta report), Corollary 5.2 (1).

* `lShapedChain`: graded maps between the ring of `TC_T × 𝔤𝔩_s` and the ring of `TC_0 Y_n × F`,
  with `F` an affine space, and the balance of the weights. The case of the core is `coreChain`
  (`Hook21CoreChain.lean`).
* `altSumM_kTC_eq`: `∏_{V_T} (1 - e^v) 𝒦(TC_T) = ∏_E (1 - e^v) ∏_{A_T} (1 - e^v) 𝒦(TC_0 Y_n)`, with
  `E` the multiset `extWeights` and `A_T` the coordinates of the chart. Its value at `u = q`,
  `v = 1/t` is `kClassStrip` (`Hook21MacKChain.lean`).
* `classStrip_of`: at `ε₁ = α`, `ε₂ = -1`,
  `[TC_T] = [V_T] · [𝒫]|_{stripHom} · ∏_{w ∈ extWeights} w`.

The inputs are

* `WindowGermTCw`, `KTT.HookModel`, `SchurTCw` (the three stable isomorphisms of tangent cones),
* `TCYClass` and `YnClassEq` (the class of `TC_0 Y_n`),
* `CharBalance` (defined here, proved in `ZetaCharBalance.lean`): the identity of characters
  `ch(V_T) + ch(gl_s) = ch(ℂ^{2m+s}) + ch(ℂ^{s-1}) + ch(V'_n ⊕ ℂ) + ch(ℂ^{ϱ²+2ϱn}) + (E)`,
* the proved `extWeightsTable` and `tangentSpaceKPoly` (proved in `TangentSpaceProof.lean`).

`EqCharFormula` is not used. As stated in `ZetaLink.lean` it is false: `eqChar` counts the linear
forms of the ideal of `TC_T` in the chart space `A_T`, and these include the linear equations of
`V_T` in `A_T` (`checks/zeta_chart_count.py`).

**Method.** The three isomorphisms are composed as pairs of graded maps (`GrMaps`,
`GenGrMaps.lean`), which extend by free coordinates. The composite gives one equality of Hilbert
functions in the grading by `𝕋` and the total degree (`GrMaps.hilb_eq`), hence one identity of
`K`-polynomials (`kclass_of_hilb_eq`). `CharBalance` and `extWeightsTable` say that the multiset of
the weights of `V_T ⊕ 𝔤𝔩_s` is that of `V'_n ⊕ ℂ ⊕ F` plus `extWeights`. The weights are refined by
the total degree, so none is `0`, and the common factors cancel (`Isotropic.altSumM_injective`)
before the restriction to `𝕋`. The class is the lowest term of the `K`-polynomial (`mdegF`).
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace ClassAux

open Classical StairTC

noncomputable section

set_option linter.unusedSectionVars false

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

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

/-! ## The chain of isomorphisms -/

section Chain

open Classical StairTC ClassAux

/-- Weights with no total-degree part refine to nonzero weights. -/
theorem refineW_ne_zero' {σ : Type*} {w : σ → TBasis →₀ ℤ} (h : ∀ v, w v TBasis.deg = 0) :
    ∀ v, refineW TBasis.deg w v ≠ 0 :=
  Window.refineW_ne_zero w h

/-- Refining weights by the total degree is composing with `addDeg`. -/
theorem addDeg_comp {σ : Type*} (w : σ → TBasis →₀ ℤ) : addDeg ∘ w = refineW TBasis.deg w := rfl

/-- The refinement of `Sum.elim` is the `Sum.elim` of the refinements. -/
theorem refineW_sumElim {α β : Type*} (wa : α → TBasis →₀ ℤ) (wb : β → TBasis →₀ ℤ) :
    refineW TBasis.deg (Sum.elim wa wb) =
      Sum.elim (refineW TBasis.deg wa) (refineW TBasis.deg wb) := by
  funext v; rcases v with v | v <;> rfl

/-- **The chain at an L-shaped triple.** Let `T = (μ, (2, 1^k); λ)` be L-shaped with `n` strip
columns. There are free coordinates `F` with weights of total degree `1`, and graded maps, inverse
to each other modulo the ideals, between the ring of `TC_T` times the free coordinates of `𝔤𝔩_s`
and the ring of `TC_0 Y_n` times the free coordinates `F`. The torus acts on `TC_0 Y_n` through
`stripHom`, and all weights are refined by the total degree. The weights balance: those of the
tangent space `V_T` and of `𝔤𝔩_s` are those of `Y_n`, of `F` and of `extWeights`.

The maps compose the window germ theorem (`hW`), Lemma 2.1 (`hM`) and Lemma 2.2 (`hS`) of
`ktt_tangent_cones_note.tex` (ours, unpublished, version of 8 December 2026). `F` is the sum of
their free factors. The balance is `CharBalance` (`hB`) with `extWeightsTable`. The four hypotheses
are proved downstream (`WGA.windowGermTCw`, `KTT.hookModel`, `schurTCw`, `Balance.charBalance`). -/
theorem lShapedChain (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw)
    (hB : CharBalance) (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n)
    (hL : LShaped μ lam k) :
    ∃ (F : Type) (_ : Fintype F) (_ : DecidableEq F) (wF : F → TBasis →₀ ℤ),
      (∀ f, wF f TBasis.deg = 1) ∧
      (vtWts μ (hook21 k) lam).map addDeg +
          Finset.univ.val.map (refineW TBasis.deg (Window.glWt μ lam)) =
        Finset.univ.val.map (refineW TBasis.deg (fun y => KTT.stripHom μ lam hn (wY y))) +
          Finset.univ.val.map wF + (extWeights μ lam hn k).map addDeg ∧
      Nonempty (GrMaps
        (Sum.elim (refineW TBasis.deg (wT μ (hook21 k) lam))
          (refineW TBasis.deg (Window.glWt μ lam)))
        (Sum.elim (refineW TBasis.deg (fun y => KTT.stripHom μ lam hn (wY y))) wF)
        ((tangentConeIdeal (unionIdeal μ (hook21 k) lam)).map (rename Sum.inl))
        ((tangentConeIdeal (Yideal n)).map (rename (Sum.inl : YCoord n → YCoord n ⊕ F)))) := by
  obtain ⟨hs, hsize, h3⟩ := id hL
  let ν := hook21 k
  have hsizeν : lam.size = μ.size + ν.size := by rw [Hook21.hook21_size_eq]; exact hsize
  have hcard : Fintype.card (Window.Skew μ lam) = k + 2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hs.1)]
    show lam.size - μ.size = k + 2
    omega
  let ι : Window.Skew μ lam ≃ Fin (k + 2) := Fintype.equivFinOfCardEq hcard
  let P := (GrMaps.ofEq (wσ := Sum.elim (refineW TBasis.deg (wT μ ν lam))
      (refineW TBasis.deg (Window.glWt μ lam)))
      (tangentConeIdeal_map_rename_inl (unionIdeal μ ν lam)).symm).castW rfl
      (refineW_sumElim (wT μ ν lam) (Window.glWt μ lam)).symm
  -- the window germ theorem
  obtain ⟨LW, eW, hLW0, hLWch, heW⟩ := hW μ ν lam hs.1 hsizeν
  have hT0 : ∀ v, Sum.elim (wT μ ν lam) (Window.glWt μ lam) v TBasis.deg = 0 := by
    rintro (v | p)
    · exact wT_deg _ _ _ v
    · exact Window.glWt_deg μ lam p
  have hW0 : ∀ v, Sum.elim (Window.wA μ ν lam) LW v TBasis.deg = 0 := by
    rintro (v | v)
    · exact Window.wA_deg μ ν lam v
    · exact hLW0 v
  have hJW : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim (Window.wA μ ν lam) LW))
      (tangentConeIdeal ((Window.Aideal μ ν lam).map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, refineW_sumElim]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ (Window.TCA_homogeneous μ ν lam)
  let W := (((GrMaps.nonempty_of_equiv (refineW_ne_zero' hT0) (refineW_ne_zero' hW0) hJW eW
    heW).some).trans (GrMaps.ofEq (tangentConeIdeal_map_rename_inl _))).castW rfl
      (refineW_sumElim _ _)
  -- Lemma 2.2
  obtain ⟨LS, eS, hlS, hLSch, heS⟩ := hS μ lam k n hn (by omega) hs hsize ι
  have hstrip0 : ∀ y : YCoord n, KTT.stripHom μ lam hn (wY y) TBasis.deg = 0 :=
    fun y => stripHom_deg μ lam hn _
  have hhook0 : ∀ y : YCoord (k + 2), KTT.hookHom μ lam ι (wY y) TBasis.deg = 0 :=
    fun y => hookHom_deg μ lam ι _
  have hLS0 : ∀ j, LS j TBasis.deg = 0 :=
    deg_of_char LS _ hLSch ((deg0_ex (wt2_deg 0 1)).mul
      (((deg0_qChar _).mul (deg0_conj (deg0_qChar _))).sub
        ((deg0_qChar _).mul (deg0_conj (deg0_qChar _)))))
  have hYS : IsHomogeneousIdeal (refineW TBasis.deg (fun y => KTT.stripHom μ lam hn (wY y)))
      (tangentConeIdeal (Yideal n)) :=
    isHomogeneousIdeal_tangentConeIdeal _ _ hstrip0 _
      (isHomogeneousIdeal_comp wY (KTT.stripHom μ lam hn) (Yideal n) (Yideal_homogeneous _))
  have hSd0 : ∀ v, wYL (KTT.stripHom μ lam hn) LS v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hstrip0 v, hLS0 v]
  have hJSr : IsHomogeneousIdeal (refineW TBasis.deg (wYL (KTT.stripHom μ lam hn) LS))
      (tangentConeIdeal (YLideal n _)) := by
    rw [YLideal, tangentConeIdeal_map_rename_inl, wYL, refineW_sumElim]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hYS
  have heS' := isEquivariant_refine _ _ (isHomogeneousIdeal_of_refine _ hSd0 _ hJSr) eS hlS heS
  have hIS := (StairTC.exists_maps_of_equiv _ _ (refineW_ne_zero' hhook0)
    (refineW_ne_zero' hSd0) _ _ hJSr eS heS').1
  let S := (((GrMaps.nonempty_of_equiv (refineW_ne_zero' hhook0) (refineW_ne_zero' hSd0) hJSr eS
    heS').some).trans (GrMaps.ofEq (by rw [YLideal, tangentConeIdeal_map_rename_inl]))).castW rfl
      (by rw [wYL, refineW_sumElim])
  -- Lemma 2.1
  obtain ⟨eM, hlM, heM⟩ := hM μ lam k hs.1 hsize ι
  have hMd0 : ∀ v, wYL (KTT.hookHom μ lam ι) (stairL (k + 2)) v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hhook0 v, stairL_deg _ v]
  have htc : tcAt (YLideal (k + 2) (k + 2 - 1)) (KTT.yPt μ lam ι) =
      (tcAt (Yideal (k + 2)) (KTT.yPtY μ lam ι)).map (rename Sum.inl) := by
    rw [KTT.yPt, tcAt_YLideal, tangentConeIdeal_map_rename_inl]
    rfl
  have hJMr : IsHomogeneousIdeal (refineW TBasis.deg (wYL (KTT.hookHom μ lam ι) (stairL _)))
      (tcAt (YLideal (k + 2) (k + 2 - 1)) (KTT.yPt μ lam ι)) := by
    rw [htc, wYL, refineW_sumElim]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hIS
  have heM' := isEquivariant_refine _ _ (isHomogeneousIdeal_of_refine _ hMd0 _ hJMr) eM hlM heM
  let M := ((((GrMaps.nonempty_of_equiv (refineW_ne_zero' (Window.wA_deg μ ν lam))
    (refineW_ne_zero' hMd0) hJMr eM heM').some).trans (GrMaps.ofEq htc)).castW rfl
      (by rw [wYL, refineW_sumElim])).sumFree (κ := Fin (2 * μ.size + ν.size))
        (refineW TBasis.deg LW) |>.assocFree
  -- the composite
  refine ⟨_, inferInstance, inferInstance,
    Sum.elim (refineW TBasis.deg LS) (Sum.elim (refineW TBasis.deg (stairL (k + 2)))
      (refineW TBasis.deg LW)), ?_, ?_, ⟨(P.trans (W.trans (M.trans (S.sumFree _).assocFree)))⟩⟩
  · rintro (j | j | j)
    · exact refineW_deg _ hLS0 j
    · exact refineW_deg _ (stairL_deg _) j
    · exact refineW_deg _ hLW0 j
  -- the balance of the weights
  have hbalM : vtWts μ ν lam +
        (Finset.univ : Finset (Window.Skew μ lam × Window.Skew μ lam)).val.map (Window.glWt μ lam) =
      (Finset.univ : Finset (Fin (2 * μ.size + ν.size))).val.map LW +
        (Finset.univ : Finset (Fin (k + 2 - 1))).val.map (stairL (k + 2)) +
        (Finset.univ : Finset (YCoord n)).val.map
          (fun y => KTT.stripHom μ lam hn (wY y)) +
        (Finset.univ : Finset (Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) *
          n))).val.map LS +
        extWeights μ lam hn k := by
    apply multiset_eq_of_char
    simp only [Multiset.map_add, Multiset.sum_add, ← sum_ex_eq]
    rw [hB μ lam k n hn hL, hLWch, hLSch,
      extWeightsTable μ lam k n hn hL]
  have h := congrArg (Multiset.map addDeg) hbalM
  simp only [Multiset.map_add, Multiset.map_map, addDeg_comp] at h
  rw [TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim]
  refine h.trans ?_
  abel

/-- `TC_0 Y_n` is homogeneous for the strip characters refined by the total degree. -/
theorem stripHom_TCY_homogeneous (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) :
    IsHomogeneousIdeal (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
      (tangentConeIdeal (Yideal n)) :=
  isHomogeneousIdeal_tangentConeIdeal _ _ (fun _ => stripHom_deg μ lam hn _) _
    (isHomogeneousIdeal_comp wY (KTT.stripHom μ lam hn) (Yideal n) (Yideal_homogeneous n))

/-- The `K`-polynomial of `TC_0 Y_n` at the strip characters refined by the total degree has finite
support. -/
theorem stripHom_kTCY_finite (μ lam : YoungDiagram) (n : ℕ) (hn : (KTT.stripCols μ lam).card = n) :
    (Function.support (kPoly (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
      (tangentConeIdeal (Yideal n)))).Finite :=
  kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ fun _ => stripHom_deg μ lam hn _)) _
    (stripHom_TCY_homogeneous μ lam n hn)

/-- **The `K`-polynomial of the tangent cone at an L-shaped triple**, before any evaluation:
`∏_{v ∈ V_T} (1 - e^v) 𝒦(TC_T) = ∏_{v ∈ extWeights} (1 - e^v) ∏_{v ∈ A_T} (1 - e^v) 𝒦(TC_0 Y_n)`,
with `A_T` the coordinates of the chart, the torus acting on `Y_n` through `stripHom`, and all
weights refined by the total degree. The composite of `lShapedChain` gives equal Hilbert functions,
and the factors of `Y_n` and `F` cancel by the balance of the weights. -/
theorem altSumM_kTC_eq (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw)
    (hB : CharBalance) (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n)
    (hL : LShaped μ lam k) :
    altSumM ((vtWts μ (hook21 k) lam).map addDeg) (kTC μ (hook21 k) lam) =
      altSumM ((extWeights μ lam hn k).map addDeg +
          (Finset.univ : Finset _).val.map (wT' μ (hook21 k) lam))
        (kPoly (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
          (tangentConeIdeal (Yideal n))) := by
  obtain ⟨F, _, _, wF, hF, hbal, ⟨P⟩⟩ := lShapedChain hW hM hS hB μ lam k n hn hL
  have hU := LinCone.tc_homogeneous μ (hook21 k) lam
  have hstrip0 : ∀ m : YCoord n, KTT.stripHom μ lam hn (wY m) TBasis.deg = 0 :=
    fun m => stripHom_deg μ lam hn _
  have h := kclass_of_hilb_eq _ _ _ _ P.hilb_eq
  have hT : kPoly (Sum.elim (refineW TBasis.deg (wT μ (hook21 k) lam))
      (refineW TBasis.deg (Window.glWt μ lam)))
      ((tangentConeIdeal (unionIdeal μ (hook21 k) lam)).map (rename Sum.inl)) =
      kTC μ (hook21 k) lam :=
    kPoly_map_rename_inl _ _ (Window.wT'_glWt_positive μ (hook21 k) lam) _ hU
  rw [hT,
    kPoly_map_rename_inl _ _ (isPositive_of_deg _ (by
      rintro (v | v)
      exacts [refineW_deg _ hstrip0 v, hF v])) _ (stripHom_TCY_homogeneous μ lam n hn),
    TSProof.univ_val_map_sumElim, TSProof.univ_val_map_sumElim] at h
  apply Isotropic.altSumM_injective
    ((Finset.univ : Finset _).val.map (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
      + (Finset.univ : Finset F).val.map wF)
  · intro v hv
    rcases Multiset.mem_add.1 hv with h | h
    · exact Window.multiset_refine_ne_zero _ hstrip0 v h
    · obtain ⟨f, -, rfl⟩ := Multiset.mem_map.1 h
      exact LinCone.ne_zero_of_deg (hF f)
  · exact altSumM_support_finite _ _ (Window.kTC_finite_of_homogeneous _ _ _ hU)
  · exact altSumM_support_finite _ _ (stripHom_kTCY_finite μ lam n hn)
  · rw [← altSumM_add, ← altSumM_add, add_comm, altSumM_add]
    refine (congrArg _ h).trans ?_
    rw [← altSumM_add]
    refine congrArg (fun M => altSumM M _) ?_
    have hw : wT' μ (hook21 k) lam = refineW TBasis.deg (wT μ (hook21 k) lam) := rfl
    rw [hw, add_left_comm, hbal]
    abel

end Chain

open ClassAux StairTC Classical in
/- Proof (source). `zeta_symmetry_report.md`, Corollary 5.2 (1), l. 436, and Theorem 6.1, l. 589,
copied:

1. [TC_T] = [TC_0 Y_n]_{φ_T} · ∏_{w ∈ E_T} w, and at ε₁ = α, ε₂ = −1 the product of the w is
   (−1)^{n_L} F^J_T O^J, with n_L the number of lower hooks among the 2N − n² − 1 hooks of F_T · O.

           = (−1)^N [TC_0 Y_n]_{φ_T} · ∏_{w ∈ E_T} w            [KTT Theorem 2.3 (iii); T_{I_T}𝔏 has the equations E_T]

The report gives no further proof of (1). The Lean proof works in the chart space and in the grading
by $\mathbb T$ and the total degree $d$ (every weight $w$ below is $w+d$, so no linear form $w+d$
is $0$). It departs from the report in that it does not use the linear forms of the ideal of $TC_T$
(`EqCharFormula`) nor "the class of a cone in a subspace": the free factors are cancelled.

By `lShapedChain` the coordinate rings of $TC_T\times\mathfrak{gl}_s$ and $TC_0Y_n\times F$ are
related by graded maps, with $F$ an affine space. So their Hilbert functions agree, and with
$D_\sigma=\prod_{v\in\sigma}(1-e^{w_v+d})$
$$D_{Y_n}D_F\,\mathcal K(TC_T)=D_{A_T}D_{\mathfrak{gl}_s}\,\mathcal K(TC_0Y_n)$$
(`kclass_of_hilb_eq`; a free factor does not change the $K$-polynomial, `kPoly_map_rename_inl`). By
`CharBalance` and `extWeightsTable`, the multiset of the weights of $V_T\oplus\mathfrak{gl}_s$ is
that of $Y_n\oplus F$ plus $E=$ `extWeights`. Multiplying by $D_{V_T}$ and cancelling $D_{Y_n}D_F$
gives (`altSumM_kTC_eq`)
$$D_{V_T}\,\mathcal K(TC_T)=D_E\,D_{A_T}\,\mathcal K(TC_0Y_n).$$
Take the lowest terms, with $\Pi_\sigma=\prod_{v\in\sigma}(w_v+d)$. Since
$\Pi_{A_T}=\Pi_{V_T}[V_T]$ (`tangentSpaceKPoly`), cancelling $\Pi_{V_T}\ne0$ gives
$[TC_T]=\Pi_E\,[V_T]\,[TC_0Y_n]$. At $d=0$, $\varepsilon_1=\alpha$, $\varepsilon_2=-1$, with
`TCYClass` and `YnClassEq`, this is `ClassStrip`. -/
/-- **Corollary 5.2 (1)** of the zeta report (`ClassStrip`) from `WindowGermTCw`,
`KTT.HookModel`, `SchurTCw`, `TCYClass`, `YnClassEq n` for `n ≥ 3`, and `CharBalance`: for every
L-shaped triple, at `ε₁ = α`, `ε₂ = -1`, `[TC_T] = [V_T] · [𝒫]|_{stripHom} · ∏_{w ∈ extWeights} w`
in the chart space. -/
theorem classStrip_of (hW : WGA.WindowGermTCw) (hM : KTT.HookModel) (hS : SchurTCw) (hTC : TCYClass)
    (hY : ∀ n, 3 ≤ n → YnClassEq n) (hB : CharBalance) : ClassStrip := by
  intro μ lam k n hn hL
  have hn3 : 3 ≤ n := hn ▸ hL.2.2
  have hU := LinCone.tc_homogeneous μ (hook21 k) lam
  have hVT : ∀ v ∈ (vtWts μ (hook21 k) lam).map addDeg, v ≠ 0 := by
    intro v hv
    obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.mp hv
    exact addDeg_ne_zero _ (vtWts_mem μ (hook21 k) lam γ hγ).1
  have hE : ∀ v ∈ (extWeights μ lam hn k).map addDeg +
      (Finset.univ : Finset _).val.map (wT' μ (hook21 k) lam), v ≠ 0 := by
    intro v hv
    rcases Multiset.mem_add.1 hv with h | h
    · obtain ⟨F, _, _, wF, -, hbal, -⟩ := lShapedChain hW hM hS hB μ lam k n hn hL
      have : v ∈ (vtWts μ (hook21 k) lam).map addDeg +
          Finset.univ.val.map (refineW TBasis.deg (Window.glWt μ lam)) := by
        rw [hbal]; exact Multiset.mem_add.2 (Or.inr h)
      rcases Multiset.mem_add.1 this with h | h
      · exact hVT v h
      · exact Window.multiset_refine_ne_zero _ (Window.glWt_deg μ lam) v h
    · exact wT'_ne_zero _ _ _ v h
  have hA := congrArg mdegF (altSumM_kTC_eq hW hM hS hB μ lam k n hn hL)
  rw [mdegF_altSumM _ hVT _ (Window.kTC_finite_of_homogeneous _ _ _ hU),
    mdegF_altSumM _ hE _ (stripHom_kTCY_finite μ lam n hn), Multiset.map_add, Multiset.prod_add] at hA
  have hV := congrArg mdegF (tangentSpaceKPoly μ (hook21 k) lam)
  rw [mdegF_altSumM _ hVT _ (kTS_finite _ _ _),
    mdegF_altSumM _ (wT'_ne_zero _ _ _) _ delta0_support_finite, mdegF_delta0, mul_one] at hV
  rw [← hV] at hA
  have hne : (((vtWts μ (hook21 k) lam).map addDeg).map lin).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun hz => ?_
    obtain ⟨v, hv, h0⟩ := Multiset.mem_map.1 hz
    exact Identification.lin_ne_zero (hVT v hv) h0
  have hfin : classTC μ (hook21 k) lam = PM (extWeights μ lam hn k) * classTS μ (hook21 k) lam *
      mdeg (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
        (tangentConeIdeal (Yideal n)) := by
    apply mul_left_cancel₀ hne
    refine Eq.trans hA ?_
    rw [PM, Multiset.map_map]
    show _ * (_ * mdegF (kTS μ (hook21 k) lam)) * mdegF _ = _ * (_ * mdegF _ * mdegF _)
    simp only [Function.comp_def]
    show _ = _ * (_ * mdegF (kTS μ (hook21 k) lam) * _)
    ring
  rw [hfin, map_mul, map_mul, evalJack_PM, evalJack_eq_projT (mdeg _ _),
    hTC n hn3 (hY n hn3) (KTT.stripHom μ lam hn) (stripHom_deg μ lam hn), ← evalJack_eq_projT]
  ring

/-! ## `JackLink`, windowing and Conjecture 8.3 from the hypotheses -/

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
