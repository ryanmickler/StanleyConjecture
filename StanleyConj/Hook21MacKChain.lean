import StanleyConj.Hook21MacKAux
import StanleyConj.Hook21MacDefs

/-!
# The `K`-theoretic chain for the L-shaped triples

Proves the `K`-theoretic forms, at `u = q`, `v = 1/t`, of the steps of the proof of the Jack
identity `g_T = F_T · O · P_C` (`jackLink`, `ZetaTarget.lean`). That proof uses `unionJack`,
`ClassStrip` (`classStrip_of`, `ZetaClass.lean`), `classPReversal` with `zetaHom_eq`, and
`extSign`. Here the `K`-theoretic forms of `ClassStrip`, of the reversal and of `ExtSign` are
proved at every L-shaped triple. No other file of the library imports this file.

Here `TC_T` is the tangent cone of the union correspondence at `I_T` and `V_T` the tangent space of
the chart at `I_T`, both in the coordinates of the chart (the chart space), with `K`-polynomials
`kTC` and `kTS` (`UnionChart.lean`). `extWeights` (`ZetaLink.lean`) is the multiset of the weights
of the hooks of `F_T · O`.

* `kEvalP n φ`: `𝒦(𝒫)` with `𝕋` acting through `φ`, at `u = q`, `v = 1/t`, as in `StaircaseMac`
  (`UnionGerm.lean`).
* `kClassStrip`, the `K`-analogue of `ClassStrip`: at an L-shaped triple,
  `𝒦(TC_T) = 𝒦(V_T) · 𝒦(𝒫)|_{stripHom} · ∏_{w ∈ extWeights} (1 - q^{w₁} t^{-w₂})`.
* `kEvalP_strip_eq_zeta`: `𝒦(𝒫)` at the characters `stripHom` is `𝒦(𝒫)` at the zeta characters.
* `macExtSign`: `∏_{w ∈ extWeights} (1 - q^{w₁} t^{-w₂}) = ± q^i t^j F_T O`.
* `kEvalP_zeta_eq_dict`: `𝒦(𝒫)` at the zeta characters is `𝒦(𝒫)` at the characters `dictHom`
  of the dictionary, `e^{row_a} = ξ_a`, `e^{col_b} = C_b`, `e^β = q/t` (`zetaRowQ`, `zetaColQ`),
  because the weights of the coordinates of `𝒫` have as many `row` as `col` letters.

**Proof of `kClassStrip`.** It follows `classStrip_of` (`ZetaClass.lean`, whose proof is the TeX
text there) with `K`-polynomials in place of classes. The window germ theorem
(`WGA.windowGermTCw`), Lemma 2.1 (`KTT.hookModel`) and Lemma 2.2 (`schurTCw`) of
`ktt_tangent_cones_note.tex` are isomorphisms of coordinate rings of tangent cones, equivariant
for `𝕋` and the total degree. Each
gives an equality of Hilbert functions (`Window.hilb_eq_of_isEquivariant`), hence an identity
`∏_τ (1 - e^w) 𝒦(I) = ∏_σ (1 - e^w) 𝒦(J)` (`MacK.kclass_step`). With the balance of characters
(`charBalance`, `extWeightsTable`), the products of the free factors cancel
(`Isotropic.altSumM_injective`: every weight is refined by the total degree, so no factor is `0`), and
`∏_{V_T} (1 - e^v) 𝒦(TC_T) = ∏_E (1 - e^v) ∏_{A_T} (1 - e^v) 𝒦(TC_0 Y_n)` (`MacK.chain_altSumM`).
The `K`-polynomial of the tangent space (`tangentSpaceKPoly`) is
`∏_{V_T} (1 - e^v) 𝒦(V_T) = ∏_{A_T} (1 - e^v)`. At `u = q`, `v = 1/t` the tangent weights give
nonzero factors, and `𝒦(TC_0 Y_n) = 𝒦(𝒫)` at the characters `stripHom` (`MacK.kEval_TCY_at`, from
`YnClassEq n`, which follows from `detColon`).

**Sources.** All are ours and unpublished.
* `zeta_symmetry_report.md` (version of 8 December 2026), Theorem 5.1 and Corollary 5.2 (1): the
  linear factor of the class of `TC_T`, whose `K`-theoretic form is `kClassStrip`.
* `union_correspondence_note.tex` (version of 7 December 2026), Corollary 6.3 (iii).
* `ktt_tangent_cones_note.tex` (version of 8 December 2026), Lemmas 2.1 and 2.2.
* `wall_factorization_2.tex` (version of 7 December 2026), Proposition 2.24 (`prop:dictionary`).
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

noncomputable section

open Classical StairTC MacK ClassAux

set_option linter.unusedSectionVars false

/-- **`𝒦(𝒫)` through characters `φ`, at `u = q`, `v = 1/t`**:
`Σ_γ 𝒦(𝒫)_γ q^{φ(γ)₁} t^{-φ(γ)₂}`, as in `StaircaseMac` (`UnionGerm.lean`). -/
def kEvalP (n : ℕ) (φ : Wt n →+ (TBasis →₀ ℤ)) : QQt :=
  ∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : QQt) * macQ ^ (φ γ TBasis.e1) * macT⁻¹ ^ (φ γ TBasis.e2)

namespace MacK

/-- The factor `1 - q^{w₁} t^{-w₂}` of a weight `w` at `u = q`, `v = 1/t`. -/
def kFac (w : TBasis →₀ ℤ) : QQt := 1 - macQ ^ (w TBasis.e1) * macT⁻¹ ^ (w TBasis.e2)

theorem kFac_addDeg (w : TBasis →₀ ℤ) : kFac (addDeg w) = kFac w := by
  simp [kFac, addDeg]

theorem prod_map_addDeg (M : Multiset (TBasis →₀ ℤ)) :
    ((M.map addDeg).map kFac).prod = (M.map kFac).prod := by
  rw [Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun w _ => kFac_addDeg w

/-- A weight with no total-degree part gives a nonzero factor unless it is `0`. -/
theorem kFac_ne_zero (w : TBasis →₀ ℤ) (h0 : w TBasis.deg = 0) (hne : w ≠ 0) : kFac w ≠ 0 := by
  intro h
  apply macQ_zpow_mul_ne_one (w TBasis.e1) (w TBasis.e2) _ (sub_eq_zero.mp h).symm
  by_contra hc
  push Not at hc
  apply hne
  ext b
  rcases b
  · exact hc.1
  · exact hc.2
  · exact h0

/-- The product of the factors of the tangent weights is not `0`. -/
theorem prod_vtWts_ne_zero (μ ν lam : YoungDiagram) :
    (((vtWts μ ν lam).map addDeg).map kFac).prod ≠ 0 := by
  rw [prod_map_addDeg]
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨w, hw, h0⟩ := Multiset.mem_map.mp h
  exact kFac_ne_zero w (vtWts_mem μ ν lam w hw).1 (vtWts_mem μ ν lam w hw).2 h0

end MacK

open MacK

/-! ## `kClassStrip` -/

/-- **The `K`-analogue of `ClassStrip`** (`zeta_symmetry_report.md`, Corollary 5.2 (1), in
`K`-theory): at every L-shaped triple, at `u = q`, `v = 1/t`,
`𝒦(TC_T) = 𝒦(V_T) · 𝒦(𝒫)|_{stripHom} · ∏_{w ∈ extWeights} (1 - q^{w₁} t^{-w₂})`, in the chart
space. The proof is in the module docstring. -/
theorem kClassStrip (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n)
    (hL : LShaped μ lam k) :
    kEval macQ macT⁻¹ (kTC μ (hook21 k) lam) =
      kEval macQ macT⁻¹ (kTS μ (hook21 k) lam) * kEvalP n (KTT.stripHom μ lam hn) *
        ((extWeights μ lam hn k).map fun w =>
          1 - macQ ^ (w TBasis.e1) * macT⁻¹ ^ (w TBasis.e2)).prod := by
  obtain ⟨hs, hsize, h3⟩ := id hL
  have hn3 : 3 ≤ n := hn ▸ h3
  have hsizeν : lam.size = μ.size + (hook21 k).size := by rw [Hook21.hook21_size_eq]; exact hsize
  have hcard : Fintype.card (Window.Skew μ lam) = k + 2 := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.2 hs.1)]
    show lam.size - μ.size = k + 2
    omega
  let ι : Window.Skew μ lam ≃ Fin (k + 2) := Fintype.equivFinOfCardEq hcard
  obtain ⟨LW, eW, hLW0, hLWch, heW⟩ := WGA.windowGermTCw μ (hook21 k) lam hs.1 hsizeν
  obtain ⟨eM, hlM, heM⟩ := KTT.hookModel μ lam k hs.1 hsize ι
  obtain ⟨LS, eS, hlS, hLSch, heS⟩ := schurTCw μ lam k n hn (by omega) hs hsize ι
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
  have hYS : IsHomogeneousIdeal (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
      (tangentConeIdeal (Yideal n)) :=
    isHomogeneousIdeal_tangentConeIdeal _ _ hstrip0 _
      (isHomogeneousIdeal_comp wY (KTT.stripHom μ lam hn) (Yideal n) (Yideal_homogeneous n))
  -- the three steps
  obtain ⟨hIS, hkS⟩ := kclass_step_lin (fun m => KTT.hookHom μ lam ι (wY m))
    (fun m => KTT.stripHom μ lam hn (wY m)) LS hhook0 hstrip0 hLS0
    (tcAt (Yideal (k + 2)) (KTT.yPtY μ lam ι)) (Yideal n) hYS _ rfl eS hlS heS
  obtain ⟨-, hkH⟩ := kclass_step_lin (Window.wA μ (hook21 k) lam)
    (fun m => KTT.hookHom μ lam ι (wY m)) (stairL (k + 2)) (Window.wA_deg μ (hook21 k) lam) hhook0
    (stairL_deg (k + 2))
    (tangentConeIdeal (Window.Aideal μ (hook21 k) lam))
    ((Yideal (k + 2)).map (Window.transl (KTT.yPtY μ lam ι))) hIS
    _ (tcAt_YLideal (k + 2) (k + 2 - 1) (KTT.yPtY μ lam ι)) eM hlM heM
  obtain ⟨hIW, hkW⟩ := kclass_step (Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam))
    (Window.wA μ (hook21 k) lam) LW hT0 (Window.wA_deg μ (hook21 k) lam) hLW0
    _ (Window.Aideal μ (hook21 k) lam) (Window.TCA_homogeneous μ (hook21 k) lam) _ rfl eW heW
  -- the `K`-polynomial of `TC_T × gl_s` is `kTC`
  have hσ' : refineW TBasis.deg (Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam)) =
      Sum.elim (wT' μ (hook21 k) lam) (refineW TBasis.deg (Window.glWt μ lam)) := by
    funext v; rcases v with v | p <;> rfl
  have hU : IsHomogeneousIdeal (wT' μ (hook21 k) lam)
      (tangentConeIdeal (unionIdeal μ (hook21 k) lam)) := by
    rw [tangentConeIdeal_map_rename_inl] at hIW
    have h2 := KPolyFinite.isHomogeneousIdeal_comap_rename Sum.inl _ _ hIW
    rw [Window.comap_map_rename_inl] at h2
    exact h2
  have hkT : kPoly (refineW TBasis.deg (Sum.elim (wT μ (hook21 k) lam) (Window.glWt μ lam)))
      (tangentConeIdeal ((unionIdeal μ (hook21 k) lam).map (rename Sum.inl))) =
      kTC μ (hook21 k) lam := by
    rw [tangentConeIdeal_map_rename_inl, hσ',
      kPoly_map_rename_inl _ _ (Window.wT'_glWt_positive μ (hook21 k) lam) _ hU]
    rfl
  rw [hkT, hσ', TSProof.univ_val_map_sumElim] at hkW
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
    rw [Balance.charBalance μ lam k n hn hL, hLWch, hLSch, extWeightsTable μ lam k n hn hL]
  have hbal : (vtWts μ (hook21 k) lam).map addDeg +
        (Finset.univ : Finset (Window.Skew μ lam × Window.Skew μ lam)).val.map
          (refineW TBasis.deg (Window.glWt μ lam)) =
      (Finset.univ : Finset (Fin (2 * μ.size + (hook21 k).size))).val.map (refineW TBasis.deg LW) +
        (Finset.univ : Finset (Fin (k + 2 - 1))).val.map (refineW TBasis.deg (stairL (k + 2))) +
        (Finset.univ : Finset (YCoord n)).val.map
          (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m))) +
        (Finset.univ : Finset (Fin ((k + 2 - n) ^ 2 + 2 * (k + 2 - n) * n))).val.map
          (refineW TBasis.deg LS) +
        (extWeights μ lam hn k).map addDeg := by
    have h := congrArg (Multiset.map addDeg) hbalM
    simp only [Multiset.map_add, Multiset.map_map] at h
    exact h
  -- finiteness
  have hfinTC : (Function.support (kTC μ (hook21 k) lam)).Finite :=
    Window.kTC_finite_of_homogeneous _ _ _ hU
  have hfinS : (Function.support (kPoly (refineW TBasis.deg (fun m => KTT.stripHom μ lam hn (wY m)))
      (tangentConeIdeal (Yideal n)))).Finite :=
    kPoly_support_finite _ (isPositive_of_deg _ (refineW_deg _ hstrip0)) _ hYS
  -- the chain
  have hA := chain_altSumM hkW hkH hkS hbal
    (by
      intro v hv
      simp only [Multiset.mem_add] at hv
      rcases hv with ((((h | h) | h) | h) | h) | h
      · exact Window.multiset_refine_ne_zero _ (Window.wA_deg μ (hook21 k) lam) v h
      · exact Window.multiset_refine_ne_zero _ hLW0 v h
      · exact Window.multiset_refine_ne_zero _ hhook0 v h
      · exact Window.multiset_refine_ne_zero _ (stairL_deg (k + 2)) v h
      · exact Window.multiset_refine_ne_zero _ hstrip0 v h
      · exact Window.multiset_refine_ne_zero _ hLS0 v h)
    (altSumM_support_finite _ _ hfinTC) (altSumM_support_finite _ _ hfinS)
  -- evaluation at `u = q`, `v = 1/t`
  have hq : macQ ≠ 0 := macQ_ne_zero
  have ht : macT⁻¹ ≠ 0 := inv_ne_zero macT_ne_zero
  have e1 := congrArg (kEval macQ macT⁻¹) hA
  rw [kEval_altSumM _ _ hq ht _ _ hfinTC, kEval_altSumM _ _ hq ht _ _ hfinS, Multiset.map_add,
    Multiset.prod_add,
    kEval_TCY_at n hn3 (ynClassEq_of_detColon n hn3 (detColon n (by omega)))
      (KTT.stripHom μ lam hn) (stripHom_deg μ lam hn)] at e1
  have e2 := congrArg (kEval macQ macT⁻¹) (tangentSpaceKPoly μ (hook21 k) lam)
  rw [kEval_altSumM _ _ hq ht _ _ (kTS_finite _ _ _),
    kEval_altSumM _ _ hq ht _ _ delta0_support_finite, kEval_delta0, mul_one] at e2
  show kEval macQ macT⁻¹ (kTC μ (hook21 k) lam) =
    kEval macQ macT⁻¹ (kTS μ (hook21 k) lam) * kEvalP n (KTT.stripHom μ lam hn) *
      ((extWeights μ lam hn k).map kFac).prod
  change (((vtWts μ (hook21 k) lam).map addDeg).map kFac).prod * _ = _ at e1 e2
  change _ = (((extWeights μ lam hn k).map addDeg).map kFac).prod * _ * _ at e1
  rw [prod_map_addDeg (extWeights μ lam hn k)] at e1
  apply mul_left_cancel₀ (prod_vtWts_ne_zero μ (hook21 k) lam)
  rw [e1, kEvalP, ← e2]
  ring

/-! ## The reversal-transposition -/

/-- The reversal-transposition `rhoStar` fixes `𝒦(𝒫)` (`ZetaReversal.lean`: the renaming `revE`
preserves `Pideal n` and transforms the weights `wP` by `rhoStar`). -/
theorem kPoly_P_rhoStar (n : ℕ) (γ : Wt n) :
    kPoly wP (Pideal n) (rhoStar n γ) = kPoly wP (Pideal n) γ := by
  have h1 := Reversal.kPoly_inv (rhoStar n) Reversal.rhoStar_rhoStar (wP (n := n)) (Pideal n) γ
  have h2 : (fun m : Coord n => rhoStar n (wP m)) = fun m => wP (Reversal.revE m) :=
    funext fun m => (Reversal.wP_revE m).symm
  have h3 := Window.kPoly_comap_renameEquiv (Reversal.revE (n := n)) (wP (n := n)) (Pideal n)
  rw [Reversal.comap_Pideal] at h3
  rw [h2, h3] at h1
  exact h1

/-- **`𝒦(𝒫)` at the characters `stripHom` is `𝒦(𝒫)` at the zeta characters**, from
`zetaHom = stripHom ∘ rhoStar` (`Assembly.zetaHom_eq`) and `kPoly_P_rhoStar`. -/
theorem kEvalP_strip_eq_zeta (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n) :
    kEvalP n (KTT.stripHom μ lam hn) = kEvalP n (zetaHom μ lam hn) := by
  unfold kEvalP
  rw [Assembly.zetaHom_eq]
  let e : Wt n ≃ Wt n := ⟨rhoStar n, rhoStar n, Reversal.rho_rho _ Reversal.rhoStar_rhoStar,
    Reversal.rho_rho _ Reversal.rhoStar_rhoStar⟩
  conv_lhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun γ => ?_
  show (kPoly wP (Pideal n) (rhoStar n γ) : QQt) * _ * _ = _
  rw [kPoly_P_rhoStar]
  rfl

/-! ## The exterior and observer factors -/

namespace MacK

/-- `± q^i t^j`. -/
def SignedMono (x : QQt) : Prop := ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧ x = ε * macQ ^ i * macT ^ j

/-- `1` is a signed monomial `± q^i t^j`. -/
theorem SignedMono.one : SignedMono 1 := ⟨1, 0, 0, Or.inl rfl, by simp⟩

/-- The product of two signed monomials `± q^i t^j` is a signed monomial. -/
theorem SignedMono.mul {x y : QQt} (hx : SignedMono x) (hy : SignedMono y) :
    SignedMono (x * y) := by
  obtain ⟨ε, i, j, hε, rfl⟩ := hx
  obtain ⟨ε', i', j', hε', rfl⟩ := hy
  refine ⟨ε * ε', i + i', j + j', ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · rw [zpow_add₀ macQ_ne_zero, zpow_add₀ macT_ne_zero]
    push_cast
    ring

/-- A product of factors, each a signed monomial times another factor. -/
theorem SignedMono.prod_ratio {ι : Type*} (S : Finset ι) (f g : ι → QQt)
    (h : ∀ c ∈ S, ∃ m, SignedMono m ∧ f c = m * g c) :
    ∃ m, SignedMono m ∧ ∏ c ∈ S, f c = m * ∏ c ∈ S, g c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, SignedMono.one, by simp⟩
  | insert _ _ ha ih =>
    obtain ⟨m, hm, hfm⟩ := h _ (Finset.mem_insert_self _ _)
    obtain ⟨m', hm', hfm'⟩ := ih fun c hc => h c (Finset.mem_insert_of_mem hc)
    refine ⟨m * m', hm.mul hm', ?_⟩
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hfm, hfm']
    ring

/-- The upper weight `U_b` gives the upper Macdonald hook. -/
theorem kFac_uW (ρ : YoungDiagram) (c : ℕ × ℕ) : kFac (uW ρ c) = macUpper macQ macT ρ c := by
  have h1 : uW ρ c TBasis.e1 = ((ρ.arm c + 1 : ℕ) : ℤ) := by simp [uW, wt2]
  have h2 : uW ρ c TBasis.e2 = -((ρ.leg c : ℕ) : ℤ) := by simp [uW, wt2]
  rw [kFac, h1, h2, zpow_natCast, zpow_neg, inv_zpow, inv_inv, zpow_natCast, macUpper]

/-- The lower weight `-L_b` gives `-q^{-a} t^{-(l+1)}` times the lower Macdonald hook. -/
theorem kFac_lW (ρ : YoungDiagram) (c : ℕ × ℕ) :
    kFac (lW ρ c) = ((-1 : ℤ) : QQt) * macQ ^ (-(ρ.arm c : ℤ)) * macT ^ (-((ρ.leg c : ℤ) + 1)) *
      macLower macQ macT ρ c := by
  have h1 : lW ρ c TBasis.e1 = -((ρ.arm c : ℕ) : ℤ) := by simp [lW, wt2]
  have h2 : lW ρ c TBasis.e2 = ((ρ.leg c + 1 : ℕ) : ℤ) := by simp [lW, wt2]
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  rw [kFac, h1, h2, macLower,
    show (-((ρ.leg c : ℤ) + 1)) = -(((ρ.leg c + 1 : ℕ)) : ℤ) by push_cast; ring]
  simp only [zpow_neg, zpow_natCast, inv_pow]
  field_simp
  push_cast
  ring

theorem macUpper_ne_zero (ρ : YoungDiagram) (c : ℕ × ℕ) : macUpper macQ macT ρ c ≠ 0 := by
  rw [← kFac_uW]
  refine kFac_ne_zero _ (by simp [uW, wt2]) fun h => ?_
  have := congrArg (fun w => w TBasis.e1) h
  simp [uW, wt2] at this
  omega

theorem macLower_ne_zero (ρ : YoungDiagram) (c : ℕ × ℕ) : macLower macQ macT ρ c ≠ 0 := by
  have h : kFac (lW ρ c) ≠ 0 := by
    refine kFac_ne_zero _ (by simp [lW, wt2]) fun h => ?_
    have := congrArg (fun w => w TBasis.e2) h
    simp [lW, wt2] at this
    omega
  rw [kFac_lW] at h
  exact right_ne_zero_of_mul h

end MacK

/-- **The Macdonald exterior and observer factors are not `0`**: `F_T · O ≠ 0` in `ℚ(q, t)`. -/
theorem extProdMac_obsMac_ne_zero (μ lam : YoungDiagram) (k n : ℕ)
    (hn : (KTT.stripCols μ lam).card = n) : extProdMac μ lam hn k * obsMac μ lam hn k ≠ 0 := by
  have hite : ∀ (p : Prop) [Decidable p] (ρ : YoungDiagram) (c : ℕ × ℕ),
      (if p then macUpper macQ macT ρ c else macLower macQ macT ρ c) ≠ 0 := by
    intro p _ ρ c
    split_ifs
    exacts [MacK.macUpper_ne_zero ρ c, MacK.macLower_ne_zero ρ c]
  have hite' : ∀ (p : Prop) [Decidable p] (ρ : YoungDiagram) (c : ℕ × ℕ),
      (if p then macLower macQ macT ρ c else macUpper macQ macT ρ c) ≠ 0 := by
    intro p _ ρ c
    split_ifs
    exacts [MacK.macLower_ne_zero ρ c, MacK.macUpper_ne_zero ρ c]
  have hq : (1 - macQ : QQt) ≠ 0 := by
    have h := kFac_ne_zero (wt2 1 0) (by simp [wt2]) (fun h => by
      have := congrArg (fun w => w TBasis.e1) h
      simp [wt2] at this)
    simpa [kFac, wt2] using h
  have ht : (1 - macT : QQt) ≠ 0 := by
    have h := kFac_ne_zero (wt2 0 (-1)) (by simp [wt2]) (fun h => by
      have := congrArg (fun w => w TBasis.e2) h
      simp [wt2] at this)
    simpa [kFac, wt2] using h
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (mul_ne_zero (mul_ne_zero hq ht) ?_)
  · exact Finset.prod_ne_zero_iff.mpr fun c _ => hite _ _ _
  · exact Finset.prod_ne_zero_iff.mpr fun c _ => hite' _ _ _
  · exact Finset.prod_ne_zero_iff.mpr fun r _ => hite _ _ _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => MacK.macLower_ne_zero _ _

/-- **The `K`-analogue of `ExtSign`**: the product of the factors `1 - q^{w₁} t^{-w₂}` of the
weights of the hooks of `F_T · O` is `± q^i t^j F_T O` for some integers `i`, `j`. An upper
weight `U_b` gives the upper Macdonald hook `h^U(b)`, a lower weight `-L_b` gives
`-q^{-a(b)} t^{-l(b)-1} h^L(b)`, `ε₁` gives `1 - q` and `ε₂` gives `-t^{-1} (1 - t)`
(`extWeights`, `extProdMac`, `obsMac`). -/
theorem macExtSign (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n) :
    ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((extWeights μ lam hn k).map fun w =>
          1 - macQ ^ (w TBasis.e1) * macT⁻¹ ^ (w TBasis.e2)).prod =
        ε * macQ ^ i * macT ^ j * extProdMac μ lam hn k * obsMac μ lam hn k := by
  show ∃ ε i j : ℤ, (ε = 1 ∨ ε = -1) ∧ ((extWeights μ lam hn k).map kFac).prod =
    ε * macQ ^ i * macT ^ j * extProdMac μ lam hn k * obsMac μ lam hn k
  have hU : ∀ ρ c, ∃ m, SignedMono m ∧ kFac (uW ρ c) = m * macUpper macQ macT ρ c :=
    fun ρ c => ⟨1, SignedMono.one, by rw [one_mul]; exact kFac_uW ρ c⟩
  have hLw : ∀ ρ c, ∃ m, SignedMono m ∧ kFac (lW ρ c) = m * macLower macQ macT ρ c :=
    fun ρ c => ⟨_, ⟨-1, _, _, Or.inr rfl, rfl⟩, kFac_lW ρ c⟩
  obtain ⟨m1, h1, e1⟩ := SignedMono.prod_ratio (μ.cells \ coreMu μ lam hn)
    (fun c => kFac (if stateUMu μ lam c then uW μ c else lW μ c))
    (fun c => if stateUMu μ lam c then macUpper macQ macT μ c else macLower macQ macT μ c)
    (fun c _ => by split_ifs; exacts [hU μ c, hLw μ c])
  obtain ⟨m2, h2, e2⟩ := SignedMono.prod_ratio (lam.cells \ coreLam μ lam hn)
    (fun c => kFac (if stateULam μ lam hn c then lW lam c else uW lam c))
    (fun c => if stateULam μ lam hn c then macLower macQ macT lam c
      else macUpper macQ macT lam c)
    (fun c _ => by split_ifs; exacts [hLw lam c, hU lam c])
  obtain ⟨m3, h3, e3⟩ := SignedMono.prod_ratio (nuExt μ lam hn k)
    (fun r => kFac (if k - r < v0 μ lam hn - 1 then uW (hook21 k) (r, 0)
      else lW (hook21 k) (r, 0)))
    (fun r => if k - r < v0 μ lam hn - 1 then macUpper macQ macT (hook21 k) (r, 0)
      else macLower macQ macT (hook21 k) (r, 0))
    (fun r _ => by split_ifs; exacts [hU _ _, hLw _ _])
  obtain ⟨m5, h5, e5⟩ := SignedMono.prod_ratio (Finset.Icc 1 (n - 3))
    (fun i => kFac (lW (hook21 k) (nuBRow μ lam hn k i, 0)))
    (fun i => macLower macQ macT (hook21 k) (nuBRow μ lam hn k i, 0))
    (fun i _ => hLw _ _)
  have hpair : (({wt2 1 0, wt2 0 1} : Multiset (TBasis →₀ ℤ)).map kFac).prod =
      -macT⁻¹ * ((1 - macQ) * (1 - macT)) := by
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
      Multiset.prod_singleton]
    have ht := macT_ne_zero
    simp only [kFac, wt2, Finsupp.add_apply, Finsupp.single_apply]
    simp
    field_simp
    ring
  have hT : SignedMono (-macT⁻¹) := ⟨-1, 0, -1, Or.inr rfl, by simp⟩
  have hprod : ((extWeights μ lam hn k).map kFac).prod =
      (∏ c ∈ μ.cells \ coreMu μ lam hn,
        kFac (if stateUMu μ lam c then uW μ c else lW μ c)) *
      (∏ c ∈ lam.cells \ coreLam μ lam hn,
        kFac (if stateULam μ lam hn c then lW lam c else uW lam c)) *
      (∏ r ∈ nuExt μ lam hn k,
        kFac (if k - r < v0 μ lam hn - 1 then uW (hook21 k) (r, 0) else lW (hook21 k) (r, 0))) *
      (-macT⁻¹ * ((1 - macQ) * (1 - macT))) *
      ∏ i ∈ Finset.Icc 1 (n - 3), kFac (lW (hook21 k) (nuBRow μ lam hn k i, 0)) := by
    unfold extWeights
    simp only [Multiset.map_add, Multiset.prod_add, hpair]
    simp only [Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  obtain ⟨ε, i, j, hε, hm⟩ := (((h1.mul h2).mul h3).mul hT).mul h5
  refine ⟨ε, i, j, hε, ?_⟩
  rw [hprod, e1, e2, e3, e5, ← hm, extProdMac, obsMac]
  ring

/-! ## The dictionary -/

/-- **The dictionary as characters** (`prop:dictionary` of `wall_factorization_2.tex`):
`row_a ↦ (c_a + 1) ε₁ + (f_a + 1) ε₂`, `col_b ↦ -c_b ε₁ - (ℓ_b + 1) ε₂`, `β ↦ ε₁ + ε₂`. At
`q = e^{ε₁}`, `t = e^{-ε₂}` the images are `ξ_a = zetaRowQ a`, `C_b = zetaColQ b` and `q/t`
(`dictHom_row`, `dictHom_col`, `dictHom_bet`). They differ from `zetaHom` by `±ε₂` on `row_a` and
`col_b`. -/
def dictHom (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n) :
    Wt n →+ (TBasis →₀ ℤ) :=
  KTT.gHom (fun a => wt2 ((compCol μ lam hn a : ℤ) + 1) (firstRow μ lam hn a + 1))
    (fun b => wt2 (-(compCol μ lam hn b : ℤ)) (-(lastRow μ lam hn b + 1))) (wt2 1 1)

section Dict

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

theorem dictHom_row (a : Fin n) :
    macQ ^ (dictHom μ lam hn (row a) TBasis.e1) * macT⁻¹ ^ (dictHom μ lam hn (row a) TBasis.e2) =
      zetaRowQ μ lam hn a := by
  rw [dictHom, KTT.gHom_row, zetaRowQ]
  simp [wt2, inv_zpow']

theorem dictHom_col (b : Fin n) :
    macQ ^ (dictHom μ lam hn (col b) TBasis.e1) * macT⁻¹ ^ (dictHom μ lam hn (col b) TBasis.e2) =
      zetaColQ μ lam hn b := by
  rw [dictHom, KTT.gHom_col, zetaColQ]
  simp [wt2, inv_zpow', zpow_neg]

theorem dictHom_bet :
    macQ ^ (dictHom μ lam hn bet TBasis.e1) * macT⁻¹ ^ (dictHom μ lam hn bet TBasis.e2) =
      macQ / macT := by
  rw [dictHom, KTT.gHom_bet]
  simp [wt2, div_eq_mul_inv]

/-- The number of `row` letters minus the number of `col` letters of a weight. -/
def rowColDiff (n : ℕ) : Wt n →+ ℤ := coHom (fun _ => 1) (fun _ => -1)

theorem rowColDiff_row (a : Fin n) : rowColDiff n (row a) = 1 := by
  simp [rowColDiff, coHom, row]

theorem rowColDiff_col (b : Fin n) : rowColDiff n (col b) = -1 := by
  simp [rowColDiff, coHom, col]

theorem rowColDiff_bet : rowColDiff n (bet : Wt n) = 0 := by
  simp [rowColDiff, coHom, bet]

/-- `dictHom = zetaHom + (#row - #col) ε₂`. -/
theorem dictHom_eq (γ : Wt n) :
    dictHom μ lam hn γ = zetaHom μ lam hn γ + rowColDiff n γ • wt2 0 1 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_smul]; abel
  | single b k =>
    rcases b with a | b | _ <;>
      simp [dictHom, zetaHom, rowColDiff, coHom, KTT.gHom, Finsupp.linearCombination_single] <;>
      ext t <;> cases t <;> simp [wt2, add_comm]

/-- The weights of the coordinates of `𝒫` have as many `row` as `col` letters. -/
theorem rowColDiff_wP (x : Coord n) : rowColDiff n (wP x) = 0 := by
  cases x with
  | A i j => simp [wP, tt, rowColDiff_row, rowColDiff_col]
  | B j i => simp [wP, tt, rowColDiff_row, rowColDiff_col, rowColDiff_bet]
  | Bp => simp [wP, hookLp, tt, map_sum, rowColDiff_row, rowColDiff_col, rowColDiff_bet]

/-- On the weights of the coordinates of `𝒫`, the dictionary and the zeta characters agree. -/
theorem dictHom_wP (x : Coord n) : dictHom μ lam hn (wP x) = zetaHom μ lam hn (wP x) := by
  rw [dictHom_eq, rowColDiff_wP, zero_smul, add_zero]

/-- The degrees of the nonzero coefficients of `𝒦(𝒫)` have as many `row` as `col` letters: they
are a degree of a monomial in the coordinates minus a sum of weights of coordinates. -/
theorem rowColDiff_of_kPoly_ne_zero (γ : Wt n) (h : kPoly wP (Pideal n) γ ≠ 0) :
    rowColDiff n γ = 0 := by
  obtain ⟨T, -, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hH : hilb wP (Pideal n) (γ - ∑ m ∈ T, wP m) ≠ 0 := by
    intro h0
    apply hT
    rw [h0]
    simp
  by_contra hne
  apply hH
  apply KTheory.hilb_eq_zero_of_no_monomial
  intro d hd
  apply hne
  have h1 : γ = Finsupp.weight wP d + ∑ m ∈ T, wP m := by rw [hd]; abel
  rw [h1, map_add, map_sum, Finsupp.weight_apply, map_finsuppSum]
  simp [rowColDiff_wP]

/-- **`𝒦(𝒫)` at the zeta characters is `𝒦(𝒫)` at the dictionary**: `zetaHom` and `dictHom` differ
by `±ε₂` on `row_a`, `col_b` (`dictHom_eq`), and every degree of `𝒦(𝒫)` with a nonzero coefficient
has as many `row` as `col` letters (`rowColDiff_of_kPoly_ne_zero`). So `kEvalP n (zetaHom …)` is
`Σ_γ 𝒦(𝒫)_γ e^γ` at `e^{row_a} = ξ_a`, `e^{col_b} = C_b`, `e^β = q/t` (`dictHom_row`,
`dictHom_col`, `dictHom_bet`). -/
theorem kEvalP_zeta_eq_dict : kEvalP n (zetaHom μ lam hn) = kEvalP n (dictHom μ lam hn) := by
  unfold kEvalP
  refine finsum_congr fun γ => ?_
  by_cases h : kPoly wP (Pideal n) γ = 0
  · simp [h]
  · rw [dictHom_eq, rowColDiff_of_kPoly_ne_zero γ h, zero_smul, add_zero]

end Dict

end

end Zeta

end UnionCorr
