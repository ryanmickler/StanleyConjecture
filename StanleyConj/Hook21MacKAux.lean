import StanleyConj.ZetaTarget
import StanleyConj.UnionFKTheorem

/-!
# `K`-polynomials of tangent cones from equivariant isomorphisms

Lemmas that give the `K`-polynomial of the tangent cone of the union correspondence at a triple from
the `K`-polynomial of `𝒫`, for every triple. They are used by the `K`-theoretic chain for the
L-shaped triples (`Hook21MacKChain.lean`). They are the `K`-theoretic forms of the lemmas of
`GenTangentConeClass.lean` and `ZetaTCYClass.lean`, which serve the proof of `classStrip_of`
(`ZetaClass.lean`).

* `dOp_injective`, `altSumM_injective`: `1 - e^v` and `∏_{v ∈ M} (1 - e^v)` are injective on
  finitely supported functions for nonzero `v`. In the classes, `classStrip_of` cancels nonzero
  products of linear forms. Here the products `∏ (1 - e^v)` are cancelled in the same way, before
  any evaluation, so that weights with no `𝕋`-part cause no division by `0`.
* `kclass_of_hilb_eq`, `kclass_step`, `kclass_step_lin`: the `K`-polynomial forms of
  `class_of_hilb_eq`, `class_step`, `class_step_lin` (`GenTangentConeClass.lean`), with the same
  proofs except the last step.
* `chain_altSumM`: the algebra of the three steps of `classStrip_of` with `∏ (1 - e^v)` in place of
  products of linear forms.
* `kEval_TCY_at`: the `K`-polynomial form of `tcYClass` (`ZetaTCYClass.lean`): at any characters
  `φ` with no total-degree part, `𝒦(TC_0 Y_n)` evaluated at `e^{ε₁} = u`, `e^{ε₂} = v` is `𝒦(𝒫)`
  evaluated through `φ`. It generalizes `StairTC.kEval_TCY` (`UnionStaircaseTC.lean`), the case
  `φ = stairHom n`, with the same proof.
* `eq_top_of_algEquiv`, `eq_top_of_map_rename_inl`: the unit ideal is preserved by isomorphisms of
  quotient rings and detected after adding variables.

These lemmas hold for every triple.

**Sources.** `union_correspondence_note.tex` (version of 7 December 2026), proof of Corollary 6.3
(iii), for `kEval_TCY_at`. The note is ours and unpublished. The other lemmas are proved here from
the definitions.
-/

open MvPolynomial Geo SymFun

namespace UnionCorr

namespace Zeta

namespace MacK

open Classical StairTC

noncomputable section

set_option linter.unusedSectionVars false

/-! ## `∏ (1 - e^v)` is injective on finitely supported functions -/

/-- `D_v f = f - f(· - v)` determines a finitely supported `f` when `v ≠ 0`. -/
theorem dOp_injective {G : Type*} (v : G →₀ ℤ) (hv : v ≠ 0) {f g : (G →₀ ℤ) → ℤ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (h : Geo.dOp v f = Geo.dOp v g) : f = g := by
  funext γ
  by_contra hne
  have hstep : ∀ δ, f δ - g δ = f (δ - v) - g (δ - v) := by
    intro δ
    have := congrFun h δ
    simp only [Geo.dOp] at this
    linarith
  have hiter : ∀ k : ℕ, f (γ - (k : ℤ) • v) - g (γ - (k : ℤ) • v) = f γ - g γ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih, hstep (γ - (k : ℤ) • v)]
      congr 2 <;> · push_cast; rw [add_smul, one_smul, sub_sub]
  have hsub : ∀ k : ℕ, γ - (k : ℤ) • v ∈ Function.support f ∪ Function.support g := by
    intro k
    by_contra hk
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hk
    apply hne
    have := hiter k
    rw [hk.1, hk.2, sub_zero] at this
    linarith
  have hinj : Function.Injective fun k : ℕ => γ - (k : ℤ) • v := by
    intro a b hab
    simp only [sub_right_inj] at hab
    exact_mod_cast smul_left_injective ℤ hv hab
  exact Set.infinite_of_injective_forall_mem hinj hsub (hf.union hg)

/-- `∏_{v ∈ M} (1 - e^v) f` determines a finitely supported `f` when no `v ∈ M` is `0`. -/
theorem altSumM_injective {G : Type*} (M : Multiset (G →₀ ℤ)) (hM : ∀ v ∈ M, v ≠ 0)
    {f g : (G →₀ ℤ) → ℤ} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (h : altSumM M f = altSumM M g) : f = g := by
  induction M using Multiset.induction_on with
  | empty => rwa [altSumM_zero, altSumM_zero] at h
  | cons a M ih =>
    rw [altSumM_cons, altSumM_cons] at h
    exact ih (fun v hv => hM v (Multiset.mem_cons_of_mem hv))
      (dOp_injective a (hM a (Multiset.mem_cons_self a M)) (altSumM_support_finite M f hf)
        (altSumM_support_finite M g hg) h)

/-- One substitution in a chain of identities `∏ (1 - e^v) f = ∏ (1 - e^v) g`. -/
theorem altSumM_trans {G : Type*} {X Y Y' Z : Multiset (G →₀ ℤ)} {f g : (G →₀ ℤ) → ℤ}
    (h : altSumM Y f = altSumM Y' g) (hX : X = Z + Y) : altSumM X f = altSumM (Z + Y') g := by
  rw [hX, altSumM_add, h, ← altSumM_add]

/-- The weights of the coordinates of `α ⊕ β`. -/
theorem univ_map_sum_elim {α β M : Type*} [Fintype α] [Fintype β] (f : α → M) (g : β → M) :
    (Finset.univ : Finset (α ⊕ β)).val.map (Sum.elim f g) =
      (Finset.univ : Finset α).val.map f + (Finset.univ : Finset β).val.map g := by
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  rfl

/-! ## `K`-polynomials from Hilbert functions and isomorphisms -/

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

/-- Two ideals with the same Hilbert function: `∏_τ (1 - e^w) 𝒦(I) = ∏_σ (1 - e^w) 𝒦(J)`. -/
theorem kclass_of_hilb_eq (wσ : σ → TBasis →₀ ℤ) (wτ : τ → TBasis →₀ ℤ)
    (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ)) (h : hilb wσ I = hilb wτ J) :
    altSumM ((Finset.univ : Finset τ).val.map wτ) (kPoly wσ I) =
      altSumM ((Finset.univ : Finset σ).val.map wσ) (kPoly wτ J) := by
  rw [kPoly_eq_altSum, kPoly_eq_altSum, altSum_eq_altSumM, altSum_eq_altSumM, ← altSumM_add,
    ← altSumM_add, add_comm, h]

/-- The `K`-polynomial form of `class_step` (`GenTangentConeClass.lean`): an isomorphism of the
coordinate ring of a cone `I` with that of `TC(K) × ℂ^δ`, equivariant for `𝕋` and the total
degree. Then `I` is homogeneous and `∏_γ (1 - e^w) ∏_δ (1 - e^w) 𝒦(I) = ∏_σ (1 - e^w) 𝒦(TC(K))`,
all weights refined by the total degree. -/
theorem kclass_step {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (wσ : σ → TBasis →₀ ℤ) (wc : γ → TBasis →₀ ℤ) (wd : δ → TBasis →₀ ℤ)
    (hσ : ∀ v, wσ v TBasis.deg = 0) (hc : ∀ v, wc v TBasis.deg = 0)
    (hd : ∀ v, wd v TBasis.deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (K : Ideal (MvPolynomial γ ℂ))
    (hK : IsHomogeneousIdeal (refineW TBasis.deg wc) (tangentConeIdeal K))
    (J : Ideal (MvPolynomial (γ ⊕ δ) ℂ)) (hJK : J = tangentConeIdeal (K.map (rename Sum.inl)))
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (γ ⊕ δ) ℂ ⧸ J))
    (he : IsEquivariant (refineW TBasis.deg wσ) (refineW TBasis.deg (Sum.elim wc wd)) e) :
    IsHomogeneousIdeal (refineW TBasis.deg wσ) I ∧
      altSumM ((Finset.univ : Finset γ).val.map (refineW TBasis.deg wc) +
          (Finset.univ : Finset δ).val.map (refineW TBasis.deg wd))
        (kPoly (refineW TBasis.deg wσ) I) =
      altSumM ((Finset.univ : Finset σ).val.map (refineW TBasis.deg wσ))
        (kPoly (refineW TBasis.deg wc) (tangentConeIdeal K)) := by
  subst hJK
  have hcd : ∀ v, Sum.elim wc wd v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hc v, hd v]
  have hsum : refineW TBasis.deg (Sum.elim wc wd) =
      Sum.elim (refineW TBasis.deg wc) (refineW TBasis.deg wd) := by
    funext v; rcases v with v | v <;> rfl
  have hJ : IsHomogeneousIdeal (refineW TBasis.deg (Sum.elim wc wd))
      (tangentConeIdeal (K.map (rename Sum.inl))) := by
    rw [tangentConeIdeal_map_rename_inl, hsum]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hK
  have hI := (exists_maps_of_equiv _ _ (Window.refineW_ne_zero _ hσ)
    (Window.refineW_ne_zero _ hcd) _ _ hJ e he).1
  have hH := Window.hilb_eq_of_isEquivariant _ _ (Window.refineW_ne_zero _ hσ)
    (Window.refineW_ne_zero _ hcd) _ _ hJ e he
  have hcl := kclass_of_hilb_eq _ _ _ _ hH
  have hm : kPoly (refineW TBasis.deg (Sum.elim wc wd))
      (tangentConeIdeal (K.map (rename Sum.inl))) =
      kPoly (refineW TBasis.deg wc) (tangentConeIdeal K) := by
    rw [tangentConeIdeal_map_rename_inl, hsum,
      kPoly_map_rename_inl _ _ (isPositive_of_deg _ (by
        rintro (v | v)
        · exact refineW_deg _ hc v
        · exact refineW_deg _ hd v)) _ hK]
  rw [hm, hsum, univ_map_sum_elim] at hcl
  exact ⟨hI, hcl⟩

/-- `kclass_step` for an isomorphism that is linear and `𝕋`-equivariant. -/
theorem kclass_step_lin {γ δ : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (wσ : σ → TBasis →₀ ℤ) (wc : γ → TBasis →₀ ℤ) (wd : δ → TBasis →₀ ℤ)
    (hσ : ∀ v, wσ v TBasis.deg = 0) (hc : ∀ v, wc v TBasis.deg = 0)
    (hd : ∀ v, wd v TBasis.deg = 0)
    (I : Ideal (MvPolynomial σ ℂ)) (K : Ideal (MvPolynomial γ ℂ))
    (hK : IsHomogeneousIdeal (refineW TBasis.deg wc) (tangentConeIdeal K))
    (J : Ideal (MvPolynomial (γ ⊕ δ) ℂ)) (hJK : J = tangentConeIdeal (K.map (rename Sum.inl)))
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial (γ ⊕ δ) ℂ ⧸ J)) (hl : IsLinearIso e)
    (he : IsEquivariant wσ (Sum.elim wc wd) e) :
    IsHomogeneousIdeal (refineW TBasis.deg wσ) I ∧
      altSumM ((Finset.univ : Finset γ).val.map (refineW TBasis.deg wc) +
          (Finset.univ : Finset δ).val.map (refineW TBasis.deg wd))
        (kPoly (refineW TBasis.deg wσ) I) =
      altSumM ((Finset.univ : Finset σ).val.map (refineW TBasis.deg wσ))
        (kPoly (refineW TBasis.deg wc) (tangentConeIdeal K)) := by
  have hcd : ∀ v, Sum.elim wc wd v TBasis.deg = 0 := by
    rintro (v | v)
    exacts [hc v, hd v]
  have hsum : refineW TBasis.deg (Sum.elim wc wd) =
      Sum.elim (refineW TBasis.deg wc) (refineW TBasis.deg wd) := by
    funext v; rcases v with v | v <;> rfl
  have hJ : IsHomogeneousIdeal (Sum.elim wc wd) J := by
    apply isHomogeneousIdeal_of_refine _ hcd
    rw [hJK, tangentConeIdeal_map_rename_inl, hsum]
    exact isHomogeneousIdeal_map_rename_inl _ _ _ hK
  exact kclass_step wσ wc wd hσ hc hd I K hK J hJK e (isEquivariant_refine _ _ hJ e hl he)

/-! ## The chain of three isomorphisms -/

/-- The algebra of the proof of `classStrip_of` with `∏ (1 - e^v)` in place of products of linear
forms. With `W`, `M`, `S` the identities given by the three isomorphisms and the balance of the
weights, `∏_{V_T} (1 - e^v) 𝒦(TC_T) = ∏_E (1 - e^v) ∏_{A_T} (1 - e^v) 𝒦(TC_0 Y_n)`. -/
theorem chain_altSumM {G : Type*} {vt ext T gl wA LW hook stairL strip LS : Multiset (G →₀ ℤ)}
    {kTC A H S : (G →₀ ℤ) → ℤ}
    (hW : altSumM (wA + LW) kTC = altSumM (T + gl) A)
    (hM : altSumM (hook + stairL) A = altSumM wA H)
    (hS : altSumM (strip + LS) H = altSumM hook S)
    (hbal : vt + gl = LW + stairL + strip + LS + ext)
    (hR : ∀ v ∈ wA + LW + hook + stairL + strip + LS, v ≠ 0)
    (hf1 : (Function.support (altSumM vt kTC)).Finite)
    (hf2 : (Function.support (altSumM (ext + T) S)).Finite) :
    altSumM vt kTC = altSumM (ext + T) S := by
  apply altSumM_injective (wA + LW + hook + stairL + strip + LS) hR hf1 hf2
  rw [← altSumM_add, ← altSumM_add]
  have e1 := altSumM_trans (X := wA + LW + hook + stairL + strip + LS + vt)
    (Z := vt + hook + stairL + strip + LS) hW (by abel)
  have e2 := altSumM_trans (X := vt + hook + stairL + strip + LS + (T + gl))
    (Z := vt + strip + LS + T + gl) hM (by abel)
  have e3 := altSumM_trans (X := vt + strip + LS + T + gl + wA)
    (Z := vt + T + gl + wA) hS (by abel)
  rw [e1, e2, e3, show vt + T + gl + wA + hook = (vt + gl) + (T + wA + hook) by abel, hbal]
  exact congrArg (fun M => altSumM M S) (by abel1)

/-! ## `𝒦(TC_0 Y_n)` at any characters -/

theorem rhoPhi_eq {n : ℕ} (φ : Wt n →+ (TBasis →₀ ℤ)) (x : Option (GBasis n) →₀ ℤ) :
    rhoPhi φ x = φ (forgetHom n x) + x none • Finsupp.single TBasis.deg 1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, Finsupp.add_apply, add_smul]; abel1
  | single o k =>
    rcases o with _ | b
    · simp [rhoPhi_single_none, forgetHom_single_none]
    · simp [rhoPhi_single_some, forgetHom_single_some]

/-- **The `K`-polynomial of `TC_0 Y_n` at any characters**, the `K`-polynomial form of `tcYClass`
(`union_correspondence_note.tex`, proof of Cor. 6.3 (iii)). For `n ≥ 3`, with `YnClassEq n`
(`𝒦(Y_n) = 𝒦(𝒫)`), and any additive `φ` from the weights of the torus of rank `2n` to those of
`𝕋` with no total-degree part: the `K`-polynomial of the tangent cone of `Y_n` at `0`, in the
grading by `𝕋` through `φ` and the total degree, evaluated at `e^{ε₁} = u`, `e^{ε₂} = v`, is
`Σ_γ 𝒦(𝒫)_γ u^{φ(γ)₁} v^{φ(γ)₂}`. -/
theorem kEval_TCY_at (n : ℕ) (hn : 3 ≤ n) (hY : YnClassEq n) (φ : Wt n →+ (TBasis →₀ ℤ))
    (hφ : ∀ γ, φ γ TBasis.deg = 0) {F : Type*} [Field F] (u v : F) :
    kEval u v (kPoly (refineW TBasis.deg (fun m => φ (wY m))) (tangentConeIdeal (Yideal n))) =
      ∑ᶠ γ : Wt n, (kPoly wP (Pideal n) γ : F) * u ^ (φ γ TBasis.e1) * v ^ (φ γ TBasis.e2) := by
  have hpos : IsPositiveGrading (refineW TBasis.deg (fun m => φ (wY m))) :=
    isPositive_of_deg _ (refineW_deg _ (fun m => hφ _))
  have hk : kPoly (refineW TBasis.deg (fun m => φ (wY m))) (tangentConeIdeal (Yideal n)) =
      kPush (rhoPhi φ) (wYR n) (tangentConeIdeal (Yideal n)) := by
    rw [← kPoly_comp (wYR n) (rhoPhi φ) (wYR_positive n hn) (by rw [rhoPhi_wYR]; exact hpos)
      _ (TCY_homogeneous_wYR n), rhoPhi_wYR]
  have hfin := kPoly_support_finite (wYR n) (wYR_positive n hn) _ (TCY_homogeneous_wYR n)
  rw [hk, ← kPoly_TCY n hn hY, kPoly_wY_push n hn]
  unfold kEval kPush
  simp_rw [mul_assoc]
  rw [finsum_push (rhoPhi φ) _ hfin (fun δ => u ^ δ TBasis.e1 * v ^ δ TBasis.e2),
    finsum_push (forgetHom n) _ hfin
      (fun ζ => u ^ (φ ζ TBasis.e1) * v ^ (φ ζ TBasis.e2))]
  refine finsum_congr fun x => ?_
  rw [rhoPhi_eq]
  simp

/-! ## The unit ideal under isomorphisms -/

/-- An isomorphism of quotient rings sends the unit ideal to the unit ideal. -/
theorem eq_top_of_algEquiv {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (e : (MvPolynomial σ ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial τ ℂ ⧸ J)) (h : I = ⊤) : J = ⊤ := by
  rw [← Ideal.Quotient.subsingleton_iff] at h ⊢
  exact e.symm.toEquiv.subsingleton

/-- An ideal whose extension to more variables is the unit ideal is the unit ideal. -/
theorem eq_top_of_map_rename_inl {α β : Type*} (J : Ideal (MvPolynomial α ℂ))
    (h : J.map (rename (Sum.inl : α → α ⊕ β)) = ⊤) : J = ⊤ := by
  rw [← Window.comap_map_rename_inl (β := β) J, h, Ideal.comap_top]

end

end MacK

end Zeta

end UnionCorr
