import StanleyConj.HookRibbonConeQuotient

/-!
# Comparing characters through a common grading

One grading of a matrix cone comes from the ambient torus of
the union, with total degree recorded. Another comes from
the torus of the matrix germ, which need not include ordinary scalar
dilation. We compare evaluations that agree on the coordinate weights.
We use the two gradings together before evaluating. The resulting
comparison needs no map between their character lattices and imposes
no positivity requirement on the final specialization.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {B L G : Type} {K : Type*} [Field K]

/-- Every degree occurring in a K-polynomial is the weight of a
monomial in ambient coordinates. No positivity hypothesis is needed. -/
theorem exists_weight_of_kPoly_ne_zero [Fintype B]
    (w : B → L →₀ ℤ) (I : Ideal (MvPolynomial B ℂ)) {γ : L →₀ ℤ}
    (h : kPoly w I γ ≠ 0) : ∃ d : B →₀ ℕ, Finsupp.weight w d = γ := by
  obtain ⟨S,_,hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have ex : ∃ d : B →₀ ℕ, Finsupp.weight w d = γ - ∑ i ∈ S, w i := by
    by_contra! hn
    have he := KTheory.hilb_eq_zero_of_no_monomial w I _ hn
    exact hs (by rw [he]; simp)
  obtain ⟨d,hd⟩ := ex
  refine ⟨d + ∑ i ∈ S, Finsupp.single i 1, ?_⟩
  simp only [map_add, map_sum, Finsupp.weight_single, one_smul, hd, sub_add_cancel]

/-- Two evaluations on one lattice agree on the numerator if
they are multiplicative and agree on every coordinate. -/
theorem eval_kPoly_congr [Fintype B] (w : B → L →₀ ℤ) (I : Ideal (MvPolynomial B ℂ))
    (f g : (L →₀ ℤ) → K) (hf : f 0 = 1) (hg : g 0 = 1)
    (mf : ∀ x y, f (x+y) = f x * f y) (mg : ∀ x y, g (x+y) = g x * g y)
    (he : ∀ i, f (w i) = g (w i)) :
    (∑ᶠ γ, (kPoly w I γ : K) * f γ) = ∑ᶠ γ, (kPoly w I γ : K) * g γ := by
  refine finsum_congr fun γ => ?_
  by_cases hz : kPoly w I γ = 0
  · simp [hz]
  obtain ⟨d,rfl⟩ := exists_weight_of_kPoly_ne_zero w I hz
  congr 1
  clear hz
  induction d using Finsupp.induction_linear with
  | zero => simp [hf,hg]
  | add x y hx hy => rw [map_add,mf,mg,hx,hy]
  | single i n =>
    rw [Finsupp.weight_single]
    induction n with
    | zero => simp [hf,hg]
    | succ n ih => rw [succ_nsmul,mf,mg,ih,he]

/-- An ideal homogeneous for two gradings is homogeneous for
their common refinement whenever the two projections together
distinguish all refined weights. -/
theorem homogeneous_common {T : Type} (r : B → T →₀ ℤ)
    (π : (T →₀ ℤ) →+ (G →₀ ℤ)) (ρ : (T →₀ ℤ) →+ (L →₀ ℤ))
    (inj : ∀ x y, π x = π y → ρ x = ρ y → x = y)
    (I : Ideal (MvPolynomial B ℂ)) (hp : IsHomogeneousIdeal (fun i => π (r i)) I)
    (hq : IsHomogeneousIdeal (fun i => ρ (r i)) I) :
    IsHomogeneousIdeal r I := by
  classical
  intro f hf γ
  have eq : weightedHomogeneousComponent r γ f =
      weightedHomogeneousComponent (fun i => π (r i)) (π γ)
        (weightedHomogeneousComponent (fun i => ρ (r i)) (ρ γ) f) := by
    ext d
    simp only [coeff_weightedHomogeneousComponent, weight_comp]
    split_ifs <;> first | rfl | exact False.elim (by solve_by_elim [inj,congrArg])
  rw [eq]
  exact hp _ (hq _ hf _) _

/-- **Change of grading for a restricted K-class.** The ambient
coordinates may have unrelated positive gradings if both make the
scheme ideal homogeneous and the two evaluations agree on coordinates. -/
theorem eval_kPoly_of_common [Fintype B] [DecidableEq B]
    (w : B → G →₀ ℤ) (v : B → L →₀ ℤ) (I : Ideal (MvPolynomial B ℂ))
    (hw : IsPositiveGrading w) (hv : IsPositiveGrading v)
    (hI : IsHomogeneousIdeal w I) (hJ : IsHomogeneousIdeal v I)
    (f : (G →₀ ℤ) → K) (g : (L →₀ ℤ) → K) (hf : f 0 = 1) (hg : g 0 = 1)
    (mf : ∀ x y, f (x+y) = f x * f y) (mg : ∀ x y, g (x+y) = g x * g y)
    (he : ∀ i, f (w i) = g (v i)) :
    (∑ᶠ γ, (kPoly w I γ : K) * f γ) = ∑ᶠ γ, (kPoly v I γ : K) * g γ := by
  let e : ((G ⊕ L) →₀ ℤ) ≃ₗ[ℤ] (G →₀ ℤ) × (L →₀ ℤ) :=
    Finsupp.sumFinsuppLEquivProdFinsupp ℤ
  let r := fun i => e.symm (w i,v i)
  let π := (AddMonoidHom.fst _ _).comp e.toLinearMap.toAddMonoidHom
  let ρ := (AddMonoidHom.snd _ _).comp e.toLinearMap.toAddMonoidHom
  have ep : (fun i => π (r i)) = w := by
    funext i
    exact congrArg Prod.fst (e.apply_symm_apply (w i,v i))
  have eq : (fun i => ρ (r i)) = v := by
    funext i
    exact congrArg Prod.snd (e.apply_symm_apply (w i,v i))
  have hr : IsPositiveGrading r := by
    obtain ⟨χ,hχ⟩ := hw
    exact ⟨χ.comp π,fun i => by rw [AddMonoidHom.comp_apply, congrFun ep i]; exact hχ i⟩
  have hi := homogeneous_common r π ρ (fun _ _ x y => e.injective (Prod.ext x y))
    I (ep.symm ▸ hI) (eq.symm ▸ hJ)
  have fin := kPoly_support_finite r hr I hi
  have kp := kPoly_comp r π hr (ep.symm ▸ hw) I hi
  have kq := kPoly_comp r ρ hr (eq.symm ▸ hv) I hi
  rw [ep] at kp
  rw [eq] at kq
  rw [kp,kq]
  refine (finsum_push π _ fin f).trans (Eq.trans ?_ (finsum_push ρ _ fin g).symm)
  exact eval_kPoly_congr r I (fun x => f (π x)) (fun y => g (ρ y))
    (by rw [map_zero,hf]) (by rw [map_zero,hg]) (fun x y => by rw [map_add,mf])
    (fun x y => by rw [map_add,mg]) (fun i => by rw [congrFun ep i,congrFun eq i,he])

end SymFun.HookRibbon.Characters
