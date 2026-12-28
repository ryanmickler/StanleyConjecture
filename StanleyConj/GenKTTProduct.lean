import StanleyConj.GenTangentCone

/-!
# The K-polynomial of the scheme product in Geometric KTT

In *The correction in Geometric KTT and the equivariant Macdonald coefficient*
(`notes/geometric_ktt/gktt_weights.md`, 27 December 2026, §6, proof of (2)),
the K-polynomials multiply before specialization and normalization. Here we prove this step
for two homogeneous ideals in disjoint variables with a common positive grading. We identify
`prodIdeal` with `Geo.extSum` and use the convolution of graded Hilbert functions in
`Geo.ProductAux`. Both schemes may be nonreduced.
-/

open MvPolynomial Geo

namespace UnionCorr.KTT

open StairTC.FreeAux

variable {B C L : Type}

/-- The right summand is the set of negative coordinates for the splitting by `Sum.isLeft`. -/
private def inrEquiv : C ≃ MinusC (Sum.isLeft : B ⊕ C → Bool) where
  toFun c := ⟨Sum.inr c, rfl⟩
  invFun x := x.1.getRight (Sum.isLeft_eq_false.mp x.2)
  left_inv _ := rfl
  right_inv x := by
    obtain ⟨x | x, hx⟩ := x
    · simp at hx
    · rfl

/-- Renaming the two sets of variables by their inclusions identifies the product ideal
with the sum of the extended ideals for the splitting by `Sum.isLeft`. -/
private theorem prodIdeal_eq_extSum (I : Ideal (MvPolynomial B ℂ)) (J : Ideal (MvPolynomial C ℂ)) :
    prodIdeal I J = extSum Sum.isLeft (I.map (renameEquiv ℂ (inlEquiv (β := C))))
      (J.map (renameEquiv ℂ (inrEquiv (B := B)))) := by
  have hmap {σ τ : Type} (K : Ideal (MvPolynomial σ ℂ)) (e : σ ≃ τ) (f : τ → B ⊕ C) :
      (K.map (renameEquiv ℂ e)).map (rename f) = K.map (rename (f ∘ e)) := by
    change (K.map (rename e)).map (rename f) = _
    rw [Ideal.map_mapₐ, rename_comp_rename]
  rw [extSum, inclPlus, inclMinus, hmap, hmap]
  rfl

/-- Renaming the variables by a bijection preserves homogeneity when each source variable
has the weight of its image. -/
private theorem isHomogeneousIdeal_map_renameEquiv (e : B ≃ C) (v : C → L →₀ ℤ)
    (I : Ideal (MvPolynomial B ℂ)) (hI : IsHomogeneousIdeal (fun b => v (e b)) I) :
    IsHomogeneousIdeal v (I.map (renameEquiv ℂ e)) :=
  KWReverse.isHomogeneous_map_equiv _ v _ (KWReverse.isWH_rename_equiv e v) I hI

/-- If each factor ideal is homogeneous for its own weights, the ideal of the scheme product
is homogeneous for the combined weights. This holds without positivity of the grading. -/
theorem isHomogeneousIdeal_prodIdeal [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C]
    [DecidableEq L] (w : B → L →₀ ℤ) (v : C → L →₀ ℤ)
    (I : Ideal (MvPolynomial B ℂ)) (J : Ideal (MvPolynomial C ℂ))
    (hI : IsHomogeneousIdeal w I) (hJ : IsHomogeneousIdeal v J) :
    IsHomogeneousIdeal (Sum.elim w v) (prodIdeal I J) := by
  have hleft := StairTC.isHomogeneousIdeal_map_rename_inl w v I hI
  have hright : IsHomogeneousIdeal (Sum.elim w v) (J.map (rename Sum.inr)) := by
    let e := Equiv.sumComm C B
    have he : (fun x => Sum.elim w v (e x)) = Sum.elim v w := by
      funext x
      cases x <;> rfl
    have hmap : J.map (rename (Sum.inr : C → B ⊕ C)) =
        (J.map (rename Sum.inl)).map (rename e) := by
      rw [Ideal.map_mapₐ, rename_comp_rename]
      rfl
    rw [hmap]
    refine isHomogeneousIdeal_map_renameEquiv e (Sum.elim w v) _ ?_
    rw [he]
    exact StairTC.isHomogeneousIdeal_map_rename_inl v w J hJ
  intro f hf γ
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (hleft a ha γ)) (Ideal.mem_sup_right (hright b hb γ))

/-- For homogeneous ideals and a positive grading on the combined variables, the coefficient
of degree `γ` in the K-polynomial of the scheme product is the convolution of the two
K-polynomial coefficients. The two factors may have weights in the same degrees. -/
theorem kPoly_prodIdeal [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] [DecidableEq L]
    (w : B → L →₀ ℤ) (v : C → L →₀ ℤ)
    (I : Ideal (MvPolynomial B ℂ)) (J : Ideal (MvPolynomial C ℂ))
    (hp : IsPositiveGrading (Sum.elim w v))
    (hI : IsHomogeneousIdeal w I) (hJ : IsHomogeneousIdeal v J) (γ : L →₀ ℤ) :
    kPoly (Sum.elim w v) (prodIdeal I J) γ = ∑ᶠ α, kPoly w I α * kPoly v J (γ - α) := by
  let W := Sum.elim w v
  let pos : B ⊕ C → Bool := Sum.isLeft
  let Ip := I.map (renameEquiv ℂ (inlEquiv (β := C)))
  let Im := J.map (renameEquiv ℂ (inrEquiv (B := B)))
  have hc := ProductAux.hilb_extSum_conv W hp pos Ip Im
    (isHomogeneousIdeal_map_renameEquiv inlEquiv (fun m : PlusC pos => W m.1) I hI)
    (isHomogeneousIdeal_map_renameEquiv inrEquiv (fun m : MinusC pos => W m.1) J hJ)
  rw [prodIdeal_eq_extSum, ProductAux.kPoly_conv_of_hilb W pos _ Ip Im
    (fun δ => (hc δ).1) (fun δ => (hc δ).2) γ]
  simp only [Ip, Im, KWReverse.kPoly_map_rename]
  rfl

end UnionCorr.KTT
