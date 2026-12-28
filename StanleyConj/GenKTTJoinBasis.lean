import StanleyConj.GenKTTAlignedKernel
import StanleyConj.GenKTTAmbientMatch
import StanleyConj.GenKTTAdaptedAmbient
import StanleyConj.GenKTTLinearFactors
import StanleyConj.GenKTTPureForms

/-!
# Matching the ambient equations in Geometric KTT

This file contains two steps of the construction of simultaneous coordinates in
`GenKTTAmbientTheorem`. The first shows that the two families of linear forms from
`GenKTTPureForms` are bases of the linear forms on the cones of `A` and `B` (`child_bases`). The
second forms `SplitCoordinates` from a matching of index sets that preserves horizontal weights
and identifies the ideals (`splitCoordinates_of_reindex`).
-/

namespace UnionCorr.KTT
open MvPolynomial Geo
variable {T A B : Triple} {ι κ α β γ : Type}

/-- Let the ambient coordinates of `T`, `A` and `B` be indexed by `(ι ⊕ κ) ⊕ γ`, `ι ⊕ α` and
`κ ⊕ β`, and let `d` be a bijection between the index sets of the children and of the parent.
If `d` preserves horizontal weights and takes the ideal of the cone of `T` to the ideal of the
product of the cones of `A` and `B`, then `T`, `A` and `B` have simultaneous coordinates. -/
theorem splitCoordinates_of_reindex (P : Ambient T) (Q : Ambient A) (R : Ambient B)
    (p : (ι ⊕ κ) ⊕ γ ≃ P.Coord) (q : ι ⊕ α ≃ Q.Coord) (r : κ ⊕ β ≃ R.Coord)
    (d : (ι ⊕ α) ⊕ (κ ⊕ β) ≃ (ι ⊕ κ) ⊕ γ)
    (hw : ∀ i, P.weight (p (d i)) .e1 =
      Sum.elim (fun i => Q.weight (q i) .e1) (fun j => R.weight (r j) .e1) i)
    (he : (P.coneIdeal.comap (rename p)).comap (rename d) =
      prodIdeal (Q.coneIdeal.comap (rename q)) (R.coneIdeal.comap (rename r))) :
    Nonempty (SplitCoordinates T A B) := by
  let u := Equiv.sumCongr q r
  let j := u.symm.trans (d.trans p)
  refine ⟨⟨P,Q,R,j,?_,?_⟩⟩
  · apply Ideal.comap_injective_of_surjective (rename u) (rename_surjective u u.surjective)
    rw [show u = Equiv.sumCongr q r from rfl,prodIdeal_comap_rename,← he]
    ext f
    simp only [Ideal.mem_comap,rename_rename]
    have h : j ∘ Equiv.sumCongr q r = p ∘ d := by
      funext i
      change p (d (u.symm (u i))) = _
      rw [u.symm_apply_apply]
      rfl
    rw [h]
  · intro i
    obtain ⟨z,rfl⟩ := u.surjective i
    change P.weight (p (d (u.symm (u z)))) .e1 = _
    rw [u.symm_apply_apply,hw]
    cases z <;> rfl

/-- Let `e` be a linear isomorphism from the cone ring of `T` to the ring of the product of the
cones of `A` and `B`. Let the families `a` and `b` together be a basis of the linear forms of
the first ring. Suppose `e (a i)` is the class of a linear form `p i` in the variables of `A`,
and `e (b j)` that of a linear form `q j` in the variables of `B`. If the monomial points of
`A` and `B` lie on their union correspondences, then the classes of the `p i` are a basis of
the linear forms on the cone of `A`, and those of the `q j` on the cone of `B`. -/
theorem child_bases (Q : Ambient A) (R : Ambient B) (ha : A.OnU) (hb : B.OnU)
    {P : Ambient T} {e : (MvPolynomial P.Coord ℂ ⧸ P.coneIdeal) ≃ₐ[ℂ]
      (MvPolynomial (Q.Coord ⊕ R.Coord) ℂ ⧸ prodIdeal Q.coneIdeal R.coneIdeal)}
    (he : IsLinearIso e) (a : ι → MvPolynomial P.Coord ℂ ⧸ P.coneIdeal)
    (b : κ → MvPolynomial P.Coord ℂ ⧸ P.coneIdeal)
    (p : ι → MvPolynomial Q.Coord ℂ) (q : κ → MvPolynomial R.Coord ℂ)
    (hp : ∀ i, (p i).IsHomogeneous 1) (hq : ∀ j, (q j).IsHomogeneous 1)
    (hx : ∀ i, e (a i) = Ideal.Quotient.mk (prodIdeal Q.coneIdeal R.coneIdeal)
      (rename Sum.inl (p i)))
    (hy : ∀ j, e (b j) = Ideal.Quotient.mk (prodIdeal Q.coneIdeal R.coneIdeal)
      (rename Sum.inr (q j)))
    (hl : LinearIndependent ℂ (Sum.elim a b))
    (hs : Submodule.span ℂ (Set.range (Sum.elim a b)) = linearForms P.coneIdeal) :
    (Submodule.span ℂ (Set.range fun i => Ideal.Quotient.mk Q.coneIdeal (p i)) =
      linearForms Q.coneIdeal ∧ LinearIndependent ℂ (fun i => Ideal.Quotient.mk Q.coneIdeal (p i))) ∧
    (Submodule.span ℂ (Set.range fun j => Ideal.Quotient.mk R.coneIdeal (q j)) =
      linearForms R.coneIdeal ∧ LinearIndependent ℂ (fun j => Ideal.Quotient.mk R.coneIdeal (q j))) := by
  have h : e.toLinearEquiv.toLinearMap ∘ Sum.elim a b = Sum.elim
      (fun i => Ideal.Quotient.mk (prodIdeal Q.coneIdeal R.coneIdeal) (rename Sum.inl (p i)))
      (fun j => Ideal.Quotient.mk (prodIdeal Q.coneIdeal R.coneIdeal) (rename Sum.inr (q j))) := by
    funext i
    exact Sum.rec hx hy i
  apply linearFactors (ambient_origin Q ha) (ambient_origin R hb) p q hp hq
  · rw [← h,Set.range_comp,← Submodule.map_span,hs]
    exact he.map_linearForms (isHomogeneousIdeal_prodIdeal _ _ _ _ Q.homogeneous R.homogeneous)
      (Sum.rec Q.degree R.degree)
  · rw [← h]
    exact hl.map' _ (LinearMap.ker_eq_bot.mpr e.injective)

end UnionCorr.KTT
