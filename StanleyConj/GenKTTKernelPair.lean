import StanleyConj.GenKTTProductKernel
import StanleyConj.GenKTTLinearForms

/-!
# Paired equations in ambient coordinates

This file gives two applications of `prodIdeal_comap_aeval`. The first computes the relations
among generators chosen separately in two quotient rings, as elements of the ring of the product.
The second renames the two sets of variables separately. Both are equalities of ideals, used for
the product of cones in (1) of `notes/geometric_ktt/gktt_weights.md`, §1.
-/

namespace UnionCorr.KTT

open MvPolynomial

variable {σ τ ι κ : Type}

/-- The relations among polynomial classes in a quotient are the inverse
image of its ideal under substitution of the chosen representatives. -/
private theorem ker_aeval_mk (I : Ideal (MvPolynomial σ ℂ)) (p : ι → MvPolynomial σ ℂ) :
    RingHom.ker (aeval (R := ℂ) (fun i => Ideal.Quotient.mk I (p i))) =
      I.comap (aeval (R := ℂ) p) := by
  change RingHom.ker (aeval (R := ℂ) (fun i => Ideal.Quotient.mkₐ ℂ I (p i))) = _
  rw [← comp_aeval]
  ext f
  rw [RingHom.mem_ker, AlgHom.comp_apply, Ideal.mem_comap]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Suppose the span of the classes of the polynomials `p i` in `ℂ[σ]/I` contains all linear
forms, and likewise for the classes of the `q j` in `ℂ[τ]/J`. The ideal of relations among all
these classes in the coordinate ring of the product is the product ideal of the two ideals of
relations. The polynomials may be nonlinear, and some of them may lie in the ideals. -/
theorem paired_kernel (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (p : ι → MvPolynomial σ ℂ) (q : κ → MvPolynomial τ ℂ)
    (hp : linearForms I ≤ Submodule.span ℂ (Set.range (fun i => Ideal.Quotient.mk I (p i))))
    (hq : linearForms J ≤ Submodule.span ℂ (Set.range (fun j => Ideal.Quotient.mk J (q j)))) :
    RingHom.ker (aeval (R := ℂ) (Sum.elim
      (fun i => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inl (p i)))
      (fun j => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inr (q j))))) =
    prodIdeal (RingHom.ker (aeval (R := ℂ) (fun i => Ideal.Quotient.mk I (p i))))
      (RingHom.ker (aeval (R := ℂ) (fun j => Ideal.Quotient.mk J (q j)))) := by
  have h := prodIdeal_comap_aeval I J p q
    (by rw [comp_aeval]; exact aeval_surjective_of_linearForms_le _ hp)
    (by rw [comp_aeval]; exact aeval_surjective_of_linearForms_le _ hq)
  rw [ker_aeval_mk I, ker_aeval_mk J, ← h, ← ker_aeval_mk]
  congr 2
  funext i
  cases i <;> rfl

/-- Renaming the two sets of variables by bijections `e` and `f` takes the product ideal to the
product of the two renamed ideals. -/
theorem prodIdeal_comap_rename (I : Ideal (MvPolynomial σ ℂ)) (J : Ideal (MvPolynomial τ ℂ))
    (e : ι ≃ σ) (f : κ ≃ τ) :
    (prodIdeal I J).comap (rename (Equiv.sumCongr e f)) =
      prodIdeal (I.comap (rename e)) (J.comap (rename f)) := by
  have h := prodIdeal_comap_aeval I J (X ∘ e) (X ∘ f)
    (by
      rw [← rename_eq_aeval]
      exact (Ideal.Quotient.mkₐ_surjective ℂ I).comp (rename_surjective e e.surjective))
    (by
      rw [← rename_eq_aeval]
      exact (Ideal.Quotient.mkₐ_surjective ℂ J).comp (rename_surjective f f.surjective))
  rw [← rename_eq_aeval e, ← rename_eq_aeval f] at h
  refine Eq.trans ?_ h
  congr 1
  apply MvPolynomial.algHom_ext
  rintro (i | j) <;> simp

end UnionCorr.KTT
