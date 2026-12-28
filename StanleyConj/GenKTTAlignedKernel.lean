import StanleyConj.GenKTTKernelPair

/-!
# Equations of the product after matching linear equations

In adapted coordinates (`GenKTTAdaptedAmbient`) the ideal of each cone is the kernel of an
evaluation that sends the basis coordinates to given linear forms and the additional coordinates
to zero. This file compares the kernel for the parent with the kernels for the two children. If
the coordinates are matched so that the evaluations agree, the ideal of the parent is the product
ideal. This is an equality of ideals and includes the linear equations.
-/

namespace UnionCorr.KTT
open MvPolynomial
variable {σ τ ι κ α β γ : Type} {S : Type} [CommRing S] [Algebra ℂ S]

/-- Adding variables sent to zero retains a spanning family and does
not change evaluation on any of the original variables. -/
private theorem add_zero_span {I : Ideal (MvPolynomial σ ℂ)}
    (p : ι → MvPolynomial σ ℂ)
    (hp : linearForms I ≤ Submodule.span ℂ (Set.range (fun i => Ideal.Quotient.mk I (p i))))
    (α : Type) : linearForms I ≤ Submodule.span ℂ
      (Set.range (fun i => Ideal.Quotient.mk I (Sum.elim p (fun _ : α => 0) i))) := by
  apply hp.trans
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inl i,rfl⟩

/-- Let `e` be an isomorphism from an algebra `S` to the coordinate ring of the product of two
schemes with ideals `I` and `J`. In the application `S` is the cone ring of the parent. Suppose
`e` sends `a i` to the class of `p i`, a polynomial in the first variables, and `b j` to
the class of `q j`, a polynomial in the second variables. Suppose also that the classes of the
`p i` in `ℂ[σ]/I` and of the `q j` in `ℂ[τ]/J` span all linear forms of these rings.

Add variables indexed by `γ` for the parent and by `α` and `β` for the two factors, all
evaluated at zero. Let `d` be a bijection of the index sets under which the evaluations agree.
After renaming the variables along `d`, the kernel of evaluation for the parent is the product
ideal of the two kernels for the factors. -/
theorem aligned_kernel {I : Ideal (MvPolynomial σ ℂ)} {J : Ideal (MvPolynomial τ ℂ)}
    (e : S ≃ₐ[ℂ] (MvPolynomial (σ ⊕ τ) ℂ ⧸ prodIdeal I J))
    (a : ι → S) (b : κ → S) (p : ι → MvPolynomial σ ℂ) (q : κ → MvPolynomial τ ℂ)
    (hp : linearForms I ≤ Submodule.span ℂ (Set.range (fun i => Ideal.Quotient.mk I (p i))))
    (hq : linearForms J ≤ Submodule.span ℂ (Set.range (fun j => Ideal.Quotient.mk J (q j))))
    (ha : ∀ i, e (a i) = Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inl (p i)))
    (hb : ∀ j, e (b j) = Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inr (q j)))
    (d : (ι ⊕ α) ⊕ (κ ⊕ β) ≃ (ι ⊕ κ) ⊕ γ)
    (hd : ∀ i, Sum.elim (Sum.elim a b) (fun _ => 0) (d i) =
      Sum.elim (Sum.elim a (fun _ => 0)) (Sum.elim b (fun _ => 0)) i) :
    (RingHom.ker (aeval (R := ℂ) (Sum.elim (Sum.elim a b) (fun _ : γ => 0)))).comap
        (rename d) =
      prodIdeal (RingHom.ker (aeval (R := ℂ) (Sum.elim
        (fun i => Ideal.Quotient.mk I (p i)) (fun _ : α => 0))))
        (RingHom.ker (aeval (R := ℂ) (Sum.elim
          (fun i => Ideal.Quotient.mk J (q i)) (fun _ : β => 0)))) := by
  let x := Sum.elim (Sum.elim a b) (fun _ : γ => 0)
  let u := Sum.elim p (fun _ : α => 0)
  let v := Sum.elim q (fun _ : β => 0)
  have he : e.toAlgHom.comp ((aeval (R := ℂ) x).comp (rename d)) =
      aeval (R := ℂ) (Sum.elim
        (fun i => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inl (u i)))
        (fun j => Ideal.Quotient.mk (prodIdeal I J) (rename Sum.inr (v j)))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
    dsimp only [x,AlgEquiv.coe_toAlgHom]
    rw [hd]
    rcases i with (i|i)|(j|j) <;> simp [u,v,ha,hb]
  have hr := paired_kernel I J u v (add_zero_span p hp α) (add_zero_span q hq β)
  have h₁ : (fun i => Ideal.Quotient.mk I (u i)) =
      Sum.elim (fun i => Ideal.Quotient.mk I (p i)) (fun _ : α => 0) := by
    funext i
    cases i <;> simp [u]
  have h₂ : (fun j => Ideal.Quotient.mk J (v j)) =
      Sum.elim (fun j => Ideal.Quotient.mk J (q j)) (fun _ : β => 0) := by
    funext j
    cases j <;> simp [v]
  rw [← he,h₁,h₂] at hr
  refine Eq.trans ?_ hr
  ext f
  simp only [Ideal.mem_comap,RingHom.mem_ker,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,
    map_eq_zero_iff e e.injective,x]

end UnionCorr.KTT
