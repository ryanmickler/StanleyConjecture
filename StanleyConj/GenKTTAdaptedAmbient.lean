import StanleyConj.GenKTTLiftBasis
import StanleyConj.GenKTTRebase

/-!
# Ambient coordinates adapted to a basis of quotient linear forms

Let `x` be a basis of the linear forms on the tangent cone of a triple, consisting of weight
vectors. This file constructs coordinates on the ambient space of the triple in two blocks. The
first block restricts to `x` on the cone, and the second block consists of linear equations of the
cone. The ideal of the cone in these coordinates is the kernel of evaluation at `x` and at zero.
The linear equations are needed for the product formula in `notes/geometric_ktt/gktt_weights.md`,
§§1 and 6.
-/

open MvPolynomial

namespace UnionCorr.KTT

/-- Let `P` be ambient coordinates for `T`, and let `x` be a basis of the linear forms of the
cone ring such that `x i` is the class of a polynomial of weight `w i`, of dilation degree one.
Then there are ambient coordinates `Q` for `T` in two finite blocks. The first block is indexed
like `x` and has the weights `w i`. The ideal of the cone in the coordinates `Q` is the kernel
of the evaluation that sends the first block to the `x i` and the second block to zero. -/
theorem adapt_ambient {T : Triple} (P : Ambient T) {ι : Type} [Fintype ι]
    (w : ι → PlaneDegree) (hw : ∀ i, w i .deg = 1)
    (x : ι → MvPolynomial P.Coord ℂ ⧸ P.coneIdeal)
    (hx : Submodule.span ℂ (Set.range x) = linearForms P.coneIdeal)
    (hl : LinearIndependent ℂ x)
    (hh : ∀ i, ∃ f : MvPolynomial P.Coord ℂ, f.IsWeightedHomogeneous P.weight (w i) ∧
      Ideal.Quotient.mk P.coneIdeal f = x i) :
    ∃ (κ : Type) (_ : Fintype κ) (Q : Ambient T) (e : ι ⊕ κ ≃ Q.Coord),
      (∀ i, Q.weight (e (.inl i)) = w i) ∧
      Q.coneIdeal.comap (rename e) = RingHom.ker (aeval (R := ℂ) (Sum.elim x (fun _ : κ => 0))) := by
  obtain ⟨κ, hκ, u, g, hu, hg, hq, hli, hspan⟩ :=
    liftBasis P.homogeneous P.degree w hw x hx hl hh
  obtain ⟨Q, e, he, hQ⟩ := rebase P (Sum.elim w u) (Sum.rec hw hu) g hg hli hspan
  refine ⟨κ, hκ, Q, e, fun i => he (.inl i), ?_⟩
  have hcomp : (Ideal.Quotient.mkₐ ℂ P.coneIdeal).comp (aeval g) =
      aeval (R := ℂ) (Sum.elim x (fun _ : κ => 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact hq i
  rw [hQ, ← hcomp]
  ext f
  rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

end UnionCorr.KTT
