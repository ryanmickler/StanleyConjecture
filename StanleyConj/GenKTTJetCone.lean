import StanleyConj.GenKTTJetTransport
import StanleyConj.GenKTTJetCenter
import StanleyConj.GenKTTJetInitial

/-!
# The linear part of jet transport and the union tangent cones

Let `E` be a `JetTransport` from the jets at `q` to the jets at `p`. In coordinates centered at the
two points its linear part is a substitution by linear forms. We prove that this substitution takes
the tangent cone ideal of the union at `q` into the tangent cone ideal at `p`.

To obtain the hypotheses of `GenKTTJetInitial` at order `n`, we lift the transport of order
`max 2 n` to a polynomial substitution. This substitution has the given linear part and takes the
union equations at `q` to union equations at `p` modulo terms of degree at least `n`.
`GenKTTConeTransport` applies the result to `E` and to its inverse and obtains an isomorphism of the
two cones.
-/

namespace UnionCorr.KTT

open MvPolynomial

variable {T : Triple} {p q : T.V → ℂ}

/-- Lift the pullback of the centered variables to polynomials at order
`n`. Compatibility of the jet transport makes this one substitution
represent the centered pullback on all polynomials at each order `m ≤ n`. -/
private theorem JetTransport.lift_centered (E : JetTransport T p q) (n : ℕ) :
    ∃ F : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial T.V ℂ,
      ∀ m ≤ n, ∀ f, Ideal.Quotient.mk (degGe m) (F f) =
        jetCenter p m (E.pull m ((jetCenter q m).symm (Ideal.Quotient.mk (degGe m) f))) := by
  let P := (E.pull n).toAlgHom.comp
    ((Ideal.Quotient.mkₐ ℂ (WGA.ptIdeal q ^ n)).comp (Window.transl (-q)))
  choose y hy using fun i : T.V => Ideal.Quotient.mk_surjective (P (X i))
  let G : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial T.V ℂ := aeval y
  have he : (Ideal.Quotient.mkₐ ℂ (WGA.ptIdeal p ^ n)).comp G = P := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, show G (X i) = y i from aeval_X _ _]
    exact hy i
  refine ⟨(Window.transl p).comp G, fun m hmn f => ?_⟩
  have hg : Ideal.Quotient.mk (WGA.ptIdeal p ^ n) (G f) =
      E.pull n (Ideal.Quotient.mk (WGA.ptIdeal q ^ n) (Window.transl (-q) f)) :=
    AlgHom.congr_fun he f
  have ht := E.truncate hmn (Ideal.Quotient.mk (WGA.ptIdeal q ^ n) (Window.transl (-q) f))
  rw [← hg] at ht
  exact congrArg (jetCenter p m) ht

/-- Let `L` be a substitution by linear forms that agrees with the transport `E` in centered
coordinates, modulo terms of degree at least two. Then `L` takes the tangent cone ideal of the union
at `q` into the tangent cone ideal of the union at `p`. These are the ideals of the scheme cones,
not their radicals. Equality follows from the same statement for the inverse transport. -/
theorem JetTransport.tcAt_map_mem (E : JetTransport T p q)
    (L : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial T.V ℂ)
    (hlin : ∀ i, (L (X i)).IsHomogeneous 1)
    (hL : ∀ f, jetCenter p 2 (E.pull 2 ((jetCenter q 2).symm
      (Ideal.Quotient.mk (degGe 2) f))) = Ideal.Quotient.mk (degGe 2) (L f)) :
    ∀ f ∈ tcAt (unionIdeal T.1 T.2.1 T.2.2) q,
      L f ∈ tcAt (unionIdeal T.1 T.2.1 T.2.2) p := by
  unfold tcAt
  apply tangentCone_map_mem_of_jets _ _ L hlin
  intro n
  obtain ⟨F, hF⟩ := E.lift_centered (max 2 n)
  refine ⟨F, fun i => ?_, fun f hf => ?_⟩
  · exact Ideal.Quotient.eq.mp ((hF 2 (le_max_left _ _) (X i)).trans (hL _))
  · rw [WGA.ChartNum.mem_map_transl_iff] at hf
    have hp := (E.equations n (Ideal.Quotient.mk _ (Window.transl (-q) f))).mpr
      (Ideal.mem_map_of_mem _ hf)
    obtain ⟨g, hg, he⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp hp
    have hd : F f - Window.transl p g ∈ degGe n := by
      apply Ideal.Quotient.eq.mp
      rw [hF n (le_max_right _ _) f, jetCenter_symm_mk, ← he, jetCenter_mk]
    exact Submodule.mem_sup.mpr
      ⟨_, Ideal.mem_map_of_mem (Window.transl p) hg, _, hd, add_sub_cancel _ _⟩

end UnionCorr.KTT
