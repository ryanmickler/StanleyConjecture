import StanleyConj.WGADefs
import StanleyConj.GenTangentCone

/-!
# The algebraic window germ theorem: tangent cones and the local ring

`TCLocalIdeal` (`WGADefs.lean`): the ideal of the lowest forms at `p` of an ideal `J` of a
polynomial ring depends only on the ideal that `J` generates in the local ring at `p`. The module
docstring of `WGADefs.lean` explains how this statement is used in place of an isomorphism of
associated graded rings. The proof is elementary.

**Sources.** `stanley/hidden_structure_2/window_germ_algebraic.tex` (version of 8 December 2026),
called "the note" in this file: the step `gr_p(Π) = gr(B)` of the proof of its Theorem 1.2. Its
results are ours and unpublished.
-/

open MvPolynomial

namespace UnionCorr

namespace WGA

/-- One inclusion: if every `f ∈ J'` has a multiple `h f ∈ J` with `h(p) ≠ 0`, then the lowest
forms at `p` of the elements of `J'` lie in the tangent cone ideal of `J` at `p`. -/
theorem tcAt_le_of_local {σ : Type*} (J J' : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ)
    (hloc : ∀ f ∈ J', ∃ h : MvPolynomial σ ℂ, eval p h ≠ 0 ∧ h * f ∈ J) :
    tcAt J' p ≤ tcAt J p := by
  apply Ideal.span_le.2
  rintro _ ⟨f, hf, rfl⟩
  have hsurj : Function.Surjective (Window.transl p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) :=
    fun f => ⟨_, transl_transl_neg p f⟩
  obtain ⟨f', hf', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).1 hf
  obtain ⟨h, hp, hh⟩ := hloc f' hf'
  apply lowForm_mem_of_mul_mem _ (Window.transl p h)
  · rw [constantCoeff_transl]
    exact hp
  · rw [← map_mul]
    exact Ideal.mem_map_of_mem _ hh

/- Proof (source). The note does not prove this: it is the statement (note line 130) that
`gr_p(V)` "is the polynomial ring of the affine space modulo the ideal of the lowest forms, in
coordinates centred at $p$, of the polynomials that vanish on $V$", used for two ideals with the
same local ring (Proposition 6.1). In TeX:

Let $\tau_p f=f(\cdot+p)$. Let $f\in J'$ and $h$ with $h(p)\ne0$, $hf\in J$. Then
$g:=\tau_p h$ has $g(0)=h(p)\ne0$ and $g\,\tau_pf\in\tau_p(J)$. With $k$ the lowest degree of
$\tau_pf$, the product $g\,\tau_pf$ has no term of degree less than $k$, and its part of degree $k$
is $g(0)$ times the lowest form of $\tau_pf$. So this lowest form lies in the ideal of the lowest
forms of $\tau_p(J)$. This gives $\mathrm{TC}_p(J')\subseteq\mathrm{TC}_p(J)$, and the other
inclusion is the same with $J$ and $J'$ exchanged.

The Lean proof is this, with `lowForm_mem_of_mul_mem` (`GenTangentCone.lean`) for the step on the
part of degree `k`. -/
/-- Proof of `TCLocalIdeal` (the ideal of lowest forms at `p` depends only on the ideal of the local
ring at `p`): the two inclusions are `tcAt_le_of_local`. -/
theorem tcLocalIdeal : TCLocalIdeal := by
  intro σ J J' p h1 h2
  exact le_antisymm (tcAt_le_of_local J' J p h2) (tcAt_le_of_local J J' p h1)

/-- The case `p = 0` for `tangentConeIdeal`: if every `f ∈ J'` has a multiple `h f ∈ J` with
`h(0) ≠ 0`, the lowest forms of the elements of `J'` lie in `tangentConeIdeal J`. -/
theorem tangentConeIdeal_le_of_local {σ : Type*} (J J' : Ideal (MvPolynomial σ ℂ))
    (hloc : ∀ f ∈ J', ∃ h : MvPolynomial σ ℂ, constantCoeff h ≠ 0 ∧ h * f ∈ J) :
    tangentConeIdeal J' ≤ tangentConeIdeal J := by
  apply Ideal.span_le.2
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨h, hp, hh⟩ := hloc f hf
  exact lowForm_mem_of_mul_mem _ h f hp hh

end WGA

end UnionCorr
