import StanleyConj.GenKTTFieldSolve
import StanleyConj.GenKTTPathHamiltonian
import StanleyConj.SmoothHornDerivation

/-!
# An ideal-preserving field along the collision path

Section 2 of `notes/geometric_ktt/horn_separation.md`, proof of the lemma after (3). The
differential of the Hamiltonian prescribes the velocity along the path (2) through a system of
linear equations. The system consists of the contraction with the signed symplectic form and the
tangency to the three charts. `exists_field_solve` in `GenKTTFieldSolve` solves it by polynomials
after multiplication by the square of a determinant. The result is a polynomial vector field that
preserves the reduced union ideal. On the path (2) it equals the velocity times a polynomial that is
nonzero at the monomial point. `GenKTTSeparatingField` removes this factor.
-/

namespace UnionCorr.KTT

open Matrix Module MvPolynomial WGA StanleySmooth StanleySmooth.Horn

variable {T : Triple} {z : T.V → ℂ} {f : MvPolynomial T.V ℂ}

/-- Let the output size of `T` be the sum of its input sizes, let the whole collision path lie on
the union, and let `f` be a Hamiltonian for the path. Then there are a polynomial field `H` and a
polynomial `d` with nonzero value at the monomial point, such that differentiation along `H` maps
the reduced union ideal into itself, and at every parameter `s` the value of `H` is the velocity of
the path times the value of `d`. -/
theorem PathHamiltonian.exists_field (h : PathHamiltonian T z f)
    (hu : ∀ s, T.onUnionAt (T.collision z s))
    (hs : T.2.2.size = T.1.size + T.2.1.size) :
    ∃ (H : T.V → MvPolynomial T.V ℂ) (d : MvPolynomial T.V ℂ),
      Flow.Stable H (unionIdeal T.1 T.2.1 T.2.2) ∧ eval 0 d ≠ 0 ∧
      ∀ s, eval (T.collision z s) ∘ H = eval (T.collision z s) d • velocityAt z s := by
  let Ω := Matrix.toBilin'.symm T.form
  have he (x y : T.V → ℂ) : x ⬝ᵥ Ω *ᵥ y = sympT T.1 T.2.1 T.2.2 x y := by
    rw [← Matrix.toBilin'_apply']
    simp only [Ω, LinearEquiv.apply_symm_apply, Triple.form, sympL_apply]
  have hnd : ∀ y ∈ vT T.1 T.2.1 T.2.2,
      (∀ x ∈ vT T.1 T.2.1 T.2.2, x ⬝ᵥ Ω *ᵥ y = 0) → y = 0 :=
    fun y hy H => sympT_nondeg hy fun x hx => (he x y).symm.trans (H x hx)
  have hdim : ∀ p ∈ unionSet T.1 T.2.1 T.2.2,
      finrank ℂ (vT T.1 T.2.1 T.2.2) ≤ 2 * finrank ℂ (T.tangentAt p) := by
    intro p hp
    have := tangent_lower_bound hs hp
    rw [finrank_vT, Triple.tangentAt]
    omega
  -- The solver places the velocity on the right of the alternating form.
  have hJI := chartIdealT_le_unionIdeal T.1 T.2.1 T.2.2
  obtain ⟨H, d, hH, hd, hagree⟩ := exists_field_solve Ω _ _ _ _ (-f) hnd hJI
    (tanAt_chartIdealT_le_vT T.1 T.2.1 T.2.2) hdim
    (fun _ hp x hx y hy =>
      (he x y).trans (SmoothLag.sympT_eq_zero_of_mem_unionSet hs hp hx hy))
    ((unionIdeal T.1 T.2.1 T.2.2).neg_mem h.1)
  refine ⟨H, d, ?_, hd, fun s => hagree _ _ ?_ ?_⟩
  · intro g hg
    apply mem_vanishingIdeal_iff.mpr
    intro p hp
    rw [aeval_eq_eval, Flow.eval_along]
    exact mem_tanAt.mp (hH p hp) g hg
  · apply mem_tanAt_of_hasDerivAt (hasDerivAt_collision z s)
    exact Filter.Eventually.of_forall fun t g hg => hu t g (hJI hg)
  · intro y
    rw [he, sympT_antisymm, map_neg, LinearMap.neg_apply, h.2.2 s,
      (hasDerivAt_collision z s).deriv, Triple.form, sympL_apply]

end UnionCorr.KTT
