import StanleyConj.GenKTTFieldProjection
import StanleyConj.GenKTTPathField
import StanleyConj.GenKTTJetNilpotent
import StanleyConj.GenKTTAssembly

/-!
# A polynomial field preserving the union with the prescribed trajectory

Section 2 of `notes/geometric_ktt/horn_separation.md`. On the collision path the field of
`GenKTTPathField` equals the velocity times a polynomial factor. By `GenKTTFieldProjection` its part
of weight (0,−1) equals the velocity times a nonzero constant. Division by the constant gives a
polynomial field whose value at every point of the path is the velocity, so that the path is a
trajectory of the field with its original parameter.

The field lowers vertical weight by one. For each polynomial, all sufficiently high iterated
derivatives along the field therefore vanish modulo any given power of the ideal of a horizontally
fixed point. This is what makes the exponential of the field a finite sum on jets (`GenKTTJetExp`).
-/

noncomputable section
namespace UnionCorr.KTT
open Module WGA MvPolynomial StanleySmooth StanleySmooth.Horn StanleySmooth.Horn.Flow

variable {T A B : Triple} {z : T.V → ℂ}

/-- A polynomial vector field `H` on the chart of `T` that preserves the reduced union ideal, lowers
vertical weight by one, and has the collision path of `z` as a trajectory. -/
structure SeparatingField (T : Triple) (z : T.V → ℂ)
    (H : T.V → MvPolynomial T.V ℂ) : Prop where
  /-- Differentiation along `H` maps the reduced union ideal into itself. -/
  stable : Stable H (unionIdeal T.1 T.2.1 T.2.2)
  /-- The component of `H` at the coordinate `i` is homogeneous. Its weight is that of `i` minus one
  vertical unit. -/
  weight : ∀ i, (H i).IsWeightedHomogeneous T.w (T.w i - Finsupp.single .e2 1)
  /-- At every complex parameter `s` the value of `H` is the velocity of the collision path. -/
  orbit : ∀ s : ℂ, eval (T.collision z s) ∘ H = velocityAt z s

/-- Let the output size of `T` be the sum of its input sizes, let `z` be horizontally fixed, and let
the whole collision path of `z` lie on the union. If the path has a Hamiltonian `f`, then it has a
separating field. The field is the part of weight −ε₂ of the field in
`PathHamiltonian.exists_field`, divided by the value of its factor at the monomial point. It is not
claimed to be the Hamiltonian field of `f` away from the path. -/
theorem PathHamiltonian.separatingField {f : MvPolynomial T.V ℂ} (h : PathHamiltonian T z f)
    (hz : XFixedTriple z) (hu : ∀ s, T.onUnionAt (T.collision z s))
    (hs : T.2.2.size = T.1.size + T.2.1.size) : ∃ H, SeparatingField T z H := by
  obtain ⟨H,d,hH,hd,he⟩ := h.exists_field hu hs
  let a : ℂ := (eval 0 d)⁻¹
  refine ⟨fun i => C a * verticalFieldPart T H i, ?_, ?_, ?_⟩
  · intro g hg
    have e : along (fun i => C a * verticalFieldPart T H i) g =
        C a * along (verticalFieldPart T H) g := by
      rw [along,along,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [e]
    exact Ideal.mul_mem_left _ _ (verticalFieldPart_stable hH g hg)
  · intro i
    have hw : (verticalFieldPart T H i).IsWeightedHomogeneous T.w
        (T.w i - Finsupp.single .e2 1) := by
      unfold verticalFieldPart
      rw [← mem_weightedHomogeneousSubmodule]
      exact weightedHomogeneousComponent_mem _ _ _
    exact hw.C_mul a
  intro s
  funext i
  have hh := congrFun (eval_verticalFieldPart_collision hz he s) i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul] at hh
  simp only [Function.comp_apply,map_mul,eval_C,hh,a,← mul_assoc,inv_mul_cancel₀ hd,one_mul]

/-- Let `H` be a separating field. For every polynomial `f` and every order `m` there is a cutoff
`N` such that, for all `n ≥ N`, the `n`-th iterated derivative of `f` along `H` lies in the `m`-th
power of the ideal of every horizontally fixed point. The cutoff does not depend on the point. -/
theorem SeparatingField.jet_nilpotent {H : T.V → MvPolynomial T.V ℂ}
    (h : SeparatingField T z H) (f : MvPolynomial T.V ℂ) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : T.V → ℂ, XFixedTriple p →
      (along H)^[n] f ∈ (WGA.ptIdeal p) ^ m :=
  along_jet_nilpotent h.weight f m

/-- If the output of the moving child `A` is empty, then so are its inputs, and the disjoint point
`z` is the monomial point of `T`. The collision path is then constant. -/
theorem JoinPoint.zero_of_empty (J : JoinPoint T A B A.displaced 0 z)
    (hz : XFixedTriple z) (ha : A.onUnionOfSize) (he : A.2.2.size = 0) : z = 0 := by
  have e : verticalVelocityT A.displaced = 0 := by
    have e := Triple.eq_empty_of_output ha.1 he
    subst A
    exact funext fun i => isEmptyElim i
  have h := J.collisionVelocity hz
  rw [e] at h
  funext i
  by_contra hi
  have hp := vertical_pos hz i hi
  have hn : (T.vertical i : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact mul_ne_zero hn hi (congrFun h.output_zero i)

/-- **The separating field for a prescribed row splitting.** Let `T` be the row union of `A` and
`B`, which have matching sizes and monomial points on their unions. If e(T) = e(A) + e(B), then
there are a horizontally fixed disjoint point `z`, a Hamiltonian `f` for its collision path and a
separating field `H` for the same path. The moving child `A` can be empty. Here e is
`Triple.tangentDim`. -/
theorem RowUnion.separatingField (h : RowUnion T [A,B])
    (ha : A.onUnionOfSize) (hb : B.onUnionOfSize)
    (he : T.tangentDim = A.tangentDim + B.tangentDim) :
    ∃ (z : T.V → ℂ) (f : MvPolynomial T.V ℂ) (H : T.V → MvPolynomial T.V ℂ),
      XFixedTriple z ∧ JoinPoint T A B A.displaced 0 z ∧
      PathHamiltonian T z f ∧ SeparatingField T z H := by
  obtain ⟨z,hz,J⟩ := h.centres
  have ht := (h.pair_geometric ha hb).1
  have hU := (J.at_centres ha.1 hb.1
    (A.onUnionAt_zero_iff.mpr ha.2) (B.onUnionAt_zero_iff.mpr hb.2)).1
  have hex : ∃ f, PathHamiltonian T z f := by
    by_cases hp : 0 < A.2.2.size
    · exact J.pathHamiltonian hz ha hb hp he
    rw [J.zero_of_empty hz ha (Nat.eq_zero_of_not_pos hp)]
    refine ⟨0, zero_mem _, isWeightedHomogeneous_zero ℂ _ _, fun s => ?_⟩
    have hc : T.collision 0 = fun _ => 0 := by
      ext a i
      simp [Triple.collision]
    rw [hc, map_zero, deriv_const, map_zero]
  obtain ⟨f,hf⟩ := hex
  obtain ⟨H,hH⟩ := hf.separatingField hz (collision_mem hz hU) ht.1
  exact ⟨z,f,H,hz,J,hf,hH⟩

end UnionCorr.KTT
