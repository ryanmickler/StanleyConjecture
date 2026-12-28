import StanleyConj.GenKTTJetTransport
import StanleyConj.GenKTTJetCenter

/-!
# The inverse of a jet transport and of its linear part

A `JetTransport` consists of isomorphisms from the jets at `q` to the jets at `p`. If `p` is
horizontally fixed, the inverse maps form a `JetTransport` in the other direction (`symm`). The
fixedness of `p` is needed for the preservation of horizontal weight. In coordinates centered at `p`
an equality of jets can then be projected to a single horizontal weight.

We also prove that linear substitutions representing the transport and its inverse, modulo terms of
degree at least two, are inverse to each other (`linear_inverse`). This holds at arbitrary points.
`GenKTTConeTransport` uses both results to identify the union tangent cones at the two points.
-/

noncomputable section

namespace UnionCorr.KTT.JetTransport

open MvPolynomial StairTC StanleySmooth.Horn

variable {T : Triple} {p q : T.V → ℂ} (E : JetTransport T p q)

/-- The inverse of a jet transport, from the jets at `p` to the jets at `q`, under the hypothesis
that the inverse maps preserve horizontal weight. The points `p` and `q` are arbitrary. -/
def symmOfHorizontal (h : ∀ (m : ℕ) {f : MvPolynomial T.V ℂ} {c : ℤ},
    f.IsWeightedHomogeneous T.horizontal c →
      ∃ g : MvPolynomial T.V ℂ, g.IsWeightedHomogeneous T.horizontal c ∧
        Ideal.Quotient.mk _ g = (E.pull m).symm (Ideal.Quotient.mk _ f)) :
    JetTransport T q p where
  pull m := (E.pull m).symm
  truncate {m n} hmn x := by
    apply (E.pull m).eq_symm_apply.mpr
    rw [← E.truncate hmn, AlgEquiv.apply_symm_apply]
  equations m x := by
    simpa only [AlgEquiv.apply_symm_apply] using (E.equations m ((E.pull m).symm x)).symm
  horizontal := h

/-- Translation to coordinates centered at a horizontally fixed point
preserves every horizontal weight, since only weight-zero variables shift. -/
private theorem transl_horizontal (hp : XFixedTriple p) {f : MvPolynomial T.V ℂ} {c : ℤ}
    (hf : f.IsWeightedHomogeneous T.horizontal c) :
    (Window.transl p f).IsWeightedHomogeneous T.horizontal c := by
  refine isWeightedHomogeneous_algHom (Window.transl p) (fun i => ?_) hf
  rw [transl_X']
  by_cases hi : T.horizontal i = 0
  · apply (isWeightedHomogeneous_X ℂ T.horizontal i).add
    rw [hi]
    exact isWeightedHomogeneous_C _ _
  · rw [hp i hi, map_zero, add_zero]
    exact isWeightedHomogeneous_X _ _ _

/-- Choose a representative of the centered pullback whose component of
weight `c` represents the pullback of that component. A monomial admits a
homogeneous representative by `horizontal`, and the choices add. -/
private theorem exists_pull_component (hp : XFixedTriple p) (m : ℕ) (c : ℤ)
    (f : MvPolynomial T.V ℂ) :
    ∃ g : MvPolynomial T.V ℂ,
      Ideal.Quotient.mk (degGe m) g = jetCenter p m (E.pull m (Ideal.Quotient.mk _ f)) ∧
      Ideal.Quotient.mk (degGe m) (weightedHomogeneousComponent T.horizontal c g) =
        jetCenter p m (E.pull m
          (Ideal.Quotient.mk _ (weightedHomogeneousComponent T.horizontal c f))) := by
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    have hf := isWeightedHomogeneous_monomial T.horizontal d r rfl
    obtain ⟨g, hg, he⟩ := E.horizontal m hf
    refine ⟨Window.transl p g, by rw [← he, jetCenter_mk], ?_⟩
    rw [weightedHomogeneousComponent_of_mem (transl_horizontal hp hg),
      weightedHomogeneousComponent_of_mem hf]
    split
    · rw [← he, jetCenter_mk]
    · simp only [map_zero]
  | add f f' ih ih' =>
    obtain ⟨g, hg, hc⟩ := ih
    obtain ⟨g', hg', hc'⟩ := ih'
    exact ⟨g + g', by simp only [map_add, hg, hg'],
      by simp only [map_add, hc, hc']⟩

/-- Let `p` be horizontally fixed. If `f` has horizontal weight `c`, then the inverse map takes the
jet of `f` at `p` to the jet at `q` of a polynomial of horizontal weight `c`. -/
theorem symm_horizontal (hp : XFixedTriple p) (m : ℕ) {f : MvPolynomial T.V ℂ} {c : ℤ}
    (hf : f.IsWeightedHomogeneous T.horizontal c) :
    ∃ g : MvPolynomial T.V ℂ, g.IsWeightedHomogeneous T.horizontal c ∧
      Ideal.Quotient.mk _ g = (E.pull m).symm (Ideal.Quotient.mk _ f) := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective ((E.pull m).symm (Ideal.Quotient.mk _ f))
  obtain ⟨u, hu, hc⟩ := E.exists_pull_component hp m c g
  rw [(E.pull m).eq_symm_apply.mp hg, jetCenter_mk, Ideal.Quotient.eq] at hu
  have he := weightedHomogeneousComponent_mem_degGe T.horizontal c hu
  rw [map_sub, (transl_horizontal hp hf).weightedHomogeneousComponent_same] at he
  refine ⟨_, weightedHomogeneousComponent_mem T.horizontal g c, (E.pull m).eq_symm_apply.mpr ?_⟩
  apply (jetCenter p m).injective
  rw [← hc, jetCenter_mk, Ideal.Quotient.eq]
  exact he

/-- The inverse of a jet transport, from the jets at `p` to the jets at `q`, when `p` is
horizontally fixed. The default argument finds the fixedness of `p` among the local hypotheses or
proves it if `p` is the origin. No hypothesis on `q` is needed. -/
def symm (hp : XFixedTriple p := by first | assumption | exact fun _ _ => rfl) :
    JetTransport T q p :=
  E.symmOfHorizontal (E.symm_horizontal hp)

/-- At each order the map of the inverse transport is the inverse of the given isomorphism. -/
@[simp] theorem symm_pull (hp : XFixedTriple p) (m : ℕ) :
    (E.symm hp).pull m = (E.pull m).symm := rfl

/-- Two linear substitutions whose composite fixes the classes of all
variables modulo quadratic terms compose to the identity on polynomials.
Taking the degree-one component removes the congruence. -/
private theorem linear_comp_eq_id {σ : Type*}
    (L R : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (hLinL : ∀ i, (L (X i)).IsHomogeneous 1) (hLinR : ∀ i, (R (X i)).IsHomogeneous 1)
    (h : ∀ i, Ideal.Quotient.mk (degGe 2) (L (R (X i))) = Ideal.Quotient.mk (degGe 2) (X i)) :
    L.comp R = AlgHom.id ℂ (MvPolynomial σ ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i
  have hl : (L (R (X i))).IsHomogeneous 1 :=
    isWeightedHomogeneous_algHom (wσ := (1 : σ → ℕ)) (wτ := (1 : σ → ℕ)) L hLinL (hLinR i)
  have he := homogeneousComponent_eq_zero_of_mem_degGe (k := 1) (Ideal.Quotient.eq.mp (h i))
  rw [map_sub, homogeneousComponent_of_mem hl, homogeneousComponent_of_mem (isHomogeneous_X ℂ i),
    ite_eq_left rfl, ite_eq_left rfl, sub_eq_zero] at he
  exact he

/-- Let `L` and `R` be substitutions by linear forms. Suppose that in centered coordinates, modulo
terms of degree at least two, `L` represents the transport and `R` represents its inverse. Then `L`
and `R` are inverse to each other on the polynomial ring. No assumption on horizontal weights is
made. -/
theorem linear_inverse (L R : MvPolynomial T.V ℂ →ₐ[ℂ] MvPolynomial T.V ℂ)
    (hLinL : ∀ i, (L (X i)).IsHomogeneous 1) (hLinR : ∀ i, (R (X i)).IsHomogeneous 1)
    (hL : ∀ f, jetCenter p 2 (E.pull 2 ((jetCenter q 2).symm (Ideal.Quotient.mk _ f))) =
      Ideal.Quotient.mk _ (L f))
    (hR : ∀ f, jetCenter q 2 ((E.pull 2).symm ((jetCenter p 2).symm (Ideal.Quotient.mk _ f))) =
      Ideal.Quotient.mk _ (R f)) :
    L.comp R = AlgHom.id ℂ (MvPolynomial T.V ℂ) ∧
    R.comp L = AlgHom.id ℂ (MvPolynomial T.V ℂ) := by
  constructor
  · apply linear_comp_eq_id L R hLinL hLinR
    intro i
    rw [← hL, ← hR, AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
  · apply linear_comp_eq_id R L hLinR hLinL
    intro i
    rw [← hR, ← hL, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply,
      AlgEquiv.apply_symm_apply]

end UnionCorr.KTT.JetTransport
