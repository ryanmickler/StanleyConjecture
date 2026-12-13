import StanleyConj.UnionPunctualResidual
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Fields of definition of punctual plane ideals

The residual construction reduces the choice of the next generator to a
linear equation over the field of definition of the smaller ideal. A
particular solution descends, and flatness identifies the remaining
parameters with the kernel of multiplication by the first coordinate.
-/

open MvPolynomial TensorProduct
open scoped TensorProduct
namespace UnionCorr.Isospectral
noncomputable section

/-- A solution after extending the field of a linear equation with descended
right-hand side uses at most the nullity of the extended operator in new
scalars. Both the particular solution and the directions of the affine
solution space can be chosen over the original field. -/
theorem exists_linearSolutionParameters {E F U V : Type} [Field E] [Field F] [Algebra E F]
    [AddCommGroup U] [Module E U] [Module.Finite E U]
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower E F V] [Module.Finite F V]
    (φ : U →ₗ[E] V) (bc : IsBaseChange F φ) (L : U →ₗ[E] U) (M : V →ₗ[F] V)
    (comm : ∀ u, M (φ u) = φ (L u)) (rhs : U) (v : V) (hv : M v = φ rhs) :
    ∃ (k : ℕ) (u : U) (w : Fin k → U) (c : Fin k → F),
      k ≤ Module.finrank F (LinearMap.ker M) ∧ v = φ u + ∑ i, c i • φ (w i) := by
  classical
  let T := F ⊗[E] U
  let e := bc.equiv
  have equiv_comm (a : T) : M (e a) = e (L.baseChange F a) := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul a u => simp [e, IsBaseChange.equiv_tmul, comm]
  let a := e.symm v
  have ha : L.baseChange F a = (1 : F) ⊗ₜ[E] rhs := by
    apply e.injective
    rw [← equiv_comm, LinearEquiv.apply_symm_apply, hv]
    simp [e, IsBaseChange.equiv_tmul]
  obtain ⟨π,hπ⟩ := (Algebra.linearMap E F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E F).injective)
  have hπone : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  let r := (TensorProduct.lid E U).toLinearMap.comp (π.rTensor U)
  have compat (z : T) : L (r z) = r (L.baseChange F z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ hz hz' => simp only [map_add, hz, hz']
    | tmul c u => simp [r]
  let u := r a
  have hu : L u = rhs := by simp only [u, compat, ha]; simp [r, hπone]
  let i := (LinearMap.ker L).subtype.baseChange F
  have exactK : Function.Exact i (L.baseChange F) := Module.Flat.lTensor_exact F L.exact_subtype_ker_map
  have hz : L.baseChange F (a - (1 : F) ⊗ₜ[E] u) = 0 := by simp [ha, hu]
  obtain ⟨z,hz'⟩ := (exactK _).mp hz
  let k := Module.finrank E (LinearMap.ker L)
  let b := Module.finBasis E (LinearMap.ker L)
  let b' := b.baseChange F
  have hi : Function.Injective i := Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker L).injective_subtype
  let t : F ⊗[E] (LinearMap.ker L) →ₗ[F] LinearMap.ker M :=
    (e.toLinearMap.comp i).codRestrict _ fun z => by
      change M (e (i z)) = 0
      rw [equiv_comm, (exactK _).mpr ⟨z,rfl⟩, map_zero]
  have hk : k ≤ Module.finrank F (LinearMap.ker M) := by
    have ht : Function.Injective t := fun _ _ h => hi (e.injective (congrArg (fun z : LinearMap.ker M => z.val) h))
    simpa [k, Module.finrank_baseChange] using t.finrank_le_finrank_of_injective ht
  refine ⟨k, u, fun j => (b j).val, fun j => b'.repr z j, hk, ?_⟩
  have hv' : v = φ u + e (i z) := by
    rw [hz', map_sub, show e a = v from e.apply_symm_apply _, show e ((1 : F) ⊗ₜ[E] u) = φ u by
      simp [e, IsBaseChange.equiv_tmul]]
    abel
  rw [hv']
  congr 1
  conv_lhs => rw [← b'.sum_repr z]
  simp [i, b', Module.Basis.baseChange_apply, e, IsBaseChange.equiv_tmul]
  rfl

variable {F : Type} [Field F] [Algebra ℂ F]
local notation "A" => MvPolynomial (Fin 2) F
local notation "x" => (X (0 : Fin 2) : A)
local notation "y" => (X (1 : Fin 2) : A)

omit [Algebra ℂ F] in
/-- Replacing the coefficient of the residual generator by another representative
modulo `J` preserves the reconstructed ideal. Their difference is in `xJ`. -/
private theorem residualGenerator_congr (J : Ideal A) (b : ℕ) {g h : A}
    (he : Ideal.Quotient.mk J g = Ideal.Quotient.mk J h) :
    Ideal.span {x} * J ⊔ Ideal.span {y^b + x*g} = Ideal.span {x} * J ⊔ Ideal.span {y^b + x*h} := by
  have incl {u v : A} (hu : u-v ∈ J) :
      Ideal.span {x} * J ⊔ Ideal.span {y^b + x*u} ≤ Ideal.span {x} * J ⊔ Ideal.span {y^b + x*v} := by
    apply sup_le le_sup_left
    apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have hx : x*(u-v) ∈ Ideal.span {x} * J := Ideal.mem_span_singleton_mul.mpr ⟨u-v,hu,rfl⟩
    have h' := Submodule.add_mem_sup hx
      (Ideal.subset_span (Set.mem_singleton (y^b+x*v)))
    exact (show x*(u-v) + (y^b+x*v) = y^b+x*u by ring) ▸ h'
  exact le_antisymm (incl (Ideal.Quotient.eq.mp he)) (incl (Ideal.Quotient.eq.mp he.symm))

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- Given a field of definition of the residual ideal, adjoining at most
the nullity of `x` on its quotient defines the original ideal. Any
intermediate field containing the old coefficients and these new scalars
admits a plane ideal specializing to `I`. -/
theorem exists_punctualResidual_parameters (I : Ideal A) [Module.Finite F (A ⧸ I)]
    {n : ℕ} (hy : y^n ∈ I) (E : IntermediateField ℂ F) (J₀ : Ideal (MvPolynomial (Fin 2) E))
    (hJ : J₀.map (MvPolynomial.map (algebraMap E F)) = punctualResidual I) :
    ∃ (k : ℕ) (c : Fin k → F),
      k ≤ Module.finrank F (LinearMap.ker (Algebra.lmul F (A ⧸ punctualResidual I)
        (Ideal.Quotient.mk (punctualResidual I) x))) ∧
      ∀ H : IntermediateField ℂ F, E ≤ H → (∀ i, c i ∈ H) →
        ∃ I₀ : Ideal (MvPolynomial (Fin 2) H), I₀.map (MvPolynomial.map (algebraMap H F)) = I := by
  classical
  let J := punctualResidual I
  let U := MvPolynomial (Fin 2) E ⧸ J₀
  let V := A ⧸ J
  let : Module.Finite F V := finite_punctualResidual I
  let : Module.Finite F (F ⊗[E] U) := Module.Finite.equiv (polynomialQuotientBaseChange hJ).symm.toLinearEquiv
  let : Module.Finite E U := Module.Finite.of_finite_tensorProduct_of_faithfullyFlat F
  let φ := polynomialQuotientSpecialize hJ
  let L := Algebra.lmul E U (Ideal.Quotient.mk J₀ (X 0))
  let M := Algebra.lmul F V (Ideal.Quotient.mk J x)
  have hx : φ (Ideal.Quotient.mk J₀ (X 0)) = Ideal.Quotient.mk J x := by
    change Ideal.Quotient.mk J (MvPolynomial.map (algebraMap E F) (X 0)) = _
    rw [map_X]
  obtain ⟨b,g,hg,hI⟩ := exists_punctualResidual_generator hy
  let rhs : U := Ideal.Quotient.mk J₀ (-(X 1)^b)
  have hv : M (Ideal.Quotient.mk J g) = φ rhs := by
    change Ideal.Quotient.mk J x * _ = Ideal.Quotient.mk J (MvPolynomial.map (algebraMap E F) (-(X 1)^b))
    rw [← map_mul, map_neg, map_pow, map_X, eq_comm, Ideal.Quotient.eq]
    convert J.neg_mem hg using 1
    ring
  obtain ⟨k, u, w, c, hk, he⟩ := exists_linearSolutionParameters φ.toLinearMap
    (isBaseChange_polynomialQuotientSpecialize hJ) L M
    (fun z => by change _ * φ z = φ (_ * z); rw [map_mul, hx]) rhs (Ideal.Quotient.mk J g) hv
  refine ⟨k,c,hk,?_⟩
  intro H hEH hcoeff
  let j := (IntermediateField.inclusion hEH).toRingHom
  let ψ := MvPolynomial.map (σ := Fin 2) (algebraMap H F)
  let incl := MvPolynomial.map (σ := Fin 2) j
  let e := MvPolynomial.map (σ := Fin 2) (algebraMap E F)
  have comp : ψ.comp incl = e := by
    apply RingHom.ext
    intro f
    exact MvPolynomial.map_map _ _ f
  have spec (f : MvPolynomial (Fin 2) E) : ψ (incl f) = e f := RingHom.congr_fun comp f
  let a := (Ideal.Quotient.mk_surjective u).choose
  let d (i : Fin k) := (Ideal.Quotient.mk_surjective (w i)).choose
  let h : MvPolynomial (Fin 2) H := incl a + ∑ i, C (⟨c i, hcoeff i⟩ : H) * incl (d i)
  have hq : Ideal.Quotient.mk J g = Ideal.Quotient.mk J (ψ h) := by
    rw [he]
    have hu : φ u = Ideal.Quotient.mk J (e a) := by
      rw [← (Ideal.Quotient.mk_surjective u).choose_spec]; rfl
    have hw (i : Fin k) : φ (w i) = Ideal.Quotient.mk J (e (d i)) := by
      rw [← (Ideal.Quotient.mk_surjective (w i)).choose_spec]; rfl
    change φ u + ∑ i, c i • φ (w i) = _
    simp only [h, hu, hw, map_add, map_sum, map_mul, spec, ψ, map_C]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change c i • (Ideal.Quotient.mkₐ F J) _ = _
    rw [← map_smul, smul_eq_C_mul, map_mul]
    rfl
  refine ⟨Ideal.span {X 0} * (J₀.map incl) ⊔ Ideal.span {(X 1)^b + X 0*h}, ?_⟩
  change Ideal.map ψ _ = I
  rw [hI, residualGenerator_congr J b hq, Ideal.map_sup, Ideal.map_mul, Ideal.map_map, comp, hJ]
  simp only [Ideal.map_span, Set.image_singleton, map_add, map_mul, map_pow, ψ, map_X]
  rfl

omit [Algebra ℂ F] in
/-- Taking the residual of a nonempty finite subscheme on which `x` is nilpotent
strictly decreases its length. A polynomial in the residual outside the original
ideal gives a nonzero vector in the kernel of multiplication by `x`. -/
theorem finrank_punctualResidual_lt (I : Ideal A) [Module.Finite F (A ⧸ I)]
    (hI : I ≠ ⊤) {a : ℕ} (hx : x^a ∈ I) :
    Module.finrank F (A ⧸ punctualResidual I) < Module.finrank F (A ⧸ I) := by
  obtain ⟨z,hz,hnz⟩ := SetLike.exists_of_lt (lt_punctualResidual hI hx)
  let K := LinearMap.ker (Algebra.lmul F (A ⧸ I) (Ideal.Quotient.mk I x))
  have hz' : Ideal.Quotient.mk I z ∈ K := by
    change Ideal.Quotient.mk I x * _ = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact Submodule.mem_colon_singleton.mp hz
  let v : K := ⟨_, hz'⟩
  have hn : v ≠ 0 := fun h => hnz (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h))
  have hpos := (Module.finrank_pos_iff_of_free F K).mpr (nontrivial_of_ne v 0 hn)
  have hlen := finrank_punctualResidual_add_nullity I
  change 0 < Module.finrank F (LinearMap.ker _) at hpos
  omega

/-- Every punctual plane ideal over a complex extension field has a field of
definition generated by at most the colength of `I : x` elements. At each
residual step the new parameters are bounded by the nullity on the smaller
quotient. Rank–nullity makes the successive bounds telescope. In positive
length this gives at most the length minus one generators. -/
theorem exists_punctualIdeal_parameters (I : Ideal A) [Module.Finite F (A ⧸ I)]
    {a b : ℕ} (hx : x^a ∈ I) (hy : y^b ∈ I) :
    ∃ s : Finset F, s.card ≤ Module.finrank F (A ⧸ punctualResidual I) ∧
      ∃ I₀ : Ideal (MvPolynomial (Fin 2) (IntermediateField.adjoin ℂ (s : Set F))),
        I₀.map (MvPolynomial.map (algebraMap (IntermediateField.adjoin ℂ (s : Set F)) F)) = I := by
  classical
  induction hn : Module.finrank F (A ⧸ I) using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases ht : I = ⊤
    · subst I
      exact ⟨∅, Nat.zero_le _, ⊤, Ideal.map_top _⟩
    let J := punctualResidual I
    let : Module.Finite F (A ⧸ J) := finite_punctualResidual I
    have hlt : Module.finrank F (A ⧸ J) < n := hn ▸ finrank_punctualResidual_lt I ht hx
    obtain ⟨s,hs,J₀,hJ⟩ := ih _ hlt J (le_punctualResidual I hx) (le_punctualResidual I hy) rfl
    let E := IntermediateField.adjoin ℂ (s : Set F)
    obtain ⟨k,c,hk,liftI⟩ := exists_punctualResidual_parameters I hy E J₀ hJ
    let t := s ∪ Finset.univ.image c
    let H := IntermediateField.adjoin ℂ (t : Set F)
    have hEH : E ≤ H := IntermediateField.adjoin_le_iff.mpr (fun _ h =>
      IntermediateField.subset_adjoin ℂ _ (Finset.mem_union_left _ h))
    have hcoeff (i : Fin k) : c i ∈ H := IntermediateField.subset_adjoin ℂ _ <|
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    refine ⟨t, ?_, liftI H hEH hcoeff⟩
    have hcard : (Finset.univ.image c).card ≤ k := (Finset.card_image_le).trans (by simp)
    exact (Finset.card_union_le s _).trans ((Nat.add_le_add hs (hcard.trans hk)).trans
      (finrank_punctualResidual_add_nullity J).le)

end
end UnionCorr.Isospectral
