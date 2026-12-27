import StanleyConj.HookRibbonConeQuotient

/-!
# Reading linear equation weights from the quotient

We compare an embedded cone with a model presented in its own
tangent space. In total degree one the Hilbert function of the
model gives the multiplicity of each coordinate weight. Subtracting
these multiplicities from those of the ambient coordinates gives
precisely the weights of the linear equations of the embedded cone.
We use no choice of basis of the space of linear equations.
-/

noncomputable section

namespace SymFun.HookRibbon.Characters

open Geo UnionCorr UnionCorr.StairTC MvPolynomial

variable {B C L : Type} {w : B → L →₀ ℤ} {v : C → L →₀ ℤ}
  {I : Ideal (MvPolynomial B ℂ)} {J : Ideal (MvPolynomial C ℂ)}
  {δ : (L →₀ ℤ) →+ ℤ} {γ : L →₀ ℤ}

/-- Every exponent of weight `γ` is a single variable when `γ` has
total degree one and every variable has total degree one. -/
theorem exists_variable_of_degree_one (hd : ∀ i, δ (w i) = 1) (hγ : δ γ = 1)
    {m : B →₀ ℕ} (hm : Finsupp.weight w m = γ) :
    ∃ i, m = Finsupp.single i 1 := by
  apply LinCone.exists_eq_single_of_degree_eq_one
  have h : δ (Finsupp.weight w m) = 1 := hm ▸ hγ
  simp only [Finsupp.weight_apply, Finsupp.sum, map_sum, map_nsmul, hd, nsmul_eq_mul, mul_one] at h
  rw [Finsupp.degree_apply]
  exact_mod_cast h

variable [Fintype B] [Fintype C]

/-- The dimension of a degree-one ambient weight space counts all
coordinates of that weight, including repeated weights. -/
theorem finrank_degree_one [DecidableEq L] (hd : ∀ i, δ (w i) = 1) (hγ : δ γ = 1) :
    Module.finrank ℂ (gradedPiece w γ) = Multiset.count γ (Finset.univ.val.map w) := by
  classical
  have hp : IsPositiveGrading w := ⟨δ,fun i => by rw [hd]; decide⟩
  let e : {i : B // γ = w i} ≃ {d : B →₀ ℕ | Finsupp.weight w d = γ} :=
    Equiv.ofBijective (fun i => ⟨Finsupp.single i.val 1, by
      rw [Set.mem_ofPred_eq,Finsupp.weight_single,one_smul]
      exact i.property.symm⟩) (by
        constructor
        · intro i j eq
          exact Subtype.ext (Finsupp.single_left_injective one_ne_zero (congrArg Subtype.val eq))
        · rintro ⟨m,hm⟩
          obtain ⟨i,rfl⟩ := exists_variable_of_degree_one hd hγ hm
          change Finsupp.weight w (Finsupp.single i 1) = γ at hm
          rw [Finsupp.weight_single,one_smul] at hm
          exact ⟨⟨i,hm.symm⟩,rfl⟩)
  let : Fintype {d : B →₀ ℕ | Finsupp.weight w d = γ} :=
    (ProductAux.finite_weight_fiber w hp γ).fintype
  rw [gradedPiece, weightedHomogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    ← Fintype.card_congr e, Fintype.card_subtype, Multiset.count_map]
  rfl

/-- A presentation with no linear relations retains all ambient
degree-one weight spaces in the quotient. -/
theorem hilb_degree_one [DecidableEq L] (hd : ∀ i, δ (w i) = 1) (hγ : δ γ = 1)
    (hlin : ∀ f ∈ I, ∀ i, coeff (Finsupp.single i 1) f = 0) :
    hilb w I γ = Multiset.count γ (Finset.univ.val.map w) := by
  classical
  have hp : IsPositiveGrading w := ⟨δ,fun i => by rw [hd]; decide⟩
  have := ProductAux.gradedPiece_finite w hp γ
  have bot : (I.restrictScalars ℂ).comap (gradedPiece w γ).subtype = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    ext d
    rw [ZeroMemClass.coe_zero, coeff_zero]
    by_contra hne
    have hw : IsWeightedHomogeneous w (f : MvPolynomial B ℂ) γ := f.2
    obtain ⟨i,rfl⟩ := exists_variable_of_degree_one hd hγ (hw hne)
    exact hne (hlin _ hf i)
  rw [← finrank_degree_one hd hγ,hilb,bot]
  simpa using (Submodule.finrank_quotient_add_finrank (⊥ : Submodule ℂ (gradedPiece w γ)))

/-- The model variables, with multiplicity, occur among the ambient
variables of the embedded cone. The missing weights count the linear
equations. The isomorphism is only required on the coordinate rings. -/
theorem GradedQuotientEquiv.weights_le
    {e : (MvPolynomial B ℂ ⧸ I) ≃ₐ[ℂ] (MvPolynomial C ℂ ⧸ J)}
    (h : GradedQuotientEquiv w v e) (hJ : IsHomogeneousIdeal v J)
    (hw : ∀ i, δ (w i) = 1) (hv : ∀ i, δ (v i) = 1)
    (hlin : ∀ f ∈ J, ∀ i, coeff (Finsupp.single i 1) f = 0) :
    Finset.univ.val.map v ≤ Finset.univ.val.map w := by
  classical
  have hp : IsPositiveGrading w := ⟨δ,fun i => by rw [hw]; decide⟩
  apply Multiset.le_iff_count.mpr
  intro γ
  by_cases hm : γ ∈ Finset.univ.val.map v
  · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hm
    have := ProductAux.gradedPiece_finite w hp (v i)
    rw [← hilb_degree_one hv (hv i) hlin, ← h.hilb_eq hJ, ← finrank_degree_one hw (hv i)]
    exact Submodule.finrank_quotient_le _
  · rw [Multiset.count_eq_zero_of_notMem hm]
    exact Nat.zero_le _

end SymFun.HookRibbon.Characters
