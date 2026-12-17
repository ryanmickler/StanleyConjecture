import StanleyConj.UnionMacTorExact

/-!
# Augmenting the free Koszul resolution at the origin

The last free term is the top exterior coefficient. Its quotient by
boundaries is the residue field. Together with exactness below the top,
this proves the resolution property of the complex used to compute Tor.
-/

open Module MvPolynomial
namespace UnionCorr.ConeTor
noncomputable section
variable {σ : Type} [Fintype σ]
local notation "P" => MvPolynomial σ ℂ
local notation "dimV" => Fintype.card σ

/-- The ideal of the origin consists exactly of polynomials with zero
constant term. -/
theorem mem_origin (p : P) :
    p ∈ variablesIdeal Finset.univ ↔ constantCoeff p = 0 := by
  rw [variablesIdeal, mem_ideal_span_X_image, constantCoeff_eq]
  constructor
  · intro h
    by_contra hn
    obtain ⟨i, _, hi⟩ := h 0 (MvPolynomial.mem_support_iff.mpr hn)
    exact hi rfl
  · intro hp d hm
    by_contra! hn
    have he : d = 0 := Finsupp.ext fun i => hn i (Finset.mem_univ i)
    subst d
    exact MvPolynomial.mem_support_iff.mp hm hp

/-- The origin algebra is the complex residue field. -/
def residueEquiv (σ : Type) [Fintype σ] :
    (MvPolynomial σ ℂ ⧸ variablesIdeal Finset.univ) ≃ₗ[ℂ] ℂ :=
  let f := (Ideal.Quotient.mkₐ ℂ (variablesIdeal (Finset.univ : Finset σ))).toLinearMap.comp
    (Algebra.linearMap ℂ (MvPolynomial σ ℂ))
  (LinearEquiv.ofBijective f (by
    constructor
    · intro x y h
      have he : C x - C y ∈ variablesIdeal (Finset.univ : Finset σ) :=
        Ideal.Quotient.eq.mp h
      rw [mem_origin, map_sub, constantCoeff_C, constantCoeff_C] at he
      exact sub_eq_zero.mp he
    · intro x
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨constantCoeff p, Ideal.Quotient.eq.mpr ?_⟩
      change C (constantCoeff p) - p ∈ variablesIdeal Finset.univ
      rw [mem_origin, map_sub, constantCoeff_C, sub_self])).symm

/-- At the origin the coordinate operators are zero, so reduction kills
the differential in every degree. -/
theorem origin_d (n : ℕ) (a : Cochain (variablesIdeal (Finset.univ : Finset σ)) n) :
    d _ n a = 0 := by
  have hz : coord (variablesIdeal (Finset.univ : Finset σ)) = 0 := by
    apply (Finsupp.basisSingleOne : Basis σ ℂ (σ →₀ ℂ)).ext
    intro i
    simp [coord, Ideal.Quotient.eq_zero_iff_mem, mem_origin]
  ext v
  simp [d, Isospectral.koszulCochainDifferential_apply, operators, hz]

/-- At the top degree the kernel of reduction to the origin is exactly the
image of the incoming differential. Every top form is a cycle, and the
augmentation ideal annihilates its homology class. -/
theorem top_exact :
    (LinearMap.ker (reduce (bot_le : ⊥ ≤ variablesIdeal (Finset.univ : Finset σ)) dimV) :
      Set (Cochain (⊥ : Ideal P) dimV)) =
      (boundaries (⊥ : Ideal P) dimV : Set (Cochain (⊥ : Ideal P) dimV)) := by
  ext a
  simp only [SetLike.mem_coe]
  constructor
  · intro ha
    rw [ker_reduce] at ha
    refine Submodule.smul_induction_on ha ?_ ?_
    · intro r hr b hb
      clear hb
      unfold variablesIdeal at hr
      induction hr using Submodule.span_induction generalizing b with
      | mem r hr =>
        obtain ⟨i, _, rfl⟩ := hr
        exact variable_boundary _ i b (above_card _ (Nat.lt_succ_self dimV) (d _ dimV b))
      | zero => rw [zero_smul]; exact Submodule.zero_mem _
      | add r t _ _ hr ht =>
        rw [add_smul]
        exact Submodule.add_mem _ (hr b) (ht b)
      | smul r t _ ht =>
        rw [smul_eq_mul, mul_comm, mul_smul]
        exact ht (r • b)
    · exact fun _ _ ha hb => (boundaries _ _).add_mem ha hb
  · have h (n : ℕ) (b : Cochain (⊥ : Ideal P) n) (hb : b ∈ boundaries ⊥ n) :
        reduce (bot_le : ⊥ ≤ variablesIdeal (Finset.univ : Finset σ)) n b = 0 := by
      cases n with
      | zero => rw [(Submodule.mem_bot ..).mp hb, map_zero]
      | succ n =>
        obtain ⟨x, rfl⟩ := hb
        rw [reduce_d, origin_d]
    exact h dimV a

/-- The last specialized term is a single copy of the residue field.
Indeed the only subset of full cardinality is the set of all coordinates. -/
def topResidue (σ : Type) [Fintype σ] :
    Cochain (variablesIdeal (Finset.univ : Finset σ)) (Fintype.card σ) ≃ₗ[ℂ] ℂ := by
  classical
  letI : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  let u : Set.powersetCard σ (Fintype.card σ) := ⟨Finset.univ, Finset.card_univ⟩
  let e := coefficients (variablesIdeal (Finset.univ : Finset σ)) (Fintype.card σ)
  refine e.trans ((LinearEquiv.ofBijective (LinearMap.proj u) ?_).trans (residueEquiv σ))
  constructor
  · intro a b he
    funext v
    have hv : v = u := Subtype.ext (Finset.eq_univ_of_card _ v.property)
    rw [hv]
    exact he
  · exact fun x => ⟨fun _ => x, rfl⟩

end
end UnionCorr.ConeTor
