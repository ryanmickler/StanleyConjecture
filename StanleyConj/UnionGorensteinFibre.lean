import StanleyConj.UnionGorensteinTop

/-!
# The top and bottom derived fibres have equal dimension

The only pairing input is on the two finite-dimensional ordered algebras.
It is not a statement about invariants, the differential or the union ring.
The proof forgets torus weights in two working notes under
`ryanmickler/StanleyConjecture`, `notes/inprogress/`:
`macdonald_flow_polytope/union_canonical.md`, §3 (16 December 2026, base
`72beb16`), and `prove-tangent-cone-cm/one_axis.md`, §1 (15 December 2026,
base `9c04f38`).
-/

open CategoryTheory MvPolynomial
namespace UnionCorr.Isospectral
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {μ ν lam : YoungDiagram} {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K] [Algebra ℂ K]
  (p : ChartRing lam →ₐ[ℂ] K) (p₁ : ChartRing μ →ₐ[ℂ] K) (p₂ : ChartRing ν →ₐ[ℂ] K)
local notation "G" => Equiv.Perm ι × Equiv.Perm κ
local notation "Z" => ((ι ⊕ κ) × Fin 2)
local notation "V" => (Z →₀ K)
local notation "A" => MvPolynomial Z K
local notation "M" => (A ⧸ orderedSpectrumFibreIdeal lam (ι ⊕ κ) p)
local notation "N" => (A ⧸ orderedSpectrumFibreProductIdeal ι κ p₁ p₂)
local notation "E" => (M →ₗ[K] N)
local notation "U" => outputRepresentation (ι := ι) (κ := κ) p
local notation "W" => inputProductRepresentation (ι := ι) (κ := κ) p₁ p₂
local notation "ρ" => Representation.linHom U W
local notation "act" => orderedCochainRepresentation (ι := ι) (κ := κ) p p₁ p₂
local notation "av" => orderedCochainAverage (ι := ι) (κ := κ) p p₁ p₂
local notation "I" => orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂
local notation "d" => orderedFibreInvariantDifferential (ι := ι) (κ := κ) p p₁ p₂
local notation "D" => coordinateKoszulAction (σ := Z) (R := K) M N
local notation "L" => orderedFibreDualKoszulComplex (ι := ι) (κ := κ) p p₁ p₂


/-- Perfect multiplication pairings on the output and the product of the
inputs, with the same value-line character on the block subgroup. In the
intended application both characters are the block sign. This condition
is required only over the specified field, with no lift to a local ring. -/
def HasOrderedFibrePairings : Prop :=
  ∃ (B : M ≃ₗ[K] Module.Dual K M) (C : N ≃ₗ[K] Module.Dual K N) (χ : G → Kˣ),
    (∀ (f : A) x y, B (f • x) y = B x (f • y)) ∧
    (∀ (f : A) x y, C (f • x) y = C x (f • y)) ∧
    (∀ g x y, B (U g x) (U g y) = (χ g : K) * B x y) ∧
    (∀ g x y, C (W g x) (W g y) = (χ g : K) * C x y)

local notation "H" => orderedFibreHom ι κ p p₁ p₂

/-- Forgetting polynomial linearity embeds the equivariant Hom in the
coefficient space. Its image consists of the equivariant intertwiners. -/
private def forgetOrderedHom : H →ₗ[K] E where
  toFun f := f.val.restrictScalars K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two conditions defining the image of the equivariant Hom. -/
private theorem mem_forgetOrderedHom (a : E) :
    a ∈ LinearMap.range (forgetOrderedHom (ι := ι) (κ := κ) p p₁ p₂) ↔
    (∀ g x, a (U g x) = W g (a x)) ∧ (∀ (f : A) x, a (f • x) = f • a x) := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨fun g x => b.property g x, fun f x => b.val.map_smul f x⟩
  · rintro ⟨he,hl⟩
    exact ⟨⟨{ toAddHom := a.toAddHom, map_smul' := hl },he⟩,rfl⟩

/-- On a field fibre with perfect multiplication pairings the top cycles
of the dual invariant complex are linearly isomorphic to the equivariant
polynomial Hom. No assumption on the support of the triple is used. -/
theorem nonempty_orderedTopCyclesEquivHom
    (h : HasOrderedFibrePairings (ι := ι) (κ := κ) p p₁ p₂)
    {n : ℕ} (e : Z ≃ Fin (n+1)) :
    Nonempty ((d n).dualMap.ker ≃ₗ[K] H) := by
  obtain ⟨B,C,χ,hB,hC,hU,hW⟩ := h
  let := orderedSpectrumFibre_finite (ι := ι ⊕ κ) p
  let b := (Finsupp.basisSingleOne : Module.Basis Z K V).reindex e
  let ev : (V [⋀^Fin (n+1)]→ₗ[K] E) ≃ₗ[K] E := topFormValue b
  let T := ev.symm.dualMap.trans (coefficientDuality B C)
  let r := (av (n+1)).dualMap.comp ((d n).dualMap.ker.subtype)
  let j := forgetOrderedHom (ι := ι) (κ := κ) p p₁ p₂
  have hj : Function.Injective j := fun _ _ he =>
    Subtype.ext (LinearMap.ext fun x => LinearMap.congr_fun he x)
  have ha : Function.LeftInverse (I (n+1)).subtype.dualMap (av (n+1)).dualMap :=
    fun f => LinearMap.ext fun x => congrArg f (orderedCochainAverage_leftInverse p p₁ p₂ _ x)
  have hr : Function.Injective r := ha.injective.comp (Submodule.subtype_injective _)
  have ht (F : Module.Dual K (V [⋀^Fin (n+1)]→ₗ[K] E)) :
      F ∈ r.range ↔ T F ∈ j.range := by
    rw [ordered_topCycles_range, mem_forgetOrderedHom]
    change _ ↔ (∀ g x, coefficientDuality B C (ev.symm.dualMap F) (U g x) =
      W g (coefficientDuality B C (ev.symm.dualMap F) x)) ∧ _
    rw [← coefficientDuality_equivariant_iff B C U W χ hU hW,
      topFormValue_boundary_iff b]
    refine and_congr ?_ (coefficientDuality_linear_iff B C hB hC (ev.symm.dualMap F))
    have hg (g : G) (a : V [⋀^Fin (n+1)]→ₗ[K] E) :
        ev (act (n+1) g a) = ρ g (ev a) := ordered_topFormValue_action p p₁ p₂ e g a
    constructor
    · intro hf g y
      change F (ev.symm (ρ g y)) = F (ev.symm y)
      have hy := hg g (ev.symm y)
      rw [ev.apply_symm_apply] at hy
      rw [← hy, ev.symm_apply_apply, hf]
    · intro hf g a
      have hy : F (ev.symm (ρ g (ev a))) = F (ev.symm (ev a)) := hf g (ev a)
      rwa [← hg, ev.symm_apply_apply, ev.symm_apply_apply] at hy
  have he : Submodule.map T.toLinearMap r.range = j.range := by
    ext y
    obtain ⟨F,rfl⟩ := T.surjective y
    rw [← ht]
    exact ⟨fun ⟨x,hx,he⟩ => T.injective he ▸ hx, fun hf => ⟨F,hf,rfl⟩⟩
  exact ⟨(LinearEquiv.ofInjective r hr).trans
    ((T.ofSubmodules _ _ he).trans (LinearEquiv.ofInjective j hj).symm)⟩

/-- With the ordered fibre pairings and a positive total number of
labels, top homology is isomorphic to the space of equivariant module
maps. All higher terms vanish, so top homology is the last kernel. -/
theorem nonempty_orderedTopHomologyEquivHom
    (h : HasOrderedFibrePairings (ι := ι) (κ := κ) p p₁ p₂)
    (hp : 0 < 2 * (Fintype.card ι + Fintype.card κ)) :
    Nonempty ((L).homology (2 * (Fintype.card ι + Fintype.card κ)) ≃ₗ[K] H) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hc : Fintype.card Z = n+1 := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.mul_comm, hn]
  obtain ⟨e⟩ := nonempty_orderedTopCyclesEquivHom p p₁ p₂ h (Fintype.equivFinOfCardEq hc)
  have hz := isZero_orderedDualKoszulTerm_above_dimension (ι := ι) (κ := κ)
    p p₁ p₂ (n+1+1) (by omega)
  let u := (L).isoHomologyπ (n+1+1) (n+1) (by simp) (hz.eq_of_src _ _)
  let v := ((L).cyclesIsKernel (n+1) n (by simp)).conePointUniqueUpToIso
    (ModuleCat.kernelIsLimit ((L).d (n+1) n))
  rw [hn]
  let w := (u.symm ≪≫ v).toLinearEquiv
  have hk : LinearMap.ker ((L).d (n+1) n).hom = (d n).dualMap.ker := by
    apply congrArg LinearMap.ker
    apply LinearMap.ext
    intro x
    simp only [orderedFibreDualKoszulComplex, dualModuleCochainComplex,
      ChainComplex.of_d, orderedFibreInvariantKoszulComplex, CochainComplex.of_d,
      ModuleCat.hom_ofHom]
  exact ⟨w.trans ((LinearEquiv.ofEq _ _ hk).trans e)⟩

/-- The top and zeroth homology of the dual ordered complex have the
same dimension, including in the case where the union fibre is empty. -/
theorem finrank_orderedTopHomology_eq_zeroDegree
    (h : HasOrderedFibrePairings (ι := ι) (κ := κ) p p₁ p₂)
    (hp : 0 < 2 * (Fintype.card ι + Fintype.card κ)) :
    Module.finrank K ((L).homology (2 * (Fintype.card ι + Fintype.card κ))) =
      Module.finrank K ((L).homology 0) := by
  let := finite_orderedFibreInvariantCochains (ι := ι) (κ := κ) p p₁ p₂ 0
  let f := d 0
  let q := Submodule.quotEquivOfEq _ _ f.range_dualMap_eq_dualAnnihilator_ker
  let z := (homologyZeroEquivQuotient L).trans (q.trans
    ((Subspace.quotAnnihilatorEquiv f.ker).trans
      (orderedFibreHomEquivInvariantKernel (ι := ι) (κ := κ) p p₁ p₂).dualMap))
  obtain ⟨t⟩ := nonempty_orderedTopHomologyEquivHom p p₁ p₂ h hp
  exact t.finrank_eq.trans ((@Subspace.dual_finrank_eq K ↥H _ _ _).symm.trans z.finrank_eq.symm)

end
end UnionCorr.Isospectral
