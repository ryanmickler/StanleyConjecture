import StanleyConj.DolegaComparisonTensor
import StanleyConj.DolegaGeometric

/-!
# The comparison over pairwise different shifts

This file proves `Dolega.Moving.DisjointComparisonAll`, the statement in §3 of
`notes/macdonald_cumulants/schur_positivity.md` that describes the ordered covers when all shifts
are different. It uses no admitted result.

Let P be a prime of the plane coordinates that contains the ideal of an allocation and none of the
differences of the shifts. Modulo P the point of each label lies on the plane scheme of its block,
hence on that of one input in the block. Choose this input for every label. The equations at P then
split into the equations of the inputs, and these force each input to receive as many labels as it
has cells. The choice is therefore given by a permutation of the labels, and P contains the ideal of
the corresponding component. The same splitting shows that the two ideals are equal in the local
ring at P.

With this, Dołęga's conjecture follows from the remaining hypothesis
`Dolega.Moving.EndpointGradings`.
-/

open MvPolynomial Dolega.Refinement
open scoped Classical

namespace Dolega.Moving
noncomputable section

set_option maxSynthPendingDepth 6

namespace Comparison

variable {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℂ R]
variable [IsLocalRing R] [IsDomain R]
variable (lam : ι → YoungDiagram) (v : Label lam → Fin 2 → R)
variable (π : Setoid ι) (a : Allocation (input lam) π) {u : ι → R}

omit [IsLocalRing R] [IsDomain R] in
/-- If a prime contains the evaluated ideals of all inputs, the assignment of labels to inputs is
the reference assignment composed with a permutation. Inputs may be empty. -/
theorem permutation (b : Label lam → ι)
    {Q : Ideal R} [Q.IsPrime] (h : (⨆ i, single lam v b u i) ≤ Q) :
    ∃ g : Equiv.Perm (Label lam), input lam ∘ g = b := by
  have hs (i : ι) : Fintype.card {l // b l = i} = Fintype.card (Fin (lam i).size) := by
    have hc := count lam {i} u (v := fun l : {l // b l = i} => v l.val) (iSup_le_iff.mp h i)
    rw [Rows.size_rowSum, Finset.sum_singleton, Nat.card_eq_fintype_card] at hc
    rw [Fintype.card_fin]
    exact hc
  let e (i) := Fintype.equivOfCardEq (hs i)
  exact ⟨(Equiv.sigmaFiberEquiv b).symm.trans (Equiv.sigmaCongrRight e), rfl⟩

/-- If the maximal ideal contains the ideal of the allocation, it contains the ideal of a compatible
component. -/
theorem coverage (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (h : blocks lam v π a.val u ≤ IsLocalRing.maximalIdeal R) :
    ∃ g : Equiv.Perm (Label lam), alloc (input lam) π g = a ∧
      (⨆ i, single lam v (input lam ∘ g) u i) ≤ IsLocalRing.maximalIdeal R := by
  obtain ⟨b, hb, hv⟩ := assignment lam v π a.val hu h
  rw [split_blocks lam v b π a.val hu hv hb] at h
  obtain ⟨g, hg⟩ := permutation lam v b h
  refine ⟨g, Subtype.ext (funext fun l => ?_), hg.symm ▸ h⟩
  exact (congrArg (Quotient.mk π) (congrFun hg l)).trans (hb l)

/-- If the maximal ideal contains the ideal of a compatible component, the ideals of the allocation
and of the component are equal. -/
theorem local_equality (hu : ∀ i j, i ≠ j → IsUnit (u i - u j))
    (g : Equiv.Perm (Label lam)) (hg : alloc (input lam) π g = a)
    (h : (⨆ i, single lam v (input lam ∘ g) u i) ≤ IsLocalRing.maximalIdeal R) :
    blocks lam v π a.val u = ⨆ i, single lam v (input lam ∘ g) u i := by
  let b := input lam ∘ g
  have hv (l : Label lam) : Rows.movingIdeal lam {b l} u ≤
      (IsLocalRing.maximalIdeal R).comap (eval (v l)) :=
    supported_at lam {b l} u (v := fun x : {x // b x = b l} => v x.val)
      (iSup_le_iff.mp h (b l)) ⟨l, rfl⟩
  exact split_blocks lam v b π a.val hu hv (congrFun (congrArg Subtype.val hg))

end Comparison

open Comparison

variable {d : ℕ} (lam : Fin (d+1) → YoungDiagram)

set_option maxHeartbeats 600000 in
/-- The comparison of the ordered covers over pairwise different shifts, for the shapes `lam`. -/
theorem disjointCharts_holds : DisjointCharts lam := by
  intro π a P hp hd
  let R := Localization.AtPrime P
  let f := algebraMap (Plane (Base d) (Label lam)) R
  let φ := IsScalarTower.toAlgHom ℂ (Base d) R
  have hf (x) : f (C x) = φ x := (IsScalarTower.algebraMap_apply (Base d)
    (Plane (Base d) (Label lam)) R x).symm
  let G := fun i => ({i} : Finset (Fin (d+1)))
  let u := φ ∘ Rows.shift d
  let v := fun l k => f (X (l,k))
  have hφ : IsUnit (φ.toRingHom (Rows.crossProduct G (Rows.shift d))) := by
    rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← hf]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff R P _).mpr
      (hd ⟨_, Submonoid.mem_powers _⟩)
  have hu (i j) (hij : i ≠ j) : IsUnit (u i - u j) :=
    Rows.separated_of_isUnit φ.toRingHom hφ hij i (Finset.mem_singleton_self i) j
      (Finset.mem_singleton_self j)
  have hle (I : Ideal (Plane (Base d) (Label lam))) :
      I ≤ P ↔ I.map f ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.map_le_iff_le_comap]
    exact (congrArg (I ≤ ·) (IsLocalization.AtPrime.under_maximalIdeal R P)).symm.to_iff
  constructor
  · intro h
    rw [hle, map_allocation lam φ f hf] at h
    obtain ⟨g, hg, hc⟩ := coverage lam v π a hu h
    refine ⟨g, hg, ?_⟩
    rw [hle, map_component lam φ f hf]
    exact hc
  · intro g hg h
    rw [hle, map_component lam φ f hf] at h
    rw [map_allocation lam φ f hf, map_component lam φ f hf]
    exact local_equality lam v π a hu g hg h

/-- The statement `Moving.DisjointComparisonAll` holds, for every number of inputs and all shapes,
including empty inputs and repeated shapes. The proof uses no admitted result. -/
theorem disjointComparisonAll_holds : DisjointComparisonAll :=
  fun _ lam => disjointCharts_holds lam

end
end Dolega.Moving

namespace Dolega
open SymFun

/-- Dołęga, *Macdonald cumulants, G-inversion polynomials and G-parking functions*,
arXiv:1707.02656v2, Conjecture 1.2, p. 4, follows from `Moving.EndpointGradings` at one embedding of
ℚ(q,t) in ℂ. This hypothesis has a written proof in `notes/macdonald_cumulants/schur_positivity.md`
and no Lean proof yet. The conclusion holds for every positive number of partitions. The proof also
uses Haiman's Theorems 1 and 2, which the library admits. https://arxiv.org/pdf/1707.02656v2#page=4
-/
theorem dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_endpoint_gradings
    {φ : QQt →+* ℂ} (hg : Moving.EndpointGradings φ) :
    dolega_1707_02656v2_conj_1_2_macdonald_positivity :=
  dolega_1707_02656v2_conj_1_2_macdonald_positivity_of_moving_charts
    Moving.disjointComparisonAll_holds hg

end Dolega
