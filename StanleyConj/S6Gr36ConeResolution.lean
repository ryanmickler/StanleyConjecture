import StanleyConj.Gr36LeadingTerms
import StanleyConj.S6Gr36Order

/-!
# A graded free resolution of length at most ten of the Plücker cone of Gr(3,6)

This module proves `Gr36.cone_free_resolution`: the coordinate ring R/I (`Gr36.Cone`) of the
affine cone over Gr(3,6), where I is the cone ideal, has a free resolution over R of length at
most ten, homogeneous for the six label counts. It combines the Gröbner basis of `S6Gr36Order` with
the pair lists of `Gr36LeadingTerms`, and is the conclusion of
`notes/inprogress/macdonald_flow_polytope/plucker_resolution.md`, §2. The theorem is
unconditional. It uses neither the Betti table of Gruson, Sam and Weyman nor any exactness
hypothesis.

**Notation.** R, the cone ideal I, the ring R/I and the quadrics q_k are as in `S6Gr36Standard`,
`S6Gr36Quadrics` and `S6Gr36Presentation`. The grading gives p_J the weight e_J ∈ ℤ⁶, the
indicator vector of J (`UnionCorr.S6.plWt J`). It determines the ordinary degree, which is a
third of the sum of the entries. The reordering ι of the quadrics (`Gr36.LengthTen.idx`) and the
pairs E(j) are those of `Gr36Slots`. The augmentation ε (`Gr36.coneAug`) is the quotient map from
the free module of rank one to R/I.

**Main results.**
* `Gr36.LengthTen.inside_le`: the finite checks of `Gr36Slots` give divisibility of the reordered
  leading monomials.
* `Gr36.LengthTen.permuted_basis`: the reordered quadrics form a Gröbner basis.
* `Gr36.cone_free_resolution`: R/I ← R ← R³⁵ ← G_2 ← ⋯ ← G_10 ← 0 is a graded free resolution,
  with the reordered quadrics as first matrix.

The matrices above the first come from the Schreyer construction. The theorem says nothing about
their ranks or their minimality. The minimal resolution with the ranks of Gruson, Sam and Weyman
is the statement `Gr36.Resolution.grusonSamWeyman2013_sec_6_3_minimal_resolution`, which `S6Gr36Selection` deduces
from explicit data not yet constructed in Lean.

**Sources.** `plucker_resolution.md`, §2, last paragraph, and
`notes/inprogress/macdonald_flow_polytope/construction_record.md`, §9 "The Plücker resolution of
Gr(3,6)".
-/

noncomputable section

open MvPolynomial UnionCorr.S6 Gr36.Schreyer

namespace Gr36

/-- The shift of the i-th basis vector of R³⁵, the weight of the leading term of the i-th
quadric, is the content of its incomparable pair (`Gr36.pairWt`). -/
theorem quad_shifts (i : Fin 35) :
    shifts plWt (fun _ => 0) quadLead i = pairWt (lhs i) := by
  have h := quad_weight i (quad_leads i).1
  simpa only [shifts, add_zero] using h

/-- Each quadric is homogeneous for the six label counts, of the shift of its basis vector. -/
theorem quad_pure (i : Fin 35) :
    Pure plWt (fun _ => 0) (shifts plWt (fun _ => 0) quadLead i) (quadColumn i) := by
  rw [quad_shifts]
  intro t h
  rw [add_zero]
  exact quad_weight i h

namespace LengthTen

/-- The pairs E(i) of `Gr36Slots` are the incomparable pairs of the reordered rules: E(i) is the
incomparable pair of rule ι(i). -/
theorem edge_eq : ∀ i, edge i = lhs (idx i) := by decide

/-- If the triple numbered v is in the pair E(i), then p_v occurs in the leading monomial of
the reordered column i. -/
theorem mem_of_hits {i : Fin 35} {v : Fin 20} (h : hits i v = true) :
    lexCoord v ∈ (quadLead (idx i)).2.support := by
  simp only [hits, edge_eq, Bool.or_eq_true, beq_iff_eq] at h
  exact (mem_pairExp _ _).mpr (h.imp (fun e => congrArg lexCoord e.symm)
    (fun e => congrArg lexCoord e.symm))

/-- The reordered leading monomials satisfy the inside condition of `Gr36LeadingTerms`
(`InsideLe`): each positive containment check C(a; i, j, k) of `Gr36Slots` gives divisibility.
Each leading monomial is a product of two distinct variables, so it divides a monomial that
contains both variables. -/
theorem inside_le : InsideLe (quadLead ∘ idx) := by
  intro a i j k h
  let d := ((quadLead (idx i)).2 ⊔ (quadLead (idx j)).2) ⊔ (quadLead (idx k)).2
  have hm (v : Fin 20) (hv : (hits i v || hits j v || hits k v) = true) :
      lexCoord v ∈ d.support := by
    simp only [Bool.or_eq_true] at hv
    rcases hv with (hi|hj)|hk
    · exact Finsupp.support_mono (le_sup_left.trans le_sup_left) (mem_of_hits hi)
    · exact Finsupp.support_mono (le_sup_right.trans le_sup_left) (mem_of_hits hj)
    · exact Finsupp.support_mono le_sup_right (mem_of_hits hk)
  simp only [inside, Bool.and_eq_true, edge_eq] at h
  exact pair_le (lhs_bad (idx a)).1 (hm _ h.1) (hm _ h.2)

/-- Reordering the 35 columns does not change the image of the matrix. -/
theorem permuted_range :
    LinearMap.range (matrix (quadColumn ∘ idx)) = LinearMap.range (matrix quadColumn) := by
  have aux (a b : Fin 35 → Unit → R) (hab : ∀ i, ∃ j, b j = a i) :
      LinearMap.range (matrix a) ≤ LinearMap.range (matrix b) := by
    rintro _ ⟨x,rfl⟩
    have hx : matrix a x = ∑ i, x i • a i := by
      funext j
      rw [matrix_apply, Finset.sum_apply]
      rfl
    rw [hx]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨j, hj⟩ := hab i
    rw [← hj]
    exact Submodule.smul_mem _ _ (column_mem b j)
  refine le_antisymm (aux _ _ fun i => ⟨idx i,rfl⟩) (aux _ _ ?_)
  intro i
  obtain ⟨j,hj⟩ := onto i
  exact ⟨j,congrArg quadColumn hj⟩

/-- The reordered quadrics, with their incomparable monomials as leading terms, form a Gröbner
basis of their image, by `Gr36.quad_groebner`. -/
theorem permuted_basis : IsGroebnerBasis quadOrder (quadColumn ∘ idx) (quadLead ∘ idx) := by
  intro x hx t ht
  rw [permuted_range] at hx
  obtain ⟨i,hi⟩ := quad_groebner x hx t ht
  obtain ⟨j, hj⟩ := onto i
  exact ⟨j, by simpa only [Function.comp_apply, hj] using hi⟩

end LengthTen

/-- The augmentation ε from the free module of rank one to R/I: the quotient map R → R/I. -/
def coneAug : (Unit → R) →ₗ[R] Cone := coneIdeal.mkQ.comp (LinearMap.proj ())

/-- A graded free resolution of the cone over Gr(3,6) of length at most ten. The four parts
state that the augmentation R → R/I is surjective; that the image of the reordered matrix of
quadrics R³⁵ → R is its kernel; that each reordered quadric is homogeneous for the six label
counts, of the content of its incomparable pair; and that the kernel of this matrix has a
graded free resolution by nine finite free modules (`FreeSteps plWt 9`), with these contents
as the shifts of R³⁵. The quadrics are minimal generators by `Gr36.first_minimal`. The theorem
does not address the minimality or the ranks of the nine further modules. -/
theorem cone_free_resolution :
    Function.Surjective coneAug ∧
    LinearMap.range (matrix (quadColumn ∘ LengthTen.idx)) = LinearMap.ker coneAug ∧
    (∀ i, IsWeightedHomogeneous plWt (quad (LengthTen.idx i)) (pairWt (lhs (LengthTen.idx i)))) ∧
    FreeSteps plWt 9 (fun i => pairWt (lhs (LengthTen.idx i)))
      (LinearMap.ker (matrix (quadColumn ∘ LengthTen.idx))) := by
  refine ⟨?_, ?_, fun i => quad_weight _, ?_⟩
  · intro x
    obtain ⟨y,hy⟩ := Submodule.mkQ_surjective coneIdeal x
    exact ⟨fun _ => y,hy⟩
  · rw [LengthTen.permuted_range]
    ext x
    rw [mem_range_g, LinearMap.mem_ker]
    change x () ∈ coneIdeal ↔ coneIdeal.mkQ (x ()) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  · have he : shifts plWt (fun _ => 0) (quadLead ∘ LengthTen.idx) =
        fun i => pairWt (lhs (LengthTen.idx i)) := funext fun i => quad_shifts _
    rw [← he]
    exact LengthTen.inside_le.nine_steps LengthTen.permuted_basis
      (fun i => quad_leads (LengthTen.idx i)) (fun i => quad_pure (LengthTen.idx i))

end Gr36
