import StanleyConj.Gr36Frame
import StanleyConj.S6Gr36Order

/-!
# A multigraded free resolution of the cone over Gr(3,6)

The underlying polynomial ring has one variable for each of the twenty
triples. The quotient is by the actual kernel of substitution of generic
minors. The two lists in Gr36Frame give a length bound of ten. The construction
does not require the Betti table or an exactness hypothesis.
-/

noncomputable section

open MvPolynomial UnionCorr.S6 Gr36.Schreyer

namespace Gr36

/-- The shifts of the first free module are the contents of the 35
incomparable pairs of triples. -/
theorem quad_shifts (i : Fin 35) :
    shifts plWt (fun _ => 0) l i = pairWt (lhs i) := by
  have h := quad_weight i (quad_leads i).1
  simpa only [shifts, add_zero] using h

/-- The Plücker columns are homogeneous for the six torus coordinates. -/
theorem quad_pure (i : Fin 35) :
    Pure plWt (fun _ => 0) (shifts plWt (fun _ => 0) l i) (g i) := by
  rw [quad_shifts]
  intro t h
  rw [add_zero]
  exact quad_weight i h

namespace Short

/-- The table in `Gr36Slots` uses exactly the original variable labels. -/
theorem edge_eq : ∀ i, edge i = lhs (idx i) := by decide

/-- A label in a leading pair occurs in the corresponding Plücker monomial. -/
theorem mem_of_hits {i : Fin 35} {v : Fin 20} (h : hits i v = true) :
    col v ∈ (l (idx i)).2.support := by
  simp only [hits, edge_eq, Bool.or_eq_true, beq_iff_eq] at h
  exact (mem_pairExp _ _).mpr (h.imp (fun e => congrArg col e.symm)
    (fun e => congrArg col e.symm))

/-- Each containment check on variable labels gives the promised
divisibility of Plücker monomials. All leading pairs are squarefree. -/
theorem inside_le : InsideLe (l ∘ idx) := by
  intro a i j k h
  let d := ((l (idx i)).2 ⊔ (l (idx j)).2) ⊔ (l (idx k)).2
  have hm (v : Fin 20) (hv : (hits i v || hits j v || hits k v) = true) :
      col v ∈ d.support := by
    simp only [Bool.or_eq_true] at hv
    rcases hv with (hi|hj)|hk
    · exact Finsupp.support_mono (le_sup_left.trans le_sup_left) (mem_of_hits hi)
    · exact Finsupp.support_mono (le_sup_right.trans le_sup_left) (mem_of_hits hj)
    · exact Finsupp.support_mono le_sup_right (mem_of_hits hk)
  simp only [inside, Bool.and_eq_true, edge_eq] at h
  exact pair_le (lhs_bad (idx a)).1 (hm _ h.1) (hm _ h.2)

/-- The permutation does not change the image ideal. -/
theorem permuted_range :
    LinearMap.range (matrix (g ∘ idx)) = LinearMap.range (matrix g) := by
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
  exact ⟨j,congrArg g hj⟩

/-- Every leading term in the image is divisible by one of the permuted
column leads, using the Gröbner basis established by straightening. -/
theorem permuted_basis : IsBasis o (g ∘ idx) (l ∘ idx) := by
  intro x hx t ht
  rw [permuted_range] at hx
  obtain ⟨i,hi⟩ := quad_groebner x hx t ht
  obtain ⟨j, hj⟩ := onto i
  exact ⟨j, by simpa only [Function.comp_apply, hj] using hi⟩

end Short

/-- Augment the rank-one target by substitution of the generic minors,
viewed as the quotient by its kernel. -/
def coneAug : (Unit → R) →ₗ[R] Cone := coneIdeal.mkQ.comp (LinearMap.proj ())

/-- A polynomial free resolution of the cone over Gr(3,6) of length at
most ten, graded by the six Plücker label counts. The first differential
consists of the 35 minimal quadratic generators in the indicated order.
The nine further steps include exactness at the top. Minimality of those
steps and their Betti numbers are separate questions. -/
theorem cone_free_resolution :
    Function.Surjective coneAug ∧
    LinearMap.range (matrix (g ∘ Short.idx)) = LinearMap.ker coneAug ∧
    (∀ i, IsWeightedHomogeneous plWt (quad (Short.idx i)) (pairWt (lhs (Short.idx i)))) ∧
    FreeSteps plWt 9 (fun i => pairWt (lhs (Short.idx i)))
      (LinearMap.ker (matrix (g ∘ Short.idx))) := by
  refine ⟨?_, ?_, fun i => quad_weight _, ?_⟩
  · intro x
    obtain ⟨y,hy⟩ := Submodule.mkQ_surjective coneIdeal x
    exact ⟨fun _ => y,hy⟩
  · rw [Short.permuted_range]
    ext x
    rw [mem_range_g, LinearMap.mem_ker]
    change x () ∈ coneIdeal ↔ coneIdeal.mkQ (x ()) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  · have he : shifts plWt (fun _ => 0) (l ∘ Short.idx) =
        fun i => pairWt (lhs (Short.idx i)) := funext fun i => quad_shifts _
    rw [← he]
    exact Short.inside_le.nine_steps Short.permuted_basis
      (fun i => quad_leads (Short.idx i)) (fun i => quad_pure (Short.idx i))

end Gr36
