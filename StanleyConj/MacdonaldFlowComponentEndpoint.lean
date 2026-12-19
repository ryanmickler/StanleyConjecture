import StanleyConj.MacdonaldFlowComponentKernel

/-!
# Euler products for the component-equivariant endpoint

The four multisets in §3 of `notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026). We use the source-over-target convention for matrix
coefficients. The simultaneous centralizer is computed by weight spaces,
so the construction uses no choice of a basis of commuting matrices.
-/

noncomputable section

open Finset SymFun Geo UnionCorr UnionCorr.Window

namespace MacdonaldFlow.Component

open Classical

variable {ι : Type} {μ ν lam : YoungDiagram}

/-- A plane weight and its exponents in the successive component ratios. -/
abbrev Label (ι : Type) := Weight × (ι → ℤ)

/-- The weight of a matrix coefficient taking cell b to cell c. -/
def entry (a : Fin (growingColumns ν lam) → ι → ℤ) (b c : Skew ν lam) : Label ι :=
  (cellWt b.val - cellWt c.val, a (Cone.Generators.index b) - a (Cone.Generators.index c))

/-- Matrices supported on a single character and commuting with both shifts. -/
def commuting (ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ι → ℤ)
    (v : Label ι) : Submodule ℂ (Matrix (Skew ν lam) (Skew ν lam) ℂ) where
  carrier := {M | (∀ d, M * skewMat ν lam d = skewMat ν lam d * M) ∧
    ∀ b c, entry a b c ≠ v → M c b = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro M N ⟨hM, h⟩ ⟨hN, k⟩
    exact ⟨fun d => by rw [Matrix.add_mul, Matrix.mul_add, hM d, hN d],
      fun b c hv => by simp [h b c hv, k b c hv]⟩
  smul_mem' := by
    rintro t M ⟨hM, h⟩
    exact ⟨fun d => by rw [Matrix.smul_mul, Matrix.mul_smul, hM d],
      fun b c hv => by simp [h b c hv]⟩

/-- Character E of the simultaneous centralizer. The labels must be
constant along horizontal adjacencies to grade the skew module. -/
def centralizer (ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ι → ℤ) :
    Multiset (Label ι) :=
  (univ.image (fun p : Skew ν lam × Skew ν lam => entry a p.1 p.2)).val.bind
    fun v => Multiset.replicate (Module.finrank ℂ (commuting ν lam a v)) v

/-- The plane and component weights of all sites at the levels selected
by a pair of lower and upper bounds. -/
def levels (ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ι → ℤ)
    (lo hi : ℕ → ℕ) : Multiset (Label ι) :=
  (univ : Finset (Fin (growingColumns ν lam) × Fin (growingColumns ν lam))).val.bind fun ij =>
    let i := ij.1
    let j := ij.2
    let f := min (height ν lam i) (height ν lam j)
    (Ico (lo f) (hi f)).val.map fun (p : ℕ) =>
      (wt2 (1 + (column ν lam i : ℤ) - column ν lam j)
        ((ν.colLen (column ν lam i) : ℤ) - lam.colLen (column ν lam j) + 1 + p), a i - a j)

/-- The removed normals C and P, and added normals J and U. -/
structure Normals (ι : Type) where
  /-- Nested-pair normal coordinates, with trivial extra grading. -/
  nested : Multiset (Label ι)
  /-- Vertical chain levels at or above the capacity. -/
  high : Multiset (Label ι)
  /-- Direct levels with no corresponding chain map. -/
  missing : Multiset (Label ι)
  /-- Twisted dual of the frame orbit directions. -/
  orbitDual : Multiset (Label ι)

/-- The four characters of equation (3). Vertical centralizer weights
are obtained by removing q from the chain levels. Take the difference
H − E before dualizing, and forget the extra action only for C. -/
def normals (μ ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ι → ℤ) : Normals ι :=
  let E := centralizer ν lam a
  let H := (levels ν lam a (fun _ => 0) id).map fun v => (v.1 - wt2 1 0, v.2)
  let C := Cone.mixedWeights ν lam - E.map (fun v => wt2 1 1 - v.1)
  { nested := C.map fun v => (v, 0)
    high := levels ν lam a (fun _ => μ.colLen 1) id
    missing := levels ν lam a id (fun _ => μ.colLen 1)
    orbitDual := (H - E).map fun v => (wt2 1 1 - v.1, -v.2) }

/-- Product of one minus each monomial, with multiplicities. -/
def euler (B : Multiset (Label ι)) : Laurent ι :=
  (B.map fun v => 1 - AddMonoidAlgebra.single v.2
    (macQ ^ v.1 .e1 * macT⁻¹ ^ v.1 .e2)).prod

/-- Numerator of the endpoint including the Claim K monomial. -/
def top (μ ν lam : YoungDiagram) (B : Normals ι) : Laurent ι :=
  algebraMap QQt _ (macClaimKFactor μ ν lam) * euler (B.nested + B.high)

/-- Denominator of the endpoint including the flow ambient monomial. -/
def bottom (μ : YoungDiagram) (B : Normals ι) : Laurent ι :=
  algebraMap QQt _ (coneMonomial μ) * euler (B.missing + B.orbitDual)

variable [Fintype ι]

/-- Shift the horizontal exponent of each normal and restore degree one. -/
def shifted (g : ι → ℕ) (B : Multiset (Label ι)) : Multiset Weight :=
  B.map fun v => addDeg (v.1 + Finsupp.single TBasis.e1 (shift g v.2))

/-- Euler products specialize to the plane Euler products in the ambient theorem. -/
theorem atGap_euler (g : ι → ℕ) (B : Multiset (Label ι)) :
    atGap g (euler B) = Cone.planeEuler (shifted g B) := by
  induction B using Multiset.induction_on with
  | empty => simp [euler, shifted, Cone.planeEuler]
  | cons v B ih =>
    unfold euler shifted Cone.planeEuler at *
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, map_one,
      atGap_single, ih]
    congr 1
    simp [addDeg, zpow_add₀ macQ_ne_zero]
    ring


omit [Fintype ι] in
/-- No added normal has trivial plane character. A trivial direct slot
would belong to the chain range, and no vertical chain map has weight β. -/
theorem added_nontrivial (μ ν lam : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) (v : Label ι)
    (hv : v ∈ (normals μ ν lam a).missing + (normals μ ν lam a).orbitDual) :
    v.1 .e1 ≠ 0 ∨ v.1 .e2 ≠ 0 := by
  rcases Multiset.mem_add.mp hv with hj | hu
  · obtain ⟨⟨i,j⟩,_,hp⟩ := Multiset.mem_bind.mp hj
    obtain ⟨p,hmem,rfl⟩ := Multiset.mem_map.mp hp
    have hm := (mem_Ico.mp (Finset.mem_val.mp hmem)).1
    simp only [id_eq, height] at hm
    simp only [wt2_e1, wt2_e2]
    by_contra! h
    have hij : column ν lam i ≤ column ν lam j := by omega
    have hv := ν.colLen_anti _ _ hij
    have hl := lam.colLen_anti _ _ hij
    omega
  · obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hu
    have hc := Multiset.subset_of_le (Multiset.sub_le_self ((levels ν lam a (fun _ => 0) id).map
      (fun v => (v.1 - wt2 1 0, v.2))) (centralizer ν lam a))
    obtain ⟨v,hlevel,rfl⟩ := Multiset.mem_map.mp (hc hb)
    obtain ⟨⟨i,j⟩,_,hp⟩ := Multiset.mem_bind.mp hlevel
    obtain ⟨p,hmem,rfl⟩ := Multiset.mem_map.mp hp
    have hm := (mem_Ico.mp (Finset.mem_val.mp hmem)).2
    simp only [id_eq, height] at hm
    simp only [Finsupp.sub_apply, wt2_e1, wt2_e2]
    by_contra! h
    have hij : column ν lam j ≤ column ν lam i := by omega
    have hl := lam.colLen_anti _ _ hij
    omega

/-- The endpoint denominator is nonzero even at the physical point. -/
theorem bottom_physical_ne_zero (μ ν lam : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) :
    atGap 0 (bottom μ (normals μ ν lam a)) ≠ 0 := by
  rw [bottom, map_mul, AlgHom.commutes, atGap_euler]
  refine mul_ne_zero (show coneMonomial μ ≠ 0 from
    mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)) ?_
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨w,hw,he⟩ := Multiset.mem_map.mp h
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hw
  apply macQ_zpow_mul_ne_one _ _ (added_nontrivial μ ν lam a v hv)
  simpa [shift, addDeg] using (sub_eq_zero.mp he).symm

/-- The cleared Laurent identity determines a unique quotient. -/
theorem bottom_ne_zero (μ ν lam : YoungDiagram)
    (a : Fin (growingColumns ν lam) → ι → ℤ) :
    bottom μ (normals μ ν lam a) ≠ 0 := by
  intro h
  apply bottom_physical_ne_zero μ ν lam a
  rw [h, map_zero]

end MacdonaldFlow.Component
