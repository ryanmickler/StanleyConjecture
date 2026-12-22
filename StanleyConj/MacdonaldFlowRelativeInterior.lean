import StanleyConj.MacdonaldFlowFacets
import StanleyConj.MacdonaldFlowCodegree

/-!
# Relative interior, dimension and facets of the flow polytope

`MacdonaldFlowFacets` describes the flow polytope 𝒫_{n,R,s} by the family 𝓛 of inequalities
lhs_ι(x) ≤ rhs_ι (`MacdonaldFlow.FacetIneq`) on the conserved forward vectors, with a witness for
each inequality. `MacdonaldFlowCodegree` finds the least k for which some integer vector satisfies
the inequalities of k·𝒫_{n,R,s} strictly. This module deduces the corresponding statements about
𝒫_{n,R,s} as a convex set: its relative interior (Mathlib's `intrinsicInterior`), its dimension,
its facets and its codegree.

## Main results

* `MacdonaldFlow.intrinsicInterior_polytope`: for n, R, s ≥ 1 the relative interior of 𝒫_{n,R,s}
  is the set of conserved x with lhs_ι(x) < rhs_ι for every ι ∈ 𝓛, and
  `MacdonaldFlow.intrinsicInterior_smul_polytope` is the same statement for c·𝒫_{n,R,s} with real
  c > 0 and right sides c·rhs_ι.
* `MacdonaldFlow.isStrictInteriorPoint_iff_mem_intrinsicInterior`: for n, R, s, k ≥ 1 the strict
  interior points of k·𝒫_{n,R,s} in the sense of `MacdonaldFlow.IsStrictInteriorPoint` are the
  integer points of its relative interior.
* `MacdonaldFlow.isLeast_codegree_intrinsicInterior`: for n, R, s ≥ 1 the least k ≥ 1 such that
  the relative interior of k·𝒫_{n,R,s} contains an integer point is `MacdonaldFlow.codegree`.
* `MacdonaldFlow.affineSpan_polytope` and `MacdonaldFlow.polytopeDim_polytope`: for n, R, s ≥ 1
  the affine span of 𝒫_{n,R,s} is the space of conserved vectors, and
  dim 𝒫_{n,R,s} + R = 2nR + R(R − 1) + n²s.
* `MacdonaldFlow.isFacet_polytope_iff`: for n ≥ 2 and R, s ≥ 1 the facets of 𝒫_{n,R,s} are exactly
  the faces {x ∈ 𝒫_{n,R,s} : lhs_ι(x) = rhs_ι} for ι ∈ 𝓛. `MacdonaldFlow.ncard_facets` counts
  2nR + R(R − 1) + 2n²s + (2ⁿ − 2)² + 2n of them.

## The definition of a facet

Mathlib defines exposed faces (`IsExposed`) and has no definition of a facet of a convex set.
Here a facet of P (`MacdonaldFlow.Polyhedron.IsFacet`) is a nonempty exposed face of dimension
dim P − 1, where the dimension is that of the affine span
(`EnumerativeCombinatorics.polytopeDim`). `MacdonaldFlow.isFacet_polytope_iff_maximal` shows that
the facets of 𝒫_{n,R,s} are also the maximal elements among the exposed faces other than
𝒫_{n,R,s}.

## Proof

The namespace `MacdonaldFlow.Polyhedron` treats the set P of points of an affine subspace A of ℝ^κ
that satisfy finitely many inequalities f_i(x) ≤ b_i, when some x₀ ∈ A satisfies all of them
strictly.

* **Affine span and relative interior.** For y ∈ A the point x₀ + ε(y − x₀) lies in P for small
  ε > 0, so the affine span of P is A. The strict inequalities define a relatively open subset of
  A contained in P. Conversely, if x is in the relative interior, then x + ε(x − x₀) ∈ P for some
  ε > 0, and f_i(x₀) < b_i forces f_i(x) < b_i.
* **Codimension.** Suppose x ∈ A satisfies f_i(x) = b_i and every other inequality strictly. The
  first step, applied to A ∩ {f_i = b_i} and the other inequalities, shows that the face
  P ∩ {f_i = b_i} has affine span A ∩ {f_i = b_i}. Its direction is the kernel of f_i on the
  direction of A, where f_i is not zero because f_i(x₀) < f_i(x).
* **Every facet occurs.** Let F ≠ P be a nonempty exposed face. If F were contained in no face
  P ∩ {f_i = b_i}, then an average of points of F would satisfy every inequality strictly. The
  functional that exposes F would be maximal at a relative interior point, hence constant on P,
  and F would be P. So F ⊆ P ∩ {f_i = b_i} for some i. If F has dimension dim P − 1, then the two
  faces have the same affine span. The functional that exposes F is constant on that span, so the
  faces are equal.

For the comparison with `MacdonaldFlow.IsStrictInteriorPoint`, which uses every cut (A, B) other
than (∅, ∅) and (all sinks, all sources) and not only the admissible ones, take a strict interior
point w of K·𝒫_{n,R,s} with K the codegree. Every such cut is strict at (k/K)·w ∈ k·𝒫_{n,R,s} and
holds on k·𝒫_{n,R,s}, so it is strict on the relative interior
(`MacdonaldFlow.Polyhedron.lt_of_mem_intrinsicInterior`).

## Sources

The inequalities, the witnesses, the count and the codegree are those of `MacdonaldFlowFacets` and
`MacdonaldFlowCodegree`. The lemmas of `MacdonaldFlow.Polyhedron` are standard facts about
polyhedra, proved here from the definitions. The note `notes/flow_polytope/facets_and_codegree.md`
gives the argument.
-/

noncomputable section

open Finset EnumerativeCombinatorics
open scoped Pointwise Topology

namespace MacdonaldFlow

/-! ### Systems of linear inequalities on an affine subspace -/

namespace Polyhedron

variable {κ ι : Type*} {P F : Set (κ → ℝ)} {x y : κ → ℝ}

/-- If x lies in the relative interior of P and y in P, then the segment from y to x can be
prolonged beyond x inside P: some x + ε(x − y) with ε > 0 lies in P. -/
theorem exists_add_smul_sub_mem (hx : x ∈ intrinsicInterior ℝ P) (hy : y ∈ P) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ P := by
  obtain ⟨x', hx', rfl⟩ := mem_intrinsicInterior.mp hx
  have hmem (t : ℝ) : (x' : κ → ℝ) + t • ((x' : κ → ℝ) - y) ∈ affineSpan ℝ P := by
    have h := AffineMap.lineMap_mem (1 + t) (subset_affineSpan ℝ P hy) x'.2
    convert h using 1
    rw [AffineMap.lineMap_apply_module']
    module
  have hc : Continuous fun t : ℝ => (⟨_, hmem t⟩ : affineSpan ℝ P) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : (⟨_, hmem 0⟩ : affineSpan ℝ P) = x' := Subtype.ext (by simp)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (x' : κ → ℝ) + t • ((x' : κ → ℝ) - y) ∈ P := by
    refine hc.continuousAt.eventually_mem (?_ : Subtype.val ⁻¹' P ∈ 𝓝 _)
    rw [h0]
    exact mem_interior_iff_mem_nhds.mp hx'
  obtain ⟨ε, h₁, h₂⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨ε, h₂, h₁⟩

/-- Let the linear inequality g ≤ c hold on P and be strict at some point y of P. Then it is
strict at every point of the relative interior of P. -/
theorem lt_of_mem_intrinsicInterior {g : (κ → ℝ) →ₗ[ℝ] ℝ} {c : ℝ} (hP : ∀ z ∈ P, g z ≤ c)
    (hy : y ∈ P) (hyc : g y < c) (hx : x ∈ intrinsicInterior ℝ P) : g x < c := by
  obtain ⟨ε, hε, h⟩ := exists_add_smul_sub_mem hx hy
  have h' := hP _ h
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h'
  nlinarith

/-- The polyhedron of the points x of the affine subspace A with f_i(x) ≤ b_i for every i. -/
def solutionSet (A : AffineSubspace ℝ (κ → ℝ)) (f : ι → (κ → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ) :
    Set (κ → ℝ) :=
  {x | x ∈ A ∧ ∀ i, f i x ≤ b i}

variable {A : AffineSubspace ℝ (κ → ℝ)} {f : ι → (κ → ℝ) →ₗ[ℝ] ℝ} {b : ι → ℝ}

/-- Finitely many strict linear inequalities that hold at x still hold at x + εv for some
ε > 0. -/
theorem exists_pos_forall_lt [Finite ι] (hx : ∀ i, f i x < b i) (v : κ → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, f i (x + ε • v) < b i := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, f i (x + t • v) < b i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun t : ℝ => f i (x + t • v) := by
      simp only [map_add, map_smul, smul_eq_mul]
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hx i)
  obtain ⟨ε, h₁, h₂⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact ⟨ε, h₂, h₁⟩

/-- If some point of A satisfies all the finitely many inequalities strictly, then the affine
span of the polyhedron is A. -/
theorem affineSpan_solutionSet [Finite ι] (hx : x ∈ A) (hlt : ∀ i, f i x < b i) :
    affineSpan ℝ (solutionSet A f b) = A := by
  refine le_antisymm (affineSpan_le.mpr fun y hy => hy.1) fun y hy => ?_
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_lt hlt (y - x)
  have hp : x + ε • (y - x) ∈ solutionSet A f b := by
    refine ⟨?_, fun i => (h i).le⟩
    have := AffineMap.lineMap_mem ε hx hy
    rwa [AffineMap.lineMap_apply_module', add_comm] at this
  have hx' : x ∈ solutionSet A f b := ⟨hx, fun i => (hlt i).le⟩
  have := AffineMap.lineMap_mem ε⁻¹ (subset_affineSpan ℝ _ hx') (subset_affineSpan ℝ _ hp)
  rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε.ne',
    one_smul, sub_add_cancel] at this
  exact this

/-- If some point of A satisfies all the finitely many inequalities strictly, then the relative
interior of the polyhedron is the set of points of A at which every inequality is strict. -/
theorem intrinsicInterior_solutionSet [Finite κ] [Finite ι] (hx : x ∈ A)
    (hlt : ∀ i, f i x < b i) :
    intrinsicInterior ℝ (solutionSet A f b) = {y | y ∈ A ∧ ∀ i, f i y < b i} := by
  have hx' : x ∈ solutionSet A f b := ⟨hx, fun i => (hlt i).le⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact ⟨(intrinsicInterior_subset hy).1, fun i =>
      lt_of_mem_intrinsicInterior (fun z hz => hz.2 i) hx' (hlt i) hy⟩
  · rintro y ⟨hyA, hy⟩
    have hyP : y ∈ solutionSet A f b := ⟨hyA, fun i => (hy i).le⟩
    refine mem_intrinsicInterior.mpr ⟨⟨y, subset_affineSpan ℝ _ hyP⟩, ?_, rfl⟩
    have hopen : IsOpen {z : κ → ℝ | ∀ i, f i z < b i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (f i).continuous_of_finiteDimensional continuous_const
    refine mem_interior.mpr ⟨_, ?_, hopen.preimage continuous_subtype_val, hy⟩
    intro z hz
    refine ⟨?_, fun i => (hz i).le⟩
    exact (affineSpan_solutionSet hx hlt).le z.2

/-! ### Facets -/

/-- A subset F of ℝ^κ is a **facet** of P if it is a nonempty exposed face of P (the set of
maximizers over P of a linear functional, `IsExposed`) whose dimension is one less than that of
P. The dimension is that of the affine span (`EnumerativeCombinatorics.polytopeDim`). -/
def IsFacet (P F : Set (κ → ℝ)) : Prop :=
  IsExposed ℝ P F ∧ F.Nonempty ∧ polytopeDim F + 1 = polytopeDim P

/-- The face of the polyhedron on which the i-th inequality is an equality. -/
def tightFace (A : AffineSubspace ℝ (κ → ℝ)) (f : ι → (κ → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ) (i : ι) :
    Set (κ → ℝ) :=
  {x ∈ solutionSet A f b | f i x = b i}

/-- The affine subspace of the points of A with f_i(x) = b_i. -/
def tightSubspace (A : AffineSubspace ℝ (κ → ℝ)) (f : ι → (κ → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (i : ι) : AffineSubspace ℝ (κ → ℝ) :=
  A ⊓ (AffineSubspace.mk' (b i) (⊥ : Submodule ℝ ℝ)).comap (f i).toAffineMap

/-- A point x lies in `MacdonaldFlow.Polyhedron.tightSubspace A f b i` if and only if x ∈ A and
f_i(x) = b_i. -/
theorem mem_tightSubspace {i : ι} : x ∈ tightSubspace A f b i ↔ x ∈ A ∧ f i x = b i := by
  simp [tightSubspace, AffineSubspace.mem_inf_iff, AffineSubspace.mem_comap, sub_eq_zero]

/-- Suppose some point x of A satisfies f_i(x) = b_i and every other inequality strictly. Then
the affine span of the face of the i-th inequality is the set of points of A with f_i = b_i. -/
theorem affineSpan_tightFace [Finite ι] {i : ι} (hx : x ∈ A) (hi : f i x = b i)
    (hlt : ∀ j, j ≠ i → f j x < b j) :
    affineSpan ℝ (tightFace A f b i) = tightSubspace A f b i := by
  have h : tightFace A f b i =
      solutionSet (tightSubspace A f b i) (fun j : {j // j ≠ i} => f j) (fun j => b j) := by
    ext y
    simp only [tightFace, solutionSet, Set.mem_ofPred_eq, mem_tightSubspace, Subtype.forall]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact ⟨⟨h₁, h₃⟩, fun j _ => h₂ j⟩
    · rintro ⟨⟨h₁, h₃⟩, h₂⟩
      refine ⟨⟨h₁, fun j => ?_⟩, h₃⟩
      by_cases hj : j = i
      · rw [hj, h₃]
      · exact h₂ j hj
  rw [h]
  exact affineSpan_solutionSet (mem_tightSubspace.mpr ⟨hx, hi⟩) fun j => hlt j j.2

/-- Suppose x₀ ∈ A satisfies every inequality strictly, and x ∈ A satisfies f_i(x) = b_i and
every other inequality strictly. Then the face of the i-th inequality has dimension one less than
the polyhedron. -/
theorem polytopeDim_tightFace [Finite κ] [Finite ι] {x₀ : κ → ℝ} (hx₀ : x₀ ∈ A)
    (hlt₀ : ∀ i, f i x₀ < b i) {i : ι} (hx : x ∈ A) (hi : f i x = b i)
    (hlt : ∀ j, j ≠ i → f j x < b j) :
    polytopeDim (tightFace A f b i) + 1 = polytopeDim (solutionSet A f b) := by
  rw [polytopeDim, polytopeDim, affineSpan_tightFace hx hi hlt, affineSpan_solutionSet hx₀ hlt₀]
  have hdir : (tightSubspace A f b i).direction = A.direction ⊓ LinearMap.ker (f i) := by
    ext v
    have hxm : x ∈ tightSubspace A f b i := mem_tightSubspace.mpr ⟨hx, hi⟩
    rw [← AffineSubspace.vadd_mem_iff_mem_direction v hxm, mem_tightSubspace, Submodule.mem_inf,
      ← AffineSubspace.vadd_mem_iff_mem_direction v hx, LinearMap.mem_ker, vadd_eq_add, map_add, hi,
      add_eq_right]
  have hne : (f i).domRestrict A.direction ≠ 0 := by
    intro h0
    have h := LinearMap.congr_fun h0 ⟨x - x₀, AffineSubspace.vsub_mem_direction hx hx₀⟩
    simp only [LinearMap.domRestrict_apply, map_sub, LinearMap.zero_apply] at h
    linarith [hlt₀ i]
  rw [hdir, ← Module.Dual.finrank_ker_add_one_of_ne_zero hne, LinearMap.ker_domRestrict,
    ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

/-- If the i-th inequality is an equality at some point of the polyhedron, then its face is an
exposed face, namely the set of maximizers of f_i. -/
theorem isExposed_tightFace [Finite κ] {i : ι} (hx : x ∈ solutionSet A f b) (hi : f i x = b i) :
    IsExposed ℝ (solutionSet A f b) (tightFace A f b i) := by
  refine fun _ => ⟨LinearMap.toContinuousLinearMap (f i), ?_⟩
  ext y
  simp only [tightFace, Set.mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap']
  refine and_congr_right fun hy => ⟨fun h z hz => h ▸ hz.2 i, fun h => ?_⟩
  exact le_antisymm (hy.2 i) (hi ▸ h x hx)

/-- Suppose some point of A satisfies every inequality strictly. Then every nonempty exposed face
of the polyhedron other than the polyhedron itself is contained in the face of some
inequality. -/
theorem exists_subset_tightFace [Finite κ] [Finite ι] (hF : IsExposed ℝ (solutionSet A f b) F)
    (hne : F.Nonempty) (hproper : F ≠ solutionSet A f b) : ∃ i, F ⊆ tightFace A f b i := by
  classical
  cases nonempty_fintype ι
  by_contra! hno
  -- Otherwise F, being convex, has a point z at which every inequality is strict.
  have hconv : Convex ℝ (solutionSet A f b) := by
    refine A.convex.inter (?_ : Convex ℝ {x | ∀ i, f i x ≤ b i})
    rw [Set.ofPred_forall]
    exact convex_iInter fun i => convex_halfSpace_le (f i).isLinear (b i)
  have hstrict : ∀ S : Finset ι, ∃ z ∈ F, ∀ i ∈ S, f i z < b i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
    | insert i S _ ih =>
      obtain ⟨z, hz, hzS⟩ := ih
      obtain ⟨w, hw, hwi⟩ := Set.not_subset.mp (hno i)
      have hwi' : f i w < b i :=
        lt_of_le_of_ne ((hF.subset hw).2 i) fun h => hwi ⟨hF.subset hw, h⟩
      refine ⟨(1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w,
        hF.convex hconv hz hw (by norm_num) (by norm_num) (by norm_num), fun j hj => ?_⟩
      have h₁ := (hF.subset hz).2 j
      have h₂ := (hF.subset hw).2 j
      simp only [map_add, map_smul, smul_eq_mul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith
      · linarith [hzS j hj]
  obtain ⟨z, hz, hzlt⟩ := hstrict Finset.univ
  -- A functional that is maximal at z is constant on the polyhedron.
  obtain ⟨l, rfl⟩ := hF hne
  apply hproper
  refine Set.Subset.antisymm (fun y hy => hy.1) fun y hy => ⟨hy, fun w hw => ?_⟩
  have hzint : z ∈ intrinsicInterior ℝ (solutionSet A f b) := by
    rw [intrinsicInterior_solutionSet hz.1.1 fun i => hzlt i (Finset.mem_univ i)]
    exact ⟨hz.1.1, fun i => hzlt i (Finset.mem_univ i)⟩
  obtain ⟨ε, hε, h⟩ := exists_add_smul_sub_mem hzint hy
  have h' := hz.2 _ h
  rw [map_add, map_smul, map_sub, smul_eq_mul] at h'
  have : l z ≤ l y := by nlinarith
  exact (hz.2 w hw).trans this

/-- **Facets of an irredundant system.** Let P be the set of points of A that satisfy finitely
many linear inequalities f_i(x) ≤ b_i. Suppose some point of A satisfies all of them strictly and
that for every i some point of A satisfies f_i(x) = b_i and every other inequality strictly. Then
the facets of P are exactly the faces {x ∈ P : f_i(x) = b_i}. -/
theorem isFacet_solutionSet_iff [Finite κ] [Finite ι] {x₀ : κ → ℝ} (hx₀ : x₀ ∈ A)
    (hlt₀ : ∀ i, f i x₀ < b i)
    (hwit : ∀ i, ∃ x ∈ A, f i x = b i ∧ ∀ j, j ≠ i → f j x < b j) :
    IsFacet (solutionSet A f b) F ↔ ∃ i, F = tightFace A f b i := by
  have hmem {i : ι} {x : κ → ℝ} (hx : x ∈ A) (hi : f i x = b i) (hlt : ∀ j, j ≠ i → f j x < b j) :
      x ∈ solutionSet A f b := by
    refine ⟨hx, fun j => ?_⟩
    by_cases hj : j = i
    · rw [hj, hi]
    · exact (hlt j hj).le
  constructor
  · rintro ⟨hF, hne, hdim⟩
    obtain ⟨i, hi⟩ := exists_subset_tightFace hF hne fun h => by rw [h] at hdim; omega
    refine ⟨i, Set.Subset.antisymm hi fun y hy => ?_⟩
    obtain ⟨x, hx, hxi, hlt⟩ := hwit i
    have hd := polytopeDim_tightFace hx₀ hlt₀ hx hxi hlt
    -- F and the face of i have the same dimension, so they have the same affine span.
    have hspan : affineSpan ℝ F = affineSpan ℝ (tightFace A f b i) := by
      apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
        ((affineSpan_nonempty ℝ).mpr hne) (affineSpan_mono ℝ hi)
      apply Submodule.eq_of_le_of_finrank_eq
        (AffineSubspace.direction_le (affineSpan_mono ℝ hi))
      change polytopeDim F = polytopeDim (tightFace A f b i)
      omega
    -- The functional that exposes F is constant on the affine span of F.
    obtain ⟨p, hp⟩ := hne
    obtain ⟨l, hl⟩ := hF ⟨p, hp⟩
    have hyF : y ∈ affineSpan ℝ F := hspan ▸ subset_affineSpan ℝ _ hy
    have hle : affineSpan ℝ F ≤
        (AffineSubspace.mk' (l p) (⊥ : Submodule ℝ ℝ)).comap (l : (κ → ℝ) →ₗ[ℝ] ℝ).toAffineMap := by
      rw [affineSpan_le]
      intro q hq
      have hq' := hl ▸ hq
      have hp' := hl ▸ hp
      have : l q = l p := le_antisymm (hp'.2 q hq'.1) (hq'.2 p hp'.1)
      simp [this]
    have hly : l y = l p := by
      have := hle hyF
      simpa [AffineSubspace.mem_comap, sub_eq_zero] using this
    rw [hl] at hp ⊢
    exact ⟨hy.1, fun w hw => hly ▸ hp.2 w hw⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨x, hx, hxi, hlt⟩ := hwit i
    have hxP := hmem hx hxi hlt
    exact ⟨isExposed_tightFace hxP hxi, ⟨x, hxP, hxi⟩,
      polytopeDim_tightFace hx₀ hlt₀ hx hxi hlt⟩

/-- Under the hypotheses of `MacdonaldFlow.Polyhedron.isFacet_solutionSet_iff` and for a nonempty
index set, the facets of P are also the maximal elements among the exposed faces of P other than
P itself, ordered by inclusion. -/
theorem isFacet_solutionSet_iff_maximal [Finite κ] [Finite ι] [Nonempty ι] {x₀ : κ → ℝ}
    (hx₀ : x₀ ∈ A) (hlt₀ : ∀ i, f i x₀ < b i)
    (hwit : ∀ i, ∃ x ∈ A, f i x = b i ∧ ∀ j, j ≠ i → f j x < b j) :
    IsFacet (solutionSet A f b) F ↔
      Maximal (fun G => IsExposed ℝ (solutionSet A f b) G ∧ G ≠ solutionSet A f b) F := by
  have hface (i : ι) : IsExposed ℝ (solutionSet A f b) (tightFace A f b i) ∧
      tightFace A f b i ≠ solutionSet A f b := by
    refine ⟨((isFacet_solutionSet_iff hx₀ hlt₀ hwit).mpr ⟨i, rfl⟩).1, fun h => ?_⟩
    have : x₀ ∈ tightFace A f b i := h ▸ ⟨hx₀, fun j => (hlt₀ j).le⟩
    exact (hlt₀ i).ne this.2
  have hsub {G : Set (κ → ℝ)} (hG : IsExposed ℝ (solutionSet A f b) G)
      (hG' : G ≠ solutionSet A f b) : ∃ i, G ⊆ tightFace A f b i := by
    rcases G.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Classical.arbitrary ι, Set.empty_subset _⟩
    · exact exists_subset_tightFace hG hne hG'
  rw [isFacet_solutionSet_iff hx₀ hlt₀ hwit]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨hface i, fun G hG hle => ?_⟩
    obtain ⟨j, hj⟩ := hsub hG.1 hG.2
    obtain ⟨x, hx, hxi, hlt⟩ := hwit i
    have hxP : x ∈ solutionSet A f b := ⟨hx, fun k => by
      by_cases hk : k = i
      · rw [hk, hxi]
      · exact (hlt k hk).le⟩
    have hij : j = i := by
      by_contra hne
      exact (hlt j hne).ne (hj (hle ⟨hxP, hxi⟩)).2
    exact hij ▸ hj
  · intro hF
    obtain ⟨i, hi⟩ := hsub hF.prop.1 hF.prop.2
    exact ⟨i, Set.Subset.antisymm hi (hF.le_of_ge (hface i) hi)⟩

end Polyhedron

/-! ### The flow polytope as a system of inequalities -/

variable {n R s : ℕ}

/-- The linear subspace of the conserved forward vectors, those whose inflow equals their outflow
at every intermediate vertex. -/
def conservedSubmodule (n R s : ℕ) : Submodule ℝ (Forward n R s → ℝ) where
  carrier := {x | Conserved x}
  add_mem' := Conserved.add
  zero_mem' := conserved_of_eq_zero (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl
  smul_mem' c _ hx := hx.smul c

/-- A forward vector lies in `MacdonaldFlow.conservedSubmodule` exactly when it is conserved. -/
@[simp] theorem mem_conservedSubmodule {x : Forward n R s → ℝ} :
    x ∈ conservedSubmodule n R s ↔ Conserved x := Iff.rfl

/-- The left side of an inequality of 𝓛 (`MacdonaldFlow.FacetIneq.lhs`) as a linear map. -/
def FacetIneq.linear (ι : FacetIneq n R s) : (Forward n R s → ℝ) →ₗ[ℝ] ℝ where
  toFun := ι.lhs
  map_add' x y := by simpa using ι.lhs_add_smul x y 1
  map_smul' c x := by
    have h₀ : ι.lhs 0 = 0 := by simpa using ι.lhs_add_smul 0 0 1
    simpa [h₀] using ι.lhs_add_smul 0 x c

/-- The linear map of an inequality of 𝓛 takes the value lhs(x) at x. -/
@[simp] theorem FacetIneq.linear_apply (ι : FacetIneq n R s) (x : Forward n R s → ℝ) :
    ι.linear x = ι.lhs x := rfl

/-- The cut value ∑_{i ∈ A} r_i(x) − ∑_{j ∈ B} c_j(x) as a linear map of x. -/
def cutLinear (A B : Finset (Fin n)) : (Forward n R s → ℝ) →ₗ[ℝ] ℝ where
  toFun x := cutValue x A B
  map_add' x y := by
    simp only [cutValue, sinkMargin_add, sourceMargin_add, sum_add_distrib]
    ring
  map_smul' c x := by
    simp only [cutValue, sinkMargin_smul, sourceMargin_smul, ← mul_sum, RingHom.id_apply,
      smul_eq_mul]
    ring

/-- The linear map of a pair (A, B) takes the cut value of x at x. -/
@[simp] theorem cutLinear_apply (A B : Finset (Fin n)) (x : Forward n R s → ℝ) :
    cutLinear A B x = cutValue x A B := rfl

/-- For real c > 0, the dilate c·𝒫_{n,R,s} is the set of conserved vectors x with
lhs_ι(x) ≤ c·rhs_ι for every inequality ι of 𝓛. -/
theorem smul_polytope_eq_solutionSet {c : ℝ} (hc : 0 < c) :
    c • polytope n R s = Polyhedron.solutionSet (conservedSubmodule n R s).toAffineSubspace
      FacetIneq.linear fun ι => c * ι.rhs := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_polytope_iff_facetIneq]
  refine and_congr ⟨fun h => ?_, fun h => Conserved.smul h _⟩ (forall_congr' fun ι => ?_)
  · have := h.smul c
    rwa [smul_inv_smul₀ hc.ne'] at this
  · rw [← ι.linear_apply, map_smul, smul_eq_mul, inv_mul_le_iff₀ hc]

/-- 𝒫_{n,R,s} is the set of conserved vectors that satisfy every inequality of 𝓛
(`MacdonaldFlow.mem_polytope_iff_facetIneq`, restated with linear maps). -/
theorem polytope_eq_solutionSet :
    polytope n R s = Polyhedron.solutionSet (conservedSubmodule n R s).toAffineSubspace
      FacetIneq.linear FacetIneq.rhs :=
  Set.ext mem_polytope_iff_facetIneq

/-- For n, R, s ≥ 1 and real c > 0, some conserved vector satisfies lhs_ι(x) < c·rhs_ι for every
inequality ι of 𝓛. It is c times the point of `MacdonaldFlow.exists_mem_polytope_forall_lt`. -/
theorem exists_conserved_forall_lt (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) {c : ℝ} (hc : 0 < c) :
    ∃ x : Forward n R s → ℝ, Conserved x ∧ ∀ ι : FacetIneq n R s, ι.linear x < c * ι.rhs := by
  obtain ⟨x, hx, hlt⟩ := exists_mem_polytope_forall_lt hn hR hs
  refine ⟨c • x, ((mem_polytope_iff_facetIneq x).mp hx).1.smul c, fun ι => ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_lt_mul_of_pos_left (hlt ι) hc

/-! ### Relative interior -/

/-- For n, R, s ≥ 1 the affine span of 𝒫_{n,R,s} is the space of all conserved vectors. -/
theorem affineSpan_polytope (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    affineSpan ℝ (polytope n R s) = (conservedSubmodule n R s).toAffineSubspace := by
  obtain ⟨x, hx, hlt⟩ := exists_mem_polytope_forall_lt hn hR hs
  rw [polytope_eq_solutionSet]
  exact Polyhedron.affineSpan_solutionSet ((mem_polytope_iff_facetIneq x).mp hx).1 hlt

/-- **Relative interior of the dilates.** Let n, R, s ≥ 1 and let c > 0 be real. The relative
interior of c·𝒫_{n,R,s} is the set of conserved vectors x with lhs_ι(x) < c·rhs_ι for every
inequality ι of 𝓛. -/
theorem intrinsicInterior_smul_polytope (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) {c : ℝ}
    (hc : 0 < c) :
    intrinsicInterior ℝ (c • polytope n R s) =
      {x | Conserved x ∧ ∀ ι : FacetIneq n R s, ι.lhs x < c * ι.rhs} := by
  obtain ⟨x, hx, hlt⟩ := exists_conserved_forall_lt hn hR hs hc
  rw [smul_polytope_eq_solutionSet hc]
  exact Polyhedron.intrinsicInterior_solutionSet hx hlt

/-- **Relative interior of the flow polytope.** For n, R, s ≥ 1, the relative interior of
𝒫_{n,R,s} is the set of conserved vectors at which every inequality of 𝓛 is strict. -/
theorem intrinsicInterior_polytope (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    intrinsicInterior ℝ (polytope n R s) =
      {x | Conserved x ∧ ∀ ι : FacetIneq n R s, ι.lhs x < ι.rhs} := by
  simpa using intrinsicInterior_smul_polytope hn hR hs one_pos

/-! ### The codegree -/

/-- A real forward vector in the dilate k·𝒫_{n,R,s}, k ≥ 1, satisfies every cut inequality with
capacity k·s. -/
theorem cutValue_le_of_mem_smul {k : ℕ} (hk : 1 ≤ k) {x : Forward n R s → ℝ}
    (hx : x ∈ (k : ℝ) • polytope n R s) (A B : Finset (Fin n)) :
    cutValue x A B ≤ (k : ℝ) * s * #A * (n - #B) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hk'.ne', mem_polytope_iff_cuts] at hx
  have h := hx.2 A B
  rw [Fintype.card_fin] at h
  change cutLinear A B ((k : ℝ)⁻¹ • x) ≤ _ at h
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hk'] at h
  calc cutValue x A B ≤ k * (s * #A * (n - #B)) := h
    _ = _ := by ring

/-- An integer point z that satisfies the strict inequalities of
`MacdonaldFlow.IsStrictInteriorPoint` for k·𝒫_{n,R,s}, with n ≥ 1, satisfies
lhs_ι(z) < k·rhs_ι for every inequality ι of 𝓛. -/
theorem IsStrictInteriorPoint.lhs_lt (hn : 1 ≤ n) {k : ℕ} {z : Forward n R s → ℤ}
    (hz : IsStrictInteriorPoint k z) (ι : FacetIneq n R s) : ι.lhs (intVec z) < k * ι.rhs := by
  obtain ⟨h₁, h₂, -, h₃⟩ := hz
  rcases ι with e | ⟨j, i, a⟩ | ⟨⟨A, B⟩, hAB⟩
  · have : (1 : ℝ) ≤ z e := by exact_mod_cast h₁ e
    simp only [FacetIneq.lhs, FacetIneq.rhs, intVec]
    linarith
  · have : (z (direct j i a) : ℝ) ≤ k - 1 := by exact_mod_cast h₂ j i a
    simp only [FacetIneq.lhs, FacetIneq.rhs, intVec]
    linarith
  · have hnt := hAB.nontrivial (by omega : n ≠ 0)
    have := h₃ A B hnt.1 hnt.2
    simp only [FacetIneq.lhs, FacetIneq.rhs]
    linarith

/-- **Strict interior points and the relative interior.** Let n, R, s ≥ 1 and k ≥ 1. An integer
forward vector is a strict interior point of k·𝒫_{n,R,s}
(`MacdonaldFlow.IsStrictInteriorPoint`) if and only if it lies in the relative interior of
k·𝒫_{n,R,s}. -/
theorem isStrictInteriorPoint_iff_mem_intrinsicInterior (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) (z : Forward n R s → ℤ) :
    IsStrictInteriorPoint k z ↔ intVec z ∈ intrinsicInterior ℝ ((k : ℝ) • polytope n R s) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · intro hz
    rw [intrinsicInterior_smul_polytope hn hR hs hk']
    exact ⟨hz.2.2.1, hz.lhs_lt hn⟩
  · intro hz
    have hz' := hz
    rw [intrinsicInterior_smul_polytope hn hR hs hk'] at hz'
    obtain ⟨hc, hlt⟩ := hz'
    refine ⟨fun e => ?_, fun j i a => ?_, hc, fun A B h₀ h₁ => ?_⟩
    · have h := hlt (.inl e)
      simp only [FacetIneq.lhs, FacetIneq.rhs, intVec, mul_zero, neg_lt_zero] at h
      have : 0 < z e := by exact_mod_cast h
      omega
    · have h := hlt (.inr (.inl (j, i, a)))
      simp only [FacetIneq.lhs, FacetIneq.rhs, intVec, mul_one] at h
      have : z (direct j i a) < k := by exact_mod_cast h
      omega
    · -- A point y of k·𝒫 at which every cut other than the two trivial ones is strict.
      obtain ⟨w, hw⟩ := (isLeast_codegree (n := n) (R := R) (s := s) hn hR hs).1
      have hK : (0 : ℝ) < codegree n R s := by
        unfold codegree
        positivity
      have hy : ((k : ℝ) * (codegree n R s : ℝ)⁻¹) • intVec w ∈ (k : ℝ) • polytope n R s := by
        rw [mul_smul]
        refine Set.smul_mem_smul_set ?_
        rw [← Set.mem_smul_set_iff_inv_smul_mem₀ hK.ne', smul_polytope_eq_solutionSet hK]
        exact ⟨hw.2.2.1, fun ι => (hw.lhs_lt hn ι).le⟩
      have hylt : cutLinear A B (((k : ℝ) * (codegree n R s : ℝ)⁻¹) • intVec w) <
          (k : ℝ) * s * #A * (n - #B) := by
        have h := hw.2.2.2 A B h₀ h₁
        have hd : 0 < (k : ℝ) * (codegree n R s : ℝ)⁻¹ := by positivity
        rw [map_smul, smul_eq_mul, cutLinear_apply]
        calc (k : ℝ) * (codegree n R s : ℝ)⁻¹ * cutValue (intVec w) A B
            < (k : ℝ) * (codegree n R s : ℝ)⁻¹ * (codegree n R s * s * #A * (n - #B)) :=
              mul_lt_mul_of_pos_left (by linarith) hd
          _ = _ := by field_simp
      have h : cutValue (intVec z) A B < (k : ℝ) * s * #A * (n - #B) :=
        Polyhedron.lt_of_mem_intrinsicInterior (g := cutLinear A B)
          (fun x hx => cutValue_le_of_mem_smul hk hx A B) hy hylt hz
      have hint : (k : ℝ) * s * #A * (n - #B) = ((k * s * #A * ((n : ℤ) - #B) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hint] at h ⊢
      exact cutValue_intVec_le_sub_one h

/-- **Lattice points in the relative interior of k·𝒫_{n,R,s}.** Let n, R, s ≥ 1 and k ≥ 1. The
relative interior of k·𝒫_{n,R,s} contains an integer point if and only if k ≥ 2 and
m(n, R) + 1 ≤ (k − 1)·s·n, where m(n, R) = R + ⌈⌊R²/2⌋/n⌉ (`MacdonaldFlow.codegreeLoad`). -/
theorem latticePoints_intrinsicInterior_nonempty_iff (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s)
    {k : ℕ} (hk : 1 ≤ k) :
    (latticePoints (intrinsicInterior ℝ ((k : ℝ) • polytope n R s))).Nonempty ↔
      2 ≤ k ∧ codegreeLoad n R + 1 ≤ (k - 1) * s * n := by
  rw [← exists_isStrictInteriorPoint_iff hn hR hs k]
  exact exists_congr fun z =>
    (isStrictInteriorPoint_iff_mem_intrinsicInterior hn hR hs hk z).symm

/-- **The codegree of the flow polytope.** For n, R, s ≥ 1, the least k ≥ 1 such that the relative
interior of k·𝒫_{n,R,s} contains an integer point is 1 + ⌈(m(n, R) + 1)/(s·n)⌉
(`MacdonaldFlow.codegree`), with m(n, R) = R + ⌈⌊R²/2⌋/n⌉. The condition k ≥ 1 is needed: 0·𝒫 is
{0}, and its relative interior is {0}. -/
theorem isLeast_codegree_intrinsicInterior (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    IsLeast {k : ℕ | 1 ≤ k ∧
      (latticePoints (intrinsicInterior ℝ ((k : ℝ) • polytope n R s))).Nonempty}
      (codegree n R s) := by
  have h := isLeast_codegree (n := n) (R := R) (s := s) hn hR hs
  have h₁ : 1 ≤ codegree n R s := Nat.le_add_right _ _
  constructor
  · obtain ⟨z, hz⟩ := h.1
    exact ⟨h₁, z, (isStrictInteriorPoint_iff_mem_intrinsicInterior hn hR hs h₁ z).mp hz⟩
  · rintro k ⟨hk, z, hz⟩
    exact h.2 ⟨z, (isStrictInteriorPoint_iff_mem_intrinsicInterior hn hR hs hk z).mpr hz⟩

/-! ### Dimension -/

/-- For n ≥ 1 the conservation conditions at the R intermediate vertices are linearly independent:
the space of conserved vectors has dimension N − R, where N = 2nR + R(R − 1) + n²s is the number
of forward edges. -/
theorem finrank_conservedSubmodule (hn : 1 ≤ n) :
    Module.finrank ℝ (conservedSubmodule n R s) + R =
      2 * n * R + R * (R - 1) + n ^ 2 * s := by
  let T : (Forward n R s → ℝ) →ₗ[ℝ] Fin R → ℝ :=
    { toFun := fun x t => outflow x (.inr (.inl t)) - inflow x (.inr (.inl t))
      map_add' := fun x y => by
        funext t
        simp only [outflow_add, inflow_add, Pi.add_apply]
        ring
      map_smul' := fun c x => by
        funext t
        simp only [outflow_smul, inflow_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hker : LinearMap.ker T = conservedSubmodule n R s := by
    ext x
    simp only [LinearMap.mem_ker, mem_conservedSubmodule, Conserved, funext_iff]
    exact forall_congr' fun t => sub_eq_zero
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hsurj : Function.Surjective T := fun g => by
    refine ⟨Sum.elim 0 (Sum.elim (fun p => g p.1 / n) 0), funext fun t => ?_⟩
    change outflow _ _ - inflow _ _ = _
    rw [outflow_mid, inflow_mid]
    simp
    field_simp
  have h := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rw [add_comm, h]
  simp only [Forward, Fintype.card_sum]
  rw [card_internal]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Dimension of the flow polytope.** For n, R, s ≥ 1,
dim 𝒫_{n,R,s} = 2nR + R(R − 1) + n²s − R, the number of forward edges minus the number of
intermediate vertices. The statement adds R to both sides. The dimension is that of the affine
span (`EnumerativeCombinatorics.polytopeDim`). -/
theorem polytopeDim_polytope (hn : 1 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    polytopeDim (polytope n R s) + R = 2 * n * R + R * (R - 1) + n ^ 2 * s := by
  rw [polytopeDim, affineSpan_polytope hn hR hs, Submodule.toAffineSubspace_direction,
    finrank_conservedSubmodule hn]

/-! ### Facets -/

/-- For n ≥ 2, R ≥ 1 and s ≥ 1, the witnesses of `MacdonaldFlow.exists_facet_witness` in the form
used for `MacdonaldFlow.Polyhedron.isFacet_solutionSet_iff`. -/
theorem exists_conserved_witness (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (ι : FacetIneq n R s) :
    ∃ x ∈ (conservedSubmodule n R s).toAffineSubspace,
      ι.linear x = ι.rhs ∧ ∀ κ, κ ≠ ι → κ.linear x < κ.rhs := by
  obtain ⟨x, hx, h⟩ := exists_facet_witness hn hR hs ι
  exact ⟨x, ((mem_polytope_iff_facetIneq x).mp hx).1, h⟩

/-- For n ≥ 2, R ≥ 1 and s ≥ 1, the face {x ∈ 𝒫_{n,R,s} : lhs_ι(x) = rhs_ι} of every inequality ι
of 𝓛 has dimension one less than 𝒫_{n,R,s}. -/
theorem polytopeDim_face (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) (ι : FacetIneq n R s) :
    polytopeDim {x ∈ polytope n R s | ι.lhs x = ι.rhs} + 1 = polytopeDim (polytope n R s) := by
  obtain ⟨x₀, hx₀, hlt₀⟩ := exists_mem_polytope_forall_lt (by omega : 1 ≤ n) hR hs
  obtain ⟨x, hx, hι, hlt⟩ := exists_conserved_witness hn hR hs ι
  rw [polytope_eq_solutionSet]
  exact Polyhedron.polytopeDim_tightFace ((mem_polytope_iff_facetIneq x₀).mp hx₀).1 hlt₀ hx hι hlt

/-- **The facets of the flow polytope.** Let n ≥ 2, R ≥ 1 and s ≥ 1. A set F is a facet of
𝒫_{n,R,s}, that is a nonempty exposed face of dimension dim 𝒫_{n,R,s} − 1
(`MacdonaldFlow.Polyhedron.IsFacet`), if and only if F = {x ∈ 𝒫_{n,R,s} : lhs_ι(x) = rhs_ι} for
some inequality ι of 𝓛. -/
theorem isFacet_polytope_iff (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s)
    {F : Set (Forward n R s → ℝ)} :
    Polyhedron.IsFacet (polytope n R s) F ↔
      ∃ ι : FacetIneq n R s, F = {x ∈ polytope n R s | ι.lhs x = ι.rhs} := by
  obtain ⟨x₀, hx₀, hlt₀⟩ := exists_mem_polytope_forall_lt (by omega : 1 ≤ n) hR hs
  rw [polytope_eq_solutionSet]
  exact Polyhedron.isFacet_solutionSet_iff ((mem_polytope_iff_facetIneq x₀).mp hx₀).1 hlt₀
    (exists_conserved_witness hn hR hs)

/-- For n ≥ 2, R ≥ 1 and s ≥ 1, the facets of 𝒫_{n,R,s} are the maximal elements, for inclusion,
among the exposed faces of 𝒫_{n,R,s} other than 𝒫_{n,R,s} itself. So the definition of a facet by
codimension one agrees with the definition by maximality. -/
theorem isFacet_polytope_iff_maximal (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s)
    {F : Set (Forward n R s → ℝ)} :
    Polyhedron.IsFacet (polytope n R s) F ↔
      Maximal (fun G => IsExposed ℝ (polytope n R s) G ∧ G ≠ polytope n R s) F := by
  obtain ⟨x₀, hx₀, hlt₀⟩ := exists_mem_polytope_forall_lt (by omega : 1 ≤ n) hR hs
  have : Nonempty (FacetIneq n R s) := ⟨.inl (.inl (⟨0, by omega⟩, ⟨0, by omega⟩))⟩
  rw [polytope_eq_solutionSet]
  exact Polyhedron.isFacet_solutionSet_iff_maximal ((mem_polytope_iff_facetIneq x₀).mp hx₀).1 hlt₀
    (exists_conserved_witness hn hR hs)

/-- **The number of facets of the flow polytope.** For n ≥ 2, R ≥ 1 and s ≥ 1, 𝒫_{n,R,s} has
exactly 2nR + R(R − 1) + 2n²s + (2ⁿ − 2)² + 2n facets. -/
theorem ncard_facets (hn : 2 ≤ n) (hR : 1 ≤ R) (hs : 1 ≤ s) :
    {F | Polyhedron.IsFacet (polytope n R s) F}.ncard =
      2 * n * R + R * (R - 1) + 2 * n ^ 2 * s + (2 ^ n - 2) ^ 2 + 2 * n := by
  rw [← ncard_faces hn hR hs]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, isFacet_polytope_iff hn hR hs, Set.mem_range, eq_comm]

end MacdonaldFlow
