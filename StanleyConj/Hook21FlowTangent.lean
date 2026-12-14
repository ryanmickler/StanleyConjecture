import StanleyConj.Hook21FlowGeometry

/-!
# The tangent cone at the origin and the unit slice

Notation is as in `Hook21FlowPolytope`: E is the lattice square, ∇ₙ the cone of balanced
nonnegative pairs and (P,m) the coordinates of a flow of 𝒫_{n,1,1} by its direct table and
its through margins. The unit slice of ∇ₙ is the set of (r,c) ∈ ∇ₙ with Σᵢ rᵢ = 1.

This module identifies the positive tangent cone of 𝒫_{n,1,1} at the origin, in the sense of
Mathlib's `posTangentConeAt`, with {(P,m) : P ≥ 0, m ∈ ∇ₙ}, using the description of rays in
`feasible_direction` (`positive_tangent`). It also computes two affine dimensions for n > 0:
n² + 2n − 1 for 𝒫_{n,1,1} (`region_affine_dimension`) and 2n − 2 for the unit slice of ∇ₙ
(`mickler2026_rootPolytope_dimension`).

**Source.** Mickler, *Macdonald Littlewood–Richardson coefficients via congruences*,
unpublished manuscript `hidden_structure_2/wall_factorization.tex`, version of 5 September 2026
(Git blob `01e14a87271fab179fea2e302f5acce9b64ee76a`, commit `340f07f6`), `eq:cone` and the
sentence after it. The manuscript identifies the slice Σᵢ rᵢ = t of ∇ₙ with t times the root
polytope Q_{K_{n,n}} of Kálmán and Postnikov, *Root polytopes, Tutte polynomials, and a
duality theorem for bipartite graphs*, Proc. Lond. Math. Soc. 114 (2017), Example 3.2 in the
numbering of arXiv:1602.04449v1. The manuscript does not state the dimension of the slice. It
follows from §3 of Kálmán and Postnikov: a set of vertices of Q_G is affinely independent
exactly when its edges form a forest (they cite Postnikov 2009, Lemma 12.5), so the maximal
simplices correspond to the spanning trees, which for K_{n,n} have 2n − 1 edges. The proofs
here are ours and compute the dimensions directly.
-/

noncomputable section
open Finset Module Filter
open scoped NNReal Topology

namespace MacdonaldFlow.Hook
variable {n : ℕ}

/-- Scaling the direct table and the through margins by a real number a scales the forward
flow by a. -/
theorem assemble_smul (a : ℝ) (P : Box n → ℝ) (m : Pair n ℝ) :
    assemble (a • P) (a • m) = a • assemble P m := by
  funext e
  rcases e with ⟨j,k⟩ | ⟨k,i⟩ | e | ⟨j,i,k⟩
  · rfl
  · rfl
  · exact isEmptyElim e
  · rfl

/-- The positive tangent cone of 𝒫_{n,1,1} at the origin (Mathlib's `posTangentConeAt`) is
{(P,m) : P ≥ 0, m ∈ ∇ₙ}. This set is closed and contains every point of 𝒫_{n,1,1}, which
gives one inclusion. Conversely, by `feasible_direction` some t · (P,m) with t > 0 lies in
𝒫_{n,1,1}, and by convexity so does a · (P,m) for every a with 0 ≤ a ≤ t. -/
theorem positive_tangent (n : ℕ) :
    posTangentConeAt (region n) 0 =
      {p | 0 ≤ p.1 ∧ InCone p.2} := by
  apply Set.Subset.antisymm
  · have hc : IsClosed {p : (Box n → ℝ) × Pair n ℝ | 0 ≤ p.1 ∧ InCone p.2} := by
      change IsClosed ({p | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2.1} ∩
        ({p | 0 ≤ p.2.2} ∩ {p | ∑ i, p.2.1 i = ∑ j, p.2.2 j})) :
        Set ((Box n → ℝ) × Pair n ℝ))
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd.fst).inter
          ((isClosed_le continuous_const continuous_snd.snd).inter
            (isClosed_eq (by fun_prop) (by fun_prop))))
    rw [posTangentConeAt,tangentConeAt_eq_biInter_closure]
    refine Set.Subset.trans (Set.iInter₂_subset Set.univ Filter.univ_mem) (closure_minimal ?_ hc)
    rintro _ ⟨t,_,⟨P,m⟩,⟨_,hp⟩,rfl⟩
    change 0 + (P,m) ∈ region n at hp
    rw [zero_add] at hp
    obtain ⟨⟨hl,_⟩,⟨hr,hs,he⟩,_⟩ := (mem_polytope_assemble P m).mp hp
    refine ⟨fun e => mul_nonneg t.property (hl e),fun i => mul_nonneg t.property (hr i),
      fun i => mul_nonneg t.property (hs i),?_⟩
    change ∑ i, (t : ℝ) * m.1 i = ∑ j, (t : ℝ) * m.2 j
    rw [← mul_sum,← mul_sum,he]
  · rintro ⟨P,m⟩ h
    obtain ⟨t,ht,htp⟩ := (feasible_direction P m).mpr h
    have hc : Convex ℝ (polytope n 1 1) := by
      obtain ⟨s,hs⟩ := isIntegralPolytope n 1 1
      rw [hs]
      exact convex_convexHull ℝ _
    change assemble (t • P) (t • m) ∈ polytope n 1 1 at htp
    rw [assemble_smul] at htp
    refine mem_tangentConeAt_of_add_smul_mem (tendsto_id'.mpr <| nhdsGT_le_nhdsNE 0) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < ⟨t,ht.le⟩ from ht)] with a ha
    rw [zero_add]
    change assemble ((a : ℝ) • P) ((a : ℝ) • m) ∈ polytope n 1 1
    rw [assemble_smul]
    have hm : (a : ℝ) / t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg a.property ht.le,(div_le_one ht).mpr (show (a : ℝ) ≤ t from ha.2.le)⟩
    have hh := hc.smul_mem_of_zero_mem (zero_mem n 1 1) htp hm
    rwa [smul_smul,div_mul_cancel₀ _ ht.ne'] at hh

/-- For n > 0 the affine span of 𝒫_{n,1,1} has dimension n² + 2n − 1. Since 𝒫_{n,1,1}
contains the origin, the direction space of its affine span is its linear span
(`region_dimension`). -/
theorem region_affine_dimension (hn : 0 < n) :
    finrank ℝ (vectorSpan ℝ (region n)) = n^2 + (2*n-1) := by
  have hz : (0 : (Box n → ℝ) × Pair n ℝ) ∈ region n := by
    exact (zero_mask 0).mpr ⟨0,⟨le_rfl,fun _ => zero_le_one⟩,boundary_zero⟩
  have h : vectorSpan ℝ (region n) = Submodule.span ℝ (region n) := by
    rw [vectorSpan_def]
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
    · refine Submodule.span_mono ?_
      intro x hx
      exact ⟨x,hx,0,hz,sub_zero _⟩
  rw [h,region_dimension hn]

/-- The linear map (r,c) ↦ (Σᵢ rᵢ, Σⱼ cⱼ) of the two totals. The unit slice of ∇ₙ is
contained in the fibre over (1,1). -/
def marginTotals (n : ℕ) : Pair n ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun m := (∑ i, m.1 i, ∑ i, m.2 i)
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

/-- For n > 0 the direction space of the unit slice of ∇ₙ is the set of pairs (r,c) with
Σᵢ rᵢ = 0 and Σⱼ cⱼ = 0. Such a pair m is a nonzero multiple of a difference of two points of
the slice: add a constant pair v large enough that m + v ≥ 0, and rescale m + v and v to
total one. -/
theorem root_direction (hn : 0 < n) :
    vectorSpan ℝ (rootPolytope n) = LinearMap.ker (marginTotals n) := by
  apply le_antisymm
  · rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have ht (u : Pair n ℝ) (hu : u ∈ rootPolytope n) : marginTotals n u = (1,1) :=
      Prod.ext hu.2 (hu.1.2.2.symm.trans hu.2)
    change marginTotals n (x - y) = 0
    rw [map_sub,ht x hx,ht y hy,sub_self]
  intro m hm
  have hz : marginTotals n m = 0 := LinearMap.mem_ker.mp hm
  let c := (1 : ℝ) + ∑ i, (|m.1 i| + |m.2 i|)
  have hl (i : Fin n) : 0 ≤ |m.1 i| + |m.2 i| := by positivity
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hl i)
  have hb (i) : |m.1 i| + |m.2 i| ≤ c :=
    (single_le_sum (fun j _ => hl j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  let v : Pair n ℝ := (fun _ => c,fun _ => c)
  let t : ℝ := n * c
  have ht : 0 < t := mul_pos (by exact_mod_cast hn) hc
  have hv : marginTotals n v = (t,t) := by simp [marginTotals,v,t]
  have h (u : Pair n ℝ) (hu : 0 ≤ u) (he : marginTotals n u = (t,t)) :
      t⁻¹ • u ∈ rootPolytope n := by
    have he' : marginTotals n (t⁻¹ • u) = (1,1) := by
      rw [map_smul,he]
      simp [ht.ne']
    have h1 : ∑ i, (t⁻¹ • u).1 i = 1 := congrArg Prod.fst he'
    have h2 : ∑ i, (t⁻¹ • u).2 i = 1 := congrArg Prod.snd he'
    exact ⟨⟨fun i => mul_nonneg (inv_pos.mpr ht).le (hu.1 i),
      fun i => mul_nonneg (inv_pos.mpr ht).le (hu.2 i),h1.trans h2.symm⟩,h1⟩
  have hx : 0 ≤ m + v := by
    constructor
    · intro i
      change 0 ≤ m.1 i + c
      linarith [hb i,neg_le_abs (m.1 i),abs_nonneg (m.2 i)]
    · intro i
      change 0 ≤ m.2 i + c
      linarith [hb i,neg_le_abs (m.2 i),abs_nonneg (m.1 i)]
  have hd := vsub_mem_vectorSpan ℝ (h (m+v) hx (by rw [map_add,hz,hv,zero_add]))
    (h v ⟨fun _ => hc.le,fun _ => hc.le⟩ hv)
  rw [vsub_eq_sub,← smul_sub,add_sub_cancel_right] at hd
  exact ((vectorSpan ℝ (rootPolytope n)).smul_mem_iff (inv_ne_zero ht.ne')).mp hd

/-- For n > 0 the unit slice of ∇ₙ has affine dimension 2n − 2. The slice is the root polytope
Q_{K_{n,n}} of Kálmán and Postnikov, a product of two (n−1)-simplices (see the module
docstring). The manuscript does not state this dimension. It is the dimension of the simplex
spanned by the 2n − 1 vertices of a spanning tree of K_{n,n} (Kálmán and Postnikov, §3). -/
theorem mickler2026_rootPolytope_dimension (hn : 0 < n) :
    finrank ℝ (vectorSpan ℝ (rootPolytope n)) = 2*n - 2 := by
  have h : LinearMap.range (marginTotals n) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨x,y⟩
    exact ⟨(Pi.single ⟨0,hn⟩ x,Pi.single ⟨0,hn⟩ y),by simp [marginTotals,Pi.single_apply]⟩
  have he := (marginTotals n).finrank_range_add_finrank_ker
  rw [h,finrank_top,finrank_prod,finrank_self,finrank_prod,finrank_pi,Fintype.card_fin] at he
  rw [root_direction hn]
  rw [two_mul,← he,Nat.add_sub_cancel_left]

end MacdonaldFlow.Hook
