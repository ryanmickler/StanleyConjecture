import EnumerativeCombinatorics.Definitions

/-!
# Integral circulations and coordinate projections

In *A bounded polytope for the Macdonald pairing and its precedents*,
`notes/bdd_flow_precedents.md` at `18994f9`, §1, the return edges are auxiliary.
Their deletion requires both integrality of the projected polytope and integer
lifts of its lattice points. We prove both for any finite directed multigraph
with integer lower and upper capacities.

We use the definitions of integral polytope and lattice points from Axiom Math's
EnumerativeCombinatorics, §4.6.2. For the integrality proof we use duality on
the fractional edges. At an extreme point there is no balanced perturbation on
these edges, so each one could be isolated by a cut. Conservation across that
cut would make its flow integral.
-/

noncomputable section

open Finset Filter Topology EnumerativeCombinatorics

namespace MacdonaldFlow

/-- A directed multigraph with vertices in `V` and separately labelled edges in `E`. -/
structure Network (E V : Type) where
  /-- Initial vertex of an edge. -/
  src : E → V
  /-- Terminal vertex of an edge. -/
  dst : E → V

namespace Network

variable {E V : Type} [Fintype E] (G : Network E V)

/-- Conservation tested against vertex potentials. Testing the indicator of a
single vertex says that its total outflow equals its total inflow. -/
def Balanced (x : E → ℝ) : Prop :=
  ∀ p : V → ℝ, ∑ e, x e * (p (G.src e) - p (G.dst e)) = 0

/-- With finitely many vertices the potential formulation is equivalent to
equality of outflow and inflow at every vertex, including loops on both sides. -/
theorem balanced_iff [Fintype V] [DecidableEq V] (x : E → ℝ) :
    G.Balanced x ↔ ∀ v, ∑ e with G.src e = v, x e = ∑ e with G.dst e = v, x e := by
  constructor
  · intro h v
    have hv := h (fun w => if w = v then 1 else 0)
    simpa only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, ← sum_filter,
      sub_eq_zero] using hv
  · intro h p
    have regroup (f : E → V) : ∑ e, x e * p (f e) =
        ∑ v, (∑ e with f e = v, x e) * p v := by
      simp only [sum_mul, sum_filter]
      rw [sum_comm (s := (univ : Finset V))]
      simp
    simp only [mul_sub, sum_sub_distrib, regroup, h, sub_self]

/-- Real circulations with prescribed integer lower and upper edge bounds. -/
def box (l u : E → ℤ) : Set (E → ℝ) :=
  {x | x ∈ Set.Icc (intVec l) (intVec u) ∧ G.Balanced x}

/-- Linear combinations preserve the conservation equations. -/
lemma balanced_add_smul {x d : E → ℝ} (hx : G.Balanced x) (hd : G.Balanced d) (t : ℝ) :
    G.Balanced (x + t • d) := by
  intro p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, hx p, hd p, mul_zero, add_zero]

/-- The conservation equations cut out a closed subset of the compact box. -/
theorem isCompact_box (l u : E → ℤ) : IsCompact (G.box l u) := by
  apply isCompact_Icc.inter_right
  change IsClosed {x : E → ℝ | ∀ p : V → ℝ, ∑ e, x e * (p (G.src e) - p (G.dst e)) = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_eq (by fun_prop) continuous_const

/-- The edge bounds and the conservation equations are convex constraints. -/
theorem convex_box (l u : E → ℤ) : Convex ℝ (G.box l u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_Icc _ _ hx.1 hy.1 ha hb hab, fun p => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, ← mul_sum, hx.2 p, hy.2 p, mul_zero, add_zero]

variable {G} {l u : E → ℤ} {x : E → ℝ}

/-- Fixing all integral coordinates permits a small displacement in either
direction inside the box, since both endpoints of every interval are integers. -/
private lemma eventually_mem_box (hx : x ∈ G.box l u) {d : E → ℝ} (hd : G.Balanced d)
    (hfix : ∀ j, (∃ k : ℤ, x j = k) → d j = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ G.box l u := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, (x + t • d) j ∈ Set.Icc (intVec l j) (intVec u j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hInt : ∃ k : ℤ, x j = k
    · exact Eventually.of_forall fun t => by
        simpa only [Pi.add_apply, Pi.smul_apply, hfix j hInt, smul_zero, add_zero] using
          (show x j ∈ Set.Icc (intVec l j) (intVec u j) from ⟨hx.1.1 j, hx.1.2 j⟩)
    have h₁ : intVec l j < x j := (hx.1.1 j).lt_of_ne fun he => hInt ⟨l j, he.symm⟩
    have h₂ : x j < intVec u j := (hx.1.2 j).lt_of_ne fun he => hInt ⟨u j, he⟩
    have hc : ContinuousAt (fun t : ℝ => (x + t • d) j) 0 := by fun_prop
    apply hc.eventually
    exact mem_of_superset (isOpen_Ioo.mem_nhds (by simpa using And.intro h₁ h₂ :
      (x + (0 : ℝ) • d) j ∈ Set.Ioo (intVec l j) (intVec u j))) Set.Ioo_subset_Icc_self
  exact h.mono fun t ht =>
    ⟨⟨fun j => (ht j).1, fun j => (ht j).2⟩, G.balanced_add_smul hx.2 hd t⟩

/-- No nonzero circulation supported on the fractional edges of an extreme
point is possible, since two opposite perturbations have that point as midpoint. -/
private lemma perturbation_eq_zero (hx : x ∈ (G.box l u).extremePoints ℝ)
    {d : E → ℝ} (hd : G.Balanced d) (hfix : ∀ j, (∃ k : ℤ, x j = k) → d j = 0) :
    d = 0 := by
  have h := eventually_mem_box hx.1 hd hfix
  have h' : ∀ᶠ t : ℝ in 𝓝 0, x + (-t) • d ∈ G.box l u :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using
      (tendsto_id (α := ℝ) (x := 𝓝 0)).neg).eventually h
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hp, hm⟩ := (hpos.and ((h.and h').filter_mono nhdsWithin_le_nhds)).exists
  have he := hx.2 hp hm (by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  exact (smul_eq_zero.mp (add_left_cancel (he.trans (add_zero x).symm))).resolve_left ht.ne'

/-- The pairing of a potential and a flow, restricted by an edge mask. -/
private def maskedDrop (G : Network E V) (b : E → ℝ) :
    (V → ℝ) →ₗ[ℝ] (E → ℝ) →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun d => ∑ j, b j * d j * (p (G.src j) - p (G.dst j))
      map_add' := by intro d f; simp [mul_add, add_mul, sum_add_distrib]
      map_smul' := by
        intro t d
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun j _ => by ring }
  map_add' := by
    intro p q
    apply LinearMap.ext
    intro d
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  map_smul' := by
    intro t p
    apply LinearMap.ext
    intro d
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-- At an extreme point, each fractional edge admits a potential drop of one
with zero drop on every other fractional edge. Indeed the common kernel of
all potential tests on these edges is zero, so the tests span their dual. -/
private lemma isolating_potential (hx : x ∈ (G.box l u).extremePoints ℝ)
    (e : E) (he : ¬ ∃ k : ℤ, x e = k) :
    ∃ p : V → ℝ, p (G.src e) ≠ p (G.dst e) ∧
      ∀ j, j ≠ e → (¬ ∃ k : ℤ, x j = k) → p (G.src j) = p (G.dst j) := by
  classical
  let b : E → ℝ := fun j => if ∃ k : ℤ, x j = k then 0 else 1
  let L := G.maskedDrop b
  let K : (E → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj e
  have hker : ⨅ p, LinearMap.ker (L p) ≤ LinearMap.ker K := by
    intro d hd
    have hb : G.Balanced (fun j => b j * d j) :=
      fun p => LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hd p)
    have hz := perturbation_eq_zero hx hb (fun j hj => by simp [b, hj])
    change d e = 0
    simpa [b, he] using congrFun hz e
  have hspan : Submodule.span ℝ (Set.range L) ≤ LinearMap.range L :=
    Submodule.span_le.mpr (fun _ h => h)
  obtain ⟨p, hp⟩ := hspan (FiniteDimensional.mem_span_of_iInf_ker_le_ker hker)
  have hdrop (j : E) (hj : ¬ ∃ k : ℤ, x j = k) :
      p (G.src j) - p (G.dst j) = if e = j then 1 else 0 := by
    have h := DFunLike.congr_fun hp (Pi.single j 1)
    change ∑ i, b i * ((Pi.single j 1 : E → ℝ) i) * (p (G.src i) - p (G.dst i)) =
      (Pi.single j 1 : E → ℝ) e at h
    simpa [Pi.single_apply, mul_ite, ite_mul, b, hj] using h
  refine ⟨p, fun h => ?_, fun j hj hn => sub_eq_zero.mp (by simpa [Ne.symm hj] using hdrop j hn)⟩
  simpa [h] using hdrop e he

/-- At an extreme circulation every coordinate is integral. Across a cut
isolating one fractional edge, the sum on all other edges is an integer. -/
theorem extreme_integral (hx : x ∈ (G.box l u).extremePoints ℝ) (e : E) :
    ∃ k : ℤ, x e = k := by
  classical
  by_contra he
  obtain ⟨p, hp, hrest⟩ := isolating_potential hx e he
  let c (v : V) : ℤ := if p v = p (G.src e) then 1 else 0
  let a (j : E) : ℤ := c (G.src j) - c (G.dst j)
  have ha : a e = 1 := by simp [a, c, Ne.symm hp]
  have hsum : ∑ j, x j * (a j : ℝ) = 0 := by
    simpa [a] using hx.1.2 (fun v => (c v : ℝ))
  have hother : ∑ j ∈ univ.erase e, x j * (a j : ℝ) =
      ((∑ j ∈ univ.erase e, ⌊x j⌋ * a j : ℤ) : ℝ) := by
    push_cast
    refine sum_congr rfl fun j hj => ?_
    by_cases h : ∃ k : ℤ, x j = k
    · obtain ⟨k, hk⟩ := h
      simp [hk]
    · simp [a, c, hrest j (mem_erase.mp hj).1 h]
  rw [← sum_erase_add _ _ (mem_univ e), hother, ha, Int.cast_one, mul_one] at hsum
  apply he
  refine ⟨-(∑ j ∈ univ.erase e, ⌊x j⌋ * a j), ?_⟩
  rw [Int.cast_neg]
  linarith

/-- Every extreme point of the circulation box comes from a lattice point. -/
theorem extreme_mem_image (hx : x ∈ (G.box l u).extremePoints ℝ) :
    x ∈ intVec '' latticePoints (G.box l u) := by
  choose z hz using extreme_integral hx
  have heq : intVec z = x := funext fun i => (hz i).symm
  exact ⟨z, show intVec z ∈ G.box l u from heq.symm ▸ hx.1, heq⟩

/-- A nonempty circulation box with integer bounds admits an integer circulation. -/
theorem exists_integral (h : (G.box l u).Nonempty) : ∃ z : E → ℤ, intVec z ∈ G.box l u := by
  obtain ⟨_, hx⟩ := (G.isCompact_box l u).extremePoints_nonempty h
  obtain ⟨z, hz, _⟩ := extreme_mem_image hx
  exact ⟨z, hz⟩

variable (G)

/-- The integer circulations form a finite subset of the integer box. -/
theorem finite_latticePoints_box (l u : E → ℤ) : (latticePoints (G.box l u)).Finite := by
  classical
  apply (Set.finite_Icc l u).subset
  intro z hz
  have h : intVec z ∈ Set.Icc (intVec l) (intVec u) := hz.1
  exact ⟨fun i => Int.cast_le.mp (h.1 i), fun i => Int.cast_le.mp (h.2 i)⟩

/-- The circulation box is the convex hull of its finitely many integer points.
Compactness of this hull removes the closure in the Krein–Milman theorem. -/
theorem isIntegralPolytope_box (l u : E → ℤ) : IsIntegralPolytope (G.box l u) := by
  classical
  have hf := G.finite_latticePoints_box l u
  refine ⟨hf.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply Set.Subset.antisymm
  · have h := closure_convexHull_extremePoints (G.isCompact_box l u) (G.convex_box l u)
    exact h.ge.trans (closure_minimal (convexHull_mono (fun _ hx => extreme_mem_image hx))
      ((hf.image intVec).isCompact_convexHull ℝ).isClosed)
  · refine convexHull_min ?_ (G.convex_box l u)
    rintro _ ⟨z, hz, rfl⟩
    exact hz

section Projection

variable {A B : Type} [Fintype A] [Fintype B]

/-- Forget the auxiliary edges indexed by `B`. -/
def project : (A ⊕ B → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun f i := f (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The projected circulation polytope, in the coordinates indexed by `A`. -/
def projection (H : Network (A ⊕ B) V) (l u : A ⊕ B → ℤ) : Set (A → ℝ) :=
  project '' H.box l u

variable (H : Network (A ⊕ B) V) (lo hi : A ⊕ B → ℤ)

/-- For a network with integer lower and upper bounds, the projection onto
the A-edges is the convex hull of finitely many integral vectors. Project
the integral generating points of the circulation polytope. This proves
integrality of the polytope. The separate lifting result
`mem_latticePoints_projection_iff` deals with all of its lattice points. -/
theorem isIntegralPolytope_projection : IsIntegralPolytope (H.projection lo hi) := by
  classical
  obtain ⟨S, hS⟩ := H.isIntegralPolytope_box lo hi
  refine ⟨S.image (fun z i => z (.inl i)), ?_⟩
  unfold projection
  rw [hS, LinearMap.image_convexHull, Finset.coe_image, Set.image_image, Set.image_image]
  rfl

/-- An integer vector on the retained A-edges extends to a real circulation
in the box exactly when it extends to an integer one. For the forward
implication, set the lower and upper bounds on each retained edge equal
to its prescribed value and apply `exists_integral` to this smaller box.
In the flow graph, the forgotten B-edges are the return table. -/
theorem mem_latticePoints_projection_iff (y : A → ℤ) :
    y ∈ latticePoints (H.projection lo hi) ↔
      ∃ z ∈ latticePoints (H.box lo hi), (fun i => z (.inl i)) = y := by
  constructor
  · rintro ⟨f, hf, hf'⟩
    have hfe (i : A) : f (.inl i) = ↑(y i) := congrFun hf' i
    let fix (b : A ⊕ B → ℤ) : A ⊕ B → ℤ := Sum.elim y (fun j => b (.inr j))
    have hfix : f ∈ H.box (fix lo) (fix hi) := by
      refine ⟨⟨?_, ?_⟩, hf.2⟩
      · rintro (i | j)
        · exact (hfe i).ge
        · exact hf.1.1 (.inr j)
      · rintro (i | j)
        · exact (hfe i).le
        · exact hf.1.2 (.inr j)
    obtain ⟨z, hz⟩ := exists_integral ⟨f, hfix⟩
    have hze (i : A) : (intVec z) (.inl i) = ↑(y i) :=
      le_antisymm (hz.1.2 (.inl i)) (hz.1.1 (.inl i))
    refine ⟨z, ⟨⟨?_, ?_⟩, hz.2⟩, funext fun i => Int.cast_injective (α := ℝ) (hze i)⟩
    · rintro (i | j)
      · rw [hze, ← hfe]
        exact hf.1.1 _
      · exact hz.1.1 (.inr j)
    · rintro (i | j)
      · rw [hze, ← hfe]
        exact hf.1.2 _
      · exact hz.1.2 (.inr j)
  · rintro ⟨z, hz, rfl⟩
    exact ⟨intVec z, hz, rfl⟩

/-- The lattice points downstairs form a finite set. The image identifies
all completions of the same forward vector. -/
theorem finite_latticePoints_projection : (latticePoints (H.projection lo hi)).Finite := by
  apply ((H.finite_latticePoints_box lo hi).image (fun z i => z (.inl i))).subset
  exact fun y hy => (H.mem_latticePoints_projection_iff lo hi y).mp hy

end Projection

end Network

end MacdonaldFlow
