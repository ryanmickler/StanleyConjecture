import StanleyConj.GenKTTLinearForms

/-!
# Lifting a weight basis to ambient linear coordinates

A cone in an ambient space may satisfy linear equations. By (1) and (3) of
`notes/geometric_ktt/gktt_weights.md`, §§1–2, the simultaneous coordinates must include them. This
file extends a basis of the linear forms on the cone to a basis of all linear forms on the ambient
space. It first lifts the given basis to linear forms of the prescribed weights. It then adds a
basis of the linear equations of the cone, chosen among weight vectors.
-/

open MvPolynomial Geo

namespace UnionCorr.KTT

variable {σ : Type} {v : σ → PlaneDegree} {I : Ideal (MvPolynomial σ ℂ)}

/-- A form of dilation weight one is linear when every variable has dilation
weight one. -/
private theorem linear_of_weight_one (hd : ∀ i, v i .deg = 1)
    {a : PlaneDegree} (ha : a .deg = 1) {f : MvPolynomial σ ℂ}
    (hf : f.IsWeightedHomogeneous v a) : f ∈ homogeneousSubmodule σ ℂ 1 := by
  intro d h
  have he := degree_weight hd d
  rw [hf h, ha] at he
  change Finsupp.weight (fun _ : σ => (1 : ℕ)) d = 1
  rw [StairTC.weight_one_eq_degree]
  exact_mod_cast he.symm

/-- Linear equations of the scheme that are homogeneous for one plane weight. -/
private def weightEquations (v : σ → PlaneDegree) (I : Ideal (MvPolynomial σ ℂ)) :
    Set (MvPolynomial σ ℂ) :=
  {f | f ∈ I ∧ ∃ a : PlaneDegree, a .deg = 1 ∧ f.IsWeightedHomogeneous v a}

/-- The degree-one kernel of the quotient map is spanned by weight vectors.
Each nonzero weight component of a linear equation has dilation weight one
and belongs to the ideal by homogeneity. -/
private theorem span_weightEquations (hI : IsHomogeneousIdeal v I) (hd : ∀ i, v i .deg = 1) :
    Submodule.span ℂ (weightEquations v I) =
      LinearMap.ker (Ideal.Quotient.mkₐ ℂ I).toLinearMap ⊓ homogeneousSubmodule σ ℂ 1 := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro f ⟨hf, a, ha, hw⟩
    exact ⟨LinearMap.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hf),
      linear_of_weight_one hd ha hw⟩
  · rintro f ⟨hker, hf⟩
    have hmem : f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hker)
    change f.IsHomogeneous 1 at hf
    rw [← finsum_weightedHomogeneousComponent v f,
      finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
    apply Submodule.sum_mem
    intro a ha
    refine Submodule.subset_span ⟨hI f hmem a, a, ?_,
      weightedHomogeneousComponent_isWeightedHomogeneous a f⟩
    have hn : weightedHomogeneousComponent v a f ≠ 0 := (Set.Finite.mem_toFinset _).mp ha
    obtain ⟨d, h⟩ := support_nonempty.mpr hn
    rw [support_weightedHomogeneousComponent, Finset.mem_filter] at h
    have hdeg : Finsupp.weight (fun _ : σ => (1 : ℕ)) d = 1 := hf (mem_support_iff.mp h.1)
    rw [StairTC.weight_one_eq_degree] at hdeg
    rw [← h.2, degree_weight hd, hdeg, Nat.cast_one]

/-- Let `I` be homogeneous for weights `v` in which every variable has dilation degree one. Let
`x` be a basis of the linear forms of the quotient by `I` such that `x i` is the class of a
polynomial of weight `w i`, of dilation degree one. Then the space of all homogeneous
polynomials of degree one has a basis `g` of weight vectors in two finite blocks. The members
of the first block represent the `x i` and have weights `w i`. The members of the second block
lie in `I`. -/
theorem liftBasis {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {v : σ → PlaneDegree} {I : Ideal (MvPolynomial σ ℂ)}
    (hI : IsHomogeneousIdeal v I) (hd : ∀ i, v i .deg = 1)
    (w : ι → PlaneDegree) (hw : ∀ i, w i .deg = 1)
    (x : ι → MvPolynomial σ ℂ ⧸ I)
    (hx : Submodule.span ℂ (Set.range x) = linearForms I)
    (hl : LinearIndependent ℂ x)
    (hh : ∀ i, ∃ f : MvPolynomial σ ℂ, f.IsWeightedHomogeneous v (w i) ∧
      Ideal.Quotient.mk I f = x i) :
    ∃ (κ : Type) (_ : Fintype κ) (u : κ → PlaneDegree) (g : ι ⊕ κ → MvPolynomial σ ℂ),
      (∀ i, u i .deg = 1) ∧
      (∀ i, (g i).IsWeightedHomogeneous v (Sum.elim w u i)) ∧
      (∀ i, Ideal.Quotient.mk I (g i) = Sum.elim x (fun _ => 0) i) ∧
      LinearIndependent ℂ g ∧
      Submodule.span ℂ (Set.range g) = homogeneousSubmodule σ ℂ 1 := by
  classical
  choose f hf hfx using hh
  let q := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hq : q ∘ f = x := funext hfx
  have hli : LinearIndependent ℂ (q ∘ f) := hq.symm ▸ hl
  have hf' : Submodule.span ℂ (Set.range f) ≤ homogeneousSubmodule σ ℂ 1 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => linear_of_weight_one hd (hw i) (hf i))
  obtain ⟨s, hs, hspan, hind⟩ := exists_linearIndependent ℂ (weightEquations v I)
  have hsK : Submodule.span ℂ (Set.range (Subtype.val : s → MvPolynomial σ ℂ)) =
      LinearMap.ker q ⊓ homogeneousSubmodule σ ℂ 1 := by
    rw [Subtype.range_coe, hspan, span_weightEquations hI hd]
  have : Finite s := by
    apply hind.finite_of_le_span_finite _ (Set.range (X : σ → MvPolynomial σ ℂ))
    rw [← homogeneousSubmodule_one_eq_span_X, ← Submodule.span_le, hsK]
    exact inf_le_right
  choose u hu hs' using fun i : s => (hs i.property).2
  refine ⟨s, Fintype.ofFinite s, u, Sum.elim f Subtype.val, hu, ?_, ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact hf i
    · exact hs' i
  · rintro (i | i)
    · exact hfx i
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hs i.property).1
  · apply (LinearIndependent.of_comp q hli).sum_type hind
    rw [hsK]
    exact (Submodule.range_ker_disjoint hli).mono_right inf_le_left
  · have hmap : (Submodule.span ℂ (Set.range f)).map q = linearForms I := by
      rw [Submodule.map_span, ← Set.range_comp, hq, hx]
    rw [Set.Sum.elim_range, Submodule.span_union, hsK, ← sup_inf_assoc_of_le _ hf',
      ← Submodule.comap_map_eq, hmap]
    exact inf_eq_right.mpr fun p hp => mem_linearForms_iff.mpr ⟨p, hp, rfl⟩

end UnionCorr.KTT
