import StanleyConj.GenKTTConormalLeading

/-!
# A homogeneous union equation with a prescribed differential

Section 2 of `notes/geometric_ktt/horn_separation.md` solves for the coefficients of local union
equations with an invertible minor, and obtains a local holomorphic Hamiltonian. Here we construct a
polynomial instead. Let `z` be the disjoint point. We start with a covector at `z` that vanishes on
the union tangent space and involves only coordinates of horizontal weight one and vertical weight
at most zero. Let d be the highest vertical weight that occurs. The part of the covector of vertical
weight d is the differential at the monomial point of a union equation (`leading_conormal`). We take
the component of this equation of weight (1,d) and multiply it by a power of a polynomial u of
weight (0,1) with u(z) = 1, so that the product has weight (1,0). Subtracting its differential at
`z` leaves a covector that involves only vertical weights less than d. Repeating this gives a single
union equation of weight (1,0) whose differential at `z` is the given covector
(`VerticalConormal.lift`).
-/

noncomputable section
namespace UnionCorr.KTT

open Module MvPolynomial WGA StanleySmooth StanleySmooth.Horn

variable {T : Triple} {z : T.V → ℂ}

/-- The linear form `L` on the ambient chart space vanishes on the union tangent space at `z`, and
it involves only coordinates of horizontal weight one and vertical weight at most zero. The
contraction of the signed symplectic form with the velocity of the collision path has these
properties (`JoinPoint.velocity_conormal`). -/
structure VerticalConormal (T : Triple) (z : T.V → ℂ) (L : Dual ℂ (T.V → ℂ)) : Prop where
  /-- `L` vanishes on the whole union tangent space at `z`. -/
  ann : ∀ v ∈ T.tangentAt z, L v = 0
  /-- Every coordinate with a nonzero coefficient in `L` has horizontal weight one and vertical
  weight at most zero. -/
  weights : ∀ i, L (Pi.single i 1) ≠ 0 → T.horizontal i = 1 ∧ T.vertical i ≤ 0

/-- One step of the induction. Suppose that `L` involves only vertical weights at most `d`. Then
there is a union equation `g` of weight (1,0) such that `L` minus the differential of `g` at `z`
involves only coordinates of horizontal weight one and vertical weight less than `d`. The polynomial
`u` has weight (0,1) and value one at `z`. -/
private theorem correct_top_degree (hz : XFixedTriple z) (hu : T.onUnionAt z)
    (hr : T.tangentDim = finrank ℂ (T.tangentAt z)) {u : MvPolynomial T.V ℂ}
    (wu : u.IsWeightedHomogeneous T.w (Finsupp.single .e2 1)) (eu : eval z u = 1)
    {L : Dual ℂ (T.V → ℂ)} (h : VerticalConormal T z L) {d : ℤ} (hd : d ≤ 0)
    (hle : ∀ i, L (Pi.single i 1) ≠ 0 → T.vertical i ≤ d) :
    ∃ g ∈ unionIdeal T.1 T.2.1 T.2.2,
      g.IsWeightedHomogeneous T.w (Finsupp.single .e1 1) ∧
      ∀ i, (L - derivAt z g) (Pi.single i 1) ≠ 0 → T.horizontal i = 1 ∧ T.vertical i < d := by
  obtain ⟨f,hf,he⟩ := leading_conormal hz hr h.ann
    (d := d) (fun i hi => by_contra fun hn => hi.not_ge (hle i hn))
  let a : TBasis →₀ ℤ := Finsupp.single .e1 1 + Finsupp.single .e2 d
  let p := weightedHomogeneousComponent T.w a f
  have hp : p ∈ unionIdeal T.1 T.2.1 T.2.2 :=
    LinCone.unionIdeal_homogeneous _ _ _ f hf a
  have ep : eval z p = 0 := hu p hp
  let n := (-d).toNat
  have en : n • Finsupp.single TBasis.e2 (1 : ℤ) + a = Finsupp.single TBasis.e1 1 := by
    ext b
    cases b <;> simp [n, a, Int.toNat_of_nonneg (neg_nonneg.mpr hd)]
  have wp : p.IsWeightedHomogeneous T.w a :=
    weightedHomogeneousComponent_mem _ _ _
  have wg := (wu.pow n).mul wp
  rw [en] at wg
  refine ⟨u ^ n * p, Ideal.mul_mem_left _ _ hp, wg, ?_⟩
  intro i hi
  rw [LinearMap.sub_apply, derivAt_mul, ep, map_pow, eu, one_pow, one_smul, zero_smul,
    add_zero, derivAt_axis] at hi
  by_contra! he'
  have hx : T.horizontal i ≠ a .e1 ∨ a .e2 ≤ T.vertical i := by
    simp [a]
    by_cases h1 : T.horizontal i = 1
    · exact Or.inr (he' h1)
    · exact Or.inl h1
  unfold p at hi
  rw [pderiv_component_at_fixed hz a f i hx, he] at hi
  by_cases hL : L (Pi.single i 1) = 0
  · simp [hL] at hi
  have hw := (h.weights i hL).1
  have hv := le_antisymm (hle i hL) (he' hw)
  have ha : T.w i = a := by
    ext b
    cases b
    · simpa [a, Finsupp.single_apply] using hw
    · simpa [a, Finsupp.single_apply] using hv
    · simp [a, Triple.w, wT_deg]
  simp [ha,hv] at hi

/-- **Homogeneous lifting of a conormal covector.** Let `z` be a horizontally fixed point of the
union, with the same union tangent dimension as at the monomial point, and let `u` be a polynomial
of weight (0,1) with value one at `z`. Then every `L` with `VerticalConormal T z L` is the
differential at `z` of one union equation of weight (1,0). The proof is by induction on the finite
set of vertical weights that can occur in `L`. -/
theorem VerticalConormal.lift (hz : XFixedTriple z) (hu : T.onUnionAt z)
    (hr : T.tangentDim = finrank ℂ (T.tangentAt z)) {u : MvPolynomial T.V ℂ}
    (wu : u.IsWeightedHomogeneous T.w (Finsupp.single .e2 1)) (eu : eval z u = 1)
    {L : Dual ℂ (T.V → ℂ)} (h : VerticalConormal T z L) :
    ∃ f ∈ unionIdeal T.1 T.2.1 T.2.2,
      f.IsWeightedHomogeneous T.w (Finsupp.single .e1 1) ∧ derivAt z f = L := by
  classical
  let D := (Finset.univ.image T.vertical).filter (· ≤ 0)
  have hs : ∀ i, L (Pi.single i 1) ≠ 0 → T.vertical i ∈ D :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (h.weights i hi).2⟩
  have hn : ∀ d ∈ D, d ≤ (0 : ℤ) := fun _ hd => (Finset.mem_filter.mp hd).2
  have lower : ∀ d ∈ D, ∀ i, T.vertical i < d → T.vertical i ∈ D := by
    intro d hd i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hi.le.trans (hn d hd)⟩
  clear_value D
  induction D using Finset.strongInductionOn generalizing L with
  | _ D ih =>
    by_cases ne : D.Nonempty
    · let d := D.max' ne
      have hm := D.max'_mem ne
      obtain ⟨g,hg,wg,hc⟩ := correct_top_degree hz hu hr wu eu h (hn d hm)
        (fun i hi => D.le_max' _ (hs i hi))
      have hh : VerticalConormal T z (L - derivAt z g) := by
        constructor
        · intro v hv
          rw [LinearMap.sub_apply, h.ann v hv, mem_tanAt.mp hv _ hg, sub_zero]
        · exact fun i hi => ⟨(hc i hi).1, (hc i hi).2.le.trans (hn _ hm)⟩
      have sub : ∀ i, (L - derivAt z g) (Pi.single i 1) ≠ 0 →
          T.vertical i ∈ D.erase d := by
        intro i hi
        refine Finset.mem_erase.mpr ⟨(hc i hi).2.ne, ?_⟩
        exact lower d hm i (hc i hi).2
      obtain ⟨f,hf,wf,ef⟩ := ih _ (Finset.erase_ssubset hm) hh sub
        (fun _ hi => hn _ (Finset.mem_of_mem_erase hi)) (by
          intro k hk i hi
          have hk' := Finset.mem_of_mem_erase hk
          exact Finset.mem_erase.mpr ⟨(hi.trans_le (D.le_max' _ hk')).ne, lower k hk' i hi⟩)
      exact ⟨f+g, add_mem hf hg, wf.add wg, by rw [map_add, ef, sub_add_cancel]⟩
    · have hl : L = 0 := by
        apply LinearMap.ext
        intro v
        rw [coordinate_expansion L, LinearMap.zero_apply]
        apply Finset.sum_eq_zero
        intro i _
        have he : L (Pi.single i 1) = 0 := by_contra fun hi => ne ⟨_,hs i hi⟩
        rw [he, mul_zero]
      exact ⟨0, zero_mem _, isWeightedHomogeneous_zero ℂ _ _, by rw [map_zero,hl]⟩

end UnionCorr.KTT
