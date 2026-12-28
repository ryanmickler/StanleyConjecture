import StanleyConj.GenKTTTangentTransport
import StanleyConj.GenKTTConormalWeight

/-!
# Lifting the top part of a conormal covector

Section 2 of `notes/geometric_ktt/horn_separation.md`. A conormal covector at a chart point is a
linear form on the ambient chart space that vanishes on the union tangent space at that point. Let
`z` be a horizontally fixed point where the union tangent dimension equals that at the monomial
point. We prove that the part of highest vertical weight of a conormal covector at `z` is the
differential at the monomial point of a union equation (`leading_conormal`). The proof uses the
matched bases of the two tangent spaces in `tangent_transport`. The union need not be smooth at
either point.
-/

noncomputable section
namespace UnionCorr.KTT
open Module WGA MvPolynomial StanleySmooth StanleySmooth.Horn

variable {T : Triple} {z : T.V → ℂ}

/-- The value of a linear form `L` at `v` is the sum over `i` of `v i` times the value of `L` at the
`i`-th coordinate vector. -/
theorem coordinate_expansion {σ : Type} [Fintype σ] [DecidableEq σ]
    (L : Dual ℂ (σ → ℂ)) (v : σ → ℂ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have hv : ∑ i, v i • (Pi.single i (1 : ℂ) : σ → ℂ) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The differential applied to a coordinate vector is the corresponding
partial derivative evaluated at the point. -/
theorem derivAt_axis {σ : Type} [Fintype σ] [DecidableEq σ]
    (x : σ → ℂ) (f : MvPolynomial σ ℂ) (i : σ) :
    derivAt x f (Pi.single i 1) = eval x (pderiv i f) := by
  simp [derivAt_apply, Pi.single_apply]

/-- A linear form that vanishes on the Zariski tangent space of the ideal `J` at `p` is the
differential at `p` of an element of `J`. -/
theorem exists_equation_of_annihilator {σ : Type} [Fintype σ]
    {J : Ideal (MvPolynomial σ ℂ)} {p : σ → ℂ} {L : Dual ℂ (σ → ℂ)}
    (h : ∀ v ∈ tanAt J p, L v = 0) : ∃ f ∈ J, derivAt p f = L := by
  have hm := (Submodule.mem_dualAnnihilator _).mpr h
  rw [tanAt, Subspace.dualCoannihilator_dualAnnihilator_eq] at hm
  exact hm

/-- Let `z` be horizontally fixed, with the union tangent dimension at `z` equal to that at the
monomial point. Let `L` vanish on the union tangent space at `z` and on every coordinate vector of
vertical weight greater than `d`. Then there is a union equation `f` whose differential at the
monomial point is the part of `L` on the coordinates of vertical weight `d`. For the proof,
`tangent_transport` gives a basis at the monomial point that consists of the parts of lowest
vertical weight of a basis at `z`, and `L` is evaluated on these vectors. -/
theorem leading_conormal (hz : XFixedTriple z)
    (hr : T.tangentDim = finrank ℂ (T.tangentAt z))
    {L : Dual ℂ (T.V → ℂ)} (ha : ∀ v ∈ T.tangentAt z, L v = 0)
    {d : ℤ} (hd : ∀ i, d < T.vertical i → L (Pi.single i 1) = 0) :
    ∃ f ∈ unionIdeal T.1 T.2.1 T.2.2, ∀ i,
      eval 0 (pderiv i f) = if T.vertical i = d then L (Pi.single i 1) else 0 := by
  obtain ⟨_,_,_,b₁,b₀,δ,hb⟩ := tangent_transport hz hr
  let M := L.comp (degreePart T.vertical d)
  have h : M.comp T.tangent.subtype = 0 := by
    apply b₀.ext
    intro j
    change L (degreePart T.vertical d (b₀ j).val) = 0
    by_cases hj : δ j = -d
    · rw [← ha _ (b₁ j).property, coordinate_expansion, coordinate_expansion L (b₁ j).val]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hb j).2.2, degreePart_apply, degreePart_apply, hj]
      rcases lt_trichotomy (T.vertical i) d with hi | hi | hi
      · have he := (hb j).2.1 i (by rw [hj]; exact neg_lt_neg hi)
        simp [he]
      · simp [show wT T.1 T.2.1 T.2.2 i .e2 = d from hi]
      · simp [hd i hi]
    · have he : degreePart T.vertical d (b₀ j).val = 0 := by
        ext i
        rw [(hb j).2.2, degreePart_apply, degreePart_apply]
        by_cases hi : T.vertical i = d
        · have hn : -wT T.1 T.2.1 T.2.2 i .e2 ≠ δ j := by
            change -T.vertical i ≠ δ j
            rw [hi]
            exact Ne.symm hj
          simp [hn]
        · simp [hi]
      rw [he,map_zero]
  obtain ⟨f,hf,he⟩ := exists_equation_of_annihilator
    (J := unionIdeal T.1 T.2.1 T.2.2) (p := 0) (L := M)
    (fun v hv => LinearMap.congr_fun h ⟨v,hv⟩)
  refine ⟨f,hf, fun i => ?_⟩
  rw [← derivAt_axis, he]
  have e : degreePart T.vertical d (Pi.single i 1) =
      if T.vertical i = d then Pi.single i 1 else 0 := by
    ext j
    by_cases hj : j = i
    · subst j
      by_cases hi : T.vertical i = d <;> simp [degreePart_apply, hi]
    by_cases hi : T.vertical i = d <;> simp [degreePart_apply, hi, hj]
  simp [M, e, apply_ite L]

end UnionCorr.KTT
