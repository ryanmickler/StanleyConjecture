import StanleyConj.HoneycombColumn

/-!
# The Lagrangian test in row coordinates

For multiplicity one we can test membership in a tangent weight either
on the row relations or against the entire transposed tangent space.
This is the orthogonality step of `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`
(6d4d077, §The signed matrix).
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open WGA KTT
variable {T : Triple} {n a l : ℕ}

/-- The space of all chart vectors on the boundary. -/
abbrev Vectors (T : Triple) := TVar T.μ T.ν T.lam → ℂ

/-- The full union tangent at the origin in the three charts. -/
abbrev tangent (T : Triple) := tanAt (unionIdeal T.μ T.ν T.lam) 0

/-- The Hilbert chart tangent space at a given positive first weight. -/
abbrev Ambient (T : Triple) (a l : ℕ) :=
  vT T.μ T.ν T.lam ⊓ wtPiece (wT T.μ T.ν T.lam) (lowerWt a l)

/-- Simultaneous row observation on the three charts. -/
def readRows (T : Triple) (n a l : ℕ) : (TVar T.μ T.ν T.lam → ℂ) →ₗ[ℂ] Rows ℂ n where
  toFun z r :=
    if r.1 = 0 then xRow T.μ a l r.2 (comp1 z)
    else if r.1 = 1 then xRow T.ν a l r.2 (comp2 z)
    else xRow T.lam a l r.2 (comp3 z)
  map_add' z w := by
    funext ⟨s,i⟩
    fin_cases s
    · exact map_add (xRow T.μ a l i) (comp1 z) (comp1 w)
    · exact map_add (xRow T.ν a l i) (comp2 z) (comp2 w)
    · exact map_add (xRow T.lam a l i) (comp3 z) (comp3 w)
  map_smul' c z := by
    funext ⟨s,i⟩
    fin_cases s
    · exact map_smul (xRow T.μ a l i) c (comp1 z)
    · exact map_smul (xRow T.ν a l i) c (comp2 z)
    · exact map_smul (xRow T.lam a l i) c (comp3 z)

/-- The linear functional of the observed entries restricted to E. -/
def test (T : Triple) (n a l : ℕ) (v : Vectors T) : Module.Dual ℂ (eligible ℂ n T a l) where
  toFun u := ∑ i, u.val i * readRows T n a l v i
  map_add' u w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.mul_sum, mul_assoc]

/-- The row tests detect membership of an ambient vector in the union
tangent space. Double annihilation gives an actual tangent with the
prescribed entries, and the row-end coefficients determine the vector. -/
theorem tangent_iff_tests (hc : T.One) (fit : T.Fits n)
    {v : Vectors T} (hv : v ∈ Ambient T a l) :
    v ∈ tangent T ↔ ∀ u ∈ geometric n T a l, ∑ i, u i * readRows T n a l v i = 0 := by
  constructor
  · intro h u hu
    exact (mem_geometric.mp hu).2 ⟨v, by rw [span_tc_eq_tan hc]; exact h, hv.2⟩
  · intro h
    have he : test T n a l v ∈ LinearMap.range (rowDual T n a l) := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (rowDual T n a l))]
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro u hu
      exact h u.val ⟨u,hu,rfl⟩
    obtain ⟨z,hz⟩ := he
    have ht := z.property.1
    rw [span_tc_eq_tan hc] at ht
    have hsub : v - z.val ∈ Ambient T a l := Submodule.sub_mem _ hv
      ⟨tanAt_union_le_vT _ _ _ ht,z.property.2⟩
    obtain ⟨hm,hn,hl⟩ := mem_vT.mp hsub.1
    obtain ⟨wm,wn,wl⟩ := comp_mem_wtPiece hsub.2
    have hr (s : Fin 3) (i : Fin n) (hi : T.d s i - T.d s (i.val+l) ≤ a) :
        readRows T n a l (v-z.val) (s,i) = 0 := by
      rw [map_sub, Pi.sub_apply, sub_eq_zero]
      change _ = observe T n a l z (s,i)
      rw [← rowDual_unit z s i hi, hz]
      simp [test, unitRow, Pi.single_apply]
    have h₁ := detect hm wm (fun i hi => (fit 0 i hi).1) (hr 0)
    have h₂ := detect hn wn (fun i hi => (fit 1 i hi).1) (hr 1)
    have h₃ := detect hl wl (fun i hi => (fit 2 i hi).1) (hr 2)
    have heq : v - z.val = 0 := by
      funext i
      rcases i with i | i | i
      · exact congrFun h₁ i
      · exact congrFun h₂ i
      · exact congrFun h₃ i
    exact (sub_eq_zero.mp heq).symm ▸ ht

/-- Projection to the specified weight leaves its border entry unchanged. -/
theorem xRow_wtProj (ρ : YoungDiagram) (a l i : ℕ) (z : ChartVar ρ → ℂ) :
    xRow ρ a l i (wtProj (chartWt ρ) (lowerWt a l) z) = xRow ρ a l i z := by
  unfold xRow
  split
  · rename_i h
    have hn : step .x (i,ρ.rowLen i-1) ∉ ρ.cells := by
      rw [mem_cells, mem_iff_lt_rowLen]
      simp only [step]
      omega
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Tangent.tanMat_apply, Tangent.tanMat_apply, dif_pos hn, dif_pos hn]
    apply if_pos
    have hx : ρ.rowLen i - 1 = ρ.rowLen i - (a+1) + a := by omega
    simp [chartWt, dirWt, cellWt, lowerWt, wt2, hx, Finsupp.single_add]
    abel
  · rfl

/-- Multiplicity one gives the dimension, homogeneity and isotropy
needed for the signed incidence calculation. -/
theorem tangent_facts (hc : T.One) :
    finrank ℂ (tangent T) = 2*T.lam.size ∧ IsWtHom (wT T.μ T.ν T.lam) (tangent T) ∧
      ∀ x ∈ tangent T, ∀ y ∈ tangent T, sympT T.μ T.ν T.lam x y = 0 := by
  have hs := Horn.smoothAtDim_of_one hc
  have hon := LinCone.onUnion_of_smoothAtDim hs
  refine ⟨?_,?_,(smoothAtDim_iff_tanAt_isotropic (lrCoeff_eq_one_size hc).symm hon).mp hs⟩
  all_goals
    obtain ⟨W,hd,hw,hI,-⟩ := exists_subspace_of_smoothAtDim hs
    rw [tangent, SmoothLag.tanAt_zero_eq hon W hI]
    assumption

/-- The equations at one weight may be tested on the full tangent space. -/
theorem geometric_all (hc : T.One) {u : Rows ℂ n} (hu : u ∈ eligible ℂ n T a l) :
    u ∈ geometric n T a l ↔ ∀ z ∈ tangent T, ∑ i, u i * readRows T n a l z i = 0 := by
  rw [mem_geometric, and_iff_right hu]
  constructor
  · intro h z hz
    let p := wtProj (wT T.μ T.ν T.lam) (lowerWt a l) z
    have hp : p ∈ Piece T a l := by
      refine ⟨?_,wtProj_mem _ _ _⟩
      rw [span_tc_eq_tan hc]
      exact (tangent_facts hc).2.1 _ z hz
    have he : observe T n a l ⟨p,hp⟩ = readRows T n a l z := by
      funext ⟨s,i⟩
      fin_cases s
      · exact xRow_wtProj T.μ a l i (comp1 z)
      · exact xRow_wtProj T.ν a l i (comp2 z)
      · exact xRow_wtProj T.lam a l i (comp3 z)
    rw [← he]
    exact h _
  · intro h z
    have ht := z.property.1
    rw [span_tc_eq_tan hc] at ht
    exact h _ ht

/-- Every border coordinate is obtained by interchanging the two axes. -/
theorem swapVar_surjective (ρ : YoungDiagram) : Function.Surjective (Horn.swapVar ρ) := by
  rintro ⟨⟨d,b,c⟩,h⟩
  have hn : step (Horn.flipDir d) ((Horn.swapCells ρ).symm c).val ∉ ρ.transpose.cells := by
    intro he
    apply h
    rw [mem_cells, mem_transpose, Horn.flip_step] at he
    cases d <;> exact he
  refine ⟨⟨(Horn.flipDir d,(Horn.swapCells ρ).symm b,(Horn.swapCells ρ).symm c),hn⟩,?_⟩
  cases d <;> rfl

/-- Transposing every tangent vector of T gives the entire tangent of
the dual boundary. The injection preserves the common dimension. -/
theorem tangent_swap_onto (hc : T.One) (hd : T.dual.One) :
    ∀ w ∈ tangent T.dual, ∃ z ∈ tangent T, z ∘ Horn.swapTriple T.μ T.ν T.lam = w := by
  let f : tangent T →ₗ[ℂ] Vectors T.dual :=
    { toFun := fun z => z.val ∘ Horn.swapTriple T.μ T.ν T.lam
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext i
    rcases i with i | i | i
    · obtain ⟨j,rfl⟩ := swapVar_surjective T.μ i
      exact congrFun h (.inl j)
    · obtain ⟨j,rfl⟩ := swapVar_surjective T.ν i
      exact congrFun h (.inr (.inl j))
    · obtain ⟨j,rfl⟩ := swapVar_surjective T.lam i
      exact congrFun h (.inr (.inr j))
  have he : LinearMap.range f = tangent T.dual := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨z,rfl⟩
      exact Horn.tangent_swap z.property
    · rw [LinearMap.finrank_range_of_inj hf, (tangent_facts hc).1, (tangent_facts hd).1]
      simp [Triple.dual, size_transpose]
  intro w hw
  obtain ⟨z,rfl⟩ := (show w ∈ LinearMap.range f from he.symm ▸ hw)
  exact ⟨z.val,z.property,rfl⟩

/-- The orthogonal inside the Hilbert tangent space is exactly the union
tangent. The dimension bound is applied to the kernel of restriction. -/
theorem tangent_orthogonal (hc : T.One) {v : Vectors T} (hv : v ∈ vT T.μ T.ν T.lam) :
    v ∈ tangent T ↔ ∀ w ∈ tangent T, sympT T.μ T.ν T.lam v w = 0 := by
  let P := vT T.μ T.ν T.lam
  let B := sympL T.μ T.ν T.lam
  let W := tangent T
  let U := P ⊓ LinearMap.ker (B.compl₂ W.subtype)
  have hw : W ≤ P := tanAt_union_le_vT _ _ _
  have hu : W ≤ U := by
    intro x hx
    refine ⟨hw hx, LinearMap.mem_ker.mpr ?_⟩
    ext y
    exact (tangent_facts hc).2.2 x hx y.val y.property
  have hdim := Isotropic.finrank_add_le_of_pairing B (P := P) (L₁ := U) (L₂ := W)
    (fun _ hy => sympT_nondeg (hw hy)) inf_le_left (by
      intro x hx y hy
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx.2) ⟨y,hy⟩)
  have he : W = U := by
    apply Submodule.eq_of_le_of_finrank_eq hu
    have h₁ := Submodule.finrank_mono hu
    have h₂ : finrank ℂ W = 2*T.lam.size := (tangent_facts hc).1
    have h₃ : finrank ℂ P = 2*T.μ.size + 2*T.ν.size + 2*T.lam.size := finrank_vT _ _ _
    have hs : T.μ.size + T.ν.size = T.lam.size := lrCoeff_eq_one_size hc
    omega
  refine ⟨(tangent_facts hc).2.2 v, fun h => ?_⟩
  change v ∈ W
  rw [he]
  refine ⟨hv,LinearMap.mem_ker.mpr ?_⟩
  ext w
  exact h w.val w.property

end UnionCorr.StanleySmooth.Honeycomb
end
