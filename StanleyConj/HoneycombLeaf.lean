import StanleyConj.HoneycombObservation
import StanleyConj.UnionFKDiagonal

/-!
# The initial row equation for the honeycomb rule

At output size at most one the graph is a linear diagonal. Its x translation
gives the sum of the two nonempty row entries in the annihilator equation
of `notes/stanley_honeycomb_formula.md` (6d4d077, §The formula).
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram

open WGA KTT MvPolynomial
variable {n a l : ℕ} {T : Triple} {ρ : YoungDiagram}

/-- At multiplicity one the linear tangent cone is exactly the Zariski
tangent space. This allows the use of equations of the disjoint graph. -/
theorem span_tc_eq_tan {μ ν lam : YoungDiagram} (hc : lrCoeff μ ν lam = 1) :
    Submodule.span ℂ (tcZero μ ν lam) = tanAt (unionIdeal μ ν lam) 0 := by
  obtain ⟨_, h⟩ := statementS_holds μ ν lam hc
  obtain ⟨W, -, -, hI, hW⟩ := exists_subspace_of_smoothAtDim h
  rw [SmoothLag.tanAt_zero_eq (LinCone.onUnion_of_smoothAtDim h) W hI,
    show tcZero μ ν lam = (W : Set _) from Set.ext hW, Submodule.span_eq]

/-- A vector lies in the geometric relations exactly when it is kept
and it kills all the observed rows. -/
theorem mem_geometric {u : Rows ℂ n} :
    u ∈ geometric n T a l ↔ u ∈ eligible ℂ n T a l ∧
      ∀ z : Piece T a l, ∑ i, u i * observe T n a l z i = 0 := by
  rw [geometric, Submodule.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.2, fun z => ?_⟩
    exact (Submodule.mem_dualCoannihilator _).mp hx _ ⟨z,rfl⟩
  · rintro ⟨hu,h⟩
    refine ⟨⟨u,hu⟩, (Submodule.mem_dualCoannihilator _).mpr ?_,rfl⟩
    rintro _ ⟨z,rfl⟩
    exact h z

/-- With at most one cell all row and column lengths are bounded by one. -/
theorem tiny_width (h : ρ.size ≤ 1) (i : ℕ) :
    ρ.rowLen i ≤ 1 ∧ (0 < ρ.rowLen i → i = 0) := by
  have hrow : ρ.rowLen i ≤ ρ.size := by
    rw [rowLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcol : ρ.colLen 0 ≤ ρ.size := by
    rw [colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨hrow.trans h, fun hi => by
    have h₀ := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi)
    omega⟩

/-- In a one-cell chart all pairs of multiplication matrices commute. -/
theorem tiny_chart (h : ρ.size ≤ 1) (z : ChartVar ρ → ℂ) : IsChartPoint ρ z := by
  have : Subsingleton (Cell ρ) := Fintype.card_le_one_iff_subsingleton.mp (by
    simpa [Cell, YoungDiagram.size] using h)
  ext b c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Subsingleton.elim b i, Subsingleton.elim c i, mul_comm]

/-- A graph consisting of all vectors pulled back by a coordinate fold
has that same diagonal as its tangent at zero. -/
theorem tangent_fold {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {J : Ideal (MvPolynomial ι ℂ)} (π : ι → κ) (σ : κ → ι) (right : Function.RightInverse σ π)
    (hJ : J = vanishingIdeal ℂ (Set.range (fun w : κ → ℂ => w ∘ π))) (v : ι → ℂ) :
    v ∈ tanAt J 0 ↔ v = (v ∘ σ) ∘ π := by
  classical
  rw [hJ, mem_tanAt]
  constructor
  · intro h
    funext i
    have he : X i - X (σ (π i)) ∈
        vanishingIdeal ℂ (Set.range (fun w : κ → ℂ => w ∘ π)) := by
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨w,rfl⟩
      simp [right (π i)]
    have hx := h _ he
    simpa [derivAt_apply, pderiv_X, Pi.single_apply, sub_eq_zero] using hx
  · intro he f hf
    have hz : rename π f = 0 := by
      apply MvPolynomial.funext
      intro w
      rw [eval_rename, map_zero]
      exact mem_vanishingIdeal_iff.mp hf _ ⟨w,rfl⟩
    rw [SmoothLag.derivAt_zero_apply, he, ← eval_rename, ← Low.homogeneousComponent_rename,
      hz, map_zero, map_zero]

/-- The x translation belongs to weight (1,0) on any chart. -/
theorem shift_weight (ρ : YoungDiagram) :
    Horn.shiftX ρ (1 : ℂ) ∈ wtPiece (chartWt ρ) (lowerWt 0 0) := by
  rintro ⟨⟨d,b,c⟩,h⟩ hw
  unfold Horn.shiftX
  split
  · rename_i he
    exfalso
    apply hw
    change b.val + (0,1) = step d c.val at he
    cases d <;> simp [step, Prod.ext_iff] at he
    · simp [chartWt, dirWt, cellWt, lowerWt, wt2, he.1, he.2]
    · have hx : c.val.2 = b.val.2 + 1 := by omega
      simp [chartWt, dirWt, cellWt, lowerWt, wt2, he.1, hx, Finsupp.single_add]
      abel
  · rfl

/-- Translation by one has coefficient equal to the row length. -/
theorem xRow_shift (ρ : YoungDiagram) (i : ℕ) :
    xRow ρ 0 0 i (Horn.shiftX ρ (1 : ℂ)) = (ρ.rowLen i : ℂ) := by
  by_cases hi : 0 < ρ.rowLen i
  · have hn : step .x (i,ρ.rowLen i-1) ∉ ρ.cells := by
      rw [mem_cells, mem_iff_lt_rowLen]
      simp only [step]
      omega
    rw [xRow, dif_pos (by simp only [Nat.add_zero]; omega)]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Tangent.tanMat_apply, dif_pos hn]
    simp [Horn.shiftX, step, Nat.sub_add_cancel hi]
  · simp [xRow, Nat.eq_zero_of_not_pos hi]

/-- All observed rows on a one-cell chart are proportional to its row
widths. Use the component in row zero for the scalar. -/
theorem tiny_row (h : ρ.size ≤ 1) (v : ChartVar ρ → ℂ) (i : ℕ) :
    xRow ρ 0 0 i v = (ρ.rowLen i : ℂ) * xRow ρ 0 0 0 v := by
  by_cases hi : 0 < ρ.rowLen i
  · have ht := tiny_width h i
    have he : ρ.rowLen i = 1 := by omega
    rw [he, ht.2 hi, Nat.cast_one, one_mul]
  · simp [xRow, Nat.eq_zero_of_not_pos hi]

/-- Outside the corner weight the observation vanishes at a leaf. -/
theorem tiny_other (h : ρ.size ≤ 1) (v : ChartVar ρ → ℂ) (i : ℕ)
    (ha : ¬ (a = 0 ∧ l = 0)) : xRow ρ a l i v = 0 := by
  have hs := tiny_width h i
  have ht := tiny_width h (i+l)
  have hx : ¬ (a < ρ.rowLen i ∧ ρ.rowLen i - (a+1) < ρ.rowLen (i+l)) := by omega
  simp [xRow, hx]

/-- A leaf is the diagonal on its output with one empty input. -/
theorem tiny_inputs (hc : T.One) (hs : T.lam.size ≤ 1) :
    T = ⟨⊥,T.lam,T.lam⟩ ∨ T = ⟨T.lam,⊥,T.lam⟩ := by
  classical
  obtain ⟨μ,ν,lam⟩ := T
  change lrCoeff μ ν lam = 1 at hc
  change lam.size ≤ 1 at hs
  have h : μ = ⊥ ∨ ν = ⊥ := by
    by_contra! h
    have hm := Horn.size_pos_of_ne_bot h.1
    have hn := Horn.size_pos_of_ne_bot h.2
    have : μ.size + ν.size = lam.size := lrCoeff_eq_one_size hc
    omega
  rcases h with rfl | rfl
  · rw [lrCoeff, SchurFacts.schur_bot, one_mul,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal] at hc
    split at hc
    · subst ν; exact Or.inl rfl
    · norm_num at hc
  · rw [lrCoeff, SchurFacts.schur_bot, mul_one,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal] at hc
    split at hc
    · subst μ; exact Or.inr rfl
    · norm_num at hc

/-- At a leaf, the two nonempty sides have the same chart coordinates
on the tangent space. The fold also constructs a lift of any chart vector. -/
theorem tiny_fold (hc : T.One) (hs : T.lam.size ≤ 1) :
    ∃ π : TVar T.μ T.ν T.lam → ChartVar T.lam,
      (∀ v, v ∈ Submodule.span ℂ (tcZero T.μ T.ν T.lam) ↔ v = comp3 v ∘ π) ∧
      (∀ i, wT T.μ T.ν T.lam i = chartWt T.lam (π i)) ∧
      (∀ i, π (.inr (.inr i)) = i) ∧
      (∀ v : ChartVar T.lam → ℂ, ∀ s : Fin 3, ∀ i : ℕ,
        (if s = 0 then xRow T.μ 0 0 i (comp1 (v ∘ π))
        else if s = 1 then xRow T.ν 0 0 i (comp2 (v ∘ π))
        else xRow T.lam 0 0 i (comp3 (v ∘ π))) =
          (T.d s i : ℂ) * xRow T.lam 0 0 0 v) := by
  have h : {w | IsChartPoint T.lam w} = Set.univ :=
    Set.eq_univ_of_forall (tiny_chart hs)
  rw [span_tc_eq_tan hc]
  generalize hρ : T.lam = lam at *
  have he := tiny_inputs hc (hρ.symm ▸ hs)
  rw [hρ] at he
  rcases he with rfl | rfl
  · refine ⟨diagonalLeftFold lam, ?_, ?_, fun i => rfl, ?_⟩
    · refine tangent_fold (diagonalLeftFold lam) (fun i => .inr (.inr i)) (fun _ => rfl) ?_
      change {w | IsChartPoint lam w} = Set.univ at h
      rw [unionIdeal, unionSet_empty_left, h, Set.image_univ]
    · rintro (i|i|i)
      · exact isEmptyElim i
      · rfl
      · rfl
    · intro v s i
      fin_cases s
      · change xRow ⊥ 0 0 i _ = ((⊥ : YoungDiagram).rowLen i : ℂ) * _
        simp [xRow, SchurFacts.rowLen_bot]
      · exact tiny_row hs v i
      · exact tiny_row hs v i
  · refine ⟨diagonalRightFold lam, ?_, ?_, fun i => rfl, ?_⟩
    · refine tangent_fold (diagonalRightFold lam) (fun i => .inr (.inr i)) (fun _ => rfl) ?_
      change {w | IsChartPoint lam w} = Set.univ at h
      rw [unionIdeal, unionSet_empty_right, h, Set.image_univ]
    · rintro (i|i|i)
      · rfl
      · exact isEmptyElim i
      · rfl
    · intro v s i
      fin_cases s
      · exact tiny_row hs v i
      · change xRow ⊥ 0 0 i _ = ((⊥ : YoungDiagram).rowLen i : ℂ) * _
        simp [xRow, SchurFacts.rowLen_bot]
      · exact tiny_row hs v i

/-- On the diagonal at the corner weight the observed vectors span
precisely the line of widths, with zero span in the empty case. -/
theorem tiny_corner (hc : T.One) (hs : T.lam.size ≤ 1) :
    geometric n T 0 0 = leafSpace ℂ n T 0 0 := by
  obtain ⟨π,hπ,hw,hr,ho⟩ := tiny_fold hc hs
  have hp (z : Piece T 0 0) (i : Row n) :
      observe T n 0 0 z i = (T.d i.1 i.2 : ℂ) * xRow T.lam 0 0 0 (comp3 z.val) := by
    have he := ho (comp3 z.val) i.1 i.2
    rw [← (hπ _).mp z.property.1] at he
    exact he
  let v := Horn.shiftX T.lam (1 : ℂ)
  have hwv : v ∘ π ∈ wtPiece (wT T.μ T.ν T.lam) (lowerWt 0 0) := by
    intro i hi
    rw [hw] at hi
    exact shift_weight T.lam (π i) hi
  have hz : v ∘ π ∈ Submodule.span ℂ (tcZero T.μ T.ν T.lam) := by
    apply (hπ _).mpr
    funext i
    change v (π i) = v (π (.inr (.inr (π i))))
    rw [hr]
  let z : Piece T 0 0 := ⟨_, hz, hwv⟩
  have hall (i : Row n) : observe T n 0 0 z i = (T.d i.1 i.2 : ℂ) := by
    have he := ho v i.1 i.2
    change observe T n 0 0 z i = _ at he
    rw [he, show v = Horn.shiftX T.lam (1 : ℂ) from rfl, xRow_shift]
    by_cases hd : T.d i.1 i.2 = 0
    · simp [hd]
    have hm : T.lam.rowLen 0 = 1 := by
      have hn : 0 < T.lam.size := by
        have hsize : T.μ.size + T.ν.size = T.lam.size := lrCoeff_eq_one_size hc
        have hu : 0 < (T.part i.1).size := by
          apply Horn.size_pos_of_ne_bot
          intro h
          exact hd (by rw [Triple.d, h, SchurFacts.rowLen_bot])
        unfold Triple.part at hu
        split_ifs at hu <;> omega
      have hp₀ : 0 < T.lam.rowLen 0 := by
        obtain ⟨⟨r,c⟩,hrc⟩ := Finset.card_pos.mp hn
        exact mem_iff_lt_rowLen.mp (T.lam.isLowerSet (show (0,0) ≤ (r,c) by simp) hrc)
      have := tiny_width hs 0
      omega
    rw [hm, Nat.cast_one, mul_one]
  ext u
  rw [mem_geometric, leafSpace, if_pos ⟨rfl,rfl⟩, LinearMap.mem_ker]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  constructor
  · intro h
    simpa only [hall, mul_comm] using h.2 z
  · intro h
    refine ⟨fun i hi => (hi (by simp [Kept])).elim, fun w => ?_⟩
    simp_rw [hp w, ← mul_assoc, mul_comm (u _)]
    rw [← Finset.sum_mul, h, zero_mul]

/-- The initial rule agrees with the geometric row annihilator at every
arm and leg, including the zero boundary. -/
theorem geometric_leaf (hc : T.One) (hs : T.lam.size ≤ 1) (a l : ℕ) :
    geometric n T a l = leafSpace ℂ n T a l := by
  by_cases h : a = 0 ∧ l = 0
  · obtain ⟨rfl,rfl⟩ := h
    exact tiny_corner hc hs
  have hsize : T.μ.size + T.ν.size = T.lam.size := lrCoeff_eq_one_size hc
  have hm : T.μ.size ≤ 1 := by omega
  have hn : T.ν.size ≤ 1 := by omega
  have hv (z : Piece T a l) (i : Row n) : observe T n a l z i = 0 := by
    simp [observe, tiny_other hm _ _ h, tiny_other hn _ _ h, tiny_other hs _ _ h]
  ext u
  rw [mem_geometric, leafSpace, if_neg h]
  simp [hv]

end UnionCorr.StanleySmooth.Honeycomb
end
