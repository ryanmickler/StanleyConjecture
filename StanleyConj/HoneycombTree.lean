import StanleyConj.HoneycombNesting

/-!
# Existence of finite boundary trees

We use the Horn obstruction and the fixed-point decomposition from the
proof of smoothness. This proves the existence needed for the binary
rule of `notes/stanley_honeycomb_formula.md` (6d4d077) directly on
boundaries. It does not require a uniqueness result about measures.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram


open Horn WGA
variable {T A B : Triple} {n : ℕ}

/-- Conjugation preserves multiplicity one on the boundary. -/
theorem Triple.One.dual (hc : T.One) : T.dual.One :=
  (gutschwager2011_sec_2_conjugation T.μ T.ν T.lam).trans hc

/-- Padding to the output size works in both orientations. -/
theorem Triple.One.fits (hc : T.One) : T.Fits T.lam.size := by
  have hs : T.μ.size + T.ν.size = T.lam.size := lrCoeff_eq_one_size hc
  intro s i hi
  have h (ρ : YoungDiagram) (hp : ρ.size ≤ T.lam.size) : ρ.rowLen i = 0 := by
    by_contra! hn
    have hw : ρ.colLen 0 ≤ ρ.size := by
      rw [colLen_eq_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hv := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn))
    omega
  have hd : (T.part s).size ≤ T.lam.size := by
    unfold Triple.part
    split_ifs <;> omega
  exact ⟨h _ hd, h _ (by rw [Triple.part_dual, size_transpose]; exact hd)⟩

/-- Each child of a split fits into the same square as the parent. -/
theorem Split.fits (cut : Split T A B) (fit : T.Fits n) : A.Fits n ∧ B.Fits n := by
  have h (U : Triple) (hu : ∀ s i, U.d s i ≤ T.d s i) : U.Fits n := by
    intro s i hi
    refine ⟨Nat.eq_zero_of_le_zero ((hu s i).trans (fit s i hi).1.le),?_⟩
    simp only [Triple.d, Triple.part_dual, rowLen_transpose]
    by_contra! hn
    have hj : i < U.d s 0 := mem_iff_lt_rowLen.mp
      (mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hn))
    have he : 0 < (T.part s).colLen i :=
      mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (hj.trans_le (hu s 0)))
    have hz := (fit s i hi).2
    simp only [Triple.d, Triple.part_dual, rowLen_transpose] at hz
    omega
  exact ⟨h A fun s i => by rw [cut.widths]; omega, h B fun s i => by rw [cut.widths]; omega⟩

/-- A proper split into two boundaries of Schur multiplicity one. -/
def Splits (T : Triple) : Prop := ∃ A B, Split T A B ∧ A.One ∧ B.One

/-- The Horn obstruction separates the supports in the ordinate.
The fixed decomposition adds columns, hence gives a horizontal split
of the transposed boundary. Both summands have multiplicity one by
the fixed-point induction and the row union inequality. -/
theorem splits_dual_of_obstruction {μ ν lam : YoungDiagram}
    (hc : lrCoeff μ ν lam = 1) (hp : 0 < lam.size)
    (hne : relativeX μ ν lam μ.size ν.size ∉ tanAt (unionIdeal μ ν lam) 0) :
    Splits (Triple.mk μ ν lam).dual := by
  have hs : lam.size = μ.size + ν.size := (lrCoeff_eq_one_size hc).symm
  obtain ⟨z,hz,hf,ht⟩ := separated_of_obstruction hs
    (onUnion_of_lrCoeff hs (by rw [hc]; exact one_ne_zero)) hne
  rcases fixed_decomposition hp hz hf with ⟨_,_,he,-⟩ | ⟨m,p,q,r,s,t,x,y,h⟩
  · exact (ht he).elim
  obtain ⟨hx,hy,-⟩ := etale_split hs h.hm h.hn h.hl hz h.h₁ h.h₂ h.h₃ h.h₄ h.h₅ h.h₆ h.h₇
  have ha := (fixed_conclusion _ rfl h.hp₁ h.hs₁ x hx h.hf₁).1
  have hb := (fixed_conclusion _ rfl h.hp₂ h.hs₂ y hy h.hf₂).1
  have h₁ := gutschwager2011_lem_3_1_row_union ha.ne' hb.ne' h.cm h.cn h.cl
  have h₂ : lrCoeff r s t ≤ lrCoeff μ ν lam :=
    gutschwager2011_lem_3_1_row_union hb.ne' ha.ne'
      (fun j => (h.cm j).trans (Nat.add_comm _ _))
      (fun j => (h.cn j).trans (Nat.add_comm _ _))
      (fun j => (h.cl j).trans (Nat.add_comm _ _))
  rw [hc] at h₁ h₂
  have ho : (Triple.mk m p q).One := one_of_positive_le_one h.hs₁ ha h₁
  have ho' : (Triple.mk r s t).One := one_of_positive_le_one h.hs₂ hb h₂
  refine ⟨_,_,⟨?_,?_,?_⟩,ho.dual,ho'.dual⟩
  · intro u i
    fin_cases u
    · simp only [Triple.d, Triple.part_dual, rowLen_transpose]; exact h.cm i
    · simp only [Triple.d, Triple.part_dual, rowLen_transpose]; exact h.cn i
    · simp only [Triple.d, Triple.part_dual, rowLen_transpose]; exact h.cl i
  · change q.transpose.size < lam.transpose.size
    rw [size_transpose,size_transpose,h.hl]
    exact Nat.lt_add_of_pos_right h.hp₂
  · change t.transpose.size < lam.transpose.size
    rw [size_transpose,size_transpose,h.hl]
    exact Nat.lt_add_of_pos_left h.hp₁

/-- An output of width at least two splits into its first column and
the diagram obtained by deleting that column. -/
theorem cut_column (ρ : YoungDiagram) (hw : 1 < ρ.rowLen 0) :
    ∃ α β : YoungDiagram, (∀ i, ρ.rowLen i = α.rowLen i + β.rowLen i) ∧
      α.size < ρ.size ∧ β.size < ρ.size := by
  let α : YoungDiagram :=
    { cells := ρ.cells.filter fun p => p.2 = 0
      isLowerSet := by
        intro p q hpq hq
        obtain ⟨h,h'⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨ρ.isLowerSet hpq h, Nat.eq_zero_of_le_zero (hpq.2.trans h'.le)⟩ }
  let β : YoungDiagram :=
    { cells := ρ.cells.filter fun p => (p.1,p.2+1) ∈ ρ.cells
      isLowerSet := by
        intro p q hpq hq
        obtain ⟨h,h'⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨ρ.isLowerSet hpq h,
          ρ.up_left_mem hpq.1 (Nat.succ_le_succ hpq.2) h'⟩ }
  refine ⟨α,β,?_,?_,?_⟩
  · intro i
    have h₁ (j : ℕ) : j < α.rowLen i ↔ j < ρ.rowLen i ∧ j = 0 := by
      rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen]
      exact Finset.mem_filter
    have h₂ (j : ℕ) : j < β.rowLen i ↔ j < ρ.rowLen i ∧ j+1 < ρ.rowLen i := by
      rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen]
      exact Finset.mem_filter
    have := h₁ 0
    have := h₁ 1
    have := h₂ (β.rowLen i)
    have := h₂ (β.rowLen i-1)
    omega
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    have := Finset.mem_filter.mp (h (show (0,1) ∈ ρ.cells from mem_iff_lt_rowLen.mpr hw))
    exact Nat.one_ne_zero this.2
  · apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _,fun h => ?_⟩
    have h' : (0,ρ.rowLen 0-1) ∈ ρ.cells := mem_iff_lt_rowLen.mpr (by omega)
    have he : ρ.rowLen 0 - 1 + 1 < ρ.rowLen 0 :=
      mem_iff_lt_rowLen.mp (Finset.mem_filter.mp (h h')).2
    omega

/-- With an empty input the other input is the output. -/
theorem empty_cases (hc : T.One) (h : T.μ = ⊥ ∨ T.ν = ⊥) :
    T = ⟨⊥,T.lam,T.lam⟩ ∨ T = ⟨T.lam,⊥,T.lam⟩ := by
  classical
  obtain ⟨μ,ν,lam⟩ := T
  change lrCoeff μ ν lam = 1 at hc
  change μ = ⊥ ∨ ν = ⊥ at h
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

/-- A diagonal boundary splits whenever its output has two columns. -/
theorem splits_empty (hc : T.One) (h : T.μ = ⊥ ∨ T.ν = ⊥) (hw : 1 < T.lam.rowLen 0) :
    Splits T := by
  classical
  obtain ⟨α,β,he,hα,hβ⟩ := cut_column _ hw
  have left (ρ : YoungDiagram) : (Triple.mk ⊥ ρ ρ).One := by
    change lrCoeff ⊥ ρ ρ = 1
    rw [lrCoeff, SchurFacts.schur_bot, one_mul,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal, if_pos rfl]
  have right (ρ : YoungDiagram) : (Triple.mk ρ ⊥ ρ).One := by
    change lrCoeff ρ ⊥ ρ = 1
    rw [lrCoeff, SchurFacts.schur_bot, mul_one,
      SchurFacts.macdonald1995_i_eq_4_8_schur_orthonormal, if_pos rfl]
  rcases empty_cases hc h with hx | hx
  · rw [hx]
    refine ⟨_,_,⟨?_,hα,hβ⟩,left α,left β⟩
    intro s i
    fin_cases s
    · change (⊥ : YoungDiagram).rowLen i = (⊥ : YoungDiagram).rowLen i + (⊥ : YoungDiagram).rowLen i
      simp [SchurFacts.rowLen_bot]
    · exact he i
    · exact he i
  · rw [hx]
    refine ⟨_,_,⟨?_,hα,hβ⟩,right α,right β⟩
    intro s i
    fin_cases s
    · exact he i
    · change (⊥ : YoungDiagram).rowLen i = (⊥ : YoungDiagram).rowLen i + (⊥ : YoungDiagram).rowLen i
      simp [SchurFacts.rowLen_bot]
    · exact he i

/-- Every boundary of multiplicity one above the one-box case admits
a proper split in at least one of the two orientations. -/
theorem splits_or_dual (hc : T.One) (hs : 1 < T.lam.size) : Splits T ∨ Splits T.dual := by
  by_cases h : T.μ = ⊥ ∨ T.ν = ⊥
  · by_cases hw : 1 < T.lam.rowLen 0
    · exact Or.inl (splits_empty hc h hw)
    right
    apply splits_empty hc.dual
    · have ht : (⊥ : YoungDiagram).transpose = ⊥ := by
        ext ⟨i,j⟩
        simp
      rcases h with hm | hn
      · exact Or.inl ((congrArg YoungDiagram.transpose hm).trans ht)
      · exact Or.inr ((congrArg YoungDiagram.transpose hn).trans ht)
    change 1 < T.lam.transpose.rowLen 0
    rw [rowLen_transpose]
    by_contra! hh
    have hsub : T.lam.cells ⊆ {(0,0)} := by
      rintro ⟨i,j⟩ hij
      have ha := (mem_iff_lt_rowLen.mp hij).trans_le (T.lam.rowLen_anti 0 i (by omega))
      have hb := (mem_iff_lt_colLen.mp hij).trans_le (T.lam.colLen_anti 0 j (by omega))
      rw [Finset.mem_singleton, Prod.mk.injEq]
      omega
    exact hs.not_ge (by simpa [YoungDiagram.size] using Finset.card_le_card hsub)
  obtain ⟨hm,hn⟩ := not_or.mp h
  rcases obstruction_or_transpose (size_pos_of_ne_bot hm) (size_pos_of_ne_bot hn) hc with h' | h'
  · exact Or.inr (splits_dual_of_obstruction hc (by omega) h')
  · have hp : 0 < T.dual.lam.size := by
      change 0 < T.lam.transpose.size
      rw [size_transpose]; omega
    have he : Splits T.dual.dual := splits_dual_of_obstruction hc.dual hp h'
    exact Or.inl (by simpa only [Triple.dual_dual] using he)

/-- A split on a boundary of the same size as T requires trees only
at smaller output sizes. -/
theorem tree_of_split {m : ℕ} (hc : T.One) (fit : T.Fits n) (he : T.lam.size = m)
    (ih : ∀ k < m, ∀ U : Triple, U.One → U.Fits n → U.lam.size = k → Nonempty (Tree n U))
    (hs : Splits T) : Nonempty (Tree n T) := by
  obtain ⟨A,B,cut,ha,hb⟩ := hs
  obtain ⟨fa,fb⟩ := cut.fits fit
  obtain ⟨x⟩ := ih _ (cut.left.trans_eq he) A ha fa rfl
  obtain ⟨y⟩ := ih _ (cut.right.trans_eq he) B hb fb rfl
  exact ⟨.split hc fit cut x y⟩

/-- **Termination of the boundary rule.** Every Schur multiplicity-one
triple admits a finite tree for every common square padding. No
honeycomb decomposition or collision inclusion is a hypothesis. -/
theorem tree_exists (hc : T.One) (fit : T.Fits n) : Nonempty (Tree n T) := by
  suffices aux : ∀ m, ∀ U : Triple, U.One → U.Fits n → U.lam.size = m → Nonempty (Tree n U)
    from aux _ T hc fit rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hu hf he
    by_cases h : U.lam.size ≤ 1
    · exact ⟨.leaf hu hf h⟩
    rcases splits_or_dual hu (by omega) with hs | hs
    · exact tree_of_split hu hf he ih hs
    · have he' : U.dual.lam.size = m := by
        change U.lam.transpose.size = m
        rw [size_transpose,he]
      obtain ⟨x⟩ := tree_of_split hu.dual hf.dual he' ih hs
      exact ⟨.dual hu hf x⟩

/-- A tree chosen using only the triple and its multiplicity-one proof.
The independent greedy diagram theorem justifies any such choice once
the geometric collision inclusion is available. -/
def boundaryTree (T : Triple) (hc : T.One) : Tree T.lam.size T :=
  Classical.choice (tree_exists hc hc.fits)

end UnionCorr.StanleySmooth.Honeycomb
end
