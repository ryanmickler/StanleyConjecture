import StanleyConj.MacdonaldFlowNormalAssignment

/-!
# Endpoints of simultaneous chain maps

The endpoint argument following Lemma 7 of `98eda0f:notes/bdd_module.md`,
§6, with row first and column second. A nonzero entry can move towards
the end of a target chain or the beginning of a source chain. We use
the entries reached in this way to bound each centralizer multiplicity.
-/

noncomputable section

open Finset Geo UnionCorr UnionCorr.Window UnionCorr.WGA YoungDiagram
open MacdonaldFlow.Cone MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component

open Classical

variable {ν lam : YoungDiagram} {ι : Type} {a : Fin (growingColumns ν lam) → ι → ℤ}

/-- The centralizer multiplicity is the dimension of its weight space,
including weights that do not occur among the entries. -/
theorem count_centralizer (v : Label ι) :
    (centralizer ν lam a).count v = Module.finrank ℂ (commuting ν lam a v) := by
  let s := univ.image (fun p : Skew ν lam × Skew ν lam => entry a p.1 p.2)
  rw [centralizer, Multiset.count_bind]
  change (∑ b ∈ s, (Multiset.replicate (Module.finrank ℂ (commuting ν lam a b)) b).count v) = _
  simp only [Multiset.count_replicate, sum_ite_eq']
  split
  · rfl
  next h =>
    have hz : commuting ν lam a v = ⊥ := by
      apply eq_bot_iff.mpr
      intro M hM
      rw [Submodule.mem_bot]
      ext i j
      exact hM.2 j i (fun he => h (mem_image.mpr ⟨(j,i),mem_univ _,he⟩))
    rw [hz, finrank_bot]

/-- A family of entries detecting every commuting matrix bounds the
centralizer character, with multiplicities. -/
theorem centralizer_le_entries {α : Type} [Fintype α] (f : α → Skew ν lam × Skew ν lam)
    (detect : ∀ M : Matrix (Skew ν lam) (Skew ν lam) ℂ,
      (∀ d, M * skewMat ν lam d = skewMat ν lam d * M) →
      (∀ i, M (f i).2 (f i).1 = 0) → M = 0) :
    centralizer ν lam a ≤ univ.val.map (fun i => entry a (f i).1 (f i).2) := by
  rw [Multiset.le_iff_count]
  intro v
  rw [count_centralizer]
  let w := fun i => entry a (f i).1 (f i).2
  let S := {i // w i = v}
  let L : commuting ν lam a v →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun M i => M.val (f i.val).2 (f i.val).1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro M h
    apply Subtype.ext
    apply detect M.val M.property.1
    intro i
    by_cases he : w i = v
    · exact congrFun h ⟨i,he⟩
    exact M.property.2 _ _ he
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans_eq ?_
  rw [Module.finrank_pi, Fintype.card_subtype, card, filter_val, Multiset.count_map]
  simp only [w, eq_comm]

/-- Push a nonzero entry forward when the target has a successor. -/
theorem push_entry {M : Matrix (Skew ν lam) (Skew ν lam) ℂ} (d : Dir)
    (hc : M * skewMat ν lam d = skewMat ν lam d * M)
    (i j : Skew ν lam) (hn : M j i ≠ 0)
    (hj : step d j.val ∈ lam.cells \ ν.cells) :
    ∃ i' j' : Skew ν lam, i'.val = step d i.val ∧ j'.val = step d j.val ∧ M j' i' ≠ 0 := by
  let k : Skew ν lam := ⟨_,hj⟩
  have he := congrArg (fun N : Matrix _ _ ℂ => N k i) hc
  simp only [Onto.skewMat_eq, Onto.shift_mul d M k j rfl, Onto.mul_shift] at he
  split at he
  next h => exact ⟨⟨_,h⟩,k,rfl,rfl,he.symm ▸ hn⟩
  next => exact (hn he.symm).elim

/-- Pull a nonzero entry backward when the source has a predecessor. -/
theorem pull_entry {M : Matrix (Skew ν lam) (Skew ν lam) ℂ} (d : Dir)
    (hc : M * skewMat ν lam d = skewMat ν lam d * M)
    (i j i' : Skew ν lam) (hn : M j i ≠ 0) (hi : i.val = step d i'.val) :
    ∃ j' : Skew ν lam, j.val = step d j'.val ∧ M j' i' ≠ 0 := by
  have he : (M * skewMat ν lam d) j i' = M j i := by
    rw [Onto.skewMat_eq, Onto.mul_shift]
    split
    next h => rw [show (⟨_,h⟩ : Skew ν lam) = i from Subtype.ext hi.symm]
    next h => exact (h (hi ▸ i.property)).elim
  rw [hc, Matrix.mul_apply] at he
  by_contra! h
  apply hn
  rw [← he]
  apply sum_eq_zero
  intro k _
  by_cases hk : j.val = step d k.val
  · simp [h k hk]
  simp [skewMat,hk]

/-- The row bounds for skew cells. -/
theorem row_bounds (i : Skew ν lam) :
    ν.rowLen i.val.1 ≤ i.val.2 ∧ i.val.2 < lam.rowLen i.val.1 := by
  have h := mem_sdiff.mp i.property
  exact ⟨le_of_not_gt fun e => h.2 (mem_iff_lt_rowLen.mpr e),mem_iff_lt_rowLen.mp h.1⟩

/-- Endpoints in the mixed hook argument, ordered as source and target. -/
def HookEnd (p : Skew ν lam × Skew ν lam) : Prop :=
  if p.1.val.2 ≤ p.2.val.2 then
    p.2.val.2 + 1 = lam.rowLen p.2.val.1 ∧ p.1.val.1 = ν.colLen p.1.val.2
  else p.2.val.1 + 1 = lam.colLen p.2.val.2 ∧ p.1.val.2 = ν.rowLen p.1.val.1

/-- The simultaneous shifts preserve the column difference. For nonnegative
difference maximize column minus row, otherwise maximize row minus column. -/
theorem hook_detect (M : Matrix (Skew ν lam) (Skew ν lam) ℂ)
    (hc : ∀ d, M * skewMat ν lam d = skewMat ν lam d * M)
    (hz : ∀ p : {p : Skew ν lam × Skew ν lam // HookEnd p}, M p.val.2 p.val.1 = 0) :
    M = 0 := by
  by_contra hn
  let s := univ.filter fun p : Skew ν lam × Skew ν lam => M p.2 p.1 ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    apply hn
    ext j i
    exact of_not_not fun e => h ⟨(i,j), mem_filter.mpr ⟨mem_univ _,e⟩⟩
  let score := fun p : Skew ν lam × Skew ν lam =>
    if p.1.val.2 ≤ p.2.val.2 then (p.1.val.2 : ℤ) - p.1.val.1
      else (p.1.val.1 : ℤ) - p.1.val.2
  obtain ⟨⟨i,j⟩,hp,hmax⟩ := exists_max_image s score hs
  have h : M j i ≠ 0 := (mem_filter.mp hp).2
  have hm (u v : Skew ν lam) (hu : M v u ≠ 0) : score (u,v) ≤ score (i,j) :=
    hmax _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
  apply h
  refine hz ⟨(i,j),?_⟩
  have ir := row_bounds i
  have jr := row_bounds j
  have ic := bounds i
  have jc := bounds j
  simp only [HookEnd]
  split
  · constructor
    · by_contra e
      have he : step .x j.val ∈ lam.cells \ ν.cells := by
        simp only [step,mem_sdiff,mem_cells,mem_iff_lt_rowLen]; omega
      obtain ⟨u,v,hu,hv,hne⟩ := push_entry _ (hc .x) i j h he
      have hh := hm u v hne
      simp only [score,hu,hv,step] at hh
      split_ifs at hh <;> omega
    · by_contra e
      let u : Skew ν lam := ⟨(i.val.1-1,i.val.2),by
        simp only [mem_sdiff,mem_cells,mem_iff_lt_colLen]; omega⟩
      obtain ⟨v,hv,hne⟩ := pull_entry _ (hc .y) i j u h
        (Prod.ext (by simp only [step,u]; omega) rfl)
      have hh := hm u v hne
      have h₁ := congrArg Prod.fst hv
      have h₂ := congrArg Prod.snd hv
      simp only [score,step,u] at hh h₁ h₂
      split_ifs at hh <;> omega
  · constructor
    · by_contra e
      have he : step .y j.val ∈ lam.cells \ ν.cells := by
        simp only [step,mem_sdiff,mem_cells,mem_iff_lt_colLen]; omega
      obtain ⟨u,v,hu,hv,hne⟩ := push_entry _ (hc .y) i j h he
      have hh := hm u v hne
      simp only [score,hu,hv,step] at hh
      split_ifs at hh; omega
    · by_contra e
      let u : Skew ν lam := ⟨(i.val.1,i.val.2-1),by
        simp only [mem_sdiff,mem_cells,mem_iff_lt_rowLen]; omega⟩
      obtain ⟨v,hv,hne⟩ := pull_entry _ (hc .x) i j u h
        (Prod.ext rfl (by simp only [step,u]; omega))
      have hh := hm u v hne
      have h₁ := congrArg Prod.fst hv
      have h₂ := congrArg Prod.snd hv
      simp only [score,step,u] at hh h₁ h₂
      split_ifs at hh <;> omega

/-- An injection of slots preserving weights implies multiset inclusion. -/
theorem slots_le {α β G : Type} [Fintype α] [Fintype β] (u : α → G) (v : β → G)
    (f : α → β) (hi : Function.Injective f) (h : ∀ i, u i = v (f i)) :
    univ.val.map u ≤ univ.val.map v := by
  let e : α ↪ β := ⟨f,hi⟩
  have ht : (univ.map e).val ≤ (univ : Finset β).val := Finset.val_le_iff.mpr (subset_univ _)
  rw [show u = v ∘ e from funext h, ← Multiset.map_map]
  exact Multiset.map_le_map ht

/-- Forget the component labels after twisting the dual by the area character. -/
def dualPlane (v : Label ι) : Weight := wt2 1 1 - v.1

/-- Each endpoint determines a different mixed hook with the dual weight. -/
theorem centralizer_le_mixed (ν lam : YoungDiagram) (a : Fin (growingColumns ν lam) → ι → ℤ) :
    (centralizer ν lam a).map dualPlane ≤ mixedWeights ν lam := by
  let P := {p : Skew ν lam × Skew ν lam // HookEnd p}
  let f : P → lam.cells ⊕ ν.cells := fun p =>
    if h : p.val.1.val.2 ≤ p.val.2.val.2 then
      .inl ⟨(p.val.2.val.1,p.val.1.val.2),mem_iff_lt_rowLen.mpr
        (h.trans_lt (row_bounds p.val.2).2)⟩
    else .inr ⟨(p.val.1.val.1,p.val.2.val.2),mem_iff_lt_rowLen.mpr (by
      have he := p.property
      simp only [HookEnd,h,↓reduceIte] at he
      omega)⟩
  have hi : Function.Injective f := by
    rintro ⟨⟨i,j⟩,h⟩ ⟨⟨u,v⟩,k⟩ he
    simp only [f,HookEnd] at h k he
    split_ifs at h k he <;> simp only [Sum.inl.injEq,Sum.inr.injEq,
      Subtype.mk.injEq,Prod.mk.injEq] at he
    all_goals
      obtain ⟨h₁,h₂⟩ := he
      rw [h₁,h₂] at h
      apply Subtype.ext
      change (i,j) = (u,v)
      simp only [Subtype.ext_iff,Prod.ext_iff]
      omega
  let w : lam.cells ⊕ ν.cells → Weight := Sum.elim
    (fun c => wt2 ((lam.arm c.val : ℤ) + 1) ((c.val.1 : ℤ) + 1 - ν.colLen c.val.2))
    (fun c => wt2 (-(ν.arm c.val : ℤ)) ((lam.colLen c.val.2 : ℤ) - c.val.1))
  have hw : univ.val.map w = mixedWeights ν lam := by
    rw [TSProof.univ_val_map_sumElim]
    unfold mixedWeights
    congr 1
    · exact Multiset.attach_map_val' lam.cells.val
        (fun c => wt2 ((lam.arm c : ℤ) + 1) ((c.1 : ℤ) + 1 - ν.colLen c.2))
    · exact Multiset.attach_map_val' ν.cells.val
        (fun c => wt2 (-(ν.arm c : ℤ)) ((lam.colLen c.2 : ℤ) - c.1))
  refine (Multiset.map_le_map (centralizer_le_entries (ν := ν) (lam := lam)
    (a := a) (fun p : P => p.val) hook_detect)).trans ?_
  rw [← hw, Multiset.map_map]
  apply slots_le _ _ f hi
  rintro ⟨⟨i,j⟩,h⟩
  change dualPlane (entry a i j) = _
  simp only [dualPlane,entry,f,HookEnd,w,cellWt,wt2,arm] at h ⊢
  split_ifs at h ⊢ <;> simp only [Sum.elim_inl,Sum.elim_inr]
  all_goals
    ext b
    cases b <;> simp <;> omega


/-- A bottom source can map only to the top part of the target with
length at most the source height. -/
def ChainEnd (p : Skew ν lam × Skew ν lam) : Prop :=
  p.1.val.1 = ν.colLen p.1.val.2 ∧
    lam.colLen p.2.val.2 - p.2.val.1 ≤ lam.colLen p.1.val.2 - p.1.val.1

/-- Moving up the two chains proves the length restriction on an entry. -/
theorem length_bound (M : Matrix (Skew ν lam) (Skew ν lam) ℂ)
    (hc : M * skewMat ν lam .y = skewMat ν lam .y * M)
    (i j : Skew ν lam) (h : M j i ≠ 0) :
    lam.colLen j.val.2 - j.val.1 ≤ lam.colLen i.val.2 - i.val.1 := by
  have aux (n : ℕ) (a b : Skew ν lam) (hn : lam.colLen a.val.2 - a.val.1 = n)
      (he : M b a ≠ 0) : lam.colLen b.val.2 - b.val.1 ≤ n := by
    induction n generalizing a b with
    | zero => have := bounds a; omega
    | succ n ih =>
      by_contra hh
      have := bounds b
      obtain ⟨u,v,hu,hv,hne⟩ := push_entry .y hc a b he (by
        simp only [step,mem_sdiff,mem_cells,mem_iff_lt_colLen]; omega)
      have e := ih u v (by rw [hu]; simp only [step]; omega) hne
      rw [hv] at e
      simp only [step] at e
      omega
  exact aux _ i j rfl h

/-- Reading the allowed bottom-to-top entries detects all vertical
chain maps. -/
theorem chain_detect (M : Matrix (Skew ν lam) (Skew ν lam) ℂ)
    (hc : ∀ d, M * skewMat ν lam d = skewMat ν lam d * M)
    (hz : ∀ p : {p : Skew ν lam × Skew ν lam // ChainEnd p}, M p.val.2 p.val.1 = 0) :
    M = 0 := by
  have aux (n : ℕ) (i j : Skew ν lam) (hn : i.val.1 = n) : M j i = 0 := by
    induction n using Nat.strong_induction_on generalizing i j with
    | h n ih =>
      by_contra h
      by_cases he : i.val.1 = ν.colLen i.val.2
      · exact h (hz ⟨(i,j),he,length_bound M (hc .y) i j h⟩)
      have := bounds i
      let u : Skew ν lam := ⟨(i.val.1-1,i.val.2),by
        simp only [mem_sdiff,mem_cells,mem_iff_lt_colLen]; omega⟩
      obtain ⟨v,_,hne⟩ := pull_entry _ (hc .y) i j u h
        (Prod.ext (by simp only [step,u]; omega) rfl)
      exact hne (ih (i.val.1-1) (by omega) u v rfl)
  ext j i
  exact aux _ i j rfl

end MacdonaldFlow.Component
