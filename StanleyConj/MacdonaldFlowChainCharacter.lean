import StanleyConj.MacdonaldFlowCentralizer

/-!
# The character of vertical chains

The level and commutator calculations for §4 of
`notes/geometric_symmetries/component_twists/equivariant_polytope_sum.md`
(19 December 2026). The two column indices keep their component labels.
-/

noncomputable section
open Finset Geo UnionCorr UnionCorr.Window YoungDiagram
open MacdonaldFlow.Cone MacdonaldFlow.Cone.Generators

namespace MacdonaldFlow.Component
open Classical

variable {ν lam : YoungDiagram} {ι : Type} (a : Fin (growingColumns ν lam) → ι → ℤ)

local notation "Col" => Fin (growingColumns ν lam)

/-- The level p in the rectangle indexed by i and j. -/
def site (ij : Col × Col) (p : ℕ) : Label ι :=
  (wt2 (1 + (column ν lam ij.1 : ℤ) - column ν lam ij.2)
    ((ν.colLen (column ν lam ij.1) : ℤ) - lam.colLen (column ν lam ij.2) + 1 + p),
    a ij.1 - a ij.2)

/-- Number of chain maps between two columns. -/
def depth (ij : Col × Col) := min (height ν lam ij.1) (height ν lam ij.2)

/-- Expand a multiset character as a sum of singletons. -/
theorem slots_sum {α β : Type} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ i ∈ s, ({f i} : Multiset β) := by
  exact (Multiset.sum_map_singleton (s.val.map f)).symm.trans (by rw [Multiset.map_map]; rfl)

/-- Expand the selected levels column by column. -/
theorem levels_sum (lo hi : ℕ → ℕ) :
    levels ν lam a lo hi =
    ∑ ij : Col × Col, ∑ p ∈ Ico (lo (depth ij)) (hi (depth ij)),
      ({site a ij p} : Multiset _) := by
  simp_rw [← slots_sum (Ico _ _)]
  rfl

/-- Index the full vertical centralizer by column pairs and distances from the top. -/
theorem levels_slots :
    levels ν lam a (fun _ => 0) id =
    univ.val.map (fun t : Σ ij : Col × Col, Fin (depth ij) => site a t.1 t.2) := by
  rw [levels_sum, slots_sum, Fintype.sum_sigma]
  simp only [id_eq,Nat.Ico_zero_eq_range]
  exact sum_congr rfl fun ij _ => (Fin.sum_univ_eq_sum_range
    (fun p => ({site a ij p} : Multiset _)) _).symm

/-- The simultaneous centralizer embeds weight by weight into the vertical one. -/
theorem centralizer_le_vertical :
    centralizer ν lam a ≤ (levels ν lam a (fun _ => 0) id).map
      (fun v => (v.1 - wt2 1 0, v.2)) := by
  let P := {p : Skew ν lam × Skew ν lam // ChainEnd p}
  let f : P → Σ ij : Col × Col, Fin (depth ij) := fun p =>
    ⟨(index p.val.1,index p.val.2),⟨lam.colLen p.val.2.val.2 - 1 - p.val.2.val.1,by
      have h := p.property
      have h₁ := bounds p.val.1
      have h₂ := bounds p.val.2
      simp only [ChainEnd,depth,height,column_index] at h ⊢
      omega⟩⟩
  have hi : Function.Injective f := by
    intro p q h
    have h₁ := congrArg (fun t => column ν lam t.1.1) h
    have h₂ := congrArg (fun t => column ν lam t.1.2) h
    have h₃ := congrArg (fun t => t.2.val) h
    simp only [f,column_index] at h₁ h₂ h₃
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ h₁)) (Subtype.ext (Prod.ext ?_ h₂)))
    · exact p.property.1.trans ((congrArg ν.colLen h₁).trans q.property.1.symm)
    · have hp := (bounds p.val.2).2
      have hq := (bounds q.val.2).2
      rw [h₂] at h₃ hp
      omega
  refine (centralizer_le_entries (fun p : P => p.val) chain_detect).trans ?_
  rw [levels_slots,Multiset.map_map]
  apply slots_le _ _ f hi
  intro p
  refine Prod.ext ?_ rfl
  have h := p.property.1
  have he := (bounds p.val.2).2
  simp only [Function.comp_apply,f,site,entry,column_index,cellWt,wt2]
  ext b
  cases b <;> simp <;> omega

/-- Two initial segments differ by exactly the two half-open remainders. -/
theorem level_split {M : Type} [AddCommMonoid M] (f : ℕ → M) (s k : ℕ) :
    (∑ p ∈ range s, f p) + ∑ p ∈ Ico s k, f p =
    (∑ p ∈ range k, f p) + ∑ p ∈ Ico k s, f p := by
  rcases le_total s k with h|h
  · rw [sum_range_add_sum_Ico f h,Ico_eq_empty_of_le h,sum_empty,add_zero]
  · rw [sum_range_add_sum_Ico f h,Ico_eq_empty_of_le h,sum_empty,add_zero]

/-- The direct slots plus high levels equal the chain levels plus missing slots. -/
theorem direct_levels (s : ℕ) :
    univ.val.map (fun p : Col × Col × Fin s => (directWeight ν lam p, a p.2.1 - a p.1)) +
      levels ν lam a (fun _ => s) id =
      levels ν lam a (fun _ => 0) id + levels ν lam a id (fun _ => s) := by
  have he : univ.val.map (fun p : Col × Col × Fin s =>
      (directWeight ν lam p, a p.2.1 - a p.1)) =
      ∑ ij : Col × Col, ∑ p ∈ range s, ({site a ij p} : Multiset _) := by
    rw [slots_sum,Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      Fin.sum_univ_eq_sum_range (fun p => ({site a (i,j) p} : Multiset _)) _
  rw [he, levels_sum,levels_sum,levels_sum,← sum_add_distrib,← sum_add_distrib]
  simp only [id_eq,Nat.Ico_zero_eq_range]
  exact sum_congr rfl fun ij _ => level_split _ _ _

/-- Telescope a rectangular sum along the longer side. -/
theorem rectangle {M : Type} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, f (i+j)) +
      ∑ p ∈ range (min m n), f (max m n+p) =
    (∑ i ∈ range m, ∑ j ∈ range n, f (i+j+1)) +
      ∑ p ∈ range (min m n), f p := by
  have aux (k l : ℕ) : (∑ i ∈ range k, ∑ j ∈ range l, f (i+j)) +
      ∑ p ∈ range k, f (l+p) =
      (∑ i ∈ range k, ∑ j ∈ range l, f (i+j+1)) + ∑ p ∈ range k, f p := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h := (sum_range_succ (fun j => f (i+j)) l).symm.trans
      (sum_range_succ' (fun j => f (i+j)) l)
    simpa only [← add_assoc, add_zero,add_comm l i] using h
  rcases le_total m n with h|h
  · rw [min_eq_left h,max_eq_right h]; exact aux _ _
  · rw [min_eq_right h,max_eq_left h,sum_comm, sum_comm (s := range m)]
    simpa only [add_comm] using aux n m

/-- A chain slot enumerates a skew cell from either end of its column. -/
def chainCell (top : Bool) (i : Col) (p : Fin (height ν lam i)) : Skew ν lam :=
  ⟨(if top then lam.colLen (column ν lam i) - 1 - p.val else
    ν.colLen (column ν lam i) + p.val,column ν lam i), by
    have h := p.isLt
    simp only [height,mem_sdiff,mem_cells,mem_iff_lt_colLen] at h ⊢
    split <;> omega⟩

/-- Chain coordinates recover the column index. -/
theorem index_chainCell (top : Bool) (i : Col) (p : Fin (height ν lam i)) :
    index (chainCell top i p) = i :=
  (column ν lam).injective (column_index _)

/-- Sum over a skew diagram by column and distance from the chosen end. -/
theorem chain_sum {M : Type} [AddCommMonoid M] (top : Bool) (f : Skew ν lam → M) :
    ∑ c, f c = ∑ i : Col, ∑ p, f (chainCell top i p) := by
  let e : (Σ i : Col, Fin (height ν lam i)) ≃ Skew ν lam :=
    { toFun := fun t => chainCell top t.1 t.2
      invFun := fun c => ⟨index c,⟨if top then lam.colLen c.val.2 - 1 - c.val.1
        else c.val.1 - ν.colLen c.val.2,by
          have := bounds c
          rw [height,column_index]; split <;> omega⟩⟩
      left_inv := by
        rintro ⟨i,p⟩
        have h := p.isLt
        unfold height at h
        apply Sigma.ext (index_chainCell top i p)
        apply (Fin.heq_ext_iff (congrArg (height ν lam) (index_chainCell top i p))).mpr
        simp only [chainCell]
        split <;> omega
      right_inv := by
        intro c
        have := bounds c
        apply Subtype.ext
        refine Prod.ext ?_ (column_index c)
        cases top <;> simp only [chainCell,column_index,Bool.false_eq_true,↓reduceIte] <;> omega }
  rw [← Equiv.sum_comp e f,Fintype.sum_sigma]
  rfl

/-- Matrix entries with the specified plane twist, ordered source first. -/
def matrixLabels (d : Weight) : Multiset (Label ι) :=
  univ.val.map fun p : Skew ν lam × Skew ν lam =>
    (d + cellWt p.1.val - cellWt p.2.val, a (index p.1) - a (index p.2))

/-- Matrix entries fill a rectangle of levels, with a unit shift for the commutator. -/
theorem matrix_grid (r : ℕ) :
    matrixLabels a (wt2 1 r) = ∑ ij : Col × Col,
      ∑ i ∈ range (height ν lam ij.1), ∑ j ∈ range (height ν lam ij.2),
        ({site a ij (i+j+r)} : Multiset _) := by
  rw [matrixLabels,slots_sum,Fintype.sum_prod_type,chain_sum false,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [chain_sum true]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [index_chainCell,Multiset.singleton_inj,site,Prod.mk.injEq,and_true]
  have h := q.isLt
  unfold height at h
  ext b
  cases b <;> simp [chainCell,cellWt,wt2]; omega

/-- Twisted dual on plane and component labels. -/
def areaDual (v : Label ι) : Label ι := (wt2 1 1 - v.1,-v.2)

/-- Twisted duality reverses the chain levels and exchanges columns. -/
theorem upper_levels :
    ((levels ν lam a (fun _ => 0) id).map (fun v => (v.1 - wt2 1 0,v.2))).map areaDual =
    ∑ ij : Col × Col, ∑ p ∈ range (depth ij),
      ({site a ij (max (height ν lam ij.1) (height ν lam ij.2)+p)} : Multiset _) := by
  rw [levels_slots,Multiset.map_map,Multiset.map_map,slots_sum,Fintype.sum_sigma]
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  rintro ⟨i,j⟩
  simp only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,depth,min_comm (height ν lam j)]
  rw [← sum_range_reflect]
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply,areaDual,site,Multiset.singleton_inj,Prod.mk.injEq,neg_sub,Prod.fst_swap,Prod.snd_swap,and_true]
  have h := p.isLt
  simp only [height] at h ⊢
  ext b
  cases b <;> simp [wt2] <;> omega

/-- The commutator character and the horizontal entries differ by the
two ends of the vertical chains, with full component labels. -/
theorem trace_levels :
    matrixLabels a (wt2 1 0) +
        ((levels ν lam a (fun _ => 0) id).map (fun v => (v.1 - wt2 1 0,v.2))).map areaDual =
      matrixLabels a (wt2 1 1) + levels ν lam a (fun _ => 0) id := by
  have g := matrix_grid a 0; have h := matrix_grid a 1
  simp only [Nat.cast_zero,Nat.cast_one] at g h
  rw [upper_levels,g,h,levels_sum,
    ← sum_add_distrib,← sum_add_distrib]
  simp only [id_eq,Nat.Ico_zero_eq_range,Nat.add_zero]
  exact sum_congr rfl fun ij _ => rectangle (fun p => ({site a ij p} : Multiset _)) _ _

end MacdonaldFlow.Component
