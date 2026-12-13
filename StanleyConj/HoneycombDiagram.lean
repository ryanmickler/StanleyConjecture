import StanleyConj.HoneycombBasis

/-!
# The greedy Stanley diagram

This is the choice of boxes in `notes/stanley_8_5/canonical_diagram/canonical_diagram.md`
(6d4d077, §The formula). The count theorem uses only the tree. The
product comparison also needs the identification of the row codimensions
with the tangent dimensions. We give the exact criterion in both directions.
-/

noncomputable section

namespace UnionCorr.StanleySmooth.Honeycomb

open Module SymFun StanleySum StanleySum.Aux StanleyDiagram YoungDiagram

open scoped Classical

variable {n : ℕ} {T : Triple} (K : Type) [Field K]

section Greedy

variable {ι κ : Type} [LinearOrder κ]

/-- The row at x contributes a new direction modulo H and the rows of
the earlier labels in S. -/
def increases (H : Submodule K (Rows K n)) (v : ι → Rows K n)
    (key : ι → κ) (S : Finset ι) (x : ι) : Prop :=
  v x ∉ withRows K H v (S.filter fun y => key y < key x)

/-- Scanning a finite family in any strict order counts the dimension
gained on adjoining the row vectors to H. -/
theorem greedy_rank (H : Submodule K (Rows K n)) (v : ι → Rows K n)
    (key : ι → κ) (inj : Function.Injective key) (S : Finset ι) :
    (S.filter (increases K H v key S)).card + finrank K H =
      finrank K (withRows K H v S) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | hs
    · subst S
      rw [withRows, Finset.coe_empty, Set.image_empty, Submodule.span_empty, sup_bot_eq]
      simp
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image key hs
    let R := S.erase x
    have hxR : x ∉ R := Finset.notMem_erase _ _
    have hsub : R ⊂ S := Finset.erase_ssubset hx
    have hrec := ih R hsub
    have hprev : (S.filter fun y => key y < key x) = R := by
      ext y
      simp only [R, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨fun he => (ne_of_lt h.2) (congrArg key he),h.1⟩,
        fun h => ⟨h.2, lt_of_le_of_ne (hmax y h.2) (fun he => h.1 (inj he))⟩⟩
    have hold : R.filter (increases K H v key S) = R.filter (increases K H v key R) := by
      apply Finset.filter_congr
      intro y hy
      have hlt := (Finset.mem_filter.mp (hprev.symm ▸ hy :
        y ∈ S.filter fun z => key z < key x)).2
      have he : (S.filter fun z => key z < key y) = R.filter fun z => key z < key y := by
        ext z
        rw [← hprev]
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨⟨h.1,lt_trans h.2 hlt⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
      simp only [increases, he]
    have hS : insert x R = S := Finset.insert_erase hx
    have hspan : withRows K H v S = withRows K H v R ⊔ Submodule.span K {v x} := by
      conv_lhs => rw [← hS]
      rw [withRows, withRows, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert]
      ac_rfl
    rw [hspan]
    have hf : S.filter (increases K H v key S) =
        (insert x R).filter (increases K H v key S) := congrArg (Finset.filter _) hS.symm
    rw [hf]
    rw [Finset.filter_insert, hold]
    have he : increases K H v key S x ↔ v x ∉ withRows K H v R := by
      rw [increases, hprev]
    by_cases hv : v x ∈ withRows K H v R
    · rw [if_neg (mt he.mp (not_not.mpr hv)), sup_eq_left.mpr
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))]
      exact hrec
    · rw [if_pos (he.mpr hv), Finset.card_insert_of_notMem
        (fun h => hxR (Finset.mem_filter.mp h).1), Submodule.finrank_sup_span_singleton hv]
      omega

end Greedy

/-- The fixed scan order is first input, second input, output, with
rows numbered from the bottom and columns from the left in French notation. -/
def boxKey {T : Triple} : Cells T → Lex (ℕ × Lex (ℕ × ℕ))
  | .inl c => toLex (0, toLex c.val)
  | .inr (.inl c) => toLex (1, toLex c.val)
  | .inr (.inr c) => toLex (2, toLex c.val)

/-- The scan order distinguishes labelled boxes, even for identical shapes. -/
theorem boxKey_injective (T : Triple) : Function.Injective (boxKey (T := T)) := by
  intro x y h
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    simp [boxKey] at h ⊢ <;> exact h

/-- A box is effectively lower precisely when its row increases the
span in its own arm and leg class modulo the computed relations. -/
def isLower (t : Tree n T) (b : Cells T) : Prop :=
  let p := boxAL b
  increases K (relations K t p.1 p.2) (boxVector K n (T := T))
    (boxKey (T := T)) (boxes T p.1 p.2) b

/-- Physical diagram of a split tree. The upper set supplied to diagOf
consists of the complementary choices, so the output labels are flipped. -/
def diagram (t : Tree n T) : StanleyDiagram T.μ T.ν T.lam :=
  diagOf (Finset.univ.filter fun b : Cells T => ¬isLower K t b)

/-- Reading the diagram as a hook product recovers the chosen lower labels. -/
theorem lower_iff (t : Tree n T) (b : Cells T) :
    boxState (diagram K t) b = .L ↔ isLower K t b := by
  rw [diagram, boxState_diagOf]
  by_cases h : isLower K t b <;> simp [h]

/-- For each class the number of effective lower choices equals the
codimension of the recursively computed relations in the kept space.
This calculation includes empty classes and arbitrary finite split trees. -/
theorem armLegCount_lower (t : Tree n T) (p : ℕ × ℕ) :
    armLegCount (diagram K t) p .L = lower K t p.1 p.2 := by
  let H := relations K t p.1 p.2
  let v := boxVector K n (T := T)
  let key := boxKey (T := T)
  let S := boxes T p.1 p.2
  have he : (Finset.univ.filter fun b : Cells T =>
      boxAL b = p ∧ boxState (diagram K t) b = .L) = S.filter (increases K H v key S) := by
    ext b
    simp only [S, boxes, Finset.mem_filter, Finset.mem_univ, true_and, lower_iff,
      Prod.mk.eta, isLower]
    by_cases h : boxAL b = p
    · simp [h, H, v, key]
    · simp [h]
  have hr := greedy_rank K H v key (boxKey_injective T) S
  rw [show withRows K H v S = _ from span_boxes K t p.1 p.2] at hr
  rw [armLegCount, he, lower, ← hr, Nat.add_sub_cancel]

/-- Effective upper choices are the remaining boxes of the class. -/
theorem armLegCount_upper (t : Tree n T) (p : ℕ × ℕ) :
    armLegCount (diagram K t) p .U = armLegTotal T.μ T.ν T.lam p - lower K t p.1 p.2 := by
  rw [← armLegCount_add (diagram K t), armLegCount_lower, Nat.add_sub_cancel]

/-- The common product assertion for a physical labelling. -/
def Common (T : Triple) (D : StanleyDiagram T.μ T.ν T.lam) : Prop :=
  weight D = 0 ∧
    (∀ P, IsJackP jackAlpha P → jackPair jackAlpha P T.μ T.ν T.lam = value (jackHook jackAlpha) D) ∧
    (∀ Q, IsMacdonaldP macQ macT Q →
      macPair macQ macT Q T.μ T.ν T.lam = value (macHook macQ macT) D)

/-- The only comparison needed by the product theorem is the dimension at
each positive first weight. Necessity uses Macdonald uniqueness. -/
theorem common_iff_tangent_rank (t : Tree n T) :
    Common T (diagram K t) ↔
      ∀ p : ℕ × ℕ, lower K t p.1 p.2 = finrank ℂ (lowerPiece T.μ T.ν T.lam p) := by
  have hc : lrCoeff T.μ T.ν T.lam = 1 := t.one
  constructor
  · intro h p
    rw [← armLegCount_lower, ((canonical_arm_leg_counts hc).2 _).mpr h,
      lower_count_eq_finrank hc]
  · intro h
    exact common_of_lower_count hc _ fun p => (armLegCount_lower K t p).trans (h p)

end UnionCorr.StanleySmooth.Honeycomb
end
