import StanleyConj.HookRibbonPath
import StanleyConj.MixedDifferenceHooks

/-!
# The outside hooks of a double Pieri path

Let `λ/ν` be a skew diagram without squares, with `p` ribbon components. The factor `pathBase ν λ`
of the path formula (`HookRibbonPath`) does not depend on the intermediate diagram. Multiplied by
the lower hooks of `ν` and the upper hooks of `λ` it becomes a product with exactly one Macdonald
hook for every cell of `ν` and every cell of `λ` (`macC_mul_pathBase`).

The hooks at `p²` of these cells form the unit factor of the active factor. For a top row `b` and
a bottom row `e` they are at `(e, ν_b)` in `λ` if `e ≤ b`, and at `(b, λ_e - 1)` in `ν` if
`b < e`. With the nodes `X_b = q^{-ν_b} t^b` and `Y_e = q^{-λ_e} t^e` they are `1 - X_b/Y_e` and
`1 - Y_e/X_b`. The other hooks form the outside factor `outer ν λ`. It is a product of
`|λ| + |ν| - p²` binomials `1 - q^u t^v` with `u, v ≥ 0`, so it has a hook expansion of that order
(`outer_hasHookExpansion`).

This replaces the factors `E`, `W` and `C` of §3 of Codex's `bdd_hook_ribbons.md` (12 December
2026, `52e4bc7`). The description by cells was written by Claude on 23 December 2026. It is ours
and unpublished.
-/

open YoungDiagram Finset UnionCorr.Hook21Mac

noncomputable section

namespace SymFun.HookRibbon

variable {ν ρ lam : YoungDiagram}

section Defs

variable (ν lam : YoungDiagram)

/-- The cells of `λ` whose upper hook is replaced by the lower hook. -/
def OutMark (i c : ℕ) : Prop :=
  c ∈ linkCols ν lam ∨ (c ∈ firstCols ν lam ∧ i ∉ actRows ν lam)

/-- The cells of `ν` whose lower hook is replaced by the upper hook. -/
def InMark (i c : ℕ) : Prop :=
  (i ∈ actRows ν lam ∧ c + 1 ∈ linkCols ν lam) ∨ (i ∉ actRows ν lam ∧ c ∈ actCols ν lam)

instance (i c : ℕ) : Decidable (OutMark ν lam i c) := by unfold OutMark; infer_instance
instance (i c : ℕ) : Decidable (InMark ν lam i c) := by unfold InMark; infer_instance

/-- The hook at a cell of `λ` in the product independent of the path. -/
def outHook (s : ℕ × ℕ) : QQt :=
  if OutMark ν lam s.1 s.2 then macLower macQ macT lam s else macUpper macQ macT lam s

/-- The hook at a cell of `ν` in the product independent of the path. -/
def inHook (s : ℕ × ℕ) : QQt :=
  if InMark ν lam s.1 s.2 then macUpper macQ macT ν s else macLower macQ macT ν s

/-- The cells of `λ` at a bottom row and the first column of a component not below that row. -/
def outGrid : Finset (ℕ × ℕ) :=
  ((tops ν lam ×ˢ bots ν lam).filter fun x => x.2 ≤ x.1).image fun x => (x.2, ν.rowLen x.1)

/-- The cells of `ν` at a top row and the last column of a component above that row. -/
def inGrid : Finset (ℕ × ℕ) :=
  ((tops ν lam ×ˢ bots ν lam).filter fun x => ¬ x.2 ≤ x.1).image fun x =>
    (x.1, lam.rowLen x.2 - 1)

/-- **The outside factor**: the hooks independent of the path at the cells outside the grid. -/
def outer : QQt :=
  (∏ s ∈ lam.cells \ outGrid ν lam, outHook ν lam s) *
    ∏ s ∈ ν.cells \ inGrid ν lam, inHook ν lam s

/-- The node `X_b = q^{-ν_b} t^b` of the first cell of the component with top row `b`. -/
def topNode (b : ℕ) : QQt := (macQ ^ ν.rowLen b)⁻¹ * macT ^ b

/-- The node `Y_e = q^{-λ_e} t^e` of the last cell of the component with bottom row `e`. -/
def botNode (e : ℕ) : QQt := (macQ ^ lam.rowLen e)⁻¹ * macT ^ e

/-- The product of the `p²` hooks of the grid, in terms of the nodes. -/
def gridUnit : QQt :=
  ∏ x ∈ tops ν lam ×ˢ bots ν lam,
    if x.2 ≤ x.1 then 1 - topNode ν x.1 / botNode lam x.2 else 1 - botNode lam x.2 / topNode ν x.1

end Defs

/-- Lower and upper hooks are nonzero. -/
theorem macUpper_ne (σ : YoungDiagram) (s : ℕ × ℕ) : macUpper macQ macT σ s ≠ 0 :=
  one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))

/-- Lower and upper hooks are nonzero. -/
theorem macLower_ne (σ : YoungDiagram) (s : ℕ × ℕ) : macLower macQ macT σ s ≠ 0 :=
  one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero _))

/-- At a cell the ratio `b` is the lower hook divided by the upper hook. -/
theorem bx_of_mem {σ : YoungDiagram} {s : ℕ × ℕ} (h : s ∈ σ) :
    bx σ s.1 s.2 = macLower macQ macT σ s / macUpper macQ macT σ s := MacDual.macBox_eq h

/-- The part of `pathBase` at `λ` as a product over the cells of `λ`. -/
private theorem out_part :
    (∏ c ∈ linkCols ν lam, ∏ i ∈ range lam.length, bx lam i c) *
        (∏ c ∈ firstCols ν lam, ∏ i ∈ range lam.length,
          if i ∈ actRows ν lam then 1 else bx lam i c) =
      ∏ s ∈ lam.cells, if OutMark ν lam s.1 s.2 then bx lam s.1 s.2 else 1 := by
  rw [prod_cells_eq le_rfl fun i c => if OutMark ν lam i c then bx lam i c else 1]
  · have hs : ∏ c ∈ range (lam.rowLen 0), ∏ i ∈ range lam.length,
          (if OutMark ν lam i c then bx lam i c else 1) =
        ∏ c ∈ actCols ν lam, ∏ i ∈ range lam.length,
          if OutMark ν lam i c then bx lam i c else 1 := by
      refine (prod_subset (filter_subset _ _) fun c _ hc => prod_eq_one fun i _ => ?_).symm
      replace hc : c ∉ actCols ν lam := hc
      rw [actCols_eq, mem_union, not_or] at hc
      exact ite_eq_right fun hm => hm.elim hc.1 fun hm => hc.2 hm.1
    rw [hs, actCols_eq, prod_union disjoint_link_first]
    congr 1
    · exact prod_congr rfl fun c hc => prod_congr rfl fun i _ => (ite_eq_left (Or.inl hc)).symm
    · refine prod_congr rfl fun c hc => prod_congr rfl fun i _ => ?_
      have hl : c ∉ linkCols ν lam := disjoint_right.mp disjoint_link_first hc
      by_cases ha : i ∈ actRows ν lam
      · rw [ite_eq_left ha, ite_eq_right fun hm => hm.elim hl fun hm => hm.2 ha]
      · rw [ite_eq_right ha]
        exact (ite_eq_left (show OutMark ν lam i c from Or.inr ⟨hc, ha⟩)).symm
  · intro i c hc
    split_ifs
    · exact bx_of_le hc
    · rfl

/-- The part of `pathBase` at `ν` as a product over the cells of `ν`. In an active row the linked
columns have been shifted to the left by one. -/
private theorem in_part (h : ν ≤ lam) :
    (∏ c ∈ linkCols ν lam, ∏ i ∈ range lam.length,
          if i ∈ actRows ν lam then bx ν i (c - 1) else bx ν i c) *
        (∏ c ∈ firstCols ν lam, ∏ i ∈ range lam.length,
          if i ∈ actRows ν lam then 1 else bx ν i c) =
      ∏ s ∈ ν.cells, if InMark ν lam s.1 s.2 then bx ν s.1 s.2 else 1 := by
  rw [prod_cells_eq h fun i c => if InMark ν lam i c then bx ν i c else 1]
  · rw [prod_comm (s := linkCols ν lam), prod_comm (s := firstCols ν lam), ← prod_mul_distrib,
      prod_comm (s := range (lam.rowLen 0))]
    refine prod_congr rfl fun i _ => ?_
    have hs : ∏ c ∈ range (lam.rowLen 0), (if InMark ν lam i c then bx ν i c else 1) =
        ∏ c ∈ actCols ν lam, if InMark ν lam i c then bx ν i c else 1 := by
      refine (prod_subset (filter_subset _ _) fun c _ hc => ite_eq_right ?_).symm
      rintro (hm | hm)
      · refine hc (show c ∈ actCols ν lam from ?_)
        rw [actCols_eq_last, mem_union]
        exact Or.inr (mem_image.mpr ⟨c + 1, hm.2, by simp⟩)
      · exact hc hm.2
    rw [hs]
    by_cases ha : i ∈ actRows ν lam
    · simp only [ha, ↓reduceIte, prod_const_one, mul_one]
      rw [actCols_eq_last, prod_union disjoint_last_link, prod_image link_inj]
      have h1 : ∏ c ∈ lastCols ν lam, (if InMark ν lam i c then bx ν i c else 1) = 1 := by
        refine prod_eq_one fun c hc => ite_eq_right ?_
        rintro (hm | hm)
        · exact disjoint_left.mp disjoint_last_link hc (mem_image.mpr ⟨c + 1, hm.2, by simp⟩)
        · exact hm.1 ha
      rw [h1, one_mul]
      refine prod_congr rfl fun c hc => (ite_eq_left (Or.inl ⟨ha, ?_⟩)).symm
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_linkCols.mp hc).1)]
    · simp only [ha, ↓reduceIte]
      rw [actCols_eq, prod_union disjoint_link_first]
      congr 1
      · refine prod_congr rfl fun c hc => (ite_eq_left (Or.inr ⟨ha, ?_⟩)).symm
        rw [actCols_eq]
        exact mem_union_left _ hc
      · refine prod_congr rfl fun c hc => (ite_eq_left (Or.inr ⟨ha, ?_⟩)).symm
        rw [actCols_eq]
        exact mem_union_right _ hc
  · intro i c hc
    split_ifs
    · exact bx_of_le hc
    · rfl

/-- `pathBase` as a quotient of products over the cells of `λ` and of `ν`. -/
theorem pathBase_eq_cells (h : ν ≤ lam) :
    pathBase ν lam = (∏ s ∈ lam.cells, if OutMark ν lam s.1 s.2 then bx lam s.1 s.2 else 1) /
      ∏ s ∈ ν.cells, if InMark ν lam s.1 s.2 then bx ν s.1 s.2 else 1 := by
  rw [← out_part, ← in_part h, mul_div_mul_comm, pathBase, ← prod_div_distrib,
    ← prod_div_distrib]
  simp_rw [← prod_div_distrib]
  congr 1
  refine prod_congr rfl fun c _ => prod_congr rfl fun i _ => ?_
  unfold firstFac
  split_ifs
  · rw [div_one]
  · rfl

/-- **The hooks independent of the path.** The lower hooks of `ν`, the upper hooks of `λ` and the
factor `pathBase` multiply to one hook for each cell of `λ` and each cell of `ν`. -/
theorem macC_mul_pathBase (h : ν ≤ lam) :
    macC macQ macT ν * (∏ s ∈ lam.cells, macUpper macQ macT lam s) * pathBase ν lam =
      (∏ s ∈ lam.cells, outHook ν lam s) * ∏ s ∈ ν.cells, inHook ν lam s := by
  have h1 : ∏ s ∈ lam.cells, outHook ν lam s =
      (∏ s ∈ lam.cells, macUpper macQ macT lam s) *
        ∏ s ∈ lam.cells, if OutMark ν lam s.1 s.2 then bx lam s.1 s.2 else 1 := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun s hs => ?_
    unfold outHook
    split_ifs
    · rw [bx_of_mem ((mem_cells _).mp hs), mul_div_cancel₀ _ (macUpper_ne lam s)]
    · rw [mul_one]
  have h2 : ∏ s ∈ ν.cells, inHook ν lam s =
      macC macQ macT ν / ∏ s ∈ ν.cells, if InMark ν lam s.1 s.2 then bx ν s.1 s.2 else 1 := by
    rw [macC, ← prod_div_distrib]
    refine prod_congr rfl fun s hs => ?_
    unfold inHook
    split_ifs
    · rw [bx_of_mem ((mem_cells _).mp hs), div_div_eq_mul_div,
        mul_div_cancel_left₀ _ (macLower_ne ν s)]
    · rw [div_one]
  rw [h1, h2, pathBase_eq_cells h]
  ring

/-! ### The grid -/

/-- At a bottom row `e` and a top row `b` with `e ≤ b`, the cell `(e, ν_b)` is in `λ`. -/
theorem out_lt {b e : ℕ} (hb : b ∈ tops ν lam) (heb : e ≤ b) :
    ν.rowLen b < lam.rowLen e :=
  (mem_tops.mp hb).1.trans_le (lam.rowLen_anti _ _ heb)

/-- At a bottom row `e` above a top row `b`, the length of row `e` of `λ` is at most `ν_b`. -/
theorem in_le {b e : ℕ} (hb : b ∈ tops ν lam) (heb : b < e) : lam.rowLen e ≤ ν.rowLen b :=
  (lam.rowLen_anti (b + 1) e heb).trans (mem_tops.mp hb).2

/-- The nodes are nonzero. -/
theorem topNode_ne (ν : YoungDiagram) (b : ℕ) : topNode ν b ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ macQ_ne_zero)) (pow_ne_zero _ macT_ne_zero)

/-- The nodes are nonzero. -/
theorem botNode_ne (lam : YoungDiagram) (e : ℕ) : botNode lam e ≠ 0 :=
  mul_ne_zero (inv_ne_zero (pow_ne_zero _ macQ_ne_zero)) (pow_ne_zero _ macT_ne_zero)

/-- A quotient of node monomials with natural exponents. -/
theorem node_div {a b i j : ℕ} (hab : a ≤ b) (hij : j ≤ i) :
    (macQ ^ a)⁻¹ * macT ^ i / ((macQ ^ b)⁻¹ * macT ^ j) = macQ ^ (b - a) * macT ^ (i - j) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, pow_add, pow_add]
  have h1 := pow_ne_zero a macQ_ne_zero
  have h2 := pow_ne_zero u macQ_ne_zero
  have h3 := pow_ne_zero j macT_ne_zero
  field_simp

/-- The ratio `X_b/Y_e` for `e ≤ b`. -/
theorem top_div_bot {b e : ℕ} (hb : b ∈ tops ν lam) (heb : e ≤ b) :
    topNode ν b / botNode lam e = macQ ^ (lam.rowLen e - ν.rowLen b) * macT ^ (b - e) :=
  node_div (out_lt hb heb).le heb

/-- The ratio `Y_e/X_b` for `b < e`. -/
theorem bot_div_top {b e : ℕ} (hb : b ∈ tops ν lam) (heb : b < e) :
    botNode lam e / topNode ν b = macQ ^ (ν.rowLen b - lam.rowLen e) * macT ^ (e - b) :=
  node_div (in_le hb heb) heb.le

/-- The hook of the grid at `(e, ν_b)`. -/
theorem outHook_grid {b e : ℕ} (hb : b ∈ tops ν lam) (he : e ∈ bots ν lam) (heb : e ≤ b) :
    outHook ν lam (e, ν.rowLen b) = 1 - topNode ν b / botNode lam e := by
  have h1 := out_lt hb heb
  have h2 := colLen_first hb
  have hf : ν.rowLen b ∈ firstCols ν lam := mem_image_of_mem _ hb
  have ha : e ∈ actRows ν lam := (mem_filter.mp he).1
  have hm : ¬ OutMark ν lam e (ν.rowLen b) := fun hm =>
    hm.elim (disjoint_right.mp disjoint_link_first hf) fun hm => hm.2 ha
  rw [outHook, ite_eq_right hm, top_div_bot hb heb, macUpper]
  simp only [YoungDiagram.arm, YoungDiagram.leg, h2]
  congr 3 <;> omega

/-- The hook of the grid at `(b, λ_e - 1)`. -/
theorem inHook_grid {b e : ℕ} (hb : b ∈ tops ν lam) (he : e ∈ bots ν lam) (heb : b < e) :
    inHook ν lam (b, lam.rowLen e - 1) = 1 - botNode lam e / topNode ν b := by
  have h1 := in_le hb heb
  have h2 := colLen_last he
  have h3 := (mem_bots.mp he).1
  have hf : lam.rowLen e - 1 ∈ lastCols ν lam := mem_image_of_mem (fun e => lam.rowLen e - 1) he
  have ha : b ∈ actRows ν lam := (mem_filter.mp hb).1
  have hm : ¬ InMark ν lam b (lam.rowLen e - 1) := by
    rintro (hm | hm)
    · exact disjoint_left.mp disjoint_last_link hf (mem_image.mpr ⟨_, hm.2, by simp⟩)
    · exact hm.1 ha
  rw [inHook, ite_eq_right hm, bot_div_top hb heb, macLower]
  simp only [YoungDiagram.arm, YoungDiagram.leg, h2]
  congr 3 <;> omega

private theorem outGrid_inj : Set.InjOn (fun x : ℕ × ℕ => (x.2, ν.rowLen x.1))
    ((tops ν lam ×ˢ bots ν lam).filter fun x => x.2 ≤ x.1 : Finset (ℕ × ℕ)) := by
  rintro ⟨b, e⟩ hx ⟨b', e'⟩ hy h
  rw [mem_coe, mem_filter, mem_product] at hx hy
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (first_inj hx.1.1 hy.1.1 h2) h1

private theorem inGrid_inj : Set.InjOn (fun x : ℕ × ℕ => (x.1, lam.rowLen x.2 - 1))
    ((tops ν lam ×ˢ bots ν lam).filter fun x => ¬ x.2 ≤ x.1 : Finset (ℕ × ℕ)) := by
  rintro ⟨b, e⟩ hx ⟨b', e'⟩ hy h
  rw [mem_coe, mem_filter, mem_product] at hx hy
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (last_inj hx.1.2 hy.1.2 h2)

/-- The grid cells of `λ` are cells of `λ`. -/
theorem outGrid_subset : outGrid ν lam ⊆ lam.cells := by
  intro s hs
  obtain ⟨⟨b, e⟩, hx, rfl⟩ := mem_image.mp hs
  rw [mem_filter, mem_product] at hx
  exact (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (out_lt hx.1.1 hx.2))

/-- The grid cells of `ν` are cells of `ν`. -/
theorem inGrid_subset : inGrid ν lam ⊆ ν.cells := by
  intro s hs
  obtain ⟨⟨b, e⟩, hx, rfl⟩ := mem_image.mp hs
  rw [mem_filter, mem_product] at hx
  have h1 := in_le hx.1.1 (not_le.mp hx.2)
  have h2 := (mem_bots.mp hx.1.2).1
  exact (mem_cells _).mpr (mem_iff_lt_rowLen.mpr (by dsimp only at *; omega))

/-- The grid has `p²` cells. -/
theorem card_grid :
    (outGrid ν lam).card + (inGrid ν lam).card = (tops ν lam).card ^ 2 := by
  rw [outGrid, inGrid, card_image_of_injOn outGrid_inj, card_image_of_injOn inGrid_inj,
    card_filter_add_card_filter_not, card_product, card_bots, sq]

/-- **The hooks of the grid and the outside factor.** -/
theorem hooks_eq_gridUnit_mul_outer :
    (∏ s ∈ lam.cells, outHook ν lam s) * ∏ s ∈ ν.cells, inHook ν lam s =
      gridUnit ν lam * outer ν lam := by
  have h1 : gridUnit ν lam =
      (∏ s ∈ outGrid ν lam, outHook ν lam s) * ∏ s ∈ inGrid ν lam, inHook ν lam s := by
    rw [outGrid, inGrid, prod_image outGrid_inj, prod_image inGrid_inj, gridUnit, prod_ite]
    congr 1
    · refine prod_congr rfl fun x hx => ?_
      rw [mem_filter, mem_product] at hx
      exact (outHook_grid hx.1.1 hx.1.2 hx.2).symm
    · refine prod_congr rfl fun x hx => ?_
      rw [mem_filter, mem_product] at hx
      exact (inHook_grid hx.1.1 hx.1.2 (not_le.mp hx.2)).symm
  rw [h1, outer, ← prod_sdiff outGrid_subset, ← prod_sdiff inGrid_subset]
  ring

/-- **The outside factor has a hook expansion.** Its order is the number of cells of `λ` and `ν`
outside the grid. -/
theorem outer_hasHookExpansion :
    HasHookExpansion ((lam.cells \ outGrid ν lam).card + (ν.cells \ inGrid ν lam).card)
      (outer ν lam) := by
  refine (HasHookExpansion.prod _ fun s _ => ?_).mul (HasHookExpansion.prod _ fun s _ => ?_)
  · unfold outHook
    split_ifs
    · exact .one_sub_of_isMono ⟨_, _, rfl⟩
    · exact .one_sub_of_isMono ⟨_, _, rfl⟩
  · unfold inHook
    split_ifs
    · exact .one_sub_of_isMono ⟨_, _, rfl⟩
    · exact .one_sub_of_isMono ⟨_, _, rfl⟩

/-- The number of outside hooks and the `p²` hooks of the grid add up to `|λ| + |ν|`. -/
theorem card_outer :
    (lam.cells \ outGrid ν lam).card + (ν.cells \ inGrid ν lam).card + (tops ν lam).card ^ 2 =
      lam.size + ν.size := by
  have h1 := card_sdiff_add_card_eq_card (outGrid_subset (ν := ν) (lam := lam))
  have h2 := card_sdiff_add_card_eq_card (inGrid_subset (ν := ν) (lam := lam))
  have h3 := card_grid (ν := ν) (lam := lam)
  unfold YoungDiagram.size
  omega

end SymFun.HookRibbon
