import StanleyConj.HookRibbonLiftTable

/-!
# Shortest common orders over prescribed sites for any two resolutions

This gives the common orders in *Interval bounds and changes of matching
in the hook degeneration*, unpublished `bdd_circular_intervals.md` at
`52e4bc7`, §5, from the block comparison in §4, Lemma 6. It includes the
paired extras in GPT Astra 6.3, *A Boolean interval partition of the
residual circular complex*, unpublished `residual_tour.md` at `786eebf`,
§4, Lemma 5.
-/

namespace SymFun.HookRibbon.Circular.Tours

open Finset Equiv

variable {p a b i j k : ℕ} {E : Perm ℕ} {P S T : Finset (LSite p)} {c : Bool}

/-- Enumerate a block by the increasing forward inputs of the
outgoing grid. The input numbers distinguish even the blanks. -/
theorem sorted_indices {D : Finset ℕ} (size : D.card = p) (L : Perm ℕ) :
    ∃ w : ℕ → ℕ, Set.BijOn w (↑(range p) : Set ℕ) (↑D : Set ℕ) ∧
      ∀ i j, i < j → j < p → L (w i) < L (w j) := by
  let A := D.image L
  have card : A.card = p := (card_image_of_injective _ L.injective).trans size
  let w := fun i => if hi : i < p then L.symm (A.orderEmbOfFin card ⟨i,hi⟩) else i
  have e (i : ℕ) (hi : i < p) : L (w i) = A.orderEmbOfFin card ⟨i,hi⟩ := by
    simp [w,hi]
  have ord (i j : ℕ) (ij : i < j) (hj : j < p) : L (w i) < L (w j) := by
    rw [e i (ij.trans hj),e j hj]
    exact (A.orderEmbOfFin card).strictMono ij
  refine ⟨w,⟨?_,?_,?_⟩,ord⟩
  · intro i hi
    have eq := e i (mem_range.mp hi)
    have mem : L (w i) ∈ A := eq.symm ▸ A.orderEmbOfFin_mem _ _
    obtain ⟨j,hj,ej⟩ := mem_image.mp mem
    exact L.injective ej ▸ hj
  · intro i hi j hj eq
    rcases lt_trichotomy i j with lt|same|lt
    · exact ((ord i j lt (mem_range.mp hj)).ne (congrArg L eq)).elim
    · exact same
    · exact ((ord j i lt (mem_range.mp hi)).ne (congrArg L eq.symm)).elim
  · intro x hx
    have mem : L x ∈ Set.range (A.orderEmbOfFin card) := by
      rw [range_orderEmbOfFin]
      exact mem_image_of_mem L hx
    obtain ⟨z,ez⟩ := mem
    exact ⟨z.val,mem_range.mpr z.isLt,L.injective ((e _ z.isLt).trans ez)⟩

/-- A common order lists the paths of one block in increasing target
order. Its two row lists satisfy the upper and lower prefix tests,
and an inversion at the top requires strict opposite row order. -/
structure TargetOrder (P : Finset (LSite p)) (a : ℕ) (E : Perm ℕ) (c : Bool)
    (w : ℕ → ℕ) : Prop where
  /-- Every path of the block occurs once. -/
  enum : Set.BijOn w (↑(range p) : Set ℕ) (↑(blockInputs p a E c) : Set ℕ)
  /-- The top rows fit within the greedy upper bounds. -/
  top : ∀ q t, t ≤ p → hits (pairRow p E (!c) ∘ w) q t ≤ hits (topSlots P c) q t
  /-- The right rows meet the greedy lower bounds. -/
  right : ∀ q t, t ≤ p → hits (rightSlots P c) q t ≤ hits (pairRow p E c ∘ w) q t
  /-- No pair reversed at the top can be reversed at the right as well. -/
  shortest : ∀ i j, i < j → j < p → letter p E (!c) (w j) < letter p E (!c) (w i) →
    pairRow p E c (w j) < pairRow p E c (w i)

/-- The two physical margins and every mixed threshold test follow
from the interval bounds evaluated on the actual paired letters. -/
theorem IntervalBounds.target_order (h : IntervalBounds P a E)
    (fix : ∀ z, 2*p ≤ z → E z = z) (fixed : ∀ z < p, z ≠ a → E z = p+z)
    (size : (blockInputs p a E c).card = p) :
    ∃ f, TargetOrder P a E c f := by
  obtain ⟨w,enum,ord⟩ := sorted_indices size (letter p E (!c))
  obtain ⟨count,compl⟩ := row_table fix fixed enum
  have mon (i j : ℕ) (ij : i ≤ j) (hj : j < p) :
      (pairRow p E (!c) ∘ w) i ≤ (pairRow p E (!c) ∘ w) j := by
    rcases ij.eq_or_lt with rfl|lt
    · exact le_rfl
    have := ord i j lt hj
    simp only [Function.comp_apply,pairRow]
    omega
  obtain ⟨ρ,out,t,r,short⟩ := h.row_orders mon count compl
  have inv (z : ℕ) (hz : p ≤ z) : ρ.symm z = z := ρ.symm_apply_eq.mpr (out z hz).symm
  refine ⟨w ∘ ρ.symm,⟨enum.comp (perm_range inv),t,r,?_⟩⟩
  intro u v uv vp decrease
  have hu := input_lt out (uv.trans vp)
  have hv := input_lt out vp
  simp only [Function.comp_apply] at decrease ⊢
  have rev : ρ.symm v < ρ.symm u := by
    by_contra! le
    rcases le.eq_or_lt with eq|lt
    · rw [eq] at decrease; exact lt_irrefl _ decrease
    · exact decrease.asymm (ord _ _ lt hv)
  by_contra! le
  have bad := short _ _ rev hu le
  rw [apply_symm_apply,apply_symm_apply] at bad
  omega

/-- A resolution witnessing the crossing diagram forces all exterior
letters and all fixed blank pairs. -/
theorem fixed_of_resolution (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (s : IsResolution E (exitPos S) i j k) :
    (∀ z, 2*p ≤ z → E z = z) ∧ (∀ z < p, z ≠ a → E z = p+z) := by
  have same (z : ℕ) (zi : z ≠ i) (zj : z ≠ j) (zk : z ≠ k) : E z = exitPos S z := by
    rcases s with e|e|e <;> rw [e,trans_apply,swap_apply_of_ne_of_ne] <;> assumption
  constructor
  · intro z hz
    rw [same _ (hi.1.trans_le hz).ne' (hj.1.trans_le hz).ne' (hk.1.trans_le hz).ne']
    exact exitPos_fixed _ hz
  intro z hz ne
  have outside (x : ℕ) (hx : onLine p a x) : z ≠ x := by
    rintro rfl; exact ne (hx.2 hz)
  rw [same _ (outside _ hi) (outside _ hj) (outside _ hk)]
  exact fixed_blank_exits_general hs hz ne

/-- **Common orders for the crossing diagram over prescribed sites.**
Only the two distinct available resolutions and the order of the
six endpoints are assumed. Both ranks and both colours are arbitrary. -/
theorem SixEnds.target_orders (h : SixEnds p E i j k)
    (hi : onLine p a i) (hj : onLine p a j) (hk : onLine p a k)
    (hs : S ∈ supports p a b) (ht : T ∈ supports p a b)
    (subS : P ⊆ S) (subT : P ⊆ T) (diff : label S ≠ label T)
    (s : IsResolution E (exitPos S) i j k) (t : IsResolution E (exitPos T) i j k)
    (c : Bool) : ∃ w, TargetOrder P a E c w := by
  obtain ⟨fix,fixed⟩ := fixed_of_resolution hi hj hk hs s
  exact (h.bounds hi hj hk hs ht subS subT diff s t).target_order fix fixed
    (h.block_card hi hj hk hs s c)

end SymFun.HookRibbon.Circular.Tours
