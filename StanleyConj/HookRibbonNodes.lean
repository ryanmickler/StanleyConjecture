import StanleyConj.HookRibbonOuter

/-!
# The path formula in terms of the nodes

We write the product of the two Pieri coefficients along an intermediate diagram with the functions
`g(v) = (1 - β v)/(1 - v)` and `ω(v) = (1 - v/β)/(1 - v)`, `β = q/t`, of `HookRibbonWindow`, at the
nodes `X_b = q^{-ν_b} t^b` of the top rows and `Y_e = q^{-λ_e} t^e` of the bottom rows
(`Mid.path_nodes`):

`ψ'_{ρ/ν} φ_{λ/ρ} = K β^{binom |I| 2} ∏_{b ∈ I} (∏_{j ∉ I} g(X_b/X_j) ∏_e ω(X_b/Y_e))`,

with `I` the set of top rows whose first cell is not in `ρ`.

We then number the components from left to right. A component further to the right has lower rows,
so the numbering reverses the order of the rows. The nodes are physical
(`physicalNodes`), the hooks of the grid form the unit factor (`unitFactor_nodes`), the sum
over the sets `I` of size `d` is `χ_d` (`chi_nodes`), and `β^d D` is `q^{|λ/ν| - s} t^s` for
`s` the number of active rows minus `d` (`pow_mul_nodeProd`, in `HookRibbonPieri`).

This is the last part of the proof in §3 of Codex's `bdd_hook_ribbons.md` (12 December 2026,
`52e4bc7`), in the coordinates of `HookRibbonStrip`.
-/

open YoungDiagram Finset

noncomputable section

namespace SymFun.HookRibbon

local notation "β" => macQ / macT

variable {ν ρ lam : YoungDiagram}

/-! ### The functions `g` and `ω` at hook monomials -/

/-- At the monomial `q^{a+1} t^l` of an upper hook, `ω` is the lower hook over the upper hook. -/
theorem omegaFac_upper (a l : ℕ) : omegaFac β (macQ ^ (a + 1) * macT ^ l) = MacDual.bN a l := by
  have h : macQ ^ (a + 1) * macT ^ l / β = macQ ^ a * macT ^ (l + 1) := by
    have := macQ_ne_zero
    have := macT_ne_zero
    field_simp
    ring
  rw [omegaFac, h, MacDual.bN]

/-- At the monomial `q^a t^{l+1}` of a lower hook, `g` is the upper hook over the lower hook. -/
theorem gFac_lower (a l : ℕ) : gFac β (macQ ^ a * macT ^ (l + 1)) = (MacDual.bN a l)⁻¹ := by
  have h : β * (macQ ^ a * macT ^ (l + 1)) = macQ ^ (a + 1) * macT ^ l := by
    have := macQ_ne_zero
    have := macT_ne_zero
    field_simp
    ring
  rw [gFac, h, MacDual.bN, inv_div]

/-- The inversion `g(v) = β ω(1/v)`. -/
theorem gFac_eq_omegaFac_inv {v : QQt} (hv : v ≠ 0) : gFac β v = β * omegaFac β v⁻¹ := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  have hb : (macQ / macT : QQt) ≠ 0 := div_ne_zero hq ht
  generalize macQ / macT = b at hb
  unfold gFac omegaFac
  by_cases h : v = 1
  · subst h; simp
  · have h1 : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h2 : 1 - v⁻¹ ≠ 0 := sub_ne_zero.mpr fun h' => h (inv_eq_one.mp h'.symm)
    rw [div_eq_iff h1, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff h2]
    field_simp
    ring

/-! ### Counting rows above a top row -/

/-- **Interlacing of top and bottom rows.** Above a top row there are as many bottom rows as
top rows. -/
theorem card_bots_above {b : ℕ} (hb : b ∈ tops ν lam) :
    ((bots ν lam).filter fun e => b < e).card = ((tops ν lam).filter fun j => b < j).card := by
  have h1 := congrArg (fun S => (S.filter fun i => b < i).card) (actRows_eq (ν := ν) (lam := lam))
  have h2 := congrArg (fun S => (S.filter fun i => b < i).card)
    (actRows_eq_bots (ν := ν) (lam := lam))
  simp only [filter_union] at h1 h2
  rw [card_union_of_disjoint (disjoint_filter_filter disjoint_tops_inner)] at h1
  rw [card_union_of_disjoint (disjoint_filter_filter disjoint_bots_inner_succ),
    filter_image, card_image_of_injective _ (add_left_injective 1)] at h2
  have h3 : (inner ν lam).filter (fun i => b < i + 1) = (inner ν lam).filter fun i => b < i := by
    refine filter_congr fun i hi => ?_
    have : i ≠ b := fun h => disjoint_left.mp disjoint_tops_inner hb (h ▸ hi)
    omega
  rw [h3] at h2
  omega

/-- The number of ordered pairs in a finite set of natural numbers. -/
theorem sum_card_above (S : Finset ℕ) :
    ∑ b ∈ S, (S.filter fun j => b < j).card = S.card.choose 2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hn : a ∉ S := fun h => lt_irrefl a (ha a h)
    rw [sum_insert hn, card_insert_of_notMem hn, Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    have h1 : ((insert a S).filter fun j => a < j) = ∅ := by
      rw [filter_eq_empty_iff]
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact lt_irrefl _
      · exact (ha j hj).not_gt
    have h2 : ∀ b ∈ S, ((insert a S).filter fun j => b < j).card =
        (S.filter fun j => b < j).card + 1 := by
      intro b hb
      rw [filter_insert, ite_eq_left (ha b hb), card_insert_of_notMem]
      exact fun h => hn (mem_filter.mp h).1
    rw [h1, card_empty, zero_add, sum_congr rfl h2, sum_add_distrib, ih, sum_const, smul_eq_mul,
      mul_one, add_comm]

/-! ### The path formula at the nodes -/

/-- The ratios at the bottom rows, for a top row `b`. -/
theorem bots_factor {b e : ℕ} (hb : b ∈ tops ν lam) (he : e ∈ bots ν lam) :
    bx lam e (ν.rowLen b) * (bx ν b (lam.rowLen e - 1))⁻¹ =
      (if b < e then β else 1) * omegaFac β (topNode ν b / botNode lam e) := by
  have h0 := (mem_bots.mp he).1
  have hbt := (mem_tops.mp hb).1
  by_cases h : b < e
  · have h1 := in_le hb h
    rw [ite_eq_left h, bx_of_le h1, one_mul, bx_of_lt (by omega), colLen_last he]
    have h2 : botNode lam e / topNode ν b =
        macQ ^ (ν.rowLen b - (lam.rowLen e - 1) - 1) * macT ^ (e - b - 1 + 1) := by
      rw [bot_div_top hb h]
      congr 2 <;> omega
    rw [← gFac_lower, ← h2, gFac_eq_omegaFac_inv (div_ne_zero (botNode_ne _ _) (topNode_ne _ _)),
      inv_div]
  · have h1 := not_lt.mp h
    have h2 := out_lt hb h1
    have h3 := lam.rowLen_anti _ _ h1
    rw [ite_eq_right h, one_mul, bx_of_lt h2, colLen_first hb, bx_of_le (by omega), inv_one,
      mul_one, top_div_bot hb h1, ← omegaFac_upper]
    congr 3 <;> omega

/-- The ratios at two components, one with its first cell outside `ρ` and the other with its first
cell in `ρ`. -/
theorem Mid.pair_factor (h : Mid ν ρ lam) {b j : ℕ} (hb : b ∈ skip ν ρ lam)
    (hj : j ∈ kept ν ρ lam) :
    (bx ρ j (ν.rowLen b))⁻¹ * bx ρ b (ν.rowLen j) =
      (if b < j then β⁻¹ else 1) * gFac β (topNode ν b / topNode ν j) := by
  have hb' := (mem_filter.mp hb).1
  have hj' := (mem_filter.mp hj).1
  have hRb := Mid.of_skip hb
  have hRj := h.of_kept hj
  have hjt := (mem_tops.mp hj').1
  have hne : b ≠ j := by rintro rfl; omega
  by_cases hbj : b < j
  · have h1 := in_le hb' hbj
    have h2 := h.row_right j
    rw [ite_eq_left hbj, bx_of_le (h2.trans h1), inv_one, one_mul, bx_of_lt (by omega),
      h.col_of_kept hj, hRb]
    have h3 : topNode ν j / topNode ν b =
        macQ ^ (ν.rowLen b - ν.rowLen j - 1 + 1) * macT ^ (j + 1 - b - 1) := by
      unfold topNode
      rw [node_div (by omega) hbj.le]
      congr 2 <;> omega
    rw [gFac_eq_omegaFac_inv (div_ne_zero (topNode_ne _ _) (topNode_ne _ _)),
      inv_div (topNode ν b), h3, omegaFac_upper, ← mul_assoc,
      inv_mul_cancel₀ (div_ne_zero macQ_ne_zero macT_ne_zero), one_mul]
  · have hjb : j < b := lt_of_le_of_ne (not_lt.mp hbj) (Ne.symm hne)
    have h1 := ν.rowLen_anti _ _ hjb.le
    rw [ite_eq_right hbj, one_mul, bx_of_le (σ := ρ) (i := b) (by omega), mul_one,
      bx_of_lt (by omega), h.col_of_skip hb, hRj]
    have h3 : topNode ν b / topNode ν j =
        macQ ^ (ν.rowLen j + 1 - ν.rowLen b - 1) * macT ^ (b - j - 1 + 1) := by
      unfold topNode
      rw [node_div h1 hjb.le]
      congr 2 <;> omega
    rw [h3, gFac_lower]

/-- The weight of a set `I` of components: `∏_{b ∈ I} (∏_{j ∉ I} g(X_b/X_j) ∏_e ω(X_b/Y_e))`. -/
def setWeight (ν lam : YoungDiagram) (I : Finset ℕ) : QQt :=
  ∏ b ∈ I, (∏ j ∈ tops ν lam \ I, gFac β (topNode ν b / topNode ν j)) *
    ∏ e ∈ bots ν lam, omegaFac β (topNode ν b / botNode lam e)

/-- **The path formula at the nodes.** The product of the two Pieri coefficients along `ρ` is
`pathBase ν λ · β^{binom |I| 2}` times the weight of the set `I` of components whose first cell is
not in `ρ`. -/
theorem Mid.path_nodes (h : Mid ν ρ lam) :
    vPieriCoeff ν ρ * hPieriCoeff ρ lam =
      pathBase ν lam * (β ^ (skip ν ρ lam).card.choose 2 * setWeight ν lam (skip ν ρ lam)) := by
  have hb0 : (macQ / macT : QQt) ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  have hk : tops ν lam \ skip ν ρ lam = kept ν ρ lam := by
    rw [tops_eq ν ρ lam, union_sdiff_cancel_left (disjoint_skip_kept ν ρ lam)]
  have hsub : skip ν ρ lam ⊆ tops ν lam := filter_subset _ _
  have h1 : ∏ b ∈ skip ν ρ lam, ∏ e ∈ bots ν lam,
        bx lam e (ν.rowLen b) * (bx ν b (lam.rowLen e - 1))⁻¹ =
      ∏ b ∈ skip ν ρ lam, β ^ ((tops ν lam).filter fun j => b < j).card *
        ∏ e ∈ bots ν lam, omegaFac β (topNode ν b / botNode lam e) := by
    refine prod_congr rfl fun b hb => ?_
    rw [prod_congr rfl fun e he => bots_factor (hsub hb) he, prod_mul_distrib, prod_ite,
      prod_const, prod_const_one, mul_one, card_bots_above (hsub hb)]
  have h2 : ∏ b ∈ skip ν ρ lam, ∏ j ∈ kept ν ρ lam, (bx ρ j (ν.rowLen b))⁻¹ * bx ρ b (ν.rowLen j) =
      ∏ b ∈ skip ν ρ lam, (β⁻¹) ^ ((kept ν ρ lam).filter fun j => b < j).card *
        ∏ j ∈ kept ν ρ lam, gFac β (topNode ν b / topNode ν j) := by
    refine prod_congr rfl fun b hb => ?_
    rw [prod_congr rfl fun j hj => h.pair_factor hb hj, prod_mul_distrib, prod_ite,
      prod_const, prod_const_one, mul_one]
  have h3 : (∏ b ∈ skip ν ρ lam, β ^ ((tops ν lam).filter fun j => b < j).card) *
      ∏ b ∈ skip ν ρ lam, (β⁻¹) ^ ((kept ν ρ lam).filter fun j => b < j).card =
        β ^ (skip ν ρ lam).card.choose 2 := by
    rw [← prod_mul_distrib, ← sum_card_above, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun b _ => ?_
    have hc : ((tops ν lam).filter fun j => b < j).card =
        ((skip ν ρ lam).filter fun j => b < j).card +
          ((kept ν ρ lam).filter fun j => b < j).card := by
      rw [tops_eq ν ρ lam, filter_union,
        card_union_of_disjoint (disjoint_filter_filter (disjoint_skip_kept ν ρ lam))]
    rw [hc, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hb0, one_pow, mul_one]
  rw [h.vPieriCoeff_mul_hPieriCoeff, h1, h2, setWeight, hk, ← h3]
  simp only [prod_mul_distrib]
  ring

/-! ### The components from left to right -/

section Enumeration

variable (ν lam : YoungDiagram)

/-- The top row of the `i`-th component from the left. -/
def topAt : Fin (tops ν lam).card ↪ ℕ :=
  Fin.revPerm.toEmbedding.trans ((tops ν lam).orderEmbOfFin rfl).toEmbedding

/-- The bottom row of the `i`-th component from the left. -/
def botAt : Fin (tops ν lam).card ↪ ℕ :=
  Fin.revPerm.toEmbedding.trans ((bots ν lam).orderEmbOfFin card_bots).toEmbedding

/-- The node of the first cell of the `i`-th component from the left. -/
def nodeX (i : Fin (tops ν lam).card) : QQt := topNode ν (topAt ν lam i)

/-- The node of the last cell of the `i`-th component from the left. -/
def nodeY (i : Fin (tops ν lam).card) : QQt := botNode lam (botAt ν lam i)

end Enumeration

/-- The top rows are numbered. -/
theorem map_topAt : univ.map (topAt ν lam) = tops ν lam := by
  rw [topAt, ← map_map, map_univ_equiv, map_orderEmbOfFin_univ]

/-- The bottom rows are numbered. -/
theorem map_botAt : univ.map (botAt ν lam) = bots ν lam := by
  rw [botAt, ← map_map, map_univ_equiv, map_orderEmbOfFin_univ]

/-- Each numbered top row is a top row. -/
theorem topAt_mem (i : Fin (tops ν lam).card) : topAt ν lam i ∈ tops ν lam :=
  orderEmbOfFin_mem _ rfl _

/-- Each numbered bottom row is a bottom row. -/
theorem botAt_mem (i : Fin (tops ν lam).card) : botAt ν lam i ∈ bots ν lam :=
  orderEmbOfFin_mem _ card_bots _

/-- **Interlacing.** The bottom row of component `j` is not above the top row of component `i`
exactly when `i ≤ j`. -/
theorem botAt_le_topAt_iff (i j : Fin (tops ν lam).card) :
    botAt ν lam j ≤ topAt ν lam i ↔ i ≤ j := by
  set b := topAt ν lam i with hb
  have hanti (f : Fin (tops ν lam).card ↪ ℕ) (g : Fin (tops ν lam).card ↪o ℕ)
      (hf : f = Fin.revPerm.toEmbedding.trans g.toEmbedding) (x y : Fin (tops ν lam).card) :
      f x < f y ↔ y < x := by
    subst hf
    simp
  have hB := hanti (botAt ν lam) _ rfl
  have hT := hanti (topAt ν lam) _ rfl
  -- the components whose bottom row is above `b`, and those whose top row is above `b`
  have hc1 : (univ.filter fun j => b < botAt ν lam j).card =
      ((bots ν lam).filter fun e => b < e).card := by
    rw [← map_botAt, filter_map, card_map]
    rfl
  have hc2 : (univ.filter fun j => b < topAt ν lam j).card =
      ((tops ν lam).filter fun e => b < e).card := by
    conv_rhs => rw [← map_topAt, filter_map, card_map]
    rfl
  have hc3 : (univ.filter fun j => b < topAt ν lam j) = Iio i := by
    ext x
    rw [mem_filter, mem_Iio, hb, hT]
    simp
  have hc : (univ.filter fun j => b < botAt ν lam j).card = i.val := by
    rw [hc1, card_bots_above (topAt_mem i), ← hc2, hc3, Fin.card_Iio]
  rw [← not_lt, ← not_lt, not_iff_not]
  constructor
  · intro h
    have hs : Iic j ⊆ univ.filter fun j => b < botAt ν lam j := by
      intro x hx
      rw [mem_filter]
      refine ⟨mem_univ _, h.trans_le ?_⟩
      rcases (mem_Iic.mp hx).eq_or_lt with rfl | hx
      · exact le_rfl
      · exact ((hB _ _).mpr hx).le
    have := card_le_card hs
    rw [hc, Fin.card_Iic] at this
    exact Fin.lt_def.mpr (by omega)
  · intro h
    by_contra hn
    have hs : (univ.filter fun j => b < botAt ν lam j) ⊆ Iio j := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_Iio]
      by_contra hx'
      refine hn (hx.2.trans_le ?_)
      rcases (not_lt.mp hx').eq_or_lt with rfl | hx'
      · exact le_rfl
      · exact ((hB _ _).mpr hx').le
    have := card_le_card hs
    rw [hc, Fin.card_Iio] at this
    exact absurd (Fin.lt_def.mp h) (by omega)

/-- **The nodes of the components are physical.** -/
theorem physicalNodes : PhysicalNodes (tops ν lam).card (nodeX ν lam) (nodeY ν lam) := by
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  constructor
  · intro i
    have h := (botAt_le_topAt_iff i i).mpr le_rfl
    have h1 := out_lt (topAt_mem i) h
    refine ⟨lam.rowLen (botAt ν lam i) - ν.rowLen (topAt ν lam i) - 1,
      topAt ν lam i - botAt ν lam i, ?_⟩
    rw [mul_comm macQ, ← div_div, nodeX, nodeY, top_div_bot (topAt_mem i) h, div_eq_iff hq,
      mul_right_comm, ← pow_succ]
    congr 2
    omega
  · intro i j hij
    have h : topAt ν lam j < botAt ν lam i := by
      rw [← not_le, botAt_le_topAt_iff, not_le]
      exact Fin.lt_def.mpr (by omega)
    refine ⟨ν.rowLen (topAt ν lam j) - lam.rowLen (botAt ν lam i),
      botAt ν lam i - topAt ν lam j - 1, ?_⟩
    rw [mul_comm macT, ← div_div, nodeX, nodeY, bot_div_top (topAt_mem j) h, div_eq_iff ht,
      mul_assoc, ← pow_succ]
    congr 2
    omega

/-- **The hooks of the grid form the unit factor.** -/
theorem unitFactor_nodes :
    unitFactor (tops ν lam).card (nodeX ν lam) (nodeY ν lam) = gridUnit ν lam := by
  rw [unitFactor, ← univ_product_univ, prod_product, gridUnit, prod_product]
  conv_rhs => rw [← map_topAt, ← map_botAt, prod_map]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_map]
  refine prod_congr rfl fun j _ => ?_
  simp only [botAt_le_topAt_iff]
  rfl

/-- **The sum over the sets of components of size `d` is `χ_d`.** -/
theorem chi_nodes (d : ℕ) :
    chi (tops ν lam).card β (nodeX ν lam) (nodeY ν lam) d =
      β ^ d.choose 2 * ∑ I ∈ (tops ν lam).powersetCard d, setWeight ν lam I := by
  have hT : (tops ν lam).powersetCard d =
      (powersetCard d univ).map (mapEmbedding (topAt ν lam)).toEmbedding := by
    conv_lhs => rw [← map_topAt, powersetCard_map]
  rw [chi, hT, sum_map]
  congr 1
  refine sum_congr rfl fun I _ => ?_
  have hI : (mapEmbedding (topAt ν lam)).toEmbedding I = I.map (topAt ν lam) := rfl
  have hD : tops ν lam \ I.map (topAt ν lam) = (univ \ I).map (topAt ν lam) := by
    rw [Finset.map_sdiff, map_topAt]
  have hB (f : ℕ → QQt) : ∏ e ∈ bots ν lam, f e = ∏ j, f (botAt ν lam j) := by
    conv_lhs => rw [← map_botAt, prod_map]
  rw [hI, setWeight, hD, prod_map, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_map, hB]
  rfl

end SymFun.HookRibbon
