import StanleyConj.Hook21BddRibbonLabels

/-!
# Nonnegativity of the ribbon window at index one

Codex, `bdd_hook_ribbons.md` §§3–4, (2), and `bdd_hook_fan.md` §2,
(1)–(3) and §6, (10), at `52e4bc7` (13 December 2026). In the
orientation `1-h`, the path product has sign `(-1)^(p-1)`. Reversing the
even edges contributes `(-1)^p D` with `D` in the ribbon convention. The
pivot has character `1/(βD)`. The proof allows arbitrary physical
widths, heights and gaps.

The prefix `Hook21Bdd` places this module in the family layer, because it imports the
`Hook21Bdd*` path modules. Its results hold for every hook input.
-/

noncomputable section

namespace SymFun.HookRibbon

open UnionCorr.Zeta UnionCorr.Zeta.HookFan UnionCorr.Zeta.HookFan.Lattice Finset

local notation "β" => macQ / macT

namespace Path

variable {m : ℕ} {X Y : Fin (m+1) → QQt} (h : PhysicalNodes (m+1) X Y)

include h in
/-- Reversing the ratio between two left endpoints costs one power of
`β` in each interaction of the selected component with another component. -/
theorem reverse_interaction {i j : Fin (m+1)} (hij : i ≠ j) :
    gFac β (X j / X i) = β *
      ((1 - β⁻¹ * col X i / col X j) / (1 - col X i / col X j)) := by
  have h0 := h.X_ne_zero 0
  have hi := h.X_ne_zero i
  have hj := h.X_ne_zero j
  have hb : β ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero
  have hd := sub_ne_zero.mpr ((endpoints h).1.ne hij)
  have hd' := sub_ne_zero.mpr ((endpoints h).1.ne hij.symm)
  generalize β = B at hb ⊢
  unfold gFac col
  field_simp
  ring

include h in
/-- The singleton subset sum in ribbon notation is the path residue
sum multiplied by `β^m`, with `p=m+1`. -/
theorem chi_one :
    chi (m+1) β X Y 1 = β ^ m * gMacF (m+1) (row X Y) (col X) β⁻¹ := by
  simp only [chi, show Nat.choose 1 2 = 0 by decide, pow_zero, one_mul, powersetCard_one,
    sum_map, Function.Embedding.coeFn_mk, prod_singleton, sdiff_singleton_eq_erase,
    gMacF, mul_sum]
  apply sum_congr rfl
  intro j _
  have he : (∏ i ∈ univ.erase j, gFac β (X j / X i)) = β ^ m *
      ∏ i ∈ univ.erase j, (1 - β⁻¹ * col X i / col X j) / (1 - col X i / col X j) := by
    rw [← show (∏ _i ∈ univ.erase j, β) = β ^ m by
      rw [prod_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
        Nat.add_sub_cancel], ← prod_mul_distrib]
    exact prod_congr rfl fun i hi => reverse_interaction h (mem_erase.mp hi).1
  rw [he]
  simp only [square h, omegaFac, div_eq_inv_mul (X j / _) β]
  ring

/-- Inserting the deleted corner into the ordinary path square
recovers the ribbon unit factor with the pivot binomial attached. -/
theorem square_product (X Y : Fin (m+1) → QQt) :
    (∏ ij, (1 - hook X Y (.inl ij))) * (1 - X 0 / Y (Fin.last m)) =
      (1 - pivotHook X Y) * unitFactor (m+1) X Y := by
  have hu : unitFactor (m+1) X Y = ∏ ij, (1 - squareHook X Y ij) := by
    apply Fintype.prod_equiv (Equiv.prodComm _ _)
    rintro ⟨i,j⟩
    by_cases hij : i ≤ j <;> simp [squareHook, hij]
  rw [hu, ← mul_prod_erase _ (fun ij => 1 - hook X Y (.inl ij)) (mem_univ (corner m)),
    ← mul_prod_erase _ (fun ij => 1 - squareHook X Y ij) (mem_univ (corner m))]
  have he : (∏ ij ∈ univ.erase (corner m), (1 - hook X Y (.inl ij))) =
      ∏ ij ∈ univ.erase (corner m), (1 - squareHook X Y ij) := by
    exact prod_congr rfl fun ij hi => by rw [hook, ite_eq_right (mem_erase.mp hi).1]
  rw [he, hook, ite_eq_left rfl, show squareHook X Y (corner m) = X 0 / Y (Fin.last m)
    by simp [squareHook, corner]]
  ring

include h in
/-- Reversal of every even edge contributes the signed product
`(-1)^(m+1) D`. Odd edges are already in ordinary orientation. -/
theorem edge_product :
    (∏ i, (1 - evenHook X Y i)) * (∏ i, (1 - oddHook X Y i)) =
      (-1 : QQt) ^ (m+1) * nodeProd (m+1) β X Y *
        edgeProduct β (row X Y) (col X) (full m) := by
  have he (i) : 1 - evenHook X Y i = -evenHook X Y i * (1 - (evenHook X Y i)⁻¹) := by
    rw [neg_mul, mul_sub, mul_one, mul_inv_cancel₀ (even_proper h i).1.ne_zero, neg_sub]
  rw [edges h]
  conv_lhs => enter [1, 2, i]; rw [he]
  rw [prod_mul_distrib, prod_neg, card_univ, Fintype.card_fin, mul_assoc]
  rfl

include h in
/-- The ambient hook product times the deleted corner is
`-(1-βD) U D W` after multiplying by the path sign. -/
theorem signed_product {z : Index m → Label} (hz : Labels X Y z) :
    (-1 : QQt) ^ m * (∏ i, (1 - (z i).h)) * (1 - row X Y (Fin.last m) * col X 0) =
      -((1 - pivotHook X Y) * unitFactor (m+1) X Y) *
        (nodeProd (m+1) β X Y * edgeProduct β (row X Y) (col X) (full m)) := by
  have hh (i) := (hz i).1
  simp_rw [hh]
  rw [square h, Fintype.prod_sum_type, Fintype.prod_sum_type]
  change (-1 : QQt) ^ m * ((∏ ij, (1 - hook X Y (.inl ij))) *
    ((∏ i, (1 - evenHook X Y i)) * (∏ i, (1 - oddHook X Y i)))) * _ = _
  rw [edge_product h, ← square_product]
  have hs : (-1 : QQt) ^ m * (-1) ^ (m+1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  generalize (∏ ij, (1 - hook X Y (.inl ij))) = A
  generalize nodeProd (m+1) β X Y = D
  generalize edgeProduct β (row X Y) (col X) (full m) = W
  generalize 1 - X 0 / Y (Fin.last m) = C
  linear_combination A * D * W * C * hs

/-- Cancel the edge denominator and undo the pivot correction in (2).
The symbols `D` and `P` here are the ribbon product and `βD`. -/
private theorem cancel_edges {D P W : QQt} (U χ : QQt)
    (hd : D ≠ 0) (hp : P ≠ 0) (hp' : 1 - P ≠ 0) (hw : W ≠ 0) :
    -((1 - P) * U) * (D * W) / W *
      (-D⁻¹ * χ + P⁻¹ * (1 - D⁻¹) / (1 - P⁻¹)) =
    U * (-(1 - D) + (1 - P) * χ) := by
  have he : 1 - P⁻¹ = -(1 - P) / P := by field_simp; ring
  rw [he]
  field_simp
  ring

/-- The path series with its signed ordinary labels gives exactly
`activeFactor p 1`. This identifies the two conventions for `D` and the
two orders of the square indices in the ribbon and path formulas. -/
theorem activeFactor_series {X Y : Fin (m+2) → QQt} (h : PhysicalNodes (m+2) X Y)
    {z : Index (m+1) → Label} (hz : Labels X Y z) :
    activeFactor (m+2) 1 β X Y =
      (-1 : QQt) ^ (m+1) * (∏ i, (1 - (z i).h)) * Ribbon.series (row X Y) (col X) := by
  rw [Ribbon.series, ← mul_assoc, ← mul_div_assoc, signed_product h hz, even_product h,
    pivot_eq h, ← chi_one h, cancel_edges _ _ h.isMono_nodeProd.ne_zero
      (pivot_proper h).1.ne_zero (pivot_proper h).2 (edges_ne h)]
  simp [activeFactor, sum_range_succ, pivotHook]

end Path

/-- At every physical ribbon specialization with at least two components, the
normalized active factor of index one belongs to `ℕ[α,γ]`. This is the case `a=1` of
Codex, `bdd_hook_ribbons.md` §4 at 52e4bc7. The input only constrains adjacent
ratios, with no restriction to vertical strips. -/
theorem activeWindow_one (p : ℕ) (hp : 2 ≤ p) : ActiveWindow p 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  intro X Y h
  obtain ⟨z,hz,⟨E⟩⟩ := Path.windowExpansion h
  rw [Path.activeFactor_series h hz]
  exact E.nonneg (card_index (m+1))

end SymFun.HookRibbon
