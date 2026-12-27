import StanleyConj.Hook21BddRibbonCone
import StanleyConj.HookRibbonWindow

/-!
# Physical ribbon nodes in the path calculation

Codex, `bdd_hook_ribbons.md` §§3–4 and `bdd_hook_fan.md` §2, at
`52e4bc7` (13 December 2026). Normalize by `X₀` so that both node lists
consist of Laurent monomials even when the original nodes have an
arbitrary common scale. The ordinary hooks on the path are the two
triangles, the even and odd edges and the pivot.

The prefix `Hook21Bdd` places this module in the family layer, because it imports the
`Hook21Bdd*` path modules. Its results hold for every hook input.
-/

noncomputable section

namespace SymFun.HookRibbon.Path

open UnionCorr.Zeta.HookFan UnionCorr.Zeta.HookFan.Lattice
open UnionCorr.StanleySmooth.MacAux Finset

local notation "β" => macQ / macT

variable {m : ℕ} {X Y : Fin (m+1) → QQt}

/-- Row weight of the path, normalized by the first left endpoint. -/
def row (X Y : Fin (m+1) → QQt) (i : Fin (m+1)) : QQt := X 0 / Y i

/-- Column weight of the path in the same normalization. -/
def col (X : Fin (m+1) → QQt) (j : Fin (m+1)) : QQt := X j / X 0

/-- A monomial which gives a nonvanishing geometric denominator. -/
def Proper (x : QQt) : Prop := IsMono x ∧ 1 - x ≠ 0

/-- A factor of `q` suffices for a nonvanishing denominator. -/
theorem proper_q {u : QQt} (h : IsMono u) : Proper (macQ * u) := by
  refine ⟨IsMono.q.mul h, ?_⟩
  obtain ⟨a,b,rfl⟩ := h
  rw [← mul_assoc, ← pow_succ']
  exact one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (by omega))

/-- A factor of `t` suffices for a nonvanishing denominator. -/
theorem proper_t {u : QQt} (h : IsMono u) : Proper (macT * u) := by
  refine ⟨IsMono.t.mul h, ?_⟩
  obtain ⟨a,b,rfl⟩ := h
  rw [mul_left_comm, ← pow_succ']
  exact one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (by omega))

variable (h : PhysicalNodes (m+1) X Y)

include h in
/-- In the lower triangle the hook contains a factor of `q`. -/
theorem lower {i j : Fin (m+1)} (hji : j ≤ i) : Proper (X j / Y i) := by
  have he := proper_q (h.isMono_X_div_qY hji)
  rwa [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ macQ_ne_zero] at he

include h in
/-- The reversed upper triangle contains a factor of `t`. -/
theorem upper {i j : Fin (m+1)} (hij : i < j) : Proper (Y i / X j) := by
  have he := proper_t (h.isMono_Y_div_tX hij)
  rwa [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ macT_ne_zero] at he

include h in
/-- Distinct left endpoints differ by a product containing `q`. -/
theorem left_ratio {i j : Fin (m+1)} (hij : i < j) : Proper (X i / X j) := by
  have he := proper_q ((h.1 i).mul (h.isMono_Y_div_X hij))
  convert he using 1
  have := macQ_ne_zero
  have := h.Y_ne_zero i
  field_simp

include h in
/-- Distinct right endpoints differ by a product containing `t`. -/
theorem right_ratio {i j : Fin (m+1)} (hij : i < j) : Proper (Y i / Y j) := by
  have he := proper_t ((h.isMono_Y_div_tX hij).mul (h.isMono_X_div_Y (le_refl j)))
  convert he using 1
  have := macT_ne_zero
  have := h.X_ne_zero j
  field_simp

include h in
/-- The left and right endpoint lists are both injective. -/
theorem endpoints : Function.Injective X ∧ Function.Injective Y := by
  have aux (f : Fin (m+1) → QQt) (hf : ∀ i, f i ≠ 0)
      (hr : ∀ {i j}, i < j → Proper (f i / f j)) : Function.Injective f := by
    have hn {i j} (hij : i < j) : f i ≠ f j := by
      intro he
      exact (hr hij).2 (by rw [he, div_self (hf j), sub_self])
    intro i j he
    exact le_antisymm (le_of_not_gt fun hji => hn hji he.symm)
      (le_of_not_gt fun hij => hn hij he)
  exact ⟨aux X h.X_ne_zero (left_ratio h), aux Y h.Y_ne_zero (right_ratio h)⟩

include h in
/-- The normalized node lists are injective as well. -/
theorem injective_nodes : Function.Injective (row X Y) ∧ Function.Injective (col X) := by
  obtain ⟨hl,hr⟩ := endpoints h
  constructor
  · intro i j he
    apply hr
    exact inv_injective (mul_left_cancel₀ (h.X_ne_zero 0) (by
      simpa only [row, div_eq_mul_inv] using he))
  · intro i j he
    apply hl
    exact mul_right_cancel₀ (inv_ne_zero (h.X_ne_zero 0)) (by
      simpa only [col, div_eq_mul_inv] using he)

include h in
/-- Each row is an ordinary monomial and each column is the inverse of one. -/
theorem laurent_nodes :
    (∀ i, ∃ a b, row X Y i = qtMono a b) ∧ (∀ j, ∃ a b, col X j = qtMono a b) := by
  constructor
  · intro i
    obtain ⟨a,b,he⟩ := h.isMono_X_div_Y (Fin.zero_le i)
    exact ⟨a,b,by simpa [row, qtMono] using he⟩
  · intro j
    have hm : IsMono (X 0 / X j) := by
      rcases (Fin.zero_le j).eq_or_lt with he|he
      · rw [← he, div_self (h.X_ne_zero _)]
        exact IsMono.one
      · exact (left_ratio h he).1
    obtain ⟨a,b,he⟩ := hm
    refine ⟨-(a : ℤ), -(b : ℤ), ?_⟩
    rw [col, ← inv_div, he, qtMono, mul_inv, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]

include h in
/-- The square character `Mᵢⱼ` is `Xⱼ/Yᵢ`. -/
theorem square (i j : Fin (m+1)) : row X Y i * col X j = X j / Y i := by
  have := h.X_ne_zero 0
  unfold row col
  field_simp

include h in
/-- No square character equals one, including the omitted corner. -/
theorem no_poles (i j : Fin (m+1)) : 1 - row X Y i * col X j ≠ 0 := by
  rw [square h]
  rcases le_or_gt j i with hji|hij
  · exact (lower h hji).2
  · rw [← inv_div, ne_eq, sub_eq_zero, eq_comm, inv_eq_one, eq_comm, ← sub_eq_zero]
    exact (upper h hij).2

/-- The edge hook on the component is `t lᵢ`. -/
def evenHook (X Y : Fin (m+1) → QQt) (i : Fin (m+1)) : QQt := X i / (β * Y i)

/-- The edge hook across the gap is `q wᵢ`. -/
def oddHook (X Y : Fin (m+1) → QQt) (i : Fin m) : QQt := β * Y i.castSucc / X i.succ

/-- The ordinary pivot hook is the reciprocal of the path pivot. -/
def pivotHook (X Y : Fin (m+1) → QQt) : QQt := β * nodeProd (m+1) β X Y

include h in
/-- Even hooks have a positive `t` exponent, independently of ribbon width. -/
theorem even_proper (i : Fin (m+1)) : Proper (evenHook X Y i) := by
  convert proper_t (h.1 i) using 1
  unfold evenHook
  have := macT_ne_zero
  have := macQ_ne_zero
  field_simp

include h in
/-- Odd hooks have a positive `q` exponent, independently of gap size. -/
theorem odd_proper (i : Fin m) : Proper (oddHook X Y i) := by
  convert proper_q (h.2 i.castSucc i.succ rfl) using 1
  unfold oddHook
  have := macT_ne_zero
  field_simp

include h in
/-- Cancel the `t` in `β` against the first even hook. The pivot hook
therefore has a positive `q` exponent. -/
theorem pivot_proper : Proper (pivotHook X Y) := by
  unfold pivotHook nodeProd
  rw [← mul_prod_erase _ _ (mem_univ 0), ← mul_assoc]
  have he : β * (X 0 / (β * Y 0)) = X 0 / Y 0 := by
    have := macT_ne_zero
    have := macQ_ne_zero
    field_simp
  rw [he]
  have hr := IsMono.prod (univ.erase 0) (fun i _ => (even_proper h i).1)
  convert proper_q ((h.1 0).mul hr) using 1
  rw [← mul_assoc, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ macQ_ne_zero]
  rfl

include h in
/-- The product of even characters in the path convention is `D⁻¹`
in the ribbon convention. -/
theorem even_product :
    evenProduct β (row X Y) (col X) = (nodeProd (m+1) β X Y)⁻¹ := by
  rw [evenProduct, nodeProd, ← prod_inv_distrib]
  apply prod_congr rfl
  intro i _
  rw [square h, inv_div, div_div_eq_mul_div]

include h in
/-- The path pivot is `1/(βD)`. -/
theorem pivot_eq : pivot β (row X Y) (col X) = (pivotHook X Y)⁻¹ := by
  apply mul_left_cancel₀ (div_ne_zero macQ_ne_zero macT_ne_zero)
  rw [pivot, ← mul_assoc, ← pow_succ', weight_ones, even_product h, pivotHook, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (div_ne_zero macQ_ne_zero macT_ne_zero), one_mul]

end SymFun.HookRibbon.Path
