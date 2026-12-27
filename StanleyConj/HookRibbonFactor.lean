import StanleyConj.HookRibbonPieri

/-!
# The ribbon factorization of the Macdonald coefficient with a hook input

For every triple `((r+1, 1^l), ν; λ)` we factor the Macdonald coefficient
`G_T = ⟨J_μ J_ν, J_λ⟩_{q,t}`. If `λ/ν` contains a square of four cells, or the sizes do not match,
or the rank `a` (the number of active rows minus `l + 1`) is not in `0 ≤ a < p`, then `G_T = 0`.
Otherwise (`macPair_eq_outer_mul_activeFactor`)

`G_T = ∏_{i=1}^{r} (1 - q^i) ∏_{i=1}^{l} (1 - t^i) · outer ν λ · activeFactor p a`,

where `p` is the number of components of `λ/ν` and the active factor is taken at the nodes of the
first and last cells of the components. The outside factors are `2|λ| - p² - 1` binomials
`1 - q^u t^v` with `u, v ≥ 0`. This proves the statement `RibbonFactorizationExpansion`
(`ribbonFactorizationExpansion_of_hookSum`).

The input is the expansion of `J_{(r+1,1^l)}` in the products `e_s g_j` (`HookSum`). It is an
alternating sum over the products `e_s g_j` with `s > l`.

The factorization is Codex's (`bdd_hook_ribbons.md`, §3, (2), 12 December 2026, `52e4bc7`),
unpublished and ours. The proof here replaces the overlap calculation cited there by the path
formula of `HookRibbonPath`.
-/

open YoungDiagram Finset

noncomputable section

namespace SymFun.HookRibbon

local notation "β" => macQ / macT

variable {ν ρ lam : YoungDiagram}

/-- The scalar `∏_{i=1}^{r} (1 - q^i) ∏_{i=1}^{l} (1 - t^i)` in the hook expansion. -/
def hookScalar (r l : ℕ) : QQt :=
  (∏ i ∈ range r, (1 - macQ ^ (i + 1))) * ∏ i ∈ range l, (1 - macT ^ (i + 1))

/-- **The integral form of a hook as an alternating sum.** For every monic Macdonald family,

`J_{(r+1,1^l)} = ∏_{i=1}^{r} (1 - q^i) ∏_{i=1}^{l} (1 - t^i)
  ∑_{i=0}^{r} (-1)^i (1 - q^{r-i} t^{l+1+i}) e_{l+1+i} g_{r-i}`. -/
def HookSum : Prop :=
  ∀ P : YoungDiagram → SymFun QQt, IsMacdonaldP macQ macT P → ∀ r l : ℕ,
    macJ macQ macT P (hookShape r l) =
      hookScalar r l • ∑ i ∈ range (r + 1),
        ((-1) ^ i * (1 - macQ ^ (r - i) * macT ^ (l + 1 + i))) •
          (eFun (l + 1 + i) * gFun macQ macT (r - i))

/-- The scalar has a hook expansion of order `r + l`. -/
theorem hookScalar_hasHookExpansion (r l : ℕ) : HasHookExpansion (r + l) (hookScalar r l) := by
  have h1 := HasHookExpansion.prod (range r) (f := fun i => 1 - macQ ^ (i + 1)) fun i _ =>
    .one_sub_of_isMono ⟨i + 1, 0, by simp⟩
  have h2 := HasHookExpansion.prod (range l) (f := fun i => 1 - macT ^ (i + 1)) fun i _ =>
    .one_sub_of_isMono ⟨0, i + 1, by simp⟩
  rw [card_range] at h1 h2
  exact h1.mul h2

/-- The alternating combination of double Pieri sums for the hook `(r+1, 1^l)`. -/
def hookPieriSum (r l : ℕ) (ν lam : YoungDiagram) : QQt :=
  ∑ i ∈ range (r + 1),
    (-1) ^ i * (1 - macQ ^ (r - i) * macT ^ (l + 1 + i)) * pieriSum ν lam (l + 1 + i) (r - i)

/-- The Macdonald coefficient with a hook input as an alternating combination of double Pieri
sums. -/
theorem macPair_eq_hookPieriSum (hS : HookSum) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (r l : ℕ) (ν lam : YoungDiagram) :
    macPair macQ macT P (hookShape r l) ν lam =
      hookScalar r l * (macC macQ macT ν * ∏ s ∈ lam.cells, macUpper macQ macT lam s) *
        hookPieriSum r l ν lam := by
  have hN := MacCongruence.macdonald1995_vi_eq_6_19_norm_formula_holds P hP lam
  have hc := MacCongruence.macC_ne_zero lam
  have hsum : macJ macQ macT P (hookShape r l) * macJ macQ macT P ν =
      ∑ i ∈ range (r + 1), (hookScalar r l * macC macQ macT ν *
        ((-1) ^ i * (1 - macQ ^ (r - i) * macT ^ (l + 1 + i)))) •
          (P ν * eFun (l + 1 + i) * gFun macQ macT (r - i)) := by
    rw [hS P hP, macJ, smul_mul_smul_comm, sum_mul, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, smul_smul]
    congr 1
    ring
  rw [macPair, hsum, MacCongruence.macForm_sum_smul_left', hookPieriSum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [macJ, macForm_smul_right, macForm_mul_eFun_mul_gFun hP, hN]
  field_simp

/-- **The alternating combination of double Pieri sums is an active factor.** Let `λ/ν` have no
square, `|λ| = |ν| + r + l + 1` and let `λ/ν` have `a + l + 1` active rows. -/
theorem hookPieriSum_eq (h : Rib ν lam) {r l a : ℕ} (hsize : lam.size = ν.size + (l + 1) + r)
    (ha : a + (l + 1) = (actRows ν lam).card) :
    hookPieriSum r l ν lam = pathBase ν lam *
      ∑ d ∈ range (a + 1), (-1) ^ (a - d) *
        (1 - β ^ d * nodeProd (tops ν lam).card β (nodeX ν lam) (nodeY ν lam)) *
          chi (tops ν lam).card β (nodeX ν lam) (nodeY ν lam) d := by
  have hle := card_actRows_le h.le
  have har : a ≤ r := by omega
  rw [hookPieriSum, ← sum_subset (s₁ := range (a + 1))]
  · rw [← sum_range_reflect, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd' : d ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hd)
    rw [show a + 1 - 1 - d = a - d by omega,
      pieriSum_eq h (s := l + 1 + (a - d)) (j := r - (a - d)) (d := d) (by omega) (by omega),
      pow_mul_nodeProd h (s := l + 1 + (a - d)) (j := r - (a - d)) (d := d) (by omega) (by omega)]
    ring
  · exact range_subset_range.mpr (by omega)
  · intro i _ hi
    rw [mem_range, not_lt] at hi
    rw [pieriSum_eq_zero (by omega), mul_zero]

/-- With at most `l` active rows the combination is zero. -/
theorem hookPieriSum_eq_zero_of_card_le {r l : ℕ} (hl : (actRows ν lam).card ≤ l) :
    hookPieriSum r l ν lam = 0 :=
  sum_eq_zero fun i _ => by rw [pieriSum_eq_zero (by omega), mul_zero]

/-- A nonzero combination has matching sizes and no square. -/
theorem of_hookPieriSum_ne {r l : ℕ} (hne : hookPieriSum r l ν lam ≠ 0) :
    Rib ν lam ∧ lam.size = ν.size + (l + 1) + r := by
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ρ, h1, h2, h3⟩ := exists_of_pieriSum_ne (right_ne_zero_of_mul h)
  have := mem_range.mp hi
  exact ⟨h1.rib, by omega⟩

/-- For more elements than nodes there is no subset, and `χ_d = 0`. -/
theorem chi_eq_zero_of_lt {F : Type*} [Field F] {p d : ℕ} (h : p < d) (b : F) (X Y : Fin p → F) :
    chi p b X Y d = 0 := by
  rw [chi, powersetCard_eq_empty.mpr (by rwa [card_univ, Fintype.card_fin]), sum_empty, mul_zero]

/-- **The alternating sum of the active factor is zero for a rank at least `p`.** -/
theorem activeSum_eq_zero_of_le {F : Type*} [Field F] {p a : ℕ} {b : F} {X Y : Fin p → F}
    (h : DistinctNodes b X Y) (ha : p ≤ a) :
    ∑ d ∈ range (a + 1), (-1) ^ (a - d) * (1 - b ^ d * nodeProd p b X Y) * chi p b X Y d = 0 := by
  rw [← sum_subset (range_subset_range.mpr (Nat.succ_le_succ ha))]
  · have h1 := congrArg (fun x => (-1) ^ a * x) (sum_chi_eq_zero h)
    rw [mul_zero, mul_sum] at h1
    refine h1 ▸ sum_congr rfl fun d hd => ?_
    have hd' : d ≤ a := by have := mem_range.mp hd; omega
    have hs : (-1 : F) ^ a * (-1) ^ d = (-1) ^ (a - d) := by
      rw [← pow_add, show a + d = (a - d) + 2 * d by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        mul_one]
    rw [← hs]
    ring
  · intro d _ hd
    rw [mem_range, not_lt] at hd
    rw [chi_eq_zero_of_lt (by omega), mul_zero]

/-- **The active factor of rank at least `p` is zero.** -/
theorem activeFactor_eq_zero_of_le {F : Type*} [Field F] {p a : ℕ} {b : F} {X Y : Fin p → F}
    (h : DistinctNodes b X Y) (ha : p ≤ a) : activeFactor p a b X Y = 0 := by
  rw [activeFactor, activeSum_eq_zero_of_le h ha, mul_zero]

/-- **The ribbon factorization.** Let `λ/ν` have no square, `|λ| = |ν| + r + l + 1`, and let
`λ/ν` have `a + l + 1` active rows and `p` components. Then the Macdonald coefficient of
`((r+1, 1^l), ν; λ)` is the scalar of the hook times the outside factor times the active factor of
rank `a` at the nodes of the components. -/
theorem macPair_eq_outer_mul_activeFactor (hS : HookSum) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (h : Rib ν lam) {r l a : ℕ}
    (hsize : lam.size = ν.size + (l + 1) + r) (ha : a + (l + 1) = (actRows ν lam).card) :
    macPair macQ macT P (hookShape r l) ν lam =
      hookScalar r l * outer ν lam *
        activeFactor (tops ν lam).card a β (nodeX ν lam) (nodeY ν lam) := by
  have h1 := (macC_mul_pathBase h.le).trans hooks_eq_gridUnit_mul_outer
  rw [macPair_eq_hookPieriSum hS hP, hookPieriSum_eq h hsize ha, activeFactor, unitFactor_nodes]
  linear_combination hookScalar r l * (∑ d ∈ range (a + 1), (-1) ^ (a - d) *
    (1 - β ^ d * nodeProd (tops ν lam).card β (nodeX ν lam) (nodeY ν lam)) *
      chi (tops ν lam).card β (nodeX ν lam) (nodeY ν lam) d) * h1

/-- The outside factor together with the scalar of the hook has a hook expansion of order
`2|λ| - p² - 1`. -/
theorem outside_order {r l : ℕ} (hsize : lam.size = ν.size + (l + 1) + r) :
    ∃ e : ℕ, HasHookExpansion e (hookScalar r l * outer ν lam) ∧
      e + ((tops ν lam).card ^ 2 + 1) = 2 * lam.size := by
  refine ⟨_, (hookScalar_hasHookExpansion r l).mul outer_hasHookExpansion, ?_⟩
  have := card_outer (ν := ν) (lam := lam)
  omega

/-- **The ribbon factorization with the order of the outside factor**, from the alternating sum
for the hook. This is the statement `RibbonFactorizationExpansion`. -/
theorem ribbonFactorizationExpansion_of_hookSum (hS : HookSum) : RibbonFactorizationExpansion := by
  intro P hP r l ν lam
  by_cases h0 : macPair macQ macT P (hookShape r l) ν lam = 0
  · exact Or.inl h0
  · right
    have hne : hookPieriSum r l ν lam ≠ 0 := by
      rw [macPair_eq_hookPieriSum hS hP] at h0
      exact right_ne_zero_of_mul h0
    obtain ⟨hrib, hsize⟩ := of_hookPieriSum_ne hne
    have hl : l < (actRows ν lam).card := by
      by_contra hl
      exact hne (hookPieriSum_eq_zero_of_card_le (not_lt.mp hl))
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hl)
    have hf := macPair_eq_outer_mul_activeFactor hS hP hrib hsize ha.symm
    obtain ⟨e, he, hoe⟩ := outside_order (ν := ν) (lam := lam) (r := r) (l := l) hsize
    refine ⟨_, a, _, _, _, e, ?_, physicalNodes, he, hoe, hf⟩
    by_contra hap
    exact h0 (hf.trans (by
      rw [activeFactor_eq_zero_of_le physicalNodes.distinct (not_lt.mp hap), mul_zero]))

end SymFun.HookRibbon
