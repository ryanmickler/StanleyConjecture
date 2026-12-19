import StanleyConj.Hook21MacFamily

/-!
# The Macdonald coefficient on a vertical hook strip

This is §2, equation (3), of our `notes/hook_family/double_pieri.md` (version of 12 December 2026),
with `k+2` in place of the note's hook size and ordinary hooks `1-q^a t^b`.
We use I. G. Macdonald, [*Symmetric Functions and Hall Polynomials*](https://math.berkeley.edu/~corteel/MATH249/macdonald.pdf#page=351),
2nd ed. (1995), VI (6.23), (6.24)(iv), pp. 340–341 and VI (8.1), p. 352,
through `Hook21MacBox` and `Hook21MacPieri`. We split off the hooks common
to all paths before evaluating the remaining sum of ratios.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr.Hook21Mac

open Zeta Hook21.TwoColAux

/-- The lower hooks of the first column below its corner, in increasing
order of leg. The product is one for `k=0`. -/
def hookTail (k : ℕ) : QQt := ∏ i ∈ Finset.range k, (1 - macT ^ (i + 1))

/-- The pivot, the isolated box and the column tail account for all lower
hooks of `(2,1^k)`. -/
theorem macC_hook21 (k : ℕ) :
    macC macQ macT (hook21 k) = (1 - macQ * macT ^ (k + 1)) * (1 - macT) * hookTail k := by
  let f (i : ℕ) := (k - i, 0)
  have hset : (hook21 k).cells = insert (0, 0) (insert (0, 1) ((Finset.range k).image f)) := by
    ext ⟨i, j⟩
    simp only [mem_cells, mem_hook21, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      f, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hi : i = 0
      · omega
      · exact Or.inr (Or.inr ⟨k - i, by omega, by omega, by omega⟩)
    · rintro (h | h | ⟨r, h, hi, hj⟩) <;> omega
  have h00 : (0, 0) ∉ insert (0, 1) ((Finset.range k).image f) := by
    simp [f]
    omega
  have h01 : (0, 1) ∉ (Finset.range k).image f := by simp [f]
  have hinj : Set.InjOn f (Finset.range k) := by
    intro i hi j hj h
    have := (Prod.mk.inj h).1
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    omega
  have hr : (hook21 k).rowLen 0 = 2 := rowLen_eq_of_iff fun j => by rw [mem_hook21]; omega
  have hc : (hook21 k).colLen 0 = k + 1 := colLen_eq_of_iff fun i => by rw [mem_hook21]; omega
  have hc' : (hook21 k).colLen 1 = 1 := colLen_eq_of_iff fun i => by rw [mem_hook21]; omega
  have htail (i : ℕ) (hi : i ∈ Finset.range k) :
      macLower macQ macT (hook21 k) (f i) = 1 - macT ^ (i + 1) := by
    rw [Finset.mem_range] at hi
    have hr' : (hook21 k).rowLen (k - i) = 1 :=
      rowLen_eq_of_iff fun j => by rw [mem_hook21]; omega
    simp [macLower, arm, leg, f, hr', hc, show k + 1 - (k - i) - 1 = i by omega]
  rw [macC, hset, Finset.prod_insert h00, Finset.prod_insert h01, Finset.prod_image hinj,
    Finset.prod_congr rfl htail, ← mul_assoc]
  simp [hookTail, macLower, arm, leg, hr, hc, hc']

variable {μ lam : YoungDiagram} {k n : ℕ}

/-- The full-strip Pieri coefficient is nonzero in the generic field.
Its cell factors are ratios of nonzero Macdonald hook quotients. -/
theorem vPieriCoeff_ne_zero (hs : KTT.IsVerticalStrip μ lam) : vPieriCoeff μ lam ≠ 0 := by
  rw [macdonald1995_vi_eq_6_23_psi_prime_cell_form hs.1 hs.2, psiBox]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
    div_ne_zero (MacDual.macBox_ne_zero _ _) (MacDual.macBox_ne_zero _ _)

/-- A cell in an active column and an inactive row is present at both
endpoints. This criterion is the switch of hooks in the physical product. -/
theorem colNotRow_iff_state (c : ℕ × ℕ) :
    c ∈ colNotRow μ lam ↔ c ∈ lam.cells ∧ stateUMu μ lam c := by
  rcases c with ⟨i,j⟩
  rw [Jack613Aux.mem_colNotRow, mem_cells, mem_iff_lt_rowLen, stateUMu, stripRow,
    mem_stripCols_iff]

/-- The two endpoint products with the full-strip switches already applied.
At a switched cell `μ` uses its upper hook and `λ` uses its lower hook. -/
def stripProduct (μ lam : YoungDiagram) : QQt := by
  classical
  exact (∏ c ∈ μ.cells, if stateUMu μ lam c then macUpper macQ macT μ c
      else macLower macQ macT μ c) *
    (∏ c ∈ lam.cells, if stateUMu μ lam c then macLower macQ macT lam c
      else macUpper macQ macT lam c)

/-- The product `D` from the hook calculation is the product of the input
lower hooks, output upper hooks and the full-strip Pieri coefficient.
In particular all denominators in the single-strip term cancel cellwise. -/
theorem stripProduct_eq (hs : KTT.IsVerticalStrip μ lam) :
    stripProduct μ lam = macC macQ macT μ * macCU lam * vPieriCoeff μ lam := by
  classical
  have hm : colNotRow μ lam ⊆ μ.cells := by
    intro c hc
    obtain ⟨hl, _, hr⟩ := (colNotRow_iff_state c).mp hc
    exact (Link.mem_iff_of_not_stripRow hs.1 hr).mpr hl
  have hl : colNotRow μ lam ⊆ lam.cells := Finset.filter_subset _ _
  have eqμ : (∏ c ∈ μ.cells, if stateUMu μ lam c then macUpper macQ macT μ c
        else macLower macQ macT μ c) =
      macC macQ macT μ / ∏ c ∈ colNotRow μ lam, macBox μ c := by
    rw [macC, ← Finset.prod_sdiff hm (f := macLower macQ macT μ),
      ← Finset.prod_sdiff hm (f := fun c => if stateUMu μ lam c then macUpper macQ macT μ c
        else macLower macQ macT μ c), mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    · apply Finset.prod_congr rfl
      intro c hc
      obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hc
      exact if_neg fun hu => hn ((colNotRow_iff_state c).mpr ⟨hs.1 h, hu⟩)
    · apply Finset.prod_congr rfl
      intro c hc
      rw [if_pos ((colNotRow_iff_state c).mp hc).2, MacDual.macBox_eq (hm hc)]
      change _ = _ / (macLower macQ macT μ c / macUpper macQ macT μ c)
      have hn : macLower macQ macT μ c ≠ 0 := BoxAux.hL_ne_zero _ _
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hn]
  have eqL : (∏ c ∈ lam.cells, if stateUMu μ lam c then macLower macQ macT lam c
        else macUpper macQ macT lam c) =
      macCU lam * ∏ c ∈ colNotRow μ lam, macBox lam c := by
    rw [macCU, ← Finset.prod_sdiff hl (f := macUpper macQ macT lam),
      ← Finset.prod_sdiff hl (f := fun c => if stateUMu μ lam c then macLower macQ macT lam c
        else macUpper macQ macT lam c), mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · apply Finset.prod_congr rfl
      intro c hc
      obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hc
      exact if_neg fun hu => hn ((colNotRow_iff_state c).mpr ⟨h, hu⟩)
    · apply Finset.prod_congr rfl
      intro c hc
      rw [if_pos ((colNotRow_iff_state c).mp hc).2, MacDual.macBox_eq (hl hc)]
      change _ = _ * (macLower macQ macT lam c / macUpper macQ macT lam c)
      exact (mul_div_cancel₀ _ (show macUpper macQ macT lam c ≠ 0 from BoxAux.hU_ne_zero _ _)).symm
  rw [stripProduct, eqμ, eqL, macdonald1995_vi_eq_6_23_psi_prime_cell_form hs.1 hs.2,
    psiBox, Finset.prod_div_distrib]
  ring

variable (hn : (KTT.stripCols μ lam).card = n)

/-- The normalized contribution of the chain whose last box is in column `j`.
The factor `(1-t)/(1-q)` accounts for the corner hook in the second input. -/
def chainRatio (hs : KTT.IsVerticalStrip μ lam) (j : Fin n) : QQt :=
  (1 - macT) / (1 - macQ) *
    (vPieriCoeff μ (rho hn hs j) * vPieriCoeff (rho hn hs j) lam / vPieriCoeff μ lam)

/-- The monic coefficient on a vertical strip is the sum over its active
columns minus the column correction. Each intermediate occurs exactly once. -/
theorem gPM_of_vertical (hs : KTT.IsVerticalStrip μ lam) (hsize : lam.size = μ.size + (k + 2)) :
    gPM k μ lam =
      (∑ j : Fin n, vPieriCoeff μ (rho hn hs j) * vPieriCoeff (rho hn hs j) lam) -
        cKM k * vPieriCoeff μ lam := by
  have hv : lam ∈ vStrips μ (k + 2) := by
    simp only [vStrips, Finset.mem_filter, PairForm.mem_partitionsOf]
    exact ⟨hsize, hs⟩
  rw [gPM, if_pos hv, sum_rho hn hs hsize
    (fun ρ => vPieriCoeff μ ρ * vPieriCoeff ρ lam)]

/-- Equation (3) for the Macdonald coefficient at any vertical `(k+2)`-strip.
The entire subtraction is confined to the bracket. The prefactor consists
of ordinary physical hooks, including the switches from `stripProduct`. -/
theorem macPair_vertical {P : YoungDiagram → SymFun QQt} (hP : IsMacdonaldP macQ macT P)
    (hs : KTT.IsVerticalStrip μ lam) (hsize : lam.size = μ.size + (k + 2)) :
    macPair macQ macT P μ (hook21 k) lam =
      stripProduct μ lam * (1 - macQ) * hookTail k *
        ((1 - macQ * macT ^ (k + 1)) * (∑ j : Fin n, chainRatio hn hs j) -
          (1 - macT ^ (k + 2))) := by
  have hq : 1 - macQ ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := 0) (Or.inl one_ne_zero)
  have ht : 1 - macT ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)
  have hp : 1 - macQ * macT ^ (k + 1) ≠ 0 := by
    simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := k + 1) (Or.inl one_ne_zero)
  have hv := vPieriCoeff_ne_zero hs
  rw [macPair_hook21 hP, macC_hook21, gPM_of_vertical hn hs hsize, cKM_eq, stripProduct_eq hs]
  simp only [chainRatio, ← Finset.mul_sum, ← Finset.sum_div]
  field_simp

/-- At a physical column, multiplying its diagonal label by `t/q` gives
`t` raised to the number of boxes added in that column. -/
theorem diagonal_character (i : Fin n) :
    macT / macQ * (zetaRowQ μ lam hn i * zetaColQ μ lam hn i) =
      macT ^ (lam.colLen (compCol μ lam hn i) - μ.colLen (compCol μ lam hn i)) := by
  have hi := ff_lt_ee hn i
  unfold zetaRowQ zetaColQ firstRow lastRow
  rw [mul_mul_mul_comm (macQ ^ _) (macT ^ _) (macQ ^ _) (macT ^ _),
    ← zpow_add₀ macQ_ne_zero, ← zpow_add₀ macT_ne_zero, ← zpow_natCast macT,
    Int.natCast_sub hi.le]
  rw [show (compCol μ lam hn i : ℤ) + 1 + -(compCol μ lam hn i : ℤ) = 1 by omega, zpow_one]
  rw [show -((μ.colLen (compCol μ lam hn i) : ℤ) + 1) +
      ((lam.colLen (compCol μ lam hn i) : ℤ) - 1 + 1) =
      ((lam.colLen (compCol μ lam hn i) : ℤ) - μ.colLen (compCol μ lam hn i)) - 1 by omega,
    zpow_sub₀ macT_ne_zero, zpow_one]
  have hq := macQ_ne_zero
  have ht := macT_ne_zero
  field_simp

/-- The diagonal product in the column correction of `PMacF` is `t^(k+2)`.
The sum of the column heights is the number of boxes of the strip. -/
theorem diagonal_product (hs : KTT.IsVerticalStrip μ lam) (hsize : lam.size = μ.size + (k + 2)) :
    (macT / macQ) ^ n * (∏ i : Fin n, zetaRowQ μ lam hn i * zetaColQ μ lam hn i) =
      macT ^ (k + 2) := by
  have hpow : (macT / macQ) ^ n = ∏ _i : Fin n, macT / macQ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib]
  simp_rw [diagonal_character hn]
  rw [← prod_stripCols hn (fun c => macT ^ (lam.colLen c - μ.colLen c)),
    Finset.prod_pow_eq_pow_sum, ← KTT.card_skew_eq_sum,
    Finset.card_sdiff_of_subset (cells_subset_iff.mpr hs.1)]
  unfold YoungDiagram.size at hsize
  rw [hsize, Nat.add_sub_cancel_left]

/-- The pivot monomial is `qt^(k+1)`. The exponent of `t/q` is one
smaller than that in the column correction. -/
theorem pivot_product (hs : KTT.IsVerticalStrip μ lam) (hsize : lam.size = μ.size + (k + 2))
    (hpos : 0 < n) :
    (macT / macQ) ^ (n - 1) * (∏ i : Fin n, zetaRowQ μ lam hn i * zetaColQ μ lam hn i) =
      macQ * macT ^ (k + 1) := by
  apply mul_left_cancel₀ (div_ne_zero macT_ne_zero macQ_ne_zero)
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, diagonal_product hn hs hsize,
    ← mul_assoc, div_mul_cancel₀ _ macQ_ne_zero, ← pow_succ']

/-- The window formula on the physical strip has the same pivot and
column correction as the vertical Pieri formula. Its residue sum includes
the power of `q/t` from equation (5) of the hook calculation. -/
theorem PMacF_of_vertical (hs : KTT.IsVerticalStrip μ lam)
    (hsize : lam.size = μ.size + (k + 2)) (hpos : 0 < n) :
    PMacF n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) (macT / macQ) =
      UnFn n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) *
        ((1 - macQ * macT ^ (k + 1)) * ((macT / macQ)⁻¹ ^ (n - 1) *
          gMacF n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) (macT / macQ)) -
          (1 - macT ^ (k + 2))) := by
  rw [PMacF, pivot_product hn hs hsize hpos, diagonal_product hn hs hsize, mul_comm _ (1 - _)]

end UnionCorr.Hook21Mac
