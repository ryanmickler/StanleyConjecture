import StanleyConj.MacdonaldFlowVerticalRows

/-!
# The physical residual strip factors

We compare the residual strip of `f8eca6e:notes/bdd_triple_kernel.md`,
§5, with Macdonald VI (6.23) in its cell form. Reflecting each interval
of shifts gives the rows in its physical column. For each pair, one
orientation supplies the old box factors, and the other completes the
quotient of the two boundary interactions.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- The normalized monomial for row r in physical column j and observer i. -/
def monomial (ν : YoungDiagram) (i j r : ℕ) : QQt :=
  macQ ^ ((i:ℤ) - j) * macT ^ ((r:ℤ) + 1 - ν.colLen i)

/-- Residual contribution of row r in column j to the factor observed at i. -/
def linear (ν : YoungDiagram) (i j r : ℕ) : QQt := cross (monomial ν i j r) 1

/-- The contribution of the segment in column j to the factor observed
at i. The empty interval is allowed. -/
def segment (ν ρ : YoungDiagram) (i j : ℕ) : QQt :=
  ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j), linear ν i j r

/-- A factor on or below the diagonal is an inverse b factor when the
row lies at or above the old top of the observing column. -/
theorem linear_ge {i j r : ℕ} (hij : j ≤ i) (hr : ν.colLen i ≤ r) :
    linear ν i j r = (bN (i-j) (r - ν.colLen i))⁻¹ := by
  rw [linear, monomial, show (i:ℤ) - j = ((i-j:ℕ):ℤ) by omega,
    show (r:ℤ) + 1 - ν.colLen i = ((r - ν.colLen i + 1 : ℕ):ℤ) by omega,
    zpow_natCast, zpow_natCast]
  simpa only [mul_one] using cross_left (i-j) (r - ν.colLen i) (one_ne_zero : (1:QQt) ≠ 0)

/-- A factor above the diagonal is β times an old box factor if the
row lies below the old top of the observing column. -/
theorem linear_lt {i j r : ℕ} (hij : i < j) (hr : r < ν.colLen i) :
    linear ν i j r = beta * bN (j-i-1) (ν.colLen i - r - 1) := by
  let z := macQ ^ (j-i-1+1) * macT ^ (ν.colLen i - r - 1)
  have hz : z ≠ 0 := mul_ne_zero (pow_ne_zero _ macQ_ne_zero) (pow_ne_zero _ macT_ne_zero)
  have he : monomial ν i j r = z⁻¹ := by
    rw [monomial, show (i:ℤ) - j = -((j-i-1+1:ℕ):ℤ) by omega,
      show (r:ℤ) + 1 - ν.colLen i = -((ν.colLen i - r - 1 : ℕ):ℤ) by omega,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv]
  rw [linear, he, ← cross_right _ _ (inv_ne_zero hz)]
  change _ = cross z⁻¹ (z * z⁻¹)
  rw [mul_inv_cancel₀ hz]

/-- Reflect the rows of a segment and translate by the ending height.
The product runs through exactly the indicated interval of leg lengths. -/
theorem reflect_interval (f : ℕ → QQt) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (∏ r ∈ Ico a b, f (d-r-1)) = ∏ l ∈ Ico (d-b) (d-a), f l := by
  refine prod_bij' (fun r _ => d-r-1) (fun l _ => d-l-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> intro r hr <;> simp only [mem_Ico] at * <;> omega

/-- An interval of b factors is a quotient of initial intervals. -/
theorem levels_div (u : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∏ r ∈ Ico a b, bN u r) = levels u b / levels u a := by
  have hn := levels_ne u a
  apply (eq_div_iff hn).mpr
  rw [mul_comm, levels, levels, prod_range_mul_prod_Ico _ hab]

/-- Translate an interval of rows to one of leg lengths, starting from d. -/
theorem translate_interval (f : ℕ → QQt) {a b d : ℕ} (hda : d ≤ a) :
    (∏ r ∈ Ico a b, f (r-d)) = ∏ l ∈ Ico (a-d) (b-d), f l := by
  refine prod_bij' (fun r _ => r-d) (fun l _ => l+d)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> intro r hr <;> simp only [mem_Ico] at * <;> omega

/-- On the diagonal the two row orders give the same product. -/
theorem segment_diag (h : ν ≤ ρ) (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) (j : ℕ) :
    segment ν ρ j j = rowFactor ν ρ j j := by
  have hl := colLen_mono h j
  have he (r : ℕ) (hr : r ∈ Ico (ν.colLen j) (ρ.colLen j)) :
      linear ν j j r = (bN 0 (r-ν.colLen j))⁻¹ := by
    rw [linear_ge le_rfl (mem_Ico.mp hr).1, Nat.sub_self]
  rw [segment, prod_congr rfl he, rowFactor_diag hv, reflect_interval (fun l => (bN 0 l)⁻¹) hl le_rfl,
    translate_interval (fun l => (bN 0 l)⁻¹) le_rfl, Nat.sub_self, Nat.sub_self]

/-- The two orientations of a pair give the row factors and one
quotient of boundary interactions. The intermediate leg interval
ending at the new left height minus the old right height cancels. -/
theorem segment_pair (h : ν ≤ ρ) (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1)
    {i j : ℕ} (hij : i < j) :
    segment ν ρ i j * segment ν ρ j i =
      rowFactor ν ρ i j * rowFactor ν ρ j i * (pair ρ i j / pair ν i j) := by
  have h1 := colLen_mono h i
  have h2 := colLen_mono h j
  have h3 := ν.colLen_anti i j hij.le
  have h4 := ρ.colLen_anti i j hij.le
  have he (r : ℕ) (hr : r ∈ Ico (ν.colLen j) (ρ.colLen j)) :=
    linear_lt hij ((mem_Ico.mp hr).2.trans_le (vertical_bound hv hij))
  have hf (r : ℕ) (hr : r ∈ Ico (ν.colLen i) (ρ.colLen i)) :=
    linear_ge hij.le (h3.trans (mem_Ico.mp hr).1)
  rw [segment, segment, prod_congr rfl he, prod_congr rfl hf, prod_mul_distrib, prod_const,
    Nat.card_Ico, rowFactor_left hv hij, rowFactor_right hv hij, mul_one, prod_div_distrib,
    reflect_interval (bN (j-i)) h2 h4, levels_div _ (by omega),
    prod_inv_distrib, translate_interval (bN (j-i)) h3, levels_div _ (by omega),
    pair, pair, pow_sub₀ _ beta_ne h2]
  field_simp [beta_ne, levels_ne]

/-- When the terminal shape is a vertical strip, the full array of
segments is its Pieri coefficient times the boundary ratio. -/
theorem Covers.segment_product {c : Fin n ↪o ℕ} (hc : Covers c ν ρ) (h : ν ≤ ρ)
    (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) :
    (∏ i, ∏ j, segment ν ρ (c i) (c j)) =
      vPieriCoeff ν ρ * (boundary c ρ / boundary c ν) := by
  have he : (∏ i, ∏ j, segment ν ρ (c i) (c j)) =
      (vPieriCoeff ν ρ * (hooks c ν / hooks c ρ)) * (pairs c ρ / pairs c ν) := by
    rw [hc.vertical_square h hv, prod_square, prod_square _ (fun i j => rowFactor ν ρ (c i) (c j))]
    simp_rw [segment_diag h hv]
    rw [mul_assoc, pairs, pairs, ← prod_div_distrib]
    apply congrArg (_ * ·)
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_div_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun j hj => segment_pair h hv (c.strictMono (mem_filter.mp hj).2)
  rw [he, boundary, boundary]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The factor in a lattice box, reflected from the shift level to
the physical row. Here p is below the available column height. -/
theorem physical_linear (i j : Fin (growingColumns ν lam)) {p : ℕ}
    (hp : p < height ν lam j) :
    (1 - u ^ p * (Znode ν lam i * Xnode ν lam j)) /
      (1 - u ^ p * (Znode ν lam i * Xnode ν lam j) / beta) =
      linear ν (column ν lam i) (column ν lam j) (lam.colLen (column ν lam j) - p - 1) := by
  have he : monomial ν (column ν lam i) (column ν lam j)
      (lam.colLen (column ν lam j) - p - 1) =
      u ^ p * (Znode ν lam i * Xnode ν lam j) / beta := by
    rw [normalized_node, monomial]
    unfold height at hp
    congr 2
    omega
  rw [linear, cross, he, mul_div_cancel₀ _ beta_ne]

/-- The shifts beginning at a and ending just below the available
height enumerate the residual physical rows in reverse order. -/
theorem physical_segment (i j : Fin (growingColumns ν lam)) {p d : ℕ}
    (hp : p + d = lam.colLen (column ν lam j)) (hd : ν.colLen (column ν lam j) ≤ d) :
    stripBox (height ν lam j) p (Znode ν lam i * Xnode ν lam j) =
      ∏ r ∈ Ico (ν.colLen (column ν lam j)) d, linear ν (column ν lam i) (column ν lam j) r := by
  have hg := column_grows ν lam j
  have h1 : p ≤ height ν lam j := by unfold height; omega
  have h2 : height ν lam j ≤ lam.colLen (column ν lam j) := Nat.sub_le _ _
  rw [stripBox, ← prod_div_distrib, prod_congr rfl (fun l hl =>
    physical_linear i j (mem_Ico.mp hl).2), reflect_interval _ h1 h2]
  unfold height
  rw [Nat.sub_sub_self hg.le, ← hp, Nat.add_sub_cancel_left]

/-- If two adjacent columns overlap then a numerator in the left
observer and right segment vanishes in the first forbidden row. -/
theorem physical_zero (i : ℕ) (d : ℕ) (hd : ν.colLen i < d) :
    (∏ r ∈ Ico (ν.colLen (i+1)) d, linear ν i (i+1) r) = 0 := by
  refine prod_eq_zero (mem_Ico.mpr ⟨ν.colLen_anti i (i+1) (by omega),hd⟩) ?_
  have he : beta * monomial ν i (i+1) (ν.colLen i) = 1 := by
    rw [monomial, show ((i:ℤ) - ↑(i+1:ℕ)) = -1 by omega,
      show (ν.colLen i:ℤ) + 1 - ν.colLen i = 1 by omega, zpow_neg_one, zpow_one, beta]
    field_simp [macQ_ne_zero,macT_ne_zero]
  rw [linear, cross, he, sub_self, zero_div]
end MacdonaldFlow.Strip
