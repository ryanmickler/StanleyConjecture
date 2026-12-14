import StanleyConj.MacdonaldFlowVerticalRows

/-!
# The residual strip product as a vertical Pieri coefficient

This module evaluates the residual strip product of `StanleyConj.MacdonaldFlowEndpoint` row by row.
At a lattice box (i, j) the strip box factor for shift p is the product of the factors
ℓ_{c_i}(c_j, r) over the rows V_j ≤ r < L_j − p of column c_j
(`MacdonaldFlow.Strip.physical_segment`). For a diagram ρ with ρ/ν a vertical strip, the product
of these segments over all ordered pairs of columns in c is ψ′_{ρ/ν} · D_c(ρ)/D_c(ν)
(`MacdonaldFlow.Strip.Covers.segment_product`). In each unordered pair one orientation gives the row
factors of `StanleyConj.MacdonaldFlowVerticalRows` and the other completes the ratio of the pair
factors π_ρ/π_ν. For adjacent columns i and i + 1, a segment of column i + 1 observed at i
is zero if it reaches the row ν′_i (`MacdonaldFlow.Strip.physical_zero`).

## Main results

* `MacdonaldFlow.Strip.physical_segment`: the strip box factor at a lattice box is a product of the
  factors ℓ over rows of a column of the diagram.
* `MacdonaldFlow.Strip.segment_pair`: for columns i < j, the two orientations of the pair give
  R(i, j) R(j, i) · π_ρ(i, j)/π_ν(i, j).
* `MacdonaldFlow.Strip.Covers.segment_product`: for a vertical strip ρ/ν, the product of all
  segments is ψ′_{ρ/ν} · D_c(ρ)/D_c(ν).
* `MacdonaldFlow.Strip.physical_zero`: a segment product of adjacent columns is zero if it reaches
  the row ν′_i of the left column.

## Notation

Columns and rows are numbered from zero, and ν′_j is the height of column j of ν. Write
u := t⁻¹ and β := q/t. For an observing column i, a column j and a row r, put

m_i(j, r) := q^{i−j} t^{r+1−ν′_i} and ℓ_i(j, r) := (1 − β m_i(j, r))/(1 − m_i(j, r))

(`MacdonaldFlow.Strip.monomial`, `MacdonaldFlow.Strip.linear`). The segment of column j observed
at i is S_i(j) := ∏_{ν′_j ≤ r < ρ′_j} ℓ_i(j, r) (`MacdonaldFlow.Strip.segment`). b(a, l), R,
π, D_c and ψ′_{ρ/ν} are as in `StanleyConj.MacdonaldFlowStripBoundary` and
`StanleyConj.MacdonaldFlowVerticalRows`. For the growing columns c_0 < ⋯ < c_{n−1} of λ/ν,
V_j, L_j and h_j := L_j − V_j are the heights of column c_j in ν and λ and their difference.
The source and sink nodes are X_j := t^{L_j}/q^{c_j} and Z_i := q^{c_i+1}/t^{V_i+1}
(`MacdonaldFlow.Xnode`, `MacdonaldFlow.Znode`). For a height h, a shift p ≤ h and a value v, the
strip box factor is ∏_{p ≤ m < h} (1 − u^m v)/(1 − u^m v/β) (`MacdonaldFlow.stripBox`).

## Sources

The residual strip and its cancellation are in the note `bdd_triple_kernel.md`, §5, on the unpushed
branch `codex/bdd-circular-lattice` (commit `f8eca6e`). The vertical Pieri coefficient is Macdonald,
*Symmetric Functions and Hall Polynomials*, 2nd ed. (1995), VI (6.13), p. 336, with the cell form VI
(6.23), p. 340. The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- The monomial m_i(j, r) := q^{i−j} t^{r+1−ν′_i} of row r in column j, observed at column
i, with integer exponents. -/
def monomial (ν : YoungDiagram) (i j r : ℕ) : QQt :=
  macQ ^ ((i:ℤ) - j) * macT ^ ((r:ℤ) + 1 - ν.colLen i)

/-- The factor ℓ_i(j, r) := (1 − β m_i(j, r))/(1 − m_i(j, r)) of row r in column j, observed
at column i. -/
def linear (ν : YoungDiagram) (i j r : ℕ) : QQt := cross (monomial ν i j r) 1

/-- The segment S_i(j) := ∏_{ν′_j ≤ r < ρ′_j} ℓ_i(j, r) of the new rows of column j from ν to ρ,
observed at column i. The product is empty if column j does not grow. -/
def segment (ν ρ : YoungDiagram) (i j : ℕ) : QQt :=
  ∏ r ∈ Ico (ν.colLen j) (ρ.colLen j), linear ν i j r

/-- If j ≤ i and ν′_i ≤ r, then ℓ_i(j, r) = b(i − j, r − ν′_i)⁻¹. -/
theorem linear_ge {i j r : ℕ} (hij : j ≤ i) (hr : ν.colLen i ≤ r) :
    linear ν i j r = (bN (i-j) (r - ν.colLen i))⁻¹ := by
  rw [linear, monomial, show (i:ℤ) - j = ((i-j:ℕ):ℤ) by omega,
    show (r:ℤ) + 1 - ν.colLen i = ((r - ν.colLen i + 1 : ℕ):ℤ) by omega,
    zpow_natCast, zpow_natCast]
  simpa only [mul_one] using cross_left (i-j) (r - ν.colLen i) (one_ne_zero : (1:QQt) ≠ 0)

/-- If i < j and r < ν′_i, then ℓ_i(j, r) = β b(j − i − 1, ν′_i − r − 1). The factor
b(j − i − 1, ν′_i − r − 1) is the box factor in ν of the cell (r, i) when row r of ν ends in
column j − 1. -/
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

/-- For a ≤ b ≤ d, ∏_{a ≤ r < b} f(d − r − 1) = ∏_{d−b ≤ l < d−a} f(l). The substitution
l := d − r − 1 reverses the interval. -/
theorem reflect_interval (f : ℕ → QQt) {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (∏ r ∈ Ico a b, f (d-r-1)) = ∏ l ∈ Ico (d-b) (d-a), f l := by
  refine prod_bij' (fun r _ => d-r-1) (fun l _ => d-l-1)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> intro r hr <;> simp only [mem_Ico] at * <;> omega

/-- For natural numbers e and m ≤ m′, ∏_{m ≤ r < m′} b(e, r) = ℓ(e, m′)/ℓ(e, m), where
ℓ(e, d) := ∏_{r<d} b(e, r). -/
theorem levels_div (u : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∏ r ∈ Ico a b, bN u r) = levels u b / levels u a := by
  have hn := levels_ne u a
  apply (eq_div_iff hn).mpr
  rw [mul_comm, levels, levels, prod_range_mul_prod_Ico _ hab]

/-- For d ≤ a, ∏_{a ≤ r < b} f(r − d) = ∏_{a−d ≤ l < b−d} f(l). -/
theorem translate_interval (f : ℕ → QQt) {a b d : ℕ} (hda : d ≤ a) :
    (∏ r ∈ Ico a b, f (r-d)) = ∏ l ∈ Ico (a-d) (b-d), f l := by
  refine prod_bij' (fun r _ => r-d) (fun l _ => l+d)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> intro r hr <;> simp only [mem_Ico] at * <;> omega

/-- Let ν ⊆ ρ with ρ/ν a vertical strip. Then S_j(j) = R(j, j): both are ∏ b(0, l)⁻¹ over
the same interval of legs l, taken in opposite orders. -/
theorem segment_diag (h : ν ≤ ρ) (hv : ∀ r, ρ.rowLen r ≤ ν.rowLen r + 1) (j : ℕ) :
    segment ν ρ j j = rowFactor ν ρ j j := by
  have hl := colLen_mono h j
  have he (r : ℕ) (hr : r ∈ Ico (ν.colLen j) (ρ.colLen j)) :
      linear ν j j r = (bN 0 (r-ν.colLen j))⁻¹ := by
    rw [linear_ge le_rfl (mem_Ico.mp hr).1, Nat.sub_self]
  rw [segment, prod_congr rfl he, rowFactor_diag hv, reflect_interval (fun l => (bN 0 l)⁻¹) hl le_rfl,
    translate_interval (fun l => (bN 0 l)⁻¹) le_rfl, Nat.sub_self, Nat.sub_self]

/-- Let ν ⊆ ρ with ρ/ν a vertical strip, and let i < j. Then
S_i(j) S_j(i) = R(i, j) R(j, i) · π_ρ(i, j)/π_ν(i, j). Every row of S_i(j) is below ν′_i
(`MacdonaldFlow.Strip.vertical_bound`), so `MacdonaldFlow.Strip.linear_lt` writes S_i(j) as
β^{ρ′_j − ν′_j} times the box factors of ν in R(i, j). `MacdonaldFlow.Strip.linear_ge` writes
S_j(i) as a product of factors b(j − i, l)⁻¹. The remaining products of b(j − i, l) over
intervals of legs combine to π_ρ(i, j)/π_ν(i, j). The factor R(j, i) equals one
(`MacdonaldFlow.Strip.rowFactor_right`) and appears so that the identity matches
`MacdonaldFlow.Strip.Covers.vertical_square`. -/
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

/-- Let ν ⊆ ρ with ρ/ν a vertical strip, and let c cover the step from ν to ρ. Then
∏_i ∏_j S_{c_i}(c_j) = ψ′_{ρ/ν} · D_c(ρ)/D_c(ν). The proof combines
`MacdonaldFlow.Strip.Covers.vertical_square`, `MacdonaldFlow.Strip.segment_diag` and
`MacdonaldFlow.Strip.segment_pair`. In the strip-shift identity this evaluates the residual strip
product at the end of a path. -/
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

/-- For growing columns i, j and a level p < h_j,
(1 − u^p Z_i X_j)/(1 − u^p Z_i X_j / β) = ℓ_{c_i}(c_j, L_j − p − 1). The level p corresponds to
the row L_j − p − 1 of column c_j. -/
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

/-- Let p + d = L_j and V_j ≤ d. Then the strip box factor for height h_j, shift p and node
product Z_i X_j is ∏_{V_j ≤ r < d} ℓ_{c_i}(c_j, r). The levels p, …, h_j − 1 correspond to the
rows d − 1, …, V_j in reverse order. If the column has height d in ρ, this is the segment
S_{c_i}(c_j) from ν to ρ. -/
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

/-- If ν′_i < d, then ∏_{ν′_{i+1} ≤ r < d} ℓ_i(i + 1, r) = 0. The row r = ν′_i lies in the
interval and has β m_i(i + 1, r) = 1, so the numerator of its factor is zero. Thus the strip
product vanishes when column i + 1 has height greater than ν′_i. -/
theorem physical_zero (i : ℕ) (d : ℕ) (hd : ν.colLen i < d) :
    (∏ r ∈ Ico (ν.colLen (i+1)) d, linear ν i (i+1) r) = 0 := by
  refine prod_eq_zero (mem_Ico.mpr ⟨ν.colLen_anti i (i+1) (by omega),hd⟩) ?_
  have he : beta * monomial ν i (i+1) (ν.colLen i) = 1 := by
    rw [monomial, show ((i:ℤ) - ↑(i+1:ℕ)) = -1 by omega,
      show (ν.colLen i:ℤ) + 1 - ν.colLen i = 1 by omega, zpow_neg_one, zpow_one, beta]
    field_simp [macQ_ne_zero,macT_ne_zero]
  rw [linear, cross, he, sub_self, zero_div]
end MacdonaldFlow.Strip
