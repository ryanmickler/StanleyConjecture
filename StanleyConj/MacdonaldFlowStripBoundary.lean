import StanleyConj.MacdonaldFlowClearing
import StanleyConj.MacVerticalPieriCell

/-!
# The boundary factor of the strip shift

This module rewrites the endpoint ratio B/A as a ratio of boundary factors at ν and λ. For a fixed
increasing list c of columns and any diagram ρ, the boundary factor D_c(ρ) is the product of the
pair factors of the columns of c at ρ, divided by the product of the box factors of the cells of ρ
in these columns. With c the growing columns of λ/ν,
`MacdonaldFlow.Strip.endpoint_ratio` proves B/A = (−1)^k c_ν c′_λ D_c(ν)/D_c(λ) for ν ⊆ λ with
|λ| = |ν| + k. The list c stays fixed at the intermediate diagrams of a chain of strips from ν
to λ, also when some of its columns do not grow at a step. The horizontal step
(`MacdonaldFlow.Strip.Step.shiftCoeff_eq`) and the vertical strip
(`MacdonaldFlow.Strip.Covers.segment_product`) each multiply the Pieri coefficient by
D_c(ρ)/D_c(σ). These ratios telescope along the chain to D_c(λ)/D_c(ν), which cancels the
boundary ratio in B/A.

## Main results

* `MacdonaldFlow.Strip.endpointA_eq`: A = P_c(λ)/P_c(ν) for ν ⊆ λ.
* `MacdonaldFlow.Strip.endpointB_eq`: B = (−1)^k c_ν c′_λ H_c(λ)/H_c(ν) for |λ| = |ν| + k.
* `MacdonaldFlow.Strip.endpoint_ratio`: B/A = (−1)^k c_ν c′_λ D_c(ν)/D_c(λ).

## Notation

Columns and rows are numbered from zero, and ρ′_j is the height of column j of ρ, so the cells
of column j are in rows 0, …, ρ′_j − 1 (French notation). Write u := t⁻¹ and β := q/t.

* b(a, l) := (1 − q^a t^{l+1})/(1 − q^{a+1} t^l) (`MacDual.bN`). For a cell x of ρ with arm a
  and leg l, b_ρ(x) := b(a, l), and b_ρ(x) := 1 if x is not in ρ (`SymFun.macBox`).
* c_ρ is the product of the lower hooks 1 − q^a t^{l+1} and c′_ρ the product of the upper
  hooks 1 − q^{a+1} t^l over the cells of ρ (Macdonald, *Symmetric Functions and Hall
  Polynomials*, 2nd ed., VI (8.1) and (8.1′), p. 352; `SymFun.macC`, `MacdonaldFlow.upper`).
* c = (c_0 < ⋯ < c_{n−1}) is an increasing list of columns. It covers a step from σ to ρ if every
  column that is taller in ρ than in σ occurs in c (`MacdonaldFlow.Strip.Covers`).
* H_c(ρ) := ∏_i ∏_{r < ρ′(c_i)} b_ρ(r, c_i) is the product of b_ρ over the cells of ρ in the
  columns of c (`MacdonaldFlow.Strip.hooks`).
* ℓ(b, d) := ∏_{r < d} b(b, r) (`MacdonaldFlow.Strip.levels`).
* For columns i < j, the pair factor is π_ρ(i, j) := β^{ρ′_j} / ℓ(j − i, ρ′_i − ρ′_j)
  (`MacdonaldFlow.Strip.pair`), and P_c(ρ) := ∏_{i<j} π_ρ(c_i, c_j) (`MacdonaldFlow.Strip.pairs`).
* The boundary factor is D_c(ρ) := P_c(ρ)/H_c(ρ) (`MacdonaldFlow.Strip.boundary`).

B is the reversed hook product (`MacdonaldFlow.endpointB`). A cell of ν with arm a and leg l in ν
contributes q^{a+1} t^l − 1 if it lies in a growing column and q^a t^{l+1} − 1 otherwise. A cell of
λ with arm a and leg l in λ contributes q^a t^{l+1} − 1 if it lies in a growing column and
q^{a+1} t^l − 1 otherwise. With g(v) := (1 − βv)/(1 − v), put
F(b, d) := ∏_{1 ≤ p ≤ d} g(q^b t^p)/β (`MacdonaldFlow.endpointF`). The interaction of the growing
columns is A := ∏_{i<j} β^{h_i} F(c_j − c_i, L_i − L_j)/F(c_j − c_i, V_i − V_j)
(`MacdonaldFlow.endpointA`), where V_i and L_i are the heights of column c_i in ν and λ, and
h_i := L_i − V_i.

## Sources

The note `bdd_shifts.md` on the unpushed branch `codex/bdd-circular-lattice` (commit `e8b6749`)
defines the difference operators (equation (1)), B, F and A in §1, and states the shift
formula for G_T as Theorem 1, equation (2). Its proof in §2 compares pairs of columns, and the
pairwise ratios telescope to A. The proof is outlined in
`notes/inprogress/macdonald_flow_polytope/lean_formalization.md`, section "The strip shift and the
cone".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- The list c covers the step from σ to ρ if every column that is taller in ρ than in σ is one of
the columns c_i. The list may contain further columns. -/
def Covers (c : Fin n ↪o ℕ) (σ ρ : YoungDiagram) : Prop :=
  ∀ j, σ.colLen j < ρ.colLen j → ∃ i, c i = j

/-- The growing columns of λ/ν cover the step from ν to λ. -/
theorem covers_column (ν lam : YoungDiagram) : Covers (column ν lam) ν lam :=
  fun _ h => exists_column h

/-- If c covers the step from ν to λ and ν ⊆ σ, ρ ⊆ λ, then c covers the step from σ to
ρ. -/
theorem Covers.mono {c : Fin n ↪o ℕ} (hc : Covers c ν lam)
    (hv : ν ≤ σ) (hl : ρ ≤ lam) : Covers c σ ρ :=
  fun j h => hc j ((colLen_mono hv j).trans_lt (h.trans_le (colLen_mono hl j)))

/-- H_c(ρ) := ∏_i ∏_{r < ρ′(c_i)} b_ρ(r, c_i): the product of the quotients b_ρ(x) of lower by
upper hooks over the cells x of ρ in the columns of c. -/
def hooks (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : QQt :=
  ∏ i, ∏ r ∈ range (ρ.colLen (c i)), macBox ρ (r, c i)

/-- H_c(ρ) is nonzero. -/
theorem hooks_ne (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : hooks c ρ ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => macBox_ne_zero _ _

/-- ℓ(b, d) := ∏_{r < d} b(b, r), the product of the factors b(b, r) for the levels
r = 0, …, d − 1. -/
def levels (b d : ℕ) : QQt := ∏ r ∈ range d, bN b r

/-- ℓ(b, d) is nonzero. -/
theorem levels_ne (b d : ℕ) : levels b d ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => bN_ne_zero _ _

/-- β = q/t is nonzero. -/
theorem beta_ne : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero

/-- The pair factor π_ρ(i, j) := β^{ρ′_j} / ℓ(j − i, ρ′_i − ρ′_j) of two columns i and j at
the diagram ρ, with truncated subtraction of natural numbers. For i < j it is the factor of the
pair in `MacdonaldFlow.Strip.endpointA_eq`. -/
def pair (ρ : YoungDiagram) (i j : ℕ) : QQt :=
  beta ^ ρ.colLen j / levels (j-i) (ρ.colLen i - ρ.colLen j)

/-- π_ρ(i, j) is nonzero. -/
theorem pair_ne (ρ : YoungDiagram) (i j : ℕ) : pair ρ i j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ beta_ne) (levels_ne _ _)

/-- P_c(ρ) := ∏_{i<j} π_ρ(c_i, c_j), the product of the pair factors over the pairs of positions
i < j in the list c, at the diagram ρ. -/
def pairs (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : QQt :=
  ∏ i, ∏ j with i < j, pair ρ (c i) (c j)

/-- P_c(ρ) is nonzero. -/
theorem pairs_ne (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : pairs c ρ ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => pair_ne _ _ _

/-- The boundary factor D_c(ρ) := P_c(ρ)/H_c(ρ) for a diagram ρ and an increasing list c of
columns. The list stays fixed along a chain of strips, including steps at which some of its columns
do not grow, so the ratios D_c(ρ)/D_c(σ) of consecutive steps telescope.
`MacdonaldFlow.Strip.endpoint_ratio` expresses B/A through D_c(ν)/D_c(λ). -/
def boundary (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : QQt := pairs c ρ / hooks c ρ

/-- D_c(ρ) is nonzero. -/
theorem boundary_ne (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : boundary c ρ ≠ 0 :=
  div_ne_zero (pairs_ne _ _) (hooks_ne _ _)

/-- F(b, d) = (ℓ(b, d) · β^d)⁻¹. At level p the factor of F is
(1 − q^{b+1} t^p)/(1 − q^b t^{p+1})/β = (b(b, p) β)⁻¹. -/
theorem endpointF_eq (b d : ℕ) : endpointF b d = (levels b d * beta ^ d)⁻¹ := by
  have ht := macT_ne_zero
  rw [endpointF, levels, show beta ^ d = ∏ _ ∈ range d, beta by simp, ← prod_mul_distrib, ← prod_inv_distrib]
  refine prod_congr rfl fun p _ => ?_
  dsimp only
  rw [show beta * (macQ ^ b * macT ^ (p+1)) = macQ ^ (b+1) * macT ^ p by
    unfold beta
    rw [pow_succ, pow_succ]
    field_simp]
  rw [bN, mul_inv, inv_div, div_eq_mul_inv _ beta]

/-- For ν ⊆ λ, the interaction is A = P_c(λ)/P_c(ν), with c the growing columns of λ/ν. For
a pair i < j the powers of β combine to β^{L_j}/β^{V_j}. -/
theorem endpointA_eq (h : ν ≤ lam) :
    endpointA ν lam = pairs (column ν lam) lam / pairs (column ν lam) ν := by
  rw [pairs, pairs, ← prod_div_distrib, endpointA]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_div_distrib]
  refine prod_congr rfl fun j hj => ?_
  dsimp only
  have ht := (column ν lam).strictMono (mem_filter.mp hj).2
  have hv := ν.colLen_anti _ _ ht.le
  have hl := lam.colLen_anti _ _ ht.le
  have hn := colLen_mono h (column ν lam i)
  have hb := beta_ne
  rw [endpointF_eq, endpointF_eq, height, pair, pair,
    pow_sub₀ _ hb hn, pow_sub₀ _ hb hl, pow_sub₀ _ hb hv]
  field_simp [levels_ne]

/-- A product over the cells of ρ in the columns of c equals the product over the positions i of
c and the rows r < ρ′(c_i) of the cell (r, c_i). -/
theorem prod_selected (c : Fin n ↪o ℕ) (ρ : YoungDiagram) (f : ℕ × ℕ → QQt) :
    (∏ a ∈ ρ.cells with a.2 ∈ univ.image c, f a) =
      ∏ i, ∏ r ∈ range (ρ.colLen (c i)), f (r,c i) := by
  rw [prod_finset_product_right _ (univ.image c) (fun j => range (ρ.colLen j)) ?_,
    prod_image (fun _ _ _ _ h => c.injective h)]
  rintro ⟨r,j⟩
  simp only [mem_filter, mem_cells, mem_iff_lt_colLen, mem_range, and_comm]

/-- For σ ⊆ ρ, H_c(ρ)/H_c(σ) is the product of b_ρ(x)/b_σ(x) over the cells x of ρ in the
columns of c. A cell of ρ outside σ has b_σ(x) = 1. -/
theorem hooks_ratio (c : Fin n ↪o ℕ) (h : σ ≤ ρ) :
    hooks c ρ / hooks c σ =
      ∏ a ∈ ρ.cells with a.2 ∈ univ.image c, macBox ρ a / macBox σ a := by
  have hh : (∏ a ∈ ρ.cells with a.2 ∈ univ.image c, macBox σ a) = hooks c σ := by
    rw [hooks, ← prod_selected]
    symm
    refine prod_subset (filter_subset_filter _ (show σ.cells ⊆ ρ.cells from h)) fun a ha hn => ?_
    exact macBox_of_not_mem fun hx => hn (mem_filter.mpr ⟨hx, (mem_filter.mp ha).2⟩)
  rw [prod_div_distrib, hh, prod_selected]
  rfl

/-- If |λ| = |ν| + k, then B = (−1)^k c_ν c′_λ H_c(λ)/H_c(ν), with c the growing columns of
λ/ν. In the growing columns B uses the upper hook on ν and the lower hook on λ, the reverse of
the hook choice in c_ν c′_λ, so the change is the quotient of the factors b. The signs of the
|ν| + |λ| reversed hooks give (−1)^k. -/
theorem endpointB_eq {k : ℕ} (hs : k + ν.size = lam.size) :
    endpointB ν lam = (-1)^k * macC macQ macT ν * upper lam *
      (hooks (column ν lam) lam / hooks (column ν lam) ν) := by
  let c := column ν lam
  have hcol (j : ℕ) : j ∈ colsOf (skew ν lam) ↔ j ∈ univ.image c := by
    rw [mem_colsOf_skew, mem_image]
    exact ⟨fun h => let ⟨i, hi⟩ := exists_column h; ⟨i, mem_univ _, hi⟩,
      fun ⟨i, _, e⟩ => e ▸ column_grows ν lam i⟩
  have hsign (ρ : YoungDiagram) : (-1:QQt)^ρ.size = ∏ _ ∈ ρ.cells, (-1:QQt) := by
    simp [YoungDiagram.size]
  have hbox (ρ : YoungDiagram) (a : ℕ × ℕ) (ha : a ∈ ρ.cells) :
      macBox ρ a = macLower macQ macT ρ a / macUpper macQ macT ρ a :=
    macBox_eq ((mem_cells _).mp ha)
  have hν : (∏ a ∈ ν.cells, if a.2 ∈ colsOf (skew ν lam) then -macUpper macQ macT ν a
        else -macLower macQ macT ν a) = (-1)^ν.size * macC macQ macT ν / hooks c ν := by

    rw [hooks, ← prod_selected c ν (macBox ν), prod_filter, hsign, macC,
      ← prod_mul_distrib, ← prod_div_distrib]
    refine prod_congr rfl fun a ha => ?_
    simp only [hcol, hbox _ _ ha]
    split
    · have hn : macLower macQ macT ν a ≠ 0 :=
        one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inr (Nat.succ_ne_zero _))
      rw [div_div_eq_mul_div]
      field_simp
    · simp
  have hlam : (∏ a ∈ lam.cells, if a.2 ∈ colsOf (skew ν lam) then -macLower macQ macT lam a
        else -macUpper macQ macT lam a) = (-1)^lam.size * upper lam * hooks c lam := by
    rw [hooks, ← prod_selected c lam (macBox lam), prod_filter, hsign, upper,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun a ha => ?_
    simp only [hcol, hbox _ _ ha]
    split
    · have hn : macUpper macQ macT lam a ≠ 0 :=
        one_sub_macQ_pow_mul_macT_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))
      field_simp
    · simp
  have hz : ((-1:QQt)^ν.size) * (-1)^ν.size = 1 := by rw [← mul_pow]; simp
  rw [endpointB]
  rw [hν, hlam, ← hs, pow_add]
  change _ = _ * (hooks c lam / hooks c ν)
  simp only [div_eq_mul_inv]
  linear_combination ( (-1)^k * macC macQ macT ν * upper lam *
    (hooks c lam / hooks c ν)) * hz

/-- For ν ⊆ λ with |λ| = |ν| + k, B/A = (−1)^k c_ν c′_λ D_c(ν)/D_c(λ), where c_ν is the
product of the lower hooks of ν, c′_λ is the product of the upper hooks of λ and c lists the
growing columns of λ/ν. In the strip-shift identity the boundary ratio cancels the product of the
factors D_c(ρ)/D_c(σ) of the steps of a chain from ν to λ. -/
theorem endpoint_ratio {k : ℕ} (h : ν ≤ lam) (hs : k + ν.size = lam.size) :
    endpointB ν lam / endpointA ν lam =
      (-1)^k * macC macQ macT ν * upper lam *
        (boundary (column ν lam) ν / boundary (column ν lam) lam) := by
  rw [endpointB_eq hs, endpointA_eq h, boundary, boundary]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
end MacdonaldFlow.Strip
