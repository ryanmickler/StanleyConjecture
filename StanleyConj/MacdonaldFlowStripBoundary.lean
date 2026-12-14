import StanleyConj.MacdonaldFlowClearing
import StanleyConj.MacVerticalPieriCell

/-!
# A boundary factor for the strip shift

In `e8b6749:notes/bdd_shifts.md`, §§1–2, (1)–(2), the ratios giving A
telescope along a chain of horizontal strips. We keep the list of columns
fixed even at intermediate stages when some columns have stopped growing.
The hook quotient on the same list absorbs the inactive columns.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun YoungDiagram MacDual

namespace MacdonaldFlow.Strip

variable {n : ℕ} {ν lam σ ρ : YoungDiagram}

/-- The fixed alphabet contains every column that grows during a step.
Extra letters are allowed. -/
def Covers (c : Fin n ↪o ℕ) (σ ρ : YoungDiagram) : Prop :=
  ∀ j, σ.colLen j < ρ.colLen j → ∃ i, c i = j

/-- The physical alphabet covers the entire skew shape. -/
theorem covers_column (ν lam : YoungDiagram) : Covers (column ν lam) ν lam :=
  fun _ h => exists_column h

/-- A subinterval of a chain uses only columns from the original alphabet. -/
theorem Covers.mono {c : Fin n ↪o ℕ} (hc : Covers c ν lam)
    (hv : ν ≤ σ) (hl : ρ ≤ lam) : Covers c σ ρ :=
  fun j h => hc j ((colLen_mono hv j).trans_lt (h.trans_le (colLen_mono hl j)))

/-- Product of lower-to-upper hook quotients on a fixed set of columns. -/
def hooks (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : QQt :=
  ∏ i, ∏ r ∈ range (ρ.colLen (c i)), macBox ρ (r, c i)

/-- A hook quotient is nonzero at the generic parameters. -/
theorem hooks_ne (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : hooks c ρ ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => macBox_ne_zero _ _

/-- The b factors from level zero through the level below d. -/
def levels (b d : ℕ) : QQt := ∏ r ∈ range d, bN b r

/-- A full interval of b factors is nonzero. -/
theorem levels_ne (b d : ℕ) : levels b d ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => bN_ne_zero _ _

/-- The power of β in the shift operator is nonzero. -/
theorem beta_ne : beta ≠ 0 := div_ne_zero macQ_ne_zero macT_ne_zero

/-- Contribution of two columns at one boundary to the interaction A. -/
def pair (ρ : YoungDiagram) (i j : ℕ) : QQt :=
  beta ^ ρ.colLen j / levels (j-i) (ρ.colLen i - ρ.colLen j)

/-- Every pair contributes a nonzero rational function. -/
theorem pair_ne (ρ : YoungDiagram) (i j : ℕ) : pair ρ i j ≠ 0 :=
  div_ne_zero (pow_ne_zero _ beta_ne) (levels_ne _ _)

/-- The pair product over the growing alphabet, for any intermediate
boundary ρ. -/
def pairs (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : QQt :=
  ∏ i, ∏ j with i < j, pair ρ (c i) (c j)

/-- The pair product can be inverted at every partition. -/
theorem pairs_ne (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : pairs c ρ ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ => pair_ne _ _ _

/-- The boundary quotient D_c(ρ) for an intermediate diagram ρ and a
fixed increasing list c of physical columns. Divide the pair interaction
`pairs c ρ` by the product `hooks c ρ` of box factors in those columns.
The list c stays fixed throughout the chain, including steps on which
some of its columns do not grow. This makes consecutive quotients
telescope in the Pieri comparison. -/
def boundary (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : QQt := pairs c ρ / hooks c ρ

/-- The boundary multiplier is invertible at every intermediate diagram. -/
theorem boundary_ne (c : Fin n ↪o ℕ) (ρ : YoungDiagram) : boundary c ρ ≠ 0 :=
  div_ne_zero (pairs_ne _ _) (hooks_ne _ _)

/-- The interaction in the endpoint factor is an inverse product of
Macdonald b factors and the β powers. -/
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

/-- The interaction is the ratio of the two boundary pair products. -/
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

/-- Reindex a product on cells of the fixed alphabet by the column
label and then the row. -/
theorem prod_selected (c : Fin n ↪o ℕ) (ρ : YoungDiagram) (f : ℕ × ℕ → QQt) :
    (∏ a ∈ ρ.cells with a.2 ∈ univ.image c, f a) =
      ∏ i, ∏ r ∈ range (ρ.colLen (c i)), f (r,c i) := by
  rw [prod_finset_product_right _ (univ.image c) (fun j => range (ρ.colLen j)) ?_,
    prod_image (fun _ _ _ _ h => c.injective h)]
  rintro ⟨r,j⟩
  simp only [mem_filter, mem_cells, mem_iff_lt_colLen, mem_range, and_comm]

/-- The quotient of the two fixed-alphabet hook products can be taken
on the cells of the larger diagram. Outside the smaller diagram its
box factor is one. -/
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

/-- The sign-corrected product of the two physical endpoint factors.
The selected columns are exactly the ones where the hook choice changes. -/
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

/-- For ν ⊆ λ of size difference k, the reversed hooks and interaction
give `B/A = (−1)^k c_ν c′_λ D_c(ν)/D_c(λ)`. Here c_ν is the lower
hook product at ν, c′_λ is the upper hook product at λ and c lists
the growing columns of λ ∖ ν. The boundary ratio cancels the total
change of normalization along the strip chain. -/
theorem endpoint_ratio {k : ℕ} (h : ν ≤ lam) (hs : k + ν.size = lam.size) :
    endpointB ν lam / endpointA ν lam =
      (-1)^k * macC macQ macT ν * upper lam *
        (boundary (column ν lam) ν / boundary (column ν lam) lam) := by
  rw [endpointB_eq hs, endpointA_eq h, boundary, boundary]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring
end MacdonaldFlow.Strip
