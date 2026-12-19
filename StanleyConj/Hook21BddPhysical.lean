import StanleyConj.Hook21BddGraph

/-!
# The lattice sum at the physical hook parameters

We complete the comparison in §3 of our `notes/hook_family/hook_family_nonnegativity.md` (version of 12 December 2026). A rational sum of the weighted graph at the physical parameters
is precisely `pathSeries` from `Hook21BddLabels`. The construction of a
sum by balanced cones is separate.
-/

noncomputable section

namespace UnionCorr.Zeta.HookFan

open SymFun YoungDiagram Hook21Mac _root_.UnionCorr.Zeta.HookFan.Lattice

variable {μ lam : YoungDiagram} {k m : ℕ} (hn : (KTT.stripCols μ lam).card = m + 1)

local notation "c" => compCol μ lam hn
local notation "ξ" => zetaRowQ μ lam hn
local notation "C" => zetaColQ μ lam hn

/-- Each row node is an invertible Laurent monomial. -/
theorem row_ne (i : Fin (m + 1)) : ξ i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ macQ_ne_zero) (zpow_ne_zero _ macT_ne_zero)

/-- Each column node is an invertible Laurent monomial. -/
theorem col_ne (i : Fin (m + 1)) : C i ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ macQ_ne_zero) (zpow_ne_zero _ macT_ne_zero)

/-- The odd edge joining the preceding row to the next column has
character given by the horizontal distance and unused row count. -/
theorem odd_character (hs : KTT.IsVerticalStrip μ lam) (i : Fin m) :
    (macQ / macT) / (ξ i.castSucc * C i.succ) = (oddLabel hn i).character := by
  have hi := compCol_strictMono μ lam hn (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have he := ee_le_ff hn hs (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  simp only [oddLabel, Label.character, Label.h, Bool.false_eq_true, if_false]
  rw [row_mul_col hn,
    show (c i.castSucc : ℤ) + 1 - c i.succ =
      1 - ((c i.succ - c i.castSucc : ℕ) : ℤ) by omega,
    show (lam.colLen (c i.succ) : ℤ) - μ.colLen (c i.castSucc) - 1 =
      -((μ.colLen (c i.castSucc) - lam.colLen (c i.succ) : ℕ) : ℤ) - 1 by omega,
    zpow_sub₀ macQ_ne_zero, zpow_sub₀ macT_ne_zero, zpow_one, zpow_one,
    zpow_neg, zpow_natCast, zpow_natCast]
  have := macQ_ne_zero
  have := macT_ne_zero
  field_simp

/-- The product of edge binomials in the ordered difference calculation
is the denominator of the physical rational function. -/
theorem physical_edgeProduct (hs : KTT.IsVerticalStrip μ lam) :
    edgeProduct (macQ / macT) ξ C (full m) = edgeDenominator hn := by
  rw [edgeProduct_full (row_ne hn) (col_ne hn), edgeDenominator]
  simp only [edge, even_character hn, odd_character hn hs]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [evenLabel, Label.character, Label.h]

/-- The pivot of the demand array is `π = 1/(q t^(k+1))` at a physical
hook triple, since multiplying by `q/t` gives the even-edge product. -/
theorem physical_pivot (hL : LShaped μ lam k) :
    pivot (macQ / macT) ξ C = (macQ * macT ^ (k + 1))⁻¹ := by
  have h : (macQ / macT) * pivot (macQ / macT) ξ C = (macT ^ (k + 2))⁻¹ := by
    rw [pivot, ← mul_assoc, ← pow_succ', weight_ones, physical_evenProduct hn hL]
  apply mul_left_cancel₀ (div_ne_zero macQ_ne_zero macT_ne_zero)
  rw [h, pow_succ macT (k + 1)]
  have := macQ_ne_zero
  have := macT_ne_zero
  field_simp

/-- The pivot denominator does not vanish since the reciprocal contains
a positive power of `q`. -/
theorem physical_pivot_ne (hL : LShaped μ lam k) :
    1 - pivot (macQ / macT) ξ C ≠ 0 := by
  rw [physical_pivot hn hL, ne_eq, sub_eq_zero, eq_comm, inv_eq_one, ← Ne.eq_def]
  have h := one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 1) (j := k + 1) (Or.inl one_ne_zero)
  simpa only [pow_one, ne_eq, sub_eq_zero, eq_comm (a := (1 : QQt))] using h

/-- The single lift over each interior vector, weighted by the physical
row and column monomials. Its rational total is determined below. -/
def physicalGraph {d : ℕ} (hd : (KTT.stripCols μ lam).card = d + 2) :
    Demands (d + 2) → QQt :=
  weighted (zetaRowQ μ lam hd) (zetaColQ μ lam hd) (graphArray (macQ / macT))

/-- Every rational sum of the single-lift graph at an L-shaped triple
equals the physical path series in (2). In particular a disjoint
decomposition giving a total can be used directly in `ConeSum`. -/
theorem physicalGraph_total {d : ℕ} (hd : (KTT.stripCols μ lam).card = d + 2)
    (hL : LShaped μ lam k) {a : QQt} (h : HasTotal (physicalGraph hd) a) :
    a = pathSeries hd k := by
  obtain ⟨hi, hj⟩ := physical_injective hd
  have hw := edgeDenominator_ne hd
  rw [← physical_edgeProduct hd hL.1] at hw
  have he := graph_total (div_ne_zero macQ_ne_zero macT_ne_zero) beta_ne_one hi hj
    (row_ne hd) (col_ne hd) (physical_poles hd hL.1) (physical_pivot_ne hd hL) hw h
  rw [physical_edgeProduct hd hL.1, physical_evenProduct hd hL, physical_pivot hd hL,
    inv_div] at he
  rw [he, pathSeries, inv_div]
  congr 2
  have hn : macQ * macT ^ (k + 1) ≠ 0 := mul_ne_zero macQ_ne_zero (pow_ne_zero _ macT_ne_zero)
  rw [show 1 - (macQ * macT ^ (k + 1))⁻¹ =
    (macQ * macT ^ (k + 1) - 1) / (macQ * macT ^ (k + 1)) by
      rw [sub_div, div_self hn, one_div],
    inv_mul_eq_div, div_div_div_cancel_right₀ hn]

end UnionCorr.Zeta.HookFan
