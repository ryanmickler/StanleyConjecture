import StanleyConj.Hook21BddPieri
import StanleyConj.BddNonneg

/-!
# The square of hooks in the vertical Pieri product

In `notes/hook_family/double_pieri.md` (version of 12 December 2026), §3, equation (4), the ordinary
lattice product `U_n` is a subproduct of `D`. We construct its embedding
into the two endpoint diagrams and normalize the factors in the complement.
Here the first diagonal uses the *top* of the first component. This computes
the combined exterior and observer product directly, before the redistribution
of the first column used by the physical Stanley diagram.
-/

open YoungDiagram SymFun

noncomputable section

namespace UnionCorr.Hook21Mac

open Classical Zeta

variable {μ lam : YoungDiagram} {n k : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The two copies of a cell at the input and output endpoints are distinct. -/
abbrev EndpointCell := (ℕ × ℕ) ⊕ (ℕ × ℕ)

/-- The physical hook in the single-strip product `D`, including its switches. -/
def stripHook (μ lam : YoungDiagram) : EndpointCell → QQt
  | .inl c => if stateUMu μ lam c then macUpper macQ macT μ c else macLower macQ macT μ c
  | .inr c => if stateUMu μ lam c then macLower macQ macT lam c else macUpper macQ macT lam c

/-- The input and output hooks together give the product from equation (3). -/
theorem prod_stripHook (μ lam : YoungDiagram) :
    ∏ c ∈ μ.cells.disjSum lam.cells, stripHook μ lam c = stripProduct μ lam := by
  rw [Finset.prod_disjSum]
  rfl

/-- The weak lower triangle selects new upper hooks at first rows.
The strict upper triangle selects old lower hooks at last rows. -/
def squareCell (p : Fin n × Fin n) : EndpointCell :=
  if p.2 ≤ p.1 then .inr (μ.colLen (compCol μ lam hn p.1), compCol μ lam hn p.2)
  else .inl (lam.colLen (compCol μ lam hn p.2) - 1, compCol μ lam hn p.1)

/-- On either triangle we can recover both component indices. The column
identifies one component and the input row length identifies the other. -/
theorem squareCell_injective (hs : KTT.IsVerticalStrip μ lam) :
    Function.Injective (squareCell hn) := by
  have top (i : Fin n) :
      μ.rowLen (μ.colLen (compCol μ lam hn i)) = compCol μ lam hn i :=
    (rowLen_of_comp hn hs le_rfl (ff_lt_ee hn i)).1
  have bot (i : Fin n) :
      μ.rowLen (lam.colLen (compCol μ lam hn i) - 1) = compCol μ lam hn i := by
    have := ff_lt_ee hn i
    exact (rowLen_of_comp hn hs (a := i) (by omega) (by omega)).1
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  simp only [squareCell] at he
  split_ifs at he <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
  · have hi := congrArg μ.rowLen he.1
    rw [top, top] at hi
    exact Prod.ext (Link.compCol_inj μ lam hn hi) (Link.compCol_inj μ lam hn he.2)
  · have hj := congrArg μ.rowLen he.1
    rw [bot, bot] at hj
    exact Prod.ext (Link.compCol_inj μ lam hn he.2) (Link.compCol_inj μ lam hn hj)

/-- Every selected cell belongs to its designated endpoint diagram. -/
theorem squareCell_mem (hs : KTT.IsVerticalStrip μ lam) (p : Fin n × Fin n) :
    squareCell hn p ∈ μ.cells.disjSum lam.cells := by
  obtain ⟨i,j⟩ := p
  simp only [squareCell]
  split
  next h =>
    rw [Finset.inr_mem_disjSum, mem_cells, mem_iff_lt_rowLen,
      (rowLen_of_comp hn hs le_rfl (ff_lt_ee hn i)).2]
    exact Nat.lt_succ_of_le ((compCol_strictMono μ lam hn).monotone h)
  next h =>
    have := ff_lt_ee hn j
    rw [Finset.inl_mem_disjSum, mem_cells, mem_iff_lt_rowLen,
      (rowLen_of_comp hn hs (a := j) (r := lam.colLen (compCol μ lam hn j) - 1)
        (by omega) (by omega)).1]
    exact compCol_strictMono μ lam hn (lt_of_not_ge h)

/-- In the physical dictionary, the exponents of `ξ_i C_j` are the
differences of the column and row positions with the arm shift. -/
theorem row_mul_col (i j : Fin n) :
    zetaRowQ μ lam hn i * zetaColQ μ lam hn j =
      macQ ^ ((compCol μ lam hn i : ℤ) + 1 - compCol μ lam hn j) *
      macT ^ ((lam.colLen (compCol μ lam hn j) : ℤ) - μ.colLen (compCol μ lam hn i) - 1) := by
  unfold zetaRowQ zetaColQ firstRow lastRow
  rw [mul_mul_mul_comm, ← zpow_add₀ macQ_ne_zero, ← zpow_add₀ macT_ne_zero]
  congr 2
  omega

/-- For `j ≤ i` the lattice monomial is the upper hook monomial in the
output. The selected row meets the strip, so it is never switched. -/
theorem lower_triangle (hs : KTT.IsVerticalStrip μ lam) {i j : Fin n} (h : j ≤ i) :
    stripHook μ lam (squareCell hn (i,j)) = 1 - zetaRowQ μ lam hn i * zetaColQ μ lam hn j := by
  have hc := (compCol_strictMono μ lam hn).monotone h
  have hr := rowLen_of_comp hn hs le_rfl (ff_lt_ee hn i)
  have he := (ff_lt_ee hn i).trans_le (lam.colLen_anti _ _ hc)
  have hn' : ¬ stateUMu μ lam (μ.colLen (compCol μ lam hn i), compCol μ lam hn j) :=
    fun hu => hu.2 (show μ.rowLen _ < lam.rowLen _ by rw [hr.1, hr.2]; omega)
  simp only [squareCell, if_pos h, stripHook, if_neg hn', row_mul_col, macUpper, arm, leg, hr.2]
  rw [← zpow_natCast macQ, ← zpow_natCast macT]
  congr 3 <;> omega

/-- For `i < j` the inverse lattice monomial is the lower hook monomial
in the input. The last row of component `j` meets the strip. -/
theorem upper_triangle (hs : KTT.IsVerticalStrip μ lam) {i j : Fin n} (h : i < j) :
    stripHook μ lam (squareCell hn (i,j)) =
      1 - (zetaRowQ μ lam hn i * zetaColQ μ lam hn j)⁻¹ := by
  have hc := compCol_strictMono μ lam hn h
  have hv := ff_lt_ee hn j
  have he := ee_le_ff hn hs h
  have hr := rowLen_of_comp hn hs (a := j) (r := lam.colLen (compCol μ lam hn j) - 1)
    (by omega) (by omega)
  have hn' : ¬ stateUMu μ lam (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn i) :=
    fun hu => hu.2 (show μ.rowLen _ < lam.rowLen _ by rw [hr.1, hr.2]; omega)
  simp only [squareCell, if_neg (not_le.mpr h), stripHook, if_neg hn', row_mul_col,
    macLower, arm, leg, hr.1]
  rw [mul_inv, ← zpow_neg, ← zpow_neg, ← zpow_natCast macQ, ← zpow_natCast macT]
  congr 3 <;> omega

/-- The full square has exactly the factors of `UnFn` in the project
convention, including the corner omitted from the slice labels. -/
theorem square_product (hs : KTT.IsVerticalStrip μ lam) :
    (∏ c ∈ Finset.univ.image (squareCell hn), stripHook μ lam c) =
      UnFn n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) := by
  rw [Finset.prod_image (squareCell_injective hn hs).injOn, UnFn]
  refine Finset.prod_congr rfl ?_
  rintro ⟨i,j⟩ _
  split
  next h => exact lower_triangle hn hs h
  next h => exact upper_triangle hn hs (lt_of_not_ge h)

/-- The physical hooks left after removing the entire square from both
endpoints, with the isolated `1-q` hook and the column tail of the input. -/
def outsideProduct (k : ℕ) : QQt :=
  (∏ c ∈ μ.cells.disjSum lam.cells \ Finset.univ.image (squareCell hn), stripHook μ lam c) *
    (1 - macQ) * hookTail k

/-- The product outside the square times `U_n` is the whole prefactor of
equation (3). This is the subproduct form of (4), before any division. -/
theorem outside_mul_square (hs : KTT.IsVerticalStrip μ lam) (k : ℕ) :
    outsideProduct hn k * UnFn n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) =
      stripProduct μ lam * (1 - macQ) * hookTail k := by
  have hsub : Finset.univ.image (squareCell hn) ⊆ μ.cells.disjSum lam.cells :=
    Finset.image_subset_iff.mpr fun p _ => squareCell_mem hn hs p
  rw [outsideProduct, ← square_product hn hs, ← prod_stripHook,
    ← Finset.prod_sdiff hsub (f := stripHook μ lam)]
  ring

/-- The complement, `1-q` and the tail use the remaining powers of `1-t`
after reserving `n²+1` factors for the lattice polynomial. This works for
every vertical strip, including those in just one or two columns. -/
theorem outside_normalized (hs : KTT.IsVerticalStrip μ lam) (k : ℕ) :
    ∃ d : ℕ, d + (n ^ 2 + 1) = μ.size + (hook21 k).size + lam.size ∧
      BddNonneg (outsideProduct hn k / (1 - macT) ^ d) := by
  let S := μ.cells.disjSum lam.cells \ Finset.univ.image (squareCell hn)
  have hsub : Finset.univ.image (squareCell hn) ⊆ μ.cells.disjSum lam.cells :=
    Finset.image_subset_iff.mpr fun p _ => squareCell_mem hn hs p
  refine ⟨S.card + 1 + k, ?_, ?_⟩
  · have hcard : S.card + n ^ 2 = μ.cells.card + lam.cells.card := by
      have h := Nat.sub_add_cancel (Finset.card_le_card hsub)
      rw [← Finset.card_sdiff_of_subset hsub] at h
      change S.card + _ = _ at h
      rw [Finset.card_image_of_injective _ (squareCell_injective hn hs), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, Finset.card_disjSum, ← pow_two] at h
      exact h
    rw [Hook21.hook21_size_eq]
    unfold YoungDiagram.size
    omega
  · unfold outsideProduct
    refine BddNonneg.normalized_mul (BddNonneg.normalized_mul ?_ ?_) ?_
    · apply BddNonneg.normalized_prod
      rintro (c | c) _ <;> simp only [stripHook] <;> split <;> exact BddNonneg.binomial _ _
    · rw [pow_one]
      exact BddNonneg.alpha
    · unfold hookTail
      simpa only [Finset.card_range] using BddNonneg.normalized_prod (Finset.range k)
        (f := fun i => 1 - macT ^ (i + 1)) (fun i _ => by
          simpa only [pow_zero, one_mul] using BddNonneg.binomial 0 (i + 1))

/-- Equation (5) of the hook calculation, proved in
`Hook21BddResidue`. Only the equality of the sums is required here. -/
def PieriResidue : Prop :=
  ∀ (μ lam : YoungDiagram) (k n : ℕ) (hn : (KTT.stripCols μ lam).card = n)
    (hL : LShaped μ lam k),
    (∑ j : Fin n, chainRatio hn hL.1 j) =
      (macT / macQ)⁻¹ ^ (n - 1) * gMacF n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) (macT / macQ)

/-- The residue identity alone identifies the active factor including
its residual unit. The combined exterior and observer product uses the
direct subproduct convention, so no separate `MacLink` hypothesis is needed. -/
theorem macPair_of_residue (hres : PieriResidue) {P : YoungDiagram → SymFun QQt}
    (hP : IsMacdonaldP macQ macT P) (hL : LShaped μ lam k) :
    macPair macQ macT P μ (hook21 k) lam =
      outsideProduct hn k * PMacF n (zetaRowQ μ lam hn) (zetaColQ μ lam hn) (macT / macQ) := by
  have h3 := hL.2.2
  rw [hn] at h3
  rw [macPair_vertical hn hP hL.1 hL.2.1, PMacF_of_vertical hn hL.1 hL.2.1 (by omega),
    ← mul_assoc (outsideProduct hn k), outside_mul_square hn hL.1 k, hres μ lam k n hn hL]

end UnionCorr.Hook21Mac
