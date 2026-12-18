import StanleyConj.BddNonneg
import StanleyConj.Hook21MacFamily
import StanleyConj.ZetaLinkSign

/-!
# The physical hooks in the BDD normalization for `(2,1^k)`

For a vertical strip with `n ≥ 3` active columns, the exterior and observer
factors together account for all but `n² + 1` powers of `1-t`. We count the
boxes of the actual Stanley diagram, including the special choice of the last
box in the first component. This proves the normalization used in our
`notes/hook_family/double_pieri.md` (version of 12 December 2026) (§§3–4, equations (4) and (6)), with
ordinary hooks `1-q^a t^b` as in `Hook21MacDefs`.
-/

open SymFun YoungDiagram

noncomputable section

namespace UnionCorr.Zeta

open Classical Link

variable {μ lam : YoungDiagram} {n k : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The row used in the output core for component `i`. The first component
uses its last row and each other component uses its first row. -/
private def coreRow (i : Fin n) : ℕ :=
  if i.val = 0 then lam.colLen (compCol μ lam hn i) - 1 else μ.colLen (compCol μ lam hn i)

/-- The selected row lies in the specified component. -/
private theorem coreRow_bounds (i : Fin n) :
    μ.colLen (compCol μ lam hn i) ≤ coreRow hn i ∧
      coreRow hn i < lam.colLen (compCol μ lam hn i) := by
  have := colLen_lt μ lam hn i
  unfold coreRow
  split <;> omega

/-- The output core contains one box at `(coreRow i, c_j)` for each `j ≤ i`. -/
private theorem coreLam_image (h0 : 0 < n) :
    coreLam μ lam hn =
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 ≤ p.1).image
        (fun p => (coreRow hn p.1, compCol μ lam hn p.2)) := by
  ext c
  rw [mem_coreLam μ lam hn h0, Finset.mem_image]
  constructor
  · rintro (⟨i, j, hj, hi, rfl⟩ | rfl)
    · exact ⟨(i, j), by simp [hj], by simp [coreRow, hi]⟩
    · exact ⟨(⟨0, h0⟩, ⟨0, h0⟩), by simp, by simp [coreRow]⟩
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    have hj : j ≤ i := (Finset.mem_filter.mp hp).2
    by_cases hi : i.val = 0
    · have ei : i = ⟨0, h0⟩ := Fin.ext hi
      have ej : j = ⟨0, h0⟩ := Fin.ext (by omega)
      right
      simp [coreRow, ei, ej]
    · exact Or.inl ⟨i, j, hj, hi, by simp [coreRow, hi]⟩

/-- All boxes indexed by the weak lower triangle belong to `λ`. -/
theorem coreLam_subset (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    coreLam μ lam hn ⊆ lam.cells := by
  rw [coreLam_image hn h0]
  intro c hc
  obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hc
  have hj : j ≤ i := (Finset.mem_filter.mp hp).2
  obtain ⟨ha, hb⟩ := coreRow_bounds hn i
  have hr := (Hook21Mac.rowLen_of_comp hn hs ha hb).2
  rw [mem_cells, mem_iff_lt_rowLen, hr]
  exact Nat.lt_succ_of_le ((compCol_strictMono μ lam hn).monotone hj)

/-- The input and output cores index complementary triangles of the square
of active columns. In particular their combined cardinality is `n²`. -/
theorem card_cores (hs : KTT.IsVerticalStrip μ lam) (h0 : 0 < n) :
    (coreMu μ lam hn).card + (coreLam μ lam hn).card = n ^ 2 := by
  have hinj : Function.Injective (fun p : Fin n × Fin n =>
      (coreRow hn p.1, compCol μ lam hn p.2)) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨hr, hc⟩ := Prod.mk.inj h
    have hi := coreRow_bounds hn i
    have hi' := coreRow_bounds hn i'
    have he : i = i' := by
      change coreRow hn i = coreRow hn i' at hr
      rcases lt_trichotomy i i' with hl | he | hg
      · have := Link.colLen_le_of_lt hn hs hl
        omega
      · exact he
      · have := Link.colLen_le_of_lt hn hs hg
        omega
    exact Prod.ext he (compCol_inj μ lam hn hc)
  rw [card_coreMu hn hs, ← card_lt_pairs, coreLam_image hn h0,
    Finset.card_image_of_injective _ hinj]
  simpa only [not_lt, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, pow_two] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun p : Fin n × Fin n => p.1 < p.2)

/-- The first column of `ν` outside its top cell has `k` boxes.
The exterior omits the interval of `n-2` legs starting at `|V₀|-1`. -/
theorem card_nuExt (hL : LShaped μ lam k) :
    (nuExt μ lam hn k).card + (n - 2) = k := by
  obtain ⟨hs, hsize, h3⟩ := hL
  rw [hn] at h3
  have h0 : 0 < n := by omega
  have hv := v0_eq (μ := μ) (lam := lam) hn h0
  have hc := colLen_lt μ lam hn ⟨0, h0⟩
  have hge := size_ge hn hs h0
  have hl := count_nu hn k h3 (by omega) (by omega)
  have hu : ((nuExt μ lam hn k).filter fun r => k - r < v0 μ lam hn - 1) =
      Finset.Icc (k + 2 - v0 μ lam hn) k := by
    ext r
    simp only [nuExt, Finset.mem_filter, Finset.mem_Icc]
    omega
  have he := Finset.card_filter_add_card_filter_not (s := nuExt μ lam hn k)
    (fun r => k - r < v0 μ lam hn - 1)
  rw [hu, Nat.card_Icc] at he
  omega

/-- The number of ordinary physical hooks in `F_T · O`, counted separately
on `μ`, `λ`, the exterior of `ν`, and the observers. -/
def exteriorObserverCount (k : ℕ) : ℕ :=
  (μ.cells \ coreMu μ lam hn).card + (lam.cells \ coreLam μ lam hn).card +
    (nuExt μ lam hn k).card + (2 + (Finset.Icc 1 (n - 3)).card)

/-- After normalizing the exterior and observers, exactly `n²+1` powers of
`1-t` remain for the lattice polynomial, including the pivot. -/
theorem exteriorObserverCount_add_window (hL : LShaped μ lam k) :
    exteriorObserverCount hn k + (n ^ 2 + 1) = μ.size + (hook21 k).size + lam.size := by
  have h3 := hL.2.2
  rw [hn] at h3
  have hμ := coreMu_subset hn hL.1
  have hout := coreLam_subset hn hL.1 (by omega)
  have ha := Finset.card_le_card hμ
  have hb := Finset.card_le_card hout
  have hc := card_cores hn hL.1 (by omega)
  have hd := card_nuExt hn hL
  rw [exteriorObserverCount, Finset.card_sdiff_of_subset hμ, Finset.card_sdiff_of_subset hout,
    Nat.card_Icc, Hook21.hook21_size_eq]
  unfold YoungDiagram.size
  omega

open BddNonneg in
/-- Each of the physical factors in `F_T · O` has a nonnegative normalized value.
This uses the flipped hook state on `λ` prescribed by `extProdMac`. -/
theorem bddNonneg_exterior_observers (k : ℕ) :
    BddNonneg (extProdMac μ lam hn k * obsMac μ lam hn k /
      (1 - macT) ^ exteriorObserverCount hn k) := by
  unfold extProdMac obsMac exteriorObserverCount
  refine normalized_mul (normalized_mul (normalized_mul ?_ ?_) ?_) (normalized_mul ?_ ?_)
  · apply normalized_prod
    intro c _
    split <;> exact binomial _ _
  · apply normalized_prod
    intro c _
    split <;> exact binomial _ _
  · apply normalized_prod
    intro r _
    split <;> exact binomial _ _
  · have ht : 1 - macT ≠ 0 := by
      simpa using one_sub_macQ_pow_mul_macT_pow_ne_zero (i := 0) (j := 1) (Or.inr one_ne_zero)
    rw [pow_two, ← div_mul_div_comm, div_self ht, mul_one]
    exact alpha
  · exact normalized_prod _ fun _ _ => binomial _ _

end UnionCorr.Zeta
