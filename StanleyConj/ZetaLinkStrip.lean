import StanleyConj.ZetaLink
import StanleyConj.ZetaLinkGap

/-!
# Components, strip rows and core boxes of a vertical strip

Auxiliary facts for `ExtSign` and `ExtWeightsTable`: the positions of the components in natural
numbers, the membership in `coreMu` and `coreLam`, and the counts used in the sign. The statements
are elementary and no source is used.
-/

open MvPolynomial Geo

namespace UnionCorr

namespace Zeta

namespace Link

open Classical

variable (μ lam : YoungDiagram) {n : ℕ} (hn : (KTT.stripCols μ lam).card = n)

/-- The column `c_a` of each component is longer in `λ` than in `μ`: `μ'_{c_a} < λ'_{c_a}`. -/
theorem colLen_lt (a : Fin n) :
    μ.colLen (compCol μ lam hn a) < lam.colLen (compCol μ lam hn a) :=
  (mem_stripCols_iff μ lam _).1 (compCol_mem μ lam hn a)

/-- The first row of component `a`, as a natural number, is `f_a = μ'_{c_a}`. -/
theorem firstRow_toNat (a : Fin n) :
    (firstRow μ lam hn a).toNat = μ.colLen (compCol μ lam hn a) := by
  simp [firstRow]

/-- The last row of component `a`, as a natural number, is `ℓ_a = λ'_{c_a} - 1`. -/
theorem lastRow_toNat (a : Fin n) :
    (lastRow μ lam hn a).toNat = lam.colLen (compCol μ lam hn a) - 1 := by
  unfold lastRow
  omega

/-- Distinct components lie in distinct columns: `c_a = c_b` implies `a = b`. -/
theorem compCol_inj {a b : Fin n} (h : compCol μ lam hn a = compCol μ lam hn b) : a = b :=
  (compCol_strictMono μ lam hn).injective h

variable {μ lam}

/-- For `μ ≤ λ`, every row length satisfies `μ_r ≤ λ_r`. -/
theorem rowLen_le (h : μ ≤ lam) (r : ℕ) : μ.rowLen r ≤ lam.rowLen r := by
  by_contra hlt
  push_neg at hlt
  have h1 : (r, lam.rowLen r) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.2 hlt
  have h2 : (r, lam.rowLen r) ∈ lam := h h1
  rw [YoungDiagram.mem_iff_lt_rowLen] at h2
  exact lt_irrefl _ h2

/-- In a vertical strip, a component to the right has smaller row indices: for `a < b`,
`λ'_{c_b} ≤ μ'_{c_a}`, that is, the last row `ℓ_b` of component `b` has a smaller index than the
first row `f_a` of component `a` (`ℓ_b < f_a`). -/
theorem colLen_le_of_lt (hs : KTT.IsVerticalStrip μ lam) {a b : Fin n} (h : a < b) :
    lam.colLen (compCol μ lam hn b) ≤ μ.colLen (compCol μ lam hn a) :=
  KTT.stripOrder μ lam hs _ (compCol_mem μ lam hn b) _ (compCol_mem μ lam hn a)
    (compCol_strictMono μ lam hn h)

/-- A row that contains a box of `λ/μ` is a strip row. -/
theorem stripRow_of_mem {r c : ℕ} (h1 : μ.colLen c ≤ r) (h2 : r < lam.colLen c) :
    stripRow μ lam r := by
  unfold stripRow
  have a1 : (r, c) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 h2
  have a2 : (r, c) ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  rw [YoungDiagram.mem_iff_lt_rowLen] at a1 a2
  omega

/-- In a row that is not a strip row, `μ` and `λ` have the same boxes. -/
theorem mem_iff_of_not_stripRow (h : μ ≤ lam) {c : ℕ × ℕ} (hc : ¬ stripRow μ lam c.1) :
    c ∈ μ ↔ c ∈ lam := by
  obtain ⟨r, c⟩ := c
  have := rowLen_le h r
  unfold stripRow at hc
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  have : μ.rowLen r = lam.rowLen r := by
    simp only at hc
    omega
  rw [this]

variable (μ lam)

theorem mem_coreMu (c : ℕ × ℕ) : c ∈ coreMu μ lam hn ↔
    ∃ i j : Fin n, i < j ∧ c = (lam.colLen (compCol μ lam hn j) - 1, compCol μ lam hn i) := by
  unfold coreMu
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact ⟨i, j, hp.2, by rw [lastRow_toNat]⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨(i, j), by simp [hij], by rw [lastRow_toNat]⟩

/-- For `n ≥ 1`, a box is a core box of `λ` exactly when it is `c_ij = (f_i, c_j)` for some
`j ≤ i` with `i ≠ 0`, or it is `c_00 = (λ'_{c_0} - 1, c_0)`. -/
theorem mem_coreLam (h0 : 0 < n) (c : ℕ × ℕ) : c ∈ coreLam μ lam hn ↔
    (∃ i j : Fin n, j ≤ i ∧ (i : ℕ) ≠ 0 ∧
      c = (μ.colLen (compCol μ lam hn i), compCol μ lam hn j)) ∨
    c = (lam.colLen (compCol μ lam hn ⟨0, h0⟩) - 1, compCol μ lam hn ⟨0, h0⟩) := by
  unfold coreLam
  rw [dif_pos h0, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, lastRow_toNat]
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨⟨i, j⟩, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact ⟨i, j, hp.2.1, hp.2.2, by rw [firstRow_toNat]⟩
  · rintro ⟨i, j, hij, hi, rfl⟩
    exact ⟨(i, j), by simp [hij, hi], by rw [firstRow_toNat]⟩

/-- Every core box of `μ` lies in a strip row. -/
theorem stripRow_of_mem_coreMu {c : ℕ × ℕ} (hc : c ∈ coreMu μ lam hn) : stripRow μ lam c.1 := by
  obtain ⟨i, j, -, rfl⟩ := (mem_coreMu μ lam hn c).1 hc
  have := colLen_lt μ lam hn j
  exact stripRow_of_mem (c := compCol μ lam hn j) (by omega) (by omega)

/-- Every core box of `λ` lies in a strip row. -/
theorem stripRow_of_mem_coreLam {c : ℕ × ℕ} (hc : c ∈ coreLam μ lam hn) :
    stripRow μ lam c.1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · simp [coreLam] at hc
  rcases (mem_coreLam μ lam hn h0 c).1 hc with ⟨i, j, -, -, rfl⟩ | rfl
  · have := colLen_lt μ lam hn i
    exact stripRow_of_mem (c := compCol μ lam hn i) (by omega) (by omega)
  · have := colLen_lt μ lam hn ⟨0, h0⟩
    exact stripRow_of_mem (c := compCol μ lam hn ⟨0, h0⟩) (by omega) (by omega)

variable {μ lam}

/-- In a vertical strip, the core boxes of `μ` are boxes of `μ`. -/
theorem coreMu_subset (hs : KTT.IsVerticalStrip μ lam) : coreMu μ lam hn ⊆ μ.cells := by
  intro c hc
  obtain ⟨i, j, hij, rfl⟩ := (mem_coreMu μ lam hn c).1 hc
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
  have := colLen_le_of_lt hn hs hij
  have := colLen_lt μ lam hn j
  omega

/-- The number of pairs `(i, j)` in `Fin n × Fin n` with `i < j` is `C(n, 2)`. -/
theorem card_lt_pairs (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2).card = n.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have h : ∀ j : Fin n, (∑ i : Fin n, if i < j then 1 else 0) = (j : ℕ) := by
    intro j
    rw [← Finset.card_filter]
    have : (Finset.univ.filter fun i : Fin n => i < j) = Finset.Iio j := by
      ext i
      simp
    rw [this, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id, Nat.choose_two_right]

/-- In a vertical strip with `n` strip columns, `μ` has `C(n, 2)` core boxes. -/
theorem card_coreMu (hs : KTT.IsVerticalStrip μ lam) : (coreMu μ lam hn).card = n.choose 2 := by
  unfold coreMu
  rw [Finset.card_image_of_injOn, card_lt_pairs]
  rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' heq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hp'
  simp only [Prod.mk.injEq, lastRow_toNat] at heq
  have hi : i = i' := compCol_inj μ lam hn heq.2
  have hj : j = j' := by
    have a1 := colLen_lt μ lam hn j
    have a2 := colLen_lt μ lam hn j'
    rcases lt_trichotomy j j' with h | h | h
    · have := colLen_le_of_lt hn hs h
      omega
    · exact h
    · have := colLen_le_of_lt hn hs h
      omega
  rw [hi, hj]

end Link

end Zeta

end UnionCorr
