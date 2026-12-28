import StanleyConj.GenKTTColumnBalance

/-!
# Proportional row counts on every terminal piece

This proves the conclusion of Section 3 of
`notes/geometric_ktt/horn_separation.md`. Let `n` be the number of rows of the
output of a terminal triple, and let a tight Horn inequality with positive
index coefficient select `k` rows of each diagram. Then the selected rows
contain the fraction `k / n` of the cells of every column of all three
diagrams. Equivalently, among the rows of each positive length the fraction
`k / n` is selected.

The proof compares the motion of one column with a motion of the first output
column, all of whose `k` selected rows are nonempty. The result is stated
without division, and an input may be empty.
-/

noncomputable section
namespace UnionCorr.KTT

open StanleySmooth.Horn

variable {μ ν lam : YoungDiagram} {k : ℕ} {α β γ : YoungDiagram}

/-- The rows of an index partition as a set in the convention of
`subRows`. Row zero is the bottom row. -/
def hornSelection (k : ℕ) (α : YoungDiagram) : Finset ℕ :=
  Finset.univ.image (rows k α)

/-- `selectedHeight` is the height of column `j` in the diagram of the selected
rows. Some of the selected rows may be empty. -/
theorem selectedHeight_eq_colLen (k : ℕ) (ρ α : YoungDiagram) (j : ℕ) :
    selectedHeight k ρ α j = (subRows ρ (hornSelection k α)).colLen j := by
  rw [colLen_subRows, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
    Finset.card_filter, hornSelection, Finset.sum_image (rows_strictAnti k α).injective.injOn]
  simp only [selectedHeight, Finset.mem_range, TanChar.lt_rowLen_iff]

/-- All `k` selected output rows reach the first column, because the Horn
inequality is taken at the output rank and so selects only nonempty output
rows. -/
theorem selectedHeight_output_zero (hi : Indices k lam.length α β γ) :
    selectedHeight k lam γ 0 = k := by
  have hp (i : Fin k) : 0 < lam.rowLen (rows k γ i) :=
    YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (hi.2.2.2.2.2.2.2.1 i))
  simp [selectedHeight, hp]

/-- Compute the total speed of the difference of two motions,
including the case when they move the same column. -/
private theorem columnTotal_sub (ρ : YoungDiagram) (f g : ℕ → ℂ) :
    columnTotal ρ (fun d => f d - g d) = columnTotal ρ f - columnTotal ρ g := by
  unfold columnTotal
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => sub_sub_sub_comm _ _ _ _

/-- **Proportionality for all three diagrams.** Let a tight Horn inequality with
positive index coefficient select `k` of the `n` output rows of a terminal
triple. If a column of any of the three diagrams has height `m` and `a` of its
cells lie in selected rows, then `n a = k m`. The proof applies
`Triple.terminal.triple_balance` to the motion of this column together with a
motion of the first output column that makes the totals agree. -/
theorem Triple.terminal.proportional (ht : Triple.terminal (μ,ν,lam))
    (hi : Indices k lam.length α β γ) (he : width k lam γ = width k μ α + width k ν β) :
    ∀ j, lam.length * selectedHeight k μ α j = k * μ.colLen j ∧
      lam.length * selectedHeight k ν β j = k * ν.colLen j ∧
      lam.length * selectedHeight k lam γ j = k * lam.colLen j := by
  intro j
  have h := ht.triple_balance hi he
  have hzero (ρ : YoungDiagram) : columnTotal ρ 0 = 0 := by simp [columnTotal]
  have hlen : lam.colLen 0 = lam.length := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hm := h (prefixColumn j lam.length) 0 (prefixColumn 0 (μ.colLen j))
      (by simp [prefixColumn]) rfl (by simp [prefixColumn])
      (by rw [columnTotal_prefixColumn, hzero, add_zero, columnTotal_prefixColumn, hlen, mul_comm])
    simp only [sum_prefixColumn, Pi.zero_apply, Finset.sum_const_zero, add_zero,
      selectedHeight_output_zero hi] at hm
    rw [Nat.mul_comm]
    exact_mod_cast hm
  · have hn := h 0 (prefixColumn j lam.length) (prefixColumn 0 (ν.colLen j))
      rfl (by simp [prefixColumn]) (by simp [prefixColumn])
      (by rw [columnTotal_prefixColumn, hzero, zero_add, columnTotal_prefixColumn, hlen, mul_comm])
    simp only [sum_prefixColumn, Pi.zero_apply, Finset.sum_const_zero, zero_add,
      selectedHeight_output_zero hi] at hn
    rw [Nat.mul_comm]
    exact_mod_cast hn
  · have hl := h 0 0 (fun d => prefixColumn j lam.length d - prefixColumn 0 (lam.colLen j) d)
      rfl rfl (by simp [prefixColumn])
      (by rw [hzero, hzero, columnTotal_sub, columnTotal_prefixColumn,
            columnTotal_prefixColumn, hlen]; ring)
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, Finset.sum_sub_distrib,
      sum_prefixColumn, selectedHeight_output_zero hi] at hl
    rw [Nat.mul_comm]
    exact_mod_cast sub_eq_zero.mp hl.symm

/-- For a tight Horn inequality with positive index coefficient at a terminal
triple, the triple of the remaining rows and the triple of the selected rows
form a `ProportionalRowSplit`. The selected rows are the second part and have
the fraction `k / lam.length`. -/
theorem Triple.terminal.proportionalRowSplit (ht : Triple.terminal (μ,ν,lam))
    (hi : Indices k lam.length α β γ) (he : width k lam γ = width k μ α + width k ν β) :
    ProportionalRowSplit (μ,ν,lam)
      (fac2 μ ν lam (hornSelection k α) (hornSelection k β) (hornSelection k γ))
      (fac1 μ ν lam (hornSelection k α) (hornSelection k β) (hornSelection k γ)) k lam.length := by
  have ht' := ht.proportional hi he
  simp only [selectedHeight_eq_colLen] at ht'
  refine ⟨fun j => ⟨?_, (ht' j).1⟩, fun j => ⟨?_, (ht' j).2.1⟩,
    fun j => ⟨?_, (ht' j).2.2⟩⟩ <;> simp only [fac1, fac2, add_comm, colLen_subRows_add]

/-- A supported size-matched triple with nonempty output for which every tight
Horn inequality with positive index coefficient at the output rank selects the
fraction `k / n` of every column of the three diagrams. The comparison of flags
in Section 5 of the separation note uses only these properties of the pieces. -/
def Triple.proportionalSelections (U : Triple) : Prop :=
  0 < U.2.2.size ∧ U.2.2.size = U.1.size + U.2.1.size ∧ U.OnU ∧
    ∀ {k : ℕ} {α β γ : YoungDiagram}, Indices k U.2.2.length α β γ →
      width k U.2.2 γ = width k U.1 α + width k U.2.1 β →
      ∀ j, U.2.2.length * selectedHeight k U.1 α j = k * U.1.colLen j ∧
        U.2.2.length * selectedHeight k U.2.1 β j = k * U.2.1.colLen j ∧
        U.2.2.length * selectedHeight k U.2.2 γ j = k * U.2.2.colLen j

/-- A terminal triple has proportional selections. The later flag argument uses
this property in place of the tangency condition in `Triple.terminal`. -/
theorem Triple.terminal.proportionalSelections {U : Triple} (ht : U.terminal) :
    U.proportionalSelections :=
  ⟨ht.1, ht.2.1, ht.2.2.1, fun hi he => ht.proportional hi he⟩

/-- **Hamiltonian separation for a nonproportional tight index.** Let a
supported size-matched triple with nonempty output have a tight Horn inequality
of positive index coefficient whose selection is not proportional. Then some
point of the union has the same tangent dimension as the monomial triple and
splits into points of two smaller triples. The rows of these two triples need
not be the selected and the remaining rows. -/
theorem split_of_not_proportional (hp : 0 < lam.size) (hs : lam.size = μ.size + ν.size)
    (hon : OnUnion μ ν lam) (hne : ¬ Triple.proportionalSelections (μ,ν,lam)) :
    ∃ q ∈ MvPolynomial.zeroLocus ℂ (unionIdeal μ ν lam),
      Module.finrank ℂ (WGA.tanAt (unionIdeal μ ν lam) 0) =
        Module.finrank ℂ (WGA.tanAt (unionIdeal μ ν lam) q) ∧
      ∃ (a b c a' b' c' : YoungDiagram) (x : TVar a b c → ℂ) (y : TVar a' b' c' → ℂ),
        FixedSplit q x y := by
  have h : ¬ ∀ D : SeparationTest μ ν lam, D.direction ∈ WGA.tanAt (unionIdeal μ ν lam) 0 :=
    fun hall => hne (Triple.terminal.proportionalSelections ⟨hp, hs, hon, hall⟩)
  obtain ⟨D,hD⟩ := not_forall.mp h
  exact D.split hp hs hon hD

/-- **Termination of separation.** A supported size-matched triple with nonempty
output is the row union of terminal triples with proportional selections, and
its tangent dimension is at most the sum of theirs. Equality is
`decompose_proportional_eq` in `GenKTTReduction`. -/
theorem decompose_proportional {T : Triple} (hp : 0 < T.2.2.size)
    (hs : T.2.2.size = T.1.size + T.2.1.size) (hon : T.OnU) :
    ∃ l, RowDecomposition T T.tangentDim l ∧ ∀ U ∈ l, Triple.proportionalSelections U := by
  obtain ⟨l, hl⟩ := decompose_monomial hp hs hon
  exact ⟨l, hl, fun U hU => (hl.terminal U hU).proportionalSelections⟩

end UnionCorr.KTT
