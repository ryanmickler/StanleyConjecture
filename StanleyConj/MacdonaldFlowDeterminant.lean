import StanleyConj.MacdonaldFlowEuler

/-!
# Determinants of the mixed hooks and the inverted pairs

This proves the unit calculation following (11) in
`879bab1:notes/macdonald_flow_tangent_cone.md`, §4. The lower hooks on
the input boundary give the first determinant. Each ordered pair of
distinct growing columns gives the product of their heights in the
remaining triangular exponent.
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


variable {μ ν lam : YoungDiagram}

/-- The exponent of t from the inverted mixed hooks in the initial diagram. -/
def mixedLeg (ν lam : YoungDiagram) : ℕ :=
  ∑ c ∈ ν.cells, (lam.colLen c.2 - c.1)

/-- The unsigned upper hook in column notation, with row starting at zero. -/
theorem upper_bin {ρ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ρ.cells) :
    record (macUpper macQ macT ρ c) =
      bin ((ρ.arm c : ℤ) + 1) (1 - ρ.colLen c.2 + c.1) := by
  have h := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1,c.2) ∈ ρ from hc)
  have he : 1 - (ρ.colLen c.2 : ℤ) + c.1 = -(ρ.leg c : ℤ) := by
    unfold YoungDiagram.leg
    omega
  rw [bin, he, u, inv_zpow, zpow_neg, inv_inv, zpow_natCast,
    ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast, macUpper]

/-- The unsigned lower hook in column notation. -/
theorem lower_bin {ρ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ρ.cells) :
    record (macLower macQ macT ρ c) =
      bin (ρ.arm c) (-(ρ.colLen c.2 : ℤ) + c.1) := by
  have h := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1,c.2) ∈ ρ from hc)
  have he : -(ρ.colLen c.2 : ℤ) + c.1 = -(↑(ρ.leg c + 1) : ℤ) := by
    unfold YoungDiagram.leg
    omega
  rw [bin, he, u, inv_zpow, zpow_neg, inv_inv, zpow_natCast, zpow_natCast, macLower]

/-- A reversed nonzero hook contributes one additional sign. -/
theorem record_neg {x : QQt} (hx : -x ≠ 0) : record (-x) = record (-1) + record x := by
  rw [← neg_one_mul x] at hx ⊢
  exact record_mul hx

/-- The first boundary in B differs from the second mixed character
by a determinant and the local increment on growing columns. -/
theorem initial_hook (h : ν ≤ lam) {c : ℕ × ℕ} (hc : c ∈ ν.cells)
    (hn : (if c.2 ∈ colsOf (skew ν lam) then -macUpper macQ macT ν c
      else -macLower macQ macT ν c) ≠ 0) :
    record (if c.2 ∈ colsOf (skew ν lam) then -macUpper macQ macT ν c
      else -macLower macQ macT ν c) =
      bin (-(ν.arm c : ℤ)) ((lam.colLen c.2 : ℤ) - c.1) +
      ν.arm c • record macQ + (lam.colLen c.2 - c.1) • record macT -
      (if c.2 ∈ colsOf (skew ν lam) then
        hook bin (ν.colLen c.2) (lam.colLen c.2) (ν.arm c) c.1 else 0) := by
  have hv := colLen_mono h c.2
  have hl := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1,c.2) ∈ ν from hc)
  have he := bin_sub_dual (ν.arm c) (-(lam.colLen c.2 : ℤ) + c.1) (Or.inr (by omega))
  rw [show -(-(lam.colLen c.2 : ℤ) + c.1) = lam.colLen c.2 - (c.1 : ℤ) by omega,
    show -(lam.colLen c.2 : ℤ) + c.1 = -(↑(lam.colLen c.2 - c.1) : ℤ) by omega,
    record_u, neg_smul, smul_neg, neg_neg, natCast_zsmul, natCast_zsmul] at he
  have he' := sub_eq_iff_eq_add.mp he
  rw [show -(↑(lam.colLen c.2 - c.1) : ℤ) = -(lam.colLen c.2 : ℤ) + c.1 by omega] at he'
  split_ifs with hec
  · rw [ite_eq_left hec] at hn
    rw [record_neg hn, upper_bin hc, hook, he']
    nth_rw 1 [eq_neg_of_add_eq_zero_left sign_add_sign]
    abel
  · rw [ite_eq_right hec] at hn
    have hv' := le_antisymm hv (not_lt.mp (mt mem_colsOf_skew.mpr hec))
    rw [record_neg hn, lower_bin hc, hv', he']
    nth_rw 1 [eq_neg_of_add_eq_zero_left sign_add_sign]
    abel

/-- The output boundary in B accounts for the other mixed hook and
the increment in each growing column. -/
theorem final_hook (h : ν ≤ lam) {c : ℕ × ℕ} (hc : c ∈ lam.cells)
    (hn : (if c.2 ∈ colsOf (skew ν lam) then -macLower macQ macT lam c
      else -macUpper macQ macT lam c) ≠ 0) :
    record (if c.2 ∈ colsOf (skew ν lam) then -macLower macQ macT lam c
      else -macUpper macQ macT lam c) =
      record (-1) + bin ((lam.arm c : ℤ)+1) ((c.1 : ℤ)+1-ν.colLen c.2) +
      (if c.2 ∈ colsOf (skew ν lam) then
        hook bin (ν.colLen c.2) (lam.colLen c.2) (lam.arm c) c.1 else 0) := by
  rw [show (c.1 : ℤ)+1-ν.colLen c.2 = 1 - (ν.colLen c.2 : ℤ) + c.1 by omega]
  split_ifs with hec
  · rw [ite_eq_left hec] at hn
    rw [record_neg hn, lower_bin hc, hook]
    abel
  · rw [ite_eq_right hec] at hn
    have hv := le_antisymm (colLen_mono h c.2) (not_lt.mp (mt mem_colsOf_skew.mpr hec))
    rw [record_neg hn, upper_bin hc, hv, add_zero]

/-- Evaluation of B against the mixed character. The two signs in each
initial cell cancel, leaving precisely one sign per output cell. -/
theorem record_endpointB (h : ν ≤ lam) (hb : endpointB ν lam ≠ 0) :
    record (endpointB ν lam) =
      euler (mixedWeights ν lam) + lam.size • record (-1) + armSum ν • record macQ +
        mixedLeg ν lam • record macT +
        (hookChange bin ν lam lam - hookChange bin ν lam ν) := by
  unfold endpointB at hb ⊢
  dsimp only at hb ⊢
  have hn := left_ne_zero_of_mul hb
  have hl := right_ne_zero_of_mul hb
  rw [record_mul hb, record_prod hn, record_prod hl,
    sum_congr rfl (fun c hc => initial_hook h hc (prod_ne_zero_iff.mp hn _ hc)),
    sum_congr rfl (fun c hc => final_hook h hc (prod_ne_zero_iff.mp hl _ hc)),
    mixedWeights, euler_add, euler_map, euler_map]
  simp only [wt2, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show TBasis.e1 ≠ .e2 by decide),
    Finsupp.single_eq_of_ne (show TBasis.e2 ≠ .e1 by decide), add_zero, zero_add,
    sum_sub_distrib, sum_add_distrib, sum_const, ← sum_smul, hookChange,
    YoungDiagram.size, armSum, mixedLeg]
  abel

/-- Each row of the second chain contributes β times the inverse t-power
given by the length of the first chain. This is the determinant of R in (11). -/
theorem antisymmetric_eq (h : ν ≤ lam) {i j : ℕ} (hij : i < j) :
    antisymmetric bin ν lam i j =
      (lam.colLen j - ν.colLen j) • record beta -
      ((lam.colLen i - ν.colLen i) * (lam.colLen j - ν.colLen j)) • record macT := by
  have hv := colLen_mono h i
  have hl := lam.colLen_anti i j hij.le
  unfold antisymmetric remainder dual
  rw [← sum_sub_distrib]
  let d := (j : ℤ) - i
  have step (r : ℕ) (hr : r ∈ Ico (ν.colLen j) (lam.colLen j)) :
      (bin (1-d) (lam.colLen i - (r : ℤ)) - bin (-d) (ν.colLen i - 1 - (r : ℤ))) -
      (bin (-(1-d)) (-(lam.colLen i - (r : ℤ))) -
        bin (-(-d)) (-(ν.colLen i - 1 - (r : ℤ)))) =
      record beta - (lam.colLen i - ν.colLen i) • record macT := by
    have hr' := (mem_Ico.mp hr).2
    rw [sub_sub_sub_comm, bin_sub_dual _ _ (Or.inr (by omega)),
      bin_sub_dual _ _ (Or.inl (by unfold d; omega)), record_beta, record_u,
      ← natCast_zsmul, Nat.cast_sub hv]
    module
  rw [sum_congr rfl step, sum_const, Nat.card_Ico, nsmul_sub, ← mul_smul, mul_comm]

/-- The triangular number in the flow monomial. -/
def tri (a : ℕ) : ℕ := a * (a + 1) / 2

/-- Twice the triangular number, without natural number division. -/
theorem tri_double (a : ℕ) : tri a * 2 = a * (a+1) := by
  have he := sum_range_id_mul_two (a+1)
  rw [sum_range_id, Nat.add_sub_cancel, mul_comm (a+1)] at he
  exact he

/-- Sum of the full remaining column lengths above the initial boundary. -/
theorem tri_column {v l : ℕ} (h : v ≤ l) :
    ∑ r ∈ Ico v l, (l-r) = tri (l-v) := by
  have he : (∑ r ∈ Ico v l, (l-r)) = ∑ x ∈ Ico 1 (l-v+1), x := by
    refine sum_bij' (fun r _ => l-r) (fun x _ => l-x) ?_ ?_ ?_ ?_ ?_
    all_goals intros; simp_all only [mem_Ico] <;> omega
  have hk := sum_range_add_sum_Ico (fun i => i) (by omega : 1 ≤ l-v+1)
  rw [sum_range_one, zero_add, sum_range_id, Nat.add_sub_cancel, mul_comm (l-v+1)] at hk
  exact he.trans hk

/-- The total mixed leg exponent and the separate column triangles
together account for every lower hook of the output. -/
theorem mixedLeg_add_tri (h : ν ≤ lam) :
    mixedLeg ν lam + (∑ i, tri (height ν lam i)) = legSum lam + lam.size := by
  have hs := skew_columns ν lam (fun c => lam.colLen c.2 - c.1)
  simp only [tri_column (colLen_mono h _)] at hs
  unfold mixedLeg height
  rw [← hs, add_comm, skew, sum_sdiff (show ν.cells ⊆ lam.cells from h)]
  calc
    _ = ∑ c ∈ lam.cells, (lam.leg c + 1) := by
      refine sum_congr rfl fun c hc => ?_
      have hl := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1,c.2) ∈ lam from hc)
      unfold YoungDiagram.leg
      omega
    _ = _ := by simp [sum_add_distrib, legSum, YoungDiagram.size]

/-- Polarization of the triangular number accounts for the residual
determinants over all strict pairs of columns. -/
theorem tri_sum {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ℕ) :
    (∑ i, tri (f i)) + (∑ i, ∑ j with i < j, f i * f j) = tri (∑ i, f i) := by
  have h : ∑ i, ∑ j, f i * f j =
      (∑ i, f i * f i) + ∑ i, ∑ j with i < j, (f i * f j + f j * f i) := by
    exact_mod_cast split_pairs (fun i j => (f i : ℤ) * (f j : ℤ))
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  simp_rw [← mul_sum] at h
  rw [← sum_mul] at h
  rw [Nat.add_mul, sum_mul, sum_mul, tri_double, mul_add, mul_one, h]
  simp only [tri_double, mul_add, mul_one]
  simp only [sum_add_distrib, mul_two]
  have hh : (∑ i, ∑ j with i < j, f j * f i) = ∑ i, ∑ j with i < j, f i * f j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _
  rw [hh]
  ac_rfl

/-- Combining the two determinants yields the exponent in (8), including
every unchanged column of the initial diagram. -/
theorem mixedLeg_add_cross (h : ν ≤ lam) (hs : μ.size + ν.size = lam.size) :
    mixedLeg ν lam + tri μ.size = legSum lam + lam.size +
      ∑ i, ∑ j with i < j, height ν lam i * height ν lam j := by
  have ht := tri_sum (height ν lam)
  rw [sum_height h, ← hs, Nat.add_sub_cancel] at ht
  rw [← ht, ← add_assoc, mixedLeg_add_tri h]
end MacdonaldFlow.Cone.Character
