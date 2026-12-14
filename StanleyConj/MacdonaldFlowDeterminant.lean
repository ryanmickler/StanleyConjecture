import StanleyConj.MacdonaldFlowEuler

/-!
# The reversed hook product and the determinants in the endpoint identity

This module proves two parts of the proof of the endpoint identity (8) in
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, in the
additive records of `StanleyConj.MacdonaldFlowEuler`. First, the record of the
reversed hook product B is ε(M), the record of the Euler product of the mixed
hook character M, plus a sign, a monomial, and the hook terms of the growing
columns (`MacdonaldFlow.Cone.Character.record_endpointB`). Second, for columns
i < j the record ε(R_{ij}) − ε(R_{ij}^*) is the record of the determinant
β^{h_j} u^{h_i h_j} (`MacdonaldFlow.Cone.Character.antisymmetric_eq`). The
remaining lemmas add up the exponents of t. The identity (8) itself is
`MacdonaldFlow.Cone.HasAmbientWeights.endpointIdentity` in
`StanleyConj.MacdonaldFlowEndpointIdentity`.

## Notation

* T = (μ, ν; λ) with ν ⊆ λ. Cells c = (r, b) have zero-based row r and column b,
  in French notation. ρ′_b is the length of column b of ρ, and a_ρ(c), l_ρ(c) are
  the arm and leg of c in ρ.
* A growing column is a column of λ that contains a cell of λ/ν. For every
  column b, V_b := ν′_b, L_b := λ′_b and h_b := L_b − V_b, so b is a growing
  column if and only if h_b > 0 (`MacdonaldFlow.height` gives h_b for the i-th
  growing column).
* u := t⁻¹ and β := q/t. With a := a_ρ(c) and l := l_ρ(c), the upper and lower
  hooks of c in ρ are 1 − q^{a+1} t^{l} and 1 − q^{a} t^{l+1}. B
  (`MacdonaldFlow.endpointB`) is the product of the negatives of the upper
  hooks in ν of the cells of ν in growing columns, the lower hooks in ν of the
  other cells of ν, the lower hooks in λ of the cells of λ in growing columns,
  and the upper hooks in λ of the other cells of λ.
* The record of x ∈ ℚ(q, t) is (1, 0) if x = 0 and (0, x) otherwise, an element
  of ℤ × ℚ(q, t)ˣ with the units written additively
  (`MacdonaldFlow.Cone.Character.record`). For integers a and b, ε(a, b) is the
  record of 1 − q^a u^b (`MacdonaldFlow.Cone.Character.bin`). For a virtual
  character χ = Σ n_{a,b} q^a u^b, ε(χ) := Σ n_{a,b} ε(a, b).
* M (`MacdonaldFlow.Cone.mixedWeights`) is the multiset of the weights
  q^{a_λ(z)+1} u^{−l_ν(z)} for z in λ and q^{−a_ν(z)} u^{l_λ(z)+1} for z in ν, where
  the leg relative to a diagram may be negative. ε(M) is the sum of ε(a, b) over
  the weights q^a u^b of M with multiplicity (`MacdonaldFlow.Cone.Character.euler`).
* The hook term of a cell in row r with arm d in a growing column b
  (`MacdonaldFlow.Cone.Character.hook`) is ε(d, r − L_b) − ε(d + 1, r + 1 − V_b),
  which is ε((u^{−L_b} − β u^{−V_b}) q^d u^r). For a diagram ρ, Θ(ρ) is the sum of
  the hook terms, with arms in ρ, over the cells of ρ in growing columns
  (`MacdonaldFlow.Cone.Character.hookChange`).
* For columns i < j, R_{ij} := Σ_{V_j ≤ r < L_j} q^{i−j}(q u^{L_i−r} − u^{V_i−r−1}),
  and R_{ij}^* is obtained by replacing each weight q^a u^b with q^{−a} u^{−b}.
  The difference ε(R_{ij}) − ε(R_{ij}^*) is
  `MacdonaldFlow.Cone.Character.antisymmetric`.
* a(ν) is the sum of the arms of the cells of ν (`UnionCorr.armSum`), and n(λ)
  is the sum of the legs of the cells of λ (`YoungDiagram.legSum`).
* ℓ(ν, λ) := Σ_{(r, b) ∈ ν} (λ′_b − r) (`MacdonaldFlow.Cone.Character.mixedLeg`),
  and τ(a) := a(a + 1)/2 (`MacdonaldFlow.Cone.Character.tri`).

## Main results

* `MacdonaldFlow.Cone.Character.record_endpointB`: for ν ⊆ λ and B ≠ 0, the record
  of B is ε(M) plus |λ| times the record of −1, plus a(ν) times the record of q,
  plus ℓ(ν, λ) times the record of t, plus Θ(λ) − Θ(ν).
* `MacdonaldFlow.Cone.Character.antisymmetric_eq`: for ν ⊆ λ and columns i < j,
  ε(R_{ij}) − ε(R_{ij}^*) is h_j times the record of β minus h_i h_j times the
  record of t.
* `MacdonaldFlow.Cone.Character.mixedLeg_add_cross`: for ν ⊆ λ and
  |μ| + |ν| = |λ|, ℓ(ν, λ) + τ(|μ|) = n(λ) + |λ| + Σ_{i < j} h_i h_j, where i < j
  runs over pairs of growing columns.

## Sources

`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4, "The exact
endpoint identity": the definition of ℬ, the mixed hook character M, the terms
R_{ij} and the paragraph "Recovering the unit".
-/

noncomputable section

open Finset UnionCorr UnionCorr.Windowing SymFun Geo

namespace MacdonaldFlow.Cone.Character


variable {μ ν lam : YoungDiagram}

/-- ℓ(ν, λ) := Σ_{(r, b) ∈ ν} (λ′_b − r). For ν ⊆ λ, the summand of a cell c of ν is
l_λ(c) + 1. The sum is the exponent of t in the record of B that comes from the cells of ν. -/
def mixedLeg (ν lam : YoungDiagram) : ℕ :=
  ∑ c ∈ ν.cells, (lam.colLen c.2 - c.1)

/-- For a cell c = (r, b) of ρ, the record of the upper hook 1 − q^{a+1} t^{l} is
ε(a + 1, 1 − ρ′_b + r), where a and l are the arm and leg of c in ρ. Here
1 − ρ′_b + r = −l. -/
theorem upper_bin {ρ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ρ.cells) :
    record (macUpper macQ macT ρ c) =
      bin ((ρ.arm c : ℤ) + 1) (1 - ρ.colLen c.2 + c.1) := by
  have h := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1,c.2) ∈ ρ from hc)
  have he : 1 - (ρ.colLen c.2 : ℤ) + c.1 = -(ρ.leg c : ℤ) := by
    unfold YoungDiagram.leg
    omega
  rw [bin, he, u, inv_zpow, zpow_neg, inv_inv, zpow_natCast,
    ← Nat.cast_one (R := ℤ), ← Nat.cast_add, zpow_natCast, macUpper]

/-- For a cell c = (r, b) of ρ, the record of the lower hook 1 − q^{a} t^{l+1} is
ε(a, r − ρ′_b), where a and l are the arm and leg of c in ρ. Here r − ρ′_b = −(l + 1). -/
theorem lower_bin {ρ : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ ρ.cells) :
    record (macLower macQ macT ρ c) =
      bin (ρ.arm c) (-(ρ.colLen c.2 : ℤ) + c.1) := by
  have h := YoungDiagram.mem_iff_lt_colLen.mp (show (c.1,c.2) ∈ ρ from hc)
  have he : -(ρ.colLen c.2 : ℤ) + c.1 = -(↑(ρ.leg c + 1) : ℤ) := by
    unfold YoungDiagram.leg
    omega
  rw [bin, he, u, inv_zpow, zpow_neg, inv_inv, zpow_natCast, zpow_natCast, macLower]

/-- If −x ≠ 0, the record of −x is the record of −1 plus the record of x. -/
theorem record_neg {x : QQt} (hx : -x ≠ 0) : record (-x) = record (-1) + record x := by
  rw [← neg_one_mul x] at hx ⊢
  exact record_mul hx

/-- For ν ⊆ λ and a cell c = (r, b) of ν, let x be the negative of the upper hook of
c in ν if b is a growing column and the negative of the lower hook otherwise.
If x ≠ 0, the record of x is ε(−a_ν(c), λ′_b − r), plus a_ν(c) times the record of q,
plus (λ′_b − r) times the record of t, minus the hook term of c with arm a_ν(c) if b is a
growing column. The first term is ε of the weight q^{−a_ν(c)} u^{l_λ(c)+1} of c in the second
part of M. -/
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

/-- For ν ⊆ λ and a cell c = (r, b) of λ, let x be the negative of the lower hook of
c in λ if b is a growing column and the negative of the upper hook otherwise.
If x ≠ 0, the record of x is the record of −1, plus ε(a_λ(c) + 1, r + 1 − ν′_b), plus the
hook term of c with arm a_λ(c) if b is a growing column. The second term is ε of the weight
q^{a_λ(c)+1} u^{−l_ν(c)} of c in the first part of M. -/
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

/-- For ν ⊆ λ and B ≠ 0, the record of B is ε(M), plus |λ| times the record of −1, plus
a(ν) times the record of q, plus ℓ(ν, λ) times the record of t, plus Θ(λ) − Θ(ν). The proof
applies `MacdonaldFlow.Cone.Character.initial_hook` to the cells of ν and
`MacdonaldFlow.Cone.Character.final_hook` to the cells of λ. For a cell of ν the record of −1
from the sign of the reversed hook cancels the record of −1 from rewriting its factor as ε of a
weight of M, so one record of −1 remains for each cell of λ. -/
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

/-- For ν ⊆ λ and columns i < j, ε(R_{ij}) − ε(R_{ij}^*) is h_j times the record of β minus
h_i h_j times the record of t. Each of the h_j rows r with V_j ≤ r < L_j contributes the record
of β u^{h_i}. This is the determinant of
R_{ij} in the paragraph "Recovering the unit" of
`notes/inprogress/macdonald_flow_polytope/ambient_theorem.md`, §4. -/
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

/-- The triangular number τ(a) := a(a + 1)/2. -/
def tri (a : ℕ) : ℕ := a * (a + 1) / 2

/-- 2τ(a) = a(a + 1). -/
theorem tri_double (a : ℕ) : tri a * 2 = a * (a+1) := by
  have he := sum_range_id_mul_two (a+1)
  rw [sum_range_id, Nat.add_sub_cancel, mul_comm (a+1)] at he
  exact he

/-- For v ≤ l, Σ_{v ≤ r < l} (l − r) = τ(l − v). -/
theorem tri_column {v l : ℕ} (h : v ≤ l) :
    ∑ r ∈ Ico v l, (l-r) = tri (l-v) := by
  have he : (∑ r ∈ Ico v l, (l-r)) = ∑ x ∈ Ico 1 (l-v+1), x := by
    refine sum_bij' (fun r _ => l-r) (fun x _ => l-x) ?_ ?_ ?_ ?_ ?_
    all_goals intros; simp_all only [mem_Ico] <;> omega
  have hk := sum_range_add_sum_Ico (fun i => i) (by omega : 1 ≤ l-v+1)
  rw [sum_range_one, zero_add, sum_range_id, Nat.add_sub_cancel, mul_comm (l-v+1)] at hk
  exact he.trans hk

/-- For ν ⊆ λ, ℓ(ν, λ) + Σ_i τ(h_i) = n(λ) + |λ|, where i runs over the growing columns.
Both sides are Σ_{(r, b) ∈ λ} (λ′_b − r): the cells of ν give ℓ(ν, λ), and the cells of λ/ν in
a growing column give τ of its height h_i (`MacdonaldFlow.Cone.Character.tri_column`). -/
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

/-- For natural numbers f_i indexed by a finite linearly ordered set,
Σ_i τ(f_i) + Σ_{i < j} f_i f_j = τ(Σ_i f_i). -/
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

/-- For ν ⊆ λ and |μ| + |ν| = |λ|, ℓ(ν, λ) + τ(|μ|) = n(λ) + |λ| + Σ_{i < j} h_i h_j, with i < j
running over pairs of growing columns. This combines the exponents of t from B and from the
determinants of the R_{ij} into the exponent of t in (8). -/
theorem mixedLeg_add_cross (h : ν ≤ lam) (hs : μ.size + ν.size = lam.size) :
    mixedLeg ν lam + tri μ.size = legSum lam + lam.size +
      ∑ i, ∑ j with i < j, height ν lam i * height ν lam j := by
  have ht := tri_sum (height ν lam)
  rw [sum_height h, ← hs, Nat.add_sub_cancel] at ht
  rw [← ht, ← add_assoc, mixedLeg_add_tri h]
end MacdonaldFlow.Cone.Character
