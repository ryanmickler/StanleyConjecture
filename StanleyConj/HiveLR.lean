import StanleyConj.TriGridDefs
import StanleyConj.SchurLittlewoodRichardson
import Mathlib.Algebra.Group.Pointwise.Set.Scalar

/-!
# Knutson–Tao hives and Littlewood–Richardson coefficients

This module connects the triangular-grid hive model of `StanleyConj.TriGridDefs` to
`EnumerativeCombinatorics.IsLRArray` and the Schur Littlewood–Richardson coefficients `lrCoeff`.

For a rank `n` and three partitions `μ, ν, lam` with at most `n` rows, a hive on
`TriGrid.Tri n = {(j, i) ∈ ℤ² : 0 ≤ j ≤ i ≤ n}` is a height function `h : Vtx → R`
(extended by `0` outside `Tri n`) satisfying all unit-rhombus inequalities `TriGrid.IsHiveOver n h`
and the boundary conditions:

* left edge `j = 0`: `h (0, i) = ∑ p < i, ν_p` (`0 ≤ i ≤ n`),
* diagonal `j = i`: `h (i, i) = ∑ p < i, lam_p` (`0 ≤ i ≤ n`),
* bottom edge `i = n`: `h (j, n) = (∑ p < n, ν_p) + ∑ q < j, μ_q` (`0 ≤ j ≤ n`).

For an LR array `a` (`EnumerativeCombinatorics.IsLRArray n lam.rowLen μ.rowLen ν.rowLen a`,
counting entries `q` in row `p` of an LR tableau of shape `lam/ν` and content `μ`), the double
prefix sum

`hiveOfArray n ν a (j, i) = ∑ p < i, (ν_p + ∑ q < j, a p q)`

defines an explicit bijection `lrArrayEquivIntHive` with integer hives. Under this map the three
canonical rhombus slacks (`k = 0, 1, 2` in `TriGrid.slack`) correspond directly to the lattice
condition, nonnegativity below the diagonal, and column strictness of `IsLRArray`, while diagonal
nonnegativity follows inductively from the `k = 0` diagonal rhombi and `0 ≤ μ_{n - 1}`.

## Alignment with `AFPublic`

The support-by-zero convention off `TriGrid.Tri n` mirrors `SkewGT.hiveHeight` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/HiveChart.lean`
([PerAlexandersson/AFPublic](https://github.com/PerAlexandersson/AFPublic), commit
`800f2b8c52c648518e0e57128f889b6c8516ffdf`, Apache-2.0). The rational hive dilation theorem
`natCast_smul_ratHiveSet` mirrors `SkewGT.natCast_smul_lrPolytope` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/Polytope.lean` (same commit), and the
row-length rank bound `lrRank` mirrors `LittlewoodRichardson.lrRank` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/StretchDefs.lean` (same commit).

Note the argument-order convention difference between repositories: `StanleyConj` writes
`lrCoeff μ ν lam` (`c^lam_{μ,ν}`, outer shape last), whereas `AFPublic`'s `SkewGT.lrPolytope`
puts `outer` first (`outer inner μ`). To keep a future migration to `AFPublic` localized to this
file, `HasBoundary` is parameterized by explicit boundary functions `lam mu nu : ℕ → R` rather than
fixed to `YoungDiagram`.

## Main declarations

* `Hive.HasBoundary`, `Hive.IntHive`, `Hive.RatHive`, `Hive.ratHiveSet`, `Hive.lrRank`.
* `Hive.hiveOfArray`, `Hive.arrayOfHive`, `Hive.lrArrayEquivIntHive`.
* `Hive.finite_intHive`, `Hive.lrCoeff_eq_card_intHive`.
* `Hive.lrCoeff_pos_iff_nonempty_intHive`, `Hive.lrCoeff_eq_one_iff_unique_intHive`.
* `Hive.intHive_add`, `Hive.intHive_nsmul`, `Hive.natCast_smul_ratHiveSet`,
  `Hive.nonempty_ratHive_of_stretch_pos`.

## References

* A. Knutson and T. Tao, *The honeycomb model of `GL_n(ℂ)` tensor products I: proof of the
  saturation conjecture*, J. Amer. Math. Soc. 12 (1999), 1055–1090, `arXiv:math/9807160`.
* A. S. Buch, *The saturation conjecture (after A. Knutson and T. Tao)*, Enseign. Math. 46 (2000),
  43–60, `arXiv:math/9810180` (with an appendix by W. Fulton).
-/

noncomputable section

open scoped Pointwise
open Finset TriGrid
open EnumerativeCombinatorics hiding lrCoeff

namespace Hive

/-! ### Boundary conditions and hive spaces -/

/-- Boundary and outside-support conditions for a height function `h : Vtx → R` on `Tri n`
with diagonal increments `lam`, bottom increments `mu`, and left-edge increments `nu`.
The zero-extension condition `off_tri` matches `SkewGT.hiveHeight` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/HiveChart.lean` (commit `800f2b8c`). -/
structure HasBoundary {R : Type*} [AddCommMonoid R] (n : ℕ) (lam mu nu : ℕ → R)
    (h : Vtx → R) : Prop where
  /-- Left edge: `h (0, i)` is the sum of the first `i` entries of `nu`. -/
  left : ∀ i ≤ n, h (0, (i : ℤ)) = ∑ p ∈ range i, nu p
  /-- Diagonal: `h (i, i)` is the sum of the first `i` entries of `lam`. -/
  diag : ∀ i ≤ n, h ((i : ℤ), (i : ℤ)) = ∑ p ∈ range i, lam p
  /-- Bottom edge: `h (j, n)` is the total of `nu` plus the sum of the first `j` entries of `mu`. -/
  bottom : ∀ j ≤ n, h ((j : ℤ), (n : ℤ)) = (∑ p ∈ range n, nu p) + ∑ q ∈ range j, mu q
  /-- Height vanishes outside `Tri n`. -/
  off_tri : ∀ v, v ∉ Tri n → h v = 0

/-- Boundary consistency at the corner `(n, n)`: any height function with boundary `(lam, mu, nu)`
satisfies `∑_{p < n} lam p = ∑_{p < n} nu p + ∑_{q < n} mu q`. -/
theorem HasBoundary.sum_eq {R : Type*} [AddCommMonoid R] {n : ℕ} {lam mu nu : ℕ → R}
    {h : Vtx → R} (hb : HasBoundary n lam mu nu h) :
    ∑ p ∈ range n, lam p = (∑ p ∈ range n, nu p) + ∑ q ∈ range n, mu q :=
  (hb.diag n le_rfl).symm.trans (hb.bottom n le_rfl)

/-- Pointwise addition of height functions adds their boundary data. -/
theorem HasBoundary.add {R : Type*} [AddCommMonoid R] {n : ℕ}
    {lam₁ mu₁ nu₁ lam₂ mu₂ nu₂ : ℕ → R} {g h : Vtx → R}
    (hg : HasBoundary n lam₁ mu₁ nu₁ g) (hh : HasBoundary n lam₂ mu₂ nu₂ h) :
    HasBoundary n (lam₁ + lam₂) (mu₁ + mu₂) (nu₁ + nu₂) (g + h) where
  left i hi := by
    simp only [Pi.add_apply, hg.left i hi, hh.left i hi, sum_add_distrib]
  diag i hi := by
    simp only [Pi.add_apply, hg.diag i hi, hh.diag i hi, sum_add_distrib]
  bottom j hj := by
    simp only [Pi.add_apply, hg.bottom j hj, hh.bottom j hj, sum_add_distrib]
    abel
  off_tri v hv := by
    simp only [Pi.add_apply, hg.off_tri v hv, hh.off_tri v hv, add_zero]

/-- Natural-number scalar multiplication scales boundary data. -/
theorem HasBoundary.nsmul {R : Type*} [AddCommMonoid R] {n : ℕ} {lam mu nu : ℕ → R}
    {h : Vtx → R} (hb : HasBoundary n lam mu nu h) (c : ℕ) :
    HasBoundary n (c • lam) (c • mu) (c • nu) (c • h) where
  left i hi := by
    simp only [Pi.smul_apply, hb.left i hi, smul_sum]
  diag i hi := by
    simp only [Pi.smul_apply, hb.diag i hi, smul_sum]
  bottom j hj := by
    simp only [Pi.smul_apply, hb.bottom j hj, smul_add, smul_sum]
  off_tri v hv := by
    simp only [Pi.smul_apply, hb.off_tri v hv, smul_zero]

/-- Ring scalar multiplication scales boundary data. -/
theorem HasBoundary.smul {R : Type*} [CommRing R] {n : ℕ} {lam mu nu : ℕ → R}
    {h : Vtx → R} (hb : HasBoundary n lam mu nu h) (c : R) :
    HasBoundary n (c • lam) (c • mu) (c • nu) (c • h) where
  left i hi := by
    simp only [Pi.smul_apply, smul_eq_mul, hb.left i hi, mul_sum]
  diag i hi := by
    simp only [Pi.smul_apply, smul_eq_mul, hb.diag i hi, mul_sum]
  bottom j hj := by
    simp only [Pi.smul_apply, smul_eq_mul, hb.bottom j hj, mul_add, mul_sum]
  off_tri v hv := by
    simp only [Pi.smul_apply, smul_eq_mul, hb.off_tri v hv, mul_zero]

/-- Casting an integer boundary height function to `ℚ` preserves `HasBoundary`. -/
theorem HasBoundary.intCast {n : ℕ} {lam mu nu : ℕ → ℤ} {h : Vtx → ℤ}
    (hb : HasBoundary n lam mu nu h) :
    HasBoundary n (fun i => (lam i : ℚ)) (fun i => (mu i : ℚ)) (fun i => (nu i : ℚ))
      (fun v => (h v : ℚ)) where
  left i hi := by exact_mod_cast hb.left i hi
  diag i hi := by exact_mod_cast hb.diag i hi
  bottom j hj := by exact_mod_cast hb.bottom j hj
  off_tri v hv := by exact_mod_cast hb.off_tri v hv

/-- The least rank containing all three Young diagrams `μ, ν, lam`.
Mirrors `LittlewoodRichardson.lrRank` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/StretchDefs.lean` (commit `800f2b8c`). -/
def lrRank (μ ν lam : YoungDiagram) : ℕ :=
  max lam.length (max μ.length ν.length)

/-- Integer hives of rank `n` with boundary `(μ, ν, lam)` (in `StanleyConj` order `c^lam_{μ,ν}`). -/
abbrev IntHive (n : ℕ) (μ ν lam : YoungDiagram) : Type :=
  {h : Vtx → ℤ // IsIntHive n h ∧
    HasBoundary n (fun i => (lam.rowLen i : ℤ)) (fun i => (μ.rowLen i : ℤ))
      (fun i => (ν.rowLen i : ℤ)) h}

/-- Rational hive polytope of rank `n` with boundary `(μ, ν, lam)` as a subset of `Vtx → ℚ`.
Analogous to `SkewGT.lrPolytope` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/Polytope.lean` (commit `800f2b8c`). -/
def ratHiveSet (n : ℕ) (μ ν lam : YoungDiagram) : Set (Vtx → ℚ) :=
  {f : Vtx → ℚ | IsHive n f ∧
    HasBoundary n (fun i => (lam.rowLen i : ℚ)) (fun i => (μ.rowLen i : ℚ))
      (fun i => (ν.rowLen i : ℚ)) f}

/-- Rational hives of rank `n` with boundary `(μ, ν, lam)` as a subtype. -/
abbrev RatHive (n : ℕ) (μ ν lam : YoungDiagram) : Type :=
  {f : Vtx → ℚ // f ∈ ratHiveSet n μ ν lam}

/-! ### Prefix-sum bijection between `EnumerativeCombinatorics.IsLRArray` and integer hives -/

/-- Double prefix-sum hive associated to an LR array `a` with left-edge parts `nu`, extended by `0`
outside `Tri n`. Follows the zero-extension style of `SkewGT.hiveHeight` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/HiveChart.lean` (commit `800f2b8c`). -/
def hiveOfArray (n : ℕ) (nu : ℕ → ℕ) (a : ℕ → ℕ → ℤ) (v : Vtx) : ℤ :=
  if v ∈ Tri n then
    ∑ p ∈ range v.2.toNat, ((nu p : ℤ) + ∑ q ∈ range v.1.toNat, a p q)
  else 0

/-- Evaluation of `hiveOfArray` at a lattice point `((j : ℤ), (i : ℤ))` inside `Tri n`. -/
theorem hiveOfArray_apply {n : ℕ} {nu : ℕ → ℕ} {a : ℕ → ℕ → ℤ} {j i : ℕ}
    (hji : j ≤ i) (hin : i ≤ n) :
    hiveOfArray n nu a ((j : ℤ), (i : ℤ)) =
      ∑ p ∈ range i, ((nu p : ℤ) + ∑ q ∈ range j, a p q) := by
  have hv : ((j : ℤ), (i : ℤ)) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  simp [hiveOfArray, hv]

/-- Horizontal difference of `hiveOfArray` equals the partial column sum of `a`. -/
theorem hiveOfArray_horiz {n : ℕ} {nu : ℕ → ℕ} {a : ℕ → ℕ → ℤ} {j i : ℕ}
    (hji : j + 1 ≤ i) (hin : i ≤ n) :
    hiveOfArray n nu a (((j + 1 : ℕ) : ℤ), (i : ℤ)) - hiveOfArray n nu a ((j : ℤ), (i : ℤ)) =
      ∑ p ∈ range i, a p j := by
  rw [hiveOfArray_apply hji hin, hiveOfArray_apply (by omega) hin, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_range_succ]
  ring

/-- Vertical difference of `hiveOfArray` equals `nu i` plus the partial row sum of `a`. -/
theorem hiveOfArray_vert {n : ℕ} {nu : ℕ → ℕ} {a : ℕ → ℕ → ℤ} {j i : ℕ}
    (hji : j ≤ i) (hin : i + 1 ≤ n) :
    hiveOfArray n nu a ((j : ℤ), ((i + 1 : ℕ) : ℤ)) - hiveOfArray n nu a ((j : ℤ), (i : ℤ)) =
      (nu i : ℤ) + ∑ q ∈ range j, a i q := by
  rw [hiveOfArray_apply (by omega) hin, hiveOfArray_apply hji (by omega), sum_range_succ]
  ring

/-- Every `IsLRArray` maps under `hiveOfArray` to an integer hive on `Tri n`. -/
theorem isIntHive_hiveOfArray {n : ℕ} {lam mu nu : ℕ → ℕ} {a : ℕ → ℕ → ℤ}
    (ha : IsLRArray n lam mu nu a) :
    IsIntHive n (hiveOfArray n nu a) := by
  unfold IsIntHive
  rw [isHiveOver_iff_three]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨j, i⟩ hr
    rw [rhombIn_zero_iff] at hr
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' + 1 : ℕ) := ⟨(j - 1).toNat, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = (i' : ℤ) := ⟨i.toNat, by omega⟩
    rw [slack_zero_apply]
    have h1 : (((j' + 1 : ℕ) : ℤ) - 1) = (j' : ℤ) := by push_cast; ring
    have h2 : (((j' + 1 : ℕ) : ℤ) + 1) = ((j' + 2 : ℕ) : ℤ) := by push_cast; ring
    have h3 : ((i' : ℤ) + 1) = ((i' + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, h3]
    have hs1 := hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := j') (i := i')
      (by omega) (by omega)
    have hs2 := hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := j' + 1) (i := i' + 1)
      (by omega) (by omega)
    have hlat := ha.lattice i' (by omega) j' (by omega)
    linarith
  · rintro ⟨j, i⟩ hr
    rw [rhombIn_one_iff] at hr
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) := ⟨j.toNat, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = (i' : ℤ) := ⟨i.toNat, by omega⟩
    rw [slack_one_apply]
    have h1 : ((j' : ℤ) + 1) = ((j' + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((i' : ℤ) + 1) = ((i' + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]
    have hs1 := hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := j') (i := i' + 1)
      (by omega) (by omega)
    have hs2 := hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := j') (i := i')
      (by omega) (by omega)
    rw [sum_range_succ] at hs1
    have hnn := ha.nonneg i' j'
    linarith
  · rintro ⟨j, i⟩ hr
    rw [rhombIn_two_iff] at hr
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) := ⟨j.toNat, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = (i' + 1 : ℕ) := ⟨(i - 1).toNat, by omega⟩
    rw [slack_two_apply]
    have h1 : ((j' : ℤ) + 1) = ((j' + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (((i' + 1 : ℕ) : ℤ) - 1) = (i' : ℤ) := by push_cast; ring
    have h3 : (((i' + 1 : ℕ) : ℤ) + 1) = ((i' + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, h3]
    have hs1 := hiveOfArray_vert (n := n) (nu := nu) (a := a) (j := j') (i := i')
      (by omega) (by omega)
    have hs2 := hiveOfArray_vert (n := n) (nu := nu) (a := a) (j := j' + 1) (i := i' + 1)
      (by omega) (by omega)
    have hcol := ha.col i' (by omega) j' (by omega)
    linarith

/-- Every `IsLRArray` maps under `hiveOfArray` to a height function with boundary `(lam, mu, nu)`. -/
theorem hasBoundary_hiveOfArray {n : ℕ} {lam mu nu : ℕ → ℕ} {a : ℕ → ℕ → ℤ}
    (ha : IsLRArray n lam mu nu a) :
    HasBoundary n (fun i => (lam i : ℤ)) (fun i => (mu i : ℤ)) (fun i => (nu i : ℤ))
      (hiveOfArray n nu a) where
  left i hi := by
    simpa using hiveOfArray_apply (n := n) (nu := nu) (a := a) (j := 0) (i := i)
      (Nat.zero_le i) hi
  diag i hi := by
    rw [hiveOfArray_apply le_rfl hi]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_range] at hp
    have hsplit : ∑ q ∈ range i, a p q = ∑ q ∈ range (p + 1), a p q := by
      symm
      refine sum_subset (range_mono (by omega)) fun q hq hqp => ?_
      rw [mem_range] at hq hqp
      exact ha.support p q (Or.inr (by omega))
    rw [hsplit]
    exact ha.row p (by omega)
  bottom j hj := by
    rw [hiveOfArray_apply hj le_rfl, sum_add_distrib, sum_comm]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hq
    exact ha.content q (by omega)
  off_tri v hv := by simp [hiveOfArray, hv]

/-- Inverse map from a hive on `Tri n` to an LR array: off-diagonal entries are `k = 1` rhombus
slacks, and diagonal entries are `h (p + 1, p + 1) - h (p, p + 1)`. -/
def arrayOfHive (n : ℕ) (h : Vtx → ℤ) (p q : ℕ) : ℤ :=
  if p < n then
    if q < p then slack h ((q : ℤ), (p : ℤ)) 1
    else if q = p then h (((p + 1 : ℕ) : ℤ), ((p + 1 : ℕ) : ℤ)) - h ((p : ℤ), ((p + 1 : ℕ) : ℤ))
    else 0
  else 0

/-- Column partial sums of `arrayOfHive` telescope to horizontal height differences. -/
theorem sum_arrayOfHive_col {n : ℕ} (h : Vtx → ℤ) {q i : ℕ} (hqi : q < i) (hin : i ≤ n) :
    ∑ p ∈ range i, arrayOfHive n h p q =
      h (((q + 1 : ℕ) : ℤ), (i : ℤ)) - h ((q : ℤ), (i : ℤ)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [sum_range_succ]
    by_cases hq : q = i
    · subst hq
      have hz : ∑ p ∈ range q, arrayOfHive n h p q = 0 := by
        refine sum_eq_zero fun p hp => ?_
        rw [mem_range] at hp
        simp [arrayOfHive, show ¬ q < p by omega, show q ≠ p by omega]
      rw [hz, zero_add]
      simp [arrayOfHive, show q < n by omega]
    · have hlt : q < i := by omega
      rw [ih hlt (by omega)]
      simp only [arrayOfHive, show i < n by omega, hlt, ite_true, slack_one_apply]
      have h1 : ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]
      ring

/-- Row partial sums of `arrayOfHive` up to `j ≤ i < n` telescope to vertical height differences
minus `nu i`. -/
theorem sum_arrayOfHive_row_le {n : ℕ} {lam mu nu : ℕ → ℤ} {h : Vtx → ℤ}
    (hb : HasBoundary n lam mu nu h) {i j : ℕ} (hji : j ≤ i) (hin : i < n) :
    ∑ q ∈ range j, arrayOfHive n h i q =
      h ((j : ℤ), ((i + 1 : ℕ) : ℤ)) - h ((j : ℤ), (i : ℤ)) - nu i := by
  induction j with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero]
    rw [hb.left (i + 1) (by omega), hb.left i (by omega), sum_range_succ]
    ring
  | succ j ih =>
    rw [sum_range_succ, ih (by omega)]
    simp only [arrayOfHive, hin, show j < i by omega, ite_true, slack_one_apply]
    have h1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]
    ring

/-- Every integer hive with boundary `(lam, mu, nu)` maps under `arrayOfHive` to an `IsLRArray`. -/
theorem isLRArray_arrayOfHive {n : ℕ} {lam mu nu : ℕ → ℕ} {h : Vtx → ℤ}
    (hh : IsIntHive n h)
    (hb : HasBoundary n (fun i => (lam i : ℤ)) (fun i => (mu i : ℤ)) (fun i => (nu i : ℤ)) h) :
    IsLRArray n lam mu nu (arrayOfHive n h) := by
  have hlat : ∀ p < n, ∀ j < p,
      ∑ i ∈ range (p + 1), arrayOfHive n h i (j + 1) ≤ ∑ i ∈ range p, arrayOfHive n h i j := by
    intro p hp j hjp
    rw [sum_arrayOfHive_col h (by omega) (by omega), sum_arrayOfHive_col h hjp (by omega)]
    have hr : RhombIn n (((j + 1 : ℕ) : ℤ), (p : ℤ)) 0 := by
      rw [rhombIn_zero_iff]; omega
    have hs := hh _ 0 hr
    rw [slack_zero_apply] at hs
    have h1 : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
    have h2 : (((j + 1 : ℕ) : ℤ) + 1) = ((j + 2 : ℕ) : ℤ) := by push_cast; ring
    have h3 : ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, h3] at hs
    linarith
  have hdiag_nonneg : ∀ d, ∀ p, p + d = n - 1 → p < n → 0 ≤ arrayOfHive n h p p := by
    intro d
    induction d with
    | zero =>
      intro p hpd hpn
      have hp : p + 1 = n := by omega
      simp only [arrayOfHive, hpn, lt_irrefl, ite_false, ite_true, hp]
      rw [hb.bottom n le_rfl, hb.bottom p (by omega)]
      have : ∑ q ∈ range n, (mu q : ℤ) = (∑ q ∈ range p, (mu q : ℤ)) + (mu p : ℤ) := by
        rw [← hp, sum_range_succ]
      rw [this]
      have : (0 : ℤ) ≤ (mu p : ℤ) := Int.natCast_nonneg _
      linarith
    | succ d ih =>
      intro p hpd hpn
      have hsucc : p + 1 < n := by omega
      have hnext := ih (p + 1) (by omega) hsucc
      have hstep := hlat (p + 1) hsucc p (by omega)
      have hz1 : ∑ i ∈ range (p + 1), arrayOfHive n h i p = arrayOfHive n h p p := by
        rw [sum_range_succ]
        have : ∑ i ∈ range p, arrayOfHive n h i p = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          simp [arrayOfHive, show ¬ p < i by omega, show p ≠ i by omega]
        rw [this, zero_add]
      have hz2 : ∑ i ∈ range (p + 2), arrayOfHive n h i (p + 1) = arrayOfHive n h (p + 1) (p + 1) := by
        rw [sum_range_succ]
        have : ∑ i ∈ range (p + 1), arrayOfHive n h i (p + 1) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          simp [arrayOfHive, show ¬ p + 1 < i by omega, show p + 1 ≠ i by omega]
        rw [this, zero_add]
      rw [hz1, hz2] at hstep
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hlat⟩
  · intro p q
    by_cases hpn : p < n
    · by_cases hqp : q < p
      · simp only [arrayOfHive, hpn, hqp, ite_true]
        exact hh _ 1 (by rw [rhombIn_one_iff]; omega)
      · by_cases hqe : q = p
        · subst hqe
          exact hdiag_nonneg (n - 1 - q) q (by omega) hpn
        · simp [arrayOfHive, hpn, hqp, hqe]
    · simp [arrayOfHive, hpn]
  · intro p q h
    rcases h with hpn | hpq
    · simp [arrayOfHive, show ¬ p < n by omega]
    · simp [arrayOfHive, show ¬ q < p by omega, show q ≠ p by omega]
  · intro p hp
    rw [sum_range_succ, sum_arrayOfHive_row_le hb le_rfl hp]
    simp only [arrayOfHive, hp, lt_irrefl, ite_false, ite_true]
    rw [hb.diag (p + 1) (by omega), hb.diag p (by omega), sum_range_succ]
    ring
  · intro q hq
    rw [sum_arrayOfHive_col h hq le_rfl, hb.bottom (q + 1) (by omega), hb.bottom q (by omega),
      sum_range_succ]
    ring
  · intro p hp j hjp
    rw [sum_arrayOfHive_row_le hb (by omega) hp, sum_arrayOfHive_row_le hb hjp (by omega)]
    have hr : RhombIn n ((j : ℤ), ((p + 1 : ℕ) : ℤ)) 2 := by
      rw [rhombIn_two_iff]; omega
    have hs := hh _ 2 hr
    rw [slack_two_apply] at hs
    have h1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (((p + 1 : ℕ) : ℤ) - 1) = (p : ℤ) := by push_cast; ring
    have h3 : (((p + 1 : ℕ) : ℤ) + 1) = ((p + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2, h3] at hs
    linarith

/-- Left inverse: `arrayOfHive` recovers an `IsLRArray` from its prefix-sum hive. -/
theorem arrayOfHive_hiveOfArray {n : ℕ} {lam mu nu : ℕ → ℕ} {a : ℕ → ℕ → ℤ}
    (ha : IsLRArray n lam mu nu a) :
    arrayOfHive n (hiveOfArray n nu a) = a := by
  funext p q
  by_cases hpn : p < n
  · by_cases hqp : q < p
    · simp only [arrayOfHive, hpn, hqp, ite_true, slack_one_apply]
      have h1 : ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) := by push_cast; ring
      have h2 : ((p : ℤ) + 1) = ((p + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, h2]
      have hs1 := hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := q) (i := p + 1)
        (by omega) (by omega)
      have hs2 := hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := q) (i := p)
        (by omega) (by omega)
      rw [sum_range_succ] at hs1
      linarith
    · by_cases hqe : q = p
      · subst hqe
        simp only [arrayOfHive, hpn, lt_irrefl, ite_false, ite_true]
        rw [hiveOfArray_horiz (n := n) (nu := nu) (a := a) (j := q) (i := q + 1) le_rfl (by omega),
          sum_range_succ]
        have hz : ∑ i ∈ range q, a i q = 0 := by
          refine sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          exact ha.support i q (Or.inr hi)
        rw [hz, zero_add]
      · simp only [arrayOfHive, hpn, hqp, hqe, ite_false]
        exact (ha.support p q (Or.inr (by omega))).symm
  · simp only [arrayOfHive, hpn, ite_false]
    exact (ha.support p q (Or.inl (by omega))).symm

/-- Right inverse: `hiveOfArray` recovers a boundary height function from `arrayOfHive`. -/
theorem hiveOfArray_arrayOfHive {n : ℕ} {lam mu nu : ℕ → ℕ} {h : Vtx → ℤ}
    (hb : HasBoundary n (fun i => (lam i : ℤ)) (fun i => (mu i : ℤ)) (fun i => (nu i : ℤ)) h) :
    hiveOfArray n nu (arrayOfHive n h) = h := by
  funext v
  by_cases hv : v ∈ Tri n
  · rcases v with ⟨j, i⟩
    obtain ⟨hj, hji, hin⟩ := hv
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = (j' : ℤ) := ⟨j.toNat, by omega⟩
    obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = (i' : ℤ) := ⟨i.toNat, by omega⟩
    have hj'i' : j' ≤ i' := by omega
    have hi'n : i' ≤ n := by omega
    rw [hiveOfArray_apply hj'i' hi'n]
    clear hj hji hin
    induction j' with
    | zero =>
      simpa using (hb.left i' hi'n).symm
    | succ j' ih =>
      have hstep : ∑ p ∈ range i', ((nu p : ℤ) + ∑ q ∈ range (j' + 1), arrayOfHive n h p q) =
          (∑ p ∈ range i', ((nu p : ℤ) + ∑ q ∈ range j', arrayOfHive n h p q)) +
            ∑ p ∈ range i', arrayOfHive n h p j' := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [sum_range_succ]
        ring
      rw [hstep, ih (by omega), sum_arrayOfHive_col h (by omega) hi'n]
      ring
  · rw [hiveOfArray, ite_eq_right hv, hb.off_tri v hv]

/-- Explicit bijection between `EnumerativeCombinatorics.IsLRArray` and integer hives on `Tri n`
with boundary `(lam, mu, nu)`. -/
def lrArrayEquivIntHive (n : ℕ) (lam mu nu : ℕ → ℕ) :
    {a // IsLRArray n lam mu nu a} ≃
      {h : Vtx → ℤ // IsIntHive n h ∧
        HasBoundary n (fun i => (lam i : ℤ)) (fun i => (mu i : ℤ)) (fun i => (nu i : ℤ)) h} where
  toFun a := ⟨hiveOfArray n nu a.1, isIntHive_hiveOfArray a.2, hasBoundary_hiveOfArray a.2⟩
  invFun h := ⟨arrayOfHive n h.1, isLRArray_arrayOfHive h.2.1 h.2.2⟩
  left_inv a := Subtype.ext (arrayOfHive_hiveOfArray a.2)
  right_inv h := Subtype.ext (hiveOfArray_arrayOfHive h.2.2)

/-! ### Littlewood–Richardson coefficient as the count of integer hives -/

/-- The set of integer hives for any fixed boundary `(μ, ν, lam)` is finite. -/
theorem finite_intHive (n : ℕ) (μ ν lam : YoungDiagram) : Finite (IntHive n μ ν lam) := by
  have := finite_isLRArray (r := n) (lam := lam.rowLen) (mu := μ.rowLen) (nu := ν.rowLen)
  exact Finite.of_equiv _ (lrArrayEquivIntHive n lam.rowLen μ.rowLen ν.rowLen)

/-- **Hive model for Littlewood–Richardson coefficients.** For any common rank `n` bounding the
lengths of `μ`, `ν`, and `lam`, `lrCoeff μ ν lam` equals the number of integer hives on `Tri n`
with boundary `(μ, ν, lam)`. Unlike `SchurFacts.BZ.lrCoeff_eq_card_patterns`, no size-equality
hypothesis is needed: if `lam.size ≠ μ.size + ν.size`, both sides are zero. -/
theorem lrCoeff_eq_card_intHive {n : ℕ} {μ ν lam : YoungDiagram}
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n) :
    lrCoeff μ ν lam = (Nat.card (IntHive n μ ν lam) : ℚ) := by
  by_cases hs : μ.size + ν.size = lam.size
  · obtain ⟨m, hm'⟩ := exists_youngDiagramOf_eq (n := μ.size) μ rfl
    obtain ⟨k, hk'⟩ := exists_youngDiagramOf_eq (n := ν.size) ν rfl
    obtain ⟨l, hl'⟩ := exists_youngDiagramOf_eq (n := lam.size) lam rfl
    have hlam0 : ∀ p, n ≤ p → partitionPart l p = 0 := fun p hp => by
      rw [← rowLen_youngDiagramOf, hl']
      exact YoungDiagram.rowLen_eq_zero_of_length_le (hl.trans hp)
    have hmu0 : ∀ p, n ≤ p → partitionPart m p = 0 := fun p hp => by
      rw [← rowLen_youngDiagramOf, hm']
      exact YoungDiagram.rowLen_eq_zero_of_length_le (hm.trans hp)
    have hnu0 : ∀ p, n ≤ p → partitionPart k p = 0 := fun p hp => by
      rw [← rowLen_youngDiagramOf, hk']
      exact YoungDiagram.rowLen_eq_zero_of_length_le (hv.trans hp)
    have hrow_l : partitionPart l = lam.rowLen := funext fun p => by
      rw [← rowLen_youngDiagramOf, hl']
    have hrow_m : partitionPart m = μ.rowLen := funext fun p => by
      rw [← rowLen_youngDiagramOf, hm']
    have hrow_k : partitionPart k = ν.rowLen := funext fun p => by
      rw [← rowLen_youngDiagramOf, hk']
    have htab : lrCoeff μ ν lam =
        (Nat.card {T : SkewSemistandardYoungTableau (youngDiagramOf l) (youngDiagramOf k) //
          IsLRTableau m T} : ℚ) := by
      have h1 := lrCoeff_eq_card_isLRTableau (lam := lam) (mu := ν) m
      rw [hm'] at h1
      have hcomm : lrCoeff μ ν lam = EnumerativeCombinatorics.lrCoeff lam ν μ :=
        (EnumerativeCombinatorics.lrCoeff_comm lam μ ν)
      rw [hcomm, h1, hl', hk']
    rw [htab]
    congr 1
    have e1 := lrTableauEquiv (r := n) hlam0 hmu0 hnu0 hs.symm
    have e2 : {a // IsLRArray n (partitionPart l) (partitionPart m) (partitionPart k) a} ≃
        {a // IsLRArray n lam.rowLen μ.rowLen ν.rowLen a} := by
      rw [hrow_l, hrow_m, hrow_k]
    exact Nat.card_congr ((e1.trans e2).trans (lrArrayEquivIntHive n lam.rowLen μ.rowLen ν.rowLen))
  · have hzero : lrCoeff μ ν lam = 0 := by
      by_contra hne
      exact hs (lrCoeff_ne_zero_size hne)
    have hempty : IsEmpty (IntHive n μ ν lam) := by
      refine ⟨fun h => hs ?_⟩
      have hsum := h.2.2.sum_eq
      have h1 : (∑ p ∈ range n, (lam.rowLen p : ℤ)) = (lam.size : ℤ) := by
        exact_mod_cast YoungDiagram.sum_range_rowLen_of_length_le hl
      have h2 : (∑ p ∈ range n, (μ.rowLen p : ℤ)) = (μ.size : ℤ) := by
        exact_mod_cast YoungDiagram.sum_range_rowLen_of_length_le hm
      have h3 : (∑ p ∈ range n, (ν.rowLen p : ℤ)) = (ν.size : ℤ) := by
        exact_mod_cast YoungDiagram.sum_range_rowLen_of_length_le hv
      rw [h1, h2, h3] at hsum
      omega
    rw [hzero, Nat.card_of_isEmpty, Nat.cast_zero]

/-- Positivity of `lrCoeff μ ν lam` is equivalent to the existence of an integer hive on `Tri n`. -/
theorem lrCoeff_pos_iff_nonempty_intHive {n : ℕ} {μ ν lam : YoungDiagram}
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n) :
    0 < lrCoeff μ ν lam ↔ Nonempty (IntHive n μ ν lam) := by
  have := finite_intHive n μ ν lam
  rw [lrCoeff_eq_card_intHive hm hv hl, Nat.cast_pos, Nat.card_pos_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, inferInstance⟩⟩

/-- Multiplicity one is equivalent to a unique integer hive on `Tri n`. -/
theorem lrCoeff_eq_one_iff_unique_intHive {n : ℕ} {μ ν lam : YoungDiagram}
    (hm : μ.length ≤ n) (hv : ν.length ≤ n) (hl : lam.length ≤ n) :
    lrCoeff μ ν lam = 1 ↔ ∃ h : IntHive n μ ν lam, ∀ g, g = h := by
  rw [lrCoeff_eq_card_intHive hm hv hl, ← Nat.card_eq_one_iff_exists]
  norm_cast

/-! ### Addition, casting, and rational dilation of hives -/

/-- Pointwise addition of integer hives adds their boundary row lengths componentwise. -/
def intHive_add {n : ℕ} {μ ν lam μ₁ ν₁ lam₁ μ₂ ν₂ lam₂ : YoungDiagram}
    (hm : ∀ i, μ.rowLen i = μ₁.rowLen i + μ₂.rowLen i)
    (hv : ∀ i, ν.rowLen i = ν₁.rowLen i + ν₂.rowLen i)
    (hl : ∀ i, lam.rowLen i = lam₁.rowLen i + lam₂.rowLen i)
    (g : IntHive n μ₁ ν₁ lam₁) (h : IntHive n μ₂ ν₂ lam₂) :
    IntHive n μ ν lam := by
  refine ⟨g.1 + h.1, isHiveOver_add g.2.1 h.2.1, ?_⟩
  have hb := g.2.2.add h.2.2
  have eq_l : (fun i => (lam.rowLen i : ℤ)) =
      (fun i => (lam₁.rowLen i : ℤ)) + (fun i => (lam₂.rowLen i : ℤ)) :=
    funext fun i => by simp [hl i]
  have eq_m : (fun i => (μ.rowLen i : ℤ)) =
      (fun i => (μ₁.rowLen i : ℤ)) + (fun i => (μ₂.rowLen i : ℤ)) :=
    funext fun i => by simp [hm i]
  have eq_v : (fun i => (ν.rowLen i : ℤ)) =
      (fun i => (ν₁.rowLen i : ℤ)) + (fun i => (ν₂.rowLen i : ℤ)) :=
    funext fun i => by simp [hv i]
  rwa [eq_l, eq_m, eq_v]

/-- Scaling an integer hive by `p : ℕ` yields an integer hive for any diagrams whose row lengths
are `p` times the original row lengths. -/
def intHive_nsmul {n p : ℕ} {μ ν lam μ' ν' lam' : YoungDiagram}
    (hm : ∀ i, μ'.rowLen i = p * μ.rowLen i)
    (hv : ∀ i, ν'.rowLen i = p * ν.rowLen i)
    (hl : ∀ i, lam'.rowLen i = p * lam.rowLen i)
    (h : IntHive n μ ν lam) :
    IntHive n μ' ν' lam' := by
  refine ⟨p • h.1, isHiveOver_nsmul h.2.1 p, ?_⟩
  have hb := h.2.2.nsmul p
  have eq_l : (fun i => (lam'.rowLen i : ℤ)) = p • (fun i => (lam.rowLen i : ℤ)) :=
    funext fun i => by simp [hl i]
  have eq_m : (fun i => (μ'.rowLen i : ℤ)) = p • (fun i => (μ.rowLen i : ℤ)) :=
    funext fun i => by simp [hm i]
  have eq_v : (fun i => (ν'.rowLen i : ℤ)) = p • (fun i => (ν.rowLen i : ℤ)) :=
    funext fun i => by simp [hv i]
  rwa [eq_l, eq_m, eq_v]

/-- Natural cast of an integer hive to a rational hive. -/
def ratHiveOfIntHive {n : ℕ} {μ ν lam : YoungDiagram} (h : IntHive n μ ν lam) :
    RatHive n μ ν lam :=
  ⟨fun v => (h.1 v : ℚ), isHive_intCast_iff.2 h.2.1, by
    simpa only [Int.cast_natCast] using h.2.2.intCast⟩

/-- The cast `ratHiveOfIntHive` is injective. -/
theorem ratHiveOfIntHive_injective {n : ℕ} {μ ν lam : YoungDiagram} :
    Function.Injective (ratHiveOfIntHive (n := n) (μ := μ) (ν := ν) (lam := lam)) := by
  intro g h e
  apply Subtype.ext
  funext v
  exact Int.cast_injective (congrFun (congrArg Subtype.val e) v)

/-- **Dilation of rational hive polytopes**: for any `p ≠ 0` and stretched diagrams
`(μ', ν', lam')` with row lengths multiplied by `p`,
`(p : ℚ) • ratHiveSet n μ ν lam = ratHiveSet n μ' ν' lam'`.
Mirrors `SkewGT.natCast_smul_lrPolytope` in
`AFPublic/Shared/SymmetricFunctions/LittlewoodRichardson/Polytope.lean` (commit `800f2b8c`). -/
theorem natCast_smul_ratHiveSet {n p : ℕ} (hp : p ≠ 0) {μ ν lam μ' ν' lam' : YoungDiagram}
    (hm : ∀ i, μ'.rowLen i = p * μ.rowLen i)
    (hv : ∀ i, ν'.rowLen i = p * ν.rowLen i)
    (hl : ∀ i, lam'.rowLen i = p * lam.rowLen i) :
    (p : ℚ) • ratHiveSet n μ ν lam = ratHiveSet n μ' ν' lam' := by
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have eq_l : (fun i => (lam'.rowLen i : ℚ)) = (p : ℚ) • (fun i => (lam.rowLen i : ℚ)) :=
    funext fun i => by simp [hl i]
  have eq_m : (fun i => (μ'.rowLen i : ℚ)) = (p : ℚ) • (fun i => (μ.rowLen i : ℚ)) :=
    funext fun i => by simp [hm i]
  have eq_v : (fun i => (ν'.rowLen i : ℚ)) = (p : ℚ) • (fun i => (ν.rowLen i : ℚ)) :=
    funext fun i => by simp [hv i]
  ext f
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨g, ⟨hg_hive, hg_bd⟩, rfl⟩
    refine ⟨isHive_smul hg_hive (Nat.cast_nonneg p), ?_⟩
    rw [eq_l, eq_m, eq_v]
    exact hg_bd.smul (p : ℚ)
  · rintro ⟨hf_hive, hf_bd⟩
    refine ⟨(p : ℚ)⁻¹ • f, ⟨isHive_smul hf_hive (inv_nonneg.2 (Nat.cast_nonneg p)), ?_⟩, ?_⟩
    · have hbd' := hf_bd.smul (p : ℚ)⁻¹
      rw [eq_l, eq_m, eq_v, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hpq,
        one_smul, one_smul, one_smul] at hbd'
      exact hbd'
    · rw [smul_smul, mul_inv_cancel₀ hpq, one_smul]

/-- Positivity of a positive stretch `(μ', ν', lam')` implies the existence of a rational hive for
the unstretched triple `(μ, ν, lam)` (the rational half of Knutson–Tao saturation). -/
theorem nonempty_ratHive_of_stretch_pos {n p : ℕ} (hp : 0 < p)
    {μ ν lam μ' ν' lam' : YoungDiagram}
    (hm_len : μ.length ≤ n) (hv_len : ν.length ≤ n) (hl_len : lam.length ≤ n)
    (hm : ∀ i, μ'.rowLen i = p * μ.rowLen i)
    (hv : ∀ i, ν'.rowLen i = p * ν.rowLen i)
    (hl : ∀ i, lam'.rowLen i = p * lam.rowLen i)
    (hpos : 0 < lrCoeff μ' ν' lam') :
    Nonempty (RatHive n μ ν lam) := by
  have len_le {D D' : YoungDiagram} (hD : D.length ≤ n) (hr : ∀ i, D'.rowLen i = p * D.rowLen i) :
      D'.length ≤ n := by
    by_contra hlt
    have hgt : n < D'.length := Nat.lt_of_not_ge hlt
    have hnz : 0 < D'.rowLen n := by
      rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      exact hgt
    rw [hr n, YoungDiagram.rowLen_eq_zero_of_length_le hD, mul_zero] at hnz
    omega
  obtain ⟨h'⟩ := (lrCoeff_pos_iff_nonempty_intHive (len_le hm_len hm) (len_le hv_len hv)
    (len_le hl_len hl)).1 hpos
  have hf' : (ratHiveOfIntHive h').1 ∈ (p : ℚ) • ratHiveSet n μ ν lam := by
    rw [natCast_smul_ratHiveSet hp.ne' hm hv hl]
    exact (ratHiveOfIntHive h').2
  obtain ⟨g, hg, _⟩ := Set.mem_smul_set.1 hf'
  exact ⟨⟨g, hg⟩⟩

end Hive
