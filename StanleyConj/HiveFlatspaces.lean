import StanleyConj.TriGridDefs
import StanleyConj.HiveLR
import Mathlib.Tactic

/-!
# Flatspaces of Knutson–Tao hives

This module formalizes the flatspace geometry of rational Knutson–Tao hives on `TriGrid.Tri n`,
following Anders Buch's exposition of Knutson–Tao saturation:

* A. S. Buch, *The saturation conjecture (after A. Knutson and T. Tao)*, Enseign. Math. 46 (2000),
  43–60, `arXiv:math/9810180` (§2, Properties 1–5 and Proposition 1).

## Main declarations

* `Hive.quadHive`: the strictly convex quadratic hive `v ↦ -(v.1² - v.1·v.2 + v.2²)` on `Tri n`,
  with unit slack `1` on every rhombus and strictly decreasing boundary increments.
* `Hive.IsRegularBdry`: strict concavity along each of the three boundary sides of `Tri n`.
* `Hive.IsIncreasable`: a nonempty interior vertex set `U ⊆ Inner n` whose indicator has
  nonnegative slack on every flat rhombus of `h`.
* `Hive.SmallFlatspaces`: every unit triangle of `Tri n` belongs to at most one flat rhombus.
* `Hive.hive_le_affine_up`, `Hive.hive_le_affine_down`: global concavity of hives relative to any
  unit triangle's affine plane.

Buch's Proposition 1, that a rational hive with regular boundary and no increasable subset has
`SmallFlatspaces`, is `Hive.smallFlatspaces_of_no_increasable` in `StanleyConj/HiveBuchProp1.lean`.
-/

noncomputable section

open scoped Classical
open Finset TriGrid

namespace Hive

/-! ### Strictly convex quadratic hive -/

/-- The quadratic function `q(j, i) = -(j² - j·i + i²)` on `Vtx`, which has constant rhombus
slack `1` in every `ZMod 6` direction and strictly decreasing boundary increments. -/
def quadFn (v : Vtx) : ℚ := -((v.1 : ℚ) ^ 2 - (v.1 : ℚ) * (v.2 : ℚ) + (v.2 : ℚ) ^ 2)

/-- The quadratic hive on `Tri n`, extended by `0` outside `Tri n`. -/
def quadHive (n : ℕ) (v : Vtx) : ℚ := if v ∈ Tri n then quadFn v else 0

private theorem zmod6_eq_cases (k : ZMod 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- Constant unit slack of `quadFn` on every unit rhombus. -/
theorem slack_quadFn (p : Vtx) (k : ZMod 6) : slack quadFn p k = 1 := by
  have h0 : ∀ q : Vtx, slack quadFn q 0 = 1 := fun ⟨j, i⟩ => by
    rw [slack_zero_apply]; dsimp [quadFn]; push_cast; ring
  have h1 : ∀ q : Vtx, slack quadFn q 1 = 1 := fun ⟨j, i⟩ => by
    rw [slack_one_apply]; dsimp [quadFn]; push_cast; ring
  have h2 : ∀ q : Vtx, slack quadFn q 2 = 1 := fun ⟨j, i⟩ => by
    rw [slack_two_apply]; dsimp [quadFn]; push_cast; ring
  rcases zmod6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 p
  · exact h1 p
  · exact h2 p
  · rw [← slack_swap quadFn p 3]; exact h0 (p + u 3)
  · rw [← slack_swap quadFn p 4]; exact h1 (p + u 4)
  · rw [← slack_swap quadFn p 5]; exact h2 (p + u 5)

/-- Constant unit slack of `quadHive n` on every rhombus inside `Tri n`. -/
theorem slack_quadHive {n : ℕ} {p : Vtx} {k : ZMod 6} (hR : RhombIn n p k) :
    slack (quadHive n) p k = 1 := by
  rcases hR with ⟨h0, h1, h2, h3⟩
  have heq : slack (quadHive n) p k = slack quadFn p k := by
    simp [slack, quadHive, h0, h1, h2, h3]
  rw [heq, slack_quadFn]

/-- `quadHive n` is a rational hive on `Tri n`. -/
theorem isHive_quadHive (n : ℕ) : IsHive n (quadHive n) :=
  fun _ _ hR => by rw [slack_quadHive hR]; norm_num

/-- Left boundary increments of `quadHive n`. -/
def quadNu (p : ℕ) : ℚ := -2 * (p : ℚ) - 1

/-- Diagonal boundary increments of `quadHive n`. -/
def quadLam (p : ℕ) : ℚ := -2 * (p : ℚ) - 1

/-- Bottom boundary increments of `quadHive n`. -/
def quadMu (n : ℕ) (q : ℕ) : ℚ := (n : ℚ) - 2 * (q : ℚ) - 1

/-- `quadHive n` satisfies `HasBoundary` with `(quadLam, quadMu n, quadNu)`. -/
theorem hasBoundary_quadHive (n : ℕ) :
    HasBoundary n quadLam (quadMu n) quadNu (quadHive n) where
  left i hi := by
    have hmem : (0, (i : ℤ)) ∈ Tri n := ⟨le_rfl, Int.natCast_nonneg i, Int.ofNat_le.mpr hi⟩
    simp only [quadHive, hmem, ite_true, quadFn]
    clear hmem hi
    induction i with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast [quadNu]
      ring
  diag i hi := by
    have hmem : ((i : ℤ), (i : ℤ)) ∈ Tri n :=
      ⟨Int.natCast_nonneg i, le_rfl, Int.ofNat_le.mpr hi⟩
    simp only [quadHive, hmem, ite_true, quadFn]
    clear hmem hi
    induction i with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast [quadLam]
      ring
  bottom j hj := by
    have hmem : ((j : ℤ), (n : ℤ)) ∈ Tri n :=
      ⟨Int.natCast_nonneg j, Int.ofNat_le.mpr hj, le_rfl⟩
    simp only [quadHive, hmem, ite_true, quadFn]
    have hnu : ∑ p ∈ range n, quadNu p = -((n : ℚ) ^ 2) := by
      clear hj hmem
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast [quadNu]
        ring
    rw [hnu]
    clear hmem hj hnu
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      push_cast [quadMu]
      ring
  off_tri v hv := by simp [quadHive, hv]

/-! ### Regular boundaries, increasable subsets, and small flatspaces -/

/-- A height function `h : Vtx → ℚ` has a regular boundary on `Tri n` if its increments along each
of the three boundary edges are strictly decreasing (Buch `arXiv:math/9810180`, §2, p. 5). -/
def IsRegularBdry (n : ℕ) (h : Vtx → ℚ) : Prop :=
  (∀ i : ℤ, 0 < i → i < n → h (0, i + 1) - h (0, i) < h (0, i) - h (0, i - 1)) ∧
  (∀ j : ℤ, 0 < j → j < n → h (j + 1, n) - h (j, n) < h (j, n) - h (j - 1, n)) ∧
  (∀ i : ℤ, 0 < i → i < n →
    h (i + 1, i + 1) - h (i, i) < h (i, i) - h (i - 1, i - 1))

/-- Adding any positive multiple of `quadHive n` to any rational hive yields a hive with a
regular boundary. -/
theorem isRegularBdry_add_smul_quadHive {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {t : ℚ} (ht : 0 < t) :
    IsRegularBdry n (fun v => h v + t * quadHive n v) := by
  have hq : ∀ v ∈ Tri n, quadHive n v = quadFn v :=
    fun v hv => by simp [quadHive, hv]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi0 hin
    have hs1 := hh _ _ (rhombIn_one_iff.mpr ⟨le_rfl, hi0, hin⟩)
    have hs2 := hh _ _ (rhombIn_two_iff.mpr ⟨le_rfl, hi0, hin⟩)
    rw [slack_one_apply] at hs1; rw [slack_two_apply] at hs2
    have hm0 : (0, i - 1) ∈ Tri n := ⟨le_rfl, by omega, by omega⟩
    have hm1 : (0, i) ∈ Tri n := ⟨le_rfl, by omega, by omega⟩
    have hm2 : (0, i + 1) ∈ Tri n := ⟨le_rfl, by omega, by omega⟩
    dsimp only
    rw [hq _ hm0, hq _ hm1, hq _ hm2]
    dsimp [quadFn]; push_cast; nlinarith
  · intro j hj0 hjn
    have hs0 := hh (j, (n : ℤ) - 1) 0 (rhombIn_zero_iff.mpr ⟨hj0, by omega, by omega⟩)
    have hs1 := hh (j - 1, (n : ℤ) - 1) 1 (rhombIn_one_iff.mpr ⟨by omega, by omega, by omega⟩)
    rw [slack_zero_apply] at hs0; rw [slack_one_apply] at hs1
    have hsub1 : (n : ℤ) - 1 + 1 = n := by omega
    have hsub2 : j - 1 + 1 = j := by omega
    rw [hsub1] at hs0 hs1; rw [hsub2] at hs1
    have hm0 : (j - 1, (n : ℤ)) ∈ Tri n := ⟨by omega, by omega, le_rfl⟩
    have hm1 : (j, (n : ℤ)) ∈ Tri n := ⟨by omega, by omega, le_rfl⟩
    have hm2 : (j + 1, (n : ℤ)) ∈ Tri n := ⟨by omega, by omega, le_rfl⟩
    dsimp only
    rw [hq _ hm0, hq _ hm1, hq _ hm2]
    dsimp [quadFn]; push_cast; nlinarith
  · intro i hi0 hin
    have hs0 := hh (i, i) 0 (rhombIn_zero_iff.mpr ⟨hi0, le_rfl, hin⟩)
    have hs2 := hh (i - 1, i) 2 (rhombIn_two_iff.mpr ⟨by omega, by omega, hin⟩)
    rw [slack_zero_apply] at hs0; rw [slack_two_apply] at hs2
    have hsub : i - 1 + 1 = i := by omega
    rw [hsub] at hs2
    have hm0 : (i - 1, i - 1) ∈ Tri n := ⟨by omega, le_rfl, by omega⟩
    have hm1 : (i, i) ∈ Tri n := ⟨by omega, le_rfl, by omega⟩
    have hm2 : (i + 1, i + 1) ∈ Tri n := ⟨by omega, le_rfl, by omega⟩
    dsimp only
    rw [hq _ hm0, hq _ hm1, hq _ hm2]
    dsimp [quadFn]; push_cast; nlinarith

/-- Indicator function `1_U : Vtx → ℚ` of a vertex set `U`. -/
def indFn (U : Set Vtx) (v : Vtx) : ℚ := if v ∈ U then 1 else 0

/-- A subset `U ⊆ Inner n` is increasable for a hive `h` if `U` is nonempty and every flat
rhombus of `h` has nonnegative slack on the indicator `indFn U` (Buch `arXiv:math/9810180`, §2). -/
def IsIncreasable (n : ℕ) (h : Vtx → ℚ) (U : Set Vtx) : Prop :=
  U.Nonempty ∧ U ⊆ Inner n ∧ ∀ p k, Flat n h p k → 0 ≤ slack (indFn U) p k

/-- An increasable subset yields a strictly larger hive in the same boundary fiber. -/
theorem exists_larger_of_increasable {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {U : Set Vtx} (hU : IsIncreasable n h U) :
    ∃ ε : ℚ, 0 < ε ∧ IsHive n (fun v => h v + ε * indFn U v) ∧
      (∀ v, v ∉ Inner n → h v + ε * indFn U v = h v) ∧
      ∑ v ∈ triFinset n, h v < ∑ v ∈ triFinset n, (h v + ε * indFn U v) := by
  rcases hU with ⟨⟨v₀, hv₀⟩, hsub, hflat⟩
  let allR := (triFinset n ×ˢ (Finset.univ : Finset (ZMod 6))).filter fun pk =>
    RhombIn n pk.1 pk.2 ∧ 0 < slack h pk.1 pk.2
  have hε_exists : ∃ ε : ℚ, 0 < ε ∧
      ∀ p k, RhombIn n p k → 0 < slack h p k → 0 ≤ slack h p k + ε * slack (indFn U) p k := by
    by_cases hne : allR.Nonempty
    · let val (pk : Vtx × ZMod 6) : ℚ := slack h pk.1 pk.2 / 4
      let ε := (allR.image val).min' (hne.image val)
      have hε_pos : 0 < ε := by
        refine (Finset.lt_min'_iff _ _).mpr fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨pk, hpk, rfl⟩
        have hpos : 0 < slack h pk.1 pk.2 := ((Finset.mem_filter.mp hpk).2).2
        dsimp [val]; linarith
      refine ⟨ε, hε_pos, fun p k hR hpos => ?_⟩
      have hmem : (p, k) ∈ allR := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_triFinset.mpr hR.1, Finset.mem_univ k⟩, hR, hpos⟩
      have hε_le : ε ≤ slack h p k / 4 :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem val hmem)
      have hind_ge : (-2 : ℚ) ≤ slack (indFn U) p k := by
        have hb : ∀ v, (0 : ℚ) ≤ indFn U v ∧ indFn U v ≤ 1 := fun v => by
          dsimp [indFn]; split_ifs <;> norm_num
        have h0 := (hb p).1; have h1 := (hb (p + u k)).1
        have h2 := (hb (p + u (k + 1))).2; have h3 := (hb (p + u (k - 1))).2
        dsimp [slack]; linarith
      nlinarith
    · refine ⟨1, by norm_num, fun p k hR hpos => False.elim (hne ⟨(p, k), ?_⟩)⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨mem_triFinset.mpr hR.1, Finset.mem_univ k⟩, hR, hpos⟩
  rcases hε_exists with ⟨ε, hε_pos, hε_ok⟩
  refine ⟨ε, hε_pos, ?_, ?_, ?_⟩
  · intro p k hR
    have hslack : slack (fun v => h v + ε * indFn U v) p k =
        slack h p k + ε * slack (indFn U) p k := by
      dsimp [slack]; ring
    rw [hslack]
    rcases eq_or_lt_of_le (hh p k hR) with heq | hpos
    · have hf : Flat n h p k := ⟨hR, heq.symm⟩
      have := hflat p k hf
      nlinarith
    · exact hε_ok p k hR hpos
  · intro v hv
    have hvU : v ∉ U := fun hmem => hv (hsub hmem)
    simp [indFn, hvU]
  · refine Finset.sum_lt_sum (fun v _ => ?_) ⟨v₀, ?_, ?_⟩
    · have : 0 ≤ indFn U v := by dsimp [indFn]; split_ifs <;> norm_num
      nlinarith
    · have hin := hsub hv₀
      exact mem_triFinset.mpr ⟨hin.1.le, hin.2.1.le, hin.2.2.le⟩
    · simp [indFn, hv₀, hε_pos]

/-- Every unit triangle of `Tri n` belongs to at most one flat rhombus of `h` (equivalently, every
flatspace of `h` is either a unit triangle or a unit rhombus). -/
def SmallFlatspaces (n : ℕ) (h : Vtx → ℚ) : Prop :=
  (∀ j i : ℤ, 0 ≤ j → j ≤ i → i < n →
    (if Flat n h (j, i) 0 then (1 : ℕ) else 0) +
    (if Flat n h (j, i) 1 then 1 else 0) +
    (if Flat n h (j, i + 1) 2 then 1 else 0) ≤ 1) ∧
  (∀ j i : ℤ, 0 ≤ j → j < i → i < n →
    (if Flat n h (j + 1, i) 0 then (1 : ℕ) else 0) +
    (if Flat n h (j, i) 1 then 1 else 0) +
    (if Flat n h (j, i) 2 then 1 else 0) ≤ 1)

/-! ### Concavity of hives: 1D concavity and parallelogram inequalities -/

/-- Any affine function `v ↦ c + a·v.1 + b·v.2` has zero rhombus slack everywhere. -/
theorem slack_affine (c a b : ℚ) (p : Vtx) (k : ZMod 6) :
    slack (fun v : Vtx => c + a * (v.1 : ℚ) + b * (v.2 : ℚ)) p k = 0 := by
  let g (v : Vtx) : ℚ := c + a * (v.1 : ℚ) + b * (v.2 : ℚ)
  have h0 : ∀ q : Vtx, slack g q 0 = 0 := fun ⟨j, i⟩ => by
    rw [slack_zero_apply]; dsimp [g]; push_cast; ring
  have h1 : ∀ q : Vtx, slack g q 1 = 0 := fun ⟨j, i⟩ => by
    rw [slack_one_apply]; dsimp [g]; push_cast; ring
  have h2 : ∀ q : Vtx, slack g q 2 = 0 := fun ⟨j, i⟩ => by
    rw [slack_two_apply]; dsimp [g]; push_cast; ring
  change slack g p k = 0
  rcases zmod6_eq_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 p
  · exact h1 p
  · exact h2 p
  · rw [← slack_swap g p 3]; exact h0 (p + u 3)
  · rw [← slack_swap g p 4]; exact h1 (p + u 4)
  · rw [← slack_swap g p 5]; exact h2 (p + u 5)

/-- 1D concavity of a hive `h` along `u 0 = (0, 1)`. -/
theorem hive_concave_u0 {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    (j i : ℤ) (hj0 : 0 ≤ j) (hji : j < i) (hin : i < n) :
    h (j, i + 1) - h (j, i) ≤ h (j, i) - h (j, i - 1) := by
  have hs1 := hh (j, i) 1 (rhombIn_one_iff.mpr ⟨hj0, hji, hin⟩)
  have hs2 := hh (j, i) 2 (rhombIn_two_iff.mpr ⟨hj0, hji, hin⟩)
  rw [slack_one_apply] at hs1; rw [slack_two_apply] at hs2
  linarith

/-- 1D concavity of a hive `h` along `u 2 = (1, 0)`. -/
theorem hive_concave_u2 {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    (j i : ℤ) (hj0 : 0 < j) (hji : j < i) (hin : i ≤ n) :
    h (j + 1, i) - h (j, i) ≤ h (j, i) - h (j - 1, i) := by
  have hs0 := hh (j, i - 1) 0 (rhombIn_zero_iff.mpr ⟨hj0, by omega, by omega⟩)
  have hs1 := hh (j - 1, i - 1) 1 (rhombIn_one_iff.mpr ⟨by omega, by omega, by omega⟩)
  rw [slack_zero_apply] at hs0; rw [slack_one_apply] at hs1
  have hsub : i - 1 + 1 = i := by omega
  have hsub2 : j - 1 + 1 = j := by omega
  rw [hsub] at hs0 hs1; rw [hsub2] at hs1
  linarith

/-- 1D concavity of a hive `h` along `u 1 = (1, 1)`. -/
theorem hive_concave_u1 {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    (j i : ℤ) (hj0 : 0 < j) (hji : j ≤ i) (hin : i < n) :
    h (j + 1, i + 1) - h (j, i) ≤ h (j, i) - h (j - 1, i - 1) := by
  have hs0 := hh (j, i) 0 (rhombIn_zero_iff.mpr ⟨hj0, hji, hin⟩)
  have hs2 := hh (j - 1, i) 2 (rhombIn_two_iff.mpr ⟨by omega, by omega, hin⟩)
  rw [slack_zero_apply] at hs0; rw [slack_two_apply] at hs2
  have hsub : j - 1 + 1 = j := by omega
  rw [hsub] at hs2
  linarith

/-- Parallelogram inequality in directions `u 2 = (1, 0)` and `u 1 = (1, 1)`:
for any hive `h` and `a, b : ℕ` with the `a × b` parallelogram from `p` inside `Tri n`,
`h p + h (p.1 + a + b, p.2 + b) ≤ h (p.1 + a, p.2) + h (p.1 + b, p.2 + b)`. -/
theorem hive_parallelogram_u2_u1 {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {p : Vtx} {a b : ℕ}
    (h00 : p ∈ Tri n)
    (h10 : (p.1 + a, p.2) ∈ Tri n)
    (h01 : (p.1 + b, p.2 + b) ∈ Tri n)
    (h11 : (p.1 + a + b, p.2 + b) ∈ Tri n) :
    h p + h (p.1 + a + b, p.2 + b) ≤ h (p.1 + a, p.2) + h (p.1 + b, p.2 + b) := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    have h1 : ∀ t : ℕ, t ≤ b →
        h (p.1 + 1, p.2) + h (p.1 + t, p.2 + t) ≥
        h p + h (p.1 + 1 + t, p.2 + t) := by
      intro t
      induction t with
      | zero => intro _; simp [add_comm]
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        have hR : RhombIn n (p.1 + 1 + m, p.2 + m) 0 := rhombIn_zero_iff.mpr
          ⟨by have := h00.1; omega,
           by have := h11.2.1; have := h10.2.1; omega,
           by have := h11.2.2; omega⟩
        have hs := hh _ _ hR
        rw [slack_zero_apply] at hs
        have he1 : p.1 + 1 + (m : ℤ) + 1 = p.1 + 1 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have he2 : p.1 + 1 + (m : ℤ) - 1 = p.1 + m := by omega
        have he3 : p.2 + (m : ℤ) + 1 = p.2 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [he1, he2, he3] at hs
        have he4 : p.1 + ((m + 1 : ℕ) : ℤ) = p.1 + 1 + m := by push_cast; ring
        rw [he4]
        linarith
    have hstrip := h1 b le_rfl
    have hrest := ih (p := (p.1 + 1, p.2))
      ⟨by have := h00.1; omega, by have := h10.2.1; omega, h00.2.2⟩
      ⟨by have := h10.1; omega, by have := h10.2.1; omega, h10.2.2⟩
      ⟨by have := h01.1; omega, by have := h11.2.1; omega, h01.2.2⟩
      ⟨by have := h11.1; omega, by have := h11.2.1; omega, h11.2.2⟩
    have ha1 : p.1 + ((a + 1 : ℕ) : ℤ) = p.1 + 1 + a := by push_cast; ring
    have ha2 : p.1 + 1 + (a : ℤ) + (b : ℤ) = p.1 + ((a + 1 : ℕ) : ℤ) + b := by push_cast; ring
    rw [ha1] at *; rw [ha2] at hrest
    linarith

/-- Parallelogram inequality in directions `u 0 = (0, 1)` and `u 1 = (1, 1)`. -/
theorem hive_parallelogram_u0_u1 {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {p : Vtx} {a b : ℕ}
    (h00 : p ∈ Tri n)
    (h10 : (p.1, p.2 + a) ∈ Tri n)
    (h01 : (p.1 + b, p.2 + b) ∈ Tri n)
    (h11 : (p.1 + b, p.2 + a + b) ∈ Tri n) :
    h p + h (p.1 + b, p.2 + a + b) ≤ h (p.1, p.2 + a) + h (p.1 + b, p.2 + b) := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    have h1 : ∀ t : ℕ, t ≤ b →
        h (p.1, p.2 + 1) + h (p.1 + t, p.2 + t) ≥
        h p + h (p.1 + t, p.2 + 1 + t) := by
      intro t
      induction t with
      | zero => intro _; simp [add_comm]
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        have hR : RhombIn n (p.1 + m, p.2 + 1 + m) 2 := rhombIn_two_iff.mpr
          ⟨by have := h00.1; omega,
           by have := h00.2.1; omega,
           by have := h11.2.2; omega⟩
        have hs := hh _ _ hR
        rw [slack_two_apply] at hs
        have he1 : p.1 + (m : ℤ) + 1 = p.1 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have he2 : p.2 + 1 + (m : ℤ) - 1 = p.2 + m := by omega
        have he3 : p.2 + 1 + (m : ℤ) + 1 = p.2 + 1 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        have he4 : p.2 + ((m + 1 : ℕ) : ℤ) = p.2 + 1 + m := by push_cast; ring
        rw [he1, he2, he3] at hs
        rw [he4]
        linarith
    have hstrip := h1 b le_rfl
    have hrest := ih (p := (p.1, p.2 + 1))
      ⟨h00.1, by have := h00.2.1; omega, by have := h10.2.2; omega⟩
      ⟨h10.1, by have := h10.2.1; omega, by have := h10.2.2; omega⟩
      ⟨h01.1, by have := h01.2.1; omega, by have := h11.2.2; omega⟩
      ⟨h11.1, by have := h11.2.1; omega, by have := h11.2.2; omega⟩
    have ha1 : p.2 + ((a + 1 : ℕ) : ℤ) = p.2 + 1 + a := by push_cast; ring
    have ha2 : p.2 + 1 + (a : ℤ) + (b : ℤ) = p.2 + ((a + 1 : ℕ) : ℤ) + b := by push_cast; ring
    rw [ha1] at *; rw [ha2] at hrest
    linarith

/-- Parallelogram inequality in directions `u 2 = (1, 0)` and `u 0 = (0, 1)` (axis-aligned
rectangle): `h (p.1 + a, p.2) + h (p.1, p.2 + b) ≤ h p + h (p.1 + a, p.2 + b)`. -/
theorem hive_parallelogram_u2_u0 {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {p : Vtx} {a b : ℕ}
    (h00 : p ∈ Tri n)
    (h10 : (p.1 + a, p.2) ∈ Tri n)
    (h01 : (p.1, p.2 + b) ∈ Tri n)
    (h11 : (p.1 + a, p.2 + b) ∈ Tri n) :
    h (p.1 + a, p.2) + h (p.1, p.2 + b) ≤ h p + h (p.1 + a, p.2 + b) := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    have h1 : ∀ t : ℕ, t ≤ b →
        h p + h (p.1 + 1, p.2 + t) ≥
        h (p.1 + 1, p.2) + h (p.1, p.2 + t) := by
      intro t
      induction t with
      | zero => intro _; simp [add_comm]
      | succ m ihm =>
        intro hm
        have hprev := ihm (by omega)
        have hR : RhombIn n (p.1, p.2 + m) 1 := rhombIn_one_iff.mpr
          ⟨h00.1, by have := h10.2.1; omega, by have := h01.2.2; omega⟩
        have hs := hh _ _ hR
        rw [slack_one_apply] at hs
        have he1 : p.2 + (m : ℤ) + 1 = p.2 + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [he1] at hs
        linarith
    have hstrip := h1 b le_rfl
    have hrest := ih (p := (p.1 + 1, p.2))
      ⟨by have := h00.1; omega, by have := h10.2.1; omega, h00.2.2⟩
      ⟨by have := h10.1; omega, by have := h10.2.1; omega, h10.2.2⟩
      ⟨by have := h01.1; omega, by have := h11.2.1; omega, h01.2.2⟩
      ⟨by have := h11.1; omega, by have := h11.2.1; omega, h11.2.2⟩
    have ha1 : p.1 + ((a + 1 : ℕ) : ℤ) = p.1 + 1 + a := by push_cast; ring
    rw [ha1] at *
    linarith

/-! ### Global concavity relative to unit triangles -/

/-- Helper: 1D rays along `u 0`, `u 1`, `u 2` from a zero edge have `f ≤ 0`. -/
private theorem ray_le_zero_u0_pos {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (x y : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) (_hyn : y < n)
    (h0 : f (x, y) = 0) (h1 : f (x, y + 1) = 0) :
    ∀ t : ℕ, y + (t : ℤ) ≤ n → f (x, y + t) ≤ 0 := by
  have hstep : ∀ t : ℕ, y + (t : ℤ) < n → f (x, y + t + 1) ≤ f (x, y + t) := by
    intro t; induction t with
    | zero => intro _; simp [h0, h1]
    | succ m ih =>
      intro hlt
      have hprev := ih (by omega)
      have hconc := hive_concave_u0 hf x (y + m + 1) hx (by omega) (by omega)
      have e1 : y + ((m + 1 : ℕ) : ℤ) = y + m + 1 := by push_cast; ring
      have e2 : y + (m : ℤ) + 1 - 1 = y + m := by omega
      rw [e2] at hconc; rw [e1]; linarith
  intro t; induction t with
  | zero => intro _; simp [h0]
  | succ m ih =>
    intro hle
    have e1 : y + ((m + 1 : ℕ) : ℤ) = y + m + 1 := by push_cast; ring
    rw [e1]; exact (hstep m (by omega)).trans (ih (by omega))

private theorem ray_le_zero_u0_neg {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (x y : ℤ) (hx : 0 ≤ x) (_hxy : x ≤ y) (hyn : y < n)
    (h0 : f (x, y) = 0) (h1 : f (x, y + 1) = 0) :
    ∀ t : ℕ, x ≤ y + 1 - (t : ℤ) → f (x, y + 1 - t) ≤ 0 := by
  have hstep : ∀ t : ℕ, x ≤ y - (t : ℤ) → f (x, y - t) ≤ f (x, y - t + 1) := by
    intro t; induction t with
    | zero => intro _; simp [h0, h1]
    | succ m ih =>
      intro hle
      have hprev := ih (by omega)
      have hconc := hive_concave_u0 hf x (y - m) hx (by omega) (by omega)
      have e1 : y - ((m + 1 : ℕ) : ℤ) = y - m - 1 := by push_cast; ring
      have e2 : y - (m : ℤ) - 1 + 1 = y - m := by omega
      rw [e1, e2]; linarith
  intro t; induction t with
  | zero => intro _; simp [h1]
  | succ m ih =>
    intro hle
    have e1 : y + 1 - ((m + 1 : ℕ) : ℤ) = y - m := by push_cast; ring
    have e2 : y + 1 - (m : ℤ) = y - m + 1 := by omega
    rw [e1]; exact (hstep m (by omega)).trans (by rw [← e2]; exact ih (by omega))

private theorem ray_le_zero_u2_pos {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (x y : ℤ) (hx : 0 ≤ x) (_hxy : x + 1 ≤ y) (hyn : y ≤ n)
    (h0 : f (x, y) = 0) (h1 : f (x + 1, y) = 0) :
    ∀ t : ℕ, x + (t : ℤ) ≤ y → f (x + t, y) ≤ 0 := by
  have hstep : ∀ t : ℕ, x + (t : ℤ) + 1 ≤ y → f (x + t + 1, y) ≤ f (x + t, y) := by
    intro t; induction t with
    | zero => intro _; simp [h0, h1]
    | succ m ih =>
      intro hle
      have hprev := ih (by omega)
      have hconc := hive_concave_u2 hf (x + m + 1) y (by omega) (by omega) hyn
      have e1 : x + ((m + 1 : ℕ) : ℤ) = x + m + 1 := by push_cast; ring
      have e2 : x + (m : ℤ) + 1 - 1 = x + m := by omega
      rw [e2] at hconc; rw [e1]; linarith
  intro t; induction t with
  | zero => intro _; simp [h0]
  | succ m ih =>
    intro hle
    have e1 : x + ((m + 1 : ℕ) : ℤ) = x + m + 1 := by push_cast; ring
    rw [e1]; exact (hstep m (by omega)).trans (ih (by omega))

private theorem ray_le_zero_u2_neg {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (x y : ℤ) (_hx : 0 ≤ x) (hxy : x + 1 ≤ y) (hyn : y ≤ n)
    (h0 : f (x, y) = 0) (h1 : f (x + 1, y) = 0) :
    ∀ t : ℕ, 0 ≤ x + 1 - (t : ℤ) → f (x + 1 - t, y) ≤ 0 := by
  have hstep : ∀ t : ℕ, 0 ≤ x - (t : ℤ) → f (x - t, y) ≤ f (x - t + 1, y) := by
    intro t; induction t with
    | zero => intro _; simp [h0, h1]
    | succ m ih =>
      intro hle
      have hprev := ih (by omega)
      have hconc := hive_concave_u2 hf (x - m) y (by omega) (by omega) hyn
      have e1 : x - ((m + 1 : ℕ) : ℤ) = x - m - 1 := by push_cast; ring
      have e2 : x - (m : ℤ) - 1 + 1 = x - m := by omega
      rw [e1, e2]; linarith
  intro t; induction t with
  | zero => intro _; simp [h1]
  | succ m ih =>
    intro hle
    have e1 : x + 1 - ((m + 1 : ℕ) : ℤ) = x - m := by push_cast; ring
    have e2 : x + 1 - (m : ℤ) = x - m + 1 := by omega
    rw [e1]; exact (hstep m (by omega)).trans (by rw [← e2]; exact ih (by omega))

private theorem ray_le_zero_u1_pos {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (x y : ℤ) (hx : 0 ≤ x) (hxy : x ≤ y) (_hyn : y < n)
    (h0 : f (x, y) = 0) (h1 : f (x + 1, y + 1) = 0) :
    ∀ t : ℕ, y + (t : ℤ) ≤ n → f (x + t, y + t) ≤ 0 := by
  have hstep : ∀ t : ℕ, y + (t : ℤ) < n → f (x + t + 1, y + t + 1) ≤ f (x + t, y + t) := by
    intro t; induction t with
    | zero => intro _; simp [h0, h1]
    | succ m ih =>
      intro hlt
      have hprev := ih (by omega)
      have hconc := hive_concave_u1 hf (x + m + 1) (y + m + 1) (by omega) (by omega) (by omega)
      have e1 : x + ((m + 1 : ℕ) : ℤ) = x + m + 1 := by push_cast; ring
      have e2 : y + ((m + 1 : ℕ) : ℤ) = y + m + 1 := by push_cast; ring
      have e3 : x + (m : ℤ) + 1 - 1 = x + m := by omega
      have e4 : y + (m : ℤ) + 1 - 1 = y + m := by omega
      rw [e3, e4] at hconc; rw [e1, e2]; linarith
  intro t; induction t with
  | zero => intro _; simp [h0]
  | succ m ih =>
    intro hle
    have e1 : x + ((m + 1 : ℕ) : ℤ) = x + m + 1 := by push_cast; ring
    have e2 : y + ((m + 1 : ℕ) : ℤ) = y + m + 1 := by push_cast; ring
    rw [e1, e2]; exact (hstep m (by omega)).trans (ih (by omega))

private theorem ray_le_zero_u1_neg {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (x y : ℤ) (_hx : 0 ≤ x) (hxy : x ≤ y) (hyn : y < n)
    (h0 : f (x, y) = 0) (h1 : f (x + 1, y + 1) = 0) :
    ∀ t : ℕ, 0 ≤ x + 1 - (t : ℤ) → f (x + 1 - t, y + 1 - t) ≤ 0 := by
  have hstep : ∀ t : ℕ, 0 ≤ x - (t : ℤ) → f (x - t, y - t) ≤ f (x - t + 1, y - t + 1) := by
    intro t; induction t with
    | zero => intro _; simp [h0, h1]
    | succ m ih =>
      intro hle
      have hprev := ih (by omega)
      have hconc := hive_concave_u1 hf (x - m) (y - m) (by omega) (by omega) (by omega)
      have e1 : x - ((m + 1 : ℕ) : ℤ) = x - m - 1 := by push_cast; ring
      have e2 : y - ((m + 1 : ℕ) : ℤ) = y - m - 1 := by push_cast; ring
      have e3 : x - (m : ℤ) - 1 + 1 = x - m := by omega
      have e4 : y - (m : ℤ) - 1 + 1 = y - m := by omega
      rw [e1, e2, e3, e4]; linarith
  intro t; induction t with
  | zero => intro _; simp [h1]
  | succ m ih =>
    intro hle
    have e1 : x + 1 - ((m + 1 : ℕ) : ℤ) = x - m := by push_cast; ring
    have e2 : y + 1 - ((m + 1 : ℕ) : ℤ) = y - m := by push_cast; ring
    have e3 : x + 1 - (m : ℤ) = x - m + 1 := by omega
    have e4 : y + 1 - (m : ℤ) = y - m + 1 := by omega
    rw [e1, e2]; exact (hstep m (by omega)).trans (by rw [← e3, ← e4]; exact ih (by omega))

/-- **Hive concavity at an upward unit triangle `Δ(j₀, i₀)`**: the unique affine function
agreeing with `h` on `(j₀, i₀), (j₀, i₀+1), (j₀+1, i₀+1)` dominates `h` everywhere on `Tri n`. -/
theorem hive_le_affine_up {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {j₀ i₀ : ℤ} (hj0 : 0 ≤ j₀) (hji : j₀ ≤ i₀) (hin : i₀ < n) :
    let a : ℚ := h (j₀ + 1, i₀ + 1) - h (j₀, i₀ + 1)
    let b : ℚ := h (j₀, i₀ + 1) - h (j₀, i₀)
    ∀ v ∈ Tri n, h v ≤ h (j₀, i₀) + a * ((v.1 - j₀ : ℤ) : ℚ) + b * ((v.2 - i₀ : ℤ) : ℚ) := by
  intro a b v hv
  let A (w : Vtx) : ℚ := h (j₀, i₀) + a * ((w.1 - j₀ : ℤ) : ℚ) + b * ((w.2 - i₀ : ℤ) : ℚ)
  let f (w : Vtx) : ℚ := h w - A w
  have hf : IsHive n f := by
    intro p k hR
    have hs : slack f p k = slack h p k - slack A p k := by dsimp [f, slack]; ring
    have hA_eq : ∀ w : Vtx, A w =
        (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ) := by
      intro w; dsimp [A]; push_cast; ring
    have hAs : slack A p k = 0 := by
      have : slack A p k =
          slack (fun w : Vtx =>
            (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ)) p k := by
        simp [slack, hA_eq]
      rw [this, slack_affine]
    rw [hs, hAs, sub_zero]; exact hh p k hR
  have hfA : f (j₀, i₀) = 0 := by dsimp [f, A]; push_cast; ring
  have hfB : f (j₀, i₀ + 1) = 0 := by dsimp [f, A, b]; push_cast; ring
  have hfC : f (j₀ + 1, i₀ + 1) = 0 := by dsimp [f, A, a, b]; push_cast; ring
  suffices hle : f v ≤ 0 by dsimp [f, A] at hle; linarith
  have hu0p := ray_le_zero_u0_pos hf j₀ i₀ hj0 hji hin hfA hfB
  have hu0n := ray_le_zero_u0_neg hf j₀ i₀ hj0 hji hin hfA hfB
  have hu2p := ray_le_zero_u2_pos hf j₀ (i₀ + 1) hj0 (by omega) (by omega) hfB hfC
  have hu2n := ray_le_zero_u2_neg hf j₀ (i₀ + 1) hj0 (by omega) (by omega) hfB hfC
  have hu1p := ray_le_zero_u1_pos hf j₀ i₀ hj0 hji hin hfA hfC
  have hu1n := ray_le_zero_u1_neg hf j₀ i₀ hj0 hji hin hfA hfC
  rcases v with ⟨j, i⟩; rcases hv with ⟨hj_nn, hji', hi_le⟩
  -- Cover `Tri n` by the 6 parallelogram cones around `A=(j₀,i₀), B=(j₀,i₀+1), C=(j₀+1,i₀+1)`
  by_cases hc1 : j ≤ j₀ ∧ i₀ + 1 ≤ i
  · -- Cone 1 from `B`: `-u 2` and `u 0` (rectangle from `(j, i₀ + 1)` to `(j₀, i)`)
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, j₀ - j = a' := ⟨(j₀ - j).toNat, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i - (i₀ + 1) = b' := ⟨(i - (i₀ + 1)).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u0 hf (p := (j, i₀ + 1)) (a := a') (b := b')
      ⟨hj_nn, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨hj_nn, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have e1 : (j + (a' : ℤ), i₀ + 1) = (j₀, i₀ + 1) := by ext <;> omega
    have e2 : (j, i₀ + 1 + (b' : ℤ)) = (j, i) := by ext <;> omega
    have e3 : (j + (a' : ℤ), i₀ + 1 + (b' : ℤ)) = (j₀, i₀ + ((b' + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    have e4 : (j, i₀ + 1) = (j₀ + 1 - ((a' + 1 : ℕ) : ℤ), i₀ + 1) := by
      ext <;> push_cast <;> omega
    rw [e1, e2, e3, hfB] at hpar; rw [e4] at hpar
    linarith [hu2n (a' + 1) (by omega), hu0p (b' + 1) (by omega)]
  by_cases hc2 : j₀ ≤ j ∧ j - j₀ ≤ i - i₀
  · -- Cone 2 from `A`: `u 0` and `u 1`
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, j - j₀ = b' := ⟨(j - j₀).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (i - i₀) - (j - j₀) = a' := ⟨((i - i₀) - (j - j₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u0_u1 hf (p := (j₀, i₀)) (a := a') (b := b')
      ⟨hj0, hji, hin.le⟩ ⟨hj0, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have e1 : (j₀ + (b' : ℤ), i₀ + (a' : ℤ) + (b' : ℤ)) = (j, i) := by ext <;> omega
    rw [e1, hfA] at hpar
    linarith [hu0p a' (by omega), hu1p b' (by omega)]
  by_cases hc3 : i₀ + 1 ≤ i ∧ i - i₀ ≤ j - j₀
  · -- Cone 3 from `C`: `u 2` and `u 1`
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i - (i₀ + 1) = b' := ⟨(i - (i₀ + 1)).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (j - j₀) - (i - i₀) = a' := ⟨((j - j₀) - (i - i₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u1 hf (p := (j₀ + 1, i₀ + 1)) (a := a') (b := b')
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have e1 : (j₀ + 1 + (a' : ℤ) + (b' : ℤ), i₀ + 1 + (b' : ℤ)) = (j, i) := by ext <;> omega
    have e2 : (j₀ + 1 + (a' : ℤ), i₀ + 1) = (j₀ + ((a' + 1 : ℕ) : ℤ), i₀ + 1) := by
      ext <;> push_cast <;> omega
    have e3 : (j₀ + 1 + (b' : ℤ), i₀ + 1 + (b' : ℤ)) =
        (j₀ + ((b' + 1 : ℕ) : ℤ), i₀ + ((b' + 1 : ℕ) : ℤ)) := by ext <;> push_cast <;> omega
    rw [e1, e2, e3, hfC] at hpar
    linarith [hu2p (a' + 1) (by omega), hu1p (b' + 1) (by omega)]
  by_cases hc4 : j₀ ≤ j ∧ i ≤ i₀ + 1
  · -- Cone 4 from `B`: `u 2` and `-u 0` (rectangle from `(j₀, i)` to `(j, i₀ + 1)`)
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, j - j₀ = a' := ⟨(j - j₀).toNat, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i₀ + 1 - i = b' := ⟨(i₀ + 1 - i).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u0 hf (p := (j₀, i)) (a := a') (b := b')
      ⟨hj0, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨hj0, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have e1 : (j₀ + (a' : ℤ), i) = (j, i) := by ext <;> omega
    have e2 : (j₀, i + (b' : ℤ)) = (j₀, i₀ + 1) := by ext <;> omega
    have e3 : (j₀ + (a' : ℤ), i + (b' : ℤ)) = (j₀ + a', i₀ + 1) := by ext <;> omega
    have e4 : (j₀, i) = (j₀, i₀ + 1 - b') := by ext <;> omega
    rw [e1, e2, e3, hfB] at hpar; rw [e4] at hpar
    linarith [hu2p a' (by omega), hu0n b' (by omega)]
  by_cases hc5 : i ≤ i₀ ∧ i - i₀ ≤ j - j₀
  · -- Cone 5 from `A`: `-u 0` and `-u 1` (parallelogram from `(j, i)` to `A = (j₀, i₀)`)
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, j₀ - j = b' := ⟨(j₀ - j).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (j - j₀) - (i - i₀) = a' := ⟨((j - j₀) - (i - i₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u0_u1 hf (p := (j, i)) (a := a') (b := b')
      ⟨hj_nn, hji', hi_le⟩ ⟨hj_nn, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have e1 : (j + (b' : ℤ), i + (a' : ℤ) + (b' : ℤ)) = (j₀, i₀) := by ext <;> omega
    have e2 : (j, i + (a' : ℤ)) = (j₀ + 1 - ((b' + 1 : ℕ) : ℤ), i₀ + 1 - ((b' + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    have e3 : (j + (b' : ℤ), i + (b' : ℤ)) = (j₀, i₀ + 1 - ((a' + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    rw [e1, e2, e3, hfA] at hpar
    linarith [hu1n (b' + 1) (by omega), hu0n (a' + 1) (by omega)]
  · -- Cone 6 from `C`: `-u 2` and `-u 1` (parallelogram from `(j, i)` to `C = (j₀ + 1, i₀ + 1)`)
    have hc6 : i ≤ i₀ + 1 ∧ j - j₀ ≤ i - i₀ := by omega
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i₀ + 1 - i = b' := ⟨(i₀ + 1 - i).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (i - i₀) - (j - j₀) = a' := ⟨((i - i₀) - (j - j₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u1 hf (p := (j, i)) (a := a') (b := b')
      ⟨hj_nn, hji', hi_le⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have e1 : (j + (a' : ℤ) + (b' : ℤ), i + (b' : ℤ)) = (j₀ + 1, i₀ + 1) := by ext <;> omega
    have e2 : (j + (a' : ℤ), i) = (j₀ + 1 - b', i₀ + 1 - b') := by ext <;> omega
    have e3 : (j + (b' : ℤ), i + (b' : ℤ)) = (j₀ + 1 - a', i₀ + 1) := by ext <;> omega
    rw [e1, e2, e3, hfC] at hpar
    linarith [hu1n b' (by omega), hu2n a' (by omega)]

/-- **Hive concavity at a downward unit triangle `∇(j₀, i₀)`**: the unique affine function
agreeing with `h` on `(j₀, i₀), (j₀+1, i₀), (j₀+1, i₀+1)` dominates `h` everywhere on `Tri n`. -/
theorem hive_le_affine_down {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {j₀ i₀ : ℤ} (hj0 : 0 ≤ j₀) (hji : j₀ < i₀) (hin : i₀ < n) :
    let a : ℚ := h (j₀ + 1, i₀) - h (j₀, i₀)
    let b : ℚ := h (j₀ + 1, i₀ + 1) - h (j₀ + 1, i₀)
    ∀ v ∈ Tri n, h v ≤ h (j₀, i₀) + a * ((v.1 - j₀ : ℤ) : ℚ) + b * ((v.2 - i₀ : ℤ) : ℚ) := by
  intro a b v hv
  let A (w : Vtx) : ℚ := h (j₀, i₀) + a * ((w.1 - j₀ : ℤ) : ℚ) + b * ((w.2 - i₀ : ℤ) : ℚ)
  let f (w : Vtx) : ℚ := h w - A w
  have hf : IsHive n f := by
    intro p k hR
    have hs : slack f p k = slack h p k - slack A p k := by dsimp [f, slack]; ring
    have hA_eq : ∀ w : Vtx, A w =
        (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ) := by
      intro w; dsimp [A]; push_cast; ring
    have hAs : slack A p k = 0 := by
      have : slack A p k =
          slack (fun w : Vtx =>
            (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ)) p k := by
        simp [slack, hA_eq]
      rw [this, slack_affine]
    rw [hs, hAs, sub_zero]; exact hh p k hR
  have hfA : f (j₀, i₀) = 0 := by dsimp [f, A]; push_cast; ring
  have hfB : f (j₀ + 1, i₀) = 0 := by dsimp [f, A, a]; push_cast; ring
  have hfC : f (j₀ + 1, i₀ + 1) = 0 := by dsimp [f, A, a, b]; push_cast; ring
  suffices hle : f v ≤ 0 by dsimp [f, A] at hle; linarith
  have hu2p := ray_le_zero_u2_pos hf j₀ i₀ hj0 (by omega) hin.le hfA hfB
  have hu2n := ray_le_zero_u2_neg hf j₀ i₀ hj0 (by omega) hin.le hfA hfB
  have hu0p := ray_le_zero_u0_pos hf (j₀ + 1) i₀ (by omega) (by omega) hin hfB hfC
  have hu0n := ray_le_zero_u0_neg hf (j₀ + 1) i₀ (by omega) (by omega) hin hfB hfC
  have hu1p := ray_le_zero_u1_pos hf j₀ i₀ hj0 hji.le hin hfA hfC
  have hu1n := ray_le_zero_u1_neg hf j₀ i₀ hj0 hji.le hin hfA hfC
  rcases v with ⟨j, i⟩; rcases hv with ⟨hj_nn, hji', hi_le⟩
  by_cases hc1 : i₀ ≤ i ∧ i - i₀ ≤ j - j₀
  · obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i - i₀ = b' := ⟨(i - i₀).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (j - j₀) - (i - i₀) = a' := ⟨((j - j₀) - (i - i₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u1 hf (p := (j₀, i₀)) (a := a') (b := b')
      ⟨hj0, hji.le, hin.le⟩ ⟨by omega, by omega, hin.le⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have heq : (j₀ + (a' : ℤ) + (b' : ℤ), i₀ + (b' : ℤ)) = (j, i) := by ext <;> omega
    rw [heq, hfA] at hpar
    linarith [hu2p a' (by omega), hu1p b' (by omega)]
  by_cases hc2 : j ≤ j₀ + 1 ∧ i₀ ≤ i
  · obtain ⟨a', ha'⟩ : ∃ a' : ℕ, j₀ + 1 - j = a' := ⟨(j₀ + 1 - j).toNat, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i - i₀ = b' := ⟨(i - i₀).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u0 hf (p := (j, i₀)) (a := a') (b := b')
      ⟨hj_nn, by omega, hin.le⟩ ⟨by omega, by omega, hin.le⟩
      ⟨hj_nn, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have he1 : (j + (a' : ℤ), i₀) = (j₀ + 1, i₀) := by ext <;> omega
    have he2 : (j, i₀ + (b' : ℤ)) = (j, i) := by ext <;> omega
    have he3 : (j + (a' : ℤ), i₀ + (b' : ℤ)) = (j₀ + 1, i₀ + b') := by ext <;> omega
    have he4 : (j, i₀) = (j₀ + 1 - a', i₀) := by ext <;> omega
    rw [he1, he2, he3, hfB] at hpar; rw [he4] at hpar
    linarith [hu2n a' (by omega), hu0p b' (by omega)]
  by_cases hc3 : j₀ + 1 ≤ j ∧ j - j₀ ≤ i - i₀
  · obtain ⟨b', hb'⟩ : ∃ b' : ℕ, j - (j₀ + 1) = b' := ⟨(j - (j₀ + 1)).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, i - (i₀ + 1) - (j - (j₀ + 1)) = a' :=
      ⟨(i - (i₀ + 1) - (j - (j₀ + 1))).toNat, by omega⟩
    have hpar := hive_parallelogram_u0_u1 hf (p := (j₀ + 1, i₀ + 1)) (a := a') (b := b')
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have he1 : (j₀ + 1 + (b' : ℤ), i₀ + 1 + (a' : ℤ) + (b' : ℤ)) = (j, i) := by ext <;> omega
    have he2 : (j₀ + 1, i₀ + 1 + (a' : ℤ)) = (j₀ + 1, i₀ + ((a' + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    have he3 : (j₀ + 1 + (b' : ℤ), i₀ + 1 + (b' : ℤ)) =
        (j₀ + ((b' + 1 : ℕ) : ℤ), i₀ + ((b' + 1 : ℕ) : ℤ)) := by ext <;> push_cast <;> omega
    rw [he1, he2, he3, hfC] at hpar
    linarith [hu0p (a' + 1) (by omega), hu1p (b' + 1) (by omega)]
  by_cases hc4 : j₀ + 1 ≤ j ∧ i ≤ i₀
  · obtain ⟨a', ha'⟩ : ∃ a' : ℕ, j - (j₀ + 1) = a' := ⟨(j - (j₀ + 1)).toNat, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i₀ - i = b' := ⟨(i₀ - i).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u0 hf (p := (j₀ + 1, i)) (a := a') (b := b')
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have he1 : (j₀ + 1 + (a' : ℤ), i) = (j, i) := by ext <;> omega
    have he2 : (j₀ + 1, i + (b' : ℤ)) = (j₀ + 1, i₀) := by ext <;> omega
    have he3 : (j₀ + 1 + (a' : ℤ), i + (b' : ℤ)) = (j₀ + ((a' + 1 : ℕ) : ℤ), i₀) := by
      ext <;> push_cast <;> omega
    have he4 : (j₀ + 1, i) = (j₀ + 1, i₀ + 1 - ((b' + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    rw [he1, he2, he3, hfB] at hpar; rw [he4] at hpar
    linarith [hu2p (a' + 1) (by omega), hu0n (b' + 1) (by omega)]
  by_cases hc5 : i ≤ i₀ ∧ j - j₀ ≤ i - i₀
  · obtain ⟨b', hb'⟩ : ∃ b' : ℕ, i₀ - i = b' := ⟨(i₀ - i).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (i - i₀) - (j - j₀) = a' := ⟨((i - i₀) - (j - j₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u2_u1 hf (p := (j, i)) (a := a') (b := b')
      ⟨hj_nn, hji', hi_le⟩ ⟨by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have he1 : (j + (a' : ℤ) + (b' : ℤ), i + (b' : ℤ)) = (j₀, i₀) := by ext <;> omega
    have he2 : (j + (a' : ℤ), i) = (j₀ + 1 - ((b' + 1 : ℕ) : ℤ), i₀ + 1 - ((b' + 1 : ℕ) : ℤ)) := by
      ext <;> push_cast <;> omega
    have he3 : (j + (b' : ℤ), i + (b' : ℤ)) = (j₀ + 1 - ((a' + 1 : ℕ) : ℤ), i₀) := by
      ext <;> push_cast <;> omega
    rw [he1, he2, he3, hfA] at hpar
    linarith [hu1n (b' + 1) (by omega), hu2n (a' + 1) (by omega)]
  · have hc6 : j ≤ j₀ + 1 ∧ i - i₀ ≤ j - j₀ := by omega
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, j₀ + 1 - j = b' := ⟨(j₀ + 1 - j).toNat, by omega⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (j - j₀) - (i - i₀) = a' := ⟨((j - j₀) - (i - i₀)).toNat, by omega⟩
    have hpar := hive_parallelogram_u0_u1 hf (p := (j, i)) (a := a') (b := b')
      ⟨hj_nn, hji', hi_le⟩ ⟨hj_nn, by omega, by omega⟩
      ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩
    have he1 : (j + (b' : ℤ), i + (a' : ℤ) + (b' : ℤ)) = (j₀ + 1, i₀ + 1) := by ext <;> omega
    have he2 : (j, i + (a' : ℤ)) = (j₀ + 1 - b', i₀ + 1 - b') := by ext <;> omega
    have he3 : (j + (b' : ℤ), i + (b' : ℤ)) = (j₀ + 1, i₀ + 1 - a') := by ext <;> omega
    rw [he1, he2, he3, hfC] at hpar
    linarith [hu1n b' (by omega), hu0n a' (by omega)]

end Hive
