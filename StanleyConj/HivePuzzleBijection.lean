import StanleyConj.HivePuzzleDefs

/-!
# The Knutson–Tao–Woodward puzzle–hive bijection and the forward Horn theorem

This module proves Knutson–Tao–Woodward's bijection between puzzles of size `n` with binary
boundary `(I, J, K)` (`#I = #J = #K = k`) and integer hives for the associated Grassmannian
partitions `(hornPart I, hornPart J, hornPart K)` (KTW `arXiv:math/0107011v2`, Theorem 1),
and deduces the forward direction of Horn's conjecture (`0 < lrCoeff μ ν lam → Horn inequalities`).

## Architecture of the proof

Rather than constructing planar dual complexes or polygons explicitly, the bijection is realized
purely algebraically on `TriGrid` through the discrete Legendre pairing

$$L((a, b), (x, y)) := a \cdot x + (b - a) \cdot y$$

between `Tri (n - k)` and `Tri k`:

1. **Local-to-global convexity (`localMin_implies_globalMin`):** Every convex hive `g` on `Tri k`
   has the property that any local minimum of `q ↦ g q - L r q` on `Tri k` is a global minimum.
   This uses the `ZMod 6` half-hexagon identity `TriGrid.slack_add_slack_hexagon` along each of
   the six triangular-grid cones.
2. **Discrete Legendre region (`InRegion`):** For `g : ConvexHive k α β γ`, `InRegion k m g q r`
   asserts `q ∈ Tri k`, `r ∈ Tri m`, and `q` minimizes `q' ↦ g q' - L r q'` over `Tri k`.
   Uniqueness of `q` given `v = q + r` is a three-line consequence of positive definiteness of the
   hexagonal quadratic form `L(δ, δ) = δ.1^2 - δ.1 * δ.2 + δ.2^2`. Existence for every
   `v ∈ Tri n` follows from three 1-step transition lemmas (`inRegion_step_zero`,
   `inRegion_step_one`, `inRegion_step_two`), which simultaneously construct the inverse map
   `puzzleOfConvexHive : ConvexHive k α β γ → Puzzle n I J K`.
3. **Puzzle `1`-contraction (`pi1`, `pi0`, `pot`):** On a puzzle `P : Puzzle n I J K`, the edge
   vectors `w1 d l` (`0` on `.zero`, `u d` on `.one`, `u (d + 1)` on `.ten`) form a closed
   `Vtx`-valued `1`-form on `Tri n`, integrating to `pi1 P : Vtx → Vtx` with complement
   `pi0 P v = v - pi1 P v`. The scalar `1`-form `L (pi0 P p) (w1 d (P.edge p d))` is likewise
   closed and integrates to the potential `pot P : Vtx → ℤ`. The inequality `pot_legendre_ineq`
   shows that `pot P` depends only on `pi1 P`. Every edge of `Tri k` lifts to a `.one`-edge of `P`,
   so `pi1 P` is surjective onto `Tri k` and `pot P` descends to a function `g` on `Tri k`. The same
   inequality gives `IsConvexHive k g` and `InRegion k m g (pi1 P v) (pi0 P v)`.
4. **Equivalence and corollaries:** Combining the two maps with `intHiveEquivConvexHive` and
   `Hive.lrCoeff_eq_card_intHive` yields `puzzleEquivConvexHive`,
   `lrCoeff_hornPart_eq_card_puzzle`, and the forward Horn theorem
   `horn_inequality_of_lrCoeff_pos`.

## Alignment with `AFPublic`

All triangular-grid operations (`Vtx`, `u`, `Tri`, `RhombIn`, `slack`, `slack_add_slack_hexagon`,
`IsHiveOver`) come directly from `StanleyConj/TriGridDefs.lean`, mirroring
`AFPublic.Shared.Combinatorics.TriangularGrid.{Defs,Basic}`
([PerAlexandersson/AFPublic](https://github.com/PerAlexandersson/AFPublic), commit
`800f2b8c52c648518e0e57128f889b6c8516ffdf`, Apache-2.0).

## References

* A. Knutson, T. Tao, and C. Woodward, *The honeycomb model of `GL_n(ℂ)` tensor products II:
  Puzzles determine facets of the Littlewood–Richardson cone*, J. Amer. Math. Soc. 17 (2004),
  19–48, `arXiv:math/0107011v2`, Theorem 1 (§1.2, p. 3) and Theorem 2 (§2, p. 6).
* W. Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert calculus*, Bull. Amer.
  Math. Soc. 37 (2000), 209–249, `arXiv:math/9908012v3`, Theorem 11.
-/

noncomputable section

open Finset TriGrid

namespace Hive

/-! ### The discrete Legendre pairing `legendrePair` -/

/-- The bilinear Legendre pairing `L((a, b), (x, y)) = a * x + (b - a) * y` on `TriGrid.Vtx`. -/
def legendrePair (r q : Vtx) : ℤ :=
  r.1 * q.1 + (r.2 - r.1) * q.2

/-- Additivity of `legendrePair` in the second argument. -/
theorem legendrePair_add_right (r q₁ q₂ : Vtx) :
    legendrePair r (q₁ + q₂) = legendrePair r q₁ + legendrePair r q₂ := by
  rcases r with ⟨a, b⟩; rcases q₁ with ⟨x₁, y₁⟩; rcases q₂ with ⟨x₂, y₂⟩
  simp only [legendrePair, Prod.add_def]; ring

/-- Subtractivity of `legendrePair` in the second argument. -/
theorem legendrePair_sub_right (r q₁ q₂ : Vtx) :
    legendrePair r (q₁ - q₂) = legendrePair r q₁ - legendrePair r q₂ := by
  rcases r with ⟨a, b⟩; rcases q₁ with ⟨x₁, y₁⟩; rcases q₂ with ⟨x₂, y₂⟩
  simp only [legendrePair, Prod.sub_def]; ring

/-- Additivity of `legendrePair` in the first argument. -/
theorem legendrePair_add_left (r₁ r₂ q : Vtx) :
    legendrePair (r₁ + r₂) q = legendrePair r₁ q + legendrePair r₂ q := by
  rcases r₁ with ⟨a₁, b₁⟩; rcases r₂ with ⟨a₂, b₂⟩; rcases q with ⟨x, y⟩
  simp only [legendrePair, Prod.add_def]; ring

/-- Subtractivity of `legendrePair` in the first argument. -/
theorem legendrePair_sub_left (r₁ r₂ q : Vtx) :
    legendrePair (r₁ - r₂) q = legendrePair r₁ q - legendrePair r₂ q := by
  rcases r₁ with ⟨a₁, b₁⟩; rcases r₂ with ⟨a₂, b₂⟩; rcases q with ⟨x, y⟩
  simp only [legendrePair, Prod.sub_def]; ring

/-- Zero on the right of `legendrePair`. -/
theorem legendrePair_zero_right (r : Vtx) : legendrePair r (0, 0) = 0 := by
  simp [legendrePair]

/-- `L(r, u 0) = r.2 - r.1`. The next five lemmas evaluate `L(r, ·)` on `u 1, …, u 5`. -/
theorem legendrePair_u_zero (r : Vtx) : legendrePair r (u 0) = r.2 - r.1 := by
  simp [legendrePair, u_zero]

/-- `L(r, u 1) = r.2`. -/
theorem legendrePair_u_one (r : Vtx) : legendrePair r (u 1) = r.2 := by
  simp [legendrePair, u_one]

/-- `L(r, u 2) = r.1`. -/
theorem legendrePair_u_two (r : Vtx) : legendrePair r (u 2) = r.1 := by
  simp [legendrePair, u_two]

/-- `L(r, u 3) = -(r.2 - r.1)`. -/
theorem legendrePair_u_three (r : Vtx) : legendrePair r (u 3) = -(r.2 - r.1) := by
  simp [legendrePair, u_three]

/-- `L(r, u 4) = -r.2`. -/
theorem legendrePair_u_four (r : Vtx) : legendrePair r (u 4) = -r.2 := by
  simp only [legendrePair, u_four]; ring

/-- `L(r, u 5) = -r.1`. -/
theorem legendrePair_u_five (r : Vtx) : legendrePair r (u 5) = -r.1 := by
  simp [legendrePair, u_five]

/-- Orthogonality of complementary `10`-rhombus step vectors:
`L(u (d - 1), u (d + 1)) = 0` for all `d : Fin 3`. -/
theorem legendrePair_u_sub_add (d : Fin 3) :
    legendrePair (u (dirZMod d - 1)) (u (dirZMod d + 1)) = 0 := by
  revert d
  decide

/-- Positive definiteness of the hexagonal quadratic form `L(δ, δ) = δ.1^2 - δ.1 * δ.2 + δ.2^2`. -/
theorem legendrePair_self_eq_zero_of_le_zero {δ : Vtx} (h : legendrePair δ δ ≤ 0) : δ = (0, 0) := by
  rcases δ with ⟨x, y⟩
  simp only [legendrePair] at h
  have h2 : x * x + y * y + (x - y) * (x - y) ≤ 0 := by linarith
  have hx : 0 ≤ x * x := mul_self_nonneg x
  have hy : 0 ≤ y * y := mul_self_nonneg y
  have hxy : 0 ≤ (x - y) * (x - y) := mul_self_nonneg (x - y)
  have hx0 : x * x = 0 := by linarith
  have hy0 : y * y = 0 := by linarith
  exact Prod.ext (mul_self_eq_zero.mp hx0) (mul_self_eq_zero.mp hy0)

/-- Adding a linear function `q ↦ -L r q` does not change `slack`. -/
theorem slack_sub_legendrePair (g : Vtx → ℤ) (r p : Vtx) (m : ZMod 6) :
    slack (fun q => g q - legendrePair r q) p m = slack g p m := by
  unfold slack
  dsimp only
  have hu : u (m - 1) + u (m + 1) = u m := by
    have := u_add (m - 1)
    rwa [show m - 1 + 2 = m + 1 by ring, show m - 1 + 1 = m by ring] at this
  have hlin : legendrePair r (u m) = legendrePair r (u (m - 1)) + legendrePair r (u (m + 1)) := by
    rw [← hu, legendrePair_add_right]
  rw [legendrePair_add_right, legendrePair_add_right, legendrePair_add_right, hlin]
  ring

/-! ### Local-to-global convexity on `Tri k` -/

/-- Enumeration of `ZMod 6`. -/
private theorem zmod6_cases (m : ZMod 6) :
    m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
  revert m; decide

/-- Every length-2 grid segment `{v - u m, v, v + u m} ⊆ Tri k` has at least one adjacent
half-hexagon inside `Tri k`, yielding `f (v + u m) + f (v - u m) ≥ 2 * f v` for every convex
hive `f`. -/
theorem convexHive_line_step {k : ℕ} {f : Vtx → ℤ} (hf : IsConvexHive k f)
    {v : Vtx} {m : ZMod 6} (h0 : v - u m ∈ Tri k) (h1 : v ∈ Tri k) (h2 : v + u m ∈ Tri k) :
    f v - f (v - u m) ≤ f (v + u m) - f v := by
  have hside :
      (RhombIn k v (m + 1) ∧ RhombIn k v (m + 2)) ∨
      (RhombIn k v (m - 1) ∧ RhombIn k v (m - 2)) := by
    rcases v with ⟨x, y⟩
    rcases zmod6_cases m with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.sub_def, Prod.add_def, sub_zero, add_zero]
        at h0 h1 h2
      left
      exact ⟨by change RhombIn k (x, y) 1; rw [rhombIn_one_iff]; omega,
             by change RhombIn k (x, y) 2; rw [rhombIn_two_iff]; omega⟩
    · simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.sub_def, Prod.add_def] at h0 h1 h2
      right
      refine ⟨by change RhombIn k (x, y) 0; rw [rhombIn_zero_iff]; omega, ?_⟩
      change RhombIn k (x, y) 5
      refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
      · simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, add_zero]; omega
      · rw [show (5 + 1 : ZMod 6) = 0 by decide]
        simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero]; omega
      · rw [show (5 - 1 : ZMod 6) = 4 by decide]
        simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
    · simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.sub_def, Prod.add_def, sub_zero, add_zero]
        at h0 h1 h2
      left
      refine ⟨?_, ?_⟩
      · change RhombIn k (x, y) 3
        refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
        · simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, add_zero]; omega
        · rw [show (3 + 1 : ZMod 6) = 4 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
        · rw [show (3 - 1 : ZMod 6) = 2 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero]; omega
      · change RhombIn k (x, y) 4
        refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
        · simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
        · rw [show (4 + 1 : ZMod 6) = 5 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, add_zero]; omega
        · rw [show (4 - 1 : ZMod 6) = 3 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, add_zero]; omega
    · simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.sub_def, Prod.add_def, sub_zero, add_zero]
        at h0 h1 h2
      right
      exact ⟨by change RhombIn k (x, y) 2; rw [rhombIn_two_iff]; omega,
             by change RhombIn k (x, y) 1; rw [rhombIn_one_iff]; omega⟩
    · simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.sub_def, Prod.add_def] at h0 h1 h2
      left
      refine ⟨?_, by change RhombIn k (x, y) 0; rw [rhombIn_zero_iff]; omega⟩
      change RhombIn k (x, y) 5
      refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
      · simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, add_zero]; omega
      · rw [show (5 + 1 : ZMod 6) = 0 by decide]
        simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero]; omega
      · rw [show (5 - 1 : ZMod 6) = 4 by decide]
        simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
    · simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.sub_def, Prod.add_def, sub_zero, add_zero]
        at h0 h1 h2
      right
      refine ⟨?_, ?_⟩
      · change RhombIn k (x, y) 4
        refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
        · simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
        · rw [show (4 + 1 : ZMod 6) = 5 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, add_zero]; omega
        · rw [show (4 - 1 : ZMod 6) = 3 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, add_zero]; omega
      · change RhombIn k (x, y) 3
        refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
        · simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, add_zero]; omega
        · rw [show (3 + 1 : ZMod 6) = 4 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
        · rw [show (3 - 1 : ZMod 6) = 2 by decide]
          simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero]; omega
  rcases hside with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
  · have h1' := hf v (m + 1) hr1
    have h2' := hf v (m + 2) hr2
    unfold slack at h1' h2'
    rw [show m + 1 + 1 = m + 2 by ring, show m + 1 - 1 = m by ring] at h1'
    rw [show m + 2 + 1 = m + 3 by ring, show m + 2 - 1 = m + 1 by ring, u_neg] at h2'
    have hsub : v + -u m = v - u m := by rw [sub_eq_add_neg]
    rw [hsub] at h2'
    linarith
  · have h1' := hf v (m - 1) hr1
    have h2' := hf v (m - 2) hr2
    unfold slack at h1' h2'
    have hm2 : m - 2 - 1 = m + 3 := by
      have : (-3 : ZMod 6) = 3 := by decide
      calc m - 2 - 1 = m + (-3 : ZMod 6) := by ring
        _ = m + 3 := by rw [this]
    rw [show m - 1 + 1 = m by ring, show m - 1 - 1 = m - 2 by ring] at h1'
    rw [show m - 2 + 1 = m - 1 by ring, hm2, u_neg] at h2'
    have hsub : v + -u m = v - u m := by rw [sub_eq_add_neg]
    rw [hsub] at h2'
    linarith

/-- Cross-difference monotonicity for a convex hive on a unit parallelogram spanned by `u m`
and `u (m + 1)`. -/
private theorem convexHive_cross_step {k : ℕ} {f : Vtx → ℤ} (hf : IsConvexHive k f)
    {p : Vtx} {m : ZMod 6}
    (hp : p ∈ Tri k) (hp1 : p + u m ∈ Tri k) (hp2 : p + u (m + 1) ∈ Tri k)
    (hp12 : p + u m + u (m + 1) ∈ Tri k) :
    f (p + u (m + 1)) - f p ≤ f (p + u m + u (m + 1)) - f (p + u m) := by
  have hrh : RhombIn k (p + u m) (m + 2) := by
    refine ⟨hp1, ?_, ?_, ?_⟩
    · have : p + u m + u (m + 2) = p + u (m + 1) := by rw [add_assoc, u_add]
      rwa [this]
    · have : p + u m + u (m + 2 + 1) = p := by
        rw [show m + 2 + 1 = m + 3 by ring, u_neg, add_neg_cancel_right]
      rwa [this]
    · have : p + u m + u (m + 2 - 1) = p + u m + u (m + 1) := by
        rw [show m + 2 - 1 = m + 1 by ring]
      rwa [this]
  have hs := hf (p + u m) (m + 2) hrh
  unfold slack at hs
  have e1 : p + u m + u (m + 2) = p + u (m + 1) := by rw [add_assoc, u_add]
  have e2 : p + u m + u (m + 2 + 1) = p := by
    rw [show m + 2 + 1 = m + 3 by ring, u_neg, add_neg_cancel_right]
  have e3 : p + u m + u (m + 2 - 1) = p + u m + u (m + 1) := by
    rw [show m + 2 - 1 = m + 1 by ring]
  rw [e1, e2, e3] at hs
  linarith

/-- Walking `c` steps in direction `u m` from a point where the first step is nonnegative
never decreases a convex hive `f`. -/
private theorem convexHive_walk_nonneg {k : ℕ} {f : Vtx → ℤ} (hf : IsConvexHive k f)
    {p : Vtx} {m : ZMod 6} (c : ℕ)
    (hin : ∀ s ≤ c, p + (s : ℤ) • u m ∈ Tri k)
    (hstep : 0 < c → f p ≤ f (p + u m)) :
    f p ≤ f (p + (c : ℤ) • u m) := by
  have hmono : ∀ s < c, f (p + (s : ℤ) • u m) ≤ f (p + ((s + 1 : ℕ) : ℤ) • u m) := by
    intro s
    induction s with
    | zero =>
      intro hc
      simpa using hstep hc
    | succ s ih =>
      intro hsc
      have hprev := ih (by omega)
      have h0 : (p + ((s + 1 : ℕ) : ℤ) • u m) - u m ∈ Tri k := by
        have : (p + ((s + 1 : ℕ) : ℤ) • u m) - u m = p + (s : ℤ) • u m := by
          push_cast; rw [add_smul, one_smul, ← add_assoc, add_sub_cancel_right]
        rw [this]; exact hin s (by omega)
      have h1 : p + ((s + 1 : ℕ) : ℤ) • u m ∈ Tri k := hin (s + 1) (by omega)
      have h2 : (p + ((s + 1 : ℕ) : ℤ) • u m) + u m ∈ Tri k := by
        have : (p + ((s + 1 : ℕ) : ℤ) • u m) + u m = p + ((s + 2 : ℕ) : ℤ) • u m := by
          push_cast; rw [add_smul, add_smul, one_smul]; abel
        rw [this]; exact hin (s + 2) (by omega)
      have hline := convexHive_line_step hf h0 h1 h2
      have heq0 : (p + ((s + 1 : ℕ) : ℤ) • u m) - u m = p + (s : ℤ) • u m := by
        push_cast; rw [add_smul, one_smul, ← add_assoc, add_sub_cancel_right]
      have heq2 : (p + ((s + 1 : ℕ) : ℤ) • u m) + u m = p + ((s + 2 : ℕ) : ℤ) • u m := by
        push_cast; rw [add_smul, add_smul, one_smul]; abel
      rw [heq0, heq2] at hline
      linarith
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 := ih (fun s hs => hin s (by omega)) (fun hc => hstep (by omega))
      (fun s hs => hmono s (by omega))
    exact h1.trans (hmono c (Nat.lt_succ_self c))

/-- Every two vertices `q, q' ∈ Tri k` are spanned by a parallelogram `q + s • u m + t • u (m + 1)`
contained in `Tri k`. -/
private theorem tri_cone_decomp {k : ℕ} {q q' : Vtx} (hq : q ∈ Tri k) (hq' : q' ∈ Tri k) :
    ∃ (m : ZMod 6) (c₁ c₂ : ℕ),
      q' = q + (c₁ : ℤ) • u m + (c₂ : ℤ) • u (m + 1) ∧
      ∀ s ≤ c₁, ∀ t ≤ c₂, q + (s : ℤ) • u m + (t : ℤ) • u (m + 1) ∈ Tri k := by
  rcases q with ⟨x, y⟩; rcases q' with ⟨x', y'⟩
  simp only [Tri, Set.mem_ofPred_eq] at hq hq'
  by_cases h1 : x ≤ x' ∧ y ≤ y'
  · by_cases h1a : x' - x ≤ y' - y
    · refine ⟨0, (y' - y - (x' - x)).toNat, (x' - x).toNat, ?_, ?_⟩
      · simp only [u_zero, u_one, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
          add_zero, zero_add]
        ext <;> dsimp <;> omega
      · intro s hs t ht
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.smul_mk, Prod.add_def,
          smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
        omega
    · refine ⟨1, (y' - y).toNat, (x' - x - (y' - y)).toNat, ?_, ?_⟩
      · change (x', y') = (x, y) + ((y' - y).toNat : ℤ) • u 1 +
          ((x' - x - (y' - y)).toNat : ℤ) • u 2
        simp only [u_one, u_two, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
          add_zero]
        ext <;> dsimp <;> omega
      · intro s hs t ht
        change (x, y) + (s : ℤ) • u 1 + (t : ℤ) • u 2 ∈ Tri k
        simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.smul_mk, Prod.add_def,
          smul_eq_mul, mul_zero, mul_one, add_zero]
        omega
  · by_cases h2 : x ≤ x' ∧ y' ≤ y
    · refine ⟨2, (x' - x).toNat, (y - y').toNat, ?_, ?_⟩
      · change (x', y') = (x, y) + ((x' - x).toNat : ℤ) • u 2 + ((y - y').toNat : ℤ) • u 3
        simp only [u_two, u_three, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
          mul_neg, add_zero]
        ext <;> dsimp <;> omega
      · intro s hs t ht
        change (x, y) + (s : ℤ) • u 2 + (t : ℤ) • u 3 ∈ Tri k
        simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.smul_mk, Prod.add_def,
          smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
        omega
    · by_cases h3 : x' ≤ x ∧ y' ≤ y
      · by_cases h3a : x - x' ≤ y - y'
        · refine ⟨3, (y - y' - (x - x')).toNat, (x - x').toNat, ?_, ?_⟩
          · change (x', y') = (x, y) + ((y - y' - (x - x')).toNat : ℤ) • u 3 +
              ((x - x').toNat : ℤ) • u 4
            simp only [u_three, u_four, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero,
              mul_one, mul_neg, add_zero]
            ext <;> dsimp <;> omega
          · intro s hs t ht
            change (x, y) + (s : ℤ) • u 3 + (t : ℤ) • u 4 ∈ Tri k
            simp only [Tri, Set.mem_ofPred_eq, u_three, u_four, Prod.smul_mk, Prod.add_def,
              smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
            omega
        · refine ⟨4, (y - y').toNat, (x - x' - (y - y')).toNat, ?_, ?_⟩
          · change (x', y') = (x, y) + ((y - y').toNat : ℤ) • u 4 +
              ((x - x' - (y - y')).toNat : ℤ) • u 5
            simp only [u_four, u_five, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero,
              mul_one, mul_neg, add_zero]
            ext <;> dsimp <;> omega
          · intro s hs t ht
            change (x, y) + (s : ℤ) • u 4 + (t : ℤ) • u 5 ∈ Tri k
            simp only [Tri, Set.mem_ofPred_eq, u_four, u_five, Prod.smul_mk, Prod.add_def,
              smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
            omega
      · refine ⟨5, (x - x').toNat, (y' - y).toNat, ?_, ?_⟩
        · change (x', y') = (x, y) + ((x - x').toNat : ℤ) • u 5 + ((y' - y).toNat : ℤ) • u 0
          simp only [u_five, u_zero, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
            mul_neg, add_zero]
          ext <;> dsimp <;> omega
        · intro s hs t ht
          change (x, y) + (s : ℤ) • u 5 + (t : ℤ) • u 0 ∈ Tri k
          simp only [Tri, Set.mem_ofPred_eq, u_five, u_zero, Prod.smul_mk, Prod.add_def,
            smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
          omega

/-- **Local-to-global minimality for convex hives**: if `q ∈ Tri k` is a local minimum of a
convex hive `f` among its `TriGrid` neighbors in `Tri k`, then `q` is a global minimum of `f` on
`Tri k`. -/
theorem localMin_implies_globalMin {k : ℕ} {f : Vtx → ℤ} (hf : IsConvexHive k f)
    {q : Vtx} (hq : q ∈ Tri k)
    (hloc : ∀ m : ZMod 6, q + u m ∈ Tri k → f q ≤ f (q + u m))
    {q' : Vtx} (hq' : q' ∈ Tri k) :
    f q ≤ f q' := by
  -- Express `q' - q = c₁ • u m + c₂ • u (m + 1)` with the whole parallelogram inside `Tri k`.
  have hpara : ∃ (m : ZMod 6) (c₁ c₂ : ℕ),
      q' = q + (c₁ : ℤ) • u m + (c₂ : ℤ) • u (m + 1) ∧
      ∀ s ≤ c₁, ∀ t ≤ c₂, q + (s : ℤ) • u m + (t : ℤ) • u (m + 1) ∈ Tri k := by
    rcases q with ⟨x, y⟩; rcases q' with ⟨x', y'⟩
    simp only [Tri, Set.mem_ofPred_eq] at hq hq'
    by_cases h1 : x ≤ x' ∧ y ≤ y'
    · by_cases h1a : x' - x ≤ y' - y
      · refine ⟨0, (y' - y - (x' - x)).toNat, (x' - x).toNat, ?_, ?_⟩
        · simp only [u_zero, u_one, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
            add_zero, zero_add]
          ext <;> dsimp <;> omega
        · intro s hs t ht
          simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.smul_mk, Prod.add_def,
            smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
          omega
      · refine ⟨1, (y' - y).toNat, (x' - x - (y' - y)).toNat, ?_, ?_⟩
        · change (x', y') = (x, y) + ((y' - y).toNat : ℤ) • u 1 +
            ((x' - x - (y' - y)).toNat : ℤ) • u 2
          simp only [u_one, u_two, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
            add_zero]
          ext <;> dsimp <;> omega
        · intro s hs t ht
          change (x, y) + (s : ℤ) • u 1 + (t : ℤ) • u 2 ∈ Tri k
          simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.smul_mk, Prod.add_def,
            smul_eq_mul, mul_zero, mul_one, add_zero]
          omega
    · by_cases h2 : x ≤ x' ∧ y' ≤ y
      · refine ⟨2, (x' - x).toNat, (y - y').toNat, ?_, ?_⟩
        · change (x', y') = (x, y) + ((x' - x).toNat : ℤ) • u 2 + ((y - y').toNat : ℤ) • u 3
          simp only [u_two, u_three, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero, mul_one,
            mul_neg, add_zero]
          ext <;> dsimp <;> omega
        · intro s hs t ht
          change (x, y) + (s : ℤ) • u 2 + (t : ℤ) • u 3 ∈ Tri k
          simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.smul_mk, Prod.add_def,
            smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
          omega
      · by_cases h3 : x' ≤ x ∧ y' ≤ y
        · by_cases h3a : x - x' ≤ y - y'
          · refine ⟨3, (y - y' - (x - x')).toNat, (x - x').toNat, ?_, ?_⟩
            · change (x', y') = (x, y) + ((y - y' - (x - x')).toNat : ℤ) • u 3 +
                ((x - x').toNat : ℤ) • u 4
              simp only [u_three, u_four, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero,
                mul_one, mul_neg, add_zero]
              ext <;> dsimp <;> omega
            · intro s hs t ht
              change (x, y) + (s : ℤ) • u 3 + (t : ℤ) • u 4 ∈ Tri k
              simp only [Tri, Set.mem_ofPred_eq, u_three, u_four, Prod.smul_mk, Prod.add_def,
                smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
              omega
          · refine ⟨4, (y - y').toNat, (x - x' - (y - y')).toNat, ?_, ?_⟩
            · change (x', y') = (x, y) + ((y - y').toNat : ℤ) • u 4 +
                ((x - x' - (y - y')).toNat : ℤ) • u 5
              simp only [u_four, u_five, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero,
                mul_one, mul_neg, add_zero]
              ext <;> dsimp <;> omega
            · intro s hs t ht
              change (x, y) + (s : ℤ) • u 4 + (t : ℤ) • u 5 ∈ Tri k
              simp only [Tri, Set.mem_ofPred_eq, u_four, u_five, Prod.smul_mk, Prod.add_def,
                smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
              omega
        · -- Remaining case: x' ≤ x ∧ y ≤ y'
          refine ⟨5, (x - x').toNat, (y' - y).toNat, ?_, ?_⟩
          · change (x', y') = (x, y) + ((x - x').toNat : ℤ) • u 5 + ((y' - y).toNat : ℤ) • u 0
            simp only [u_five, u_zero, Prod.smul_mk, Prod.add_def, smul_eq_mul, mul_zero,
              mul_one, mul_neg, add_zero]
            ext <;> dsimp <;> omega
          · intro s hs t ht
            change (x, y) + (s : ℤ) • u 5 + (t : ℤ) • u 0 ∈ Tri k
            simp only [Tri, Set.mem_ofPred_eq, u_five, u_zero, Prod.smul_mk, Prod.add_def,
              smul_eq_mul, mul_zero, mul_one, mul_neg, add_zero]
            omega
  rcases hpara with ⟨m, c₁, c₂, rfl, hin⟩
  -- Step 1: Walk `c₁` steps along `u m`.
  have hwalk1 : f q ≤ f (q + (c₁ : ℤ) • u m) :=
    convexHive_walk_nonneg hf c₁ (fun s hs => by simpa using hin s hs 0 (Nat.zero_le _))
      (fun hc => hloc m (by simpa using hin 1 hc 0 (Nat.zero_le _)))
  -- Step 2: By cross-step monotonicity, the first `u (m + 1)` step at `q + c₁ • u m` is ≥ 0.
  have hfirst2 : 0 < c₂ → f (q + (c₁ : ℤ) • u m) ≤ f (q + (c₁ : ℤ) • u m + u (m + 1)) := by
    intro hc2
    have hind : ∀ s ≤ c₁, f (q + (s : ℤ) • u m) ≤ f (q + (s : ℤ) • u m + u (m + 1)) := by
      intro s
      induction s with
      | zero =>
        intro _
        simpa using hloc (m + 1) (by simpa using hin 0 (Nat.zero_le _) 1 hc2)
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        have hcross := convexHive_cross_step hf (m := m) (p := q + (s : ℤ) • u m)
          (by simpa using hin s (by omega) 0 (Nat.zero_le _))
          (by
            have heq : q + (s : ℤ) • u m + u m = q + ((s + 1 : ℕ) : ℤ) • u m := by
              push_cast; rw [add_smul, one_smul, add_assoc]
            rw [heq]; simpa using hin (s + 1) hs 0 (Nat.zero_le _))
          (by simpa using hin s (by omega) 1 hc2)
          (by
            have heq : q + (s : ℤ) • u m + u m + u (m + 1) =
                q + ((s + 1 : ℕ) : ℤ) • u m + u (m + 1) := by
              push_cast; rw [add_smul, one_smul]; abel
            rw [heq]; simpa using hin (s + 1) hs 1 hc2)
        have heq : q + (s : ℤ) • u m + u m = q + ((s + 1 : ℕ) : ℤ) • u m := by
          push_cast; rw [add_smul, one_smul, add_assoc]
        rw [heq] at hcross
        linarith
    exact hind c₁ le_rfl
  -- Step 3: Walk `c₂` steps along `u (m + 1)` from `q + c₁ • u m`.
  have hwalk2 : f (q + (c₁ : ℤ) • u m) ≤ f (q + (c₁ : ℤ) • u m + (c₂ : ℤ) • u (m + 1)) :=
    convexHive_walk_nonneg hf c₂ (fun t ht => hin c₁ le_rfl t ht) hfirst2
  exact hwalk1.trans hwalk2

/-! ### The discrete Legendre region `InRegion` and uniqueness -/

/-- `(q, r)` belongs to the Legendre region of a convex hive `g` if `q ∈ Tri k`, `r ∈ Tri m`,
and `q` minimizes `q' ↦ g q' - legendrePair r q'` over `Tri k`. -/
def InRegion (k m : ℕ) (g : Vtx → ℤ) (q r : Vtx) : Prop :=
  q ∈ Tri k ∧ r ∈ Tri m ∧ ∀ q' ∈ Tri k, g q - legendrePair r q ≤ g q' - legendrePair r q'

/-- Characterization of `InRegion` by its six local neighbor inequalities for any convex hive. -/
theorem inRegion_iff_local {k m : ℕ} {g : Vtx → ℤ} (hg : IsConvexHive k g) {q r : Vtx} :
    InRegion k m g q r ↔
      q ∈ Tri k ∧ r ∈ Tri m ∧
      ∀ d : ZMod 6, q + u d ∈ Tri k → legendrePair r (u d) ≤ g (q + u d) - g q := by
  constructor
  · rintro ⟨hq, hr, hmin⟩
    refine ⟨hq, hr, fun d hd => ?_⟩
    have h := hmin (q + u d) hd
    rw [legendrePair_add_right] at h
    linarith
  · rintro ⟨hq, hr, hloc⟩
    refine ⟨hq, hr, fun q' hq' => ?_⟩
    have hconv : IsConvexHive k (fun x => g x - legendrePair r x) := by
      intro p d hrd
      rw [slack_sub_legendrePair]
      exact hg p d hrd
    refine localMin_implies_globalMin hconv hq (fun d hd => ?_) hq'
    rw [legendrePair_add_right]
    linarith [hloc d hd]

/-- **Uniqueness of the Legendre split**: for fixed `v = q + r`, at most one `q` satisfies
`InRegion k m g q (v - q)`. -/
theorem inRegion_unique {k m : ℕ} {g : Vtx → ℤ} {v q₁ q₂ : Vtx}
    (h1 : InRegion k m g q₁ (v - q₁)) (h2 : InRegion k m g q₂ (v - q₂)) :
    q₁ = q₂ := by
  have i1 := h1.2.2 q₂ h2.1
  have i2 := h2.2.2 q₁ h1.1
  have hsum : legendrePair (q₁ - q₂) (q₁ - q₂) ≤ 0 := by
    rw [legendrePair_sub_left, legendrePair_sub_right, legendrePair_sub_right]
    have e1 : legendrePair (v - q₁) q₁ - legendrePair (v - q₁) q₂ =
        legendrePair v q₁ - legendrePair v q₂ - legendrePair q₁ q₁ + legendrePair q₁ q₂ := by
      rw [legendrePair_sub_left, legendrePair_sub_left]; ring
    have e2 : legendrePair (v - q₂) q₂ - legendrePair (v - q₂) q₁ =
        legendrePair v q₂ - legendrePair v q₁ - legendrePair q₂ q₂ + legendrePair q₂ q₁ := by
      rw [legendrePair_sub_left, legendrePair_sub_left]; ring
    linarith
  have h0 := legendrePair_self_eq_zero_of_le_zero hsum
  exact sub_eq_zero.mp h0

/-! ### Edge increment bounds on a `ConvexHive` -/

/-- Every edge increment of `g : ConvexHive k α β γ` in directions `0, 1, 2` is nonnegative. -/
theorem convexHive_edge_nonneg {k : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    {p : Vtx} {d : Fin 3} (hp : EdgeIn k p d) :
    0 ≤ g.1 (p + u (dirZMod d)) - g.1 p := by
  -- Pass through `h := revHeight k g.1 : IntHive k β α γ` and its LR array.
  let h : IntHive k β α γ := (intHiveEquivConvexHive k α β γ).symm g
  have hrev : revHeight k h.1 = g.1 := by
    have := (intHiveEquivConvexHive k α β γ).apply_symm_apply g
    exact congrArg Subtype.val this
  let a := (lrArrayEquivIntHive k γ.rowLen β.rowLen α.rowLen).symm h
  have ha : hiveOfArray k α.rowLen a.val = h.1 := by
    have := (lrArrayEquivIntHive k γ.rowLen β.rowLen α.rowLen).apply_symm_apply h
    exact congrArg Subtype.val this
  have hnonneg : ∀ q : Vtx, ∀ e : Fin 3, EdgeIn k q e →
      0 ≤ h.1 (q + u (dirZMod e)) - h.1 q := by
    intro q e hqe
    rcases q with ⟨j, i⟩
    rw [← ha]
    match e with
    | ⟨0, _⟩ =>
      change EdgeIn k (j, i) 0 at hqe; rw [edgeIn_zero_iff] at hqe
      have h1 : (j, i) = ((j.toNat : ℤ), (i.toNat : ℤ)) := by ext <;> dsimp <;> omega
      rw [h1, dirZMod, u_zero, Prod.add_def, add_zero,
        show ((i.toNat : ℤ) + 1) = ((i.toNat + 1 : ℕ) : ℤ) by push_cast; ring,
        hiveOfArray_vert (by omega) (by omega)]
      exact add_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun t _ => a.property.nonneg _ _)
    | ⟨2, _⟩ =>
      change EdgeIn k (j, i) 2 at hqe; rw [edgeIn_two_iff] at hqe
      have h1 : (j, i) = ((j.toNat : ℤ), (i.toNat : ℤ)) := by ext <;> dsimp <;> omega
      rw [h1, dirZMod, u_two, Prod.add_def, add_zero,
        show ((j.toNat : ℤ) + 1) = ((j.toNat + 1 : ℕ) : ℤ) by push_cast; ring,
        hiveOfArray_horiz (by omega) (by omega)]
      exact sum_nonneg fun t _ => a.property.nonneg _ _
    | ⟨1, _⟩ =>
      change EdgeIn k (j, i) 1 at hqe; rw [edgeIn_one_iff] at hqe
      have h1 : (j, i) = ((j.toNat : ℤ), (i.toNat : ℤ)) := by ext <;> dsimp <;> omega
      rw [h1, dirZMod, u_one, Prod.add_def,
        show ((j.toNat : ℤ) + 1) = ((j.toNat + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((i.toNat : ℤ) + 1) = ((i.toNat + 1 : ℕ) : ℤ) by push_cast; ring]
      have hv := hiveOfArray_vert (n := k) (nu := α.rowLen) (a := a.val)
        (j := j.toNat) (i := i.toNat) (by omega) (by omega)
      have hh := hiveOfArray_horiz (n := k) (nu := α.rowLen) (a := a.val)
        (j := j.toNat) (i := i.toNat + 1) (by omega) (by omega)
      have hvn : (0 : ℤ) ≤ (α.rowLen i.toNat : ℤ) + ∑ q ∈ range j.toNat, a.val i.toNat q :=
        add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => a.property.nonneg _ _)
      have hhn : (0 : ℤ) ≤ ∑ p ∈ range (i.toNat + 1), a.val p j.toNat :=
        sum_nonneg fun _ _ => a.property.nonneg _ _
      linarith
  rw [← hrev]
  simp only [revHeight, hp.1, hp.2, ite_true]
  rcases p with ⟨x, y⟩
  match d with
  | ⟨0, _⟩ =>
    change EdgeIn k (x, y) 0 at hp; rw [edgeIn_zero_iff] at hp
    have he : EdgeIn k ((k : ℤ) - (y + 1), (k : ℤ) - x) 2 := by rw [edgeIn_two_iff]; omega
    have h0 := hnonneg _ 2 he
    simp only [dirZMod, u_zero, u_two, triRev, Prod.add_def, add_zero] at h0 ⊢
    rw [show (k : ℤ) - (y + 1) + 1 = (k : ℤ) - y by ring] at h0
    linarith
  | ⟨1, _⟩ =>
    change EdgeIn k (x, y) 1 at hp; rw [edgeIn_one_iff] at hp
    have he : EdgeIn k ((k : ℤ) - (y + 1), (k : ℤ) - (x + 1)) 1 := by rw [edgeIn_one_iff]; omega
    have h0 := hnonneg _ 1 he
    simp only [dirZMod, u_one, triRev, Prod.add_def] at h0 ⊢
    rw [show (k : ℤ) - (y + 1) + 1 = (k : ℤ) - y by ring,
      show (k : ℤ) - (x + 1) + 1 = (k : ℤ) - x by ring] at h0
    linarith
  | ⟨2, _⟩ =>
    change EdgeIn k (x, y) 2 at hp; rw [edgeIn_two_iff] at hp
    have he : EdgeIn k ((k : ℤ) - y, (k : ℤ) - (x + 1)) 0 := by rw [edgeIn_zero_iff]; omega
    have h0 := hnonneg _ 0 he
    simp only [dirZMod, u_zero, u_two, triRev, Prod.add_def, add_zero] at h0 ⊢
    rw [show (k : ℤ) - (x + 1) + 1 = (k : ℤ) - x by ring] at h0
    linarith

/-- Every edge increment of `g : ConvexHive k α β γ` in directions `0, 1, 2` is bounded above by
`m` whenever all parts of `α, β, γ` are at most `m`. -/
theorem convexHive_edge_le {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m)
    {p : Vtx} {d : Fin 3} (hp : EdgeIn k p d) :
    g.1 (p + u (dirZMod d)) - g.1 p ≤ (m : ℤ) := by
  rcases p with ⟨x, y⟩
  match d with
  | ⟨0, _⟩ =>
    change EdgeIn k (x, y) 0 at hp; rw [edgeIn_zero_iff] at hp
    -- Vertical increment decreases as x increases (by slack _ 1 ≤ 0).
    have hdec : ∀ s : ℕ, (s : ℤ) ≤ y →
        g.1 ((s : ℤ), y + 1) - g.1 ((s : ℤ), y) ≤ g.1 (0, y + 1) - g.1 (0, y) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        have hrh : RhombIn k ((s : ℤ), y) 1 := by rw [rhombIn_one_iff]; omega
        have hsl := g.2.1 _ 1 hrh
        rw [slack_one_apply] at hsl
        push_cast
        linarith
    have hle := hdec x.toNat (by omega)
    rw [show (x.toNat : ℤ) = x by omega] at hle
    have hy1 := g.2.2.left (y.toNat + 1) (by omega)
    have hy0 := g.2.2.left y.toNat (by omega)
    have hy : (y.toNat : ℤ) = y := by omega
    have hy' : ((y.toNat + 1 : ℕ) : ℤ) = y + 1 := by push_cast; omega
    rw [hy'] at hy1; rw [hy] at hy0
    have hbdry : g.1 (0, y + 1) - g.1 (0, y) = (β.rowLen (k - 1 - y.toNat) : ℤ) := by
      rw [hy1, hy0, sum_range_succ]; ring
    have hpart : (β.rowLen (k - 1 - y.toNat) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hβ _
    simp only [dirZMod, u_zero, Prod.add_def, add_zero]
    linarith
  | ⟨1, _⟩ =>
    change EdgeIn k (x, y) 1 at hp; rw [edgeIn_one_iff] at hp
    -- Diagonal increment increases in x (slack _ 0 ≤ 0) and increases in y (slack _ 2 ≤ 0).
    have hincx : ∀ s : ℕ, x + (s : ℤ) ≤ y →
        g.1 (x + 1, y + 1) - g.1 (x, y) ≤ g.1 (x + s + 1, y + 1) - g.1 (x + s, y) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        have hrh : RhombIn k (x + (s : ℤ) + 1, y) 0 := by rw [rhombIn_zero_iff]; omega
        have hsl := g.2.1 _ 0 hrh
        rw [slack_zero_apply] at hsl
        rw [show x + (s : ℤ) + 1 - 1 = x + s by ring,
          show x + (s : ℤ) + 1 + 1 = x + ((s + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at hsl
        have hcast : x + (s : ℤ) + 1 = x + ((s + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcast] at hprev hsl
        linarith
    have h1 := hincx (y - x).toNat (by omega)
    rw [show x + ((y - x).toNat : ℤ) = y by omega] at h1
    -- At the diagonal `(y, y)`, the increment is `γ.rowLen (k - 1 - y) ≤ m`.
    have hy1 := g.2.2.diag (y.toNat + 1) (by omega)
    have hy0 := g.2.2.diag y.toNat (by omega)
    have hy : (y.toNat : ℤ) = y := by omega
    have hy' : ((y.toNat + 1 : ℕ) : ℤ) = y + 1 := by push_cast; omega
    rw [hy'] at hy1; rw [hy] at hy0
    have hbdry : g.1 (y + 1, y + 1) - g.1 (y, y) = (γ.rowLen (k - 1 - y.toNat) : ℤ) := by
      rw [hy1, hy0, sum_range_succ]; ring
    have hpart : (γ.rowLen (k - 1 - y.toNat) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hγ _
    simp only [dirZMod, u_one, Prod.add_def]
    linarith
  | ⟨2, _⟩ =>
    change EdgeIn k (x, y) 2 at hp; rw [edgeIn_two_iff] at hp
    -- Horizontal increment decreases in y (by slack _ 1 ≤ 0).
    have hdecy : ∀ s : ℕ, x + 1 + (s : ℤ) ≤ (k : ℤ) →
        g.1 (x + 1, x + 1 + s) - g.1 (x, x + 1 + s) ≤ g.1 (x + 1, x + 1) - g.1 (x, x + 1) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have hprev := ih (by omega)
        have hrh : RhombIn k (x, x + 1 + (s : ℤ)) 1 := by rw [rhombIn_one_iff]; omega
        have hsl := g.2.1 _ 1 hrh
        rw [slack_one_apply] at hsl
        rw [show x + 1 + (s : ℤ) + 1 = x + 1 + ((s + 1 : ℕ) : ℤ) by push_cast; ring] at hsl
        linarith
    have h1 := hdecy (y - (x + 1)).toNat (by omega)
    rw [show x + 1 + ((y - (x + 1)).toNat : ℤ) = y by omega] at h1
    have hv0 : 0 ≤ g.1 (x, x + 1) - g.1 (x, x) := by
      have := convexHive_edge_nonneg g (p := (x, x)) (d := 0) (by rw [edgeIn_zero_iff]; omega)
      simpa [dirZMod, u_zero] using this
    have hx1 := g.2.2.diag (x.toNat + 1) (by omega)
    have hx0 := g.2.2.diag x.toNat (by omega)
    have hx : (x.toNat : ℤ) = x := by omega
    have hx' : ((x.toNat + 1 : ℕ) : ℤ) = x + 1 := by push_cast; omega
    rw [hx'] at hx1; rw [hx] at hx0
    have hbdry : g.1 (x + 1, x + 1) - g.1 (x, x) = (γ.rowLen (k - 1 - x.toNat) : ℤ) := by
      rw [hx1, hx0, sum_range_succ]; ring
    have hpart : (γ.rowLen (k - 1 - x.toNat) : ℤ) ≤ (m : ℤ) := by exact_mod_cast hγ _
    simp only [dirZMod, u_two, Prod.add_def, add_zero]
    linarith

/-! ### The three 1-step transition lemmas for `InRegion` -/

/-- The `1`-contraction step vector `w1 d l` on an edge of direction `d` with label `l`. -/
def w1 (d : Fin 3) : PuzzleLabel → Vtx
  | .zero => 0
  | .one  => u (dirZMod d)
  | .ten  => u (dirZMod d + 1)

/-- The `0`-contraction step vector `w0 d l = u d - w1 d l`. -/
def w0 (d : Fin 3) : PuzzleLabel → Vtx
  | .zero => u (dirZMod d)
  | .one  => 0
  | .ten  => u (dirZMod d - 1)

/-- `w1 d l + w0 d l = u d` for every direction `d` and label `l`. -/
theorem w1_add_w0 (d : Fin 3) (l : PuzzleLabel) : w1 d l + w0 d l = u (dirZMod d) := by
  cases l
  · simp [w1, w0]
  · simp [w1, w0]
  · simp only [w1, w0]
    rw [add_comm]
    have h := u_add (dirZMod d - 1)
    rwa [show dirZMod d - 1 + 2 = dirZMod d + 1 by ring,
      show dirZMod d - 1 + 1 = dirZMod d by ring] at h

/-- `w1 d` is injective on `PuzzleLabel` for every direction `d : Fin 3`. -/
theorem w1_injective (d : Fin 3) : Function.Injective (w1 d) := by
  intro l₁ l₂ h
  match d with
  | ⟨0, _⟩ => cases l₁ <;> cases l₂ <;> first | rfl | exact False.elim ((by decide : w1 0 _ ≠ w1 0 _) h)
  | ⟨1, _⟩ => cases l₁ <;> cases l₂ <;> first | rfl | exact False.elim ((by decide : w1 1 _ ≠ w1 1 _) h)
  | ⟨2, _⟩ => cases l₁ <;> cases l₂ <;> first | rfl | exact False.elim ((by decide : w1 2 _ ≠ w1 2 _) h)

/-- Base point: `(0, 0)` always splits as `((0, 0), (0, 0))` in `InRegion`. -/
theorem inRegion_zero {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ) :
    InRegion k m g.1 (0, 0) (0, 0) := by
  rw [inRegion_iff_local g.2.1]
  refine ⟨⟨le_rfl, le_rfl, Nat.cast_nonneg k⟩, ⟨le_rfl, le_rfl, Nat.cast_nonneg m⟩, fun d hd => ?_⟩
  rw [show legendrePair (0, 0) (u d) = 0 by simp [legendrePair]]
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
  · exact convexHive_edge_nonneg g (p := (0, 0)) (d := 0) ⟨⟨le_rfl, le_rfl, Nat.cast_nonneg k⟩, hd⟩
  · exact convexHive_edge_nonneg g (p := (0, 0)) (d := 1) ⟨⟨le_rfl, le_rfl, Nat.cast_nonneg k⟩, hd⟩
  · simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, zero_add] at hd; omega
  · simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, zero_add] at hd; omega
  · simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def, zero_add] at hd; omega
  · simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, zero_add] at hd; omega

/-- Helper: checking `InRegion` at `(q', r')` from explicit 6-direction bounds. -/
private theorem inRegion_of_six {k m : ℕ} {g : Vtx → ℤ} (hg : IsConvexHive k g)
    {q r : Vtx} (hq : q ∈ Tri k) (hr : r ∈ Tri m)
    (h0 : q + u 0 ∈ Tri k → r.2 - r.1 ≤ g (q + u 0) - g q)
    (h1 : q + u 1 ∈ Tri k → r.2 ≤ g (q + u 1) - g q)
    (h2 : q + u 2 ∈ Tri k → r.1 ≤ g (q + u 2) - g q)
    (h3 : q + u 3 ∈ Tri k → -(r.2 - r.1) ≤ g (q + u 3) - g q)
    (h4 : q + u 4 ∈ Tri k → -r.2 ≤ g (q + u 4) - g q)
    (h5 : q + u 5 ∈ Tri k → -r.1 ≤ g (q + u 5) - g q) :
    InRegion k m g q r := by
  rw [inRegion_iff_local hg]
  refine ⟨hq, hr, fun d hd => ?_⟩
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [legendrePair_u_zero]; exact h0 hd
  · rw [legendrePair_u_one]; exact h1 hd
  · rw [legendrePair_u_two]; exact h2 hd
  · rw [legendrePair_u_three]; exact h3 hd
  · rw [legendrePair_u_four]; exact h4 hd
  · rw [legendrePair_u_five]; exact h5 hd

/-- Vertical 1-step transition (`d = 0`): from `InRegion k m g.1 q r` with `q + r + u 0 ∈ Tri (k + m)`,
there is a puzzle label `l` such that `InRegion k m g.1 (q + w1 0 l) (r + w0 0 l)`. -/
theorem inRegion_step_zero {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m)
    {q r : Vtx} (hin : InRegion k m g.1 q r) (hnext : q + r + u 0 ∈ Tri (k + m)) :
    ∃ l : PuzzleLabel, InRegion k m g.1 (q + w1 0 l) (r + w0 0 l) := by
  rw [inRegion_iff_local g.2.1] at hin
  rcases hin with ⟨hq, hr, hloc⟩
  have hl0 : q + u 0 ∈ Tri k → r.2 - r.1 ≤ g.1 (q + u 0) - g.1 q := by
    intro h; simpa [legendrePair_u_zero] using hloc 0 h
  have hl1 : q + u 1 ∈ Tri k → r.2 ≤ g.1 (q + u 1) - g.1 q := by
    intro h; simpa [legendrePair_u_one] using hloc 1 h
  have hl2 : q + u 2 ∈ Tri k → r.1 ≤ g.1 (q + u 2) - g.1 q := by
    intro h; simpa [legendrePair_u_two] using hloc 2 h
  have hl3 : q + u 3 ∈ Tri k → -(r.2 - r.1) ≤ g.1 (q + u 3) - g.1 q := by
    intro h; simpa [legendrePair_u_three] using hloc 3 h
  have hl4 : q + u 4 ∈ Tri k → -r.2 ≤ g.1 (q + u 4) - g.1 q := by
    intro h; simpa [legendrePair_u_four] using hloc 4 h
  have hl5 : q + u 5 ∈ Tri k → -r.1 ≤ g.1 (q + u 5) - g.1 q := by
    intro h; simpa [legendrePair_u_five] using hloc 5 h
  -- Subcase A: `.one` when `q + u 0 ∈ Tri k` and `g (q + u 0) - g q = r.2 - r.1`.
  by_cases hA : q + u 0 ∈ Tri k ∧ g.1 (q + u 0) - g.1 q = r.2 - r.1
  · refine ⟨.one, ?_⟩
    simp only [w1, w0, dirZMod, add_zero]
    refine inRegion_of_six g.2.1 hA.1 hr ?_ ?_ ?_ ?_ ?_ ?_
    · intro h0
      have hline := convexHive_line_step g.2.1 (v := q + u 0) (m := 0)
        (by simpa using hq) hA.1 h0
      rw [add_sub_cancel_right] at hline
      linarith [hA.2]
    · intro h1
      have hq1 : q + u 1 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.add_def, add_zero] at hq h1 ⊢
        omega
      have hcr := convexHive_cross_step g.2.1 (p := q) (m := 0) hq hA.1 hq1 h1
      rw [show (0 + 1 : ZMod 6) = 1 by decide] at hcr
      linarith [hl1 hq1]
    · intro h2
      have heq : q + u 0 + u 2 = q + u 1 := by
        rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_two]
      rw [heq] at h2 ⊢
      linarith [hl1 h2, hA.2]
    · intro _
      have heq : q + u 0 + u 3 = q := by rw [add_assoc, show (3 : ZMod 6) = 0 + 3 by decide, u_neg]; simp
      rw [heq]; linarith [hA.2]
    · intro h4
      have heq : q + u 0 + u 4 = q + u 5 := by
        rcases q with ⟨x, y⟩; simp [u_zero, u_four, u_five]
      rw [heq] at h4 ⊢
      linarith [hl5 h4, hA.2]
    · intro h5
      have hq5 : q + u 5 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_five, Prod.add_def, add_zero] at hq h5 ⊢
        omega
      have hrh : RhombIn k (q + u 5) 1 := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_five, Prod.add_def, add_zero] at hq hA h5
        rw [show (x, y) + u 5 = (x + -1, y) by simp [u_five]]
        rw [rhombIn_one_iff]; omega
      have hsl := g.2.1 _ 1 hrh
      unfold slack at hsl
      have e1 : q + u 5 + u 1 = q + u 0 := by rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_five]
      have e2 : q + u 5 + u 2 = q := by rcases q with ⟨x, y⟩; simp [u_two, u_five]
      have e3 : q + u 5 + u 0 = q + u 0 + u 5 := by abel
      rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 - 1 : ZMod 6) = 0 by decide,
        e1, e2, e3] at hsl
      linarith [hl5 hq5]
  -- Subcase B: `.zero` when `r + u 0 ∈ Tri m` and `q + u 1 ∈ Tri k → r.2 + 1 ≤ g (q + u 1) - g q`.
  · by_cases hB : r + u 0 ∈ Tri m ∧ (q + u 1 ∈ Tri k → r.2 + 1 ≤ g.1 (q + u 1) - g.1 q)
    · refine ⟨.zero, ?_⟩
      simp only [w1, w0, dirZMod, add_zero]
      refine inRegion_of_six g.2.1 hq hB.1 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h0
        change (r.2 + 1) - (r.1 + 0) ≤ g.1 (q + u 0) - g.1 q
        have hne : g.1 (q + u 0) - g.1 q ≠ r.2 - r.1 := fun heq => hA ⟨h0, heq⟩
        have hge := hl0 h0
        omega
      · intro h1; change r.2 + 1 ≤ _; exact hB.2 h1
      · intro h2; change r.1 + 0 ≤ _; linarith [hl2 h2]
      · intro h3; change -((r.2 + 1) - (r.1 + 0)) ≤ _; linarith [hl3 h3]
      · intro h4; change -(r.2 + 1) ≤ _; linarith [hl4 h4]
      · intro h5; change -(r.1 + 0) ≤ _; linarith [hl5 h5]
    -- Subcase C: `.ten` (`q' = q + u 1`, `r' = r + u 5`).
    · refine ⟨.ten, ?_⟩
      simp only [w1, w0, dirZMod, zero_add, zero_sub]
      -- First show `q + u 1 ∈ Tri k` and `g (q + u 1) - g q = r.2`.
      have hq0 : q + u 0 ∈ Tri k := by
        rcases q with ⟨x, y⟩; rcases r with ⟨a, b⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero, Nat.cast_add]
          at hq hr hnext ⊢
        by_contra hlt
        have hyk : y = (k : ℤ) := by omega
        have hrm : (a, b) + u 0 ∈ Tri m := by
          simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero]; omega
        have hq1no : ¬ ((x, y) + u 1 ∈ Tri k) := by
          simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.add_def]; omega
        exact hB ⟨hrm, fun h => False.elim (hq1no h)⟩
      have hq1 : q + u 1 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.add_def, add_zero] at hq hq0 ⊢
        omega
      have hge0 : r.2 - r.1 + 1 ≤ g.1 (q + u 0) - g.1 q := by
        have hne : g.1 (q + u 0) - g.1 q ≠ r.2 - r.1 := fun heq => hA ⟨hq0, heq⟩
        have := hl0 hq0; omega
      have heq1 : g.1 (q + u 1) - g.1 q = r.2 := by
        have hge1 := hl1 hq1
        by_cases hrm : r + u 0 ∈ Tri m
        · have hnot : ¬ (r.2 + 1 ≤ g.1 (q + u 1) - g.1 q) :=
            fun h => hB ⟨hrm, fun _ => h⟩
          omega
        · have hbm : r.2 = (m : ℤ) := by
            rcases r with ⟨a, b⟩
            simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero] at hr hrm ⊢
            omega
          have hle1 := convexHive_edge_le g hβ hγ (p := q) (d := 1) ⟨hq, hq1⟩
          change g.1 (q + u 1) - g.1 q ≤ (m : ℤ) at hle1
          omega
      have hr5 : r + u 5 ∈ Tri m := by
        have hq20 : 0 ≤ g.1 (q + u 1) - g.1 (q + u 0) := by
          have heq : q + u 0 + u (dirZMod 2) = q + u 1 := by
            rcases q with ⟨x, y⟩; simp [dirZMod, u_zero, u_one, u_two]
          have := convexHive_edge_nonneg g (p := q + u 0) (d := 2) ⟨hq0, by rwa [heq]⟩
          rwa [heq] at this
        rcases r with ⟨a, b⟩
        simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, add_zero] at hr ⊢
        omega
      refine inRegion_of_six g.2.1 hq1 hr5 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h0
        change (r.2 + 0) - (r.1 + -1) ≤ g.1 (q + u 1 + u 0) - g.1 (q + u 1)
        have hrh : RhombIn k (q + u 0) 2 := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.add_def, add_zero] at hq hq0 h0
          rw [show (x, y) + u 0 = (x, y + 1) by simp [u_zero]]
          rw [rhombIn_two_iff]; omega
        have hsl := g.2.1 _ 2 hrh
        unfold slack at hsl
        have e1 : q + u 0 + u 2 = q + u 1 := by rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_two]
        have e2 : q + u 0 + u 3 = q := by rcases q with ⟨x, y⟩; simp [u_zero, u_three]
        have e3 : q + u 0 + u 1 = q + u 1 + u 0 := by abel
        rw [show (2 + 1 : ZMod 6) = 3 by decide, show (2 - 1 : ZMod 6) = 1 by decide,
          e1, e2, e3] at hsl
        linarith
      · intro h1
        change r.2 + 0 ≤ g.1 (q + u 1 + u 1) - g.1 (q + u 1)
        have hline := convexHive_line_step g.2.1 (v := q + u 1) (m := 1)
          (by simpa using hq) hq1 h1
        rw [add_sub_cancel_right] at hline
        linarith
      · intro h2
        change r.1 + -1 ≤ g.1 (q + u 1 + u 2) - g.1 (q + u 1)
        have hq2 : q + u 2 ∈ Tri k := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.add_def, add_zero] at hq h2 ⊢
          omega
        have hcr := convexHive_cross_step g.2.1 (p := q) (m := 1) hq hq1 hq2 h2
        rw [show (1 + 1 : ZMod 6) = 2 by decide] at hcr
        linarith [hl2 hq2]
      · intro h3
        change -((r.2 + 0) - (r.1 + -1)) ≤ g.1 (q + u 1 + u 3) - g.1 (q + u 1)
        have heq : q + u 1 + u 3 = q + u 2 := by
          rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
        rw [heq] at h3 ⊢
        linarith [hl2 h3]
      · intro _
        change -(r.2 + 0) ≤ g.1 (q + u 1 + u 4) - g.1 (q + u 1)
        have heq : q + u 1 + u 4 = q := by
          rcases q with ⟨x, y⟩; simp [u_one, u_four]
        rw [heq]; linarith
      · intro _
        change -(r.1 + -1) ≤ g.1 (q + u 1 + u 5) - g.1 (q + u 1)
        have heq : q + u 1 + u 5 = q + u 0 := by
          rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_five]
        rw [heq]; linarith

/-- Horizontal 1-step transition (`d = 2`): from `InRegion k m g.1 q r` with
`q + r + u 2 ∈ Tri (k + m)`, there is a puzzle label `l` such that
`InRegion k m g.1 (q + w1 2 l) (r + w0 2 l)`. -/
theorem inRegion_step_two {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m)
    {q r : Vtx} (hin : InRegion k m g.1 q r) (hnext : q + r + u 2 ∈ Tri (k + m)) :
    ∃ l : PuzzleLabel, InRegion k m g.1 (q + w1 2 l) (r + w0 2 l) := by
  rw [inRegion_iff_local g.2.1] at hin
  rcases hin with ⟨hq, hr, hloc⟩
  have hl0 : q + u 0 ∈ Tri k → r.2 - r.1 ≤ g.1 (q + u 0) - g.1 q := by
    intro h; simpa [legendrePair_u_zero] using hloc 0 h
  have hl1 : q + u 1 ∈ Tri k → r.2 ≤ g.1 (q + u 1) - g.1 q := by
    intro h; simpa [legendrePair_u_one] using hloc 1 h
  have hl2 : q + u 2 ∈ Tri k → r.1 ≤ g.1 (q + u 2) - g.1 q := by
    intro h; simpa [legendrePair_u_two] using hloc 2 h
  have hl3 : q + u 3 ∈ Tri k → -(r.2 - r.1) ≤ g.1 (q + u 3) - g.1 q := by
    intro h; simpa [legendrePair_u_three] using hloc 3 h
  have hl4 : q + u 4 ∈ Tri k → -r.2 ≤ g.1 (q + u 4) - g.1 q := by
    intro h; simpa [legendrePair_u_four] using hloc 4 h
  have hl5 : q + u 5 ∈ Tri k → -r.1 ≤ g.1 (q + u 5) - g.1 q := by
    intro h; simpa [legendrePair_u_five] using hloc 5 h
  -- Subcase A: `.one` when `q + u 2 ∈ Tri k` and `g (q + u 2) - g q = r.1`.
  by_cases hA : q + u 2 ∈ Tri k ∧ g.1 (q + u 2) - g.1 q = r.1
  · refine ⟨.one, ?_⟩
    simp only [w1, w0, dirZMod, add_zero]
    refine inRegion_of_six g.2.1 hA.1 hr ?_ ?_ ?_ ?_ ?_ ?_
    · intro h0
      have heq : q + u 2 + u 0 = q + u 1 := by
        rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_two]
      rw [heq] at h0 ⊢
      linarith [hl1 h0, hA.2]
    · intro h1
      have hq1 : q + u 1 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.add_def, add_zero] at hq h1 ⊢
        omega
      have hcr := convexHive_cross_step g.2.1 (p := q) (m := 1) hq hq1 hA.1 (by
        rw [add_right_comm]; exact h1)
      rw [show (1 + 1 : ZMod 6) = 2 by decide, add_right_comm] at hcr
      linarith [hl1 hq1]
    · intro h2
      have hline := convexHive_line_step g.2.1 (v := q + u 2) (m := 2)
        (by simpa using hq) hA.1 h2
      rw [add_sub_cancel_right] at hline
      linarith [hA.2]
    · intro h3
      have hq3 : q + u 3 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero] at hq h3 ⊢
        omega
      have hrh : RhombIn k (q + u 3) 1 := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero] at hq hA h3
        rw [show (x, y) + u 3 = (x, y + -1) by simp [u_three]]
        rw [rhombIn_one_iff]; omega
      have hsl := g.2.1 _ 1 hrh
      unfold slack at hsl
      have e1 : q + u 3 + u 1 = q + u 2 := by rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
      have e2 : q + u 3 + u 2 = q + u 2 + u 3 := by abel
      have e3 : q + u 3 + u 0 = q := by rcases q with ⟨x, y⟩; simp [u_zero, u_three]
      rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 - 1 : ZMod 6) = 0 by decide,
        e1, e2, e3] at hsl
      linarith [hl3 hq3]
    · intro h4
      have heq : q + u 2 + u 4 = q + u 3 := by
        rcases q with ⟨x, y⟩; simp [u_two, u_three, u_four]
      rw [heq] at h4 ⊢
      linarith [hl3 h4, hA.2]
    · intro _
      have heq : q + u 2 + u 5 = q := by rcases q with ⟨x, y⟩; simp [u_two, u_five]
      rw [heq]; linarith [hA.2]
  -- Subcase B: `.zero` when `r + u 2 ∈ Tri m` and `q + u 3 ∈ Tri k → g q - g (q + u 3) ≤ r.2 - r.1 - 1`.
  · by_cases hB : r + u 2 ∈ Tri m ∧
        (q + u 3 ∈ Tri k → -(r.2 - (r.1 + 1)) ≤ g.1 (q + u 3) - g.1 q)
    · refine ⟨.zero, ?_⟩
      simp only [w1, w0, dirZMod, add_zero]
      refine inRegion_of_six g.2.1 hq hB.1 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h0; change (r.2 + 0) - (r.1 + 1) ≤ _; linarith [hl0 h0]
      · intro h1; change r.2 + 0 ≤ _; linarith [hl1 h1]
      · intro h2
        change r.1 + 1 ≤ g.1 (q + u 2) - g.1 q
        have hne : g.1 (q + u 2) - g.1 q ≠ r.1 := fun heq => hA ⟨h2, heq⟩
        have := hl2 h2; omega
      · intro h3; change -((r.2 + 0) - (r.1 + 1)) ≤ _; linarith [hB.2 h3]
      · intro h4; change -(r.2 + 0) ≤ _; linarith [hl4 h4]
      · intro h5; change -(r.1 + 1) ≤ _; linarith [hl5 h5]
    -- Subcase C: `.ten` (`q' = q + u 3`, `r' = r + u 1`).
    · refine ⟨.ten, ?_⟩
      simp only [w1, w0, dirZMod]
      rw [show (2 + 1 : ZMod 6) = 3 by decide, show (2 - 1 : ZMod 6) = 1 by decide]
      have hq2 : q + u 2 ∈ Tri k := by
        rcases q with ⟨x, y⟩; rcases r with ⟨a, b⟩
        simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero, Nat.cast_add]
          at hq hr hnext ⊢
        by_contra hlt
        have hxy : x = y := by omega
        have hr2 : (a, b) + u 2 ∈ Tri m := by
          simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero]; omega
        have hq3no : ¬ ((x, y) + u 3 ∈ Tri k) := by
          simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, add_zero]; omega
        exact hB ⟨hr2, fun h => False.elim (hq3no h)⟩
      have hq3 : q + u 3 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero] at hq hq2 ⊢
        omega
      have hge2 : r.1 + 1 ≤ g.1 (q + u 2) - g.1 q := by
        have hne : g.1 (q + u 2) - g.1 q ≠ r.1 := fun heq => hA ⟨hq2, heq⟩
        have := hl2 hq2; omega
      have heq3 : g.1 q - g.1 (q + u 3) = r.2 - r.1 := by
        have hle3 : g.1 q - g.1 (q + u 3) ≤ r.2 - r.1 := by linarith [hl3 hq3]
        by_cases hr2 : r + u 2 ∈ Tri m
        · have hnot : ¬ (-(r.2 - (r.1 + 1)) ≤ g.1 (q + u 3) - g.1 q) :=
            fun h => hB ⟨hr2, fun _ => h⟩
          omega
        · have hab : r.1 = r.2 := by
            rcases r with ⟨a, b⟩
            simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero] at hr hr2 ⊢
            omega
          have hge0 : 0 ≤ g.1 q - g.1 (q + u 3) := by
            have heq : q + u 3 + u (dirZMod 0) = q := by
              rcases q with ⟨x, y⟩; simp [dirZMod, u_zero, u_three]
            have := convexHive_edge_nonneg g (p := q + u 3) (d := 0) ⟨hq3, by rwa [heq]⟩
            rwa [heq] at this
          omega
      have hr1 : r + u 1 ∈ Tri m := by
        have hdiag : g.1 (q + u 2) - g.1 (q + u 3) ≤ (m : ℤ) := by
          have heq : q + u 3 + u (dirZMod 1) = q + u 2 := by
            rcases q with ⟨x, y⟩; simp [dirZMod, u_one, u_two, u_three]
          have := convexHive_edge_le g hβ hγ (p := q + u 3) (d := 1) ⟨hq3, by rwa [heq]⟩
          rwa [heq] at this
        rcases r with ⟨a, b⟩
        simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.add_def] at hr ⊢
        omega
      refine inRegion_of_six g.2.1 hq3 hr1 ?_ ?_ ?_ ?_ ?_ ?_
      · intro _
        change (r.2 + 1) - (r.1 + 1) ≤ g.1 (q + u 3 + u 0) - g.1 (q + u 3)
        have heq : q + u 3 + u 0 = q := by rcases q with ⟨x, y⟩; simp [u_zero, u_three]
        rw [heq]; linarith
      · intro _
        change r.2 + 1 ≤ g.1 (q + u 3 + u 1) - g.1 (q + u 3)
        have heq : q + u 3 + u 1 = q + u 2 := by
          rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
        rw [heq]; linarith
      · intro h2
        change r.1 + 1 ≤ g.1 (q + u 3 + u 2) - g.1 (q + u 3)
        have hrh : RhombIn k (q + u 3) 1 := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero] at hq hq2 hq3 h2
          rw [show (x, y) + u 3 = (x, y + -1) by simp [u_three]]
          rw [rhombIn_one_iff]; omega
        have hsl := g.2.1 _ 1 hrh
        unfold slack at hsl
        have e1 : q + u 3 + u 1 = q + u 2 := by rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
        have e2 : q + u 3 + u 0 = q := by rcases q with ⟨x, y⟩; simp [u_zero, u_three]
        rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 - 1 : ZMod 6) = 0 by decide,
          e1, e2] at hsl
        linarith
      · intro h3
        change -((r.2 + 1) - (r.1 + 1)) ≤ g.1 (q + u 3 + u 3) - g.1 (q + u 3)
        have hline := convexHive_line_step g.2.1 (v := q + u 3) (m := 3)
          (by simpa using hq) hq3 h3
        rw [add_sub_cancel_right] at hline
        linarith
      · intro h4
        change -(r.2 + 1) ≤ g.1 (q + u 3 + u 4) - g.1 (q + u 3)
        have hq4 : q + u 4 ∈ Tri k := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_three, u_four, Prod.add_def, add_zero] at hq h4 ⊢
          omega
        have hcr := convexHive_cross_step g.2.1 (p := q) (m := 3) hq hq3 hq4 h4
        rw [show (3 + 1 : ZMod 6) = 4 by decide] at hcr
        linarith [hl4 hq4]
      · intro h5
        change -(r.1 + 1) ≤ g.1 (q + u 3 + u 5) - g.1 (q + u 3)
        have heq : q + u 3 + u 5 = q + u 4 := by
          rcases q with ⟨x, y⟩; simp [u_three, u_four, u_five]
        rw [heq] at h5 ⊢
        linarith [hl4 h5]

/-- Diagonal 1-step transition (`d = 1`): from `InRegion k m g.1 q r` with
`q + r + u 1 ∈ Tri (k + m)`, there is a puzzle label `l` such that
`InRegion k m g.1 (q + w1 1 l) (r + w0 1 l)`. -/
theorem inRegion_step_one {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m)
    {q r : Vtx} (hin : InRegion k m g.1 q r) (hnext : q + r + u 1 ∈ Tri (k + m)) :
    ∃ l : PuzzleLabel, InRegion k m g.1 (q + w1 1 l) (r + w0 1 l) := by
  rw [inRegion_iff_local g.2.1] at hin
  rcases hin with ⟨hq, hr, hloc⟩
  have hl0 : q + u 0 ∈ Tri k → r.2 - r.1 ≤ g.1 (q + u 0) - g.1 q := by
    intro h; simpa [legendrePair_u_zero] using hloc 0 h
  have hl1 : q + u 1 ∈ Tri k → r.2 ≤ g.1 (q + u 1) - g.1 q := by
    intro h; simpa [legendrePair_u_one] using hloc 1 h
  have hl2 : q + u 2 ∈ Tri k → r.1 ≤ g.1 (q + u 2) - g.1 q := by
    intro h; simpa [legendrePair_u_two] using hloc 2 h
  have hl3 : q + u 3 ∈ Tri k → -(r.2 - r.1) ≤ g.1 (q + u 3) - g.1 q := by
    intro h; simpa [legendrePair_u_three] using hloc 3 h
  have hl4 : q + u 4 ∈ Tri k → -r.2 ≤ g.1 (q + u 4) - g.1 q := by
    intro h; simpa [legendrePair_u_four] using hloc 4 h
  have hl5 : q + u 5 ∈ Tri k → -r.1 ≤ g.1 (q + u 5) - g.1 q := by
    intro h; simpa [legendrePair_u_five] using hloc 5 h
  -- Subcase A: `.one` when `q + u 1 ∈ Tri k` and `g (q + u 1) - g q = r.2`.
  by_cases hA : q + u 1 ∈ Tri k ∧ g.1 (q + u 1) - g.1 q = r.2
  · refine ⟨.one, ?_⟩
    simp only [w1, w0, dirZMod, add_zero]
    refine inRegion_of_six g.2.1 hA.1 hr ?_ ?_ ?_ ?_ ?_ ?_
    · intro h0
      have hq0 : q + u 0 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.add_def, add_zero] at hq h0 ⊢
        omega
      have hcr := convexHive_cross_step g.2.1 (p := q) (m := 0) hq hq0 hA.1 (by
        rw [add_right_comm]; exact h0)
      rw [show (0 + 1 : ZMod 6) = 1 by decide, add_right_comm] at hcr
      linarith [hl0 hq0]
    · intro h1
      have hline := convexHive_line_step g.2.1 (v := q + u 1) (m := 1)
        (by simpa using hq) hA.1 h1
      rw [add_sub_cancel_right] at hline
      linarith [hA.2]
    · intro h2
      have hq2 : q + u 2 ∈ Tri k := by
        rcases q with ⟨x, y⟩
        simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.add_def, add_zero] at hq h2 ⊢
        omega
      have hcr := convexHive_cross_step g.2.1 (p := q) (m := 1) hq hA.1 hq2 h2
      rw [show (1 + 1 : ZMod 6) = 2 by decide] at hcr
      linarith [hl2 hq2]
    · intro h3
      have heq : q + u 1 + u 3 = q + u 2 := by rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
      rw [heq] at h3 ⊢; linarith [hl2 h3, hA.2]
    · intro _
      have heq : q + u 1 + u 4 = q := by rcases q with ⟨x, y⟩; simp [u_one, u_four]
      rw [heq]; linarith [hA.2]
    · intro h5
      have heq : q + u 1 + u 5 = q + u 0 := by rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_five]
      rw [heq] at h5 ⊢; linarith [hl0 h5, hA.2]
  -- Subcase B: `.zero` when `r + u 1 ∈ Tri m` and `q + u 2 ∈ Tri k → r.1 + 1 ≤ g (q + u 2) - g q`.
  · have hr1 : r + u 1 ∈ Tri m := by
      rcases q with ⟨x, y⟩; rcases r with ⟨a, b⟩
      simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.add_def, Nat.cast_add] at hq hr hnext ⊢
      by_contra hlt
      have hbm : b = (m : ℤ) := by omega
      have hq1 : (x, y) + u 1 ∈ Tri k := by
        simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.add_def]; omega
      have hge1 := hl1 hq1
      have hle1 := convexHive_edge_le g hβ hγ (p := (x, y)) (d := 1) ⟨hq, hq1⟩
      change g.1 ((x, y) + u 1) - g.1 (x, y) ≤ (m : ℤ) at hle1
      exact hA ⟨hq1, by omega⟩
    by_cases hB : q + u 2 ∈ Tri k → r.1 + 1 ≤ g.1 (q + u 2) - g.1 q
    · refine ⟨.zero, ?_⟩
      simp only [w1, w0, dirZMod, add_zero]
      refine inRegion_of_six g.2.1 hq hr1 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h0; change (r.2 + 1) - (r.1 + 1) ≤ _; linarith [hl0 h0]
      · intro h1
        change r.2 + 1 ≤ g.1 (q + u 1) - g.1 q
        have hne : g.1 (q + u 1) - g.1 q ≠ r.2 := fun heq => hA ⟨h1, heq⟩
        have := hl1 h1; omega
      · intro h2; change r.1 + 1 ≤ _; exact hB h2
      · intro h3; change -((r.2 + 1) - (r.1 + 1)) ≤ _; linarith [hl3 h3]
      · intro h4; change -(r.2 + 1) ≤ _; linarith [hl4 h4]
      · intro h5; change -(r.1 + 1) ≤ _; linarith [hl5 h5]
    -- Subcase C: `.ten` (`q' = q + u 2`, `r' = r + u 0`).
    · refine ⟨.ten, ?_⟩
      simp only [w1, w0, dirZMod]
      rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 - 1 : ZMod 6) = 0 by decide]
      push Not at hB
      rcases hB with ⟨hq2, hlt2⟩
      have heq2 : g.1 (q + u 2) - g.1 q = r.1 := by have := hl2 hq2; omega
      have hr0 : r + u 0 ∈ Tri m := by
        rcases r with ⟨a, b⟩
        simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.add_def, add_zero] at hr hr1 ⊢
        omega
      have hge1 : q + u 1 ∈ Tri k → r.2 + 1 ≤ g.1 (q + u 1) - g.1 q := by
        intro hq1
        have hne : g.1 (q + u 1) - g.1 q ≠ r.2 := fun heq => hA ⟨hq1, heq⟩
        have := hl1 hq1; omega
      refine inRegion_of_six g.2.1 hq2 hr0 ?_ ?_ ?_ ?_ ?_ ?_
      · intro h0
        change (r.2 + 1) - (r.1 + 0) ≤ g.1 (q + u 2 + u 0) - g.1 (q + u 2)
        have heq : q + u 2 + u 0 = q + u 1 := by rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_two]
        rw [heq] at h0 ⊢; linarith [hge1 h0]
      · intro h1
        change r.2 + 1 ≤ g.1 (q + u 2 + u 1) - g.1 (q + u 2)
        have hq1 : q + u 1 ∈ Tri k := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.add_def, add_zero] at hq h1 ⊢
          omega
        have hcr := convexHive_cross_step g.2.1 (p := q) (m := 1) hq hq1 hq2 (by
          rw [add_right_comm]; exact h1)
        rw [show (1 + 1 : ZMod 6) = 2 by decide, add_right_comm] at hcr
        linarith [hge1 hq1]
      · intro h2
        change r.1 + 0 ≤ g.1 (q + u 2 + u 2) - g.1 (q + u 2)
        have hline := convexHive_line_step g.2.1 (v := q + u 2) (m := 2)
          (by simpa using hq) hq2 h2
        rw [add_sub_cancel_right] at hline
        linarith
      · intro h3
        change -((r.2 + 1) - (r.1 + 0)) ≤ g.1 (q + u 2 + u 3) - g.1 (q + u 2)
        have hq3 : q + u 3 ∈ Tri k := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero] at hq h3 ⊢
          omega
        have hrh : RhombIn k (q + u 3) 1 := by
          rcases q with ⟨x, y⟩
          simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero] at hq hq2 h3
          rw [show (x, y) + u 3 = (x, y + -1) by simp [u_three]]
          rw [rhombIn_one_iff]; omega
        have hsl := g.2.1 _ 1 hrh
        unfold slack at hsl
        have e1 : q + u 3 + u 1 = q + u 2 := by rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
        have e2 : q + u 3 + u 2 = q + u 2 + u 3 := by abel
        have e3 : q + u 3 + u 0 = q := by rcases q with ⟨x, y⟩; simp [u_zero, u_three]
        rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 - 1 : ZMod 6) = 0 by decide,
          e1, e2, e3] at hsl
        linarith [hl3 hq3]
      · intro h4
        change -(r.2 + 1) ≤ g.1 (q + u 2 + u 4) - g.1 (q + u 2)
        have heq : q + u 2 + u 4 = q + u 3 := by rcases q with ⟨x, y⟩; simp [u_two, u_three, u_four]
        rw [heq] at h4 ⊢; linarith [hl3 h4]
      · intro _
        change -(r.1 + 0) ≤ g.1 (q + u 2 + u 5) - g.1 (q + u 2)
        have heq : q + u 2 + u 5 = q := by rcases q with ⟨x, y⟩; simp [u_two, u_five]
        rw [heq]; linarith

/-- **Existence and uniqueness of the Legendre split** for every `v ∈ Tri (k + m)`. -/
theorem existsUnique_inRegion {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m)
    {v : Vtx} (hv : v ∈ Tri (k + m)) :
    ∃! q : Vtx, InRegion k m g.1 q (v - q) := by
  have hex : ∀ i : ℕ, i ≤ k + m → ∀ j : ℕ, j ≤ i →
      ∃ q : Vtx, InRegion k m g.1 q (((j : ℤ), (i : ℤ)) - q) := by
    intro i hi
    -- First walk vertically from `(0, 0)` to `(0, i)`.
    have hleft : ∃ q : Vtx, InRegion k m g.1 q (((0 : ℤ), (i : ℤ)) - q) := by
      induction i with
      | zero =>
        refine ⟨(0, 0), ?_⟩
        rw [Nat.cast_zero, show ((0 : ℤ), (0 : ℤ)) - (0, 0) = (0, 0) by rfl]
        exact inRegion_zero (m := m) g
      | succ i ih =>
        obtain ⟨q, hq⟩ := ih (by omega)
        have hnext : q + (((0 : ℤ), (i : ℤ)) - q) + u 0 ∈ Tri (k + m) := by
          rw [add_sub_cancel]; simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero]
          omega
        obtain ⟨l, hl⟩ := inRegion_step_zero g hβ hγ hq hnext
        refine ⟨q + w1 0 l, ?_⟩
        have heq : (((0 : ℤ), ((i + 1 : ℕ) : ℤ)) - (q + w1 0 l)) =
            (((0 : ℤ), (i : ℤ)) - q) + w0 0 l := by
          have hw := w1_add_w0 0 l
          have hstep : ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) = ((0 : ℤ), (i : ℤ)) + u (dirZMod 0) := by
            simp only [dirZMod, u_zero, Prod.add_def, add_zero, Nat.cast_add, Nat.cast_one]
          rw [hstep, ← hw]; abel
        rwa [heq]
    -- Now walk horizontally from `(0, i)` to `(j, i)`.
    intro j hj
    induction j with
    | zero => exact hleft
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have hnext : q + (((j : ℤ), (i : ℤ)) - q) + u 2 ∈ Tri (k + m) := by
        rw [add_sub_cancel]; simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero]
        omega
      obtain ⟨l, hl⟩ := inRegion_step_two g hβ hγ hq hnext
      refine ⟨q + w1 2 l, ?_⟩
      have heq : ((((j + 1 : ℕ) : ℤ), (i : ℤ)) - (q + w1 2 l)) =
          (((j : ℤ), (i : ℤ)) - q) + w0 2 l := by
        have hw := w1_add_w0 2 l
        have hstep : (((j + 1 : ℕ) : ℤ), (i : ℤ)) = ((j : ℤ), (i : ℤ)) + u (dirZMod 2) := by
          simp only [dirZMod, u_two, Prod.add_def, add_zero, Nat.cast_add, Nat.cast_one]
        rw [hstep, ← hw]; abel
      rwa [heq]
  rcases v with ⟨j, i⟩
  simp only [Tri, Set.mem_ofPred_eq] at hv
  obtain ⟨q, hq⟩ := hex i.toNat (by omega) j.toNat (by omega)
  have hv' : ((j.toNat : ℤ), (i.toNat : ℤ)) = (j, i) := by ext <;> dsimp <;> omega
  rw [hv'] at hq
  exact ⟨q, hq, fun q' hq' => inRegion_unique hq' hq⟩

/-! ### Inverse map: `puzzleOfConvexHive : ConvexHive k α β γ → Puzzle n I J K` -/

/-- For a finite set `S` of cardinality `k` and any `t : ℕ`, the count `#(S.filter (· < t))` is
uniquely characterized by order-embedding bounds on `S.orderEmbOfFin hS`. -/
theorem card_filter_lt_iff {S : Finset ℕ} {k : ℕ} (hS : S.card = k) {t s : ℕ}
    (hs : s ≤ k) :
    (S.filter (· < t)).card = s ↔
      (∀ (h : s < k), t ≤ S.orderEmbOfFin hS ⟨s, h⟩) ∧
      (∀ (h : 0 < s), S.orderEmbOfFin hS ⟨s - 1, by omega⟩ < t) := by
  let e := S.orderEmbOfFin hS
  have himg : S.filter (· < t) =
      ((Finset.univ : Finset (Fin k)).filter fun x => e x < t).image e := by
    ext a
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨ha, hat⟩
      have hmem : a ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact ha
      rcases hmem with ⟨x, rfl⟩
      exact ⟨x, hat, rfl⟩
    · rintro ⟨x, hxt, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S hS x, hxt⟩
  have hcard : (S.filter (· < t)).card =
      ((Finset.univ : Finset (Fin k)).filter fun x => e x < t).card := by
    rw [himg, Finset.card_image_of_injective _ e.injective]
  rw [hcard]
  have hprefix :
      ((Finset.univ : Finset (Fin k)).filter fun x => e x < t) =
        ((Finset.univ : Finset (Fin k)).filter fun x => x.val < s) ↔
      (∀ (h : s < k), t ≤ e ⟨s, h⟩) ∧ (∀ (h : 0 < s), e ⟨s - 1, by omega⟩ < t) := by
    constructor
    · intro heq
      refine ⟨fun hlt => ?_, fun hpos => ?_⟩
      · by_contra h
        push Not at h
        have hmem : (⟨s, hlt⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun x => e x < t) :=
          mem_filter.mpr ⟨mem_univ _, h⟩
        rw [heq, mem_filter] at hmem
        exact lt_irrefl s hmem.2
      · have hmem : (⟨s - 1, by omega⟩ : Fin k) ∈
            (Finset.univ : Finset (Fin k)).filter (fun x => x.val < s) :=
          mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
        rw [← heq, mem_filter] at hmem
        exact hmem.2
    · rintro ⟨hhi, hlo⟩
      ext x
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hxt
        by_contra hge
        have hsk : s < k := by omega
        have hle : e ⟨s, hsk⟩ ≤ e x := e.monotone (by show s ≤ x.val; omega)
        have := hhi hsk
        omega
      · intro hxs
        have hpos : 0 < s := by omega
        have hle : e x ≤ e ⟨s - 1, by omega⟩ := e.monotone (by show x.val ≤ s - 1; omega)
        have := hlo hpos
        omega
  have hcard_s : ((Finset.univ : Finset (Fin k)).filter fun x => x.val < s).card = s := by
    have himg2 : ((Finset.univ : Finset (Fin k)).filter fun x => x.val < s).image Fin.val =
        range s := by
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg2, card_range]
  constructor
  · intro hc
    -- Let `F := filter (e x < t)`; since `e` is monotone, `F` is a downward-closed prefix of `Fin k`.
    set F := (Finset.univ : Finset (Fin k)).filter fun x => e x < t
    set G := (Finset.univ : Finset (Fin k)).filter fun x => x.val < s
    have hFG : F = G := by
      by_cases hsub : F ⊆ G
      · exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, hcard_s])
      · rw [Finset.not_subset] at hsub
        rcases hsub with ⟨x, hxF, hxG⟩
        simp only [F, G, mem_filter, mem_univ, true_and] at hxF hxG
        have hGsub : G ⊆ F := by
          intro y hy
          simp only [F, G, mem_filter, mem_univ, true_and] at hy ⊢
          have hle : e y ≤ e x := e.monotone (by show y.val ≤ x.val; omega)
          omega
        exact (Finset.eq_of_subset_of_card_le hGsub (by rw [hc, hcard_s])).symm
    exact hprefix.mp hFG
  · intro h
    rw [hprefix.mpr h, hcard_s]

/-- Helper: counting increment `#(S.filter (· < t + 1)) = #(S.filter (· < t)) + (if t ∈ S then 1 else 0)`. -/
private theorem card_filter_lt_succ (S : Finset ℕ) (t : ℕ) :
    (S.filter (· < t + 1)).card = (S.filter (· < t)).card + if t ∈ S then 1 else 0 := by
  by_cases ht : t ∈ S
  · have heq : S.filter (· < t + 1) = insert t (S.filter (· < t)) := by
      ext a; simp only [mem_filter, mem_insert]; constructor
      · rintro ⟨ha, hlt⟩; by_cases h : a = t
        · exact Or.inl h
        · exact Or.inr ⟨ha, by omega⟩
      · rintro (rfl | ⟨ha, hlt⟩)
        · exact ⟨ht, by omega⟩
        · exact ⟨ha, by omega⟩
    have hnot : t ∉ S.filter (· < t) := by simp
    rw [heq, Finset.card_insert_of_notMem hnot]
    simp [ht]
  · have heq : S.filter (· < t + 1) = S.filter (· < t) := by
      ext a; simp only [mem_filter]; constructor
      · rintro ⟨ha, hlt⟩; exact ⟨ha, by have : a ≠ t := fun h => ht (h ▸ ha); omega⟩
      · rintro ⟨ha, hlt⟩; exact ⟨ha, by omega⟩
    rw [heq]; simp [ht]

/-- In the increasing enumeration of a finite subset of the natural numbers, each
entry is at least its zero-based position. This justifies subtracting the
staircase when recovering the index partition from a puzzle boundary. -/
theorem orderEmbOfFin_ge_val {S : Finset ℕ} {k : ℕ} (hS : S.card = k) (t : Fin k) :
    t.val ≤ S.orderEmbOfFin hS t := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : S.orderEmbOfFin hS ⟨n, by omega⟩ < S.orderEmbOfFin hS ⟨n + 1, hn⟩ :=
      (S.orderEmbOfFin hS).strictMono (by show n < n + 1; omega)
    dsimp only at h1 ⊢
    omega

/-- The unique `1`-component `qSplit g hβ hγ v` of the Legendre split of `v ∈ Tri (k + m)`
(extended by `(0, 0)` outside `Tri (k + m)`). -/
def qSplit {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m) (v : Vtx) : Vtx :=
  if hv : v ∈ Tri (k + m) then (existsUnique_inRegion g hβ hγ hv).choose else (0, 0)

/-- `qSplit` satisfies `InRegion` at every vertex `v ∈ Tri (k + m)`. -/
theorem qSplit_inRegion {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m) {v : Vtx} (hv : v ∈ Tri (k + m)) :
    InRegion k m g.1 (qSplit g hβ hγ v) (v - qSplit g hβ hγ v) := by
  simp only [qSplit, hv, dite_true]
  exact (existsUnique_inRegion g hβ hγ hv).choose_spec.1

/-- Uniqueness characterization of `qSplit`. -/
theorem qSplit_eq_of_inRegion {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m) {v q : Vtx}
    (hv : v ∈ Tri (k + m)) (hq : InRegion k m g.1 q (v - q)) :
    qSplit g hβ hγ v = q :=
  inRegion_unique (qSplit_inRegion g hβ hγ hv) hq

/-- On every edge `EdgeIn (k + m) p d`, `qSplit` steps by a unique `w1 d l`. -/
theorem qSplit_step_exists {k m : ℕ} {α β γ : YoungDiagram} (g : ConvexHive k α β γ)
    (hβ : ∀ r, β.rowLen r ≤ m) (hγ : ∀ r, γ.rowLen r ≤ m) {p : Vtx} {d : Fin 3}
    (hed : EdgeIn (k + m) p d) :
    ∃ l : PuzzleLabel, qSplit g hβ hγ (p + u (dirZMod d)) = qSplit g hβ hγ p + w1 d l := by
  have hp := qSplit_inRegion g hβ hγ hed.1
  have hnext : qSplit g hβ hγ p + (p - qSplit g hβ hγ p) + u (dirZMod d) ∈ Tri (k + m) := by
    rw [add_sub_cancel]; exact hed.2
  have hex : ∃ l : PuzzleLabel,
      InRegion k m g.1 (qSplit g hβ hγ p + w1 d l) ((p - qSplit g hβ hγ p) + w0 d l) := by
    match d with
    | ⟨0, _⟩ => exact inRegion_step_zero g hβ hγ hp hnext
    | ⟨1, _⟩ => exact inRegion_step_one g hβ hγ hp hnext
    | ⟨2, _⟩ => exact inRegion_step_two g hβ hγ hp hnext
  rcases hex with ⟨l, hl⟩
  refine ⟨l, qSplit_eq_of_inRegion g hβ hγ hed.2 ?_⟩
  have hsub : p + u (dirZMod d) - (qSplit g hβ hγ p + w1 d l) =
      (p - qSplit g hβ hγ p) + w0 d l := by
    rw [← w1_add_w0 d l]; abel
  rwa [hsub]

/-- Helper: every triple `(eL, eB, eD)` with `w1 0 eL + w1 2 eB = w1 1 eD` is either `ValidUp`
or `(.ten, .ten, .ten)`. -/
private theorem validUp_or_all_ten {eL eB eD : PuzzleLabel}
    (h : w1 0 eL + w1 2 eB = w1 1 eD) :
    ValidUp eL eB eD ∨ (eL = .ten ∧ eB = .ten ∧ eD = .ten) := by
  revert eL eB eD h; decide

/-- Helper: every triple `(eT, eR, eD)` with `w1 2 eT + w1 0 eR = w1 1 eD` is either `ValidDown`
or `(.ten, .ten, .ten)`. -/
private theorem validDown_or_all_ten {eT eR eD : PuzzleLabel}
    (h : w1 2 eT + w1 0 eR = w1 1 eD) :
    ValidDown eT eR eD ∨ (eT = .ten ∧ eR = .ten ∧ eD = .ten) := by
  revert eT eR eD h; decide

/-- **Forward KTW map**: given `I, J, K ⊆ range (k + m)` of cardinality `k` and a convex hive
`g : ConvexHive k (hornPart I) (hornPart J) (hornPart K)`, construct a KTW puzzle
`puzzleOfConvexHive g : Puzzle (k + m) I J K` via the discrete Legendre split `qSplit`. -/
def puzzleOfConvexHive {k m : ℕ} {I J K : Finset ℕ}
    (_hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K)) :
    Puzzle (k + m) I J K :=
  have hβ : ∀ r, (hornPart J).rowLen r ≤ m := fun r => by
    have := hornPart_rowLen_le hJ hcJ r; omega
  have hγ : ∀ r, (hornPart K).rowLen r ≤ m := fun r => by
    have := hornPart_rowLen_le hK hcK r; omega
  let eFn : Vtx → Fin 3 → PuzzleLabel := fun p d =>
    if hed : EdgeIn (k + m) p d then (qSplit_step_exists g hβ hγ hed).choose else .zero
  have heFn_spec : ∀ {p : Vtx} {d : Fin 3} (hed : EdgeIn (k + m) p d),
      qSplit g hβ hγ (p + u (dirZMod d)) = qSplit g hβ hγ p + w1 d (eFn p d) := fun hed => by
    simp only [eFn, hed, dite_true]
    exact (qSplit_step_exists g hβ hγ hed).choose_spec
  { edge := eFn
    off_tri := fun p d hne => by simp [eFn, hne]
    valid_up := fun j i hji hi => by
      set p : Vtx := ((j : ℤ), (i : ℤ))
      have he0 : EdgeIn (k + m) p 0 := by rw [edgeIn_zero_iff]; omega
      have he1 : EdgeIn (k + m) p 1 := by rw [edgeIn_one_iff]; omega
      have hp0 : p + u (dirZMod 0) = ((j : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        simp [p, dirZMod, u_zero]
      have he2 : EdgeIn (k + m) ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hp02 : ((j : ℤ), ((i + 1 : ℕ) : ℤ)) + u (dirZMod 2) = p + u (dirZMod 1) := by
        simp [p, dirZMod, u_one, u_two]
      have hs0 := heFn_spec he0
      have hs1 := heFn_spec he1
      have hs2 := heFn_spec he2
      rw [hp0] at hs0
      rw [hp02, hs0, add_assoc] at hs2
      have hsum : w1 0 (eFn p 0) + w1 2 (eFn ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2) = w1 1 (eFn p 1) := by
        have : qSplit g hβ hγ p + (w1 0 (eFn p 0) + w1 2 (eFn ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2)) =
            qSplit g hβ hγ p + w1 1 (eFn p 1) := hs2.symm.trans hs1
        exact add_left_cancel this
      rcases validUp_or_all_ten hsum with hok | ⟨hL, hB, hD⟩
      · exact hok
      · exfalso
        -- Rule out `(.ten, .ten, .ten)` on `Δ(j, i)`: `eL = .ten` forces `g(q + u 1) - g q = r.2`,
        -- which forces `eD = .one` by `inRegion_step_one` (contradicting `eD = .ten`).
        set q := qSplit g hβ hγ p
        set r := p - q
        have hqr : InRegion k m g.1 q r := qSplit_inRegion g hβ hγ he0.1
        have hq0r : InRegion k m g.1 (q + u 1) (r + u 5) := by
          have h1 := qSplit_inRegion g hβ hγ he0.2
          rw [hp0] at h1
          rw [hs0, hL] at h1
          have hw1 : w1 0 .ten = u 1 := by simp [w1, dirZMod]
          have hsub : ((j : ℤ), ((i + 1 : ℕ) : ℤ)) - (q + u 1) = r + u 5 := by
            rw [← hp0, show u (dirZMod 0) = u 1 + u 5 by simp [dirZMod, u_zero, u_one, u_five]]
            simp only [r]; abel
          rwa [hw1, hsub] at h1
        have hge : r.2 ≤ g.1 (q + u 1) - g.1 q := by
          have := (inRegion_iff_local g.2.1).mp hqr
          have := this.2.2 1 hq0r.1
          rwa [legendrePair_u_one] at this
        have hle : g.1 (q + u 1) - g.1 q ≤ r.2 := by
          have := (inRegion_iff_local g.2.1).mp hq0r
          have hqback : q + u 1 + u 4 = q := by rcases q with ⟨x, y⟩; simp [u_one, u_four]
          have h4 := this.2.2 4 (by rw [hqback]; exact hqr.1)
          rw [hqback, legendrePair_u_four] at h4
          have hr5 : (r + u 5).2 = r.2 := by simp [u_five]
          rw [hr5] at h4; linarith
        have heq1 : g.1 (q + u 1) - g.1 q = r.2 := le_antisymm hle hge
        have hstep1 : InRegion k m g.1 (q + u 1) r := by
          -- Verify the six local inequalities at `(q + u 1, r)`.
          have hnext1 : q + r + u 1 ∈ Tri (k + m) := by
            simp only [r]; rw [add_sub_cancel]; exact he1.2
          have hloc := ((inRegion_iff_local g.2.1).mp hqr).2.2
          refine inRegion_of_six g.2.1 hq0r.1 hqr.2.1 ?_ ?_ ?_ ?_ ?_ ?_
          · intro h0'
            have hq0 : q + u 0 ∈ Tri k := by
              rcases q with ⟨x, y⟩
              simp only [Tri, Set.mem_ofPred_eq, u_zero, u_one, Prod.add_def, add_zero]
                at hqr h0' ⊢
              have := hqr.1; simp only [Tri, Set.mem_ofPred_eq] at this; omega
            have hcr := convexHive_cross_step g.2.1 (p := q) (m := 0) hqr.1 hq0 hq0r.1 (by
              rw [add_right_comm]; exact h0')
            rw [show (0 + 1 : ZMod 6) = 1 by decide, add_right_comm] at hcr
            have hl0 := hloc 0 hq0; rw [legendrePair_u_zero] at hl0; linarith
          · intro h1'
            have hline := convexHive_line_step g.2.1 (v := q + u 1) (m := 1)
              (by simpa using hqr.1) hq0r.1 h1'
            rw [add_sub_cancel_right] at hline; linarith
          · intro h2'
            have hq2 : q + u 2 ∈ Tri k := by
              rcases q with ⟨x, y⟩
              simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.add_def, add_zero]
                at hqr h2' ⊢
              have := hqr.1; simp only [Tri, Set.mem_ofPred_eq] at this; omega
            have hcr := convexHive_cross_step g.2.1 (p := q) (m := 1) hqr.1 hq0r.1 hq2 h2'
            rw [show (1 + 1 : ZMod 6) = 2 by decide] at hcr
            have hl2 := hloc 2 hq2; rw [legendrePair_u_two] at hl2; linarith
          · intro h3'
            have heq : q + u 1 + u 3 = q + u 2 := by
              rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
            rw [heq] at h3' ⊢
            have hl2 := hloc 2 h3'; rw [legendrePair_u_two] at hl2; linarith
          · intro _
            have heq : q + u 1 + u 4 = q := by rcases q with ⟨x, y⟩; simp [u_one, u_four]
            rw [heq]; linarith
          · intro h5'
            have heq : q + u 1 + u 5 = q + u 0 := by
              rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_five]
            rw [heq] at h5' ⊢
            have hl0 := hloc 0 h5'; rw [legendrePair_u_zero] at hl0; linarith
        have hq1_eq : qSplit g hβ hγ (p + u (dirZMod 1)) = q + u 1 :=
          qSplit_eq_of_inRegion g hβ hγ he1.2 (by
            have : p + u (dirZMod 1) - (q + u 1) = r := by simp only [r, dirZMod]; abel
            rwa [this])
        rw [hs1, hD] at hq1_eq
        have : w1 1 .ten = u 1 := add_left_cancel hq1_eq
        exact (by decide : w1 1 .ten ≠ u 1) this
    valid_down := fun j i hji hi => by
      set p : Vtx := ((j : ℤ), (i : ℤ))
      have he2 : EdgeIn (k + m) p 2 := by rw [edgeIn_two_iff]; omega
      have he1 : EdgeIn (k + m) p 1 := by rw [edgeIn_one_iff]; omega
      have hp2 : p + u (dirZMod 2) = (((j + 1 : ℕ) : ℤ), (i : ℤ)) := by
        simp [p, dirZMod, u_two]
      have he0 : EdgeIn (k + m) (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hp20 : (((j + 1 : ℕ) : ℤ), (i : ℤ)) + u (dirZMod 0) = p + u (dirZMod 1) := by
        simp [p, dirZMod, u_zero, u_one]
      have hs2 := heFn_spec he2
      have hs1 := heFn_spec he1
      have hs0 := heFn_spec he0
      rw [hp2] at hs2
      rw [hp20, hs2, add_assoc] at hs0
      have hsum : w1 2 (eFn p 2) + w1 0 (eFn (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0) = w1 1 (eFn p 1) := by
        have : qSplit g hβ hγ p + (w1 2 (eFn p 2) + w1 0 (eFn (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0)) =
            qSplit g hβ hγ p + w1 1 (eFn p 1) := hs0.symm.trans hs1
        exact add_left_cancel this
      rcases validDown_or_all_ten hsum with hok | ⟨hT, hR, hD⟩
      · exact hok
      · exfalso
        -- Rule out `(.ten, .ten, .ten)` on `∇(j, i)`: `eD = .ten` forces `g(q + u 2) - g q = r.1`,
        -- which forces `eT = .one` (contradicting `eT = .ten`).
        set q := qSplit g hβ hγ p
        set r := p - q
        have hqr : InRegion k m g.1 q r := qSplit_inRegion g hβ hγ he2.1
        have hq2r : InRegion k m g.1 (q + u 2) (r + u 0) := by
          have h1 := qSplit_inRegion g hβ hγ he1.2
          rw [hs1, hD] at h1
          have hw1 : w1 1 .ten = u 2 := by decide
          have hsub : p + u (dirZMod 1) - (q + u 2) = r + u 0 := by
            rw [show u (dirZMod 1) = u 2 + u 0 by simp [dirZMod, u_zero, u_one, u_two]]
            simp only [r]; abel
          rwa [hw1, hsub] at h1
        have hge : r.1 ≤ g.1 (q + u 2) - g.1 q := by
          have := ((inRegion_iff_local g.2.1).mp hqr).2.2 2 hq2r.1
          rwa [legendrePair_u_two] at this
        have hle : g.1 (q + u 2) - g.1 q ≤ r.1 := by
          have hqback : q + u 2 + u 5 = q := by rcases q with ⟨x, y⟩; simp [u_two, u_five]
          have h5 := ((inRegion_iff_local g.2.1).mp hq2r).2.2 5 (by rw [hqback]; exact hqr.1)
          rw [hqback, legendrePair_u_five] at h5
          have hr0 : (r + u 0).1 = r.1 := by simp [u_zero]
          rw [hr0] at h5; linarith
        have heq2 : g.1 (q + u 2) - g.1 q = r.1 := le_antisymm hle hge
        have hstep2 : InRegion k m g.1 (q + u 2) r := by
          have hloc := ((inRegion_iff_local g.2.1).mp hqr).2.2
          refine inRegion_of_six g.2.1 hq2r.1 hqr.2.1 ?_ ?_ ?_ ?_ ?_ ?_
          · intro h0'
            have heq : q + u 2 + u 0 = q + u 1 := by
              rcases q with ⟨x, y⟩; simp [u_zero, u_one, u_two]
            rw [heq] at h0' ⊢
            have hl1 := hloc 1 h0'; rw [legendrePair_u_one] at hl1; linarith
          · intro h1'
            have hq1 : q + u 1 ∈ Tri k := by
              rcases q with ⟨x, y⟩
              simp only [Tri, Set.mem_ofPred_eq, u_one, u_two, Prod.add_def, add_zero]
                at hqr h1' ⊢
              have := hqr.1; simp only [Tri, Set.mem_ofPred_eq] at this; omega
            have hcr := convexHive_cross_step g.2.1 (p := q) (m := 1) hqr.1 hq1 hq2r.1 (by
              rw [add_right_comm]; exact h1')
            rw [show (1 + 1 : ZMod 6) = 2 by decide, add_right_comm] at hcr
            have hl1 := hloc 1 hq1; rw [legendrePair_u_one] at hl1; linarith
          · intro h2'
            have hline := convexHive_line_step g.2.1 (v := q + u 2) (m := 2)
              (by simpa using hqr.1) hq2r.1 h2'
            rw [add_sub_cancel_right] at hline; linarith
          · intro h3'
            have hq3 : q + u 3 ∈ Tri k := by
              rcases q with ⟨x, y⟩
              simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero]
                at hqr h3' ⊢
              have := hqr.1; simp only [Tri, Set.mem_ofPred_eq] at this; omega
            have hrh : RhombIn k (q + u 3) 1 := by
              rcases q with ⟨x, y⟩
              have hq' := hqr.1; have hq2' := hq2r.1
              simp only [Tri, Set.mem_ofPred_eq, u_two, u_three, Prod.add_def, add_zero]
                at hq' hq2' h3'
              rw [show (x, y) + u 3 = (x, y + -1) by simp [u_three], rhombIn_one_iff]; omega
            have hsl := g.2.1 _ 1 hrh
            unfold slack at hsl
            have e1 : q + u 3 + u 1 = q + u 2 := by rcases q with ⟨x, y⟩; simp [u_one, u_two, u_three]
            have e2 : q + u 3 + u 2 = q + u 2 + u 3 := by abel
            have e3 : q + u 3 + u 0 = q := by rcases q with ⟨x, y⟩; simp [u_zero, u_three]
            rw [show (1 + 1 : ZMod 6) = 2 by decide, show (1 - 1 : ZMod 6) = 0 by decide,
              e1, e2, e3] at hsl
            have hl3 := hloc 3 hq3; rw [legendrePair_u_three] at hl3; linarith
          · intro h4'
            have heq : q + u 2 + u 4 = q + u 3 := by
              rcases q with ⟨x, y⟩; simp [u_two, u_three, u_four]
            rw [heq] at h4' ⊢
            have hl3 := hloc 3 h4'; rw [legendrePair_u_three] at hl3; linarith
          · intro _
            have heq : q + u 2 + u 5 = q := by rcases q with ⟨x, y⟩; simp [u_two, u_five]
            rw [heq]; linarith
        have hq2_eq : qSplit g hβ hγ (p + u (dirZMod 2)) = q + u 2 :=
          qSplit_eq_of_inRegion g hβ hγ he2.2 (by
            have : p + u (dirZMod 2) - (q + u 2) = r := by simp only [r, dirZMod]; abel
            rwa [this])
        rw [hp2] at hq2_eq
        rw [hs2, hT] at hq2_eq
        have : w1 2 .ten = u 2 := add_left_cancel hq2_eq
        exact (by decide : w1 2 .ten ≠ u 2) this
    left_bdry := fun p hp => by
      have hsplit_left : ∀ i : ℕ, i ≤ k + m →
          qSplit g hβ hγ ((0 : ℤ), (i : ℤ)) = ((0 : ℤ), ((J.filter (· < i)).card : ℤ)) := by
        intro i hi
        have hv : ((0 : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
        have hqr := qSplit_inRegion g hβ hγ hv
        set q := qSplit g hβ hγ ((0 : ℤ), (i : ℤ))
        have hqtri := hqr.1; have hrtri := hqr.2.1
        simp only [Tri, Set.mem_ofPred_eq, Prod.sub_def] at hqtri hrtri
        have hq1 : q.1 = 0 := by omega
        set s : ℕ := q.2.toNat
        have hsle : s ≤ k := by omega
        have hqeq : q = ((0 : ℤ), (s : ℤ)) := by ext <;> dsimp [s] <;> omega
        have hloc := ((inRegion_iff_local g.2.1).mp hqr).2.2
        have hcard : (J.filter (· < i)).card = s := by
          rw [card_filter_lt_iff hcJ hsle]
          refine ⟨fun hsk => ?_, fun hspos => ?_⟩
          · have h0in : q + u 0 ∈ Tri k := by
              rw [hqeq]; simp only [Tri, Set.mem_ofPred_eq, u_zero, Prod.add_def, add_zero]; omega
            have h0 := hloc 0 h0in
            rw [legendrePair_u_zero, hqeq] at h0
            simp only [Prod.sub_def, u_zero, Prod.add_def, add_zero, sub_zero] at h0
            rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring,
              g.2.2.left (s + 1) (by omega), g.2.2.left s hsle, sum_range_succ] at h0
            have hrow := hornPart_rowLen_rev hcJ ⟨s, hsk⟩
            have hge := orderEmbOfFin_ge_val hcJ ⟨s, hsk⟩
            dsimp only at hrow hge
            omega
          · have h3in : q + u 3 ∈ Tri k := by
              rw [hqeq]; simp only [Tri, Set.mem_ofPred_eq, u_three, Prod.add_def, add_zero]; omega
            have h3 := hloc 3 h3in
            rw [legendrePair_u_three, hqeq] at h3
            simp only [Prod.sub_def, u_three, Prod.add_def, add_zero, sub_zero] at h3
            rw [show (s : ℤ) + -1 = ((s - 1 : ℕ) : ℤ) by omega,
              g.2.2.left (s - 1) (by omega), g.2.2.left s hsle,
              show s = (s - 1) + 1 by omega, sum_range_succ] at h3
            have hrow := hornPart_rowLen_rev hcJ ⟨s - 1, by omega⟩
            have hge := orderEmbOfFin_ge_val hcJ ⟨s - 1, by omega⟩
            dsimp only at hrow hge
            have hsub : s - 1 + 1 - 1 = s - 1 := by omega
            rw [hsub] at h3
            omega
        rw [hqeq, hcard]
      have hed : EdgeIn (k + m) ((0 : ℤ), (p : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hstep := heFn_spec hed
      have hp1 : ((0 : ℤ), (p : ℤ)) + u (dirZMod 0) = ((0 : ℤ), ((p + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_zero]
      rw [hp1, hsplit_left (p + 1) (by omega), hsplit_left p (by omega),
        card_filter_lt_succ] at hstep
      apply w1_injective 0
      have hgoal : w1 0 (eFn ((0 : ℤ), (p : ℤ)) 0) =
          w1 0 (if p ∈ J then .one else .zero) := by
        have hdiff : ((0 : ℤ), (((J.filter (· < p)).card + if p ∈ J then 1 else 0 : ℕ) : ℤ)) =
            ((0 : ℤ), ((J.filter (· < p)).card : ℤ)) + w1 0 (if p ∈ J then .one else .zero) := by
          split_ifs <;> simp [w1, dirZMod, u_zero]
        exact add_left_cancel (hstep.symm.trans hdiff)
      exact hgoal
    bottom_bdry := fun q hq => by
      have hsplit_bot : ∀ i : ℕ, i ≤ k + m →
          qSplit g hβ hγ ((i : ℤ), ((k + m : ℕ) : ℤ)) =
            (((I.filter (· < i)).card : ℤ), (k : ℤ)) := by
        intro i hi
        have hv : ((i : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
        have hqr := qSplit_inRegion g hβ hγ hv
        set v := qSplit g hβ hγ ((i : ℤ), ((k + m : ℕ) : ℤ))
        have hqtri := hqr.1; have hrtri := hqr.2.1
        simp only [Tri, Set.mem_ofPred_eq, Prod.sub_def, Nat.cast_add] at hqtri hrtri
        have hv2 : v.2 = (k : ℤ) := by omega
        set s : ℕ := v.1.toNat
        have hsle : s ≤ k := by omega
        have hveq : v = ((s : ℤ), (k : ℤ)) := by ext <;> dsimp [s] <;> omega
        have hloc := ((inRegion_iff_local g.2.1).mp hqr).2.2
        have hcard : (I.filter (· < i)).card = s := by
          rw [card_filter_lt_iff hcI hsle]
          refine ⟨fun hsk => ?_, fun hspos => ?_⟩
          · have h2in : v + u 2 ∈ Tri k := by
              rw [hveq]; simp only [Tri, Set.mem_ofPred_eq, u_two, Prod.add_def, add_zero]; omega
            have h2 := hloc 2 h2in
            rw [legendrePair_u_two, hveq] at h2
            simp only [Prod.sub_def, u_two, Prod.add_def, add_zero] at h2
            rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring,
              g.2.2.bottom (s + 1) (by omega), g.2.2.bottom s hsle, sum_range_succ] at h2
            have hrow := hornPart_rowLen_rev hcI ⟨s, hsk⟩
            have hge := orderEmbOfFin_ge_val hcI ⟨s, hsk⟩
            dsimp only at hrow hge
            omega
          · have h5in : v + u 5 ∈ Tri k := by
              rw [hveq]; simp only [Tri, Set.mem_ofPred_eq, u_five, Prod.add_def, add_zero]; omega
            have h5 := hloc 5 h5in
            rw [legendrePair_u_five, hveq] at h5
            simp only [Prod.sub_def, u_five, Prod.add_def, add_zero] at h5
            rw [show (s : ℤ) + -1 = ((s - 1 : ℕ) : ℤ) by omega,
              g.2.2.bottom (s - 1) (by omega), g.2.2.bottom s hsle,
              show s = (s - 1) + 1 by omega, sum_range_succ] at h5
            have hrow := hornPart_rowLen_rev hcI ⟨s - 1, by omega⟩
            have hge := orderEmbOfFin_ge_val hcI ⟨s - 1, by omega⟩
            dsimp only at hrow hge
            have hsub : s - 1 + 1 - 1 = s - 1 := by omega
            rw [hsub] at h5
            omega
        rw [hveq, hcard]
      have hed : EdgeIn (k + m) ((q : ℤ), ((k + m : ℕ) : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hstep := heFn_spec hed
      have hq1 : ((q : ℤ), ((k + m : ℕ) : ℤ)) + u (dirZMod 2) =
          (((q + 1 : ℕ) : ℤ), ((k + m : ℕ) : ℤ)) := by
        simp [dirZMod, u_two]
      rw [hq1, hsplit_bot (q + 1) (by omega), hsplit_bot q (by omega),
        card_filter_lt_succ] at hstep
      apply w1_injective 2
      have hdiff : ((((I.filter (· < q)).card + if q ∈ I then 1 else 0 : ℕ) : ℤ), (k : ℤ)) =
          (((I.filter (· < q)).card : ℤ), (k : ℤ)) + w1 2 (if q ∈ I then .one else .zero) := by
        split_ifs <;> simp [w1, dirZMod, u_two]
      exact add_left_cancel (hstep.symm.trans hdiff)
    diag_bdry := fun r hr => by
      have hsplit_diag : ∀ i : ℕ, i ≤ k + m →
          qSplit g hβ hγ ((i : ℤ), (i : ℤ)) =
            (((K.filter (· < i)).card : ℤ), ((K.filter (· < i)).card : ℤ)) := by
        intro i hi
        have hv : ((i : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
        have hqr := qSplit_inRegion g hβ hγ hv
        set v := qSplit g hβ hγ ((i : ℤ), (i : ℤ))
        have hqtri := hqr.1; have hrtri := hqr.2.1
        simp only [Tri, Set.mem_ofPred_eq, Prod.sub_def] at hqtri hrtri
        have hv12 : v.1 = v.2 := by omega
        set s : ℕ := v.1.toNat
        have hsle : s ≤ k := by omega
        have hveq : v = ((s : ℤ), (s : ℤ)) := by ext <;> dsimp [s] <;> omega
        have hloc := ((inRegion_iff_local g.2.1).mp hqr).2.2
        have hcard : (K.filter (· < i)).card = s := by
          rw [card_filter_lt_iff hcK hsle]
          refine ⟨fun hsk => ?_, fun hspos => ?_⟩
          · have h1in : v + u 1 ∈ Tri k := by
              rw [hveq]; simp only [Tri, Set.mem_ofPred_eq, u_one, Prod.add_def]; omega
            have h1 := hloc 1 h1in
            rw [legendrePair_u_one, hveq] at h1
            simp only [Prod.sub_def, u_one, Prod.add_def] at h1
            rw [show (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) by push_cast; ring,
              g.2.2.diag (s + 1) (by omega), g.2.2.diag s hsle, sum_range_succ] at h1
            have hrow := hornPart_rowLen_rev hcK ⟨s, hsk⟩
            have hge := orderEmbOfFin_ge_val hcK ⟨s, hsk⟩
            dsimp only at hrow hge
            omega
          · have h4in : v + u 4 ∈ Tri k := by
              rw [hveq]; simp only [Tri, Set.mem_ofPred_eq, u_four, Prod.add_def]; omega
            have h4 := hloc 4 h4in
            rw [legendrePair_u_four, hveq] at h4
            simp only [Prod.sub_def, u_four, Prod.add_def] at h4
            rw [show (s : ℤ) + -1 = ((s - 1 : ℕ) : ℤ) by omega,
              g.2.2.diag (s - 1) (by omega), g.2.2.diag s hsle,
              show s = (s - 1) + 1 by omega, sum_range_succ] at h4
            have hrow := hornPart_rowLen_rev hcK ⟨s - 1, by omega⟩
            have hge := orderEmbOfFin_ge_val hcK ⟨s - 1, by omega⟩
            dsimp only at hrow hge
            have hsub : s - 1 + 1 - 1 = s - 1 := by omega
            rw [hsub] at h4
            omega
        rw [hveq, hcard]
      have hed : EdgeIn (k + m) ((r : ℤ), (r : ℤ)) 1 := by rw [edgeIn_one_iff]; omega
      have hstep := heFn_spec hed
      have hr1 : ((r : ℤ), (r : ℤ)) + u (dirZMod 1) =
          (((r + 1 : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_one]
      rw [hr1, hsplit_diag (r + 1) (by omega), hsplit_diag r (by omega),
        card_filter_lt_succ] at hstep
      apply w1_injective 1
      have hdiff :
          ((((K.filter (· < r)).card + if r ∈ K then 1 else 0 : ℕ) : ℤ),
            (((K.filter (· < r)).card + if r ∈ K then 1 else 0 : ℕ) : ℤ)) =
          (((K.filter (· < r)).card : ℤ), ((K.filter (· < r)).card : ℤ)) +
            w1 1 (if r ∈ K then .one else .zero) := by
        split_ifs <;> simp [w1, dirZMod, u_one]
      exact add_left_cancel (hstep.symm.trans hdiff) }

/-- Defining step identity of `puzzleOfConvexHive`. -/
theorem qSplit_step_puzzleOfConvexHive {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K))
    {p : Vtx} {d : Fin 3} (hed : EdgeIn (k + m) p d) :
    let hβ : ∀ r, (hornPart J).rowLen r ≤ m := fun r => by
      have := hornPart_rowLen_le hJ hcJ r; omega
    let hγ : ∀ r, (hornPart K).rowLen r ≤ m := fun r => by
      have := hornPart_rowLen_le hK hcK r; omega
    qSplit g hβ hγ (p + u (dirZMod d)) =
      qSplit g hβ hγ p + w1 d ((puzzleOfConvexHive hI hJ hK hcI hcJ hcK g).edge p d) := by
  dsimp only [puzzleOfConvexHive]
  simp only [hed, dite_true]
  exact (qSplit_step_exists g _ _ hed).choose_spec

/-! ### Puzzle contractions `pi1`, `pi0`, discrete Green potential `pot`, and global Legendre bound -/

/-- `w1`-closure on upward puzzle triangles. -/
theorem w1_validUp {eL eB eD : PuzzleLabel} (h : ValidUp eL eB eD) :
    w1 0 eL + w1 2 eB = w1 1 eD := by
  revert eL eB eD h; decide

/-- `w1`-closure on downward puzzle triangles. -/
theorem w1_validDown {eT eR eD : PuzzleLabel} (h : ValidDown eT eR eD) :
    w1 2 eT + w1 0 eR = w1 1 eD := by
  revert eT eR eD h; decide

/-- Discrete Green orthogonality on upward puzzle triangles: `L(w0 0 eL, w1 2 eB) = 0`. -/
theorem legendrePair_validUp {eL eB eD : PuzzleLabel} (h : ValidUp eL eB eD) :
    legendrePair (w0 0 eL) (w1 2 eB) = 0 := by
  revert eL eB eD h; decide

/-- Discrete Green orthogonality on downward puzzle triangles: `L(w0 2 eT, w1 0 eR) = 0`. -/
theorem legendrePair_validDown {eT eR eD : PuzzleLabel} (h : ValidDown eT eR eD) :
    legendrePair (w0 2 eT) (w1 0 eR) = 0 := by
  revert eT eR eD h; decide

/-- Self-orthogonality along a single puzzle edge: `L(w0 d l, w1 d l) = 0`. -/
theorem legendrePair_w0_w1 (d : Fin 3) (l : PuzzleLabel) :
    legendrePair (w0 d l) (w1 d l) = 0 := by
  revert d l; decide

/-- The `1`-contraction `pi1 P : Vtx → Vtx` defined by integrating `w1` along the canonical
L-shaped path `(0, 0) → (0, i) → (j, i)` (and `0` outside `Tri n`). -/
def pi1 {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (v : Vtx) : Vtx :=
  if v ∈ Tri n then
    (∑ p ∈ range v.2.toNat, w1 0 (P.edge ((0 : ℤ), (p : ℤ)) 0)) +
    (∑ q ∈ range v.1.toNat, w1 2 (P.edge ((q : ℤ), (v.2.toNat : ℤ)) 2))
  else 0

/-- The complementary `0`-contraction `pi0 P v := v - pi1 P v` (and `0` outside `Tri n`). -/
def pi0 {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (v : Vtx) : Vtx :=
  if v ∈ Tri n then v - pi1 P v else 0

/-- Horizontal step of `pi1`. -/
theorem pi1_step_two {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} (hed : EdgeIn n v 2) :
    pi1 P (v + u (dirZMod 2)) = pi1 P v + w1 2 (P.edge v 2) := by
  rcases v with ⟨x, y⟩
  change EdgeIn n (x, y) 2 at hed
  have h1 := hed.1; have h2 := hed.2
  simp only [dirZMod, u_two, Prod.add_def, add_zero] at h2 ⊢
  rw [edgeIn_two_iff] at hed
  simp only [pi1, h1, h2, ite_true]
  have hx : (x + 1).toNat = x.toNat + 1 := by omega
  have hxc : (x.toNat : ℤ) = x := by omega
  have hyc : (y.toNat : ℤ) = y := by omega
  rw [hx, sum_range_succ, hxc, hyc]
  ext <;> simp [add_assoc]

/-- Vertical step of `pi1`. -/
theorem pi1_step_zero {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} (hed : EdgeIn n v 0) :
    pi1 P (v + u (dirZMod 0)) = pi1 P v + w1 0 (P.edge v 0) := by
  have hnat : ∀ i : ℕ, i < n → ∀ j : ℕ, j ≤ i →
      pi1 P ((j : ℤ), ((i + 1 : ℕ) : ℤ)) =
        pi1 P ((j : ℤ), (i : ℤ)) + w1 0 (P.edge ((j : ℤ), (i : ℤ)) 0) := by
    intro i hi j hj
    induction j with
    | zero =>
      have hv1 : ((0 : ℤ), (i : ℤ)) ∈ Tri n := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
      have hv2 : ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) ∈ Tri n := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
      simp only [pi1, hv1, hv2, ite_true, Int.toNat_zero, Int.toNat_natCast, range_zero, sum_empty,
        add_zero, sum_range_succ, Nat.cast_zero]
    | succ j ih =>
      have ih' := ih (by omega)
      have htop : EdgeIn n ((j : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hbot : EdgeIn n ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hsTop := pi1_step_two P htop
      have hsBot := pi1_step_two P hbot
      have htop_eq : ((j : ℤ), (i : ℤ)) + u (dirZMod 2) = (((j + 1 : ℕ) : ℤ), (i : ℤ)) := by
        simp [dirZMod, u_two]
      have hbot_eq : ((j : ℤ), ((i + 1 : ℕ) : ℤ)) + u (dirZMod 2) =
          (((j + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_two]
      rw [htop_eq] at hsTop
      rw [hbot_eq] at hsBot
      have hup := w1_validUp (P.valid_up j i (by omega) hi)
      have hdn := w1_validDown (P.valid_down j i (by omega) hi)
      rw [hsBot, hsTop, ih']
      have heq : w1 0 (P.edge ((j : ℤ), (i : ℤ)) 0) +
          w1 2 (P.edge ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2) =
          w1 2 (P.edge ((j : ℤ), (i : ℤ)) 2) +
          w1 0 (P.edge (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0) := hup.trans hdn.symm
      rw [add_assoc, heq, ← add_assoc]
  rcases v with ⟨x, y⟩
  change EdgeIn n (x, y) 0 at hed
  rw [edgeIn_zero_iff] at hed
  have hx : (x.toNat : ℤ) = x := by omega
  have hy : (y.toNat : ℤ) = y := by omega
  have hstep : (x, y) + u (dirZMod 0) = ((x.toNat : ℤ), ((y.toNat + 1 : ℕ) : ℤ)) := by
    simp [dirZMod, u_zero]; omega
  rw [hstep, ← hx, ← hy]
  simpa [hx, hy] using hnat y.toNat (by omega) x.toNat (by omega)

/-- Diagonal step of `pi1`. -/
theorem pi1_step_one {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} (hed : EdgeIn n v 1) :
    pi1 P (v + u (dirZMod 1)) = pi1 P v + w1 1 (P.edge v 1) := by
  rcases v with ⟨x, y⟩
  change EdgeIn n (x, y) 1 at hed
  rw [edgeIn_one_iff] at hed
  have he0 : EdgeIn n (x, y) 0 := by rw [edgeIn_zero_iff]; omega
  have he2 : EdgeIn n ((x, y) + u (dirZMod 0)) 2 := by
    simp only [dirZMod, u_zero, Prod.add_def, add_zero]; rw [edgeIn_two_iff]; omega
  have hcomp : (x, y) + u (dirZMod 0) + u (dirZMod 2) = (x, y) + u (dirZMod 1) := by
    simp [dirZMod, u_zero, u_one, u_two]
  have hs0 := pi1_step_zero P he0
  have hs2 := pi1_step_two P he2
  rw [hcomp, hs0, add_assoc] at hs2
  have hx : (x.toNat : ℤ) = x := by omega
  have hy : (y.toNat : ℤ) = y := by omega
  have hup := w1_validUp (P.valid_up x.toNat y.toNat (by omega) (by omega))
  rw [hx, hy] at hup
  have hp0 : (x, y) + u (dirZMod 0) = (x, ((y.toNat + 1 : ℕ) : ℤ)) := by
    simp [dirZMod, u_zero]; omega
  rw [hp0, hup] at hs2
  exact hs2

/-- Unified step formula for `pi1` in all three canonical directions. -/
theorem pi1_step {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} {d : Fin 3} (hed : EdgeIn n v d) :
    pi1 P (v + u (dirZMod d)) = pi1 P v + w1 d (P.edge v d) := by
  match d with
  | ⟨0, _⟩ => exact pi1_step_zero P hed
  | ⟨1, _⟩ => exact pi1_step_one P hed
  | ⟨2, _⟩ => exact pi1_step_two P hed

/-- Unified step formula for `pi0` in all three canonical directions. -/
theorem pi0_step {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} {d : Fin 3} (hed : EdgeIn n v d) :
    pi0 P (v + u (dirZMod d)) = pi0 P v + w0 d (P.edge v d) := by
  simp only [pi0, hed.1, hed.2, ite_true]
  rw [pi1_step P hed, ← w1_add_w0 d (P.edge v d)]
  abel

/-- Left boundary formula for `pi1`: `pi1 P (0, i) = (0, #(J.filter (· < i)))`. -/
theorem pi1_left_bdry {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {i : ℕ} (hi : i ≤ n) :
    pi1 P ((0 : ℤ), (i : ℤ)) = ((0 : ℤ), ((J.filter (· < i)).card : ℤ)) := by
  induction i with
  | zero =>
    have hv : ((0 : ℤ), (0 : ℤ)) ∈ Tri n := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
    simp only [pi1, hv, ite_true, Nat.cast_zero, Int.toNat_zero, range_zero, sum_empty, add_zero,
      Nat.not_lt_zero, filter_false, card_empty]
    rfl
  | succ i ih =>
    have hed : EdgeIn n ((0 : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
    have hstep := pi1_step_zero P hed
    have hp1 : ((0 : ℤ), (i : ℤ)) + u (dirZMod 0) = ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) := by
      simp [dirZMod, u_zero]
    rw [hp1, ih (by omega), P.left_bdry i (by omega)] at hstep
    rw [hstep, card_filter_lt_succ]
    split_ifs <;> simp [w1, dirZMod, u_zero]

/-- Diagonal boundary formula for `pi1`: `pi1 P (i, i) = (#(K.filter (· < i)), #(K.filter (· < i)))`. -/
theorem pi1_diag_bdry {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {i : ℕ} (hi : i ≤ n) :
    pi1 P ((i : ℤ), (i : ℤ)) =
      (((K.filter (· < i)).card : ℤ), ((K.filter (· < i)).card : ℤ)) := by
  induction i with
  | zero =>
    have hv : ((0 : ℤ), (0 : ℤ)) ∈ Tri n := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
    simp only [pi1, hv, ite_true, Nat.cast_zero, Int.toNat_zero, range_zero, sum_empty, add_zero,
      Nat.not_lt_zero, filter_false, card_empty]
    rfl
  | succ i ih =>
    have hed : EdgeIn n ((i : ℤ), (i : ℤ)) 1 := by rw [edgeIn_one_iff]; omega
    have hstep := pi1_step_one P hed
    have hp1 : ((i : ℤ), (i : ℤ)) + u (dirZMod 1) =
        (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ)) := by
      simp [dirZMod, u_one]
    rw [hp1, ih (by omega), P.diag_bdry i (by omega)] at hstep
    rw [hstep, card_filter_lt_succ]
    split_ifs <;> simp [w1, dirZMod, u_one]

/-- Bottom boundary formula for `pi1`: `pi1 P (j, n) = (#(I.filter (· < j)), k)`. -/
theorem pi1_bottom_bdry {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hcJ : J.card = k)
    (P : Puzzle (k + m) I J K) {j : ℕ} (hj : j ≤ k + m) :
    pi1 P ((j : ℤ), ((k + m : ℕ) : ℤ)) = (((I.filter (· < j)).card : ℤ), (k : ℤ)) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, pi1_left_bdry P le_rfl]
    have hJf : J.filter (· < k + m) = J := by
      ext a; simp only [mem_filter]
      exact ⟨fun h => h.1, fun ha => ⟨ha, mem_range.mp (hJ ha)⟩⟩
    rw [hJf, hcJ]; simp
  | succ j ih =>
    have hed : EdgeIn (k + m) ((j : ℤ), ((k + m : ℕ) : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
    have hstep := pi1_step_two P hed
    have hp1 : ((j : ℤ), ((k + m : ℕ) : ℤ)) + u (dirZMod 2) =
        (((j + 1 : ℕ) : ℤ), ((k + m : ℕ) : ℤ)) := by
      simp [dirZMod, u_two]
    rw [hp1, ih (by omega), P.bottom_bdry j (by omega)] at hstep
    rw [hstep, card_filter_lt_succ]
    split_ifs <;> simp [w1, dirZMod, u_two]

/-- Coordinate monotonicity of `w1` and `w0`. -/
private theorem w1_zero_mono (l : PuzzleLabel) :
    0 ≤ (w1 0 l).1 ∧ 0 ≤ (w1 0 l).2 ∧ (w1 0 l).1 ≤ (w1 0 l).2 := by
  cases l <;> decide

private theorem w1_two_mono (l : PuzzleLabel) :
    0 ≤ (w1 2 l).1 ∧ (w1 2 l).2 ≤ 0 ∧ (w1 2 l).2 - (w1 2 l).1 ≤ 0 := by
  cases l <;> decide

private theorem w0_zero_mono (l : PuzzleLabel) :
    0 ≤ (w0 0 l).2 := by
  cases l <;> decide

private theorem w0_two_mono (l : PuzzleLabel) :
    0 ≤ (w0 2 l).1 ∧ (w0 2 l).2 - (w0 2 l).1 ≤ 0 := by
  cases l <;> decide

/-- `pi1 P` maps `Tri (k + m)` into `Tri k`. -/
theorem pi1_mem_tri {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hcJ : J.card = k)
    (P : Puzzle (k + m) I J K) {v : Vtx} (hv : v ∈ Tri (k + m)) :
    pi1 P v ∈ Tri k := by
  have hnat : ∀ i : ℕ, i ≤ k + m → ∀ j : ℕ, j ≤ i → pi1 P ((j : ℤ), (i : ℤ)) ∈ Tri k := by
    intro i hi j hj
    -- 1. `0 ≤ x` by walking horizontally from `(0, i)`.
    have hx0 : ∀ s : ℕ, s ≤ i → 0 ≤ (pi1 P ((s : ℤ), (i : ℤ))).1 := by
      intro s hs; induction s with
      | zero => rw [Nat.cast_zero, pi1_left_bdry P hi]
      | succ s ih =>
        have hed : EdgeIn (k + m) ((s : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
        have hstep := pi1_step_two P hed
        have hp1 : ((s : ℤ), (i : ℤ)) + u (dirZMod 2) = (((s + 1 : ℕ) : ℤ), (i : ℤ)) := by
          simp [dirZMod, u_two]
        rw [hp1] at hstep; rw [hstep, Prod.fst_add]
        linarith [ih (by omega), (w1_two_mono (P.edge ((s : ℤ), (i : ℤ)) 2)).1]
    -- 2. `x ≤ y` by walking horizontally from `(j, i)` to `(i, i)`.
    have hxy : ∀ d : ℕ, j + d ≤ i →
        (pi1 P (((j + d : ℕ) : ℤ), (i : ℤ))).2 - (pi1 P (((j + d : ℕ) : ℤ), (i : ℤ))).1 ≤
          (pi1 P ((j : ℤ), (i : ℤ))).2 - (pi1 P ((j : ℤ), (i : ℤ))).1 := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hed : EdgeIn (k + m) (((j + d : ℕ) : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
        have hstep := pi1_step_two P hed
        have hp1 : (((j + d : ℕ) : ℤ), (i : ℤ)) + u (dirZMod 2) =
            (((j + (d + 1) : ℕ) : ℤ), (i : ℤ)) := by
          simp [dirZMod, u_two]; omega
        rw [hp1] at hstep; rw [hstep, Prod.fst_add, Prod.snd_add]
        linarith [ih (by omega), (w1_two_mono (P.edge (((j + d : ℕ) : ℤ), (i : ℤ)) 2)).2.2]
    have hxy_end := hxy (i - j) (by omega)
    rw [show j + (i - j) = i by omega, pi1_diag_bdry P hi] at hxy_end
    dsimp only at hxy_end
    -- 3. `y ≤ k` by walking vertically from `(j, i)` to `(j, k + m)`.
    have hyk : ∀ d : ℕ, i + d ≤ k + m →
        (pi1 P ((j : ℤ), (i : ℤ))).2 ≤ (pi1 P ((j : ℤ), ((i + d : ℕ) : ℤ))).2 := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hed : EdgeIn (k + m) ((j : ℤ), ((i + d : ℕ) : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
        have hstep := pi1_step_zero P hed
        have hp1 : ((j : ℤ), ((i + d : ℕ) : ℤ)) + u (dirZMod 0) =
            ((j : ℤ), ((i + (d + 1) : ℕ) : ℤ)) := by
          simp [dirZMod, u_zero]; omega
        rw [hp1] at hstep; rw [hstep, Prod.snd_add]
        linarith [ih (by omega), (w1_zero_mono (P.edge ((j : ℤ), ((i + d : ℕ) : ℤ)) 0)).2.1]
    have hyk_end := hyk (k + m - i) (by omega)
    rw [show i + (k + m - i) = k + m by omega, pi1_bottom_bdry hJ hcJ P (by omega)] at hyk_end
    dsimp only at hyk_end
    exact ⟨hx0 j hj, by linarith, hyk_end⟩
  rcases v with ⟨x, y⟩
  simp only [Tri, Set.mem_ofPred_eq] at hv
  have hv' : ((x.toNat : ℤ), (y.toNat : ℤ)) = (x, y) := by ext <;> dsimp <;> omega
  rw [← hv']
  exact hnat y.toNat (by omega) x.toNat (by omega)

/-- `pi0 P` maps `Tri (k + m)` into `Tri m`. -/
theorem pi0_mem_tri {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hcJ : J.card = k)
    (P : Puzzle (k + m) I J K) {v : Vtx} (hv : v ∈ Tri (k + m)) :
    pi0 P v ∈ Tri m := by
  have hnat : ∀ i : ℕ, i ≤ k + m → ∀ j : ℕ, j ≤ i → pi0 P ((j : ℤ), (i : ℤ)) ∈ Tri m := by
    intro i hi j hj
    have hx0 : ∀ s : ℕ, s ≤ i → 0 ≤ (pi0 P ((s : ℤ), (i : ℤ))).1 := by
      intro s hs; induction s with
      | zero =>
        have htri : ((0 : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
        simp [pi0, htri, pi1_left_bdry P hi]
      | succ s ih =>
        have hed : EdgeIn (k + m) ((s : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
        have hstep := pi0_step P hed
        have hp1 : ((s : ℤ), (i : ℤ)) + u (dirZMod 2) = (((s + 1 : ℕ) : ℤ), (i : ℤ)) := by
          simp [dirZMod, u_two]
        rw [hp1] at hstep; rw [hstep, Prod.fst_add]
        linarith [ih (by omega), (w0_two_mono (P.edge ((s : ℤ), (i : ℤ)) 2)).1]
    have hxy : ∀ d : ℕ, j + d ≤ i →
        (pi0 P (((j + d : ℕ) : ℤ), (i : ℤ))).2 - (pi0 P (((j + d : ℕ) : ℤ), (i : ℤ))).1 ≤
          (pi0 P ((j : ℤ), (i : ℤ))).2 - (pi0 P ((j : ℤ), (i : ℤ))).1 := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hed : EdgeIn (k + m) (((j + d : ℕ) : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
        have hstep := pi0_step P hed
        have hp1 : (((j + d : ℕ) : ℤ), (i : ℤ)) + u (dirZMod 2) =
            (((j + (d + 1) : ℕ) : ℤ), (i : ℤ)) := by
          simp [dirZMod, u_two]; omega
        rw [hp1] at hstep; rw [hstep, Prod.fst_add, Prod.snd_add]
        linarith [ih (by omega), (w0_two_mono (P.edge (((j + d : ℕ) : ℤ), (i : ℤ)) 2)).2]
    have hxy_end := hxy (i - j) (by omega)
    have hdiag_tri : ((i : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
    have hpi0_diag : pi0 P ((i : ℤ), (i : ℤ)) =
        ((i : ℤ) - ((K.filter (· < i)).card : ℤ), (i : ℤ) - ((K.filter (· < i)).card : ℤ)) := by
      simp [pi0, hdiag_tri, pi1_diag_bdry P hi]
    rw [show j + (i - j) = i by omega, hpi0_diag] at hxy_end
    dsimp only at hxy_end
    have hyk : ∀ d : ℕ, i + d ≤ k + m →
        (pi0 P ((j : ℤ), (i : ℤ))).2 ≤ (pi0 P ((j : ℤ), ((i + d : ℕ) : ℤ))).2 := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        have hed : EdgeIn (k + m) ((j : ℤ), ((i + d : ℕ) : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
        have hstep := pi0_step P hed
        have hp1 : ((j : ℤ), ((i + d : ℕ) : ℤ)) + u (dirZMod 0) =
            ((j : ℤ), ((i + (d + 1) : ℕ) : ℤ)) := by
          simp [dirZMod, u_zero]; omega
        rw [hp1] at hstep; rw [hstep, Prod.snd_add]
        linarith [ih (by omega), w0_zero_mono (P.edge ((j : ℤ), ((i + d : ℕ) : ℤ)) 0)]
    have hyk_end := hyk (k + m - i) (by omega)
    have hbot_tri : ((j : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
      ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
    have hpi0_bot : (pi0 P ((j : ℤ), ((k + m : ℕ) : ℤ))).2 = (m : ℤ) := by
      have hbot := pi1_bottom_bdry hJ hcJ P (show j ≤ k + m by omega)
      simp only [pi0, hbot_tri, ite_true, hbot, Prod.snd_sub]
      push_cast; ring
    rw [show i + (k + m - i) = k + m by omega, hpi0_bot] at hyk_end
    exact ⟨hx0 j hj, by linarith, hyk_end⟩
  rcases v with ⟨x, y⟩
  simp only [Tri, Set.mem_ofPred_eq] at hv
  have hv' : ((x.toNat : ℤ), (y.toNat : ℤ)) = (x, y) := by ext <;> dsimp <;> omega
  rw [← hv']
  exact hnat y.toNat (by omega) x.toNat (by omega)

/-- The discrete Green potential `pot P : Vtx → ℤ` integrating `L(pi0 P ·, w1 · (P.edge · ·))`
along `(0, 0) → (0, i) → (j, i)` (and `0` outside `Tri n`). -/
def pot {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K) (v : Vtx) : ℤ :=
  if v ∈ Tri n then
    (∑ p ∈ range v.2.toNat, legendrePair (pi0 P ((0 : ℤ), (p : ℤ)))
      (w1 0 (P.edge ((0 : ℤ), (p : ℤ)) 0))) +
    (∑ q ∈ range v.1.toNat, legendrePair (pi0 P ((q : ℤ), (v.2.toNat : ℤ)))
      (w1 2 (P.edge ((q : ℤ), (v.2.toNat : ℤ)) 2)))
  else 0

/-- Horizontal step of `pot`. -/
theorem pot_step_two {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} (hed : EdgeIn n v 2) :
    pot P (v + u (dirZMod 2)) = pot P v + legendrePair (pi0 P v) (w1 2 (P.edge v 2)) := by
  rcases v with ⟨x, y⟩
  change EdgeIn n (x, y) 2 at hed
  have h1 := hed.1; have h2 := hed.2
  simp only [dirZMod, u_two, Prod.add_def, add_zero] at h2 ⊢
  rw [edgeIn_two_iff] at hed
  simp only [pot, h1, h2, ite_true]
  have hx : (x + 1).toNat = x.toNat + 1 := by omega
  have hxc : (x.toNat : ℤ) = x := by omega
  have hyc : (y.toNat : ℤ) = y := by omega
  rw [hx, sum_range_succ, hxc, hyc, add_assoc]

/-- Vertical step of `pot` (discrete Green's theorem via `legendrePair_validUp`/`Down`). -/
theorem pot_step_zero {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} (hed : EdgeIn n v 0) :
    pot P (v + u (dirZMod 0)) = pot P v + legendrePair (pi0 P v) (w1 0 (P.edge v 0)) := by
  have hnat : ∀ i : ℕ, i < n → ∀ j : ℕ, j ≤ i →
      pot P ((j : ℤ), ((i + 1 : ℕ) : ℤ)) =
        pot P ((j : ℤ), (i : ℤ)) +
          legendrePair (pi0 P ((j : ℤ), (i : ℤ))) (w1 0 (P.edge ((j : ℤ), (i : ℤ)) 0)) := by
    intro i hi j hj
    induction j with
    | zero =>
      have hv1 : ((0 : ℤ), (i : ℤ)) ∈ Tri n := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
      have hv2 : ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) ∈ Tri n := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
      simp only [pot, hv1, hv2, ite_true, Int.toNat_zero, Int.toNat_natCast, range_zero, sum_empty,
        add_zero, sum_range_succ, Nat.cast_zero]
    | succ j ih =>
      have ih' := ih (by omega)
      have htop : EdgeIn n ((j : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hbot : EdgeIn n ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have hleft : EdgeIn n ((j : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have hsTop := pot_step_two P htop
      have hsBot := pot_step_two P hbot
      have htop_eq : ((j : ℤ), (i : ℤ)) + u (dirZMod 2) = (((j + 1 : ℕ) : ℤ), (i : ℤ)) := by
        simp [dirZMod, u_two]
      have hbot_eq : ((j : ℤ), ((i + 1 : ℕ) : ℤ)) + u (dirZMod 2) =
          (((j + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_two]
      have hleft_eq : ((j : ℤ), (i : ℤ)) + u (dirZMod 0) = ((j : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_zero]
      rw [htop_eq] at hsTop
      rw [hbot_eq] at hsBot
      have hrL := pi0_step P hleft; rw [hleft_eq] at hrL
      have hrT := pi0_step P htop; rw [htop_eq] at hrT
      have hup_w := w1_validUp (P.valid_up j i (by omega) hi)
      have hdn_w := w1_validDown (P.valid_down j i (by omega) hi)
      have hup_L := legendrePair_validUp (P.valid_up j i (by omega) hi)
      have hdn_L := legendrePair_validDown (P.valid_down j i (by omega) hi)
      rw [hsBot, hsTop, ih', hrL, hrT, legendrePair_add_left, legendrePair_add_left,
        hup_L, hdn_L, add_zero, add_zero]
      have hsum :
          legendrePair (pi0 P ((j : ℤ), (i : ℤ))) (w1 0 (P.edge ((j : ℤ), (i : ℤ)) 0)) +
            legendrePair (pi0 P ((j : ℤ), (i : ℤ))) (w1 2 (P.edge ((j : ℤ), ((i + 1 : ℕ) : ℤ)) 2)) =
          legendrePair (pi0 P ((j : ℤ), (i : ℤ))) (w1 2 (P.edge ((j : ℤ), (i : ℤ)) 2)) +
            legendrePair (pi0 P ((j : ℤ), (i : ℤ))) (w1 0 (P.edge (((j + 1 : ℕ) : ℤ), (i : ℤ)) 0)) := by
        rw [← legendrePair_add_right, ← legendrePair_add_right, hup_w, hdn_w]
      linarith
  rcases v with ⟨x, y⟩
  change EdgeIn n (x, y) 0 at hed
  rw [edgeIn_zero_iff] at hed
  have hx : (x.toNat : ℤ) = x := by omega
  have hy : (y.toNat : ℤ) = y := by omega
  have hstep : (x, y) + u (dirZMod 0) = ((x.toNat : ℤ), ((y.toNat + 1 : ℕ) : ℤ)) := by
    simp [dirZMod, u_zero]; omega
  rw [hstep, ← hx, ← hy]
  simpa [hx, hy] using hnat y.toNat (by omega) x.toNat (by omega)

/-- Diagonal step of `pot`. -/
theorem pot_step_one {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} (hed : EdgeIn n v 1) :
    pot P (v + u (dirZMod 1)) = pot P v + legendrePair (pi0 P v) (w1 1 (P.edge v 1)) := by
  rcases v with ⟨x, y⟩
  change EdgeIn n (x, y) 1 at hed
  rw [edgeIn_one_iff] at hed
  have he0 : EdgeIn n (x, y) 0 := by rw [edgeIn_zero_iff]; omega
  have he2 : EdgeIn n ((x, y) + u (dirZMod 0)) 2 := by
    simp only [dirZMod, u_zero, Prod.add_def, add_zero]; rw [edgeIn_two_iff]; omega
  have hcomp : (x, y) + u (dirZMod 0) + u (dirZMod 2) = (x, y) + u (dirZMod 1) := by
    simp [dirZMod, u_zero, u_one, u_two]
  have hs0 := pot_step_zero P he0
  have hs2 := pot_step_two P he2
  have hr0 := pi0_step P he0
  rw [hcomp, hs0, hr0, legendrePair_add_left] at hs2
  have hx : (x.toNat : ℤ) = x := by omega
  have hy : (y.toNat : ℤ) = y := by omega
  have hp0 : (x, y) + u (dirZMod 0) = (x, ((y.toNat + 1 : ℕ) : ℤ)) := by
    simp [dirZMod, u_zero]; omega
  have hup_w := w1_validUp (P.valid_up x.toNat y.toNat (by omega) (by omega))
  have hup_L := legendrePair_validUp (P.valid_up x.toNat y.toNat (by omega) (by omega))
  rw [hx, hy] at hup_w hup_L
  rw [hp0, hup_L, add_zero, add_assoc, ← legendrePair_add_right, hup_w] at hs2
  exact hs2

/-- Unified step formula for `pot` in all three canonical directions. -/
theorem pot_step {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} {d : Fin 3} (hed : EdgeIn n v d) :
    pot P (v + u (dirZMod d)) = pot P v + legendrePair (pi0 P v) (w1 d (P.edge v d)) := by
  match d with
  | ⟨0, _⟩ => exact pot_step_zero P hed
  | ⟨1, _⟩ => exact pot_step_one P hed
  | ⟨2, _⟩ => exact pot_step_two P hed

/-- Oriented `ZMod 6` step increments `(Δq, Δr)` along any edge `v → v + u m` in `Tri n`. -/
private theorem pot_step_zmod6 {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v : Vtx} {m : ZMod 6} (hv : v ∈ Tri n) (hv' : v + u m ∈ Tri n) :
    pot P (v + u m) - pot P v = legendrePair (pi0 P v) (pi1 P (v + u m) - pi1 P v) ∧
    (pi1 P (v + u m) - pi1 P v = 0 ∨ pi1 P (v + u m) - pi1 P v = u m ∨
      pi1 P (v + u m) - pi1 P v = u (m + 1)) ∧
    (pi0 P (v + u m) - pi0 P v = 0 ∨ pi0 P (v + u m) - pi0 P v = u m ∨
      pi0 P (v + u m) - pi0 P v = u (m - 1)) := by
  rcases zmod6_cases m with rfl | rfl | rfl | rfl | rfl | rfl
  · have hed : EdgeIn n v 0 := ⟨hv, hv'⟩
    rw [show (0 : ZMod 6) = dirZMod 0 from rfl, pot_step P hed, pi1_step P hed, pi0_step P hed,
      add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
    refine ⟨rfl, ?_, ?_⟩ <;> cases P.edge v 0 <;> simp [w1, w0, dirZMod]
  · have hed : EdgeIn n v 1 := ⟨hv, hv'⟩
    rw [show (1 : ZMod 6) = dirZMod 1 from rfl, pot_step P hed, pi1_step P hed, pi0_step P hed,
      add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
    refine ⟨rfl, ?_, ?_⟩ <;> cases P.edge v 1 <;> simp [w1, w0, dirZMod]
  · have hed : EdgeIn n v 2 := ⟨hv, hv'⟩
    rw [show (2 : ZMod 6) = dirZMod 2 from rfl, pot_step P hed, pi1_step P hed, pi0_step P hed,
      add_sub_cancel_left, add_sub_cancel_left, add_sub_cancel_left]
    refine ⟨rfl, ?_, ?_⟩ <;> cases P.edge v 2 <;> simp [w1, w0, dirZMod]
  · have hback : v + u 3 + u (dirZMod 0) = v := by
      rw [add_assoc, show dirZMod 0 = 0 from rfl, show (3 : ZMod 6) = 0 + 3 by decide, u_neg,
        neg_add_cancel, add_zero]
    have hed : EdgeIn n (v + u 3) 0 := ⟨hv', by rwa [hback]⟩
    have hpot := pot_step P hed; have h1 := pi1_step P hed; have h0 := pi0_step P hed
    rw [hback] at hpot h1 h0
    have hdq : pi1 P (v + u 3) - pi1 P v = -w1 0 (P.edge (v + u 3) 0) := by rw [h1]; abel
    have hdr : pi0 P (v + u 3) - pi0 P v = -w0 0 (P.edge (v + u 3) 0) := by rw [h0]; abel
    have hnegR : ∀ a b : Vtx, legendrePair a (-b) = -legendrePair a b := fun a b => by
      simp only [legendrePair, Prod.fst_neg, Prod.snd_neg]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdq, hpot, h0, legendrePair_add_left, hnegR, hnegR, legendrePair_w0_w1]; ring
    · rw [hdq]; cases P.edge (v + u 3) 0 <;> simp only [w1, dirZMod]
      · left; rfl
      · right; left; rw [show (3 : ZMod 6) = 0 + 3 by decide, u_neg]
      · right; right; rw [show (3 + 1 : ZMod 6) = (0 + 1) + 3 by decide, u_neg]
    · rw [hdr]; cases P.edge (v + u 3) 0 <;> simp only [w0, dirZMod]
      · right; left; rw [show (3 : ZMod 6) = 0 + 3 by decide, u_neg]
      · left; rfl
      · right; right; rw [show (3 - 1 : ZMod 6) = (0 - 1) + 3 by decide, u_neg]
  · have hback : v + u 4 + u (dirZMod 1) = v := by
      rw [add_assoc, show dirZMod 1 = 1 from rfl, show (4 : ZMod 6) = 1 + 3 by decide, u_neg,
        neg_add_cancel, add_zero]
    have hed : EdgeIn n (v + u 4) 1 := ⟨hv', by rwa [hback]⟩
    have hpot := pot_step P hed; have h1 := pi1_step P hed; have h0 := pi0_step P hed
    rw [hback] at hpot h1 h0
    have hdq : pi1 P (v + u 4) - pi1 P v = -w1 1 (P.edge (v + u 4) 1) := by rw [h1]; abel
    have hdr : pi0 P (v + u 4) - pi0 P v = -w0 1 (P.edge (v + u 4) 1) := by rw [h0]; abel
    have hnegR : ∀ a b : Vtx, legendrePair a (-b) = -legendrePair a b := fun a b => by
      simp only [legendrePair, Prod.fst_neg, Prod.snd_neg]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdq, hpot, h0, legendrePair_add_left, hnegR, hnegR, legendrePair_w0_w1]; ring
    · rw [hdq]; cases P.edge (v + u 4) 1 <;> simp only [w1, dirZMod]
      · left; rfl
      · right; left; rw [show (4 : ZMod 6) = 1 + 3 by decide, u_neg]
      · right; right; rw [show (4 + 1 : ZMod 6) = (1 + 1) + 3 by decide, u_neg]
    · rw [hdr]; cases P.edge (v + u 4) 1 <;> simp only [w0, dirZMod]
      · right; left; rw [show (4 : ZMod 6) = 1 + 3 by decide, u_neg]
      · left; rfl
      · right; right; rw [show (4 - 1 : ZMod 6) = (1 - 1) + 3 by decide, u_neg]
  · have hback : v + u 5 + u (dirZMod 2) = v := by
      rw [add_assoc, show dirZMod 2 = 2 from rfl, show (5 : ZMod 6) = 2 + 3 by decide, u_neg,
        neg_add_cancel, add_zero]
    have hed : EdgeIn n (v + u 5) 2 := ⟨hv', by rwa [hback]⟩
    have hpot := pot_step P hed; have h1 := pi1_step P hed; have h0 := pi0_step P hed
    rw [hback] at hpot h1 h0
    have hdq : pi1 P (v + u 5) - pi1 P v = -w1 2 (P.edge (v + u 5) 2) := by rw [h1]; abel
    have hdr : pi0 P (v + u 5) - pi0 P v = -w0 2 (P.edge (v + u 5) 2) := by rw [h0]; abel
    have hnegR : ∀ a b : Vtx, legendrePair a (-b) = -legendrePair a b := fun a b => by
      simp only [legendrePair, Prod.fst_neg, Prod.snd_neg]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hdq, hpot, h0, legendrePair_add_left, hnegR, hnegR, legendrePair_w0_w1]; ring
    · rw [hdq]; cases P.edge (v + u 5) 2 <;> simp only [w1, dirZMod]
      · left; rfl
      · right; left; rw [show (5 : ZMod 6) = 2 + 3 by decide, u_neg]
      · right; right; rw [show (5 + 1 : ZMod 6) = (2 + 1) + 3 by decide, u_neg]
    · rw [hdr]; cases P.edge (v + u 5) 2 <;> simp only [w0, dirZMod]
      · right; left; rw [show (5 : ZMod 6) = 2 + 3 by decide, u_neg]
      · left; rfl
      · right; right; rw [show (5 - 1 : ZMod 6) = (2 - 1) + 3 by decide, u_neg]

/-- Nonnegativity of `L(Δr, Δq)` for a step in direction `m₁` followed by a step in direction
`m₂ ∈ {m₁, m₁ - 1}`. -/
private theorem legendrePair_step_nonneg {m₁ m₂ : ZMod 6} (hm : m₂ = m₁ ∨ m₂ = m₁ - 1)
    {dr dq : Vtx}
    (hdr : dr = 0 ∨ dr = u m₁ ∨ dr = u (m₁ - 1))
    (hdq : dq = 0 ∨ dq = u m₂ ∨ dq = u (m₂ + 1)) :
    0 ≤ legendrePair dr dq := by
  have htable : ∀ a b : ZMod 6,
      (b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a - 1) → 0 ≤ legendrePair (u a) (u b) := by
    decide
  rcases hdr with rfl | rfl | rfl
  · simp [legendrePair]
  · rcases hdq with rfl | rfl | rfl
    · simp [legendrePair]
    · exact htable m₁ m₂ (by rcases hm with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))])
    · exact htable m₁ (m₂ + 1) (by
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (by ring))
  · rcases hdq with rfl | rfl | rfl
    · simp [legendrePair]
    · exact htable (m₁ - 1) m₂ (by
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inl rfl)
    · exact htable (m₁ - 1) (m₂ + 1) (by
        rcases hm with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (by ring)))
        · exact Or.inr (Or.inl (by ring)))

/-- **Global Legendre inequality for the discrete Green potential**: for every puzzle `P` and
every pair of vertices `v, w ∈ Tri n`,
`pot P w - pot P v ≥ L(pi0 P v, pi1 P w - pi1 P v)`. -/
theorem pot_legendre_ineq {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v w : Vtx} (hv : v ∈ Tri n) (hw : w ∈ Tri n) :
    legendrePair (pi0 P v) (pi1 P w - pi1 P v) ≤ pot P w - pot P v := by
  obtain ⟨m, c₁, c₂, hdeq, hin⟩ := tri_cone_decomp hv hw
  -- Walk first along `c₂ • u (m + 1)` from `v` to `v_mid`, then `c₁ • u m` to `w`.
  have hseg : ∀ (a : Vtx) (dir : ZMod 6) (c : ℕ),
      (∀ t ≤ c, a + (t : ℤ) • u dir ∈ Tri n) →
      legendrePair (pi0 P a) (pi1 P (a + (c : ℤ) • u dir) - pi1 P a) ≤
        pot P (a + (c : ℤ) • u dir) - pot P a ∧
      (∀ dq : Vtx, (dq = 0 ∨ dq = u dir ∨ dq = u (dir + 1) ∨
          dq = u (dir - 1)) →
        0 ≤ legendrePair (pi0 P (a + (c : ℤ) • u dir) - pi0 P a) dq) := by
    intro a dir c hac
    induction c with
    | zero =>
      simp only [Nat.cast_zero, zero_smul, add_zero, sub_self]
      exact ⟨by simp [legendrePair], fun _ _ => by simp [legendrePair]⟩
    | succ c ih =>
      obtain ⟨hpot_c, hdr_c⟩ := ih (fun t ht => hac t (by omega))
      have ha_c : a + (c : ℤ) • u dir ∈ Tri n := hac c (by omega)
      have ha_c1 : a + (c : ℤ) • u dir + u dir ∈ Tri n := by
        have heq : a + (c : ℤ) • u dir + u dir = a + ((c + 1 : ℕ) : ℤ) • u dir := by
          push_cast; rw [add_smul, one_smul, add_assoc]
        rw [heq]; exact hac (c + 1) le_rfl
      obtain ⟨hstep, hdq, hdr⟩ := pot_step_zmod6 P ha_c ha_c1
      have heq : a + ((c + 1 : ℕ) : ℤ) • u dir = a + (c : ℤ) • u dir + u dir := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [heq]
      refine ⟨?_, ?_⟩
      · have hnonneg :
            0 ≤ legendrePair (pi0 P (a + (c : ℤ) • u dir) - pi0 P a)
              (pi1 P (a + (c : ℤ) • u dir + u dir) - pi1 P (a + (c : ℤ) • u dir)) :=
          hdr_c _ (by
            rcases hdq with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h)))
        have hsplit :
            pi1 P (a + (c : ℤ) • u dir + u dir) - pi1 P a =
              (pi1 P (a + (c : ℤ) • u dir) - pi1 P a) +
                (pi1 P (a + (c : ℤ) • u dir + u dir) - pi1 P (a + (c : ℤ) • u dir)) := by abel
        rw [hsplit, legendrePair_add_right]
        rw [legendrePair_sub_left] at hnonneg
        linarith
      · intro dq hdq'
        have hsplit :
            pi0 P (a + (c : ℤ) • u dir + u dir) - pi0 P a =
              (pi0 P (a + (c : ℤ) • u dir) - pi0 P a) +
                (pi0 P (a + (c : ℤ) • u dir + u dir) - pi0 P (a + (c : ℤ) • u dir)) := by abel
        rw [hsplit, legendrePair_add_left]
        have h1 := hdr_c dq hdq'
        have h2 : 0 ≤ legendrePair (pi0 P (a + (c : ℤ) • u dir + u dir) -
            pi0 P (a + (c : ℤ) • u dir)) dq := by
          rcases hdq' with rfl | rfl | rfl | rfl
          · exact legendrePair_step_nonneg (Or.inl rfl) hdr (Or.inl rfl)
          · exact legendrePair_step_nonneg (Or.inl rfl) hdr (Or.inr (Or.inl rfl))
          · exact legendrePair_step_nonneg (Or.inl rfl) hdr (Or.inr (Or.inr rfl))
          · exact legendrePair_step_nonneg (Or.inr rfl) hdr (Or.inr (Or.inl rfl))
        linarith
  set vmid : Vtx := v + (c₂ : ℤ) • u (m + 1)
  have hseg1 := hseg v (m + 1) c₂ (fun t ht => by
    have := hin 0 (Nat.zero_le _) t ht; simpa using this)
  have hseg2_aux : ∀ (s : ℕ), s ≤ c₁ →
      legendrePair (pi0 P v) (pi1 P (vmid + (s : ℤ) • u m) - pi1 P v) ≤
        pot P (vmid + (s : ℤ) • u m) - pot P v := by
    intro s hs
    induction s with
    | zero => simpa [vmid] using hseg1.1
    | succ s ih =>
      have hprev := ih (by omega)
      have hv_s : vmid + (s : ℤ) • u m ∈ Tri n := by
        have := hin s (by omega) c₂ le_rfl
        simpa only [vmid, add_right_comm] using this
      have hv_s1 : vmid + (s : ℤ) • u m + u m ∈ Tri n := by
        have heq : vmid + (s : ℤ) • u m + u m = vmid + ((s + 1 : ℕ) : ℤ) • u m := by
          push_cast; rw [add_smul, one_smul, add_assoc]
        rw [heq]
        have := hin (s + 1) hs c₂ le_rfl
        simpa only [vmid, add_right_comm] using this
      obtain ⟨hstep, hdq, _⟩ := pot_step_zmod6 P hv_s hv_s1
      have hseg2 := (hseg vmid m s (fun t ht => by
        have := hin t (by omega) c₂ le_rfl
        simpa only [vmid, add_right_comm] using this)).2
      have hnonneg1 :
          0 ≤ legendrePair (pi0 P vmid - pi0 P v)
            (pi1 P (vmid + (s : ℤ) • u m + u m) - pi1 P (vmid + (s : ℤ) • u m)) := by
        refine hseg1.2 _ ?_
        rcases hdq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (by rw [h]; ring_nf)))
        · exact Or.inr (Or.inl h)
      have hnonneg2 :
          0 ≤ legendrePair (pi0 P (vmid + (s : ℤ) • u m) - pi0 P vmid)
            (pi1 P (vmid + (s : ℤ) • u m + u m) - pi1 P (vmid + (s : ℤ) • u m)) := by
        refine hseg2 _ ?_
        rcases hdq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      have heq : vmid + ((s + 1 : ℕ) : ℤ) • u m = vmid + (s : ℤ) • u m + u m := by
        push_cast; rw [add_smul, one_smul]; abel
      rw [heq]
      have hqsplit :
          pi1 P (vmid + (s : ℤ) • u m + u m) - pi1 P v =
            (pi1 P (vmid + (s : ℤ) • u m) - pi1 P v) +
              (pi1 P (vmid + (s : ℤ) • u m + u m) - pi1 P (vmid + (s : ℤ) • u m)) := by abel
      rw [hqsplit, legendrePair_add_right]
      rw [legendrePair_sub_left] at hnonneg1 hnonneg2
      linarith
  have hw_eq : vmid + (c₁ : ℤ) • u m = w := by
    simp only [vmid]; rw [hdeq]; abel
  have hfinal := hseg2_aux c₁ le_rfl
  rwa [hw_eq] at hfinal

/-- Descent of `pot P`: if `pi1 P v = pi1 P w`, then `pot P v = pot P w`. -/
theorem pot_eq_of_pi1_eq {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    {v w : Vtx} (hv : v ∈ Tri n) (hw : w ∈ Tri n) (heq : pi1 P v = pi1 P w) :
    pot P v = pot P w := by
  have h1 := pot_legendre_ineq P hv hw
  have h2 := pot_legendre_ineq P hw hv
  rw [heq, sub_self, show legendrePair (pi0 P v) 0 = 0 by simp [legendrePair]] at h1
  rw [← heq, sub_self, show legendrePair (pi0 P w) 0 = 0 by simp [legendrePair]] at h2
  omega

/-! ### Edge lifting and surjectivity of `pi1` -/

private theorem validUp_cases_LR {eL eB eR : PuzzleLabel}
    (hv : ValidUp eL eB eR) (hL : eL ≠ .zero) (hR : eR ≠ .zero) :
    (eL = .one ∨ eL = .ten) ∧ eR = .one := by
  revert eL eB eR hv hL hR; decide

private theorem validUp_cases_BR {eL eB eR : PuzzleLabel}
    (hv : ValidUp eL eB eR) (hB : eB ≠ .zero) (hR : eR ≠ .zero) :
    eB = .one ∧ (eR = .one ∨ eR = .ten) := by
  revert eL eB eR hv hB hR; decide

private theorem validUp_cases_LB {eL eB eR : PuzzleLabel}
    (hv : ValidUp eL eB eR) (hL : eL ≠ .zero) (hB : eB ≠ .zero) :
    eL = .one ∧ (eB = .one ∨ eB = .ten) := by
  revert eL eB eR hv hL hB; decide

private theorem validDown_eT_of_eR_ten {eT eR eD : PuzzleLabel}
    (hv : ValidDown eT eR eD) (hR : eR = .ten) : eT = .zero := by
  revert eT eR eD hv hR; decide

private theorem validDown_eR_of_eD_ten {eT eR eD : PuzzleLabel}
    (hv : ValidDown eT eR eD) (hD : eD = .ten) : eR = .zero := by
  revert eT eR eD hv hD; decide

private theorem validDown_eD_of_eT_ten {eT eR eD : PuzzleLabel}
    (hv : ValidDown eT eR eD) (hT : eT = .ten) : eD = .zero := by
  revert eT eR eD hv hT; decide

/-- Every vertical edge of `Tri k` lifts to a vertical `.one`-edge of `P` under `pi1`. -/
theorem pi1_lift_zero {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hcJ : J.card = k) (P : Puzzle (k + m) I J K)
    {p : Vtx} (hed : EdgeIn k p 0) :
    ∃ v : Vtx, EdgeIn (k + m) v 0 ∧ pi1 P v = p ∧ P.edge v 0 = .one := by
  rcases p with ⟨a, b⟩
  rw [edgeIn_zero_iff] at hed
  set S : Finset Vtx := (triFinset (k + m)).filter fun v =>
    (pi1 P v).1 ≤ a ∧ (pi1 P v).2 - (pi1 P v).1 ≤ b - a
  have hS_ne : S.Nonempty := by
    refine ⟨((0 : ℤ), (0 : ℤ)), ?_⟩
    have h0 : ((0 : ℤ), (0 : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
    have hpi : pi1 P ((0 : ℤ), (0 : ℤ)) = (0, 0) := by
      simpa using pi1_left_bdry P (i := 0) (Nat.zero_le _)
    simp only [S, mem_filter, mem_triFinset, h0, hpi, true_and]; omega
  let score : Vtx → ℕ := fun v =>
    (((k + m : ℕ) : ℤ) - v.2).toNat * (k + m + 1) + v.1.toNat
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image score hS_ne
  rcases v with ⟨x, y⟩
  simp only [S, mem_filter, mem_triFinset] at hvS
  obtain ⟨hvtri, hx1, hdiff1⟩ := hvS
  have hvtri' : 0 ≤ x ∧ x ≤ y ∧ y ≤ ((k + m : ℕ) : ℤ) := hvtri
  have hy_lt : y < ((k + m : ℕ) : ℤ) := by
    by_contra hge
    have hyeq : y = ((k + m : ℕ) : ℤ) := by omega
    have hbot := pi1_bottom_bdry hJ hcJ P (j := x.toNat) (by omega)
    have hxc : (x.toNat : ℤ) = x := by omega
    rw [hyeq, ← hxc, hbot] at hx1 hdiff1
    dsimp only at hx1 hdiff1; omega
  have hed0 : EdgeIn (k + m) (x, y) 0 := by rw [edgeIn_zero_iff]; omega
  have hed1 : EdgeIn (k + m) (x, y) 1 := by rw [edgeIn_one_iff]; omega
  have hp0 : (x, y) + u (dirZMod 0) = (x, y + 1) := by simp [dirZMod, u_zero]
  have hp1 : (x, y) + u (dirZMod 1) = (x + 1, y + 1) := by simp [dirZMod, u_one]
  have htri0 : (x, y + 1) ∈ Tri (k + m) := by rw [← hp0]; exact hed0.2
  have htri1 : (x + 1, y + 1) ∈ Tri (k + m) := by rw [← hp1]; exact hed1.2
  have hnot0 : (x, y + 1) ∉ S := by
    intro hmem
    have hle := hvmin _ hmem
    dsimp only [score] at hle
    have h1 : (((k + m : ℕ) : ℤ) - y).toNat = (((k + m : ℕ) : ℤ) - (y + 1)).toNat + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul] at hle; omega
  have hnot1 : (x + 1, y + 1) ∉ S := by
    intro hmem
    have hle := hvmin _ hmem
    dsimp only [score] at hle
    have h1 : (((k + m : ℕ) : ℤ) - y).toNat = (((k + m : ℕ) : ℤ) - (y + 1)).toNat + 1 := by omega
    have h2 : (x + 1).toNat = x.toNat + 1 := by omega
    rw [h1, h2, Nat.add_mul, Nat.one_mul] at hle; omega
  have hstep0 := pi1_step P hed0
  have hstep1 := pi1_step P hed1
  rw [hp0] at hstep0; rw [hp1] at hstep1
  have he1_ne : P.edge (x, y) 1 ≠ .zero := by
    intro h0; apply hnot1
    simp only [S, mem_filter, mem_triFinset, htri1, hstep1, h0, w1, add_zero, true_and]
    exact ⟨hx1, hdiff1⟩
  have he0_ne : P.edge (x, y) 0 ≠ .zero := by
    intro h0; apply hnot0
    simp only [S, mem_filter, mem_triFinset, htri0, hstep0, h0, w1, add_zero, true_and]
    exact ⟨hx1, hdiff1⟩
  have hvu := P.valid_up x.toNat y.toNat (by omega) (by omega)
  have hxc : (x.toNat : ℤ) = x := by omega
  have hyc : (y.toNat : ℤ) = y := by omega
  rw [hxc, hyc] at hvu
  obtain ⟨he0_cases, he1_one⟩ := validUp_cases_LR hvu he0_ne he1_ne
  have he0_one : P.edge (x, y) 0 = .one := by
    rcases he0_cases with h | hten
    · exact h
    · exfalso
      have hrh := P.rhombIn_of_ten hten
      rw [show dirZMod 0 = 0 from rfl, rhombIn_zero_iff] at hrh
      have hvd := P.valid_down (x - 1).toNat y.toNat (by omega) (by omega)
      have hx1c : ((x - 1).toNat : ℤ) = x - 1 := by omega
      have hx1c' : (((x - 1).toNat + 1 : ℕ) : ℤ) = x := by omega
      rw [hx1c, hx1c', hyc] at hvd
      have heT_zero : P.edge (x - 1, y) 2 = .zero := validDown_eT_of_eR_ten hvd hten
      have hed2 : EdgeIn (k + m) (x - 1, y) 2 := by rw [edgeIn_two_iff]; omega
      have hstep2 := pi1_step P hed2
      have hp2 : (x - 1, y) + u (dirZMod 2) = (x, y) := by simp [dirZMod, u_two]
      rw [hp2, heT_zero] at hstep2
      have hpi_eq : pi1 P (x - 1, y) = pi1 P (x, y) := by simpa [w1] using hstep2.symm
      have hmem : (x - 1, y) ∈ S := by
        simp only [S, mem_filter, mem_triFinset, hed2.1, hpi_eq, true_and]
        exact ⟨hx1, hdiff1⟩
      have hle := hvmin _ hmem
      dsimp only [score] at hle; omega
  have hx_eq : (pi1 P (x, y)).1 = a := by
    by_contra hne
    apply hnot1
    simp only [S, mem_filter, mem_triFinset, htri1, hstep1, he1_one,
      show w1 1 .one = (1, 1) by decide, Prod.add_def, true_and]
    omega
  have hdiff_eq : (pi1 P (x, y)).2 - (pi1 P (x, y)).1 = b - a := by
    by_contra hne
    apply hnot0
    simp only [S, mem_filter, mem_triFinset, htri0, hstep0, he0_one,
      show w1 0 .one = (0, 1) by decide, Prod.add_def, add_zero, true_and]
    omega
  refine ⟨(x, y), hed0, ?_, he0_one⟩
  ext <;> dsimp <;> omega

/-- Every diagonal edge of `Tri k` lifts to a diagonal `.one`-edge of `P` under `pi1`. -/
theorem pi1_lift_one {k m : ℕ} {I J K : Finset ℕ}
    (hK : K ⊆ range (k + m)) (hcK : K.card = k) (P : Puzzle (k + m) I J K)
    {p : Vtx} (hed : EdgeIn k p 1) :
    ∃ v : Vtx, EdgeIn (k + m) v 1 ∧ pi1 P v = p ∧ P.edge v 1 = .one := by
  rcases p with ⟨a, b⟩
  rw [edgeIn_one_iff] at hed
  set S : Finset Vtx := (triFinset (k + m)).filter fun v =>
    (pi1 P v).2 - (pi1 P v).1 ≤ b - a ∧ b + 1 ≤ (pi1 P v).2
  have hS_ne : S.Nonempty := by
    refine ⟨(((k + m : ℕ) : ℤ), ((k + m : ℕ) : ℤ)), ?_⟩
    have htop : (((k + m : ℕ) : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
      ⟨Nat.cast_nonneg _, le_rfl, le_rfl⟩
    have hpi : pi1 P (((k + m : ℕ) : ℤ), ((k + m : ℕ) : ℤ)) = ((k : ℤ), (k : ℤ)) := by
      rw [pi1_diag_bdry P le_rfl]
      have hflt : K.filter (· < k + m) = K :=
        filter_true_of_mem fun r hr => mem_range.mp (hK hr)
      rw [hflt, hcK]
    simp only [S, mem_filter, mem_triFinset, htop, hpi, true_and]; omega
  let score : Vtx → ℕ := fun v => v.1.toNat * (k + m + 1) + v.2.toNat
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image score hS_ne
  rcases v with ⟨x, y⟩
  simp only [S, mem_filter, mem_triFinset] at hvS
  obtain ⟨hvtri, hdiff1, hy1⟩ := hvS
  have hvtri' : 0 ≤ x ∧ x ≤ y ∧ y ≤ ((k + m : ℕ) : ℤ) := hvtri
  have hx_pos : 0 < x := by
    by_contra hle
    have hx0 : x = 0 := by omega
    have hleft := pi1_left_bdry P (i := y.toNat) (by omega)
    have hyc : (y.toNat : ℤ) = y := by omega
    rw [hx0, ← hyc, hleft] at hdiff1 hy1
    dsimp only at hdiff1 hy1; omega
  have hed1 : EdgeIn (k + m) (x - 1, y - 1) 1 := by rw [edgeIn_one_iff]; omega
  have hed2 : EdgeIn (k + m) (x - 1, y) 2 := by rw [edgeIn_two_iff]; omega
  have hnot1 : (x - 1, y - 1) ∉ S := by
    intro hmem; have hle := hvmin _ hmem; dsimp only [score] at hle
    have h1 : x.toNat = (x - 1).toNat + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul] at hle; omega
  have hnot2 : (x - 1, y) ∉ S := by
    intro hmem; have hle := hvmin _ hmem; dsimp only [score] at hle
    have h1 : x.toNat = (x - 1).toNat + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul] at hle; omega
  have hstep1 := pi1_step P hed1
  have hstep2 := pi1_step P hed2
  have hp1 : (x - 1, y - 1) + u (dirZMod 1) = (x, y) := by simp [dirZMod, u_one]
  have hp2 : (x - 1, y) + u (dirZMod 2) = (x, y) := by simp [dirZMod, u_two]
  rw [hp1] at hstep1; rw [hp2] at hstep2
  have he1_ne : P.edge (x - 1, y - 1) 1 ≠ .zero := by
    intro h0; apply hnot1
    have hpi : pi1 P (x - 1, y - 1) = pi1 P (x, y) := by rw [hstep1, h0]; simp [w1]
    simp only [S, mem_filter, mem_triFinset, hed1.1, hpi, true_and]
    exact ⟨hdiff1, hy1⟩
  have he2_ne : P.edge (x - 1, y) 2 ≠ .zero := by
    intro h0; apply hnot2
    have hpi : pi1 P (x - 1, y) = pi1 P (x, y) := by rw [hstep2, h0]; simp [w1]
    simp only [S, mem_filter, mem_triFinset, hed2.1, hpi, true_and]
    exact ⟨hdiff1, hy1⟩
  have hvu := P.valid_up (x - 1).toNat (y - 1).toNat (by omega) (by omega)
  have hxc : ((x - 1).toNat : ℤ) = x - 1 := by omega
  have hyc : ((y - 1).toNat : ℤ) = y - 1 := by omega
  have hyc1 : (((y - 1).toNat + 1 : ℕ) : ℤ) = y := by omega
  rw [hxc, hyc, hyc1] at hvu
  obtain ⟨he2_one, he1_cases⟩ := validUp_cases_BR hvu he2_ne he1_ne
  have he1_one : P.edge (x - 1, y - 1) 1 = .one := by
    rcases he1_cases with h | hten
    · exact h
    · exfalso
      have hrh := P.rhombIn_of_ten hten
      rw [show dirZMod 1 = 1 from rfl, rhombIn_one_iff] at hrh
      have hvd := P.valid_down (x - 1).toNat (y - 1).toNat (by omega) (by omega)
      have hxc1 : (((x - 1).toNat + 1 : ℕ) : ℤ) = x := by omega
      rw [hxc, hxc1, hyc] at hvd
      have heR_zero : P.edge (x, y - 1) 0 = .zero := validDown_eR_of_eD_ten hvd hten
      have hed0 : EdgeIn (k + m) (x, y - 1) 0 := by rw [edgeIn_zero_iff]; omega
      have hstep0 := pi1_step P hed0
      have hp0 : (x, y - 1) + u (dirZMod 0) = (x, y) := by simp [dirZMod, u_zero]
      rw [hp0, heR_zero] at hstep0
      have hpi_eq : pi1 P (x, y - 1) = pi1 P (x, y) := by simpa [w1] using hstep0.symm
      have hmem : (x, y - 1) ∈ S := by
        simp only [S, mem_filter, mem_triFinset, hed0.1, hpi_eq, true_and]
        exact ⟨hdiff1, hy1⟩
      have hle := hvmin _ hmem
      dsimp only [score] at hle; omega
  have hdiff_eq : (pi1 P (x, y)).2 - (pi1 P (x, y)).1 = b - a := by
    by_contra hne
    apply hnot2
    simp only [S, mem_filter, mem_triFinset, hed2.1, true_and]
    rw [he2_one, show w1 2 .one = (1, 0) by decide] at hstep2
    have h1 : (pi1 P (x, y)).1 = (pi1 P (x - 1, y)).1 + 1 := congrArg Prod.fst hstep2
    have h2 : (pi1 P (x, y)).2 = (pi1 P (x - 1, y)).2 := by
      simpa using congrArg Prod.snd hstep2
    omega
  have hy_eq : (pi1 P (x, y)).2 = b + 1 := by
    by_contra hne
    apply hnot1
    simp only [S, mem_filter, mem_triFinset, hed1.1, true_and]
    rw [he1_one, show w1 1 .one = (1, 1) by decide] at hstep1
    have h1 : (pi1 P (x, y)).1 = (pi1 P (x - 1, y - 1)).1 + 1 := congrArg Prod.fst hstep1
    have h2 : (pi1 P (x, y)).2 = (pi1 P (x - 1, y - 1)).2 + 1 := congrArg Prod.snd hstep1
    omega
  rw [he1_one, show w1 1 .one = (1, 1) by decide] at hstep1
  have h1 : (pi1 P (x, y)).1 = (pi1 P (x - 1, y - 1)).1 + 1 := congrArg Prod.fst hstep1
  have h2 : (pi1 P (x, y)).2 = (pi1 P (x - 1, y - 1)).2 + 1 := congrArg Prod.snd hstep1
  refine ⟨(x - 1, y - 1), hed1, ?_, he1_one⟩
  ext <;> dsimp <;> omega

/-- Every horizontal edge of `Tri k` lifts to a horizontal `.one`-edge of `P` under `pi1`. -/
theorem pi1_lift_two {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hcJ : J.card = k) (P : Puzzle (k + m) I J K)
    {p : Vtx} (hed : EdgeIn k p 2) :
    ∃ v : Vtx, EdgeIn (k + m) v 2 ∧ pi1 P v = p ∧ P.edge v 2 = .one := by
  rcases p with ⟨a, b⟩
  rw [edgeIn_two_iff] at hed
  set S : Finset Vtx := (triFinset (k + m)).filter fun v =>
    (pi1 P v).1 ≤ a ∧ b ≤ (pi1 P v).2
  have hS_ne : S.Nonempty := by
    refine ⟨((0 : ℤ), ((k + m : ℕ) : ℤ)), ?_⟩
    have hbl : ((0 : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
      ⟨le_rfl, Nat.cast_nonneg _, le_rfl⟩
    have hpi : pi1 P ((0 : ℤ), ((k + m : ℕ) : ℤ)) = (0, (k : ℤ)) := by
      rw [pi1_left_bdry P le_rfl]
      have hflt : J.filter (· < k + m) = J :=
        filter_true_of_mem fun r hr => mem_range.mp (hJ hr)
      rw [hflt, hcJ]
    simp only [S, mem_filter, mem_triFinset, hbl, hpi, true_and]; omega
  let score : Vtx → ℕ := fun v =>
    (v.2 - v.1).toNat * (k + m + 1) + (((k + m : ℕ) : ℤ) - v.2).toNat
  obtain ⟨v, hvS, hvmin⟩ := S.exists_min_image score hS_ne
  rcases v with ⟨x, y⟩
  simp only [S, mem_filter, mem_triFinset] at hvS
  obtain ⟨hvtri, hx1, hy1⟩ := hvS
  have hvtri' : 0 ≤ x ∧ x ≤ y ∧ y ≤ ((k + m : ℕ) : ℤ) := hvtri
  have hxy_lt : x < y := by
    by_contra hge
    have hxy : x = y := by omega
    have hdiag := pi1_diag_bdry P (i := y.toNat) (by omega)
    have hyc : (y.toNat : ℤ) = y := by omega
    rw [hxy, ← hyc, hdiag] at hx1 hy1
    dsimp only at hx1 hy1; omega
  have hed0 : EdgeIn (k + m) (x, y - 1) 0 := by rw [edgeIn_zero_iff]; omega
  have hed2 : EdgeIn (k + m) (x, y) 2 := by rw [edgeIn_two_iff]; omega
  have hnot0 : (x, y - 1) ∉ S := by
    intro hmem; have hle := hvmin _ hmem; dsimp only [score] at hle
    have h1 : (y - x).toNat = (y - 1 - x).toNat + 1 := by omega
    have h2 : (((k + m : ℕ) : ℤ) - (y - 1)).toNat = (((k + m : ℕ) : ℤ) - y).toNat + 1 := by omega
    rw [h1, h2, Nat.add_mul, Nat.one_mul] at hle; omega
  have hnot2 : (x + 1, y) ∉ S := by
    intro hmem; have hle := hvmin _ hmem; dsimp only [score] at hle
    have h1 : (y - x).toNat = (y - (x + 1)).toNat + 1 := by omega
    rw [h1, Nat.add_mul, Nat.one_mul] at hle; omega
  have hstep0 := pi1_step P hed0
  have hstep2 := pi1_step P hed2
  have hp0 : (x, y - 1) + u (dirZMod 0) = (x, y) := by simp [dirZMod, u_zero]
  have hp2 : (x, y) + u (dirZMod 2) = (x + 1, y) := by simp [dirZMod, u_two]
  rw [hp0] at hstep0; rw [hp2] at hstep2
  have htri2 : (x + 1, y) ∈ Tri (k + m) := by rw [← hp2]; exact hed2.2
  have he0_ne : P.edge (x, y - 1) 0 ≠ .zero := by
    intro h0; apply hnot0
    have hpi : pi1 P (x, y - 1) = pi1 P (x, y) := by rw [hstep0, h0]; simp [w1]
    simp only [S, mem_filter, mem_triFinset, hed0.1, hpi, true_and]
    exact ⟨hx1, hy1⟩
  have he2_ne : P.edge (x, y) 2 ≠ .zero := by
    intro h0; apply hnot2
    simp only [S, mem_filter, mem_triFinset, htri2, hstep2, h0, w1, add_zero, true_and]
    exact ⟨hx1, hy1⟩
  have hvu := P.valid_up x.toNat (y - 1).toNat (by omega) (by omega)
  have hxc : (x.toNat : ℤ) = x := by omega
  have hyc : ((y - 1).toNat : ℤ) = y - 1 := by omega
  have hyc1 : (((y - 1).toNat + 1 : ℕ) : ℤ) = y := by omega
  rw [hxc, hyc, hyc1] at hvu
  obtain ⟨he0_one, he2_cases⟩ := validUp_cases_LB hvu he0_ne he2_ne
  have he2_one : P.edge (x, y) 2 = .one := by
    rcases he2_cases with h | hten
    · exact h
    · exfalso
      have hrh := P.rhombIn_of_ten hten
      rw [show dirZMod 2 = 2 from rfl, rhombIn_two_iff] at hrh
      have hvd := P.valid_down x.toNat y.toNat (by omega) (by omega)
      have hyc0 : (y.toNat : ℤ) = y := by omega
      rw [hxc, hyc0] at hvd
      have heD_zero : P.edge (x, y) 1 = .zero := validDown_eD_of_eT_ten hvd hten
      have hed1 : EdgeIn (k + m) (x, y) 1 := by rw [edgeIn_one_iff]; omega
      have hstep1 := pi1_step P hed1
      have hp1 : (x, y) + u (dirZMod 1) = (x + 1, y + 1) := by simp [dirZMod, u_one]
      rw [hp1, heD_zero] at hstep1
      have htri1 : (x + 1, y + 1) ∈ Tri (k + m) := by rw [← hp1]; exact hed1.2
      have hpi_eq : pi1 P (x + 1, y + 1) = pi1 P (x, y) := by simpa [w1] using hstep1
      have hmem : (x + 1, y + 1) ∈ S := by
        simp only [S, mem_filter, mem_triFinset, htri1, hpi_eq, true_and]
        exact ⟨hx1, hy1⟩
      have hle := hvmin _ hmem
      dsimp only [score] at hle
      have hsub : (y + 1 - (x + 1)).toNat = (y - x).toNat := by omega
      rw [hsub] at hle; omega
  have hy_eq : (pi1 P (x, y)).2 = b := by
    by_contra hne
    apply hnot0
    simp only [S, mem_filter, mem_triFinset, hed0.1, true_and]
    rw [he0_one, show w1 0 .one = (0, 1) by decide] at hstep0
    have h1 : (pi1 P (x, y)).1 = (pi1 P (x, y - 1)).1 := by
      simpa using congrArg Prod.fst hstep0
    have h2 : (pi1 P (x, y)).2 = (pi1 P (x, y - 1)).2 + 1 := congrArg Prod.snd hstep0
    omega
  have hx_eq : (pi1 P (x, y)).1 = a := by
    by_contra hne
    apply hnot2
    simp only [S, mem_filter, mem_triFinset, htri2, hstep2, he2_one,
      show w1 2 .one = (1, 0) by decide, Prod.add_def, add_zero, true_and]
    omega
  refine ⟨(x, y), hed2, ?_, he2_one⟩
  ext <;> dsimp <;> omega

/-- Surjectivity of `pi1 P : Tri (k + m) → Tri k`. -/
theorem pi1_surjective {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcJ : J.card = k) (hcK : K.card = k) (P : Puzzle (k + m) I J K)
    {q : Vtx} (hq : q ∈ Tri k) :
    ∃ v ∈ Tri (k + m), pi1 P v = q := by
  rcases q with ⟨a, b⟩
  simp only [Tri, Set.mem_ofPred_eq] at hq
  by_cases hlt : b < (k : ℤ)
  · obtain ⟨v, hed, hpi, _⟩ := pi1_lift_zero hJ hcJ P (p := (a, b)) (by rw [edgeIn_zero_iff]; omega)
    exact ⟨v, hed.1, hpi⟩
  · by_cases hlt2 : a < b
    · obtain ⟨v, hed, hpi, _⟩ := pi1_lift_two hJ hcJ P (p := (a, b)) (by rw [edgeIn_two_iff]; omega)
      exact ⟨v, hed.1, hpi⟩
    · refine ⟨(((k + m : ℕ) : ℤ), ((k + m : ℕ) : ℤ)), ⟨Nat.cast_nonneg _, le_rfl, le_rfl⟩, ?_⟩
      rw [pi1_diag_bdry P le_rfl]
      have hflt : K.filter (· < k + m) = K :=
        filter_true_of_mem fun r hr => mem_range.mp (hK hr)
      rw [hflt, hcK]
      ext <;> dsimp <;> omega

/-! ### Reverse KTW map `convexHiveOfPuzzle` and the bijection -/

/-- Boundary potential sum helper: walking `i` steps along a boundary side with subset `S ⊆ range n`
of cardinality `k`, adding `(p - #(S.filter (· < p)))` whenever `p ∈ S`, equals the prefix sum
of the reversed `hornPart S` row lengths up to `#(S.filter (· < i))`. -/
private theorem sum_hornPart_filter {S : Finset ℕ} {k : ℕ} (hS : S.card = k) (i : ℕ) :
    (∑ p ∈ range i, if p ∈ S then ((p : ℤ) - ((S.filter (· < p)).card : ℤ)) else 0) =
      ∑ t ∈ range (S.filter (· < i)).card, ((hornPart S).rowLen (k - 1 - t) : ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ih, card_filter_lt_succ]
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, sum_range_succ]
      congr 1
      set s := (S.filter (· < i)).card
      have hs_lt : s < k := by
        rw [← hS]
        exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨filter_subset _ _, fun h => by
            have := h ▸ hi; simp at this⟩)
      have hcard_le : s ≤ k := hs_lt.le
      have hiff := (card_filter_lt_iff hS hcard_le).mp rfl
      have hge_emb : i ≤ S.orderEmbOfFin hS ⟨s, hs_lt⟩ := hiff.1 hs_lt
      have hle_emb : S.orderEmbOfFin hS ⟨s, hs_lt⟩ ≤ i := by
        by_contra hgt
        have hlt_i : i < S.orderEmbOfFin hS ⟨s, hs_lt⟩ := by omega
        -- Since `i ∈ S`, `i = S.orderEmbOfFin hS j` for some `j < s`, contradicting `j < s`
        -- (`S.orderEmbOfFin hS ⟨s - 1, _⟩ < i`).
        obtain ⟨j, hj⟩ : ∃ j : Fin k, S.orderEmbOfFin hS j = i := by
          have hmem : i ∈ Set.range (S.orderEmbOfFin hS) := by
            rw [Finset.range_orderEmbOfFin]; exact hi
          exact hmem
        have hj_lt : j.val < s := by
          by_contra hj_ge
          have hle : S.orderEmbOfFin hS ⟨s, hs_lt⟩ ≤ S.orderEmbOfFin hS j :=
            (S.orderEmbOfFin hS).monotone (by show s ≤ j.val; omega)
          omega
        have hspos : 0 < s := by omega
        have hlt2 := hiff.2 hspos
        have hle2 : S.orderEmbOfFin hS j ≤ S.orderEmbOfFin hS ⟨s - 1, by omega⟩ :=
          (S.orderEmbOfFin hS).monotone (by show j.val ≤ s - 1; omega)
        omega
      have hemb_eq : S.orderEmbOfFin hS ⟨s, hs_lt⟩ = i := by omega
      have hrow := hornPart_rowLen_rev hS ⟨s, hs_lt⟩
      have hge := orderEmbOfFin_ge_val hS ⟨s, hs_lt⟩
      dsimp only at hrow hge
      rw [hrow, hemb_eq]; omega
    · simp [hi]

/-- Existence of a boundary index `i ≤ k + m` with `#(S.filter (· < i)) = s` for any `s ≤ k`. -/
private theorem exists_filter_lt_card {S : Finset ℕ} {k m : ℕ}
    (hS : S ⊆ range (k + m)) (hcS : S.card = k) {s : ℕ} (hs : s ≤ k) :
    ∃ i ≤ k + m, (S.filter (· < i)).card = s := by
  by_cases hsk : s < k
  · refine ⟨S.orderEmbOfFin hcS ⟨s, hsk⟩, ?_, ?_⟩
    · have hmem : S.orderEmbOfFin hcS ⟨s, hsk⟩ ∈ S := orderEmbOfFin_mem S hcS _
      exact (mem_range.mp (hS hmem)).le
    · rw [card_filter_lt_iff hcS hs]
      refine ⟨fun _ => le_rfl, fun hspos => ?_⟩
      exact (S.orderEmbOfFin hcS).strictMono (by show s - 1 < s; omega)
  · have hseq : s = k := by omega
    refine ⟨k + m, le_rfl, ?_⟩
    rw [filter_true_of_mem fun r hr => mem_range.mp (hS hr), hcS, hseq]

/-- Edge-step property of `puzzleOfConvexHive`. -/
theorem puzzleOfConvexHive_step {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K))
    (hβ : ∀ r, (hornPart J).rowLen r ≤ m) (hγ : ∀ r, (hornPart K).rowLen r ≤ m)
    {p : Vtx} {d : Fin 3} (hed : EdgeIn (k + m) p d) :
    qSplit g hβ hγ (p + u (dirZMod d)) =
      qSplit g hβ hγ p + w1 d ((puzzleOfConvexHive hI hJ hK hcI hcJ hcK g).edge p d) := by
  change qSplit g hβ hγ (p + u (dirZMod d)) =
    qSplit g hβ hγ p + w1 d (if hed' : EdgeIn (k + m) p d then
      (qSplit_step_exists g hβ hγ hed').choose else .zero)
  simp only [hed, dite_true]
  exact (qSplit_step_exists g hβ hγ hed).choose_spec

/-- Underlying height function pushed forward from `pot P` along `pi1 P`. -/
private noncomputable def convexHiveOfPuzzleFn {k m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle (k + m) I J K) (q : Vtx) : ℤ :=
  if hq : q ∈ Tri k then pot P (pi1_surjective hJ hK hcJ hcK P hq).choose else 0

/-- **Reverse KTW map**: given a puzzle `P : Puzzle (k + m) I J K` with `I, J, K ⊆ range (k + m)` of
cardinality `k`, push the discrete potential `pot P` forward along `pi1 P : Tri (k + m) → Tri k`
to obtain a convex integer hive `convexHiveOfPuzzle P : ConvexHive k (hornPart I) (hornPart J) (hornPart K)`. -/
noncomputable def convexHiveOfPuzzle {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle (k + m) I J K) :
    ConvexHive k (hornPart I) (hornPart J) (hornPart K) :=
  ⟨convexHiveOfPuzzleFn hJ hK hcJ hcK P, by
    set gFn := convexHiveOfPuzzleFn hJ hK hcJ hcK P
    have hg_pi1 : ∀ {v : Vtx}, v ∈ Tri (k + m) → gFn (pi1 P v) = pot P v := by
      intro v hv
      have hq : pi1 P v ∈ Tri k := pi1_mem_tri hJ hcJ P hv
      simp only [gFn, convexHiveOfPuzzleFn, hq, dite_true]
      have hspec := (pi1_surjective hJ hK hcJ hcK P hq).choose_spec
      exact pot_eq_of_pi1_eq P hspec.1 hv hspec.2
    have hg_inRegion : ∀ {v : Vtx}, v ∈ Tri (k + m) → InRegion k m gFn (pi1 P v) (pi0 P v) := by
      intro v hv
      refine ⟨pi1_mem_tri hJ hcJ P hv, pi0_mem_tri hJ hcJ P hv, fun q' hq' => ?_⟩
      obtain ⟨w, hw, hwpi⟩ := pi1_surjective hJ hK hcJ hcK P hq'
      rw [← hwpi, hg_pi1 hw, hg_pi1 hv]
      have hleg := pot_legendre_ineq P hv hw
      rw [legendrePair_sub_right] at hleg
      linarith
    have hg_convex : IsConvexHive k gFn := by
      have hneg_hive : IsHiveOver k (fun v => -gFn v) := by
        rw [isHiveOver_iff_three]
        have hdir : ∀ (d : Fin 3) (p : Vtx), RhombIn k p (dirZMod d) → slack gFn p (dirZMod d) ≤ 0 := by
          intro d p hr
          have hed : EdgeIn k p d := ⟨hr.1, hr.2.1⟩
          have hlift : ∃ v : Vtx, EdgeIn (k + m) v d ∧ pi1 P v = p ∧ P.edge v d = .one := by
            fin_cases d
            · exact pi1_lift_zero hJ hcJ P hed
            · exact pi1_lift_one hK hcK P hed
            · exact pi1_lift_two hJ hcJ P hed
          obtain ⟨v, hved, hvpi, hve⟩ := hlift
          have hreg := hg_inRegion hved.1
          rw [hvpi] at hreg
          have h1 := hreg.2.2 (p + u (dirZMod d + 1)) hr.2.2.1
          have h2 := hreg.2.2 (p + u (dirZMod d - 1)) hr.2.2.2
          rw [legendrePair_add_right] at h1 h2
          have hstep := pot_step P hved
          have hpi1_step := pi1_step P hved
          rw [hvpi, hve, show w1 d .one = u (dirZMod d) by rfl] at hpi1_step
          rw [hve, show w1 d .one = u (dirZMod d) by rfl] at hstep
          have heq_step : gFn (p + u (dirZMod d)) - gFn p =
              legendrePair (pi0 P v) (u (dirZMod d)) := by
            rw [← hpi1_step, hg_pi1 hved.2, ← hvpi, hg_pi1 hved.1, hstep]; ring
          have hu_sum : u (dirZMod d - 1) + u (dirZMod d + 1) = u (dirZMod d) := by
            fin_cases d <;> decide
          have hlin : legendrePair (pi0 P v) (u (dirZMod d)) =
              legendrePair (pi0 P v) (u (dirZMod d - 1)) +
                legendrePair (pi0 P v) (u (dirZMod d + 1)) := by
            rw [← legendrePair_add_right, hu_sum]
          simp only [slack]
          linarith
        refine ⟨fun p hr => ?_, fun p hr => ?_, fun p hr => ?_⟩
        · have := hdir 0 p hr; simp only [slack, dirZMod] at this ⊢; linarith
        · have := hdir 1 p hr; simp only [slack, dirZMod] at this ⊢; linarith
        · have := hdir 2 p hr; simp only [slack, dirZMod] at this ⊢; linarith
      intro p dir hr
      have := hneg_hive p dir hr
      simp only [slack] at this ⊢; linarith
    have hpot_left : ∀ i ≤ k + m,
        pot P ((0 : ℤ), (i : ℤ)) =
          ∑ t ∈ range (J.filter (· < i)).card, ((hornPart J).rowLen (k - 1 - t) : ℤ) := by
      intro i hi
      rw [← sum_hornPart_filter hcJ i]
      induction i with
      | zero =>
        have h0 : ((0 : ℤ), (0 : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
        simp [pot, h0]
      | succ i ih =>
        have hed : EdgeIn (k + m) ((0 : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
        have hstep := pot_step_zero P hed
        have hp1 : ((0 : ℤ), (i : ℤ)) + u (dirZMod 0) = ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) := by
          simp [dirZMod, u_zero]
        rw [hp1, ih (by omega), P.left_bdry i (by omega)] at hstep
        rw [hstep, sum_range_succ]
        congr 1
        have hv : ((0 : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
        have hleft := pi1_left_bdry P (show i ≤ k + m by omega)
        have hpi0 : pi0 P ((0 : ℤ), (i : ℤ)) = (0, (i : ℤ) - ((J.filter (· < i)).card : ℤ)) := by
          simp only [pi0, hv, ite_true, hleft, Prod.sub_def, sub_zero]
        rw [hpi0]
        split_ifs with hmem
        · simp [w1, dirZMod, legendrePair_u_zero]
        · simp [w1, legendrePair]
    have hpot_bot : ∀ i ≤ k + m,
        pot P ((i : ℤ), ((k + m : ℕ) : ℤ)) =
          (∑ t ∈ range k, ((hornPart J).rowLen (k - 1 - t) : ℤ)) +
            ∑ t ∈ range (I.filter (· < i)).card, ((hornPart I).rowLen (k - 1 - t) : ℤ) := by
      intro i hi
      rw [← sum_hornPart_filter hcI i]
      induction i with
      | zero =>
        have h0 := hpot_left (k + m) le_rfl
        have hflt : J.filter (· < k + m) = J :=
          filter_true_of_mem fun r hr => mem_range.mp (hJ hr)
        rw [hflt, hcJ] at h0
        simpa using h0
      | succ i ih =>
        have hed : EdgeIn (k + m) ((i : ℤ), ((k + m : ℕ) : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
        have hstep := pot_step_two P hed
        have hp1 : ((i : ℤ), ((k + m : ℕ) : ℤ)) + u (dirZMod 2) =
            (((i + 1 : ℕ) : ℤ), ((k + m : ℕ) : ℤ)) := by
          simp [dirZMod, u_two]
        rw [hp1, ih (by omega), P.bottom_bdry i (by omega)] at hstep
        rw [hstep, sum_range_succ, add_assoc]
        congr 1
        have hv : ((i : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
        have hbot := pi1_bottom_bdry hJ hcJ P (show i ≤ k + m by omega)
        have hpi0 : pi0 P ((i : ℤ), ((k + m : ℕ) : ℤ)) =
            ((i : ℤ) - ((I.filter (· < i)).card : ℤ), ((k + m : ℕ) : ℤ) - (k : ℤ)) := by
          simp only [pi0, hv, ite_true, hbot, Prod.sub_def]
        rw [hpi0]
        split_ifs with hmem
        · simp [w1, dirZMod, legendrePair_u_two]
        · simp [w1, legendrePair]
    have hpot_diag : ∀ i ≤ k + m,
        pot P ((i : ℤ), (i : ℤ)) =
          ∑ t ∈ range (K.filter (· < i)).card, ((hornPart K).rowLen (k - 1 - t) : ℤ) := by
      intro i hi
      rw [← sum_hornPart_filter hcK i]
      induction i with
      | zero =>
        have h0 : ((0 : ℤ), (0 : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
        simp [pot, h0]
      | succ i ih =>
        have hed : EdgeIn (k + m) ((i : ℤ), (i : ℤ)) 1 := by rw [edgeIn_one_iff]; omega
        have hstep := pot_step_one P hed
        have hp1 : ((i : ℤ), (i : ℤ)) + u (dirZMod 1) = (((i + 1 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ)) := by
          simp [dirZMod, u_one]
        rw [hp1, ih (by omega), P.diag_bdry i (by omega)] at hstep
        rw [hstep, sum_range_succ]
        congr 1
        have hv : ((i : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
        have hdiag := pi1_diag_bdry P (show i ≤ k + m by omega)
        have hpi0 : pi0 P ((i : ℤ), (i : ℤ)) =
            ((i : ℤ) - ((K.filter (· < i)).card : ℤ), (i : ℤ) - ((K.filter (· < i)).card : ℤ)) := by
          simp only [pi0, hv, ite_true, hdiag, Prod.sub_def]
        rw [hpi0]
        split_ifs with hmem
        · simp [w1, dirZMod, legendrePair_u_one]
        · simp [w1, legendrePair]
    refine ⟨hg_convex, ?_⟩
    exact
      { left := fun s hs => by
          obtain ⟨i, hi, hcard⟩ := exists_filter_lt_card hJ hcJ hs
          have hv : ((0 : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
          have hpi : pi1 P ((0 : ℤ), (i : ℤ)) = ((0 : ℤ), (s : ℤ)) := by
            rw [pi1_left_bdry P hi, hcard]
          rw [← hpi, hg_pi1 hv, hpot_left i hi, hcard]
        bottom := fun s hs => by
          obtain ⟨i, hi, hcard⟩ := exists_filter_lt_card hI hcI hs
          have hv : ((i : ℤ), ((k + m : ℕ) : ℤ)) ∈ Tri (k + m) :=
            ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
          have hpi : pi1 P ((i : ℤ), ((k + m : ℕ) : ℤ)) = ((s : ℤ), (k : ℤ)) := by
            rw [pi1_bottom_bdry hJ hcJ P hi, hcard]
          rw [← hpi, hg_pi1 hv, hpot_bot i hi, hcard]
        diag := fun s hs => by
          obtain ⟨i, hi, hcard⟩ := exists_filter_lt_card hK hcK hs
          have hv : ((i : ℤ), (i : ℤ)) ∈ Tri (k + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
          have hpi : pi1 P ((i : ℤ), (i : ℤ)) = ((s : ℤ), (s : ℤ)) := by
            rw [pi1_diag_bdry P hi, hcard]
          rw [← hpi, hg_pi1 hv, hpot_diag i hi, hcard]
        off_tri := fun v hv => by simp [gFn, convexHiveOfPuzzleFn, hv] }⟩

/-- Fundamental evaluation identity for `convexHiveOfPuzzle`: on `Tri (k + m)`,
`(convexHiveOfPuzzle ... P).1 (pi1 P v) = pot P v`. -/
theorem convexHiveOfPuzzle_pi1 {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle (k + m) I J K) {v : Vtx} (hv : v ∈ Tri (k + m)) :
    (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 (pi1 P v) = pot P v := by
  have hq : pi1 P v ∈ Tri k := pi1_mem_tri hJ hcJ P hv
  simp only [convexHiveOfPuzzle, convexHiveOfPuzzleFn, hq, dite_true]
  have hspec := (pi1_surjective hJ hK hcJ hcK P hq).choose_spec
  exact pot_eq_of_pi1_eq P hspec.1 hv hspec.2

/-- Fundamental Legendre region property of `convexHiveOfPuzzle`. -/
theorem convexHiveOfPuzzle_inRegion {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle (k + m) I J K) {v : Vtx} (hv : v ∈ Tri (k + m)) :
    InRegion k m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 (pi1 P v) (pi0 P v) := by
  refine ⟨pi1_mem_tri hJ hcJ P hv, pi0_mem_tri hJ hcJ P hv, fun q' hq' => ?_⟩
  obtain ⟨w, hw, hwpi⟩ := pi1_surjective hJ hK hcJ hcK P hq'
  rw [← hwpi, convexHiveOfPuzzle_pi1 hI hJ hK hcI hcJ hcK P hw,
    convexHiveOfPuzzle_pi1 hI hJ hK hcI hcJ hcK P hv]
  have hleg := pot_legendre_ineq P hv hw
  rw [legendrePair_sub_right] at hleg
  linarith

/-- Left inverse: `puzzleOfConvexHive (convexHiveOfPuzzle P) = P`. -/
theorem puzzleOfConvexHive_convexHiveOfPuzzle {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (P : Puzzle (k + m) I J K) :
    puzzleOfConvexHive hI hJ hK hcI hcJ hcK
      (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P) = P := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  have hβ : ∀ r, (hornPart J).rowLen r ≤ m := fun r => by
    have := hornPart_rowLen_le hJ hcJ r; omega
  have hγ : ∀ r, (hornPart K).rowLen r ≤ m := fun r => by
    have := hornPart_rowLen_le hK hcK r; omega
  have hq_eq : ∀ {v : Vtx}, v ∈ Tri (k + m) → qSplit g hβ hγ v = pi1 P v := by
    intro v hv
    refine qSplit_eq_of_inRegion g hβ hγ hv ?_
    have hreg := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv
    have hsub : v - pi1 P v = pi0 P v := by simp [pi0, hv]
    rwa [hsub]
  ext p d
  by_cases hed : EdgeIn (k + m) p d
  · have hstep1 := puzzleOfConvexHive_step hI hJ hK hcI hcJ hcK g hβ hγ hed
    have hstep2 := pi1_step P hed
    rw [hq_eq hed.1, hq_eq hed.2] at hstep1
    exact w1_injective d (add_left_cancel (hstep1.symm.trans hstep2))
  · rw [(puzzleOfConvexHive hI hJ hK hcI hcJ hcK g).off_tri p d hed, P.off_tri p d hed]

/-- Helper: `puzzleOfConvexHive` recovers `qSplit` as `pi1` on `Tri (k + m)`. -/
private theorem pi1_puzzleOfConvexHive {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K))
    (hβ : ∀ r, (hornPart J).rowLen r ≤ m) (hγ : ∀ r, (hornPart K).rowLen r ≤ m)
    {v : Vtx} (hv : v ∈ Tri (k + m)) :
    pi1 (puzzleOfConvexHive hI hJ hK hcI hcJ hcK g) v = qSplit g hβ hγ v := by
  set P := puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
  rcases v with ⟨x, y⟩
  have htri : 0 ≤ x ∧ x ≤ y ∧ y ≤ ((k + m : ℕ) : ℤ) := hv
  have hleft : ∀ i ≤ k + m, pi1 P ((0 : ℤ), (i : ℤ)) = qSplit g hβ hγ ((0 : ℤ), (i : ℤ)) := by
    intro i hi
    induction i with
    | zero =>
      rw [Nat.cast_zero]
      have h0 : ((0 : ℤ), (0 : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
      have hpi : pi1 P ((0 : ℤ), (0 : ℤ)) = (0, 0) := by
        simpa using pi1_left_bdry P (i := 0) (Nat.zero_le _)
      have hqr := qSplit_inRegion g hβ hγ h0
      have hq := hqr.1; have hr := hqr.2.1
      simp only [Tri, Set.mem_ofPred_eq, Prod.sub_def] at hq hr
      rw [hpi]; ext <;> dsimp <;> omega
    | succ i ih =>
      have hed : EdgeIn (k + m) ((0 : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have h1 := pi1_step P hed
      have h2 := puzzleOfConvexHive_step hI hJ hK hcI hcJ hcK g hβ hγ hed
      have hp1 : ((0 : ℤ), (i : ℤ)) + u (dirZMod 0) = ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_zero]
      rw [hp1] at h1 h2
      rw [h1, h2, ih (by omega)]
  have hrow : ∀ i ≤ k + m, ∀ j ≤ i,
      pi1 P ((j : ℤ), (i : ℤ)) = qSplit g hβ hγ ((j : ℤ), (i : ℤ)) := by
    intro i hi j hj
    induction j with
    | zero => exact hleft i hi
    | succ j ih =>
      have hed : EdgeIn (k + m) ((j : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have h1 := pi1_step P hed
      have h2 := puzzleOfConvexHive_step hI hJ hK hcI hcJ hcK g hβ hγ hed
      have hp1 : ((j : ℤ), (i : ℤ)) + u (dirZMod 2) = (((j + 1 : ℕ) : ℤ), (i : ℤ)) := by
        simp [dirZMod, u_two]
      rw [hp1] at h1 h2
      rw [h1, h2, ih (by omega)]
  have hxc : (x.toNat : ℤ) = x := by omega
  have hyc : (y.toNat : ℤ) = y := by omega
  rw [← hxc, ← hyc]
  exact hrow y.toNat (by omega) x.toNat (by omega)

/-- Helper: `pot (puzzleOfConvexHive g) v = g.1 (qSplit g v)` on `Tri (k + m)`. -/
private theorem pot_puzzleOfConvexHive {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K))
    (hβ : ∀ r, (hornPart J).rowLen r ≤ m) (hγ : ∀ r, (hornPart K).rowLen r ≤ m)
    {v : Vtx} (hv : v ∈ Tri (k + m)) :
    pot (puzzleOfConvexHive hI hJ hK hcI hcJ hcK g) v = g.1 (qSplit g hβ hγ v) := by
  set P := puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
  have hstep_g : ∀ {v : Vtx} {d : Fin 3}, EdgeIn (k + m) v d →
      g.1 (qSplit g hβ hγ (v + u (dirZMod d))) - g.1 (qSplit g hβ hγ v) =
        legendrePair (pi0 P v) (w1 d (P.edge v d)) := by
    intro v d hed
    set q := qSplit g hβ hγ v
    set q' := qSplit g hβ hγ (v + u (dirZMod d))
    have hq_step : q' = q + w1 d (P.edge v d) :=
      puzzleOfConvexHive_step hI hJ hK hcI hcJ hcK g hβ hγ hed
    have hr_eq : v - q = pi0 P v := by
      have hpi := pi1_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g hβ hγ hed.1
      simp only [pi0, hed.1, ite_true, q, P, hpi]
    have hr'_eq : v + u (dirZMod d) - q' = pi0 P v + w0 d (P.edge v d) := by
      rw [hq_step, ← hr_eq, ← w1_add_w0 d (P.edge v d)]; abel
    have hreg := qSplit_inRegion g hβ hγ hed.1
    have hreg' := qSplit_inRegion g hβ hγ hed.2
    have hle1 := hreg.2.2 q' hreg'.1
    have hle2 := hreg'.2.2 q hreg.1
    change g.1 q - legendrePair (v - q) q ≤ g.1 q' - legendrePair (v - q) q' at hle1
    change g.1 q' - legendrePair (v + u (dirZMod d) - q') q' ≤
      g.1 q - legendrePair (v + u (dirZMod d) - q') q at hle2
    rw [hr_eq, hq_step, legendrePair_add_right] at hle1
    rw [hr'_eq, hq_step, legendrePair_add_right, legendrePair_add_left, legendrePair_add_left,
      legendrePair_w0_w1] at hle2
    rw [hq_step]
    linarith
  rcases v with ⟨x, y⟩
  have htri : 0 ≤ x ∧ x ≤ y ∧ y ≤ ((k + m : ℕ) : ℤ) := hv
  have hleft : ∀ i ≤ k + m, pot P ((0 : ℤ), (i : ℤ)) = g.1 (qSplit g hβ hγ ((0 : ℤ), (i : ℤ))) := by
    intro i hi
    induction i with
    | zero =>
      rw [Nat.cast_zero]
      have h0 : ((0 : ℤ), (0 : ℤ)) ∈ Tri (k + m) := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
      have hq0 : qSplit g hβ hγ ((0 : ℤ), (0 : ℤ)) = (0, 0) := by
        have hpi := pi1_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g hβ hγ h0
        have h0' : pi1 P ((0 : ℤ), (0 : ℤ)) = (0, 0) := by
          simpa using pi1_left_bdry P (i := 0) (Nat.zero_le _)
        exact hpi.symm.trans h0'
      rw [hq0]
      have hg0 : g.1 ((0 : ℤ), (0 : ℤ)) = 0 := by simpa using g.2.2.left 0 (Nat.zero_le _)
      simp [pot, h0, hg0]
    | succ i ih =>
      have hed : EdgeIn (k + m) ((0 : ℤ), (i : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
      have h1 := pot_step P hed
      have h2 := hstep_g hed
      have hp1 : ((0 : ℤ), (i : ℤ)) + u (dirZMod 0) = ((0 : ℤ), ((i + 1 : ℕ) : ℤ)) := by
        simp [dirZMod, u_zero]
      rw [hp1] at h1 h2
      linarith [ih (by omega)]
  have hrow : ∀ i ≤ k + m, ∀ j ≤ i,
      pot P ((j : ℤ), (i : ℤ)) = g.1 (qSplit g hβ hγ ((j : ℤ), (i : ℤ))) := by
    intro i hi j hj
    induction j with
    | zero => exact hleft i hi
    | succ j ih =>
      have hed : EdgeIn (k + m) ((j : ℤ), (i : ℤ)) 2 := by rw [edgeIn_two_iff]; omega
      have h1 := pot_step P hed
      have h2 := hstep_g hed
      have hp1 : ((j : ℤ), (i : ℤ)) + u (dirZMod 2) = (((j + 1 : ℕ) : ℤ), (i : ℤ)) := by
        simp [dirZMod, u_two]
      rw [hp1] at h1 h2
      linarith [ih (by omega)]
  have hxc : (x.toNat : ℤ) = x := by omega
  have hyc : (y.toNat : ℤ) = y := by omega
  rw [← hxc, ← hyc]
  exact hrow y.toNat (by omega) x.toNat (by omega)

/-- Right inverse: `convexHiveOfPuzzle (puzzleOfConvexHive g) = g`. -/
theorem convexHiveOfPuzzle_puzzleOfConvexHive {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (g : ConvexHive k (hornPart I) (hornPart J) (hornPart K)) :
    convexHiveOfPuzzle hI hJ hK hcI hcJ hcK
      (puzzleOfConvexHive hI hJ hK hcI hcJ hcK g) = g := by
  have hβ : ∀ r, (hornPart J).rowLen r ≤ m := fun r => by
    have := hornPart_rowLen_le hJ hcJ r; omega
  have hγ : ∀ r, (hornPart K).rowLen r ≤ m := fun r => by
    have := hornPart_rowLen_le hK hcK r; omega
  set P := puzzleOfConvexHive hI hJ hK hcI hcJ hcK g
  apply Subtype.ext
  funext q
  by_cases hq : q ∈ Tri k
  · obtain ⟨v, hv, hvpi⟩ := pi1_surjective hJ hK hcJ hcK P hq
    rw [← hvpi, convexHiveOfPuzzle_pi1 hI hJ hK hcI hcJ hcK P hv,
      pot_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g hβ hγ hv,
      ← pi1_puzzleOfConvexHive hI hJ hK hcI hcJ hcK g hβ hγ hv]
  · rw [(convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).2.2.off_tri q hq, g.2.2.off_tri q hq]

/-- **KTW Theorem 1 (convex-hive version)**: for `I, J, K ⊆ range (k + m)` of cardinality `k`,
convex integer hives with reversed `hornPart` boundaries are in bijection with KTW puzzles
`Puzzle (k + m) I J K`.

**Source.** Allen Knutson, Terence Tao, and Christopher Woodward, *The honeycomb model of
`GL_n(ℂ)` tensor products II: Puzzles determine facets of the Littlewood–Richardson cone*,
J. Amer. Math. Soc. 17 (2004), 19–48, `arXiv:math/0107011v2`, §1.2, Theorem 1, p. 3 (proved in
§5, p. 23). The proof here uses the discrete Legendre pairing instead. -/
noncomputable def convexHiveEquivPuzzle {k m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (k + m)) (hJ : J ⊆ range (k + m)) (hK : K ⊆ range (k + m))
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k) :
    ConvexHive k (hornPart I) (hornPart J) (hornPart K) ≃ Puzzle (k + m) I J K where
  toFun := puzzleOfConvexHive hI hJ hK hcI hcJ hcK
  invFun := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK
  left_inv := convexHiveOfPuzzle_puzzleOfConvexHive hI hJ hK hcI hcJ hcK
  right_inv := puzzleOfConvexHive_convexHiveOfPuzzle hI hJ hK hcI hcJ hcK

/-- **KTW Theorem 1 (integer-hive version)**: for `I, J, K ⊆ range n` of cardinality `k ≤ n`,
`IntHive k (hornPart J) (hornPart I) (hornPart K) ≃ Puzzle n I J K`.

The swap `(J, I)` reflects the `180°` reversal `intHiveEquivConvexHive` between concave integer
hives and convex integer hives; by symmetry of Littlewood–Richardson coefficients, both counts
equal `lrCoeff (hornPart I) (hornPart J) (hornPart K)`. -/
noncomputable def intHiveEquivPuzzle {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k) :
    IntHive k (hornPart J) (hornPart I) (hornPart K) ≃ Puzzle n I J K :=
  have hkn : k ≤ n := by
    rw [← hcI]
    exact (card_le_card hI).trans (by rw [card_range])
  have hn : k + (n - k) = n := Nat.add_sub_cancel' hkn
  ((intHiveEquivConvexHive k (hornPart I) (hornPart J) (hornPart K)).trans
    (convexHiveEquivPuzzle (hn.symm ▸ hI) (hn.symm ▸ hJ) (hn.symm ▸ hK) hcI hcJ hcK)).trans
    (Equiv.cast (by rw [hn]))

/-- **KTW Puzzle Rule (KTW 2004, Theorem 1)**: for `I, J, K ⊆ range n` of common cardinality `k`,
the Littlewood–Richardson coefficient `lrCoeff (hornPart I) (hornPart J) (hornPart K)` equals the
number of KTW puzzles `(Nat.card (Puzzle n I J K) : ℚ)`. -/
theorem lrCoeff_hornPart_eq_card_puzzle {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k) :
    lrCoeff (hornPart I) (hornPart J) (hornPart K) = (Nat.card (Puzzle n I J K) : ℚ) := by
  have hcomm : lrCoeff (hornPart I) (hornPart J) (hornPart K) =
      lrCoeff (hornPart J) (hornPart I) (hornPart K) := by
    unfold lrCoeff EnumerativeCombinatorics.lrCoeff
    rw [mul_comm]
  have hlI : (hornPart I).length ≤ k := (hornPart_length_le I).trans hcI.le
  have hlJ : (hornPart J).length ≤ k := (hornPart_length_le J).trans hcJ.le
  have hlK : (hornPart K).length ≤ k := (hornPart_length_le K).trans hcK.le
  rw [hcomm, lrCoeff_eq_card_intHive hlJ hlI hlK]
  exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr (intHiveEquivPuzzle hI hJ hK hcI hcJ hcK))

/-- Positivity of a Grassmannian Littlewood–Richardson coefficient is equivalent to the existence
of a KTW puzzle with boundary `(I, J, K)`. -/
theorem lrCoeff_hornPart_pos_iff_nonempty_puzzle {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k) :
    0 < lrCoeff (hornPart I) (hornPart J) (hornPart K) ↔ Nonempty (Puzzle n I J K) := by
  rw [lrCoeff_hornPart_eq_card_puzzle hI hJ hK hcI hcJ hcK, Nat.cast_pos]
  exact Nat.card_pos_iff.trans ⟨fun h => h.1, fun h => ⟨h, Finite.of_fintype (Puzzle n I J K)⟩⟩

/-- Multiplicity one for a Grassmannian Littlewood–Richardson coefficient is equivalent to the
existence of a unique KTW puzzle with boundary `(I, J, K)`. -/
theorem lrCoeff_hornPart_eq_one_iff_unique_puzzle {n k : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k) :
    lrCoeff (hornPart I) (hornPart J) (hornPart K) = 1 ↔ Nonempty (Unique (Puzzle n I J K)) := by
  rw [lrCoeff_hornPart_eq_card_puzzle hI hJ hK hcI hcJ hcK, Nat.cast_eq_one,
    Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, ⟨x⟩⟩
    exact ⟨⟨⟨x⟩, fun y => hsub.elim y x⟩⟩
  · rintro ⟨u⟩
    exact ⟨inferInstance, ⟨u.default⟩⟩

/-! ### Forward Horn inequality (KTW / Fulton) -/

/-- **Forward Horn inequality** (rational-hive version): if `RatHive n μ ν lam` is nonempty and
`0 < lrCoeff (hornPart I) (hornPart J) (hornPart K)` for `I, J, K ⊆ range n` of common
cardinality `k`, then the Horn inequality
`∑ r ∈ K, lam.rowLen r ≤ (∑ q ∈ I, μ.rowLen q) + ∑ p ∈ J, ν.rowLen p` holds. -/
theorem horn_inequality_of_ratHive {n k : ℕ} {μ ν lam : YoungDiagram}
    (h : RatHive n μ ν lam) {I J K : Finset ℕ}
    (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (hpos : 0 < lrCoeff (hornPart I) (hornPart J) (hornPart K)) :
    ∑ r ∈ K, lam.rowLen r ≤ (∑ q ∈ I, μ.rowLen q) + ∑ p ∈ J, ν.rowLen p := by
  obtain ⟨P⟩ := (lrCoeff_hornPart_pos_iff_nonempty_puzzle hI hJ hK hcI hcJ hcK).mp hpos
  have hineq := horn_inequality_of_puzzle hI hJ hK P h.2.1 h.2.2
  have hcast : ((∑ r ∈ K, lam.rowLen r : ℕ) : ℚ) ≤
      (((∑ q ∈ I, μ.rowLen q) + ∑ p ∈ J, ν.rowLen p : ℕ) : ℚ) := by
    push_cast; exact hineq
  exact Nat.cast_le.mp hcast

/-- **Forward Horn inequality** (`lrCoeff` version): if `0 < lrCoeff μ ν lam` with
`μ.length, ν.length, lam.length ≤ n`, then every Horn subset inequality holds for `I, J, K ⊆ range n`
of common cardinality `k` with `0 < lrCoeff (hornPart I) (hornPart J) (hornPart K)`.

**Source.** William Fulton, *Eigenvalues, invariant factors, highest weights, and Schubert
calculus*, Bull. Amer. Math. Soc. 37 (2000), 209–249, Theorems 11–12 (necessity direction),
proved via KTW puzzles (Knutson–Tao–Woodward 2004, `arXiv:math/0107011v2`, §2, Theorem 2,
p. 6). -/
theorem horn_inequality_of_lrCoeff_pos {n k : ℕ} {μ ν lam : YoungDiagram}
    (hμ : μ.length ≤ n) (hν : ν.length ≤ n) (hlam : lam.length ≤ n)
    (hpos : 0 < lrCoeff μ ν lam)
    {I J K : Finset ℕ} (hI : I ⊆ range n) (hJ : J ⊆ range n) (hK : K ⊆ range n)
    (hcI : I.card = k) (hcJ : J.card = k) (hcK : K.card = k)
    (hHorn : 0 < lrCoeff (hornPart I) (hornPart J) (hornPart K)) :
    ∑ r ∈ K, lam.rowLen r ≤ (∑ q ∈ I, μ.rowLen q) + ∑ p ∈ J, ν.rowLen p := by
  obtain ⟨h⟩ := (lrCoeff_pos_iff_nonempty_intHive hμ hν hlam).mp hpos
  obtain ⟨P⟩ := (lrCoeff_hornPart_pos_iff_nonempty_puzzle hI hJ hK hcI hcJ hcK).mp hHorn
  have hineq := horn_inequality_of_puzzle hI hJ hK P h.2.1 h.2.2
  have hcast : ((∑ r ∈ K, lam.rowLen r : ℕ) : ℤ) ≤
      (((∑ q ∈ I, μ.rowLen q) + ∑ p ∈ J, ν.rowLen p : ℕ) : ℤ) := by
    push_cast; exact hineq
  exact Nat.cast_le.mp hcast

end Hive
