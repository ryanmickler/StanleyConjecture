import StanleyConj.HiveFulton

/-!
# The King–Tollu–Toumazet factorization at an essential Horn equality

This module proves the Littlewood–Richardson factorization theorem of King, Tollu, and
Toumazet (JCTA 116, 2009, Theorem 1.4) on tight essential Horn faces, using the puzzle–hive
bijection (`StanleyConj/HivePuzzleBijection.lean`) and puzzle rigidity / absence of gentle
loops (`StanleyConj/HiveRigidity.lean`, `StanleyConj/HiveFulton.lean`).

Let `n = r + m`, let `I, J, K ⊆ range n` be `r`-element subsets forming an essential Horn
triple (`lrCoeff (hornPart I) (hornPart J) (hornPart K) = 1`), and let `P : Puzzle n I J K`
be the unique (hence gentle-loop-free) puzzle for `(I, J, K)`. For any partitions `μ, ν, lam`
of length at most `n` with `lam.size = μ.size + ν.size` and tight on `(I, J, K)`:
`∑ i ∈ I, μ.rowLen i + ∑ j ∈ J, ν.rowLen j = ∑ k ∈ K, lam.rowLen k`,
we construct an explicit bijection
`IntHive n μ ν lam ≃ IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀`
where `(μ₁, ν₁, lam₁)` and `(μ₀, ν₀, lam₀)` are the restricted and complementary row
partitions for `(I, J, K)`.

* **Forward composition (`composeHive`):** Given `(h₁, h₀)`, set
  `h(v) = h₁(pi1 P v) + h₀(pi0 P v)` on `Tri n`. Non-regular rhombi are nonnegative by
  `h₁.isHive`, `h₀.isHive`, and 1D line concavity; regular rhombi ending on `∂ Tri n` are
  nonnegative by monotonicity of `μ, ν, lam`; at every interior vertex `w ∈ Inner n`, each
  incoming regular edge satisfies an identity, checked on the 29 valid stars, expressing its
  slack as the sum of the slacks of its gentle outgoing regular edges, or as one of them plus a
  single unit-rhombus slack of `h₁` or `h₀`. Absence of gentle loops (`¬ P.HasGentleLoop`) then
  forces all rhombus slacks of `h` to be nonnegative.
* **Inverse extraction (`extractHive`):** Given a tight hive `h ∈ IntHive n μ ν lam`, every
  `.ten`-rhombus of `P` is flat in `h` (`flat_of_puzzle_tight`). Using the Legendre region
  `InRegion` of `g = convexHiveOfPuzzle P` and a 3-variable hive exchange lemma, `h` splits
  uniquely as `h(v) = h₁(pi1 P v) + h₀(pi0 P v)` with `h₁(0, 0) = h₀(0, 0) = 0`, and
  telescoping `slack h` along the `.ten`-rhombus strips proves `h₁` and `h₀` are hives.

All geometric definitions use the `TriGrid` conventions aligned with
`AFPublic.Shared.Combinatorics.TriangularGrid.{Defs,Basic}`.

## Main results

* `Hive.intHiveEquivProdOfEssentialHorn`: explicit bijection
  `IntHive (r + m) μ ν lam ≃ IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀`.
* `Hive.lrCoeff_eq_mul_of_essential_horn`:
  `lrCoeff μ ν lam = lrCoeff μ₁ ν₁ lam₁ * lrCoeff μ₀ ν₀ lam₀`.

## References

* R. C. King, C. Tollu, and F. Toumazet, *Factorisation of Littlewood–Richardson
  coefficients*, J. Combin. Theory Ser. A 116 (2009), 314–333, Theorem 1.4 (p. 315).
* A. Knutson, T. Tao, and C. Woodward, *The honeycomb model of `GL_n(ℂ)` tensor products II:
  Puzzles determine facets of the Littlewood–Richardson cone*, J. Amer. Math. Soc. 17 (2004),
  19–48, `arXiv:math/0107011v2`.
-/

noncomputable section

open Finset TriGrid

namespace Hive

/-! ### 1. 1D line concavity, strip telescoping, and 3-variable convex-hive exchange -/

/-- Negating an integer hive yields a convex hive. -/
lemma isConvexHive_neg {n : ℕ} {f : Vtx → ℤ} (hf : IsIntHive n f) :
    IsConvexHive n (fun v => -f v) := by
  intro p d hr
  have h := hf p d hr
  simp only [slack] at h ⊢
  linarith

/-- Every integer hive is 1D concave along every length-2 grid segment in `Tri n`. -/
lemma intHive_line_step {n : ℕ} {f : Vtx → ℤ} (hf : IsIntHive n f)
    {v : Vtx} {m : ZMod 6} (h0 : v - u m ∈ Tri n) (h1 : v ∈ Tri n) (h2 : v + u m ∈ Tri n) :
    0 ≤ 2 * f v - f (v + u m) - f (v - u m) := by
  have h := convexHive_line_step (isConvexHive_neg hf) h0 h1 h2
  linarith

/-- Pure algebraic strip telescoping along `u (k + 1)`: summing `slack h (v₀ + j • u (k + 1)) k`
for `j = 0, …, d` collapses to four endpoint evaluations. -/
lemma sum_slack_strip_right (h : Vtx → ℤ) (v₀ : Vtx) (k : ZMod 6) (d : ℕ) :
    ∑ j ∈ range (d + 1), slack h (v₀ + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2)) k =
      (h v₀ - h (v₀ + u (k - 1))) +
        (h (v₀ + ((d : ℤ) * (u (k + 1)).1, (d : ℤ) * (u (k + 1)).2) + u k) -
         h (v₀ + ((d : ℤ) * (u (k + 1)).1, (d : ℤ) * (u (k + 1)).2) + u (k + 1))) := by
  induction d with
  | zero =>
    have hz : v₀ + ((0 : ℤ) * (u (k + 1)).1, (0 : ℤ) * (u (k + 1)).2) = v₀ := by
      ext <;> simp
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, hz, slack]
    ring
  | succ d ih =>
    rw [sum_range_succ, ih]
    set vd : Vtx := v₀ + ((d : ℤ) * (u (k + 1)).1, (d : ℤ) * (u (k + 1)).2)
    set vd1 : Vtx := v₀ + (((d + 1 : ℕ) : ℤ) * (u (k + 1)).1, ((d + 1 : ℕ) : ℤ) * (u (k + 1)).2)
    have hstep : vd + u (k + 1) = vd1 := by
      ext <;> (simp only [vd, vd1, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]; ring)
    have hback : vd1 + u (k - 1) = vd + u k := by
      have hu : u (k + 1) + u (k - 1) = u k := by
        rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [← hstep, add_assoc, hu]
    rw [hstep]
    simp only [slack, hback]
    ring

/-- Pure algebraic strip telescoping along `u (k - 1)`: summing `slack h (v₀ + j • u (k - 1)) k`
for `j = 0, …, d` collapses to four endpoint evaluations. -/
lemma sum_slack_strip_left (h : Vtx → ℤ) (v₀ : Vtx) (k : ZMod 6) (d : ℕ) :
    ∑ j ∈ range (d + 1), slack h (v₀ + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2)) k =
      (h v₀ - h (v₀ + u (k + 1))) +
        (h (v₀ + ((d : ℤ) * (u (k - 1)).1, (d : ℤ) * (u (k - 1)).2) + u k) -
         h (v₀ + ((d : ℤ) * (u (k - 1)).1, (d : ℤ) * (u (k - 1)).2) + u (k - 1))) := by
  induction d with
  | zero =>
    have hz : v₀ + ((0 : ℤ) * (u (k - 1)).1, (0 : ℤ) * (u (k - 1)).2) = v₀ := by
      ext <;> simp
    simp only [zero_add, range_one, sum_singleton, Nat.cast_zero, hz, slack]
    ring
  | succ d ih =>
    rw [sum_range_succ, ih]
    set vd : Vtx := v₀ + ((d : ℤ) * (u (k - 1)).1, (d : ℤ) * (u (k - 1)).2)
    set vd1 : Vtx := v₀ + (((d + 1 : ℕ) : ℤ) * (u (k - 1)).1, ((d + 1 : ℕ) : ℤ) * (u (k - 1)).2)
    have hstep : vd + u (k - 1) = vd1 := by
      ext <;> (simp only [vd, vd1, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]; ring)
    have hback : vd1 + u (k + 1) = vd + u k := by
      have hu : u (k - 1) + u (k + 1) = u k := by
        rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [← hstep, add_assoc, hu]
    rw [hstep]
    simp only [slack, hback]
    ring

/-- Every nonzero integer displacement in `Vtx` lies in one of the six `60°` cones
`{a • u d + c • u (d + 1) | 1 ≤ a, 0 ≤ c}`. -/
lemma exists_cone_decomp {δ : Vtx} (hδ : δ ≠ (0, 0)) :
    ∃ (d : ZMod 6) (a c : ℕ), 1 ≤ a ∧
      δ = ((a : ℤ) * (u d).1 + (c : ℤ) * (u (d + 1)).1,
           (a : ℤ) * (u d).2 + (c : ℤ) * (u (d + 1)).2) := by
  rcases δ with ⟨dx, dy⟩
  have hne : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h; push Not at h; exact hδ (Prod.ext h.1 h.2)
  by_cases h1 : 0 ≤ dx ∧ dx < dy
  · refine ⟨0, (dy - dx).toNat, dx.toNat, by omega, ?_⟩
    rw [show (0 : ZMod 6) + 1 = 1 by decide]
    ext <;> (simp [u_zero, u_one]; omega)
  · by_cases h2 : 0 < dy ∧ dy ≤ dx
    · refine ⟨1, dy.toNat, (dx - dy).toNat, by omega, ?_⟩
      rw [show (1 : ZMod 6) + 1 = 2 by decide]
      ext <;> (simp [u_one, u_two]; omega)
    · by_cases h3 : 0 < dx ∧ dy ≤ 0
      · refine ⟨2, dx.toNat, (-dy).toNat, by omega, ?_⟩
        rw [show (2 : ZMod 6) + 1 = 3 by decide]
        ext <;> (simp [u_two, u_three]; omega)
      · by_cases h4 : dx ≤ 0 ∧ dy < dx
        · refine ⟨3, (dx - dy).toNat, (-dx).toNat, by omega, ?_⟩
          rw [show (3 : ZMod 6) + 1 = 4 by decide]
          ext <;> (simp [u_three, u_four]; omega)
        · by_cases h5 : dy < 0 ∧ dx ≤ dy
          · refine ⟨4, (-dy).toNat, (dy - dx).toNat, by omega, ?_⟩
            rw [show (4 : ZMod 6) + 1 = 5 by decide]
            ext <;> (simp [u_four, u_five]; omega)
          · refine ⟨5, (-dx).toNat, dy.toNat, by omega, ?_⟩
            have h6 : dx < 0 ∧ 0 ≤ dy := by omega
            rw [show (5 : ZMod 6) + 1 = 0 by decide]
            ext <;> (simp [u_five, u_zero]; omega)

/-- Every lattice point in the `60°` parallelogram spanned by `u d` and `u (d + 1)` between
two points `q, q' ∈ Tri n` lies in `Tri n`. -/
lemma cone_point_mem_tri {n : ℕ} {q q' : Vtx} (hq : q ∈ Tri n) (hq' : q' ∈ Tri n)
    {d : ZMod 6} {a c : ℕ}
    (heq : q' = q + ((a : ℤ) * (u d).1 + (c : ℤ) * (u (d + 1)).1,
                     (a : ℤ) * (u d).2 + (c : ℤ) * (u (d + 1)).2))
    {a' c' : ℕ} (ha' : a' ≤ a) (hc' : c' ≤ c) :
    q + ((a' : ℤ) * (u d).1 + (c' : ℤ) * (u (d + 1)).1,
         (a' : ℤ) * (u d).2 + (c' : ℤ) * (u (d + 1)).2) ∈ Tri n := by
  rcases q with ⟨qx, qy⟩; rcases q' with ⟨q'x, q'y⟩
  simp only [Tri, Set.mem_ofPred_eq] at hq hq' ⊢
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at heq
  rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (0 : ZMod 6) + 1 = 1 by decide] at heq ⊢; simp [u_zero, u_one] at heq ⊢; omega
  · rw [show (1 : ZMod 6) + 1 = 2 by decide] at heq ⊢; simp [u_one, u_two] at heq ⊢; omega
  · rw [show (2 : ZMod 6) + 1 = 3 by decide] at heq ⊢; simp [u_two, u_three] at heq ⊢; omega
  · rw [show (3 : ZMod 6) + 1 = 4 by decide] at heq ⊢; simp [u_three, u_four] at heq ⊢; omega
  · rw [show (4 : ZMod 6) + 1 = 5 by decide] at heq ⊢; simp [u_four, u_five] at heq ⊢; omega
  · rw [show (5 : ZMod 6) + 1 = 0 by decide] at heq ⊢; simp [u_five, u_zero] at heq ⊢; omega

/-- **3-variable convex-hive exchange lemma:** if `φ` is a convex hive on `Tri n` and
`q' - q = a • u d + c • u (d + 1)` with `1 ≤ a`, then stepping `q` by `+ u d` and `q'`
by `- u d` stays in `Tri n` and satisfies `φ (q + u d) + φ (q' - u d) ≤ φ q + φ q'`. -/
lemma convexHive_exchange_cone {n : ℕ} {φ : Vtx → ℤ} (hφ : IsConvexHive n φ)
    {q q' : Vtx} (hq : q ∈ Tri n) (hq' : q' ∈ Tri n)
    {d : ZMod 6} {a c : ℕ} (ha : 1 ≤ a)
    (heq : q' = q + ((a : ℤ) * (u d).1 + (c : ℤ) * (u (d + 1)).1,
                     (a : ℤ) * (u d).2 + (c : ℤ) * (u (d + 1)).2)) :
    q + u d ∈ Tri n ∧ q' - u d ∈ Tri n ∧ φ (q + u d) + φ (q' - u d) ≤ φ q + φ q' := by
  let pt : ℕ → ℕ → Vtx := fun a' c' =>
    q + ((a' : ℤ) * (u d).1 + (c' : ℤ) * (u (d + 1)).1,
         (a' : ℤ) * (u d).2 + (c' : ℤ) * (u (d + 1)).2)
  have hmem : ∀ a' c', a' ≤ a → c' ≤ c → pt a' c' ∈ Tri n := fun a' c' ha' hc' =>
    cone_point_mem_tri hq hq' heq ha' hc'
  have hpt00 : pt 0 0 = q := by ext <;> simp [pt]
  have hpt10 : pt 1 0 = q + u d := by ext <;> simp [pt]
  have hptac : pt a c = q' := heq.symm
  have hpta1c : pt (a - 1) c = q' - u d := by
    rw [← hptac]
    ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Nat.cast_sub ha, Nat.cast_one]; ring)
  -- Step 1: 1D convexity along `c' = 0`: `φ (pt 1 0) - φ (pt 0 0) ≤ φ (pt a 0) - φ (pt (a - 1) 0)`
  have hline : ∀ t : ℕ, 1 ≤ t → t ≤ a →
      φ (pt 1 0) - φ (pt 0 0) ≤ φ (pt t 0) - φ (pt (t - 1) 0) := by
    intro t ht hta
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; exact le_rfl
      · have hprev := ih (by omega) (by omega)
        have hsub1 : t + 1 - 1 = t := by omega
        rw [hsub1]
        have hm0 : pt t 0 - u d = pt (t - 1) 0 := by
          ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Nat.cast_sub (show 1 ≤ t by omega), Nat.cast_one]; ring)
        have hm2 : pt t 0 + u d = pt (t + 1) 0 := by
          ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]; ring)
        have hstep := convexHive_line_step hφ
          (hm0 ▸ hmem (t - 1) 0 (by omega) (Nat.zero_le c))
          (hmem t 0 (by omega) (Nat.zero_le c))
          (hm2 ▸ hmem (t + 1) 0 hta (Nat.zero_le c))
        rw [hm0, hm2] at hstep
        linarith
  have hstep1 : φ (pt 1 0) - φ (pt 0 0) ≤ φ (pt a 0) - φ (pt (a - 1) 0) :=
    hline a ha le_rfl
  -- Step 2: cross-step monotonicity along `c'`:
  -- `φ (pt a 0) - φ (pt (a - 1) 0) ≤ φ (pt a c) - φ (pt (a - 1) c)`
  have hcross : ∀ s : ℕ, s ≤ c →
      φ (pt a 0) - φ (pt (a - 1) 0) ≤ φ (pt a s) - φ (pt (a - 1) s) := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ s ih =>
      have hprev := ih (by omega)
      -- Unit rhombus at `p = pt (a - 1) (s + 1)` with direction `d - 1`:
      -- `p + u (d - 1) = pt a s`, `p + u d = pt a (s + 1)`, `p + u (d - 2) = pt (a - 1) s`
      have hu1 : u (d + 1) + u (d - 1) = u d := by
        rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hu2 : u (d + 1) + u ((d - 1) - 1) = (0, 0) := by
        rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hp1 : pt (a - 1) (s + 1) + u (d - 1) = pt a s := by
        have h := congrArg Prod.fst hu1
        have h' := congrArg Prod.snd hu1
        simp only [Prod.fst_add, Prod.snd_add] at h h'
        ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Nat.cast_sub ha, Nat.cast_add,
          Nat.cast_one]; linarith)
      have hp2 : pt (a - 1) (s + 1) + u ((d - 1) + 1) = pt a (s + 1) := by
        rw [sub_add_cancel]
        ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Nat.cast_sub ha, Nat.cast_one]; ring)
      have hp3 : pt (a - 1) (s + 1) + u ((d - 1) - 1) = pt (a - 1) s := by
        have h := congrArg Prod.fst hu2
        have h' := congrArg Prod.snd hu2
        simp only [Prod.fst_add, Prod.snd_add] at h h'
        ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]; linarith)
      have hrh : RhombIn n (pt (a - 1) (s + 1)) (d - 1) :=
        ⟨hmem (a - 1) (s + 1) (by omega) hs,
         hp1 ▸ hmem a s le_rfl (by omega),
         hp2 ▸ hmem a (s + 1) le_rfl hs,
         hp3 ▸ hmem (a - 1) s (by omega) (by omega)⟩
      have hsl := hφ (pt (a - 1) (s + 1)) (d - 1) hrh
      simp only [slack, hp1, hp2, hp3] at hsl
      linarith
  have hstep2 := hcross c le_rfl
  refine ⟨hpt10 ▸ hmem 1 0 ha (Nat.zero_le c),
          hpta1c ▸ hmem (a - 1) c (by omega) le_rfl, ?_⟩
  rw [hpt00, hpt10] at hstep1
  rw [hptac, hpta1c] at hstep2
  linarith

/-- Any two minimizers of a convex hive `φ` on `Tri n` are connected by a sequence of unit
grid steps staying within the set of minimizers. -/
lemma convexHive_min_connected {n : ℕ} {φ : Vtx → ℤ} (hφ : IsConvexHive n φ)
    {P : Vtx → Prop}
    (hstep : ∀ {x : Vtx} {d : ZMod 6}, x ∈ Tri n → x + u d ∈ Tri n →
      (∀ z ∈ Tri n, φ x ≤ φ z) → (∀ z ∈ Tri n, φ (x + u d) ≤ φ z) → P x → P (x + u d))
    {q q' : Vtx} (hq : q ∈ Tri n) (hq' : q' ∈ Tri n)
    (hmin : ∀ z ∈ Tri n, φ q ≤ φ z) (hmin' : ∀ z ∈ Tri n, φ q' ≤ φ z)
    (hPq : P q) : P q' := by
  let dist : Vtx → Vtx → ℕ := fun x y =>
    (x.1 - y.1).natAbs + (x.2 - y.2).natAbs + ((x.2 - x.1) - (y.2 - y.1)).natAbs
  have hrec : ∀ N : ℕ, ∀ x ∈ Tri n, (∀ z ∈ Tri n, φ x ≤ φ z) → dist x q' ≤ N → P x → P q' := by
    intro N
    induction N with
    | zero =>
      intro x _ _ hle hPx
      have h0 : dist x q' = 0 := Nat.eq_zero_of_le_zero hle
      have hx1 : x.1 = q'.1 := by
        have : (x.1 - q'.1).natAbs = 0 := by simp only [dist] at h0; omega
        exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp this)
      have hx2 : x.2 = q'.2 := by
        have : (x.2 - q'.2).natAbs = 0 := by simp only [dist] at h0; omega
        exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp this)
      rwa [show x = q' from Prod.ext hx1 hx2] at hPx
    | succ N ih =>
      intro x hx hminx hle hPx
      by_cases heq : x = q'
      · rwa [heq] at hPx
      · have hne : q' - x ≠ (0, 0) := fun h => heq (sub_eq_zero.mp h).symm
        obtain ⟨d, a, c, ha, hdec⟩ := exists_cone_decomp hne
        have hq'eq : q' = x + ((a : ℤ) * (u d).1 + (c : ℤ) * (u (d + 1)).1,
                               (a : ℤ) * (u d).2 + (c : ℤ) * (u (d + 1)).2) := by
          ext
          · have := congrArg Prod.fst hdec; simp only [Prod.fst_sub] at this; simp; linarith
          · have := congrArg Prod.snd hdec; simp only [Prod.snd_sub] at this; simp; linarith
        obtain ⟨hx1, hq1, hineq⟩ := convexHive_exchange_cone hφ hx hq' ha hq'eq
        have hminx1 : ∀ z ∈ Tri n, φ (x + u d) ≤ φ z := by
          intro z hz
          have h1 : φ q' ≤ φ (q' - u d) := hmin' (q' - u d) hq1
          have h2 : φ x ≤ φ z := hminx z hz
          linarith
        have hPx1 : P (x + u d) := hstep hx hx1 hminx hminx1 hPx
        have hdist : dist (x + u d) q' < dist x q' := by
          have hdx : (x + u d).1 - q'.1 = -(((a - 1 : ℕ) : ℤ) * (u d).1 + (c : ℤ) * (u (d + 1)).1) := by
            have := congrArg Prod.fst hq'eq
            simp only [Prod.fst_add, Nat.cast_sub ha, Nat.cast_one] at this ⊢; linarith
          have hdy : (x + u d).2 - q'.2 = -(((a - 1 : ℕ) : ℤ) * (u d).2 + (c : ℤ) * (u (d + 1)).2) := by
            have := congrArg Prod.snd hq'eq
            simp only [Prod.snd_add, Nat.cast_sub ha, Nat.cast_one] at this ⊢; linarith
          have hx0 : x.1 - q'.1 = -((a : ℤ) * (u d).1 + (c : ℤ) * (u (d + 1)).1) := by
            have := congrArg Prod.fst hq'eq; simp only [Prod.fst_add] at this; linarith
          have hy0 : x.2 - q'.2 = -((a : ℤ) * (u d).2 + (c : ℤ) * (u (d + 1)).2) := by
            have := congrArg Prod.snd hq'eq; simp only [Prod.snd_add] at this; linarith
          simp only [dist]
          have hsub_eq1 : (x + u d).2 - (x + u d).1 - (q'.2 - q'.1) =
              ((x + u d).2 - q'.2) - ((x + u d).1 - q'.1) := by ring
          have hsub_eq0 : x.2 - x.1 - (q'.2 - q'.1) = (x.2 - q'.2) - (x.1 - q'.1) := by ring
          rw [hsub_eq1, hsub_eq0, hdx, hdy, hx0, hy0]
          rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [show (0 : ZMod 6) + 1 = 1 by decide]; simp [u_zero, u_one]; omega
          · rw [show (1 : ZMod 6) + 1 = 2 by decide]; simp [u_one, u_two]; omega
          · rw [show (2 : ZMod 6) + 1 = 3 by decide]; simp [u_two, u_three]; omega
          · rw [show (3 : ZMod 6) + 1 = 4 by decide]; simp [u_three, u_four]; omega
          · rw [show (4 : ZMod 6) + 1 = 5 by decide]; simp [u_four, u_five]; omega
          · rw [show (5 : ZMod 6) + 1 = 0 by decide]; simp [u_five, u_zero]; omega
        exact ih (x + u d) hx1 hminx1 (by omega) hPx1
  exact hrec (dist q q') q hq hmin le_rfl hPq

/-! ### 2. Boundary subset row-length helpers -/

/-- Prefix sum of `f ∘ orderEmbOfFin` up to `#(S.filter (· < t))` equals the sum of `f` over
`S.filter (· < t)`. -/
lemma sum_range_orderEmbOfFin {S : Finset ℕ} {k : ℕ} (hc : S.card = k)
    (f : ℕ → ℤ) {t : ℕ} :
    ∑ a ∈ range (S.filter (· < t)).card,
      (if h : a < k then f (S.orderEmbOfFin hc ⟨a, h⟩) else 0) =
      ∑ s ∈ S.filter (· < t), f s := by
  have hle : (S.filter (· < t)).card ≤ k := (card_filter_le S _).trans hc.le
  let e := S.orderEmbOfFin hc
  have himg : (range (S.filter (· < t)).card).image
      (fun a => if h : a < k then e ⟨a, h⟩ else 0) = S.filter (· < t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases mem_image.mp hx with ⟨a, ha, rfl⟩
      have halt : a < (S.filter (· < t)).card := mem_range.mp ha
      have hak : a < k := halt.trans_le hle
      simp only [hak, dite_true, mem_filter]
      refine ⟨orderEmbOfFin_mem S hc ⟨a, hak⟩, ?_⟩
      -- If `e ⟨a, hak⟩ ≥ t`, then all `S.filter (· < t)` lie strictly below `e ⟨a, hak⟩`,
      -- giving at most `a` elements, contradicting `a < #(S.filter (· < t))`.
      by_contra hge; push Not at hge
      have hsub : S.filter (· < t) ⊆ (range a).image (fun b => if hb : b < k then e ⟨b, hb⟩ else 0) := by
        intro y hy
        have hyS : y ∈ S := (mem_filter.mp hy).1
        have hyt : y < t := (mem_filter.mp hy).2
        have hmem_range : y ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hyS
        rcases hmem_range with ⟨⟨b, hbk⟩, rfl⟩
        have hba : b < a := by
          have : e ⟨b, hbk⟩ < e ⟨a, hak⟩ := lt_of_lt_of_le hyt hge
          exact e.strictMono.lt_iff_lt.mp this
        exact mem_image.mpr ⟨b, mem_range.mpr hba, by simp [hbk]⟩
      have hcard := (card_le_card hsub).trans card_image_le
      rw [card_range] at hcard
      omega
    · rw [card_image_of_injOn]
      · simp
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 : a₁ < k := (mem_range.mp ha₁).trans_le hle
        have h2 : a₂ < k := (mem_range.mp ha₂).trans_le hle
        simp only [h1, h2, dite_true] at heq
        exact congrArg Fin.val (e.injective heq)
  conv_rhs => rw [← himg]
  rw [sum_image]
  · refine sum_congr rfl fun a ha => ?_
    have hak : a < k := (mem_range.mp ha).trans_le hle
    simp [hak, e]
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : a₁ < k := (mem_range.mp ha₁).trans_le hle
    have h2 : a₂ < k := (mem_range.mp ha₂).trans_le hle
    simp only [h1, h2, dite_true] at heq
    exact congrArg Fin.val (e.injective heq)

/-- If `ρ₁` has row lengths `ρ.rowLen (S.orderEmbOfFin hc a)` for `a < k`, then its prefix sum
up to `#(S.filter (· < t))` equals `∑ s ∈ S.filter (· < t), (ρ.rowLen s : ℤ)`. -/
lemma sum_range_rowLen_sub {S : Finset ℕ} {k : ℕ} (hc : S.card = k)
    {ρ ρ₁ : YoungDiagram}
    (hrow : ∀ a : Fin k, ρ₁.rowLen a.val = ρ.rowLen (S.orderEmbOfFin hc a)) {t : ℕ} :
    ∑ a ∈ range (S.filter (· < t)).card, (ρ₁.rowLen a : ℤ) =
      ∑ s ∈ S.filter (· < t), (ρ.rowLen s : ℤ) := by
  have hle : (S.filter (· < t)).card ≤ k := (card_filter_le S _).trans hc.le
  rw [← sum_range_orderEmbOfFin hc (fun s => (ρ.rowLen s : ℤ))]
  refine sum_congr rfl fun a ha => ?_
  have hak : a < k := (mem_range.mp ha).trans_le hle
  simp [hak, hrow ⟨a, hak⟩]

/-- Complementary filter count: for `S ⊆ range n` and `t ≤ n`,
`#(S.filter (· < t)) + #((range n \ S).filter (· < t)) = t`. -/
lemma card_filter_add_sdiff {S : Finset ℕ} {n t : ℕ} (_hS : S ⊆ range n) (ht : t ≤ n) :
    (S.filter (· < t)).card + ((range n \ S).filter (· < t)).card = t := by
  have hdisj : Disjoint (S.filter (· < t)) ((range n \ S).filter (· < t)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).1
  rw [← card_union_of_disjoint hdisj]
  have hunion : S.filter (· < t) ∪ (range n \ S).filter (· < t) = range t := by
    ext x
    simp only [mem_union, mem_filter, mem_sdiff, mem_range]
    constructor
    · rintro (⟨_, hxt⟩ | ⟨_, hxt⟩); exact hxt; exact hxt
    · intro hxt
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxS, hxt⟩
      · exact Or.inr ⟨⟨lt_of_lt_of_le hxt ht, hxS⟩, hxt⟩
  rw [hunion, card_range]

/-- Complementary filter sum: for `S ⊆ range n` and `t ≤ n`,
`∑ s ∈ S.filter (· < t), f s + ∑ s ∈ (range n \ S).filter (· < t), f s = ∑ s ∈ range t, f s`. -/
lemma sum_filter_add_sdiff {S : Finset ℕ} {n t : ℕ} (_hS : S ⊆ range n) (ht : t ≤ n)
    (f : ℕ → ℤ) :
    ∑ s ∈ S.filter (· < t), f s + ∑ s ∈ (range n \ S).filter (· < t), f s =
      ∑ s ∈ range t, f s := by
  have hdisj : Disjoint (S.filter (· < t)) ((range n \ S).filter (· < t)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).1
  rw [← sum_union hdisj]
  have hunion : S.filter (· < t) ∪ (range n \ S).filter (· < t) = range t := by
    ext x
    simp only [mem_union, mem_filter, mem_sdiff, mem_range]
    constructor
    · rintro (⟨_, hxt⟩ | ⟨_, hxt⟩); exact hxt; exact hxt
    · intro hxt
      by_cases hxS : x ∈ S
      · exact Or.inl ⟨hxS, hxt⟩
      · exact Or.inr ⟨⟨lt_of_lt_of_le hxt ht, hxS⟩, hxt⟩
  rw [hunion]

/-- Membership of `t` in `S` gives `S.orderEmbOfFin hc ⟨#(S.filter (· < t)), _⟩ = t`. -/
lemma orderEmbOfFin_card_filter_lt {S : Finset ℕ} {k : ℕ} (hc : S.card = k)
    {t : ℕ} (ht : t ∈ S) :
    ∃ hlt : (S.filter (· < t)).card < k, S.orderEmbOfFin hc ⟨(S.filter (· < t)).card, hlt⟩ = t := by
  let e := S.orderEmbOfFin hc
  have hmem : t ∈ Set.range e := by rw [range_orderEmbOfFin]; exact ht
  rcases hmem with ⟨⟨a, hak⟩, ha⟩
  have hcard : (S.filter (· < t)).card = a := by
    have heq : S.filter (· < t) = (range a).image (fun b => if hb : b < k then e ⟨b, hb⟩ else 0) := by
      ext y
      simp only [mem_filter, mem_image, mem_range]
      constructor
      · rintro ⟨hyS, hyt⟩
        have hyr : y ∈ Set.range e := by rw [range_orderEmbOfFin]; exact hyS
        rcases hyr with ⟨⟨b, hbk⟩, rfl⟩
        have hba : b < a := by
          have : e ⟨b, hbk⟩ < e ⟨a, hak⟩ := ha.symm ▸ hyt
          exact e.strictMono.lt_iff_lt.mp this
        exact ⟨b, hba, by simp [hbk]⟩
      · rintro ⟨b, hba, rfl⟩
        have hbk : b < k := hba.trans hak
        simp only [hbk, dite_true]
        refine ⟨orderEmbOfFin_mem S hc ⟨b, hbk⟩, ?_⟩
        rw [← ha]
        exact e.strictMono hba
    rw [heq, card_image_of_injOn]
    · simp
    · intro b₁ hb₁ b₂ hb₂ h
      have h1 : b₁ < k := (mem_range.mp hb₁).trans hak
      have h2 : b₂ < k := (mem_range.mp hb₂).trans hak
      simp only [h1, h2, dite_true] at h
      exact congrArg Fin.val (e.injective h)
  refine ⟨hcard ▸ hak, ?_⟩
  simpa [hcard] using ha

/-! ### 3. Forward map `composeHive` and its validity under `¬ P.HasGentleLoop` -/

/-- The composed height function `h₁(pi1 P v) + h₀(pi0 P v)` on `Tri n` (and `0` outside). -/
def composeFn {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (h₁ h₀ : Vtx → ℤ) (v : Vtx) : ℤ :=
  if v ∈ Tri n then h₁ (pi1 P v) + h₀ (pi0 P v) else 0

/-- Boundary values of `composeFn` match `(μ, ν, lam)`. -/
theorem hasBoundary_composeFn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (h₁ : IntHive r μ₁ ν₁ lam₁) (h₀ : IntHive m μ₀ ν₀ lam₀) :
    HasBoundary (r + m) (fun i => (lam.rowLen i : ℤ)) (fun i => (μ.rowLen i : ℤ))
      (fun i => (ν.rowLen i : ℤ)) (composeFn P h₁.1 h₀.1) where
  off_tri := fun v hv => by simp [composeFn, hv]
  left := fun t ht => by
    have hv : ((0 : ℤ), (t : ℤ)) ∈ Tri (r + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
    simp only [composeFn, hv, ite_true]
    have h1 := pi1_left_bdry P ht
    have h0 : pi0 P ((0 : ℤ), (t : ℤ)) = ((0 : ℤ), (((range (r + m) \ J).filter (· < t)).card : ℤ)) := by
      simp only [pi0, hv, ite_true, h1, Prod.mk_sub_mk, sub_zero]
      have hcard := card_filter_add_sdiff hJ ht
      ext <;> simp; omega
    have hle1 : (J.filter (· < t)).card ≤ r := (card_filter_le J _).trans hcJ.le
    have hle0 : ((range (r + m) \ J).filter (· < t)).card ≤ m :=
      (card_filter_le _ _).trans hcJ₀.le
    rw [h1, h0, h₁.2.2.left _ hle1, h₀.2.2.left _ hle0,
      sum_range_rowLen_sub hcJ hν₁, sum_range_rowLen_sub hcJ₀ hν₀,
      sum_filter_add_sdiff hJ ht]
  diag := fun t ht => by
    have hv : ((t : ℤ), (t : ℤ)) ∈ Tri (r + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
    simp only [composeFn, hv, ite_true]
    have h1 := pi1_diag_bdry P ht
    have h0 : pi0 P ((t : ℤ), (t : ℤ)) =
        ((((range (r + m) \ K).filter (· < t)).card : ℤ),
         (((range (r + m) \ K).filter (· < t)).card : ℤ)) := by
      simp only [pi0, hv, ite_true, h1, Prod.mk_sub_mk]
      have hcard := card_filter_add_sdiff hK ht
      ext <;> (simp; omega)
    have hle1 : (K.filter (· < t)).card ≤ r := (card_filter_le K _).trans hcK.le
    have hle0 : ((range (r + m) \ K).filter (· < t)).card ≤ m :=
      (card_filter_le _ _).trans hcK₀.le
    rw [h1, h0, h₁.2.2.diag _ hle1, h₀.2.2.diag _ hle0,
      sum_range_rowLen_sub hcK hlam₁, sum_range_rowLen_sub hcK₀ hlam₀,
      sum_filter_add_sdiff hK ht]
  bottom := fun t ht => by
    have hv : ((t : ℤ), ((r + m : ℕ) : ℤ)) ∈ Tri (r + m) := ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
    simp only [composeFn, hv, ite_true]
    have h1 := pi1_bottom_bdry hJ hcJ P ht
    have h0 : pi0 P ((t : ℤ), ((r + m : ℕ) : ℤ)) =
        ((((range (r + m) \ I).filter (· < t)).card : ℤ), (m : ℤ)) := by
      simp only [pi0, hv, ite_true, h1, Prod.mk_sub_mk]
      have hcard := card_filter_add_sdiff hI ht
      ext <;> (simp; try omega)
    have hle1 : (I.filter (· < t)).card ≤ r := (card_filter_le I _).trans hcI.le
    have hle0 : ((range (r + m) \ I).filter (· < t)).card ≤ m :=
      (card_filter_le _ _).trans hcI₀.le
    rw [h1, h0, h₁.2.2.bottom _ hle1, h₀.2.2.bottom _ hle0]
    have hJall : J.filter (· < r + m) = J := by
      ext a; simp only [mem_filter]; exact ⟨fun h => h.1, fun ha => ⟨ha, mem_range.mp (hJ ha)⟩⟩
    have hJ0all : (range (r + m) \ J).filter (· < r + m) = range (r + m) \ J := by
      ext a; simp only [mem_filter, mem_sdiff, mem_range]
      exact ⟨fun h => h.1, fun ha => ⟨ha, ha.1⟩⟩
    have hnu1 : ∑ p ∈ range r, (ν₁.rowLen p : ℤ) = ∑ s ∈ J.filter (· < r + m), (ν.rowLen s : ℤ) := by
      have := sum_range_rowLen_sub hcJ hν₁ (t := r + m)
      rw [hJall] at this ⊢
      rwa [hcJ] at this
    have hnu0 : ∑ p ∈ range m, (ν₀.rowLen p : ℤ) =
        ∑ s ∈ (range (r + m) \ J).filter (· < r + m), (ν.rowLen s : ℤ) := by
      have := sum_range_rowLen_sub hcJ₀ hν₀ (t := r + m)
      rw [hJ0all] at this ⊢
      rwa [hcJ₀] at this
    rw [hnu1, hnu0, sum_range_rowLen_sub hcI hμ₁, sum_range_rowLen_sub hcI₀ hμ₀]
    have hsJ := sum_filter_add_sdiff hJ (le_refl (r + m)) (fun s => (ν.rowLen s : ℤ))
    have hsI := sum_filter_add_sdiff hI ht (fun s => (μ.rowLen s : ℤ))
    linarith

/-- Express `slack (composeFn P h₁ h₀) p k` in terms of `h₁` and `h₀` shifted by `w1Dir`/`w0Dir`. -/
lemma slack_composeFn {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (h₁ h₀ : Vtx → ℤ) {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k) :
    slack (composeFn P h₁ h₀) p k =
      (h₁ (pi1 P p) + h₁ (pi1 P p + w1Dir k (P.edgeDir p k))
        - h₁ (pi1 P p + w1Dir (k + 1) (P.edgeDir p (k + 1)))
        - h₁ (pi1 P p + w1Dir (k - 1) (P.edgeDir p (k - 1)))) +
      (h₀ (pi0 P p) + h₀ (pi0 P p + w0Dir k (P.edgeDir p k))
        - h₀ (pi0 P p + w0Dir (k + 1) (P.edgeDir p (k + 1)))
        - h₀ (pi0 P p + w0Dir (k - 1) (P.edgeDir p (k - 1)))) := by
  simp only [slack, composeFn, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_true]
  rw [pi1_step_dir P hr.1 hr.2.1, pi1_step_dir P hr.1 hr.2.2.1, pi1_step_dir P hr.1 hr.2.2.2,
      pi0_step_dir P hr.1 hr.2.1, pi0_step_dir P hr.1 hr.2.2.1, pi0_step_dir P hr.1 hr.2.2.2]
  ring

private lemma card_filter_lt_succ (S : Finset ℕ) (n : ℕ) :
    (S.filter (· < n + 1)).card = (S.filter (· < n)).card + if n ∈ S then 1 else 0 := by
  have hsub : S.filter (· < n + 1) =
      if n ∈ S then insert n (S.filter (· < n)) else S.filter (· < n) := by
    split_ifs with hn
    · ext x; simp only [mem_filter, mem_insert]
      constructor
      · intro ⟨hxS, hxl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hxl with h | rfl
        · exact Or.inr ⟨hxS, h⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hxS, hxl⟩)
        · exact ⟨hn, Nat.lt_succ_self _⟩
        · exact ⟨hxS, Nat.lt_succ_of_lt hxl⟩
    · ext x; simp only [mem_filter]
      exact ⟨fun ⟨hxS, hxl⟩ => ⟨hxS, lt_of_le_of_ne (Nat.lt_succ_iff.mp hxl) (fun h => hn (h ▸ hxS))⟩,
             fun ⟨hxS, hxl⟩ => ⟨hxS, Nat.lt_succ_of_lt hxl⟩⟩
  rw [hsub]
  split_ifs with hn
  · rw [card_insert_of_notMem (by simp)]
  · omega

private lemma w1Dir_zero (k : ZMod 6) : w1Dir k .zero = (0, 0) := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma w0Dir_zero (k : ZMod 6) : w0Dir k .zero = u k := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma w1Dir_one (k : ZMod 6) : w1Dir k .one = u k := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma w0Dir_one (k : ZMod 6) : w0Dir k .one = (0, 0) := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma add_zero_vtx (v : Vtx) : v + (0, 0) = v := by ext <;> simp

private def allLabels : List PuzzleLabel := [.zero, .one, .ten]
private def allDirs : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

private lemma mem_allLabels (l : PuzzleLabel) : l ∈ allLabels := by cases l <;> decide
private lemma mem_allDirs (k : ZMod 6) : k ∈ allDirs := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def sameRhombOk (k : ZMod 6) (ek e1 em : PuzzleLabel) : Bool :=
  (w1Dir k ek == (0, 0) && w1Dir (k + 1) e1 == u (k + 2) &&
   w1Dir (k - 1) em == u (k + 5) && w0Dir k ek == w0Dir (k + 1) e1 && w0Dir (k - 1) em == (0, 0)) ||
  (w1Dir k ek == (0, 0) && w1Dir (k + 1) e1 == u (k + 5) &&
   w1Dir (k - 1) em == u (k + 2) && w0Dir k ek == w0Dir (k - 1) em && w0Dir (k + 1) e1 == (0, 0)) ||
  (w0Dir k ek == (0, 0) && w0Dir (k + 1) e1 == u (k + 1) &&
   w0Dir (k - 1) em == u (k + 4) && w1Dir k ek == w1Dir (k - 1) em && w1Dir (k + 1) e1 == (0, 0)) ||
  (w0Dir k ek == (0, 0) && w0Dir (k + 1) e1 == u (k + 4) &&
   w0Dir (k - 1) em == u (k + 1) && w1Dir k ek == w1Dir (k + 1) e1 && w1Dir (k - 1) em == (0, 0))

private def checkSameRhombBool : Bool :=
  allDirs.all fun k => allLabels.all fun ek => allLabels.all fun e1 =>
  allLabels.all fun em => allLabels.all fun ob1 => allLabels.all fun ob2 =>
    if ek != PuzzleLabel.ten && decide (ValidSector k ek ob1 e1) &&
       decide (ValidSector (k - 1) em ob2 ek) &&
       triTypeOfPair ek e1 == TriType.rhombTri && triTypeOfPair em ek == TriType.rhombTri
    then sameRhombOk k ek e1 em else true

private lemma checkSameRhombBool_true : checkSameRhombBool = true := by decide

private def bdryLOk (d : ZMod 6) (e0 e1 e2 e3 : PuzzleLabel) : Bool :=
  let ed : ZMod 6 → PuzzleLabel := ![e0, e1, e2, e3, .zero, .zero]
  e3 == .one && e0 == .zero &&
  w1Dir d (ed d) == w1Dir (d - 1) (ed (d - 1)) && w1Dir (d + 1) (ed (d + 1)) == u 3 &&
  w0Dir d (ed d) == w0Dir (d + 1) (ed (d + 1)) && w0Dir (d - 1) (ed (d - 1)) == u 0

private def checkBdryLBool : Bool :=
  [(1 : ZMod 6), 2].all fun d => [PuzzleLabel.zero, .one].all fun e0 =>
  [PuzzleLabel.zero, .one].all fun e3 => allLabels.all fun e1 => allLabels.all fun e2 =>
  allLabels.all fun o0 => allLabels.all fun o1 => allLabels.all fun o2 =>
    let ed : ZMod 6 → PuzzleLabel := ![e0, e1, e2, e3, .zero, .zero]
    if decide (ValidSector 0 e0 o0 e1) && decide (ValidSector 1 e1 o1 e2) &&
       decide (ValidSector 2 e2 o2 e3) &&
       triTypeOfPair (ed (d - 1)) (ed d) != triTypeOfPair (ed d) (ed (d + 1)) &&
       (triTypeOfPair (ed (d - 1)) (ed d) == TriType.zeroTri ||
        triTypeOfPair (ed d) (ed (d + 1)) == TriType.oneTri)
    then bdryLOk d e0 e1 e2 e3 else true

private lemma checkBdryLBool_true : checkBdryLBool = true := by decide

private def bdryDOk (d : ZMod 6) (e4 e5 e0 e1 : PuzzleLabel) : Bool :=
  let ed : ZMod 6 → PuzzleLabel := ![e0, e1, .zero, .zero, e4, e5]
  e4 == .zero && e1 == .one &&
  w1Dir d (ed d) == w1Dir (d - 1) (ed (d - 1)) && w1Dir (d + 1) (ed (d + 1)) == u 1 &&
  w0Dir d (ed d) == w0Dir (d + 1) (ed (d + 1)) && w0Dir (d - 1) (ed (d - 1)) == u 4

private def checkBdryDBool : Bool :=
  [(5 : ZMod 6), 0].all fun d => [PuzzleLabel.zero, .one].all fun e4 =>
  [PuzzleLabel.zero, .one].all fun e1 => allLabels.all fun e5 => allLabels.all fun e0 =>
  allLabels.all fun o4 => allLabels.all fun o5 => allLabels.all fun o0 =>
    let ed : ZMod 6 → PuzzleLabel := ![e0, e1, .zero, .zero, e4, e5]
    if decide (ValidSector 4 e4 o4 e5) && decide (ValidSector 5 e5 o5 e0) &&
       decide (ValidSector 0 e0 o0 e1) &&
       triTypeOfPair (ed (d - 1)) (ed d) != triTypeOfPair (ed d) (ed (d + 1)) &&
       (triTypeOfPair (ed (d - 1)) (ed d) == TriType.zeroTri ||
        triTypeOfPair (ed d) (ed (d + 1)) == TriType.oneTri)
    then bdryDOk d e4 e5 e0 e1 else true

private lemma checkBdryDBool_true : checkBdryDBool = true := by decide

private def bdryBOk (d : ZMod 6) (e2 e3 e4 e5 : PuzzleLabel) : Bool :=
  let ed : ZMod 6 → PuzzleLabel := ![.zero, .zero, e2, e3, e4, e5]
  e5 == .one && e2 == .zero &&
  w1Dir d (ed d) == w1Dir (d - 1) (ed (d - 1)) && w1Dir (d + 1) (ed (d + 1)) == u 5 &&
  w0Dir d (ed d) == w0Dir (d + 1) (ed (d + 1)) && w0Dir (d - 1) (ed (d - 1)) == u 2

private def checkBdryBBool : Bool :=
  [(3 : ZMod 6), 4].all fun d => [PuzzleLabel.zero, .one].all fun e2 =>
  [PuzzleLabel.zero, .one].all fun e5 => allLabels.all fun e3 => allLabels.all fun e4 =>
  allLabels.all fun o2 => allLabels.all fun o3 => allLabels.all fun o4 =>
    let ed : ZMod 6 → PuzzleLabel := ![.zero, .zero, e2, e3, e4, e5]
    if decide (ValidSector 2 e2 o2 e3) && decide (ValidSector 3 e3 o3 e4) &&
       decide (ValidSector 4 e4 o4 e5) &&
       triTypeOfPair (ed (d - 1)) (ed d) != triTypeOfPair (ed d) (ed (d + 1)) &&
       (triTypeOfPair (ed (d - 1)) (ed d) == TriType.zeroTri ||
        triTypeOfPair (ed d) (ed (d + 1)) == TriType.oneTri)
    then bdryBOk d e2 e3 e4 e5 else true

private lemma checkBdryBBool_true : checkBdryBBool = true := by decide

/-- Local `w1Dir` / `w0Dir` computation on a rhombus whose diagonal has label `.ten`:
both the `h₁` and `h₀` contributions vanish identically. -/
lemma slack_composeFn_ten {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (h₁ h₀ : Vtx → ℤ) {p : Vtx} {k : ZMod 6} (hr : RhombIn n p k)
    (hten : P.edgeDir p k = .ten) :
    slack (composeFn P h₁ h₀) p k = 0 := by
  have hs1 := P.validSector hr.1 hr.2.1 hr.2.2.1
  have hk_sub : (k - 1 : ZMod 6) + 1 = k := sub_add_cancel k 1
  have hpk' : p + u ((k - 1) + 1) ∈ Tri n := by rw [hk_sub]; exact hr.2.1
  have hs2 := P.validSector hr.1 hr.2.2.2 hpk'
  rw [hk_sub] at hs2
  have hcheck : ∀ (k : ZMod 6) (e1 em ob1 ob2 : Fin 3),
      ValidSector k .ten (labelOfFin3 ob1) (labelOfFin3 e1) →
      ValidSector (k - 1) (labelOfFin3 em) (labelOfFin3 ob2) .ten →
      (w1Dir k .ten = w1Dir (k + 1) (labelOfFin3 e1) ∧ w1Dir (k - 1) (labelOfFin3 em) = (0, 0) ∧
       w0Dir k .ten = w0Dir (k - 1) (labelOfFin3 em) ∧ w0Dir (k + 1) (labelOfFin3 e1) = (0, 0)) ∨
      (w1Dir k .ten = w1Dir (k - 1) (labelOfFin3 em) ∧ w1Dir (k + 1) (labelOfFin3 e1) = (0, 0) ∧
       w0Dir k .ten = w0Dir (k + 1) (labelOfFin3 e1) ∧ w0Dir (k - 1) (labelOfFin3 em) = (0, 0)) := by
    decide
  rw [hten] at hs1 hs2
  have hs1' : ValidSector k .ten (labelOfFin3 (fin3OfLabel (P.outerDir p k)))
      (labelOfFin3 (fin3OfLabel (P.edgeDir p (k + 1)))) := by
    simpa [labelOfFin3_fin3OfLabel] using hs1
  have hs2' : ValidSector (k - 1) (labelOfFin3 (fin3OfLabel (P.edgeDir p (k - 1))))
      (labelOfFin3 (fin3OfLabel (P.outerDir p (k - 1)))) .ten := by
    simpa [labelOfFin3_fin3OfLabel] using hs2
  have hres := hcheck k _ _ _ _ hs1' hs2'
  simp only [labelOfFin3_fin3OfLabel] at hres
  rw [slack_composeFn P h₁ h₀ hr, hten]
  rcases hres with ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ <;>
    rw [a1, a2, b1, b2, add_zero_vtx, add_zero_vtx] <;> ring

/-- On any rhombus of `Tri (r + m)` whose two triangles have the same `TriType`,
`slack (composeFn P h₁ h₀) p k ≥ 0`. -/
lemma slack_composeFn_same_triType {r m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (r + m)) (hcJ : J.card = r)
    (P : Puzzle (r + m) I J K) {h₁ h₀ : Vtx → ℤ}
    (hh₁ : IsIntHive r h₁) (hh₀ : IsIntHive m h₀)
    {p : Vtx} {k : ZMod 6} (hr : RhombIn (r + m) p k)
    (hsame : P.triType p (k - 1) = P.triType p k) :
    0 ≤ slack (composeFn P h₁ h₀) p k := by
  by_cases hten : P.edgeDir p k = .ten
  · rw [slack_composeFn_ten P h₁ h₀ hr hten]
  have hs1 := P.validSector hr.1 hr.2.1 hr.2.2.1
  have hk_sub : (k - 1 : ZMod 6) + 1 = k := sub_add_cancel k 1
  have hpk' : p + u ((k - 1) + 1) ∈ Tri (r + m) := by rw [hk_sub]; exact hr.2.1
  have hs2 := P.validSector hr.1 hr.2.2.2 hpk'
  rw [hk_sub] at hs2
  have hp1 : pi1 P p ∈ Tri r := pi1_mem_tri hJ hcJ P hr.1
  have hpk1 : pi1 P (p + u k) ∈ Tri r := pi1_mem_tri hJ hcJ P hr.2.1
  have hp11 : pi1 P (p + u (k + 1)) ∈ Tri r := pi1_mem_tri hJ hcJ P hr.2.2.1
  have hpm1 : pi1 P (p + u (k - 1)) ∈ Tri r := pi1_mem_tri hJ hcJ P hr.2.2.2
  have hp0 : pi0 P p ∈ Tri m := pi0_mem_tri hJ hcJ P hr.1
  have hpk0 : pi0 P (p + u k) ∈ Tri m := pi0_mem_tri hJ hcJ P hr.2.1
  have hp10 : pi0 P (p + u (k + 1)) ∈ Tri m := pi0_mem_tri hJ hcJ P hr.2.2.1
  have hpm0 : pi0 P (p + u (k - 1)) ∈ Tri m := pi0_mem_tri hJ hcJ P hr.2.2.2
  rw [pi1_step_dir P hr.1 hr.2.1] at hpk1
  rw [pi1_step_dir P hr.1 hr.2.2.1] at hp11
  rw [pi1_step_dir P hr.1 hr.2.2.2] at hpm1
  rw [pi0_step_dir P hr.1 hr.2.1] at hpk0
  rw [pi0_step_dir P hr.1 hr.2.2.1] at hp10
  rw [pi0_step_dir P hr.1 hr.2.2.2] at hpm0
  rw [slack_composeFn P h₁ h₀ hr]
  cases ht : P.triType p k
  · -- Both `.zeroTri`: all three edges are `.zero`, reduces to `slack h₀ (pi0 P p) k ≥ 0`.
    have he : P.edgeDir p k = .zero ∧ P.edgeDir p (k + 1) = .zero ∧ P.edgeDir p (k - 1) = .zero := by
      have hR : triTypeOfPair (P.edgeDir p k) (P.edgeDir p (k + 1)) = .zeroTri := ht
      have hL : triTypeOfPair (P.edgeDir p (k - 1)) (P.edgeDir p k) = .zeroTri := by
        have := hsame.trans ht
        simpa [Puzzle.triType, hk_sub] using this
      cases ha : P.edgeDir p k <;> cases hb : P.edgeDir p (k + 1) <;>
        cases hc : P.edgeDir p (k - 1) <;> simp_all [triTypeOfPair]
    rw [he.1] at hpk0 ⊢; rw [he.2.1] at hp10 ⊢; rw [he.2.2] at hpm0 ⊢
    simp only [w1Dir_zero, w0Dir_zero, add_zero_vtx] at hpk0 hp10 hpm0 ⊢
    have hrh : RhombIn m (pi0 P p) k := ⟨hp0, hpk0, hp10, hpm0⟩
    have := hh₀ (pi0 P p) k hrh
    simp only [slack] at this; linarith
  · -- Both `.oneTri`: all three edges are `.one`, reduces to `slack h₁ (pi1 P p) k ≥ 0`.
    have he : P.edgeDir p k = .one ∧ P.edgeDir p (k + 1) = .one ∧ P.edgeDir p (k - 1) = .one := by
      have hR : triTypeOfPair (P.edgeDir p k) (P.edgeDir p (k + 1)) = .oneTri := ht
      have hL : triTypeOfPair (P.edgeDir p (k - 1)) (P.edgeDir p k) = .oneTri := by
        have := hsame.trans ht
        simpa [Puzzle.triType, hk_sub] using this
      cases ha : P.edgeDir p k <;> cases hb : P.edgeDir p (k + 1) <;>
        cases hc : P.edgeDir p (k - 1) <;> simp_all [triTypeOfPair]
    rw [he.1] at hpk1 ⊢; rw [he.2.1] at hp11 ⊢; rw [he.2.2] at hpm1 ⊢
    simp only [w1Dir_one, w0Dir_one, add_zero_vtx] at hpk1 hp11 hpm1 ⊢
    have hrh : RhombIn r (pi1 P p) k := ⟨hp1, hpk1, hp11, hpm1⟩
    have := hh₁ (pi1 P p) k hrh
    simp only [slack] at this; linarith
  · -- Both `.rhombTri` with `P.edgeDir p k ≠ .ten`: reduces to 1D concavity of `h₁` or `h₀`.
    have hR : triTypeOfPair (P.edgeDir p k) (P.edgeDir p (k + 1)) = .rhombTri := ht
    have hL : triTypeOfPair (P.edgeDir p (k - 1)) (P.edgeDir p k) = .rhombTri := by
      have := hsame.trans ht
      simpa [Puzzle.triType, hk_sub] using this
    have hok : sameRhombOk k (P.edgeDir p k) (P.edgeDir p (k + 1)) (P.edgeDir p (k - 1)) = true := by
      have h := checkSameRhombBool_true
      simp only [checkSameRhombBool, List.all_eq_true] at h
      have h' := h k (mem_allDirs k)
        (P.edgeDir p k) (mem_allLabels _) (P.edgeDir p (k + 1)) (mem_allLabels _)
        (P.edgeDir p (k - 1)) (mem_allLabels _) (P.outerDir p k) (mem_allLabels _)
        (P.outerDir p (k - 1)) (mem_allLabels _)
      simpa [hten, hs1, hs2, hR, hL] using h'
    have hneg1 : ∀ (v : Vtx), v + u (k + 5) = v - u (k + 2) := fun v => by
      have : u (k + 5) = -u (k + 2) := by
        rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [sub_eq_add_neg, this]
    have hneg2 : ∀ (v : Vtx), v + u (k + 4) = v - u (k + 1) := fun v => by
      have : u (k + 4) = -u (k + 1) := by
        rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [sub_eq_add_neg, this]
    simp only [sameRhombOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with (((⟨⟨⟨⟨a1, a2⟩, a3⟩, b1⟩, b2⟩ | ⟨⟨⟨⟨a1, a2⟩, a3⟩, b1⟩, b2⟩) |
        ⟨⟨⟨⟨b1, b2⟩, b3⟩, a1⟩, a2⟩) | ⟨⟨⟨⟨b1, b2⟩, b3⟩, a1⟩, a2⟩)
    · rw [a2] at hp11; rw [a3, hneg1] at hpm1; rw [a1, a2, a3, b1, b2, hneg1]
      simp only [add_zero_vtx] at hp11 hpm1 ⊢
      have := intHive_line_step hh₁ hpm1 hp1 hp11; linarith
    · rw [a2, hneg1] at hp11; rw [a3] at hpm1; rw [a1, a2, a3, b1, b2, hneg1]
      simp only [add_zero_vtx] at hp11 hpm1 ⊢
      have := intHive_line_step hh₁ hp11 hp1 hpm1; linarith
    · rw [b2] at hp10; rw [b3, hneg2] at hpm0; rw [a1, a2, b1, b2, b3, hneg2]
      simp only [add_zero_vtx] at hp10 hpm0 ⊢
      have := intHive_line_step hh₀ hpm0 hp0 hp10; linarith
    · rw [b2, hneg2] at hp10; rw [b3] at hpm0; rw [a1, a2, b1, b2, b3, hneg2]
      simp only [add_zero_vtx] at hp10 hpm0 ⊢
      have := intHive_line_step hh₀ hp10 hp0 hpm0; linarith

/-- Boundary check: if `P.IsRegEdge p k` and its endpoint `w = p + u k` lies on `∂ Tri (r + m)`
(i.e. `w ∉ Inner (r + m)`), then `slack (composeFn P h₁ h₀) p k` is a consecutive boundary part
difference `ν_{t-1} - ν_t`, `lam_{t-1} - lam_t`, or `μ_{t-1} - μ_t`, hence nonnegative. -/
lemma slack_composeFn_boundary_reg {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (h₁ : IntHive r μ₁ ν₁ lam₁) (h₀ : IntHive m μ₀ ν₀ lam₀)
    {p : Vtx} {k : ZMod 6} (hreg : P.IsRegEdge p k) (hb : p + u k ∉ TriGrid.Inner (r + m)) :
    0 ≤ slack (composeFn P h₁.1 h₀.1) p k := by
  -- Work at the endpoint `w = p + u k` with reversed direction `d = k + 3`.
  have hrw : RhombIn (r + m) (p + u k) (k + 3) := hreg.1.swap
  rw [← slack_swap (composeFn P h₁.1 h₀.1) p k]
  have hL : P.triType (p + u k) ((k + 3) - 1) = P.triType p k := by
    have : (k + 3 : ZMod 6) - 1 = k + 2 := by ring
    rw [this]; exact P.triType_rev_right hreg.1
  have hR : P.triType (p + u k) (k + 3) = P.triType p (k - 1) := P.triType_rev_left hreg.1
  have hne : P.triType (p + u k) ((k + 3) - 1) ≠ P.triType (p + u k) (k + 3) := by
    rw [hL, hR]; exact hreg.2.1.symm
  have hor : P.triType (p + u k) ((k + 3) - 1) = .zeroTri ∨
      P.triType (p + u k) (k + 3) = .oneTri := by
    rw [hL, hR]; exact hreg.2.2
  generalize hw_eq : p + u k = w at hrw hne hor hb ⊢
  generalize hd_eq : (k + 3 : ZMod 6) = d at hrw hne hor ⊢
  have hw_tri : w ∈ Tri (r + m) := hrw.1
  have hwd : w + u d ∈ Tri (r + m) := hrw.2.1
  have hwd1 : w + u (d + 1) ∈ Tri (r + m) := hrw.2.2.1
  have hwdm : w + u (d - 1) ∈ Tri (r + m) := hrw.2.2.2
  rcases w with ⟨wx, wy⟩
  simp only [Tri, Set.mem_ofPred_eq] at hw_tri
  simp only [TriGrid.Inner, Set.mem_ofPred_eq, not_and_or, not_lt] at hb
  -- Helper: split into the three boundary sides of `Tri (r + m)`:
  -- (1) Left (`wx = 0`), (2) Diagonal (`wx = wy`), (3) Bottom (`wy = r + m`).
  rcases hb with hleft | hdiag | hbot
  · -- Left boundary: `wx = 0`, `0 < wy < r + m`, and `d ∈ {1, 2}`.
    have hwx : wx = 0 := by omega
    subst hwx
    have hd_cases : (d = 1 ∨ d = 2) ∧ 0 < wy ∧ wy < ((r + m : ℕ) : ℤ) := by
      simp only [Tri, Set.mem_ofPred_eq] at hwd hwd1 hwdm
      rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
          u_zero, u_one, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
          u_zero, u_one, u_two, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm
        exact ⟨Or.inl rfl, by omega, by omega⟩
      · simp only [show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) - 1 = 1 by decide,
          u_one, u_two, u_three, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm
        exact ⟨Or.inr rfl, by omega, by omega⟩
      · simp only [show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
          u_two, u_three, u_four, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) - 1 = 3 by decide,
          u_three, u_four, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (5 : ZMod 6) + 1 = 0 by decide, show (5 : ZMod 6) - 1 = 4 by decide,
          u_zero, u_four, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
    set t : ℕ := wy.toNat
    have ht_eq : (t : ℤ) = wy := Int.toNat_of_nonneg (by omega)
    have ht_pos : 0 < t := by omega
    have ht_lt : t < r + m := by omega
    have hsec0 : ValidSector 0 (P.edgeDir (0, wy) 0) (P.outerDir (0, wy) 0) (P.edgeDir (0, wy) 1) := by
      simpa [show (0 : ZMod 6) + 1 = 1 by decide] using P.validSector hrw.1
        (show ((0 : ℤ), wy) + u 0 ∈ Tri (r + m) by simp [Tri, u_zero]; omega)
        (show ((0 : ℤ), wy) + u 1 ∈ Tri (r + m) by simp [Tri, u_one]; omega)
    have hsec1 : ValidSector 1 (P.edgeDir (0, wy) 1) (P.outerDir (0, wy) 1) (P.edgeDir (0, wy) 2) := by
      simpa [show (1 : ZMod 6) + 1 = 2 by decide] using P.validSector hrw.1
        (show ((0 : ℤ), wy) + u 1 ∈ Tri (r + m) by simp [Tri, u_one]; omega)
        (show ((0 : ℤ), wy) + u 2 ∈ Tri (r + m) by simp [Tri, u_two]; omega)
    have hsec2 : ValidSector 2 (P.edgeDir (0, wy) 2) (P.outerDir (0, wy) 2) (P.edgeDir (0, wy) 3) := by
      simpa [show (2 : ZMod 6) + 1 = 3 by decide] using P.validSector hrw.1
        (show ((0 : ℤ), wy) + u 2 ∈ Tri (r + m) by simp [Tri, u_two]; omega)
        (show ((0 : ℤ), wy) + u 3 ∈ Tri (r + m) by simp [Tri, u_three]; omega)
    have he0 : P.edgeDir (0, wy) 0 = if t ∈ J then .one else .zero := by
      rw [show (0 : ZMod 6) = dirZMod 0 from rfl, Puzzle.edgeDir_dirZMod, ← ht_eq]
      exact P.left_bdry t ht_lt
    have he3 : P.edgeDir (0, wy) 3 = if t - 1 ∈ J then .one else .zero := by
      have hsub : ((0 : ℤ), wy) + u 3 = ((0 : ℤ), ((t - 1 : ℕ) : ℤ)) := by
        ext <;> (simp [u_three]; try omega)
      change P.edge (((0 : ℤ), wy) + u 3) 0 = _
      rw [hsub]
      exact P.left_bdry (t - 1) (by omega)
    have hne' : triTypeOfPair (P.edgeDir (0, wy) (d - 1)) (P.edgeDir (0, wy) d) ≠
        triTypeOfPair (P.edgeDir (0, wy) d) (P.edgeDir (0, wy) (d + 1)) := by
      simpa [Puzzle.triType, sub_add_cancel] using hne
    have hor' : triTypeOfPair (P.edgeDir (0, wy) (d - 1)) (P.edgeDir (0, wy) d) = .zeroTri ∨
        triTypeOfPair (P.edgeDir (0, wy) d) (P.edgeDir (0, wy) (d + 1)) = .oneTri := by
      simpa [Puzzle.triType, sub_add_cancel] using hor
    have he0_mem : P.edgeDir (0, wy) 0 ∈ [PuzzleLabel.zero, .one] := by rw [he0]; split_ifs <;> decide
    have he3_mem : P.edgeDir (0, wy) 3 ∈ [PuzzleLabel.zero, .one] := by rw [he3]; split_ifs <;> decide
    have hed_eq : ∀ z : ZMod 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 →
        (![P.edgeDir (0, wy) 0, P.edgeDir (0, wy) 1, P.edgeDir (0, wy) 2, P.edgeDir (0, wy) 3,
          PuzzleLabel.zero, PuzzleLabel.zero] : ZMod 6 → PuzzleLabel) z = P.edgeDir (0, wy) z := by
      intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> rfl
    have hdd : (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) ∧ (d + 1 = 0 ∨ d + 1 = 1 ∨ d + 1 = 2 ∨ d + 1 = 3) ∧
        (d - 1 = 0 ∨ d - 1 = 1 ∨ d - 1 = 2 ∨ d - 1 = 3) := by
      rcases hd_cases.1 with rfl | rfl <;> decide
    have hok : bdryLOk d (P.edgeDir (0, wy) 0) (P.edgeDir (0, wy) 1)
        (P.edgeDir (0, wy) 2) (P.edgeDir (0, wy) 3) = true := by
      have h := checkBdryLBool_true
      simp only [checkBdryLBool, List.all_eq_true] at h
      have hd_mem : d ∈ [(1 : ZMod 6), 2] := by rcases hd_cases.1 with rfl | rfl <;> decide
      have h' := h d hd_mem (P.edgeDir (0, wy) 0) he0_mem (P.edgeDir (0, wy) 3) he3_mem
        (P.edgeDir (0, wy) 1) (mem_allLabels _) (P.edgeDir (0, wy) 2) (mem_allLabels _)
        (P.outerDir (0, wy) 0) (mem_allLabels _) (P.outerDir (0, wy) 1) (mem_allLabels _)
        (P.outerDir (0, wy) 2) (mem_allLabels _)
      simpa [hed_eq _ hdd.1, hed_eq _ hdd.2.1, hed_eq _ hdd.2.2, hsec0, hsec1, hsec2, hne', hor'] using h'
    simp only [bdryLOk, Bool.and_eq_true, beq_iff_eq,
      hed_eq _ hdd.1, hed_eq _ hdd.2.1, hed_eq _ hdd.2.2] at hok
    rcases hok with ⟨⟨⟨⟨⟨h3, h0'⟩, a1⟩, a2⟩, b1⟩, b2⟩
    have hkey : P.edgeDir (0, wy) 3 = .one ∧ P.edgeDir (0, wy) 0 = .zero ∧
        slack (composeFn P h₁.1 h₀.1) (0, wy) d =
          (h₁.1 (pi1 P (0, wy)) - h₁.1 (pi1 P (0, wy) + u 3)) -
          (h₀.1 (pi0 P (0, wy) + u 0) - h₀.1 (pi0 P (0, wy))) := by
      refine ⟨h3, h0', ?_⟩
      rw [slack_composeFn P h₁.1 h₀.1 hrw, a1, a2, b1, b2]; ring
    have ht1_in : t - 1 ∈ J := by rw [he3] at hkey; by_contra hc; simp [hc] at hkey
    have ht_out : t ∉ J := by rw [he0] at hkey; by_contra hc; simp [hc] at hkey
    have hpi1_w : pi1 P (0, wy) = (0, ((J.filter (· < t)).card : ℤ)) := by
      rw [← ht_eq]; exact pi1_left_bdry P ht_lt.le
    have hpi0_w : pi0 P (0, wy) = (0, (((range (r + m) \ J).filter (· < t)).card : ℤ)) := by
      simp only [pi0, hrw.1, ite_true, hpi1_w, Prod.mk_sub_mk, sub_zero]
      have hcard := card_filter_add_sdiff hJ ht_lt.le
      ext <;> (simp; try omega)
    have hfilt1 : (J.filter (· < t)).card = (J.filter (· < t - 1)).card + 1 := by
      have : t = (t - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [card_filter_lt_succ]; simp [ht1_in]
    have hfilt0 : ((range (r + m) \ J).filter (· < t + 1)).card =
        ((range (r + m) \ J).filter (· < t)).card + 1 := by
      rw [card_filter_lt_succ]; simp [mem_sdiff.mpr ⟨mem_range.mpr ht_lt, ht_out⟩]
    obtain ⟨hlt1, hemb1⟩ := orderEmbOfFin_card_filter_lt hcJ ht1_in
    obtain ⟨hlt0, hemb0⟩ := orderEmbOfFin_card_filter_lt hcJ₀
      (mem_sdiff.mpr ⟨mem_range.mpr ht_lt, ht_out⟩)
    have h1_diff : h₁.1 (pi1 P (0, wy)) - h₁.1 (pi1 P (0, wy) + u 3) = (ν.rowLen (t - 1) : ℤ) := by
      rw [hpi1_w, hfilt1]
      have hsub : ((0 : ℤ), (((J.filter (· < t - 1)).card + 1 : ℕ) : ℤ)) + u 3 =
          ((0 : ℤ), ((J.filter (· < t - 1)).card : ℤ)) := by
        ext <;> (simp [u_three]; try omega)
      rw [hsub, h₁.2.2.left _ (by omega), h₁.2.2.left _ hlt1.le, sum_range_succ,
        add_sub_cancel_left, hν₁ ⟨_, hlt1⟩, hemb1]
    have h0_diff : h₀.1 (pi0 P (0, wy) + u 0) - h₀.1 (pi0 P (0, wy)) = (ν.rowLen t : ℤ) := by
      rw [hpi0_w]
      have hadd : ((0 : ℤ), (((range (r + m) \ J).filter (· < t)).card : ℤ)) + u 0 =
          ((0 : ℤ), ((((range (r + m) \ J).filter (· < t)).card + 1 : ℕ) : ℤ)) := by
        ext <;> simp [u_zero]
      rw [hadd, h₀.2.2.left _ (by omega), h₀.2.2.left _ hlt0.le, sum_range_succ,
        add_sub_cancel_left, hν₀ ⟨_, hlt0⟩, hemb0]
    rw [hkey.2.2, h1_diff, h0_diff]
    have hanti : ν.rowLen t ≤ ν.rowLen (t - 1) := ν.rowLen_anti (t - 1) t (by omega)
    omega
  · -- Diagonal boundary: `wx = wy`, `0 < wx < r + m`, and `d ∈ {5, 0}`.
    have hxy : wx = wy := by omega
    subst hxy
    have hd_cases : (d = 5 ∨ d = 0) ∧ 0 < wx ∧ wx < ((r + m : ℕ) : ℤ) := by
      simp only [Tri, Set.mem_ofPred_eq] at hwd hwd1 hwdm
      rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
          u_zero, u_one, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm
        exact ⟨Or.inr rfl, by omega, by omega⟩
      · simp only [show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
          u_zero, u_one, u_two, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) - 1 = 1 by decide,
          u_one, u_two, u_three, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
          u_two, u_three, u_four, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) - 1 = 3 by decide,
          u_three, u_four, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (5 : ZMod 6) + 1 = 0 by decide, show (5 : ZMod 6) - 1 = 4 by decide,
          u_zero, u_four, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm
        exact ⟨Or.inl rfl, by omega, by omega⟩
    set t : ℕ := wx.toNat
    have ht_eq : (t : ℤ) = wx := Int.toNat_of_nonneg (by omega)
    have ht_pos : 0 < t := by omega
    have ht_lt : t < r + m := by omega
    have hsec4 : ValidSector 4 (P.edgeDir (wx, wx) 4) (P.outerDir (wx, wx) 4) (P.edgeDir (wx, wx) 5) := by
      simpa [show (4 : ZMod 6) + 1 = 5 by decide] using P.validSector hrw.1
        (show (wx, wx) + u 4 ∈ Tri (r + m) by simp [Tri, u_four]; omega)
        (show (wx, wx) + u 5 ∈ Tri (r + m) by simp [Tri, u_five]; omega)
    have hsec5 : ValidSector 5 (P.edgeDir (wx, wx) 5) (P.outerDir (wx, wx) 5) (P.edgeDir (wx, wx) 0) := by
      simpa [show (5 : ZMod 6) + 1 = 0 by decide] using P.validSector hrw.1
        (show (wx, wx) + u 5 ∈ Tri (r + m) by simp [Tri, u_five]; omega)
        (show (wx, wx) + u 0 ∈ Tri (r + m) by simp [Tri, u_zero]; omega)
    have hsec0 : ValidSector 0 (P.edgeDir (wx, wx) 0) (P.outerDir (wx, wx) 0) (P.edgeDir (wx, wx) 1) := by
      simpa [show (0 : ZMod 6) + 1 = 1 by decide] using P.validSector hrw.1
        (show (wx, wx) + u 0 ∈ Tri (r + m) by simp [Tri, u_zero]; omega)
        (show (wx, wx) + u 1 ∈ Tri (r + m) by simp [Tri, u_one]; omega)
    have he1 : P.edgeDir (wx, wx) 1 = if t ∈ K then .one else .zero := by
      rw [show (1 : ZMod 6) = dirZMod 1 from rfl, Puzzle.edgeDir_dirZMod, ← ht_eq]
      exact P.diag_bdry t ht_lt
    have he4 : P.edgeDir (wx, wx) 4 = if t - 1 ∈ K then .one else .zero := by
      have hsub : (wx, wx) + u 4 = (((t - 1 : ℕ) : ℤ), ((t - 1 : ℕ) : ℤ)) := by
        ext <;> (simp [u_four]; omega)
      change P.edge ((wx, wx) + u 4) 1 = _
      rw [hsub]
      exact P.diag_bdry (t - 1) (by omega)
    have hne' : triTypeOfPair (P.edgeDir (wx, wx) (d - 1)) (P.edgeDir (wx, wx) d) ≠
        triTypeOfPair (P.edgeDir (wx, wx) d) (P.edgeDir (wx, wx) (d + 1)) := by
      simpa [Puzzle.triType, sub_add_cancel] using hne
    have hor' : triTypeOfPair (P.edgeDir (wx, wx) (d - 1)) (P.edgeDir (wx, wx) d) = .zeroTri ∨
        triTypeOfPair (P.edgeDir (wx, wx) d) (P.edgeDir (wx, wx) (d + 1)) = .oneTri := by
      simpa [Puzzle.triType, sub_add_cancel] using hor
    have he1_mem : P.edgeDir (wx, wx) 1 ∈ [PuzzleLabel.zero, .one] := by rw [he1]; split_ifs <;> decide
    have he4_mem : P.edgeDir (wx, wx) 4 ∈ [PuzzleLabel.zero, .one] := by rw [he4]; split_ifs <;> decide
    have hed_eq : ∀ z : ZMod 6, z = 4 ∨ z = 5 ∨ z = 0 ∨ z = 1 →
        (![P.edgeDir (wx, wx) 0, P.edgeDir (wx, wx) 1, PuzzleLabel.zero, PuzzleLabel.zero,
          P.edgeDir (wx, wx) 4, P.edgeDir (wx, wx) 5] : ZMod 6 → PuzzleLabel) z =
        P.edgeDir (wx, wx) z := by
      intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> rfl
    have hdd : (d = 4 ∨ d = 5 ∨ d = 0 ∨ d = 1) ∧ (d + 1 = 4 ∨ d + 1 = 5 ∨ d + 1 = 0 ∨ d + 1 = 1) ∧
        (d - 1 = 4 ∨ d - 1 = 5 ∨ d - 1 = 0 ∨ d - 1 = 1) := by
      rcases hd_cases.1 with rfl | rfl <;> decide
    have hok : bdryDOk d (P.edgeDir (wx, wx) 4) (P.edgeDir (wx, wx) 5)
        (P.edgeDir (wx, wx) 0) (P.edgeDir (wx, wx) 1) = true := by
      have h := checkBdryDBool_true
      simp only [checkBdryDBool, List.all_eq_true] at h
      have hd_mem : d ∈ [(5 : ZMod 6), 0] := by rcases hd_cases.1 with rfl | rfl <;> decide
      have h' := h d hd_mem (P.edgeDir (wx, wx) 4) he4_mem (P.edgeDir (wx, wx) 1) he1_mem
        (P.edgeDir (wx, wx) 5) (mem_allLabels _) (P.edgeDir (wx, wx) 0) (mem_allLabels _)
        (P.outerDir (wx, wx) 4) (mem_allLabels _) (P.outerDir (wx, wx) 5) (mem_allLabels _)
        (P.outerDir (wx, wx) 0) (mem_allLabels _)
      simpa [hed_eq _ hdd.1, hed_eq _ hdd.2.1, hed_eq _ hdd.2.2, hsec4, hsec5, hsec0, hne', hor'] using h'
    simp only [bdryDOk, Bool.and_eq_true, beq_iff_eq,
      hed_eq _ hdd.1, hed_eq _ hdd.2.1, hed_eq _ hdd.2.2] at hok
    rcases hok with ⟨⟨⟨⟨⟨h4, h1'⟩, a1⟩, a2⟩, b1⟩, b2⟩
    have hkey : P.edgeDir (wx, wx) 4 = .zero ∧ P.edgeDir (wx, wx) 1 = .one ∧
        slack (composeFn P h₁.1 h₀.1) (wx, wx) d =
          (h₀.1 (pi0 P (wx, wx)) - h₀.1 (pi0 P (wx, wx) + u 4)) -
          (h₁.1 (pi1 P (wx, wx) + u 1) - h₁.1 (pi1 P (wx, wx))) := by
      refine ⟨h4, h1', ?_⟩
      rw [slack_composeFn P h₁.1 h₀.1 hrw, a1, a2, b1, b2]; ring
    have ht1_out : t - 1 ∉ K := by rw [he4] at hkey; by_contra hc; simp [hc] at hkey
    have ht_in : t ∈ K := by rw [he1] at hkey; by_contra hc; simp [hc] at hkey
    have hpi1_w : pi1 P (wx, wx) =
        (((K.filter (· < t)).card : ℤ), ((K.filter (· < t)).card : ℤ)) := by
      rw [← ht_eq]; exact pi1_diag_bdry P ht_lt.le
    have hpi0_w : pi0 P (wx, wx) =
        ((((range (r + m) \ K).filter (· < t)).card : ℤ),
         (((range (r + m) \ K).filter (· < t)).card : ℤ)) := by
      simp only [pi0, hrw.1, ite_true, hpi1_w, Prod.mk_sub_mk]
      have hcard := card_filter_add_sdiff hK ht_lt.le
      ext <;> (simp; omega)
    have hfilt0 : ((range (r + m) \ K).filter (· < t)).card =
        ((range (r + m) \ K).filter (· < t - 1)).card + 1 := by
      have : t = (t - 1) + 1 := by omega
      have hmem : t - 1 ∈ range (r + m) \ K := mem_sdiff.mpr ⟨mem_range.mpr (by omega), ht1_out⟩
      conv_lhs => rw [this]
      rw [card_filter_lt_succ]; simp [hmem]
    obtain ⟨hlt0, hemb0⟩ := orderEmbOfFin_card_filter_lt hcK₀
      (mem_sdiff.mpr ⟨mem_range.mpr (by omega), ht1_out⟩)
    obtain ⟨hlt1, hemb1⟩ := orderEmbOfFin_card_filter_lt hcK ht_in
    have h0_diff : h₀.1 (pi0 P (wx, wx)) - h₀.1 (pi0 P (wx, wx) + u 4) = (lam.rowLen (t - 1) : ℤ) := by
      rw [hpi0_w, hfilt0]
      have hpt : (((((range (r + m) \ K).filter (· < t - 1)).card + 1 : ℕ) : ℤ),
                  ((((range (r + m) \ K).filter (· < t - 1)).card + 1 : ℕ) : ℤ)) + u 4 =
          ((((range (r + m) \ K).filter (· < t - 1)).card : ℤ),
           (((range (r + m) \ K).filter (· < t - 1)).card : ℤ)) := by
        ext <;> simp [u_four]
      rw [hpt, h₀.2.2.diag _ (by omega), h₀.2.2.diag _ hlt0.le, sum_range_succ,
        add_sub_cancel_left, hlam₀ ⟨_, hlt0⟩, hemb0]
    have h1_diff : h₁.1 (pi1 P (wx, wx) + u 1) - h₁.1 (pi1 P (wx, wx)) = (lam.rowLen t : ℤ) := by
      rw [hpi1_w]
      have hpt : (((K.filter (· < t)).card : ℤ), ((K.filter (· < t)).card : ℤ)) + u 1 =
          ((((K.filter (· < t)).card + 1 : ℕ) : ℤ), (((K.filter (· < t)).card + 1 : ℕ) : ℤ)) := by
        ext <;> simp [u_one]
      rw [hpt, h₁.2.2.diag _ (by omega), h₁.2.2.diag _ hlt1.le, sum_range_succ,
        add_sub_cancel_left, hlam₁ ⟨_, hlt1⟩, hemb1]
    rw [hkey.2.2, h0_diff, h1_diff]
    have hanti : lam.rowLen t ≤ lam.rowLen (t - 1) := lam.rowLen_anti (t - 1) t (by omega)
    omega
  · -- Bottom boundary: `wy = r + m`, `0 < wx < r + m`, and `d ∈ {3, 4}`.
    have hwy : wy = ((r + m : ℕ) : ℤ) := by omega
    subst hwy
    have hd_cases : (d = 3 ∨ d = 4) ∧ 0 < wx ∧ wx < ((r + m : ℕ) : ℤ) := by
      simp only [Tri, Set.mem_ofPred_eq] at hwd hwd1 hwdm
      rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) - 1 = 5 by decide,
          u_zero, u_one, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) - 1 = 0 by decide,
          u_zero, u_one, u_two, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) - 1 = 1 by decide,
          u_one, u_two, u_three, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
      · simp only [show (3 : ZMod 6) + 1 = 4 by decide, show (3 : ZMod 6) - 1 = 2 by decide,
          u_two, u_three, u_four, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm
        exact ⟨Or.inl rfl, by omega, by omega⟩
      · simp only [show (4 : ZMod 6) + 1 = 5 by decide, show (4 : ZMod 6) - 1 = 3 by decide,
          u_three, u_four, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm
        exact ⟨Or.inr rfl, by omega, by omega⟩
      · simp only [show (5 : ZMod 6) + 1 = 0 by decide, show (5 : ZMod 6) - 1 = 4 by decide,
          u_zero, u_four, u_five, Prod.fst_add, Prod.snd_add] at hwd hwd1 hwdm; omega
    set t : ℕ := wx.toNat
    have ht_eq : (t : ℤ) = wx := Int.toNat_of_nonneg (by omega)
    have ht_pos : 0 < t := by omega
    have ht_lt : t < r + m := by omega
    have hsec2 : ValidSector 2 (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2)
        (P.outerDir (wx, ((r + m : ℕ) : ℤ)) 2) (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 3) := by
      simpa [show (2 : ZMod 6) + 1 = 3 by decide] using P.validSector hrw.1
        (show (wx, ((r + m : ℕ) : ℤ)) + u 2 ∈ Tri (r + m) by simp [Tri, u_two]; omega)
        (show (wx, ((r + m : ℕ) : ℤ)) + u 3 ∈ Tri (r + m) by simp [Tri, u_three]; omega)
    have hsec3 : ValidSector 3 (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 3)
        (P.outerDir (wx, ((r + m : ℕ) : ℤ)) 3) (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 4) := by
      simpa [show (3 : ZMod 6) + 1 = 4 by decide] using P.validSector hrw.1
        (show (wx, ((r + m : ℕ) : ℤ)) + u 3 ∈ Tri (r + m) by simp [Tri, u_three]; omega)
        (show (wx, ((r + m : ℕ) : ℤ)) + u 4 ∈ Tri (r + m) by simp [Tri, u_four]; omega)
    have hsec4 : ValidSector 4 (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 4)
        (P.outerDir (wx, ((r + m : ℕ) : ℤ)) 4) (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5) := by
      simpa [show (4 : ZMod 6) + 1 = 5 by decide] using P.validSector hrw.1
        (show (wx, ((r + m : ℕ) : ℤ)) + u 4 ∈ Tri (r + m) by simp [Tri, u_four]; omega)
        (show (wx, ((r + m : ℕ) : ℤ)) + u 5 ∈ Tri (r + m) by simp [Tri, u_five]; omega)
    have he2 : P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2 = if t ∈ I then .one else .zero := by
      rw [show (2 : ZMod 6) = dirZMod 2 from rfl, Puzzle.edgeDir_dirZMod, ← ht_eq]
      exact P.bottom_bdry t ht_lt
    have he5 : P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5 = if t - 1 ∈ I then .one else .zero := by
      have hsub : (wx, ((r + m : ℕ) : ℤ)) + u 5 = (((t - 1 : ℕ) : ℤ), ((r + m : ℕ) : ℤ)) := by
        ext <;> (simp [u_five]; try omega)
      change P.edge ((wx, ((r + m : ℕ) : ℤ)) + u 5) 2 = _
      rw [hsub]
      exact P.bottom_bdry (t - 1) (by omega)
    have hne' : triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d - 1))
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d) ≠
        triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d)
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d + 1)) := by
      simpa [Puzzle.triType, sub_add_cancel] using hne
    have hor' : triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d - 1))
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d) = .zeroTri ∨
        triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d)
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d + 1)) = .oneTri := by
      simpa [Puzzle.triType, sub_add_cancel] using hor
    have he2_mem : P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2 ∈ [PuzzleLabel.zero, .one] := by
      rw [he2]; split_ifs <;> decide
    have he5_mem : P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5 ∈ [PuzzleLabel.zero, .one] := by
      rw [he5]; split_ifs <;> decide
    have hed_eq : ∀ z : ZMod 6, z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 →
        (![PuzzleLabel.zero, PuzzleLabel.zero, P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2,
          P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 3, P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 4,
          P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5] : ZMod 6 → PuzzleLabel) z =
        P.edgeDir (wx, ((r + m : ℕ) : ℤ)) z := by
      intro z hz; rcases hz with rfl | rfl | rfl | rfl <;> rfl
    have hdd : (d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5) ∧ (d + 1 = 2 ∨ d + 1 = 3 ∨ d + 1 = 4 ∨ d + 1 = 5) ∧
        (d - 1 = 2 ∨ d - 1 = 3 ∨ d - 1 = 4 ∨ d - 1 = 5) := by
      rcases hd_cases.1 with rfl | rfl <;> decide
    have hok : bdryBOk d (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2) (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 3)
        (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 4) (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5) = true := by
      have h := checkBdryBBool_true
      simp only [checkBdryBBool, List.all_eq_true] at h
      have hd_mem : d ∈ [(3 : ZMod 6), 4] := by rcases hd_cases.1 with rfl | rfl <;> decide
      have h' := h d hd_mem (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2) he2_mem
        (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5) he5_mem
        (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 3) (mem_allLabels _)
        (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 4) (mem_allLabels _)
        (P.outerDir (wx, ((r + m : ℕ) : ℤ)) 2) (mem_allLabels _)
        (P.outerDir (wx, ((r + m : ℕ) : ℤ)) 3) (mem_allLabels _)
        (P.outerDir (wx, ((r + m : ℕ) : ℤ)) 4) (mem_allLabels _)
      rw [hed_eq _ hdd.1, hed_eq _ hdd.2.1, hed_eq _ hdd.2.2] at h'
      have hne_b : (triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d - 1))
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d) !=
        triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d)
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d + 1))) = true := bne_iff_ne.mpr hne'
      have hor_b : (triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d - 1))
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d) == TriType.zeroTri ||
        triTypeOfPair (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) d)
          (P.edgeDir (wx, ((r + m : ℕ) : ℤ)) (d + 1)) == TriType.oneTri) = true := by
        rcases hor' with h0 | h1
        · simp only [h0, beq_self_eq_true, Bool.true_or]
        · simp only [h1, beq_self_eq_true, Bool.or_true]
      simp only [hsec2, hsec3, hsec4, hne_b, hor_b, decide_true, Bool.true_and, ite_true] at h'
      exact h'
    simp only [bdryBOk, Bool.and_eq_true, beq_iff_eq,
      hed_eq _ hdd.1, hed_eq _ hdd.2.1, hed_eq _ hdd.2.2] at hok
    rcases hok with ⟨⟨⟨⟨⟨h5, h2'⟩, a1⟩, a2⟩, b1⟩, b2⟩
    have hkey : P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 5 = .one ∧ P.edgeDir (wx, ((r + m : ℕ) : ℤ)) 2 = .zero ∧
        slack (composeFn P h₁.1 h₀.1) (wx, ((r + m : ℕ) : ℤ)) d =
          (h₁.1 (pi1 P (wx, ((r + m : ℕ) : ℤ))) - h₁.1 (pi1 P (wx, ((r + m : ℕ) : ℤ)) + u 5)) -
          (h₀.1 (pi0 P (wx, ((r + m : ℕ) : ℤ)) + u 2) - h₀.1 (pi0 P (wx, ((r + m : ℕ) : ℤ)))) := by
      refine ⟨h5, h2', ?_⟩
      rw [slack_composeFn P h₁.1 h₀.1 hrw, a1, a2, b1, b2]; ring
    have ht1_in : t - 1 ∈ I := by rw [he5] at hkey; by_contra hc; simp [hc] at hkey
    have ht_out : t ∉ I := by rw [he2] at hkey; by_contra hc; simp [hc] at hkey
    have hpi1_w : pi1 P (wx, ((r + m : ℕ) : ℤ)) = (((I.filter (· < t)).card : ℤ), (r : ℤ)) := by
      rw [← ht_eq]; exact pi1_bottom_bdry hJ hcJ P ht_lt.le
    have hpi0_w : pi0 P (wx, ((r + m : ℕ) : ℤ)) =
        ((((range (r + m) \ I).filter (· < t)).card : ℤ), (m : ℤ)) := by
      simp only [pi0, hrw.1, ite_true, hpi1_w, Prod.mk_sub_mk]
      have hcard := card_filter_add_sdiff hI ht_lt.le
      ext <;> (simp; try omega)
    have hfilt1 : (I.filter (· < t)).card = (I.filter (· < t - 1)).card + 1 := by
      have : t = (t - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [card_filter_lt_succ]; simp [ht1_in]
    obtain ⟨hlt1, hemb1⟩ := orderEmbOfFin_card_filter_lt hcI ht1_in
    obtain ⟨hlt0, hemb0⟩ := orderEmbOfFin_card_filter_lt hcI₀
      (mem_sdiff.mpr ⟨mem_range.mpr ht_lt, ht_out⟩)
    have h1_diff : h₁.1 (pi1 P (wx, ((r + m : ℕ) : ℤ))) -
        h₁.1 (pi1 P (wx, ((r + m : ℕ) : ℤ)) + u 5) = (μ.rowLen (t - 1) : ℤ) := by
      rw [hpi1_w, hfilt1]
      have hpt : ((((I.filter (· < t - 1)).card + 1 : ℕ) : ℤ), (r : ℤ)) + u 5 =
          (((I.filter (· < t - 1)).card : ℤ), (r : ℤ)) := by
        ext <;> (simp [u_five]; try omega)
      rw [hpt, h₁.2.2.bottom _ (by omega), h₁.2.2.bottom _ hlt1.le, sum_range_succ]
      rw [hμ₁ ⟨_, hlt1⟩, hemb1]; ring
    have h0_diff : h₀.1 (pi0 P (wx, ((r + m : ℕ) : ℤ)) + u 2) -
        h₀.1 (pi0 P (wx, ((r + m : ℕ) : ℤ))) = (μ.rowLen t : ℤ) := by
      rw [hpi0_w]
      have hpt : ((((range (r + m) \ I).filter (· < t)).card : ℤ), (m : ℤ)) + u 2 =
          (((((range (r + m) \ I).filter (· < t)).card + 1 : ℕ) : ℤ), (m : ℤ)) := by
        ext <;> simp [u_two]
      rw [hpt, h₀.2.2.bottom _ (by omega), h₀.2.2.bottom _ hlt0.le, sum_range_succ]
      rw [hμ₀ ⟨_, hlt0⟩, hemb0]; ring
    rw [hkey.2.2, h1_diff, h0_diff]
    have hanti : μ.rowLen t ≤ μ.rowLen (t - 1) := μ.rowLen_anti (t - 1) t (by omega)
    omega

/-- The coefficient of the vertex `v` in the slack of the composed height function in direction `d`
at a star `e`. The coefficient is read in `h₁` when `which` is true and in `h₀` when it is false. -/
private def starSlackCoeff (e : ZMod 6 → PuzzleLabel) (d : ZMod 6) (which : Bool) (v : Vtx) : ℤ :=
  let step : ZMod 6 → Vtx := fun z => if which then w1Dir z (e z) else w0Dir z (e z)
  (if (0, 0) = v then 1 else 0) +
  (if step d = v then 1 else 0) -
  (if step (d + 1) = v then 1 else 0) -
  (if step (d - 1) = v then 1 else 0)

/-- The coefficient of the vertex `v` in the slack at the rhombus based at `(0, 0)` with
direction `c`. -/
private def rhombCoeff (c : ZMod 6) (v : Vtx) : ℤ :=
  (if (0, 0) = v then 1 else 0) +
  (if u c = v then 1 else 0) -
  (if u (c + 1) = v then 1 else 0) -
  (if u (c - 1) = v then 1 else 0)

/-- A vertex and its six neighbours, relative to the vertex. -/
private def starBox : List Vtx :=
  [(0, 0), u 0, u 1, u 2, u 3, u 4, u 5]

/-- Local slack identity at an interior vertex. Write `s_in` for the slack of an incoming regular
edge with direction `k` and `s_out(k')` for the slack of an outgoing one. One of three cases holds:
(1) for a gentle outgoing direction `k'`, `s_in - s_out(k')` is the slack of `h₀` at a rhombus
    whose vertices are the images of the star under `w0Dir`;
(2) for a gentle outgoing direction `k'`, `s_in - s_out(k')` is the slack of `h₁` at a rhombus
    whose vertices are the images of the star under `w1Dir`;
(3) for two gentle outgoing directions `k₁, k₂`, `s_in = s_out(k₁) + s_out(k₂)`. -/
private def validStar_slack_prop (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : Prop :=
  (∃ k' : ZMod 6, IsGentleTurn k k' ∧ LocalOut e k' ∧
    ∃ which : Bool, ∃ c : ZMod 6,
      (∀ z : ZMod 6, z = c ∨ z = c + 1 ∨ z = c - 1 →
        ∃ j : ZMod 6, (if which then w1Dir j (e j) else w0Dir j (e j)) = u z) ∧
      ∀ b : Bool, ∀ v ∈ starBox,
        starSlackCoeff e (k + 3) b v - starSlackCoeff e k' b v =
          if b = which then rhombCoeff c v else 0) ∨
  (∃ k₁ k₂ : ZMod 6, k₁ ≠ k₂ ∧ IsGentleTurn k k₁ ∧ IsGentleTurn k k₂ ∧
    LocalOut e k₁ ∧ LocalOut e k₂ ∧
    ∀ b : Bool, ∀ v ∈ starBox,
      starSlackCoeff e (k + 3) b v =
        starSlackCoeff e k₁ b v + starSlackCoeff e k₂ b v)

private instance (e : ZMod 6 → PuzzleLabel) (k : ZMod 6) : Decidable (validStar_slack_prop e k) := by
  unfold validStar_slack_prop; infer_instance

/-- The local slack identity holds at each of the 29 valid stars and each incoming direction. -/
private lemma validStar_slack_dec :
    ∀ (idx : Fin 29) (k : ZMod 6),
      LocalIn (validStar idx) (k + 3) → validStar_slack_prop (validStar idx) k := by
  decide

private lemma list_sum_single (L : List Vtx) (hnodup : L.Nodup) (f : Vtx → ℤ) {a : Vtx}
    (ha : a ∈ L) :
    (L.map (fun v => (if a = v then (1 : ℤ) else 0) * f v)).sum = f a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, List.nodup_cons] at ha hnodup ⊢
    rcases ha with rfl | hmem
    · have hzero : (xs.map (fun v => (if a = v then (1 : ℤ) else 0) * f v)).sum = 0 := by
        have hpt : ∀ v ∈ xs, (if a = v then (1 : ℤ) else 0) * f v = 0 := fun v hv => by
          have hne : a ≠ v := fun h => hnodup.1 (h ▸ hv)
          simp [hne]
        clear ih hnodup
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons]
          rw [hpt y List.mem_cons_self, zero_add]
          exact ihy (fun v hv => hpt v (List.mem_cons_of_mem y hv))
      simp only [ite_true, one_mul, hzero, add_zero]
    · have hne : a ≠ x := fun h => hnodup.1 (h ▸ hmem)
      simp only [hne, ite_false, zero_mul, zero_add, ih hnodup.2 hmem]

/-- Rewrite `slack (composeFn P h₁ h₀) w d` as a sum over `starBox` weighted by `starSlackCoeff`. -/
private lemma slack_composeFn_eq_sum_starBox {n : ℕ} {I J K : Finset ℕ} (P : Puzzle n I J K)
    (h₁ h₀ : Vtx → ℤ) {w : Vtx} (hw : w ∈ TriGrid.Inner n) (d : ZMod 6) :
    slack (composeFn P h₁ h₀) w d =
      (starBox.map (fun v => starSlackCoeff (P.edgeDir w) d true v * h₁ (pi1 P w + v))).sum +
      (starBox.map (fun v => starSlackCoeff (P.edgeDir w) d false v * h₀ (pi0 P w + v))).sum := by
  have hhr : RhombIn n w d := rhombIn_of_inner hw d
  rw [slack_composeFn P h₁ h₀ hhr]
  have hnodup : starBox.Nodup := by decide
  have hw1_mem : ∀ z : ZMod 6, w1Dir z (P.edgeDir w z) ∈ starBox := by
    intro z; cases P.edgeDir w z <;> rcases direction_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw0_mem : ∀ z : ZMod 6, w0Dir z (P.edgeDir w z) ∈ starBox := by
    intro z; cases P.edgeDir w z <;> rcases direction_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hzero_mem : ((0 : ℤ), (0 : ℤ)) ∈ starBox := by decide
  have hlin : ∀ (F : Vtx → ℤ) (a b c d_ : Vtx),
      a ∈ starBox → b ∈ starBox → c ∈ starBox → d_ ∈ starBox →
      (starBox.map (fun v =>
        ((if a = v then (1 : ℤ) else 0) + (if b = v then 1 else 0) -
         (if c = v then 1 else 0) - (if d_ = v then 1 else 0)) * F v)).sum =
      F a + F b - F c - F d_ := by
    intro F a b c d_ ha hb hc hd_
    have hsplit : ∀ (L : List Vtx) (g₁ g₂ : Vtx → ℤ),
        (L.map (fun v => (g₁ v + g₂ v) * F v)).sum =
          (L.map (fun v => g₁ v * F v)).sum + (L.map (fun v => g₂ v * F v)).sum := by
      intro L g₁ g₂; induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsplit_sub : ∀ (L : List Vtx) (g₁ g₂ : Vtx → ℤ),
        (L.map (fun v => (g₁ v - g₂ v) * F v)).sum =
          (L.map (fun v => g₁ v * F v)).sum - (L.map (fun v => g₂ v * F v)).sum := by
      intro L g₁ g₂; induction L with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [hsplit_sub, hsplit_sub, hsplit,
        list_sum_single starBox hnodup F ha, list_sum_single starBox hnodup F hb,
        list_sum_single starBox hnodup F hc, list_sum_single starBox hnodup F hd_]
  have h1 := hlin (fun v => h₁ (pi1 P w + v)) (0, 0) (w1Dir d (P.edgeDir w d))
    (w1Dir (d + 1) (P.edgeDir w (d + 1))) (w1Dir (d - 1) (P.edgeDir w (d - 1)))
    hzero_mem (hw1_mem d) (hw1_mem (d + 1)) (hw1_mem (d - 1))
  have h0 := hlin (fun v => h₀ (pi0 P w + v)) (0, 0) (w0Dir d (P.edgeDir w d))
    (w0Dir (d + 1) (P.edgeDir w (d + 1))) (w0Dir (d - 1) (P.edgeDir w (d - 1)))
    hzero_mem (hw0_mem d) (hw0_mem (d + 1)) (hw0_mem (d - 1))
  simp only [starSlackCoeff, ite_true, Bool.false_eq_true, ite_false]
  rw [h1, h0, add_zero_vtx, add_zero_vtx]

/-- Rewrite `slack f q c` as a sum over `starBox` weighted by `rhombCoeff c`. -/
private lemma slack_eq_sum_starBox (f : Vtx → ℤ) (q : Vtx) (c : ZMod 6) :
    slack f q c = (starBox.map (fun v => rhombCoeff c v * f (q + v))).sum := by
  have hnodup : starBox.Nodup := by decide
  have hu_mem : ∀ z : ZMod 6, u z ∈ starBox := by
    intro z; rcases direction_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hzero_mem : ((0 : ℤ), (0 : ℤ)) ∈ starBox := by decide
  have hsplit : ∀ (L : List Vtx) (F g₁ g₂ : Vtx → ℤ),
      (L.map (fun v => (g₁ v + g₂ v) * F v)).sum =
        (L.map (fun v => g₁ v * F v)).sum + (L.map (fun v => g₂ v * F v)).sum := by
    intro L F g₁ g₂; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsplit_sub : ∀ (L : List Vtx) (F g₁ g₂ : Vtx → ℤ),
      (L.map (fun v => (g₁ v - g₂ v) * F v)).sum =
        (L.map (fun v => g₁ v * F v)).sum - (L.map (fun v => g₂ v * F v)).sum := by
    intro L F g₁ g₂; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  simp only [rhombCoeff]
  rw [hsplit_sub, hsplit_sub, hsplit,
      list_sum_single starBox hnodup (fun v => f (q + v)) hzero_mem,
      list_sum_single starBox hnodup (fun v => f (q + v)) (hu_mem c),
      list_sum_single starBox hnodup (fun v => f (q + v)) (hu_mem (c + 1)),
      list_sum_single starBox hnodup (fun v => f (q + v)) (hu_mem (c - 1)),
      add_zero_vtx]
  rfl

/-- Interior step: if an oriented regular edge `(p, k)` ends at an interior vertex
`w = p + u k ∈ Inner (r + m)` and has negative `composeFn` slack, then there exists a gentle
continuation `(w, k')` that also has negative `composeFn` slack. -/
lemma exists_gentleStep_slack_neg {r m : ℕ} {I J K : Finset ℕ}
    (hJ : J ⊆ range (r + m)) (hcJ : J.card = r)
    (P : Puzzle (r + m) I J K) {h₁ h₀ : Vtx → ℤ}
    (hh₁ : IsIntHive r h₁) (hh₀ : IsIntHive m h₀)
    {p : Vtx} {k : ZMod 6} (hreg : P.IsRegEdge p k)
    (hw : p + u k ∈ TriGrid.Inner (r + m))
    (hneg : slack (composeFn P h₁ h₀) p k < 0) :
    ∃ k' : ZMod 6, P.GentleStep (p, k) (p + u k, k') ∧
      slack (composeFn P h₁ h₀) (p + u k) k' < 0 := by
  set w : Vtx := p + u k
  have hvs : LocalValidEdges (P.edgeDir w) :=
    localValidEdges_of_localValid (P.localValid_of_inner hw)
  obtain ⟨idx, hidx⟩ := exists_validStar hvs
  have hin : LocalIn (P.edgeDir w) (k + 3) := by
    rw [P.localIn_iff_isRegEdge_rev hw]
    have hback : w + u (k + 3) = p := add_u_add_u_three p k
    have hkk : (k + 3 : ZMod 6) + 3 = k := by
      rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rwa [hback, hkk]
  have hnegw : slack (composeFn P h₁ h₀) w (k + 3) < 0 := by
    rwa [slack_swap (composeFn P h₁ h₀) p k]
  have hsub_list : ∀ (L : List Vtx) (F g₁ g₂ : Vtx → ℤ),
      (L.map (fun v => (g₁ v - g₂ v) * F v)).sum =
        (L.map (fun v => g₁ v * F v)).sum - (L.map (fun v => g₂ v * F v)).sum := by
    intro L F g₁ g₂; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hadd_list : ∀ (L : List Vtx) (F g₁ g₂ : Vtx → ℤ),
      (L.map (fun v => (g₁ v + g₂ v) * F v)).sum =
        (L.map (fun v => g₁ v * F v)).sum + (L.map (fun v => g₂ v * F v)).sum := by
    intro L F g₁ g₂; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hcongr_list : ∀ (L : List Vtx) (g₁ g₂ : Vtx → ℤ),
      (∀ v ∈ L, g₁ v = g₂ v) → (L.map g₁).sum = (L.map g₂).sum := by
    intro L g₁ g₂ h; congr 1; exact List.map_congr_left h
  have hprop : validStar_slack_prop (P.edgeDir w) k := by
    rw [hidx]; exact validStar_slack_dec idx k (hidx ▸ hin)
  rcases hprop with
    ⟨k', hgt, hout, which, c, hmem_u, hcoeff⟩ | ⟨k₁, k₂, _, hgt1, hgt2, hout1, hout2, hcoeff⟩
  · have hreg' : P.IsRegEdge w k' := (P.localOut_iff_isRegEdge hw k').mp hout
    have hstep : P.GentleStep (p, k) (w, k') := ⟨hreg, hreg', rfl, hgt⟩
    refine ⟨k', hstep, ?_⟩
    have hdiff : slack (composeFn P h₁ h₀) w (k + 3) - slack (composeFn P h₁ h₀) w k' =
        if which then slack h₁ (pi1 P w) c else slack h₀ (pi0 P w) c := by
      rw [slack_composeFn_eq_sum_starBox P h₁ h₀ hw (k + 3),
          slack_composeFn_eq_sum_starBox P h₁ h₀ hw k']
      have h1 := hcongr_list starBox
        (fun v => (starSlackCoeff (P.edgeDir w) (k + 3) true v -
                   starSlackCoeff (P.edgeDir w) k' true v) * h₁ (pi1 P w + v))
        (fun v => (if true = which then rhombCoeff c v else 0) * h₁ (pi1 P w + v))
        (fun v hv => by rw [hcoeff true v hv])
      have h0 := hcongr_list starBox
        (fun v => (starSlackCoeff (P.edgeDir w) (k + 3) false v -
                   starSlackCoeff (P.edgeDir w) k' false v) * h₀ (pi0 P w + v))
        (fun v => (if false = which then rhombCoeff c v else 0) * h₀ (pi0 P w + v))
        (fun v hv => by rw [hcoeff false v hv])
      rw [hsub_list] at h1 h0
      cases which
      · simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, zero_mul] at h1 h0 ⊢
        have hzero : (starBox.map (fun _ => (0 : ℤ))).sum = 0 := by decide
        rw [hzero] at h1
        rw [slack_eq_sum_starBox h₀ (pi0 P w) c]; linarith
      · simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul] at h1 h0 ⊢
        have hzero : (starBox.map (fun _ => (0 : ℤ))).sum = 0 := by decide
        rw [hzero] at h0
        rw [slack_eq_sum_starBox h₁ (pi1 P w) c]; linarith
    have hnonneg : 0 ≤ if which then slack h₁ (pi1 P w) c else slack h₀ (pi0 P w) c := by
      cases which
      · simp only [Bool.false_eq_true, ite_false]
        have hmem_pt : ∀ z : ZMod 6, z = c ∨ z = c + 1 ∨ z = c - 1 → pi0 P w + u z ∈ Tri m := by
          intro z hz
          obtain ⟨j, hj⟩ := hmem_u z hz
          simp only [Bool.false_eq_true, ite_false] at hj
          rw [← hj, ← pi0_step_dir P (inner_subset_tri hw) (add_u_mem_tri_of_inner hw j)]
          exact pi0_mem_tri hJ hcJ P (add_u_mem_tri_of_inner hw j)
        exact hh₀ (pi0 P w) c ⟨pi0_mem_tri hJ hcJ P (inner_subset_tri hw),
          hmem_pt c (Or.inl rfl), hmem_pt (c + 1) (Or.inr (Or.inl rfl)),
          hmem_pt (c - 1) (Or.inr (Or.inr rfl))⟩
      · simp only [ite_true]
        have hmem_pt : ∀ z : ZMod 6, z = c ∨ z = c + 1 ∨ z = c - 1 → pi1 P w + u z ∈ Tri r := by
          intro z hz
          obtain ⟨j, hj⟩ := hmem_u z hz
          simp only [ite_true] at hj
          rw [← hj, ← pi1_step_dir P (inner_subset_tri hw) (add_u_mem_tri_of_inner hw j)]
          exact pi1_mem_tri hJ hcJ P (add_u_mem_tri_of_inner hw j)
        exact hh₁ (pi1 P w) c ⟨pi1_mem_tri hJ hcJ P (inner_subset_tri hw),
          hmem_pt c (Or.inl rfl), hmem_pt (c + 1) (Or.inr (Or.inl rfl)),
          hmem_pt (c - 1) (Or.inr (Or.inr rfl))⟩
    linarith
  · have hsum_eq : slack (composeFn P h₁ h₀) w (k + 3) =
        slack (composeFn P h₁ h₀) w k₁ + slack (composeFn P h₁ h₀) w k₂ := by
      rw [slack_composeFn_eq_sum_starBox P h₁ h₀ hw (k + 3),
          slack_composeFn_eq_sum_starBox P h₁ h₀ hw k₁,
          slack_composeFn_eq_sum_starBox P h₁ h₀ hw k₂]
      have h1 := hcongr_list starBox
        (fun v => starSlackCoeff (P.edgeDir w) (k + 3) true v * h₁ (pi1 P w + v))
        (fun v => (starSlackCoeff (P.edgeDir w) k₁ true v +
                   starSlackCoeff (P.edgeDir w) k₂ true v) * h₁ (pi1 P w + v))
        (fun v hv => by rw [hcoeff true v hv])
      have h0 := hcongr_list starBox
        (fun v => starSlackCoeff (P.edgeDir w) (k + 3) false v * h₀ (pi0 P w + v))
        (fun v => (starSlackCoeff (P.edgeDir w) k₁ false v +
                   starSlackCoeff (P.edgeDir w) k₂ false v) * h₀ (pi0 P w + v))
        (fun v hv => by rw [hcoeff false v hv])
      rw [hadd_list] at h1 h0
      linarith
    by_cases h1neg : slack (composeFn P h₁ h₀) w k₁ < 0
    · exact ⟨k₁, ⟨hreg, (P.localOut_iff_isRegEdge hw k₁).mp hout1, rfl, hgt1⟩, h1neg⟩
    · exact ⟨k₂, ⟨hreg, (P.localOut_iff_isRegEdge hw k₂).mp hout2, rfl, hgt2⟩, by linarith⟩

/-- **Main forward validity theorem:** if `P` has no gentle loops (`¬ P.HasGentleLoop`), then
`composeFn P h₁.1 h₀.1` is a valid integer hive in `IntHive (r + m) μ ν lam`. -/
def composeHive {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) (hno : ¬ P.HasGentleLoop)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (h₁ : IntHive r μ₁ ν₁ lam₁) (h₀ : IntHive m μ₀ ν₀ lam₀) :
    IntHive (r + m) μ ν lam := by
  refine ⟨composeFn P h₁.1 h₀.1, ?_,
    hasBoundary_composeFn hI hJ hK hcI hcJ hcK P hμ₁ hν₁ hlam₁ hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ h₁ h₀⟩
  -- Prove `IsIntHive (r + m) (composeFn P h₁.1 h₀.1)`
  intro p k hr
  by_cases hsame : P.triType p (k - 1) = P.triType p k
  · exact slack_composeFn_same_triType hJ hcJ P h₁.2.1 h₀.2.1 hr hsame
  · -- Orient `(p, k)` as a regular edge `e₀` (possibly reversed).
    have hreg_neg : ∀ e : Vtx × ZMod 6, P.IsRegEdge e.1 e.2 →
        0 ≤ slack (composeFn P h₁.1 h₀.1) e.1 e.2 := by
      intro e₀ hre₀
      by_contra hlt; push Not at hlt
      -- Construct an infinite sequence of regular edges with negative slack via gentle steps.
      let Bad := { e : Vtx × ZMod 6 // P.IsRegEdge e.1 e.2 ∧
        slack (composeFn P h₁.1 h₀.1) e.1 e.2 < 0 }
      have hnext : ∀ x : Bad, ∃ y : Bad, P.GentleStep x.1 y.1 := by
        intro ⟨⟨q, d⟩, hreq, hnegq⟩
        have hin : q + u d ∈ TriGrid.Inner (r + m) := by
          by_contra hnot
          have := slack_composeFn_boundary_reg hI hJ hK hcI hcJ hcK P
            hμ₁ hν₁ hlam₁ hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ h₁ h₀ hreq hnot
          linarith
        obtain ⟨d', hgs, hneg'⟩ :=
          exists_gentleStep_slack_neg hJ hcJ P h₁.2.1 h₀.2.1 hreq hin hnegq
        exact ⟨⟨(q + u d, d'), hgs.2.1, hneg'⟩, hgs⟩
      let seq : ℕ → Bad := Nat.rec ⟨e₀, hre₀, hlt⟩ (fun _ x => (hnext x).choose)
      have hseq_step : ∀ t : ℕ, P.GentleStep (seq t).1 (seq (t + 1)).1 :=
        fun t => (hnext (seq t)).choose_spec
      have hseq_trans : ∀ a b : ℕ, a < b →
          Relation.TransGen P.GentleStep (seq a).1 (seq b).1 := by
        intro a b hab
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hab
        induction s with
        | zero => exact Relation.TransGen.single (hseq_step a)
        | succ s ih =>
          exact Relation.TransGen.tail (ih (by omega)) (hseq_step (a + s + 1))
      -- `Bad` is finite since every `x.1.1 ∈ Tri (r + m)` (which is finite via `triFinset`).
      have : Finite Bad := by
        let emb : Bad → {v : Vtx // v ∈ triFinset (r + m)} × ZMod 6 :=
          fun x => (⟨x.1.1, mem_triFinset.mpr x.2.1.1.1⟩, x.1.2)
        refine Finite.of_injective emb ?_
        intro x y h
        apply Subtype.ext
        exact Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2) h)
      obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
      rcases lt_or_gt_of_ne hab with hlt' | hgt'
      · have htr := hseq_trans a b hlt'
        rw [heq] at htr
        exact hno ⟨(seq b).1, htr⟩
      · have htr := hseq_trans b a hgt'
        rw [heq] at htr
        exact hno ⟨(seq b).1, htr⟩
    rcases P.isRegEdge_or_rev hr hsame with h1 | h2
    · exact hreg_neg (p, k) h1
    · rw [← slack_swap]
      exact hreg_neg (p + u k, k + 3) h2

/-! ### 4. Dual triangle lifts, 1D strip fibers, and inverse map `extractHive` -/

/-- Dual vertex `s_Δ(q) ∈ Tri m` of an upward unit triangle `Δ(q) = {q, q + u 0, q + u 1} ⊆ Tri r`:
all three vertices of `Δ(q)` lie in `InRegion r m g.1 _ (s_Δ q)`. -/
lemma exists_dual_up_tri {r m : ℕ} {I J K : Finset ℕ}
    (_hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (_hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (g : ConvexHive r (hornPart I) (hornPart J) (hornPart K))
    {q : Vtx} (hq : q ∈ Tri r) (hq0 : q + u 0 ∈ Tri r) (hq1 : q + u 1 ∈ Tri r) :
    let s : Vtx := (g.1 (q + u 1) - g.1 (q + u 0), g.1 (q + u 1) - g.1 q)
    InRegion r m g.1 q s ∧ InRegion r m g.1 (q + u 0) s ∧ InRegion r m g.1 (q + u 1) s := by
  intro s
  have hβ : ∀ t, (hornPart J).rowLen t ≤ m := fun t => by
    have := hornPart_rowLen_le hJ hcJ t; omega
  have hγ : ∀ t, (hornPart K).rowLen t ≤ m := fun t => by
    have := hornPart_rowLen_le hK hcK t; omega
  have hbound : ∀ v, ∀ d : Fin 3, EdgeIn r v d →
      0 ≤ g.1 (v + u (dirZMod d)) - g.1 v ∧ g.1 (v + u (dirZMod d)) - g.1 v ≤ (m : ℤ) :=
    fun v d hed => ⟨convexHive_edge_nonneg g hed, convexHive_edge_le g hβ hγ hed⟩
  have h01 : (q + u 0) + u (dirZMod 2) = q + u 1 := by
    ext <;> simp [dirZMod, u_zero, u_one, u_two]
  have hs1_b := hbound (q + u 0) 2 ⟨hq0, h01.symm ▸ hq1⟩
  have hs0_b := hbound q 0 ⟨hq, hq0⟩
  have hs2_b := hbound q 1 ⟨hq, hq1⟩
  rw [h01] at hs1_b
  simp only [dirZMod] at hs0_b hs2_b
  have hs_tri : s ∈ Tri m := by
    simp only [Tri, Set.mem_ofPred_eq, s]
    exact ⟨hs1_b.1, by linarith [hs0_b.1], hs2_b.2⟩
  -- Helper: check local `InRegion` at each of `q`, `q + u 0`, `q + u 1`.
  have hloc : ∀ x ∈ Tri r,
      (∀ d : ZMod 6, x + u d ∈ Tri r → legendrePair s (u d) ≤ g.1 (x + u d) - g.1 x) →
      InRegion r m g.1 x s := fun x hx h =>
    (inRegion_iff_local g.2.1).mpr ⟨hx, hs_tri, h⟩
  refine ⟨hloc q hq ?_, hloc (q + u 0) hq0 ?_, hloc (q + u 1) hq1 ?_⟩
  · -- At `q`:
    intro d hd
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [legendrePair_u_zero]; simp only [s]; linarith
    · rw [legendrePair_u_one]
    · rw [legendrePair_u_two]; simp only [s]
      have hrh : RhombIn r q 1 := ⟨hq, hq1,
        by rw [show (1 : ZMod 6) + 1 = 2 by decide]; exact hd,
        by rw [show (1 : ZMod 6) - 1 = 0 by decide]; exact hq0⟩
      have hsl := g.2.1 q 1 hrh
      simp only [slack, show (1 : ZMod 6) + 1 = 2 by decide,
        show (1 : ZMod 6) - 1 = 0 by decide] at hsl; linarith
    · rw [legendrePair_u_three]; simp only [s]
      have hsub : q - u 0 = q + u 3 := by ext <;> (simp [u_zero, u_three]; try ring)
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hd) hq hq0
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_four]; simp only [s]
      have hsub : q - u 1 = q + u 4 := by ext <;> (simp [u_one, u_four]; ring)
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hd) hq hq1
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_five]; simp only [s]
      have hrh : RhombIn r q 0 := ⟨hq, hq0,
        by rw [show (0 : ZMod 6) + 1 = 1 by decide]; exact hq1,
        by rw [show (0 : ZMod 6) - 1 = 5 by decide]; exact hd⟩
      have hsl := g.2.1 q 0 hrh
      simp only [slack, show (0 : ZMod 6) + 1 = 1 by decide,
        show (0 : ZMod 6) - 1 = 5 by decide] at hsl; linarith
  · -- At `q + u 0`:
    intro d hd
    have h0_3 : (q + u 0) + u 3 = q := by ext <;> simp [u_zero, u_three]
    have h0_2 : (q + u 0) + u 2 = q + u 1 := by ext <;> simp [u_zero, u_one, u_two]
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [legendrePair_u_zero]; simp only [s]
      have hsub : (q + u 0) - u 0 = q := by ext <;> simp [u_zero]
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hq) hq0 hd
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_one]; simp only [s]
      have hrh : RhombIn r (q + u 0) 2 := ⟨hq0, h0_2.symm ▸ hq1,
        by rw [show (2 : ZMod 6) + 1 = 3 by decide, h0_3]; exact hq,
        by rw [show (2 : ZMod 6) - 1 = 1 by decide]; exact hd⟩
      have hsl := g.2.1 (q + u 0) 2 hrh
      simp only [slack, show (2 : ZMod 6) + 1 = 3 by decide,
        show (2 : ZMod 6) - 1 = 1 by decide, h0_2, h0_3] at hsl; linarith
    · rw [legendrePair_u_two, h0_2]
    · rw [legendrePair_u_three, h0_3]; simp only [s]; linarith
    · rw [legendrePair_u_four]; simp only [s]
      have hrh : RhombIn r (q + u 0) 3 := ⟨hq0, h0_3.symm ▸ hq,
        by rw [show (3 : ZMod 6) + 1 = 4 by decide]; exact hd,
        by rw [show (3 : ZMod 6) - 1 = 2 by decide, h0_2]; exact hq1⟩
      have hsl := g.2.1 (q + u 0) 3 hrh
      simp only [slack, show (3 : ZMod 6) + 1 = 4 by decide,
        show (3 : ZMod 6) - 1 = 2 by decide, h0_2, h0_3] at hsl; linarith
    · rw [legendrePair_u_five]; simp only [s]
      have hsub : (q + u 0) - u 2 = (q + u 0) + u 5 := by ext <;> (simp [u_two, u_five]; try ring)
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hd) hq0 (h0_2.symm ▸ hq1)
      rw [hsub, h0_2] at hl; linarith
  · -- At `q + u 1`:
    intro d hd
    have h1_4 : (q + u 1) + u 4 = q := by ext <;> simp [u_one, u_four]
    have h1_5 : (q + u 1) + u 5 = q + u 0 := by ext <;> simp [u_zero, u_one, u_five]
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [legendrePair_u_zero]; simp only [s]
      have hrh : RhombIn r (q + u 1) 5 := ⟨hq1, h1_5.symm ▸ hq0,
        by rw [show (5 : ZMod 6) + 1 = 0 by decide]; exact hd,
        by rw [show (5 : ZMod 6) - 1 = 4 by decide, h1_4]; exact hq⟩
      have hsl := g.2.1 (q + u 1) 5 hrh
      simp only [slack, show (5 : ZMod 6) + 1 = 0 by decide,
        show (5 : ZMod 6) - 1 = 4 by decide, h1_4, h1_5] at hsl; linarith
    · rw [legendrePair_u_one]; simp only [s]
      have hsub : (q + u 1) - u 1 = q := by ext <;> simp [u_one]
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hq) hq1 hd
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_two]; simp only [s]
      have hsub : (q + u 1) - u 2 = q + u 0 := by ext <;> simp [u_zero, u_one, u_two]
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hq0) hq1 hd
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_three]; simp only [s]
      have hrh : RhombIn r (q + u 1) 4 := ⟨hq1, h1_4.symm ▸ hq,
        by rw [show (4 : ZMod 6) + 1 = 5 by decide, h1_5]; exact hq0,
        by rw [show (4 : ZMod 6) - 1 = 3 by decide]; exact hd⟩
      have hsl := g.2.1 (q + u 1) 4 hrh
      simp only [slack, show (4 : ZMod 6) + 1 = 5 by decide,
        show (4 : ZMod 6) - 1 = 3 by decide, h1_4, h1_5] at hsl; linarith
    · rw [legendrePair_u_four, h1_4]; simp only [s]; linarith
    · rw [legendrePair_u_five, h1_5]; simp only [s]; linarith

/-- Dual vertex `s_∇(q) ∈ Tri m` of a downward unit triangle `∇(q) = {q, q + u 2, q + u 1} ⊆ Tri r`. -/
lemma exists_dual_down_tri {r m : ℕ} {I J K : Finset ℕ}
    (_hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (_hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (g : ConvexHive r (hornPart I) (hornPart J) (hornPart K))
    {q : Vtx} (hq : q ∈ Tri r) (hq2 : q + u 2 ∈ Tri r) (hq1 : q + u 1 ∈ Tri r) :
    let s : Vtx := (g.1 (q + u 2) - g.1 q, g.1 (q + u 1) - g.1 q)
    InRegion r m g.1 q s ∧ InRegion r m g.1 (q + u 2) s ∧ InRegion r m g.1 (q + u 1) s := by
  intro s
  have hβ : ∀ t, (hornPart J).rowLen t ≤ m := fun t => by
    have := hornPart_rowLen_le hJ hcJ t; omega
  have hγ : ∀ t, (hornPart K).rowLen t ≤ m := fun t => by
    have := hornPart_rowLen_le hK hcK t; omega
  have hbound : ∀ v, ∀ d : Fin 3, EdgeIn r v d →
      0 ≤ g.1 (v + u (dirZMod d)) - g.1 v ∧ g.1 (v + u (dirZMod d)) - g.1 v ≤ (m : ℤ) :=
    fun v d hed => ⟨convexHive_edge_nonneg g hed, convexHive_edge_le g hβ hγ hed⟩
  have h21 : (q + u 2) + u (dirZMod 0) = q + u 1 := by
    ext <;> simp [dirZMod, u_zero, u_one, u_two]
  have hs0_b := hbound (q + u 2) 0 ⟨hq2, h21.symm ▸ hq1⟩
  have hs1_b := hbound q 2 ⟨hq, hq2⟩
  have hs2_b := hbound q 1 ⟨hq, hq1⟩
  rw [h21] at hs0_b
  simp only [dirZMod] at hs1_b hs2_b
  have hs_tri : s ∈ Tri m := by
    simp only [Tri, Set.mem_ofPred_eq, s]
    exact ⟨hs1_b.1, by linarith [hs0_b.1], hs2_b.2⟩
  have hloc : ∀ x ∈ Tri r,
      (∀ d : ZMod 6, x + u d ∈ Tri r → legendrePair s (u d) ≤ g.1 (x + u d) - g.1 x) →
      InRegion r m g.1 x s := fun x hx h =>
    (inRegion_iff_local g.2.1).mpr ⟨hx, hs_tri, h⟩
  refine ⟨hloc q hq ?_, hloc (q + u 2) hq2 ?_, hloc (q + u 1) hq1 ?_⟩
  · -- At `q`:
    intro d hd
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [legendrePair_u_zero]; simp only [s]
      have hrh : RhombIn r q 1 := ⟨hq, hq1,
        by rw [show (1 : ZMod 6) + 1 = 2 by decide]; exact hq2,
        by rw [show (1 : ZMod 6) - 1 = 0 by decide]; exact hd⟩
      have hsl := g.2.1 q 1 hrh
      simp only [slack, show (1 : ZMod 6) + 1 = 2 by decide,
        show (1 : ZMod 6) - 1 = 0 by decide] at hsl; linarith
    · rw [legendrePair_u_one]
    · rw [legendrePair_u_two]
    · rw [legendrePair_u_three]; simp only [s]
      have hrh : RhombIn r q 2 := ⟨hq, hq2,
        by rw [show (2 : ZMod 6) + 1 = 3 by decide]; exact hd,
        by rw [show (2 : ZMod 6) - 1 = 1 by decide]; exact hq1⟩
      have hsl := g.2.1 q 2 hrh
      simp only [slack, show (2 : ZMod 6) + 1 = 3 by decide,
        show (2 : ZMod 6) - 1 = 1 by decide] at hsl; linarith
    · rw [legendrePair_u_four]; simp only [s]
      have hsub : q - u 1 = q + u 4 := by ext <;> (simp [u_one, u_four]; ring)
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hd) hq hq1
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_five]; simp only [s]
      have hsub : q - u 2 = q + u 5 := by ext <;> (simp [u_two, u_five]; try ring)
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hd) hq hq2
      rw [hsub] at hl; linarith
  · -- At `q + u 2`:
    intro d hd
    have h2_0 : (q + u 2) + u 0 = q + u 1 := by ext <;> simp [u_zero, u_one, u_two]
    have h2_5 : (q + u 2) + u 5 = q := by ext <;> simp [u_two, u_five]
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [legendrePair_u_zero, h2_0]; simp only [s]; linarith
    · rw [legendrePair_u_one]; simp only [s]
      have hrh : RhombIn r (q + u 2) 0 := ⟨hq2, h2_0.symm ▸ hq1,
        by rw [show (0 : ZMod 6) + 1 = 1 by decide]; exact hd,
        by rw [show (0 : ZMod 6) - 1 = 5 by decide, h2_5]; exact hq⟩
      have hsl := g.2.1 (q + u 2) 0 hrh
      simp only [slack, show (0 : ZMod 6) + 1 = 1 by decide,
        show (0 : ZMod 6) - 1 = 5 by decide, h2_0, h2_5] at hsl; linarith
    · rw [legendrePair_u_two]; simp only [s]
      have hsub : (q + u 2) - u 2 = q := by ext <;> simp [u_two]
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hq) hq2 hd
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_three]; simp only [s]
      have hsub : (q + u 2) - u 0 = (q + u 2) + u 3 := by ext <;> (simp [u_zero, u_three]; try ring)
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hd) hq2 (h2_0.symm ▸ hq1)
      rw [hsub, h2_0] at hl; linarith
    · rw [legendrePair_u_four]; simp only [s]
      have hrh : RhombIn r (q + u 2) 5 := ⟨hq2, h2_5.symm ▸ hq,
        by rw [show (5 : ZMod 6) + 1 = 0 by decide, h2_0]; exact hq1,
        by rw [show (5 : ZMod 6) - 1 = 4 by decide]; exact hd⟩
      have hsl := g.2.1 (q + u 2) 5 hrh
      simp only [slack, show (5 : ZMod 6) + 1 = 0 by decide,
        show (5 : ZMod 6) - 1 = 4 by decide, h2_0, h2_5] at hsl; linarith
    · rw [legendrePair_u_five, h2_5]; simp only [s]; linarith
  · -- At `q + u 1`:
    intro d hd
    have h1_4 : (q + u 1) + u 4 = q := by ext <;> simp [u_one, u_four]
    have h1_3 : (q + u 1) + u 3 = q + u 2 := by ext <;> simp [u_one, u_two, u_three]
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [legendrePair_u_zero]; simp only [s]
      have hsub : (q + u 1) - u 0 = q + u 2 := by ext <;> simp [u_zero, u_one, u_two]
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hq2) hq1 hd
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_one]; simp only [s]
      have hsub : (q + u 1) - u 1 = q := by ext <;> simp [u_one]
      have hl := convexHive_line_step g.2.1 (hsub.symm ▸ hq) hq1 hd
      rw [hsub] at hl; linarith
    · rw [legendrePair_u_two]; simp only [s]
      have hrh : RhombIn r (q + u 1) 3 := ⟨hq1, h1_3.symm ▸ hq2,
        by rw [show (3 : ZMod 6) + 1 = 4 by decide, h1_4]; exact hq,
        by rw [show (3 : ZMod 6) - 1 = 2 by decide]; exact hd⟩
      have hsl := g.2.1 (q + u 1) 3 hrh
      simp only [slack, show (3 : ZMod 6) + 1 = 4 by decide,
        show (3 : ZMod 6) - 1 = 2 by decide, h1_3, h1_4] at hsl; linarith
    · rw [legendrePair_u_three, h1_3]; simp only [s]; linarith
    · rw [legendrePair_u_four, h1_4]; simp only [s]; linarith
    · rw [legendrePair_u_five]; simp only [s]
      have hrh : RhombIn r (q + u 1) 4 := ⟨hq1, h1_4.symm ▸ hq,
        by rw [show (4 : ZMod 6) + 1 = 5 by decide]; exact hd,
        by rw [show (4 : ZMod 6) - 1 = 3 by decide, h1_3]; exact hq2⟩
      have hsl := g.2.1 (q + u 1) 4 hrh
      simp only [slack, show (4 : ZMod 6) + 1 = 5 by decide,
        show (4 : ZMod 6) - 1 = 3 by decide, h1_3, h1_4] at hsl; linarith

/-- Barycenter lift of an upward unit triangle `{s, s + u 0, s + u 1} ⊆ Tri m`:
there exists `q ∈ Tri r` in `InRegion` for all three vertices simultaneously. -/
lemma exists_lift_up_tri_zero {r m : ℕ} {g : Vtx → ℤ} (hg : IsConvexHive r g)
    {s : Vtx} (hs : s ∈ Tri m) (hs0 : s + u 0 ∈ Tri m) (hs1 : s + u 1 ∈ Tri m) :
    ∃ q ∈ Tri r, InRegion r m g q s ∧ InRegion r m g q (s + u 0) ∧ InRegion r m g q (s + u 1) := by
  have hne : (triFinset r).Nonempty :=
    ⟨(0, 0), mem_triFinset.mpr ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩⟩
  let obj : Vtx → ℤ := fun q => 3 * g q - 3 * legendrePair s q - legendrePair (1, 2) q
  obtain ⟨q, hq_mem, hq_min⟩ := (triFinset r).exists_min_image obj hne
  have hq : q ∈ Tri r := mem_triFinset.mp hq_mem
  have hstep : ∀ d : ZMod 6, q + u d ∈ Tri r →
      legendrePair (1, 2) (u d) ≤ 3 * (g (q + u d) - g q - legendrePair s (u d)) := by
    intro d hd
    have h := hq_min (q + u d) (mem_triFinset.mpr hd)
    simp only [obj, legendrePair_add_right] at h
    linarith
  refine ⟨q, hq, ?_, ?_, ?_⟩
  all_goals
    rw [inRegion_iff_local hg]
    refine ⟨hq, by assumption, fun d hd => ?_⟩
    have hs' := hstep d hd
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [legendrePair, u_zero, u_one, u_two, u_three, u_four, u_five] at hs' ⊢ <;>
      omega

/-- Barycenter lift of a downward unit triangle `{s, s + u 2, s + u 1} ⊆ Tri m`:
there exists `q ∈ Tri r` in `InRegion` for all three vertices simultaneously. -/
lemma exists_lift_down_tri_zero {r m : ℕ} {g : Vtx → ℤ} (hg : IsConvexHive r g)
    {s : Vtx} (hs : s ∈ Tri m) (hs2 : s + u 2 ∈ Tri m) (hs1 : s + u 1 ∈ Tri m) :
    ∃ q ∈ Tri r, InRegion r m g q s ∧ InRegion r m g q (s + u 2) ∧ InRegion r m g q (s + u 1) := by
  have hne : (triFinset r).Nonempty :=
    ⟨(0, 0), mem_triFinset.mpr ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩⟩
  let obj : Vtx → ℤ := fun q => 3 * g q - 3 * legendrePair s q - legendrePair (2, 1) q
  obtain ⟨q, hq_mem, hq_min⟩ := (triFinset r).exists_min_image obj hne
  have hq : q ∈ Tri r := mem_triFinset.mp hq_mem
  have hstep : ∀ d : ZMod 6, q + u d ∈ Tri r →
      legendrePair (2, 1) (u d) ≤ 3 * (g (q + u d) - g q - legendrePair s (u d)) := by
    intro d hd
    have h := hq_min (q + u d) (mem_triFinset.mpr hd)
    simp only [obj, legendrePair_add_right] at h
    linarith
  refine ⟨q, hq, ?_, ?_, ?_⟩
  all_goals
    rw [inRegion_iff_local hg]
    refine ⟨hq, by assumption, fun d hd => ?_⟩
    have hs' := hstep d hd
    rcases direction_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [legendrePair, u_zero, u_one, u_two, u_three, u_four, u_five] at hs' ⊢ <;>
      omega

/-- Every `s ∈ Tri m` has at least one `q ∈ Tri r` with `InRegion r m g q s`. -/
lemma exists_inRegion_of_s {r m : ℕ} {g : Vtx → ℤ} {s : Vtx} (hs : s ∈ Tri m) :
    ∃ q ∈ Tri r, InRegion r m g q s := by
  have hne : (triFinset r).Nonempty :=
    ⟨(0, 0), mem_triFinset.mpr ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩⟩
  obtain ⟨q, hq_mem, hq_min⟩ := (triFinset r).exists_min_image (fun q => g q - legendrePair s q) hne
  have hq : q ∈ Tri r := mem_triFinset.mp hq_mem
  exact ⟨q, hq, hq, hs, fun q' hq' => hq_min q' (mem_triFinset.mpr hq')⟩

/-- If `(q, s)` belongs to the Legendre region of `convexHiveOfPuzzle P`, then `q + s` lies in
`Tri (r + m)`, `pi1 P (q + s) = q` and `pi0 P (q + s) = s`. -/
lemma pi1_pi0_of_inRegion {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {q s : Vtx}
    (hin : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 q s) :
    q + s ∈ Tri (r + m) ∧ pi1 P (q + s) = q ∧ pi0 P (q + s) = s := by
  have hv : q + s ∈ Tri (r + m) := by
    rcases hin.1 with ⟨h1, h2, h3⟩; rcases hin.2.1 with ⟨k1, k2, k3⟩
    exact ⟨by simp; omega, by simp; omega, by simp; omega⟩
  have hinP := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv
  have hsub : q + s - pi1 P (q + s) = pi0 P (q + s) := by simp [pi0, hv]
  have hsub' : q + s - q = s := add_sub_cancel_left q s
  have hq_eq : pi1 P (q + s) = q :=
    inRegion_unique (v := q + s) (hsub.symm ▸ hinP) (hsub'.symm ▸ hin)
  refine ⟨hv, hq_eq, ?_⟩
  simp only [pi0, hv, ite_true, hq_eq, add_sub_cancel_left]

/-- For a fixed `1`-edge `(q, d)` of `Tri r` (`d : Fin 3`), the `h`-increment
`h (q + u (dirZMod d) + s) - h (q + s)` is independent of `s ∈ E(q, d)` whenever every
`.ten`-rhombus of `P` is flat in `h`. -/
lemma edge_inc_eq_of_flat {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ}
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0)
    {q : Vtx} (d : Fin 3) {s₁ s₂ : Vtx}
    (h1a : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 q s₁)
    (h1b : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 (q + u (dirZMod d)) s₁)
    (h2a : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 q s₂)
    (h2b : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 (q + u (dirZMod d)) s₂) :
    h (q + u (dirZMod d) + s₁) - h (q + s₁) = h (q + u (dirZMod d) + s₂) - h (q + s₂) := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  -- Both `s₁, s₂` satisfy `legendrePair s (u (dirZMod d)) = g.1 (q + u (dirZMod d)) - g.1 q`,
  -- so `s₂ - s₁` is a multiple of `u (dirZMod d + 1)`.
  have hleg_eq : ∀ s, InRegion r m g.1 q s → InRegion r m g.1 (q + u (dirZMod d)) s →
      legendrePair s (u (dirZMod d)) = g.1 (q + u (dirZMod d)) - g.1 q := by
    intro s ha hb
    have i1 := ha.2.2 (q + u (dirZMod d)) hb.1
    have i2 := hb.2.2 q ha.1
    rw [legendrePair_add_right] at i1 i2
    linarith
  have hls : legendrePair s₁ (u (dirZMod d)) = legendrePair s₂ (u (dirZMod d)) := by
    rw [hleg_eq s₁ h1a h1b, hleg_eq s₂ h2a h2b]
  -- Convexity of `InRegion` in `s`: any convex combination along the line stays in `InRegion`.
  have hlin_in : ∀ {x a b : Vtx} {t N : ℕ}, t ≤ N →
      InRegion r m g.1 x a → InRegion r m g.1 x b →
      b = a + ((N : ℤ) * (u (dirZMod d + 1)).1, (N : ℤ) * (u (dirZMod d + 1)).2) →
      InRegion r m g.1 x (a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)) := by
    intro x a b t N ht ha hb hba
    have hst : a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2) ∈ Tri m := by
      rcases ha.2.1 with ⟨a1, a2, a3⟩; rcases hb.2.1 with ⟨b1, b2, b3⟩
      simp only [Tri, Set.mem_ofPred_eq]
      have hx := congrArg Prod.fst hba; have hy := congrArg Prod.snd hba
      simp only [Prod.fst_add, Prod.snd_add] at hx hy ⊢
      fin_cases d
      · dsimp only at hx hy ⊢
        rw [show (dirZMod ⟨0, by decide⟩ + 1 : ZMod 6) = 1 by decide] at hx hy ⊢
        simp [u_one] at hx hy ⊢; omega
      · dsimp only at hx hy ⊢
        rw [show (dirZMod ⟨1, by decide⟩ + 1 : ZMod 6) = 2 by decide] at hx hy ⊢
        simp [u_two] at hx hy ⊢; omega
      · dsimp only at hx hy ⊢
        rw [show (dirZMod ⟨2, by decide⟩ + 1 : ZMod 6) = 3 by decide] at hx hy ⊢
        simp [u_three] at hx hy ⊢; omega
    refine ⟨ha.1, hst, fun q' hq' => ?_⟩
    by_cases hN0 : N = 0
    · subst hN0; have ht0 : t = 0 := by omega
      subst ht0; simpa [add_zero_vtx] using ha.2.2 q' hq'
    · have hNpos : (0 : ℤ) < (N : ℤ) := by omega
      have ia := ha.2.2 q' hq'
      have ib := hb.2.2 q' hq'
      have hleg_lin : ∀ z, (N : ℤ) * legendrePair
            (a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)) z =
          ((N - t : ℕ) : ℤ) * legendrePair a z + (t : ℤ) * legendrePair b z := by
        intro z
        rw [hba]
        simp only [legendrePair, Prod.fst_add, Prod.snd_add, Nat.cast_sub ht]
        ring
      have hmul : (N : ℤ) * (g.1 x - legendrePair
            (a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)) x) ≤
          (N : ℤ) * (g.1 q' - legendrePair
            (a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)) q') := by
        have h1 : (N : ℤ) * (g.1 x - legendrePair
              (a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)) x) =
            ((N - t : ℕ) : ℤ) * (g.1 x - legendrePair a x) +
              (t : ℤ) * (g.1 x - legendrePair b x) := by
          rw [mul_sub, hleg_lin x, Nat.cast_sub ht]; ring
        have h2 : (N : ℤ) * (g.1 q' - legendrePair
              (a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)) q') =
            ((N - t : ℕ) : ℤ) * (g.1 q' - legendrePair a q') +
              (t : ℤ) * (g.1 q' - legendrePair b q') := by
          rw [mul_sub, hleg_lin q', Nat.cast_sub ht]; ring
        rw [h1, h2]
        nlinarith [Int.natCast_nonneg (N - t), Int.natCast_nonneg t]
      nlinarith
  -- Single step `s → s + u (dirZMod d + 1)` via one flat `.ten`-rhombus:
  have hunit : ∀ s,
      InRegion r m g.1 q s → InRegion r m g.1 (q + u (dirZMod d)) s →
      InRegion r m g.1 q (s + u (dirZMod d + 1)) →
      InRegion r m g.1 (q + u (dirZMod d)) (s + u (dirZMod d + 1)) →
      h (q + u (dirZMod d) + s) - h (q + s) =
        h (q + u (dirZMod d) + (s + u (dirZMod d + 1))) - h (q + (s + u (dirZMod d + 1))) := by
    intro s hsa hsb hs'a hs'b
    obtain ⟨v0, hp0, _⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P hsa
    obtain ⟨v1, hp1, _⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P hsb
    obtain ⟨v2, hp2, _⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P hs'a
    obtain ⟨v3, hp3, _⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P hs'b
    fin_cases d
    · -- Diagonal at `p = q + u 0 + s`, direction `2`:
      dsimp only [dirZMod] at v1 v2 v3 hp1 hp2 hp3 ⊢
      rw [show (0 : ZMod 6) + 1 = 1 by decide] at v2 v3 hp2 hp3 ⊢
      have h20 : (q + u 0 + s) + u (dirZMod 2) = q + (s + u 1) := by
        ext <;> (simp [dirZMod, u_zero, u_one, u_two]; try ring)
      have h21 : (q + u 0 + s) + u (dirZMod 2 + 1) = q + s := by
        rw [show (dirZMod 2 + 1 : ZMod 6) = 3 by decide]
        ext <;> (simp [u_zero, u_three]; try ring)
      have h2m : (q + u 0 + s) + u (dirZMod 2 - 1) = q + u 0 + (s + u 1) := by
        rw [show (dirZMod 2 - 1 : ZMod 6) = 1 by decide]
        ext <;> (simp [u_zero, u_one]; try ring)
      have hrh : RhombIn (r + m) (q + u 0 + s) (dirZMod 2) :=
        ⟨v1, h20.symm ▸ v2, h21.symm ▸ v0, h2m.symm ▸ v3⟩
      have hten : P.edge (q + u 0 + s) 2 = .ten := by
        have hst := pi1_step P (d := 2) ⟨v1, h20.symm ▸ v2⟩
        rw [h20, hp2, hp1] at hst
        cases he : P.edge (q + u 0 + s) 2 <;> rw [he] at hst
        · have := congrArg Prod.snd hst; simp [w1, u_zero] at this
        · have := congrArg Prod.fst hst; simp [w1, dirZMod, u_zero, u_two] at this
      have hsl := hflat _ 2 hrh hten
      simp only [slack, h20, h21, h2m] at hsl
      linarith
    · -- Diagonal at `p = q + (s + u 2)`, direction `0`:
      dsimp only [dirZMod] at v1 v2 v3 hp1 hp2 hp3 ⊢
      rw [show (1 : ZMod 6) + 1 = 2 by decide] at v2 v3 hp2 hp3 ⊢
      have h00 : (q + (s + u 2)) + u (dirZMod 0) = q + u 1 + s := by
        ext <;> (simp [dirZMod, u_zero, u_one, u_two]; try ring)
      have h01 : (q + (s + u 2)) + u (dirZMod 0 + 1) = q + u 1 + (s + u 2) := by
        rw [show (dirZMod 0 + 1 : ZMod 6) = 1 by decide]
        ext <;> (simp [u_one, u_two]; try ring)
      have h0m : (q + (s + u 2)) + u (dirZMod 0 - 1) = q + s := by
        rw [show (dirZMod 0 - 1 : ZMod 6) = 5 by decide]
        ext <;> (simp [u_two, u_five]; try ring)
      have hrh : RhombIn (r + m) (q + (s + u 2)) (dirZMod 0) :=
        ⟨v2, h00.symm ▸ v1, h01.symm ▸ v3, h0m.symm ▸ v0⟩
      have hten : P.edge (q + (s + u 2)) 0 = .ten := by
        have hst := pi1_step P (d := 0) ⟨v2, h00.symm ▸ v1⟩
        rw [h00, hp1, hp2] at hst
        cases he : P.edge (q + (s + u 2)) 0 <;> rw [he] at hst
        · have := congrArg Prod.fst hst; simp [w1, u_one] at this
        · have := congrArg Prod.fst hst; simp [w1, dirZMod, u_zero, u_one] at this
      have hsl := hflat _ 0 hrh hten
      simp only [slack, h00, h01, h0m] at hsl
      linarith
    · -- Here `dirZMod 2 + 1 = 3`, so `s' = s + u 3`, and diagonal is at `p = q + (s + u 3)`, dir `1`:
      dsimp only [dirZMod] at v1 v2 v3 hp1 hp2 hp3 ⊢
      rw [show (2 : ZMod 6) + 1 = 3 by decide] at v2 v3 hp2 hp3 ⊢
      have h10 : (q + (s + u 3)) + u (dirZMod 1) = q + u 2 + s := by
        ext <;> (simp [dirZMod, u_one, u_two, u_three]; try ring)
      have h11 : (q + (s + u 3)) + u (dirZMod 1 + 1) = q + u 2 + (s + u 3) := by
        rw [show (dirZMod 1 + 1 : ZMod 6) = 2 by decide]
        ext <;> (simp [u_two, u_three]; try ring)
      have h1m : (q + (s + u 3)) + u (dirZMod 1 - 1) = q + s := by
        rw [show (dirZMod 1 - 1 : ZMod 6) = 0 by decide]
        ext <;> (simp [u_zero, u_three]; try ring)
      have hrh : RhombIn (r + m) (q + (s + u 3)) (dirZMod 1) :=
        ⟨v2, h10.symm ▸ v1, h11.symm ▸ v3, h1m.symm ▸ v0⟩
      have hten : P.edge (q + (s + u 3)) 1 = .ten := by
        have hst := pi1_step P (d := 1) ⟨v2, h10.symm ▸ v1⟩
        rw [h10, hp1, hp2] at hst
        cases he : P.edge (q + (s + u 3)) 1 <;> rw [he] at hst
        · have := congrArg Prod.fst hst; simp [w1, u_two] at this
        · have := congrArg Prod.snd hst; simp [w1, dirZMod, u_one, u_two] at this
      have hsl := hflat _ 1 hrh hten
      simp only [slack, h10, h11, h1m] at hsl
      linarith
  -- Walk along the 1D interval from the smaller endpoint to the larger endpoint:
  have hwalk : ∀ {a b : Vtx} (N : ℕ),
      InRegion r m g.1 q a → InRegion r m g.1 (q + u (dirZMod d)) a →
      InRegion r m g.1 q b → InRegion r m g.1 (q + u (dirZMod d)) b →
      b = a + ((N : ℤ) * (u (dirZMod d + 1)).1, (N : ℤ) * (u (dirZMod d + 1)).2) →
      h (q + u (dirZMod d) + a) - h (q + a) = h (q + u (dirZMod d) + b) - h (q + b) := by
    intro a b N ha1 ha2 hb1 hb2 hba
    let pt : ℕ → Vtx := fun t =>
      a + ((t : ℤ) * (u (dirZMod d + 1)).1, (t : ℤ) * (u (dirZMod d + 1)).2)
    have hrec : ∀ t ≤ N,
        h (q + u (dirZMod d) + a) - h (q + a) = h (q + u (dirZMod d) + pt t) - h (q + pt t) := by
      intro t ht
      induction t with
      | zero => simp [pt, add_zero_vtx]
      | succ t ih =>
        have hstep_pt : pt (t + 1) = pt t + u (dirZMod d + 1) := by
          ext <;> (simp only [pt, Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one]; ring)
        rw [ih (by omega), hstep_pt]
        exact hunit (pt t) (hlin_in (by omega) ha1 hb1 hba) (hlin_in (by omega) ha2 hb2 hba)
          (hstep_pt ▸ hlin_in ht ha1 hb1 hba) (hstep_pt ▸ hlin_in ht ha2 hb2 hba)
    simpa [pt, ← hba] using hrec N le_rfl
  -- Compare `s₁` and `s₂` along `u (dirZMod d + 1)`:
  fin_cases d
  · simp only [dirZMod] at hls
    rw [legendrePair_u_zero, legendrePair_u_zero] at hls
    by_cases hle : s₁.1 ≤ s₂.1
    · exact hwalk (s₂.1 - s₁.1).toNat h1a h1b h2a h2b
        (by rw [Fin.zero_eta, show (dirZMod 0 + 1 : ZMod 6) = 1 by decide]; ext <;> (simp [u_one]; omega))
    · exact (hwalk (s₁.1 - s₂.1).toNat h2a h2b h1a h1b
        (by rw [Fin.zero_eta, show (dirZMod 0 + 1 : ZMod 6) = 1 by decide]; ext <;> (simp [u_one]; omega))).symm
  · simp only [dirZMod] at hls
    rw [legendrePair_u_one, legendrePair_u_one] at hls
    by_cases hle : s₁.1 ≤ s₂.1
    · exact hwalk (s₂.1 - s₁.1).toNat h1a h1b h2a h2b
        (by rw [Fin.mk_one, show (dirZMod 1 + 1 : ZMod 6) = 2 by decide]; ext <;> (simp [u_two]; omega))
    · exact (hwalk (s₁.1 - s₂.1).toNat h2a h2b h1a h1b
        (by rw [Fin.mk_one, show (dirZMod 1 + 1 : ZMod 6) = 2 by decide]; ext <;> (simp [u_two]; omega))).symm
  · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl] at hls
    simp only [dirZMod] at hls
    rw [legendrePair_u_two, legendrePair_u_two] at hls
    by_cases hle : s₂.2 ≤ s₁.2
    · exact hwalk (s₁.2 - s₂.2).toNat h1a h1b h2a h2b
        (by rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
          show (dirZMod 2 + 1 : ZMod 6) = 3 by decide]; ext <;> (simp [u_three]; omega))
    · exact (hwalk (s₂.2 - s₁.2).toNat h2a h2b h1a h1b
        (by rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl,
          show (dirZMod 2 + 1 : ZMod 6) = 3 by decide]; ext <;> (simp [u_three]; omega))).symm

/-- Canonical `1`-edge increment `dh1` on `Tri r` extracted from a tight hive `h`.
For every edge `(q, d)` of `Tri r`, we pick the dual vertex of the unique upward unit triangle
of `Tri r` containing `(q, d)` (namely `Δ(q)` for `d = 0, 1` and `Δ(q - u 0)` for `d = 2`). -/
private def dh1 {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) (h : Vtx → ℤ) (q : Vtx) (d : Fin 3) : ℤ :=
  let g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  match d with
  | ⟨0, _⟩ =>
    let s : Vtx := (g.1 (q + u 1) - g.1 (q + u 0), g.1 (q + u 1) - g.1 q)
    h (q + u 0 + s) - h (q + s)
  | ⟨1, _⟩ =>
    let s : Vtx := (g.1 (q + u 1) - g.1 (q + u 0), g.1 (q + u 1) - g.1 q)
    h (q + u 1 + s) - h (q + s)
  | ⟨2, _⟩ =>
    let q0 : Vtx := q - u 0
    let s : Vtx := (g.1 (q0 + u 1) - g.1 (q0 + u 0), g.1 (q0 + u 1) - g.1 q0)
    h (q + u 2 + s) - h (q + s)

/-- `dh1` agrees with `h (q + u (dirZMod d) + s) - h (q + s)` for every `s` in `E(q, d)`. -/
private lemma dh1_eq_of_inRegion {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ}
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0)
    {q s : Vtx} (d : Fin 3)
    (ha : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 q s)
    (hb : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 (q + u (dirZMod d)) s) :
    dh1 hI hJ hK hcI hcJ hcK P h q d = h (q + u (dirZMod d) + s) - h (q + s) := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  fin_cases d
  · have hq1 : q + u 1 ∈ Tri r := by
      rcases ha.1 with ⟨a1, a2, a3⟩; rcases hb.1 with ⟨b1, b2, b3⟩
      simp only [Tri, Set.mem_ofPred_eq, dirZMod, u_zero, u_one, Prod.fst_add, Prod.snd_add] at b1 b2 b3 ⊢
      omega
    have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g ha.1 hb.1 hq1
    exact edge_inc_eq_of_flat hI hJ hK hcI hcJ hcK P hflat 0 hdu.1 hdu.2.1 ha hb
  · have hq0 : q + u 0 ∈ Tri r := by
      rcases ha.1 with ⟨a1, a2, a3⟩; rcases hb.1 with ⟨b1, b2, b3⟩
      simp only [Tri, Set.mem_ofPred_eq, dirZMod, u_zero, u_one, Prod.fst_add, Prod.snd_add] at b1 b2 b3 ⊢
      omega
    have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g ha.1 hq0 hb.1
    exact edge_inc_eq_of_flat hI hJ hK hcI hcJ hcK P hflat 1 hdu.1 hdu.2.2 ha hb
  · have hq0 : q - u 0 ∈ Tri r := by
      rcases ha.1 with ⟨a1, a2, a3⟩; rcases hb.1 with ⟨b1, b2, b3⟩
      simp only [Tri, Set.mem_ofPred_eq, dirZMod, u_zero, u_two, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub] at b1 b2 b3 ⊢
      omega
    have h00 : (q - u 0) + u 0 = q := sub_add_cancel q (u 0)
    have h01 : (q - u 0) + u 1 = q + u 2 := by
      ext <;> (simp [u_zero, u_one, u_two]; try ring)
    have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hq0 (h00.symm ▸ ha.1) (h01.symm ▸ hb.1)
    have hdu1 := hdu.2.1; have hdu2 := hdu.2.2
    rw [h00, h01] at hdu1 hdu2
    have hres := edge_inc_eq_of_flat hI hJ hK hcI hcJ hcK P hflat 2 hdu1 hdu2
      ha (by simpa [dirZMod] using hb)
    simpa only [dh1, g, dirZMod, h00, h01] using hres

/-- Integrated height function `h₁` on `Tri r` obtained by summing `dh1` along the L-path
`(0, 0) → (0, b) → (a, b)`. -/
private def extractH1Fn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) (h : Vtx → ℤ) (q : Vtx) : ℤ :=
  if q ∈ Tri r then
    (∑ j ∈ range q.2.toNat, dh1 hI hJ hK hcI hcJ hcK P h (0, (j : ℤ)) 0) +
    (∑ i ∈ range q.1.toNat, dh1 hI hJ hK hcI hcJ hcK P h ((i : ℤ), q.2) 2)
  else 0

/-- `extractH1Fn` satisfies `h₁ (q + u (dirZMod d)) - h₁ q = dh1 q d` on every edge of `Tri r`. -/
private lemma extractH1Fn_step {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ}
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0)
    {q : Vtx} (d : Fin 3) (hed : EdgeIn r q d) :
    extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u (dirZMod d)) -
      extractH1Fn hI hJ hK hcI hcJ hcK P h q =
      dh1 hI hJ hK hcI hcJ hcK P h q d := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  -- Triangle curl-freeness for upward and downward triangles of `Tri r`:
  have hup : ∀ v : Vtx, v ∈ Tri r → v + u 0 ∈ Tri r → v + u 1 ∈ Tri r →
      dh1 hI hJ hK hcI hcJ hcK P h v 0 + dh1 hI hJ hK hcI hcJ hcK P h (v + u 0) 2 =
        dh1 hI hJ hK hcI hcJ hcK P h v 1 := by
    intro v hv hv0 hv1
    have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hv hv0 hv1
    have h02 : (v + u 0) + u (dirZMod 2) = v + u 1 := by ext <;> simp [dirZMod, u_zero, u_one, u_two]
    rw [dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 0 hdu.1 hdu.2.1,
        dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 2 hdu.2.1 (h02.symm ▸ hdu.2.2),
        dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 1 hdu.1 hdu.2.2]
    have h02' : v + u 0 + u 2 = v + u 1 := h02
    simp only [dirZMod, h02']; ring
  have hdown : ∀ v : Vtx, v ∈ Tri r → v + u 2 ∈ Tri r → v + u 1 ∈ Tri r →
      dh1 hI hJ hK hcI hcJ hcK P h v 2 + dh1 hI hJ hK hcI hcJ hcK P h (v + u 2) 0 =
        dh1 hI hJ hK hcI hcJ hcK P h v 1 := by
    intro v hv hv2 hv1
    have hdd := exists_dual_down_tri hI hJ hK hcI hcJ hcK g hv hv2 hv1
    have h20 : (v + u 2) + u (dirZMod 0) = v + u 1 := by ext <;> simp [dirZMod, u_zero, u_one, u_two]
    rw [dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 2 hdd.1 hdd.2.1,
        dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 0 hdd.2.1 (h20.symm ▸ hdd.2.2),
        dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 1 hdd.1 hdd.2.2]
    have h20' : v + u 2 + u 0 = v + u 1 := h20
    simp only [dirZMod, h20']; ring
  -- Horizontal step (`d = 2`): immediate from `sum_range_succ`.
  have hstep2 : ∀ v : Vtx, EdgeIn r v 2 →
      extractH1Fn hI hJ hK hcI hcJ hcK P h (v + u 2) -
        extractH1Fn hI hJ hK hcI hcJ hcK P h v =
        dh1 hI hJ hK hcI hcJ hcK P h v 2 := by
    intro ⟨vx, vy⟩ hv
    have hv1 : (vx, vy) ∈ Tri r := hv.1
    have hv2 : (vx, vy) + u 2 ∈ Tri r := hv.2
    have hv2' : (vx + 1, vy) ∈ Tri r := by simpa [u_two] using hv2
    have hvx : 0 ≤ vx := hv1.1
    have hto : ((vx + 1).toNat) = vx.toNat + 1 := by omega
    have hcast : ((vx.toNat : ℕ) : ℤ) = vx := Int.toNat_of_nonneg hvx
    simp only [extractH1Fn, hv1, hv2', ite_true, u_two, Prod.mk_add_mk, add_zero, hto,
      sum_range_succ, hcast]
    ring
  -- Vertical step (`d = 0`): by induction on `q.1.toNat` using `hup` + `hdown`.
  have hstep0 : ∀ (a b : ℕ), a ≤ b → b + 1 ≤ r →
      extractH1Fn hI hJ hK hcI hcJ hcK P h (((a : ℤ), (b : ℤ)) + u 0) -
        extractH1Fn hI hJ hK hcI hcJ hcK P h ((a : ℤ), (b : ℤ)) =
        dh1 hI hJ hK hcI hcJ hcK P h ((a : ℤ), (b : ℤ)) 0 := by
    intro a b hab hbr
    induction a with
    | zero =>
      have hv1 : ((0 : ℤ), (b : ℤ)) ∈ Tri r := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
      have hv2' : ((0 : ℤ), (b : ℤ) + 1) ∈ Tri r := by simp [Tri]; omega
      have hto : ((b : ℤ) + 1).toNat = b + 1 := by omega
      have hadd : ((0 : ℤ), (b : ℤ)) + u 0 = ((0 : ℤ), (b : ℤ) + 1) := by ext <;> simp [u_zero]
      simp only [Nat.cast_zero]
      rw [hadd]
      simp only [extractH1Fn, hv1, hv2', ite_true,
        Int.toNat_zero, Int.toNat_natCast, hto, sum_range_succ, range_zero, sum_empty]
      ring
    | succ a ih =>
      have hprev := ih (by omega)
      have hv : ((a : ℤ), (b : ℤ)) ∈ Tri r := ⟨Nat.cast_nonneg _, by omega, by omega⟩
      have hv0 : ((a : ℤ), (b : ℤ)) + u 0 ∈ Tri r := by simp [Tri, u_zero]; omega
      have hv1 : ((a : ℤ), (b : ℤ)) + u 1 ∈ Tri r := by simp [Tri, u_one]; omega
      have hv2 : ((a : ℤ), (b : ℤ)) + u 2 ∈ Tri r := by simp [Tri, u_two]; omega
      have heq_a1 : (((a + 1 : ℕ) : ℤ), (b : ℤ)) = ((a : ℤ), (b : ℤ)) + u 2 := by
        ext <;> simp [u_two]
      have heq_a1_0 : (((a + 1 : ℕ) : ℤ), (b : ℤ)) + u 0 = ((a : ℤ), (b : ℤ)) + u 1 := by
        ext <;> simp [u_zero, u_one]
      have heq_0_2 : ((a : ℤ), (b : ℤ)) + u 0 + u 2 = ((a : ℤ), (b : ℤ)) + u 1 := by
        ext <;> simp [u_zero, u_one, u_two]
      have hs_bot := hstep2 ((a : ℤ), (b : ℤ)) ⟨hv, hv2⟩
      have hs_top := hstep2 (((a : ℤ), (b : ℤ)) + u 0) ⟨hv0, heq_0_2.symm ▸ hv1⟩
      have hcurl_u := hup ((a : ℤ), (b : ℤ)) hv hv0 hv1
      have hcurl_d := hdown ((a : ℤ), (b : ℤ)) hv hv2 hv1
      rw [heq_a1_0, heq_a1]
      rw [heq_0_2] at hs_top
      linarith
  match d with
  | ⟨2, _⟩ => exact hstep2 q hed
  | ⟨0, _⟩ =>
    rcases q with ⟨qx, qy⟩
    have hx := Int.toNat_of_nonneg hed.1.1
    have hy := Int.toNat_of_nonneg (hed.1.1.trans hed.1.2.1)
    have hxy := hed.1.2.1
    have hab : qx.toNat ≤ qy.toNat := by omega
    have hbr : qy.toNat + 1 ≤ r := by
      have := hed.2.2.2; simp [dirZMod, u_zero] at this; omega
    have h := hstep0 qx.toNat qy.toNat hab hbr
    rwa [hx, hy] at h
  | ⟨1, _⟩ =>
    have hq0 : q + u 0 ∈ Tri r := by
      rcases hed.1 with ⟨a1, a2, a3⟩; rcases hed.2 with ⟨b1, b2, b3⟩
      simp only [Tri, Set.mem_ofPred_eq, dirZMod, u_zero, u_one, Prod.fst_add, Prod.snd_add] at b1 b2 b3 ⊢
      omega
    have h02 : (q + u 0) + u 2 = q + u 1 := by ext <;> simp [u_zero, u_one, u_two]
    have hs0 : extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u 0) -
        extractH1Fn hI hJ hK hcI hcJ hcK P h q = dh1 hI hJ hK hcI hcJ hcK P h q 0 := by
      rcases q with ⟨qx, qy⟩
      have hx := Int.toNat_of_nonneg hed.1.1
      have hy := Int.toNat_of_nonneg (hed.1.1.trans hed.1.2.1)
      have hxy := hed.1.2.1
      have hbr : qy.toNat + 1 ≤ r := by
        have := hq0.2.2; simp [u_zero] at this; omega
      have h := hstep0 qx.toNat qy.toNat (by omega) hbr
      rwa [hx, hy] at h
    have hs2 := hstep2 (q + u 0) ⟨hq0, h02.symm ▸ hed.2⟩
    have hcurl := hup q hed.1 hq0 hed.2
    rw [h02] at hs2
    change extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u 1) -
      extractH1Fn hI hJ hK hcI hcJ hcK P h q = dh1 hI hJ hK hcI hcJ hcK P h q 1
    linarith

/-- On every `1`-step along any direction `k : ZMod 6`, `extractH1Fn` changes by the `h`-increment. -/
private lemma extractH1Fn_step_inRegion {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ}
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0)
    {q s : Vtx} {k : ZMod 6}
    (ha : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 q s)
    (hb : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 (q + u k) s) :
    extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u k) - extractH1Fn hI hJ hK hcI hcJ hcK P h q =
      h (q + u k + s) - h (q + s) := by
  rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (extractH1Fn_step hI hJ hK hcI hcJ hcK P hflat 0 ⟨ha.1, hb.1⟩).trans
      (dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 0 ha hb)
  · exact (extractH1Fn_step hI hJ hK hcI hcJ hcK P hflat 1 ⟨ha.1, hb.1⟩).trans
      (dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 1 ha hb)
  · exact (extractH1Fn_step hI hJ hK hcI hcJ hcK P hflat 2 ⟨ha.1, hb.1⟩).trans
      (dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 2 ha hb)
  · have hback : (q + u 3) + u (dirZMod 0) = q := by ext <;> simp [dirZMod, u_zero, u_three]
    have hst := extractH1Fn_step hI hJ hK hcI hcJ hcK P hflat 0 ⟨hb.1, hback.symm ▸ ha.1⟩
    rw [dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 0 hb (hback.symm ▸ ha), hback] at hst
    linarith
  · have hback : (q + u 4) + u (dirZMod 1) = q := by ext <;> simp [dirZMod, u_one, u_four]
    have hst := extractH1Fn_step hI hJ hK hcI hcJ hcK P hflat 1 ⟨hb.1, hback.symm ▸ ha.1⟩
    rw [dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 1 hb (hback.symm ▸ ha), hback] at hst
    linarith
  · have hback : (q + u 5) + u (dirZMod 2) = q := by ext <;> simp [dirZMod, u_two, u_five]
    have hst := extractH1Fn_step hI hJ hK hcI hcJ hcK P hflat 2 ⟨hb.1, hback.symm ▸ ha.1⟩
    rw [dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat 2 hb (hback.symm ▸ ha), hback] at hst
    linarith

/-- Extracted `h₀` on `Tri m`: `h (q + s) - h₁ q` for any `q` with `InRegion r m g.1 q s`
(independent of `q` by `convexHive_min_connected`). -/
private def extractH0Fn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) (h : Vtx → ℤ) (s : Vtx) : ℤ :=
  if hs : s ∈ Tri m then
    let g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
    let q := (exists_inRegion_of_s (r := r) (g := g.1) hs).choose
    h (q + s) - extractH1Fn hI hJ hK hcI hcJ hcK P h q
  else 0

/-- Key decomposition identity: for every `(q, s)` in `InRegion`,
`h (q + s) = extractH1Fn q + extractH0Fn s`. -/
private lemma extract_add_eq_of_inRegion {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ}
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0)
    {q s : Vtx} (hin : InRegion r m (convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P).1 q s) :
    h (q + s) = extractH1Fn hI hJ hK hcI hcJ hcK P h q +
      extractH0Fn hI hJ hK hcI hcJ hcK P h s := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  have hs : s ∈ Tri m := hin.2.1
  simp only [extractH0Fn, hs, dite_true]
  set q₀ := (exists_inRegion_of_s (r := r) (g := g.1) hs).choose
  have hq₀_in : InRegion r m g.1 q₀ s := (exists_inRegion_of_s (r := r) (g := g.1) hs).choose_spec.2
  have hconv : IsConvexHive r (fun x => g.1 x - legendrePair s x) := by
    intro p d hrd; rw [slack_sub_legendrePair]; exact g.2.1 p d hrd
  have hconst : h (q + s) - extractH1Fn hI hJ hK hcI hcJ hcK P h q =
      h (q₀ + s) - extractH1Fn hI hJ hK hcI hcJ hcK P h q₀ := by
    refine convexHive_min_connected hconv
      (P := fun x => h (x + s) - extractH1Fn hI hJ hK hcI hcJ hcK P h x =
                     h (q₀ + s) - extractH1Fn hI hJ hK hcI hcJ hcK P h q₀)
      (fun {x d} hx hx1 hmx hmx1 hPx => ?_) hq₀_in.1 hin.1 hq₀_in.2.2 hin.2.2 rfl
    have hst := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat
      (⟨hx, hs, hmx⟩ : InRegion r m g.1 x s) (⟨hx1, hs, hmx1⟩ : InRegion r m g.1 (x + u d) s)
    linarith
  linarith

/-- On every vertex `v ∈ Tri (r + m)`, `h v = composeFn P h₁ h₀ v`. -/
private lemma extract_compose_eq {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ}
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0)
    (hoff : ∀ v, v ∉ Tri (r + m) → h v = 0) :
    composeFn P (extractH1Fn hI hJ hK hcI hcJ hcK P h) (extractH0Fn hI hJ hK hcI hcJ hcK P h) = h := by
  funext v
  by_cases hv : v ∈ Tri (r + m)
  · simp only [composeFn, hv, ite_true]
    have hin := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv
    have heq := extract_add_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat hin
    have hsum : pi1 P v + pi0 P v = v := by simp [pi0, hv]
    rw [hsum] at heq
    exact heq.symm
  · simp only [composeFn, hv, ite_false]
    exact (hoff v hv).symm

/-- `extractH1Fn` is a valid integer hive on `Tri r` (by strip telescoping along `u (k + 1)`). -/
private lemma isIntHive_extractH1Fn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ} (hh : IsIntHive (r + m) h)
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0) :
    IsIntHive r (extractH1Fn hI hJ hK hcI hcJ hcK P h) := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  change IsHiveOver r (extractH1Fn hI hJ hK hcI hcJ hcK P h)
  rw [isHiveOver_iff_three]
  -- Helper: prove `0 ≤ slack h₁ q k` from dual vertices `s_L, s_R` with `s_R = s_L + d • u (k + 1)`
  have hstrip : ∀ (q : Vtx) (k : ZMod 6) (sL sR : Vtx) (d : ℕ),
      InRegion r m g.1 q sL → InRegion r m g.1 (q + u k) sL → InRegion r m g.1 (q + u (k - 1)) sL →
      InRegion r m g.1 q sR → InRegion r m g.1 (q + u k) sR → InRegion r m g.1 (q + u (k + 1)) sR →
      sR = sL + ((d : ℤ) * (u (k + 1)).1, (d : ℤ) * (u (k + 1)).2) →
      0 ≤ slack (extractH1Fn hI hJ hK hcI hcJ hcK P h) q k := by
    intro q k sL sR d hLq hLk hLm hRq hRk hR1 hs_eq
    have htele := sum_slack_strip_right h (q + sL) k d
    have hvd : q + sL + ((d : ℤ) * (u (k + 1)).1, (d : ℤ) * (u (k + 1)).2) = q + sR := by
      rw [hs_eq]; abel
    rw [hvd] at htele
    have hterm1 : h (q + sL) - h (q + sL + u (k - 1)) =
        extractH1Fn hI hJ hK hcI hcJ hcK P h q -
          extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u (k - 1)) := by
      have hst := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat hLq hLm
      have hpt : q + u (k - 1) + sL = q + sL + u (k - 1) := by abel
      rw [hpt] at hst; linarith
    have hterm2 : h (q + sR + u k) - h (q + sR + u (k + 1)) =
        extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u k) -
          extractH1Fn hI hJ hK hcI hcJ hcK P h (q + u (k + 1)) := by
      have h1 := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat hRq hRk
      have h2 := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat hRq hR1
      have hp1 : q + u k + sR = q + sR + u k := by abel
      have hp2 : q + u (k + 1) + sR = q + sR + u (k + 1) := by abel
      rw [hp1] at h1; rw [hp2] at h2; linarith
    have hsl_eq : slack (extractH1Fn hI hJ hK hcI hcJ hcK P h) q k =
        ∑ j ∈ range (d + 1),
          slack h (q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2)) k := by
      rw [htele, hterm1, hterm2]; simp [slack]; ring
    rw [hsl_eq]
    refine sum_nonneg fun j hj => ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    -- All four vertices of the `j`-th rhombus lie in `Tri (r + m)`.
    have hsj : sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) ∈ Tri m := by
      have := cone_point_mem_tri hLq.2.1 hRq.2.1 (d := k + 1) (a := d) (c := 0)
        (by simpa using hs_eq) hjle (le_refl 0)
      simpa using this
    have hv_tri : ∀ (x y : Vtx), x ∈ Tri r → y ∈ Tri m → x + y ∈ Tri (r + m) := by
      intro x y hx hy
      rcases hx with ⟨a1, a2, a3⟩; rcases hy with ⟨b1, b2, b3⟩
      exact ⟨by simp; omega, by simp; omega, by simp; omega⟩
    have hp0 : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) ∈ Tri (r + m) := by
      have : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) =
          q + (sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2)) := by abel
      rw [this]; exact hv_tri _ _ hLq.1 hsj
    have hpk : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) + u k ∈ Tri (r + m) := by
      have : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) + u k =
          (q + u k) + (sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2)) := by abel
      rw [this]; exact hv_tri _ _ hLk.1 hsj
    have hp1 : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) + u (k + 1) ∈ Tri (r + m) := by
      by_cases hjd : j < d
      · have hsj1 : sL + (((j + 1 : ℕ) : ℤ) * (u (k + 1)).1,
            ((j + 1 : ℕ) : ℤ) * (u (k + 1)).2) ∈ Tri m := by
          have := cone_point_mem_tri hLq.2.1 hRq.2.1 (d := k + 1) (a := d) (c := 0)
            (by simpa using hs_eq) hjd (le_refl 0)
          simpa using this
        have : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) + u (k + 1) =
            q + (sL + (((j + 1 : ℕ) : ℤ) * (u (k + 1)).1,
              ((j + 1 : ℕ) : ℤ) * (u (k + 1)).2)) := by
          ext <;> (simp; ring)
        rw [this]; exact hv_tri _ _ hLq.1 hsj1
      · have hjeq : j = d := by omega
        rw [hjeq]
        have : q + sL + ((d : ℤ) * (u (k + 1)).1, (d : ℤ) * (u (k + 1)).2) + u (k + 1) =
            (q + u (k + 1)) + sR := by rw [hs_eq]; abel
        rw [this]; exact hv_tri _ _ hR1.1 hRq.2.1
    have hpm : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) + u (k - 1) ∈ Tri (r + m) := by
      by_cases hj0 : j = 0
      · rw [hj0]
        have : q + sL + (((0 : ℕ) : ℤ) * (u (k + 1)).1, ((0 : ℕ) : ℤ) * (u (k + 1)).2) + u (k - 1) =
            (q + u (k - 1)) + sL := by ext <;> (simp; ring)
        rw [this]; exact hv_tri _ _ hLm.1 hLq.2.1
      · have hsjm : sL + (((j - 1 : ℕ) : ℤ) * (u (k + 1)).1,
            ((j - 1 : ℕ) : ℤ) * (u (k + 1)).2) ∈ Tri m := by
          have := cone_point_mem_tri hLq.2.1 hRq.2.1 (d := k + 1) (a := d) (c := 0) (a' := j - 1)
            (by simpa using hs_eq) (by omega) (le_refl 0)
          simpa using this
        have hu : u (k + 1) + u (k - 1) = u k := by
          rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        have : q + sL + ((j : ℤ) * (u (k + 1)).1, (j : ℤ) * (u (k + 1)).2) + u (k - 1) =
            (q + u k) + (sL + (((j - 1 : ℕ) : ℤ) * (u (k + 1)).1,
              ((j - 1 : ℕ) : ℤ) * (u (k + 1)).2)) := by
          have hj1 : 1 ≤ j := by omega
          ext <;> (simp only [Prod.fst_add, Prod.snd_add, Nat.cast_sub hj1, Nat.cast_one]; linarith)
        rw [this]; exact hv_tri _ _ hLk.1 hsjm
    exact hh _ k ⟨hp0, hpk, hp1, hpm⟩
  refine ⟨fun q hr => ?_, fun q hr => ?_, fun q hr => ?_⟩
  · -- Direction `k = 0`: `T_L = ∇(q + u 5)` and `T_R = Δ(q)`
    have hr' := hr
    simp only [RhombIn, show (0 : ZMod 6) + 1 = 1 by decide,
      show (0 : ZMod 6) - 1 = 5 by decide] at hr'
    have hq5_2 : (q + u 5) + u 2 = q := by ext <;> simp [u_two, u_five]
    have hq5_1 : (q + u 5) + u 1 = q + u 0 := by ext <;> simp [u_zero, u_one, u_five]
    have hL := exists_dual_down_tri hI hJ hK hcI hcJ hcK g hr'.2.2.2 (hq5_2.symm ▸ hr'.1) (hq5_1.symm ▸ hr'.2.1)
    rw [hq5_2, hq5_1] at hL
    have hR := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hr'.1 hr'.2.1 hr'.2.2.1
    have hg0 := g.2.1 q 0 hr
    simp only [slack, show (0 : ZMod 6) + 1 = 1 by decide,
      show (0 : ZMod 6) - 1 = 5 by decide] at hg0
    refine hstrip q 0 _ _ (-slack g.1 q 0).toNat
      hL.2.1 hL.2.2 (by simpa [show (0 : ZMod 6) - 1 = 5 by decide] using hL.1)
      hR.1 hR.2.1 (by simpa [show (0 : ZMod 6) + 1 = 1 by decide] using hR.2.2) ?_
    rw [show (0 : ZMod 6) + 1 = 1 by decide]
    have hu1x : (u 1).1 = 1 := rfl
    have hu1y : (u 1).2 = 1 := rfl
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, hu1x, hu1y, slack,
      show (0 : ZMod 6) + 1 = 1 by decide, show (0 : ZMod 6) - 1 = 5 by decide]; omega)
  · -- Direction `k = 1`: `T_L = Δ(q)` and `T_R = ∇(q)`
    have hr' := hr
    simp only [RhombIn, show (1 : ZMod 6) + 1 = 2 by decide,
      show (1 : ZMod 6) - 1 = 0 by decide] at hr'
    have hL := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hr'.1 hr'.2.2.2 hr'.2.1
    have hR := exists_dual_down_tri hI hJ hK hcI hcJ hcK g hr'.1 hr'.2.2.1 hr'.2.1
    have hg1 := g.2.1 q 1 hr
    simp only [slack, show (1 : ZMod 6) + 1 = 2 by decide,
      show (1 : ZMod 6) - 1 = 0 by decide] at hg1
    refine hstrip q 1 _ _ (-slack g.1 q 1).toNat
      hL.1 hL.2.2 (by simpa [show (1 : ZMod 6) - 1 = 0 by decide] using hL.2.1)
      hR.1 hR.2.2 (by simpa [show (1 : ZMod 6) + 1 = 2 by decide] using hR.2.1) ?_
    rw [show (1 : ZMod 6) + 1 = 2 by decide]
    have hu2x : (u 2).1 = 1 := rfl
    have hu2y : (u 2).2 = 0 := rfl
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, hu2x, hu2y, slack,
      show (1 : ZMod 6) + 1 = 2 by decide, show (1 : ZMod 6) - 1 = 0 by decide]; omega)
  · -- Direction `k = 2`: `T_L = ∇(q)` and `T_R = Δ(q + u 3)`
    have hr' := hr
    simp only [RhombIn, show (2 : ZMod 6) + 1 = 3 by decide,
      show (2 : ZMod 6) - 1 = 1 by decide] at hr'
    have hq3_0 : (q + u 3) + u 0 = q := by ext <;> simp [u_zero, u_three]
    have hq3_1 : (q + u 3) + u 1 = q + u 2 := by ext <;> simp [u_one, u_two, u_three]
    have hL := exists_dual_down_tri hI hJ hK hcI hcJ hcK g hr'.1 hr'.2.1 hr'.2.2.2
    have hR := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hr'.2.2.1 (hq3_0.symm ▸ hr'.1) (hq3_1.symm ▸ hr'.2.1)
    rw [hq3_0, hq3_1] at hR
    have hg2 := g.2.1 q 2 hr
    simp only [slack, show (2 : ZMod 6) + 1 = 3 by decide,
      show (2 : ZMod 6) - 1 = 1 by decide] at hg2
    refine hstrip q 2 _ _ (-slack g.1 q 2).toNat
      hL.1 hL.2.1 (by simpa [show (2 : ZMod 6) - 1 = 1 by decide] using hL.2.2)
      hR.2.1 hR.2.2 (by simpa [show (2 : ZMod 6) + 1 = 3 by decide] using hR.1) ?_
    rw [show (2 : ZMod 6) + 1 = 3 by decide]
    have hu3x : (u 3).1 = 0 := rfl
    have hu3y : (u 3).2 = -1 := rfl
    ext <;> (simp only [Prod.fst_add, Prod.snd_add, hu3x, hu3y, slack,
      show (2 : ZMod 6) + 1 = 3 by decide, show (2 : ZMod 6) - 1 = 1 by decide]; omega)

/-- `extractH0Fn` is a valid integer hive on `Tri m` (by strip telescoping along `u (k - 1)`). -/
private lemma isIntHive_extractH0Fn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) {h : Vtx → ℤ} (hh : IsIntHive (r + m) h)
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h p (dirZMod d) = 0) :
    IsIntHive m (extractH0Fn hI hJ hK hcI hcJ hcK P h) := by
  set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
  change IsHiveOver m (extractH0Fn hI hJ hK hcI hcJ hcK P h)
  rw [isHiveOver_iff_three]
  -- Helper: prove `0 ≤ slack h₀ s k` from `qR, qL` with `qL = qR + d • u (k - 1)`
  have hstrip : ∀ (s : Vtx) (k : ZMod 6) (qR qL : Vtx) (d : ℕ),
      InRegion r m g.1 qR s → InRegion r m g.1 qR (s + u k) → InRegion r m g.1 qR (s + u (k + 1)) →
      InRegion r m g.1 qL s → InRegion r m g.1 qL (s + u k) → InRegion r m g.1 qL (s + u (k - 1)) →
      qL = qR + ((d : ℤ) * (u (k - 1)).1, (d : ℤ) * (u (k - 1)).2) →
      0 ≤ slack (extractH0Fn hI hJ hK hcI hcJ hcK P h) s k := by
    intro s k qR qL d hRs hRk hR1 hLs hLk hLm hq_eq
    have htele := sum_slack_strip_left h (qR + s) k d
    have hvd : qR + s + ((d : ℤ) * (u (k - 1)).1, (d : ℤ) * (u (k - 1)).2) = qL + s := by
      rw [hq_eq]; abel
    rw [hvd] at htele
    have hterm1 : h (qR + s) - h (qR + s + u (k + 1)) =
        extractH0Fn hI hJ hK hcI hcJ hcK P h s -
          extractH0Fn hI hJ hK hcI hcJ hcK P h (s + u (k + 1)) := by
      have e1 := extract_add_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat hRs
      have e2 := extract_add_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat hR1
      rw [← add_assoc] at e2; linarith
    have hterm2 : h (qL + s + u k) - h (qL + s + u (k - 1)) =
        extractH0Fn hI hJ hK hcI hcJ hcK P h (s + u k) -
          extractH0Fn hI hJ hK hcI hcJ hcK P h (s + u (k - 1)) := by
      have e1 := extract_add_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat hLk
      have e2 := extract_add_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat hLm
      rw [← add_assoc] at e1 e2; linarith
    have hsl_eq : slack (extractH0Fn hI hJ hK hcI hcJ hcK P h) s k =
        ∑ j ∈ range (d + 1),
          slack h (qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2)) k := by
      rw [htele, hterm1, hterm2]; simp [slack]; ring
    rw [hsl_eq]
    refine sum_nonneg fun j hj => ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hqj : qR + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) ∈ Tri r := by
      have := cone_point_mem_tri hRs.1 hLs.1 (d := k - 1) (a := d) (c := 0)
        (by simpa using hq_eq) hjle (le_refl 0)
      simpa using this
    have hv_tri : ∀ (x y : Vtx), x ∈ Tri r → y ∈ Tri m → x + y ∈ Tri (r + m) := by
      intro x y hx hy
      rcases hx with ⟨a1, a2, a3⟩; rcases hy with ⟨b1, b2, b3⟩
      exact ⟨by simp; omega, by simp; omega, by simp; omega⟩
    have hp0 : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) ∈ Tri (r + m) := by
      have : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) =
          (qR + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2)) + s := by abel
      rw [this]; exact hv_tri _ _ hqj hRs.2.1
    have hpk : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) + u k ∈ Tri (r + m) := by
      have : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) + u k =
          (qR + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2)) + (s + u k) := by abel
      rw [this]; exact hv_tri _ _ hqj hRk.2.1
    have hpm : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) + u (k - 1) ∈ Tri (r + m) := by
      by_cases hjd : j < d
      · have hqj1 : qR + (((j + 1 : ℕ) : ℤ) * (u (k - 1)).1,
            ((j + 1 : ℕ) : ℤ) * (u (k - 1)).2) ∈ Tri r := by
          have := cone_point_mem_tri hRs.1 hLs.1 (d := k - 1) (a := d) (c := 0)
            (by simpa using hq_eq) hjd (le_refl 0)
          simpa using this
        have : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) + u (k - 1) =
            (qR + (((j + 1 : ℕ) : ℤ) * (u (k - 1)).1,
              ((j + 1 : ℕ) : ℤ) * (u (k - 1)).2)) + s := by
          ext <;> (simp; ring)
        rw [this]; exact hv_tri _ _ hqj1 hRs.2.1
      · have hjeq : j = d := by omega
        rw [hjeq]
        have : qR + s + ((d : ℤ) * (u (k - 1)).1, (d : ℤ) * (u (k - 1)).2) + u (k - 1) =
            qL + (s + u (k - 1)) := by rw [hq_eq]; abel
        rw [this]; exact hv_tri _ _ hLs.1 hLm.2.1
    have hp1 : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) + u (k + 1) ∈ Tri (r + m) := by
      by_cases hj0 : j = 0
      · rw [hj0]
        have : qR + s + (((0 : ℕ) : ℤ) * (u (k - 1)).1, ((0 : ℕ) : ℤ) * (u (k - 1)).2) + u (k + 1) =
            qR + (s + u (k + 1)) := by ext <;> (simp; ring)
        rw [this]; exact hv_tri _ _ hRs.1 hR1.2.1
      · have hqjm : qR + (((j - 1 : ℕ) : ℤ) * (u (k - 1)).1,
            ((j - 1 : ℕ) : ℤ) * (u (k - 1)).2) ∈ Tri r := by
          have := cone_point_mem_tri hRs.1 hLs.1 (d := k - 1) (a := d) (c := 0) (a' := j - 1)
            (by simpa using hq_eq) (by omega) (le_refl 0)
          simpa using this
        have hu : u (k - 1) + u (k + 1) = u k := by
          rcases direction_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have h1 := congrArg Prod.fst hu; have h2 := congrArg Prod.snd hu
        simp only [Prod.fst_add, Prod.snd_add] at h1 h2
        have : qR + s + ((j : ℤ) * (u (k - 1)).1, (j : ℤ) * (u (k - 1)).2) + u (k + 1) =
            (qR + (((j - 1 : ℕ) : ℤ) * (u (k - 1)).1,
              ((j - 1 : ℕ) : ℤ) * (u (k - 1)).2)) + (s + u k) := by
          have hj1 : 1 ≤ j := by omega
          ext <;> (simp only [Prod.fst_add, Prod.snd_add, Nat.cast_sub hj1, Nat.cast_one]; linarith)
        rw [this]; exact hv_tri _ _ hqjm hRk.2.1
    exact hh _ k ⟨hp0, hpk, hp1, hpm⟩
  -- For any `s, k` and `qR, qL` in `InRegion` on the two triangles of `(s, k)`:
  -- `legendrePair (u k) qR = legendrePair (u k) qL` and `legendrePair (u (k + 1)) qL ≤ legendrePair (u (k + 1)) qR`.
  have hrel : ∀ (s : Vtx) (k : ZMod 6) (qR qL : Vtx),
      InRegion r m g.1 qR s → InRegion r m g.1 qR (s + u k) → InRegion r m g.1 qR (s + u (k + 1)) →
      InRegion r m g.1 qL s → InRegion r m g.1 qL (s + u k) → InRegion r m g.1 qL (s + u (k - 1)) →
      legendrePair (u k) qR = legendrePair (u k) qL ∧
        legendrePair (u (k + 1)) qL ≤ legendrePair (u (k + 1)) qR := by
    intro s k qR qL hRs hRk hR1 hLs hLk hLm
    have i1 := hRs.2.2 qL hLs.1; have i2 := hLs.2.2 qR hRs.1
    have i3 := hRk.2.2 qL hLk.1; have i4 := hLk.2.2 qR hRk.1
    have i5 := hR1.2.2 qL hLs.1
    rw [legendrePair_add_left, legendrePair_add_left] at i3 i4 i5
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun s hr => ?_, fun s hr => ?_, fun s hr => ?_⟩
  · -- Direction `k = 0`: `T_R = Δ(s)`, `T_L = ∇(s + u 5)`
    have hr' := hr
    simp only [RhombIn, show (0 : ZMod 6) + 1 = 1 by decide,
      show (0 : ZMod 6) - 1 = 5 by decide] at hr'
    obtain ⟨qR, _, hRs, hRk, hR1⟩ := exists_lift_up_tri_zero g.2.1 hr'.1 hr'.2.1 hr'.2.2.1
    have hs5_2 : (s + u 5) + u 2 = s := by ext <;> simp [u_two, u_five]
    have hs5_1 : (s + u 5) + u 1 = s + u 0 := by ext <;> simp [u_zero, u_one, u_five]
    obtain ⟨qL, _, hLm, hLs, hLk⟩ :=
      exists_lift_down_tri_zero g.2.1 hr'.2.2.2 (hs5_2.symm ▸ hr'.1) (hs5_1.symm ▸ hr'.2.1)
    rw [hs5_2] at hLs; rw [hs5_1] at hLk
    have hR1' : InRegion r m g.1 qR (s + u ((0 : ZMod 6) + 1)) := by
      simpa [show (0 : ZMod 6) + 1 = 1 by decide] using hR1
    have hLm' : InRegion r m g.1 qL (s + u ((0 : ZMod 6) - 1)) := by
      simpa [show (0 : ZMod 6) - 1 = 5 by decide] using hLm
    have ⟨heq, hle⟩ := hrel s 0 qR qL hRs hRk hR1' hLs hLk hLm'
    simp only [show (0 : ZMod 6) + 1 = 1 by decide, legendrePair, u_zero, u_one] at heq hle
    refine hstrip s 0 qR qL (qR.1 - qL.1).toNat hRs hRk hR1' hLs hLk hLm' ?_
    rw [show ((0 : ZMod 6) - 1) = 5 by decide]
    ext <;> (simp [u_five]; omega)
  · -- Direction `k = 1`: `T_R = ∇(s)`, `T_L = Δ(s)`
    have hr' := hr
    simp only [RhombIn, show (1 : ZMod 6) + 1 = 2 by decide,
      show (1 : ZMod 6) - 1 = 0 by decide] at hr'
    obtain ⟨qR, _, hRs, hR1, hRk⟩ := exists_lift_down_tri_zero g.2.1 hr'.1 hr'.2.2.1 hr'.2.1
    obtain ⟨qL, _, hLs, hLm, hLk⟩ := exists_lift_up_tri_zero g.2.1 hr'.1 hr'.2.2.2 hr'.2.1
    have hR1' : InRegion r m g.1 qR (s + u ((1 : ZMod 6) + 1)) := by
      simpa [show (1 : ZMod 6) + 1 = 2 by decide] using hR1
    have hLm' : InRegion r m g.1 qL (s + u ((1 : ZMod 6) - 1)) := by
      simpa [show (1 : ZMod 6) - 1 = 0 by decide] using hLm
    have ⟨heq, hle⟩ := hrel s 1 qR qL hRs hRk hR1' hLs hLk hLm'
    simp only [show (1 : ZMod 6) + 1 = 2 by decide, legendrePair, u_one, u_two] at heq hle
    refine hstrip s 1 qR qL (qL.2 - qR.2).toNat hRs hRk hR1' hLs hLk hLm' ?_
    rw [show ((1 : ZMod 6) - 1) = 0 by decide]
    ext <;> (simp [u_zero]; omega)
  · -- Direction `k = 2`: `T_R = Δ(s + u 3)`, `T_L = ∇(s)`
    have hr' := hr
    simp only [RhombIn, show (2 : ZMod 6) + 1 = 3 by decide,
      show (2 : ZMod 6) - 1 = 1 by decide] at hr'
    have hs3_0 : (s + u 3) + u 0 = s := by ext <;> simp [u_zero, u_three]
    have hs3_1 : (s + u 3) + u 1 = s + u 2 := by ext <;> simp [u_one, u_two, u_three]
    obtain ⟨qR, _, hR1, hRs, hRk⟩ :=
      exists_lift_up_tri_zero g.2.1 hr'.2.2.1 (hs3_0.symm ▸ hr'.1) (hs3_1.symm ▸ hr'.2.1)
    rw [hs3_0] at hRs; rw [hs3_1] at hRk
    obtain ⟨qL, _, hLs, hLk, hLm⟩ := exists_lift_down_tri_zero g.2.1 hr'.1 hr'.2.1 hr'.2.2.2
    have hR1' : InRegion r m g.1 qR (s + u ((2 : ZMod 6) + 1)) := by
      simpa [show (2 : ZMod 6) + 1 = 3 by decide] using hR1
    have hLm' : InRegion r m g.1 qL (s + u ((2 : ZMod 6) - 1)) := by
      simpa [show (2 : ZMod 6) - 1 = 1 by decide] using hLm
    have ⟨heq, hle⟩ := hrel s 2 qR qL hRs hRk hR1' hLs hLk hLm'
    simp only [show (2 : ZMod 6) + 1 = 3 by decide, legendrePair, u_two, u_three] at heq hle
    refine hstrip s 2 qR qL (qL.2 - qR.2).toNat hRs hRk hR1' hLs hLk hLm' ?_
    rw [show ((2 : ZMod 6) - 1) = 1 by decide]
    ext <;> (simp [u_one]; omega)

/-- Boundary values of `extractH1Fn` match `(μ₁, ν₁, lam₁)`. -/
private lemma hasBoundary_extractH1Fn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K)
    {μ ν lam μ₁ ν₁ lam₁ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (h : IntHive (r + m) μ ν lam)
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h.1 p (dirZMod d) = 0) :
    HasBoundary r (fun i => (lam₁.rowLen i : ℤ)) (fun i => (μ₁.rowLen i : ℤ))
      (fun i => (ν₁.rowLen i : ℤ)) (extractH1Fn hI hJ hK hcI hcJ hcK P h.1) := by
  set h₁ := extractH1Fn hI hJ hK hcI hcJ hcK P h.1
  have h00 : h₁ (0, 0) = 0 := by
    have hv : ((0 : ℤ), (0 : ℤ)) ∈ Tri r := ⟨le_rfl, le_rfl, Nat.cast_nonneg _⟩
    simp [h₁, extractH1Fn, hv]
  have hleft_step : ∀ a : Fin r,
      h₁ (0, ((a.val + 1 : ℕ) : ℤ)) - h₁ (0, (a.val : ℤ)) = (ν₁.rowLen a.val : ℤ) := by
    intro a
    set t := J.orderEmbOfFin hcJ a
    have ht_mem : t ∈ J := orderEmbOfFin_mem J hcJ a
    have ht_lt : t < r + m := mem_range.mp (hJ ht_mem)
    obtain ⟨hlt, hemb⟩ := orderEmbOfFin_card_filter_lt hcJ ht_mem
    have hcard_a : (J.filter (· < t)).card = a.val := by
      exact congrArg Fin.val ((J.orderEmbOfFin hcJ).injective hemb)
    have hv0 : ((0 : ℤ), (t : ℤ)) ∈ Tri (r + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
    have hv1 : ((0 : ℤ), ((t + 1 : ℕ) : ℤ)) ∈ Tri (r + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
    have hin0 := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv0
    have hin1 := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv1
    have hp1_0 : pi1 P (0, (t : ℤ)) = (0, (a.val : ℤ)) := by
      rw [pi1_left_bdry P ht_lt.le, hcard_a]
    have hp1_1 : pi1 P (0, ((t + 1 : ℕ) : ℤ)) = (0, (a.val : ℤ)) + u 0 := by
      rw [pi1_left_bdry P (by omega), card_filter_lt_succ, hcard_a]
      ext <;> simp [ht_mem, u_zero]
    have hp0_eq : pi0 P (0, ((t + 1 : ℕ) : ℤ)) = pi0 P (0, (t : ℤ)) := by
      simp only [pi0, hv0, hv1, ite_true, hp1_0, hp1_1]
      ext <;> (simp [u_zero]; try ring)
    rw [hp1_0] at hin0; rw [hp1_1, hp0_eq] at hin1
    have hst := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat hin0 hin1
    have hs0 : (0, (a.val : ℤ)) + pi0 P (0, (t : ℤ)) = (0, (t : ℤ)) := by
      rw [← hp1_0]; simp only [pi0, hv0, ite_true, add_sub_cancel]
    have hs1 : (0, (a.val : ℤ)) + u 0 + pi0 P (0, (t : ℤ)) = (0, ((t + 1 : ℕ) : ℤ)) := by
      rw [← hp1_1, ← hp0_eq]; simp only [pi0, hv1, ite_true, add_sub_cancel]
    have hpt : (0, (a.val : ℤ)) + u 0 = (0, ((a.val + 1 : ℕ) : ℤ)) := by ext <;> simp [u_zero]
    rw [hs0, hs1, hpt] at hst
    rw [hst, h.2.2.left _ (by omega), h.2.2.left _ ht_lt.le, sum_range_succ, add_sub_cancel_left,
      hν₁ a]
  have hdiag_step : ∀ a : Fin r,
      h₁ (((a.val + 1 : ℕ) : ℤ), ((a.val + 1 : ℕ) : ℤ)) - h₁ ((a.val : ℤ), (a.val : ℤ)) =
        (lam₁.rowLen a.val : ℤ) := by
    intro a
    set t := K.orderEmbOfFin hcK a
    have ht_mem : t ∈ K := orderEmbOfFin_mem K hcK a
    have ht_lt : t < r + m := mem_range.mp (hK ht_mem)
    obtain ⟨hlt, hemb⟩ := orderEmbOfFin_card_filter_lt hcK ht_mem
    have hcard_a : (K.filter (· < t)).card = a.val :=
      congrArg Fin.val ((K.orderEmbOfFin hcK).injective hemb)
    have hv0 : ((t : ℤ), (t : ℤ)) ∈ Tri (r + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
    have hv1 : (((t + 1 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) ∈ Tri (r + m) :=
      ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
    have hin0 := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv0
    have hin1 := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv1
    have hp1_0 : pi1 P ((t : ℤ), (t : ℤ)) = ((a.val : ℤ), (a.val : ℤ)) := by
      rw [pi1_diag_bdry P ht_lt.le, hcard_a]
    have hp1_1 : pi1 P (((t + 1 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) = ((a.val : ℤ), (a.val : ℤ)) + u 1 := by
      rw [pi1_diag_bdry P (by omega), card_filter_lt_succ, hcard_a]
      ext <;> simp [ht_mem, u_one]
    have hp0_eq : pi0 P (((t + 1 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) = pi0 P ((t : ℤ), (t : ℤ)) := by
      simp only [pi0, hv0, hv1, ite_true, hp1_0, hp1_1]
      ext <;> (simp [u_one]; try ring)
    rw [hp1_0] at hin0; rw [hp1_1, hp0_eq] at hin1
    have hst := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat hin0 hin1
    have hs0 : ((a.val : ℤ), (a.val : ℤ)) + pi0 P ((t : ℤ), (t : ℤ)) = ((t : ℤ), (t : ℤ)) := by
      rw [← hp1_0]; simp only [pi0, hv0, ite_true, add_sub_cancel]
    have hs1 : ((a.val : ℤ), (a.val : ℤ)) + u 1 + pi0 P ((t : ℤ), (t : ℤ)) =
        (((t + 1 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ)) := by
      rw [← hp1_1, ← hp0_eq]; simp only [pi0, hv1, ite_true, add_sub_cancel]
    have hpt : ((a.val : ℤ), (a.val : ℤ)) + u 1 =
        (((a.val + 1 : ℕ) : ℤ), ((a.val + 1 : ℕ) : ℤ)) := by ext <;> simp [u_one]
    rw [hs0, hs1, hpt] at hst
    rw [hst, h.2.2.diag _ (by omega), h.2.2.diag _ ht_lt.le, sum_range_succ, add_sub_cancel_left,
      hlam₁ a]
  have hbot_step : ∀ a : Fin r,
      h₁ (((a.val + 1 : ℕ) : ℤ), (r : ℤ)) - h₁ ((a.val : ℤ), (r : ℤ)) = (μ₁.rowLen a.val : ℤ) := by
    intro a
    set t := I.orderEmbOfFin hcI a
    have ht_mem : t ∈ I := orderEmbOfFin_mem I hcI a
    have ht_lt : t < r + m := mem_range.mp (hI ht_mem)
    obtain ⟨hlt, hemb⟩ := orderEmbOfFin_card_filter_lt hcI ht_mem
    have hcard_a : (I.filter (· < t)).card = a.val :=
      congrArg Fin.val ((I.orderEmbOfFin hcI).injective hemb)
    have hv0 : ((t : ℤ), ((r + m : ℕ) : ℤ)) ∈ Tri (r + m) := ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
    have hv1 : (((t + 1 : ℕ) : ℤ), ((r + m : ℕ) : ℤ)) ∈ Tri (r + m) :=
      ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
    have hin0 := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv0
    have hin1 := convexHiveOfPuzzle_inRegion hI hJ hK hcI hcJ hcK P hv1
    have hp1_0 : pi1 P ((t : ℤ), ((r + m : ℕ) : ℤ)) = ((a.val : ℤ), (r : ℤ)) := by
      rw [pi1_bottom_bdry hJ hcJ P ht_lt.le, hcard_a]
    have hp1_1 : pi1 P (((t + 1 : ℕ) : ℤ), ((r + m : ℕ) : ℤ)) = ((a.val : ℤ), (r : ℤ)) + u 2 := by
      rw [pi1_bottom_bdry hJ hcJ P (by omega), card_filter_lt_succ, hcard_a]
      ext <;> simp [ht_mem, u_two]
    have hp0_eq : pi0 P (((t + 1 : ℕ) : ℤ), ((r + m : ℕ) : ℤ)) =
        pi0 P ((t : ℤ), ((r + m : ℕ) : ℤ)) := by
      simp only [pi0, hv0, hv1, ite_true, hp1_0, hp1_1]
      ext <;> (simp [u_two]; try ring)
    rw [hp1_0] at hin0; rw [hp1_1, hp0_eq] at hin1
    have hst := extractH1Fn_step_inRegion hI hJ hK hcI hcJ hcK P hflat hin0 hin1
    have hs0 : ((a.val : ℤ), (r : ℤ)) + pi0 P ((t : ℤ), ((r + m : ℕ) : ℤ)) =
        ((t : ℤ), ((r + m : ℕ) : ℤ)) := by
      rw [← hp1_0]; simp only [pi0, hv0, ite_true, add_sub_cancel]
    have hs1 : ((a.val : ℤ), (r : ℤ)) + u 2 + pi0 P ((t : ℤ), ((r + m : ℕ) : ℤ)) =
        (((t + 1 : ℕ) : ℤ), ((r + m : ℕ) : ℤ)) := by
      rw [← hp1_1, ← hp0_eq]; simp only [pi0, hv1, ite_true, add_sub_cancel]
    have hpt : ((a.val : ℤ), (r : ℤ)) + u 2 = (((a.val + 1 : ℕ) : ℤ), (r : ℤ)) := by
      ext <;> simp [u_two]
    rw [hs0, hs1, hpt] at hst
    rw [hst, h.2.2.bottom _ (by omega), h.2.2.bottom _ ht_lt.le, sum_range_succ, hμ₁ a]; ring
  have hleft_all : ∀ i ≤ r, h₁ (0, (i : ℤ)) = ∑ p ∈ range i, (ν₁.rowLen p : ℤ) := by
    intro i hi
    induction i with
    | zero => simpa using h00
    | succ i ih =>
      have := hleft_step ⟨i, hi⟩
      rw [sum_range_succ, ← ih (by omega)]; linarith
  refine { left := hleft_all, diag := ?_, bottom := ?_, off_tri := fun v hv => by simp [h₁, extractH1Fn, hv] }
  · intro i hi
    induction i with
    | zero => simpa using h00
    | succ i ih =>
      have := hdiag_step ⟨i, hi⟩
      rw [sum_range_succ, ← ih (by omega)]; linarith
  · intro j hj
    induction j with
    | zero => simpa using hleft_all r le_rfl
    | succ j ih =>
      have := hbot_step ⟨j, hj⟩
      have hprev := ih (by omega)
      rw [sum_range_succ]; linarith

/-- Boundary values of `extractH0Fn` match `(μ₀, ν₀, lam₀)`, by `h = h₁ ∘ pi1 + h₀ ∘ pi0` and
`hasBoundary_extractH1Fn`. -/
private lemma hasBoundary_extractH0Fn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (h : IntHive (r + m) μ ν lam)
    (hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h.1 p (dirZMod d) = 0) :
    HasBoundary m (fun i => (lam₀.rowLen i : ℤ)) (fun i => (μ₀.rowLen i : ℤ))
      (fun i => (ν₀.rowLen i : ℤ)) (extractH0Fn hI hJ hK hcI hcJ hcK P h.1) := by
  set h₁ := extractH1Fn hI hJ hK hcI hcJ hcK P h.1
  set h₀ := extractH0Fn hI hJ hK hcI hcJ hcK P h.1
  have hb₁ := hasBoundary_extractH1Fn hI hJ hK hcI hcJ hcK P hμ₁ hν₁ hlam₁ h hflat
  have hcomp : ∀ v ∈ Tri (r + m), h.1 v = h₁ (pi1 P v) + h₀ (pi0 P v) := by
    intro v hv
    have := congrFun (extract_compose_eq hI hJ hK hcI hcJ hcK P hflat h.2.2.off_tri) v
    simpa [composeFn, hv] using this.symm
  -- Helper: for any `b ≤ m` and `S ⊆ range (r + m)` with `#(range (r+m) \ S) = m`,
  -- there exists `t ≤ r + m` with `#((range (r+m) \ S).filter (· < t)) = b`.
  have hex_t : ∀ {S : Finset ℕ}, S ⊆ range (r + m) → (range (r + m) \ S).card = m →
      ∀ b ≤ m, ∃ t ≤ r + m, ((range (r + m) \ S).filter (· < t)).card = b := by
    intro S hS hcS b hb
    by_cases hbm : b < m
    · set t := (range (r + m) \ S).orderEmbOfFin hcS ⟨b, hbm⟩
      have ht_mem : t ∈ range (r + m) \ S := orderEmbOfFin_mem _ hcS ⟨b, hbm⟩
      obtain ⟨_, hemb⟩ := orderEmbOfFin_card_filter_lt hcS ht_mem
      have hcard := congrArg Fin.val (((range (r + m) \ S).orderEmbOfFin hcS).injective hemb)
      exact ⟨t, (mem_range.mp (mem_sdiff.mp ht_mem).1).le, hcard⟩
    · have hbeq : b = m := by omega
      rw [hbeq]
      refine ⟨r + m, le_rfl, ?_⟩
      have : (range (r + m) \ S).filter (· < r + m) = range (r + m) \ S := by
        ext x; simp only [mem_filter, mem_sdiff, mem_range]
        exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
      rw [this, hcS]
  refine { left := ?_, diag := ?_, bottom := ?_, off_tri := fun v hv => by simp [h₀, extractH0Fn, hv] }
  · intro b hb
    obtain ⟨t, ht, hcard⟩ := hex_t hJ hcJ₀ b hb
    have hv : ((0 : ℤ), (t : ℤ)) ∈ Tri (r + m) := ⟨le_rfl, Nat.cast_nonneg _, by omega⟩
    have hc := hcomp _ hv
    have hp1 := pi1_left_bdry P ht
    have hp0 : pi0 P ((0 : ℤ), (t : ℤ)) = ((0 : ℤ), (b : ℤ)) := by
      simp only [pi0, hv, ite_true, hp1, Prod.mk_sub_mk, sub_zero]
      have := card_filter_add_sdiff hJ ht
      ext <;> (simp; try omega)
    rw [hp1, hp0, h.2.2.left _ ht] at hc
    have hb1' := hb₁.left _ ((card_filter_le J (· < t)).trans hcJ.le)
    rw [show h₁ (0, ((J.filter (· < t)).card : ℤ)) = _ from hb1'] at hc
    rw [sum_range_rowLen_sub hcJ hν₁] at hc
    have hsum := sum_filter_add_sdiff hJ ht (fun s => (ν.rowLen s : ℤ))
    have hsub0 := sum_range_rowLen_sub hcJ₀ hν₀ (t := t)
    rw [hcard] at hsub0
    linarith
  · intro b hb
    obtain ⟨t, ht, hcard⟩ := hex_t hK hcK₀ b hb
    have hv : ((t : ℤ), (t : ℤ)) ∈ Tri (r + m) := ⟨Nat.cast_nonneg _, le_rfl, by omega⟩
    have hc := hcomp _ hv
    have hp1 := pi1_diag_bdry P ht
    have hp0 : pi0 P ((t : ℤ), (t : ℤ)) = ((b : ℤ), (b : ℤ)) := by
      simp only [pi0, hv, ite_true, hp1, Prod.mk_sub_mk]
      have := card_filter_add_sdiff hK ht
      ext <;> (simp; try omega)
    rw [hp1, hp0, h.2.2.diag _ ht] at hc
    have hb1' := hb₁.diag _ ((card_filter_le K (· < t)).trans hcK.le)
    rw [show h₁ (((K.filter (· < t)).card : ℤ), ((K.filter (· < t)).card : ℤ)) = _ from hb1'] at hc
    rw [sum_range_rowLen_sub hcK hlam₁] at hc
    have hsum := sum_filter_add_sdiff hK ht (fun s => (lam.rowLen s : ℤ))
    have hsub0 := sum_range_rowLen_sub hcK₀ hlam₀ (t := t)
    rw [hcard] at hsub0
    linarith
  · intro b hb
    obtain ⟨t, ht, hcard⟩ := hex_t hI hcI₀ b hb
    have hv : ((t : ℤ), ((r + m : ℕ) : ℤ)) ∈ Tri (r + m) := ⟨Nat.cast_nonneg _, by omega, le_rfl⟩
    have hc := hcomp _ hv
    have hp1 := pi1_bottom_bdry hJ hcJ P ht
    have hp0 : pi0 P ((t : ℤ), ((r + m : ℕ) : ℤ)) = ((b : ℤ), (m : ℤ)) := by
      simp only [pi0, hv, ite_true, hp1, Prod.mk_sub_mk]
      have := card_filter_add_sdiff hI ht
      ext <;> (simp; try omega)
    rw [hp1, hp0, h.2.2.bottom _ ht] at hc
    have hb1' := hb₁.bottom _ ((card_filter_le I (· < t)).trans hcI.le)
    rw [show h₁ (((I.filter (· < t)).card : ℤ), (r : ℤ)) = _ from hb1'] at hc
    have hJall : J.filter (· < r + m) = J := by
      ext a; simp only [mem_filter]; exact ⟨fun h => h.1, fun ha => ⟨ha, mem_range.mp (hJ ha)⟩⟩
    have hJ0all : (range (r + m) \ J).filter (· < r + m) = range (r + m) \ J := by
      ext a; simp only [mem_filter, mem_sdiff, mem_range]
      exact ⟨fun h => h.1, fun ha => ⟨ha, ha.1⟩⟩
    have hnu1 : ∑ p ∈ range r, (ν₁.rowLen p : ℤ) = ∑ s ∈ J.filter (· < r + m), (ν.rowLen s : ℤ) := by
      have := sum_range_rowLen_sub hcJ hν₁ (t := r + m)
      rwa [show (J.filter (· < r + m)).card = r by rw [hJall, hcJ]] at this
    have hnu0 : ∑ p ∈ range m, (ν₀.rowLen p : ℤ) =
        ∑ s ∈ (range (r + m) \ J).filter (· < r + m), (ν.rowLen s : ℤ) := by
      have := sum_range_rowLen_sub hcJ₀ hν₀ (t := r + m)
      rwa [show ((range (r + m) \ J).filter (· < r + m)).card = m by rw [hJ0all, hcJ₀]] at this
    rw [hnu1, sum_range_rowLen_sub hcI hμ₁] at hc
    have hsJ := sum_filter_add_sdiff hJ (le_refl (r + m)) (fun s => (ν.rowLen s : ℤ))
    have hsI := sum_filter_add_sdiff hI ht (fun s => (μ.rowLen s : ℤ))
    have hsub0 := sum_range_rowLen_sub hcI₀ hμ₀ (t := t)
    rw [hcard] at hsub0
    linarith

/-- Inverse extraction map: given a tight hive `h ∈ IntHive (r + m) μ ν lam`, returns the pair
`(h₁, h₀) ∈ IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀`. -/
def extractHive {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (htight : ∑ q ∈ I, (μ.rowLen q : ℤ) + ∑ p ∈ J, (ν.rowLen p : ℤ) =
      ∑ i ∈ K, (lam.rowLen i : ℤ))
    (h : IntHive (r + m) μ ν lam) :
    IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀ := by
  have hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
      P.edge p d = .ten → slack h.1 p (dirZMod d) = 0 := fun p d hr hten =>
    flat_of_puzzle_tight hI hJ hK P h.2.1 h.2.2 htight.symm hten
  exact (⟨extractH1Fn hI hJ hK hcI hcJ hcK P h.1,
          isIntHive_extractH1Fn hI hJ hK hcI hcJ hcK P h.2.1 hflat,
          hasBoundary_extractH1Fn hI hJ hK hcI hcJ hcK P hμ₁ hν₁ hlam₁ h hflat⟩,
         ⟨extractH0Fn hI hJ hK hcI hcJ hcK P h.1,
          isIntHive_extractH0Fn hI hJ hK hcI hcJ hcK P h.2.1 hflat,
          hasBoundary_extractH0Fn hI hJ hK hcI hcJ hcK P hμ₁ hν₁ hlam₁
            hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ h hflat⟩)

/-! ### 5. Bijection and King–Tollu–Toumazet essential-Horn factorization -/

/-- Explicit bijection `IntHive (r + m) μ ν lam ≃ IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀`
on a tight essential Horn face, mediated by the unique rigid puzzle `P`. -/
def intHiveEquivProdOfEssentialHorn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (P : Puzzle (r + m) I J K) (hno : ¬ P.HasGentleLoop)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (htight : ∑ q ∈ I, (μ.rowLen q : ℤ) + ∑ p ∈ J, (ν.rowLen p : ℤ) =
      ∑ i ∈ K, (lam.rowLen i : ℤ)) :
    IntHive (r + m) μ ν lam ≃ IntHive r μ₁ ν₁ lam₁ × IntHive m μ₀ ν₀ lam₀ where
  toFun := extractHive hI hJ hK hcI hcJ hcK P hμ₁ hν₁ hlam₁ hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ htight
  invFun := fun p =>
    composeHive hI hJ hK hcI hcJ hcK P hno hμ₁ hν₁ hlam₁ hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ p.1 p.2
  left_inv := fun h => by
    apply Subtype.ext
    have hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
        P.edge p d = .ten → slack h.1 p (dirZMod d) = 0 := fun p d hr hten =>
      flat_of_puzzle_tight hI hJ hK P h.2.1 h.2.2 htight.symm hten
    exact extract_compose_eq hI hJ hK hcI hcJ hcK P hflat h.2.2.off_tri
  right_inv := fun ⟨h₁, h₀⟩ => by
    set g := convexHiveOfPuzzle hI hJ hK hcI hcJ hcK P
    set hc := composeHive hI hJ hK hcI hcJ hcK P hno hμ₁ hν₁ hlam₁
      hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ h₁ h₀
    have hflat : ∀ p (d : Fin 3), RhombIn (r + m) p (dirZMod d) →
        P.edge p d = .ten → slack hc.1 p (dirZMod d) = 0 := fun p d hr hten =>
      flat_of_puzzle_tight hI hJ hK P hc.2.1 hc.2.2 htight.symm hten
    -- First show `extractH1Fn hc.1 = h₁.1`:
    have heq1 : extractH1Fn hI hJ hK hcI hcJ hcK P hc.1 = h₁.1 := by
      have hdh : ∀ q (d : Fin 3), EdgeIn r q d →
          dh1 hI hJ hK hcI hcJ hcK P hc.1 q d = h₁.1 (q + u (dirZMod d)) - h₁.1 q := by
        intro q d hed
        -- Pick an `s` with both `q` and `q + u (dirZMod d)` in `InRegion`.
        have hex : ∃ s : Vtx, InRegion r m g.1 q s ∧ InRegion r m g.1 (q + u (dirZMod d)) s := by
          match d with
          | ⟨0, _⟩ =>
            have hq1 : q + u 1 ∈ Tri r := by
              rcases hed.1 with ⟨a1, a2, a3⟩; rcases hed.2 with ⟨b1, b2, b3⟩
              simp [Tri, dirZMod, u_zero, u_one] at b1 b2 b3 ⊢; omega
            have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hed.1 hed.2 hq1
            exact ⟨_, hdu.1, hdu.2.1⟩
          | ⟨1, _⟩ =>
            have hq0 : q + u 0 ∈ Tri r := by
              rcases hed.1 with ⟨a1, a2, a3⟩; rcases hed.2 with ⟨b1, b2, b3⟩
              simp [Tri, dirZMod, u_zero, u_one] at b1 b2 b3 ⊢; omega
            have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hed.1 hq0 hed.2
            exact ⟨_, hdu.1, hdu.2.2⟩
          | ⟨2, _⟩ =>
            have hq0 : q - u 0 ∈ Tri r := by
              rcases hed.1 with ⟨a1, a2, a3⟩; rcases hed.2 with ⟨b1, b2, b3⟩
              simp [Tri, dirZMod, u_zero, u_two] at b1 b2 b3 ⊢; omega
            have h00 : (q - u 0) + u 0 = q := sub_add_cancel q (u 0)
            have h01 : (q - u 0) + u 1 = q + u 2 := by ext <;> (simp [u_zero, u_one, u_two]; try ring)
            have hdu := exists_dual_up_tri hI hJ hK hcI hcJ hcK g hq0
              (h00.symm ▸ hed.1) (h01.symm ▸ hed.2)
            rw [h00, h01] at hdu
            exact ⟨_, hdu.2.1, hdu.2.2⟩
        obtain ⟨s, ha, hb⟩ := hex
        rw [dh1_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat d ha hb]
        obtain ⟨va, hpa1, hpa0⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P ha
        obtain ⟨vb, hpb1, hpb0⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P hb
        change composeFn P h₁.1 h₀.1 (q + u (dirZMod d) + s) - composeFn P h₁.1 h₀.1 (q + s) = _
        simp only [composeFn, va, vb, ite_true, hpa1, hpa0, hpb1, hpb0]; ring
      funext q
      by_cases hq : q ∈ Tri r
      · rcases q with ⟨qx, qy⟩
        rcases hq with ⟨hq1, hq2, hq3⟩
        have hq' : (qx, qy) ∈ Tri r := ⟨hq1, hq2, hq3⟩
        simp only [extractH1Fn, hq', ite_true]
        have hx : ((qx.toNat : ℕ) : ℤ) = qx := Int.toNat_of_nonneg hq1
        have hy : ((qy.toNat : ℕ) : ℤ) = qy := Int.toNat_of_nonneg (hq1.trans hq2)
        have hs1 : ∑ j ∈ range qy.toNat, dh1 hI hJ hK hcI hcJ hcK P hc.1 (0, (j : ℤ)) 0 =
            h₁.1 (0, qy) - h₁.1 (0, 0) := by
          have hsum := Finset.sum_range_sub (fun j : ℕ => h₁.1 (0, (j : ℤ))) qy.toNat
          rw [hy, Nat.cast_zero] at hsum
          rw [← hsum]
          refine sum_congr rfl fun j hj => ?_
          have hjlt : j < qy.toNat := mem_range.mp hj
          have hed : EdgeIn r (0, (j : ℤ)) 0 := by rw [edgeIn_zero_iff]; omega
          have hpt : ((0 : ℤ), (j : ℤ)) + u (dirZMod 0) = ((0 : ℤ), ((j + 1 : ℕ) : ℤ)) := by
            ext <;> simp [dirZMod, u_zero]
          rw [hdh _ 0 hed, hpt]
        have hs2 : ∑ i ∈ range qx.toNat, dh1 hI hJ hK hcI hcJ hcK P hc.1 ((i : ℤ), qy) 2 =
            h₁.1 (qx, qy) - h₁.1 (0, qy) := by
          have hsum := Finset.sum_range_sub (fun i : ℕ => h₁.1 ((i : ℤ), qy)) qx.toNat
          rw [hx, Nat.cast_zero] at hsum
          rw [← hsum]
          refine sum_congr rfl fun i hi => ?_
          have hilt : i < qx.toNat := mem_range.mp hi
          have hed : EdgeIn r ((i : ℤ), qy) 2 := by rw [edgeIn_two_iff]; omega
          have hpt : ((i : ℤ), qy) + u (dirZMod 2) = (((i + 1 : ℕ) : ℤ), qy) := by
            ext <;> simp [dirZMod, u_two]
          rw [hdh _ 2 hed, hpt]
        have h1_0 : h₁.1 (0, 0) = 0 := by
          have := h₁.2.2.left 0 (Nat.zero_le r); simpa using this
        rw [hs1, hs2, h1_0]; ring
      · simp only [extractH1Fn, hq, ite_false]
        exact (h₁.2.2.off_tri q hq).symm
    -- Next show `extractH0Fn hc.1 = h₀.1`:
    have heq0 : extractH0Fn hI hJ hK hcI hcJ hcK P hc.1 = h₀.1 := by
      funext s
      by_cases hs : s ∈ Tri m
      · obtain ⟨q, _, hin⟩ := exists_inRegion_of_s (r := r) (g := g.1) hs
        have heq := extract_add_eq_of_inRegion hI hJ hK hcI hcJ hcK P hflat hin
        obtain ⟨hv, hp1, hp0⟩ := pi1_pi0_of_inRegion hI hJ hK hcI hcJ hcK P hin
        have hcv : hc.1 (q + s) = h₁.1 q + h₀.1 s := by
          change composeFn P h₁.1 h₀.1 (q + s) = _
          simp only [composeFn, hv, ite_true, hp1, hp0]
        rw [heq1, hcv] at heq
        linarith
      · simp only [extractH0Fn, hs, dite_false]
        exact (h₀.2.2.off_tri s hs).symm
    exact Prod.ext (Subtype.ext heq1) (Subtype.ext heq0)

/-- **King–Tollu–Toumazet essential-Horn factorization (JCTA 116, 2009, Theorem 1.4):**
for `n = r + m`, an essential Horn triple `I, J, K ⊆ range n` of cardinality `r`, and
partitions `μ, ν, lam` of length `≤ n` tight on `(I, J, K)`,
`lrCoeff μ ν lam = lrCoeff μ₁ ν₁ lam₁ * lrCoeff μ₀ ν₀ lam₀`. -/
theorem lrCoeff_eq_mul_of_essential_horn {r m : ℕ} {I J K : Finset ℕ}
    (hI : I ⊆ range (r + m)) (hJ : J ⊆ range (r + m)) (hK : K ⊆ range (r + m))
    (hcI : I.card = r) (hcJ : J.card = r) (hcK : K.card = r)
    (hess : lrCoeff (hornPart I) (hornPart J) (hornPart K) = 1)
    {μ ν lam μ₁ ν₁ lam₁ μ₀ ν₀ lam₀ : YoungDiagram}
    (hμ : μ.length ≤ r + m) (hν : ν.length ≤ r + m) (hlam : lam.length ≤ r + m)
    (hμ₁_len : μ₁.length ≤ r) (hν₁_len : ν₁.length ≤ r) (hlam₁_len : lam₁.length ≤ r)
    (hμ₀_len : μ₀.length ≤ m) (hν₀_len : ν₀.length ≤ m) (hlam₀_len : lam₀.length ≤ m)
    (hμ₁ : ∀ a : Fin r, μ₁.rowLen a.val = μ.rowLen (I.orderEmbOfFin hcI a))
    (hν₁ : ∀ a : Fin r, ν₁.rowLen a.val = ν.rowLen (J.orderEmbOfFin hcJ a))
    (hlam₁ : ∀ a : Fin r, lam₁.rowLen a.val = lam.rowLen (K.orderEmbOfFin hcK a))
    (hcI₀ : (range (r + m) \ I).card = m)
    (hcJ₀ : (range (r + m) \ J).card = m)
    (hcK₀ : (range (r + m) \ K).card = m)
    (hμ₀ : ∀ b : Fin m, μ₀.rowLen b.val = μ.rowLen ((range (r + m) \ I).orderEmbOfFin hcI₀ b))
    (hν₀ : ∀ b : Fin m, ν₀.rowLen b.val = ν.rowLen ((range (r + m) \ J).orderEmbOfFin hcJ₀ b))
    (hlam₀ : ∀ b : Fin m, lam₀.rowLen b.val = lam.rowLen ((range (r + m) \ K).orderEmbOfFin hcK₀ b))
    (htight : ∑ q ∈ I, (μ.rowLen q : ℤ) + ∑ p ∈ J, (ν.rowLen p : ℤ) =
      ∑ i ∈ K, (lam.rowLen i : ℤ)) :
    lrCoeff μ ν lam = lrCoeff μ₁ ν₁ lam₁ * lrCoeff μ₀ ν₀ lam₀ := by
  obtain ⟨⟨⟨P⟩, hP_uniq⟩⟩ :=
    (lrCoeff_hornPart_eq_one_iff_unique_puzzle hI hJ hK hcI hcJ hcK).mp hess
  have hno : ¬ P.HasGentleLoop := P.no_gentle_loop_of_rigid hP_uniq
  let e := intHiveEquivProdOfEssentialHorn hI hJ hK hcI hcJ hcK P hno
    hμ₁ hν₁ hlam₁ hcI₀ hcJ₀ hcK₀ hμ₀ hν₀ hlam₀ htight
  have : Finite (IntHive (r + m) μ ν lam) := finite_intHive (r + m) μ ν lam
  have : Finite (IntHive r μ₁ ν₁ lam₁) := finite_intHive r μ₁ ν₁ lam₁
  have : Finite (IntHive m μ₀ ν₀ lam₀) := finite_intHive m μ₀ ν₀ lam₀
  rw [lrCoeff_eq_card_intHive hμ hν hlam,
      lrCoeff_eq_card_intHive hμ₁_len hν₁_len hlam₁_len,
      lrCoeff_eq_card_intHive hμ₀_len hν₀_len hlam₀_len]
  have hcard : Nat.card (IntHive (r + m) μ ν lam) =
      Nat.card (IntHive r μ₁ ν₁ lam₁) * Nat.card (IntHive m μ₀ ν₀ lam₀) := by
    rw [Nat.card_congr e, Nat.card_prod]
  exact_mod_cast hcard

end Hive
