import StanleyConj.HiveFlatspaces

/-!
# Buch's Proposition 1: flatspaces of hives with regular boundary and no increasable subsets

This module proves Proposition 1 of Anders Buch's exposition of Knutson–Tao saturation:

* A. S. Buch, *The saturation conjecture (after A. Knutson and T. Tao)*, Enseign. Math. 46 (2000),
  43–60, `arXiv:math/9810180` (§2, Properties 1–5 and Proposition 1).

## Main declarations

* `Hive.FlatHex`: the 6-inequality discrete convex hexagon describing a flatspace of a hive on
  `TriGrid.Tri n`.
* `Hive.zeroSet_eq_flatHex`: for any nonpositive hive `f ≤ 0` on `Tri n`, its zero set is a
  `FlatHex`.
* `Hive.isIncreasable_int_of_hex`: the interior of a hexagonal flatspace (all 6 side lengths ≥ 1)
  is increasable (Buch Property 5).
* `Hive.smallFlatspaces_of_no_increasable`: Buch's Proposition 1 — a rational hive with regular
  boundary and no increasable subset satisfies `SmallFlatspaces n h`.
-/

noncomputable section

open scoped Classical
open Finset TriGrid

namespace Hive

/-! ### Order-3 rotational symmetry of `Tri n` -/

/-- The order-3 counterclockwise rotation `ρ(j, i) = (i - j, n - j)` of `Tri n`. -/
def rotVtx (n : ℕ) (v : Vtx) : Vtx := (v.2 - v.1, (n : ℤ) - v.1)

/-- `rotVtx n` maps `Tri n` into `Tri n`. -/
theorem rotVtx_mem_tri {n : ℕ} {v : Vtx} (hv : v ∈ Tri n) : rotVtx n v ∈ Tri n := by
  rcases hv with ⟨h1, h2, h3⟩
  dsimp [rotVtx, Tri]
  exact ⟨by omega, by omega, by omega⟩

/-- `rotVtx n` maps `Inner n` into `Inner n`. -/
theorem rotVtx_mem_inner {n : ℕ} {v : Vtx} (hv : v ∈ Inner n) : rotVtx n v ∈ Inner n := by
  rcases hv with ⟨h1, h2, h3⟩
  dsimp [rotVtx, TriGrid.Inner]
  exact ⟨by omega, by omega, by omega⟩

/-- `rotVtx n` has order 3. -/
theorem rotVtx_iter3 (n : ℕ) (v : Vtx) : rotVtx n (rotVtx n (rotVtx n v)) = v := by
  rcases v with ⟨j, i⟩
  dsimp [rotVtx]; ext <;> omega

/-- Inverse of `rotVtx n` is `rotVtx n ∘ rotVtx n`. -/
def rotVtxInv (n : ℕ) (v : Vtx) : Vtx := rotVtx n (rotVtx n v)

/-- `rotVtxInv n` is a right inverse of `rotVtx n`. -/
theorem rotVtx_rotVtxInv (n : ℕ) (v : Vtx) : rotVtx n (rotVtxInv n v) = v :=
  rotVtx_iter3 n v

/-- `rotVtxInv n` is a left inverse of `rotVtx n`. -/
theorem rotVtxInv_rotVtx (n : ℕ) (v : Vtx) : rotVtxInv n (rotVtx n v) = v :=
  rotVtx_iter3 n v

private theorem zmod6_cases_local (k : ZMod 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem rotVtx_add_u (n : ℕ) (q : Vtx) (m : ZMod 6) :
    rotVtx n (q + u m) = rotVtx n q + u (m + 2) := by
  rcases q with ⟨j, i⟩
  rcases zmod6_cases_local m with rfl | rfl | rfl | rfl | rfl | rfl
  · change rotVtx n ((j, i) + u 0) = rotVtx n (j, i) + u 2; dsimp [rotVtx, u]; ext <;> omega
  · change rotVtx n ((j, i) + u 1) = rotVtx n (j, i) + u 3; dsimp [rotVtx, u]; ext <;> omega
  · change rotVtx n ((j, i) + u 2) = rotVtx n (j, i) + u 4; dsimp [rotVtx, u]; ext <;> omega
  · change rotVtx n ((j, i) + u 3) = rotVtx n (j, i) + u 5; dsimp [rotVtx, u]; ext <;> omega
  · change rotVtx n ((j, i) + u 4) = rotVtx n (j, i) + u 0; dsimp [rotVtx, u]; ext <;> omega
  · change rotVtx n ((j, i) + u 5) = rotVtx n (j, i) + u 1; dsimp [rotVtx, u]; ext <;> omega

/-- Action of `rotVtx n` on rhombus slacks: rotates direction `k` by `+2` in `ZMod 6`. -/
theorem slack_comp_rotVtx (n : ℕ) (h : Vtx → ℚ) (p : Vtx) (k : ZMod 6) :
    slack (h ∘ rotVtx n) p k = slack h (rotVtx n p) (k + 2) := by
  dsimp [slack, Function.comp]
  rw [rotVtx_add_u n p k, rotVtx_add_u n p (k + 1), rotVtx_add_u n p (k - 1)]
  have e1 : k + 1 + 2 = k + 2 + 1 := by ring
  have e2 : k - 1 + 2 = k + 2 - 1 := by ring
  rw [e1, e2]

/-- Action of `rotVtx n` on `RhombIn`. -/
theorem rhombIn_rotVtx {n : ℕ} {p : Vtx} {k : ZMod 6} (hR : RhombIn n p k) :
    RhombIn n (rotVtx n p) (k + 2) := by
  rcases hR with ⟨h0, h1, h2, h3⟩
  have e1 : k + 1 + 2 = k + 2 + 1 := by ring
  have e2 : k - 1 + 2 = k + 2 - 1 := by ring
  refine ⟨rotVtx_mem_tri h0, ?_, ?_, ?_⟩
  · rw [← rotVtx_add_u]; exact rotVtx_mem_tri h1
  · rw [← e1, ← rotVtx_add_u]; exact rotVtx_mem_tri h2
  · rw [← e2, ← rotVtx_add_u]; exact rotVtx_mem_tri h3

/-- `rotVtx n` preserves `IsHive n`. -/
theorem isHive_comp_rotVtx {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h) :
    IsHive n (h ∘ rotVtx n) := fun p k hR => by
  rw [slack_comp_rotVtx]
  exact hh _ _ (rhombIn_rotVtx hR)

/-- `rotVtx n` preserves `IsRegularBdry n`. -/
theorem isRegularBdry_comp_rotVtx {n : ℕ} {h : Vtx → ℚ} (hr : IsRegularBdry n h) :
    IsRegularBdry n (h ∘ rotVtx n) := by
  rcases hr with ⟨hL, hB, hD⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi0 hin
    dsimp [Function.comp, rotVtx]
    simpa [sub_zero] using hB i hi0 hin
  · intro j hj0 hjn
    dsimp [Function.comp, rotVtx]
    have hD' := hD ((n : ℤ) - j) (by omega) (by omega)
    have e1 : (n : ℤ) - (j + 1) = (n : ℤ) - j - 1 := by omega
    have e2 : (n : ℤ) - (j - 1) = (n : ℤ) - j + 1 := by omega
    rw [e1, e2]; linarith
  · intro i hi0 hin
    dsimp [Function.comp, rotVtx]
    have hL' := hL ((n : ℤ) - i) (by omega) (by omega)
    have e0 : i + 1 - (i + 1) = 0 := by omega
    have e1 : i - i = 0 := by omega
    have e2 : i - 1 - (i - 1) = 0 := by omega
    have e3 : (n : ℤ) - (i + 1) = (n : ℤ) - i - 1 := by omega
    have e4 : (n : ℤ) - (i - 1) = (n : ℤ) - i + 1 := by omega
    rw [e0, e1, e2, e3, e4]; linarith

/-- Pullback of an increasable subset under `rotVtx n`. -/
theorem isIncreasable_of_comp_rotVtx {n : ℕ} {h : Vtx → ℚ} {U : Set Vtx}
    (hU : IsIncreasable n (h ∘ rotVtx n) U) :
    IsIncreasable n h (rotVtx n '' U) := by
  rcases hU with ⟨⟨v₀, hv₀⟩, hsub, hflat⟩
  refine ⟨⟨rotVtx n v₀, ⟨v₀, hv₀, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩; exact rotVtx_mem_inner (hsub hv)
  · intro p k ⟨hR, hsl⟩
    have hR' : RhombIn n (rotVtxInv n p) (k - 2) := by
      have h1 := rhombIn_rotVtx (rhombIn_rotVtx hR)
      have ek : k + 2 + 2 = k - 2 := by
        have h4 : (2 : ZMod 6) + 2 = -2 := rfl
        rw [add_assoc, h4, sub_eq_add_neg]
      rwa [ek] at h1
    have hf' : Flat n (h ∘ rotVtx n) (rotVtxInv n p) (k - 2) := by
      refine ⟨hR', ?_⟩
      rw [slack_comp_rotVtx, rotVtx_rotVtxInv]
      have ek : k - 2 + 2 = k := by ring
      rw [ek]; exact hsl
    have hge := hflat _ _ hf'
    have hind : ∀ w, indFn (rotVtx n '' U) (rotVtx n w) = indFn U w := by
      intro w; dsimp [indFn]
      have hiff : rotVtx n w ∈ rotVtx n '' U ↔ w ∈ U := by
        constructor
        · rintro ⟨u, hu, heq⟩
          have heqw := congrArg (rotVtxInv n) heq
          rw [rotVtxInv_rotVtx, rotVtxInv_rotVtx] at heqw
          exact heqw ▸ hu
        · exact fun hw => ⟨w, hw, rfl⟩
      simp [hiff]
    have hseq : slack (indFn (rotVtx n '' U)) p k =
        slack (indFn U) (rotVtxInv n p) (k - 2) := by
      have h1 := slack_comp_rotVtx n (indFn (rotVtx n '' U)) (rotVtxInv n p) (k - 2)
      rw [rotVtx_rotVtxInv, show k - 2 + 2 = k by ring] at h1
      rw [← h1]
      simp [slack, Function.comp, hind]
    rw [hseq]; exact hge

/-! ### 1D segment lemmas for nonpositive hives -/

/-- If `f` is a nonpositive hive on `Tri n` and `f(x, y₁) = f(x, y₂) = 0`, then `f(x, y) = 0` for
all `y₁ ≤ y ≤ y₂`. -/
private theorem zero_segment_u0 {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (hle : ∀ v ∈ Tri n, f v ≤ 0) {x y₁ y₂ : ℤ}
    (hx : 0 ≤ x) (hxy : x ≤ y₁) (hy : y₁ ≤ y₂) (hy2n : y₂ ≤ n)
    (h1 : f (x, y₁) = 0) (h2 : f (x, y₂) = 0) :
    ∀ y : ℤ, y₁ ≤ y → y ≤ y₂ → f (x, y) = 0 := by
  obtain ⟨L, hL⟩ : ∃ L : ℕ, y₂ - y₁ = L := ⟨(y₂ - y₁).toNat, by omega⟩
  have hall : ∀ k : ℕ, k ≤ L → f (x, y₁ + k) = 0 := by
    by_contra hbad
    push Not at hbad
    rcases hbad with ⟨k, hkL, hne⟩
    have hneg : f (x, y₁ + k) < 0 :=
      lt_of_le_of_ne (hle _ ⟨hx, by omega, by omega⟩) hne
    -- Average slope on [0, k] is < 0, while average slope on [k, L] is > 0, contradicting concavity
    have hconc : ∀ m : ℕ, 1 ≤ m → m < L →
        f (x, y₁ + m + 1) - f (x, y₁ + m) ≤ f (x, y₁ + m) - f (x, y₁ + m - 1) := by
      intro m hm1 hmL
      have := hive_concave_u0 hf x (y₁ + m) hx (by omega) (by omega)
      exact this
    have hmono : ∀ a b : ℕ, a ≤ b → b < L →
        f (x, y₁ + b + 1) - f (x, y₁ + b) ≤ f (x, y₁ + a + 1) - f (x, y₁ + a) := by
      intro a b hab hbL
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
      | succ m ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hprev := ih (by omega) (by omega)
          have hc := hconc (m + 1) (by omega) hbL
          have e1 : y₁ + ((m + 1 : ℕ) : ℤ) - 1 = y₁ + m := by push_cast; omega
          rw [e1] at hc
          have e2 : y₁ + (m : ℤ) + 1 = y₁ + ((m + 1 : ℕ) : ℤ) := by push_cast; omega
          rw [e2] at hprev
          exact hc.trans hprev
    have hk0 : 0 < k := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · simp [h1] at hneg
      · exact hpos
    have hkL' : k < L := by
      rcases eq_or_lt_of_le hkL with rfl | hlt
      · have e : y₁ + (k : ℤ) = y₂ := by omega
        rw [e, h2] at hneg; exact (lt_irrefl _ hneg).elim
      · exact hlt
    -- Let d = f(x, y₁ + k) - f(x, y₁ + k - 1).
    -- Telescope on [0, k]: f(x, y₁ + k) - f(x, y₁) ≥ k * d, so d < 0.
    -- Telescope on [k, L]: f(x, y₁ + L) - f(x, y₁ + k) ≤ (L - k) * d, so d > 0, a contradiction.
    let d : ℚ := f (x, y₁ + k) - f (x, y₁ + k - 1)
    have hleft : ∀ r : ℕ, r ≤ k →
        (r : ℚ) * d ≤ f (x, y₁ + r) - f (x, y₁) := by
      intro r; induction r with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep := hmono m (k - 1) (by omega) (by omega)
        have e1 : y₁ + ((k - 1 : ℕ) : ℤ) + 1 = y₁ + k := by omega
        have e2 : y₁ + ((k - 1 : ℕ) : ℤ) = y₁ + k - 1 := by omega
        have e3 : y₁ + ((m + 1 : ℕ) : ℤ) = y₁ + m + 1 := by push_cast; ring
        rw [e1, e2] at hstep; rw [e3]
        push_cast; linarith
    have hright : ∀ r : ℕ, k + r ≤ L →
        f (x, y₁ + (k + r : ℕ)) - f (x, y₁ + k) ≤ (r : ℚ) * d := by
      intro r; induction r with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hstep := hmono (k - 1) (k + m) (by omega) (by omega)
        have e1 : y₁ + ((k - 1 : ℕ) : ℤ) + 1 = y₁ + k := by omega
        have e2 : y₁ + ((k - 1 : ℕ) : ℤ) = y₁ + k - 1 := by omega
        have e3 : y₁ + ((k + (m + 1) : ℕ) : ℤ) = y₁ + ((k + m : ℕ) : ℤ) + 1 := by push_cast; ring
        rw [e1, e2] at hstep; rw [e3]
        rw [Nat.cast_succ]; linarith
    have hl := hleft k le_rfl
    have hr := hright (L - k) (by omega)
    have eL : y₁ + ((k + (L - k) : ℕ) : ℤ) = y₂ := by omega
    rw [eL, h2] at hr
    rw [h1, sub_zero] at hl
    have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk0
    have hLk_pos : (0 : ℚ) < ((L - k : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have hd_neg : d < 0 := by nlinarith
    have hd_pos : 0 < d := by nlinarith
    linarith
  intro y hy1 hy2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, y - y₁ = k := ⟨(y - y₁).toNat, by omega⟩
  have ey : y = y₁ + k := by omega
  rw [ey]; exact hall k (by omega)

/-- 1D zero-segment lemma along `u 2 = (1, 0)`. -/
private theorem zero_segment_u2 {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (hle : ∀ v ∈ Tri n, f v ≤ 0) {x₁ x₂ y : ℤ}
    (hx1 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hxy : x₂ ≤ y) (hyn : y ≤ n)
    (h1 : f (x₁, y) = 0) (h2 : f (x₂, y) = 0) :
    ∀ x : ℤ, x₁ ≤ x → x ≤ x₂ → f (x, y) = 0 := by
  -- The rotation `rotVtx` maps direction `u 0` to `u 2`, so `zero_segment_u0` applies to
  -- `f ∘ rotVtx`.
  let g := f ∘ rotVtx n
  have hg : IsHive n g := isHive_comp_rotVtx hf
  have hgle : ∀ v ∈ Tri n, g v ≤ 0 := fun v hv => hle _ (rotVtx_mem_tri hv)
  -- Since `rotVtx n (j', i') = (i' - j', n - j')`, the point `(x, y)` is the image of
  -- `j' = n - y`, `i' = n - y + x`.
  have hseg := zero_segment_u0 hg hgle (x := (n : ℤ) - y)
    (y₁ := (n : ℤ) - y + x₁) (y₂ := (n : ℤ) - y + x₂)
    (by omega) (by omega) (by omega) (by omega)
    (by dsimp [g, Function.comp, rotVtx]; convert h1 using 2; ext <;> omega)
    (by dsimp [g, Function.comp, rotVtx]; convert h2 using 2; ext <;> omega)
  intro x hx1' hx2'
  have hz := hseg ((n : ℤ) - y + x) (by omega) (by omega)
  dsimp [g, Function.comp, rotVtx] at hz
  convert hz using 2; ext <;> omega

/-- 1D zero-segment lemma along `u 1 = (1, 1)`. -/
private theorem zero_segment_u1 {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (hle : ∀ v ∈ Tri n, f v ≤ 0) {d x₁ x₂ : ℤ}
    (hd : 0 ≤ d) (hx1 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hxn : x₂ + d ≤ n)
    (h1 : f (x₁, x₁ + d) = 0) (h2 : f (x₂, x₂ + d) = 0) :
    ∀ x : ℤ, x₁ ≤ x → x ≤ x₂ → f (x, x + d) = 0 := by
  -- `rotVtx n (j', i') = (i' - j', n - j')`: we want `i' - j' = x` and `n - j' = x + d`,
  -- i.e. `j' = n - d - x`, `i' = n - d` (a horizontal `u 2` segment).
  let g := f ∘ rotVtx n
  have hg : IsHive n g := isHive_comp_rotVtx hf
  have hgle : ∀ v ∈ Tri n, g v ≤ 0 := fun v hv => hle _ (rotVtx_mem_tri hv)
  have hseg := zero_segment_u2 hg hgle (x₁ := (n : ℤ) - d - x₂) (x₂ := (n : ℤ) - d - x₁)
    (y := (n : ℤ) - d) (by omega) (by omega) (by omega) (by omega)
    (by dsimp [g, Function.comp, rotVtx]; convert h2 using 2; ext <;> omega)
    (by dsimp [g, Function.comp, rotVtx]; convert h1 using 2; ext <;> omega)
  intro x hx1' hx2'
  have hz := hseg ((n : ℤ) - d - x) (by omega) (by omega)
  dsimp [g, Function.comp, rotVtx] at hz
  convert hz using 2; ext <;> omega

/-! ### Discrete convex hexagons (`FlatHex`) and `zeroSet_eq_flatHex` -/

/-- A discrete convex hexagon inside `Tri n` bounded by the 6 grid inequalities
`x₀ ≤ v.1 ≤ x₁`, `y₀ ≤ v.2 ≤ y₁`, `d₀ ≤ v.2 - v.1 ≤ d₁` with all 6 vertices in `Tri n`. -/
structure FlatHex (n : ℕ) where
  x₀ : ℤ
  x₁ : ℤ
  y₀ : ℤ
  y₁ : ℤ
  d₀ : ℤ
  d₁ : ℤ
  hx₀ : 0 ≤ x₀
  hd₀ : 0 ≤ d₀
  hy₁ : y₁ ≤ n
  hV1 : x₀ ≤ y₀ - d₀
  hV2 : y₀ - d₀ ≤ x₁
  hV3 : x₁ + d₀ ≤ y₁
  hV4 : y₁ - d₁ ≤ x₁
  hV5 : x₀ ≤ y₁ - d₁
  hV6 : y₀ ≤ x₀ + d₁

namespace FlatHex

variable {n : ℕ} (H : FlatHex n)

/-- The vertex set of a `FlatHex`. -/
def verts : Set Vtx :=
  {v | H.x₀ ≤ v.1 ∧ v.1 ≤ H.x₁ ∧ H.y₀ ≤ v.2 ∧ v.2 ≤ H.y₁ ∧
       H.d₀ ≤ v.2 - v.1 ∧ v.2 - v.1 ≤ H.d₁}

/-- Every vertex of a `FlatHex` lies in `Tri n`. -/
theorem verts_subset_tri : H.verts ⊆ Tri n := fun _ hv =>
  ⟨le_trans H.hx₀ hv.1, by linarith [H.hd₀, hv.2.2.2.2.1], le_trans hv.2.2.2.1 H.hy₁⟩

/-- The interior vertices of a `FlatHex` (all 6 inequalities strict). -/
def int : Set Vtx :=
  {v | H.x₀ < v.1 ∧ v.1 < H.x₁ ∧ H.y₀ < v.2 ∧ v.2 < H.y₁ ∧
       H.d₀ < v.2 - v.1 ∧ v.2 - v.1 < H.d₁}

/-- Every interior vertex of a `FlatHex` lies in `Inner n`. -/
theorem int_subset_inner : H.int ⊆ Inner n := fun _ hv =>
  ⟨lt_of_le_of_lt H.hx₀ hv.1, by linarith [H.hd₀, hv.2.2.2.2.1], lt_of_lt_of_le hv.2.2.2.1 H.hy₁⟩

/-- Every interior vertex lies in `H.verts`. -/
theorem int_subset_verts : H.int ⊆ H.verts := fun _ hv =>
  ⟨hv.1.le, hv.2.1.le, hv.2.2.1.le, hv.2.2.2.1.le, hv.2.2.2.2.1.le, hv.2.2.2.2.2.le⟩

/-- The 6 side lengths of `H` in cyclic counterclockwise order:
`la` (left vertical, `-u0`), `lb` (top horizontal, `+u2`), `lc` (top-right diagonal, `+u1`),
`ld` (right vertical, `+u0`), `le` (bottom horizontal, `-u2`), `lf` (bottom-left diagonal, `-u1`). -/
def la : ℤ := H.x₀ + H.d₁ - H.y₀
/-- The length of the side `v.2 = y₀`. -/
def lb : ℤ := H.y₀ - H.d₀ - H.x₀
/-- The length of the side `v.2 - v.1 = d₀`. -/
def lc : ℤ := H.x₁ - (H.y₀ - H.d₀)
/-- The length of the side `v.1 = x₁`. -/
def ld : ℤ := H.y₁ - (H.x₁ + H.d₀)
/-- The length of the side `v.2 = y₁`. -/
def le : ℤ := H.x₁ - (H.y₁ - H.d₁)
/-- The length of the side `v.2 - v.1 = d₁`. -/
def lf : ℤ := (H.y₁ - H.d₁) - H.x₀

/-- The side length `la` is nonnegative. -/
theorem la_nonneg : 0 ≤ H.la := by dsimp [la]; linarith [H.hV6]
/-- The side length `lb` is nonnegative. -/
theorem lb_nonneg : 0 ≤ H.lb := by dsimp [lb]; linarith [H.hV1]
/-- The side length `lc` is nonnegative. -/
theorem lc_nonneg : 0 ≤ H.lc := by dsimp [lc]; linarith [H.hV2]
/-- The side length `ld` is nonnegative. -/
theorem ld_nonneg : 0 ≤ H.ld := by dsimp [ld]; linarith [H.hV3]
/-- The side length `le` is nonnegative. -/
theorem le_nonneg : 0 ≤ H.le := by dsimp [le]; linarith [H.hV2, H.hV3, H.hV4, H.hV5, H.hV6]
/-- The side length `lf` is nonnegative. -/
theorem lf_nonneg : 0 ≤ H.lf := by dsimp [lf]; linarith [H.hV5]

/-- The left and right sides span the same range of the coordinate `v.2`. -/
theorem perim_y : H.la + H.lf = H.lc + H.ld := by dsimp [la, lf, lc, ld]; ring
/-- The top and bottom sides span the same range of the coordinate `v.1`. -/
theorem perim_x : H.lb + H.lc = H.le + H.lf := by dsimp [lb, lc, le, lf]; ring
/-- The two chains of sides from `d₀` to `d₁` span the same range of `v.2 - v.1`. -/
theorem perim_d : H.la + H.lb = H.ld + H.le := by dsimp [la, lb, ld, le]; ring

/-- The range of `v.2` has length `la + lf`. -/
theorem perim_y_eq : H.y₁ - H.y₀ = H.la + H.lf := by dsimp [la, lf]; ring
/-- The range of `v.1` has length `lb + lc`. -/
theorem perim_x_eq : H.x₁ - H.x₀ = H.lb + H.lc := by dsimp [lb, lc]; ring
/-- The range of `v.2 - v.1` has length `la + lb`. -/
theorem perim_d_eq : H.d₁ - H.d₀ = H.la + H.lb := by dsimp [la, lb]; ring

/-- Non-degeneracy: `H` contains at least one unit triangle (equivalently `x₀ < x₁`, `y₀ < y₁`,
`d₀ < d₁`). -/
def Nondeg : Prop := H.x₀ < H.x₁ ∧ H.y₀ < H.y₁ ∧ H.d₀ < H.d₁

/-- Every vertex of a non-degenerate `FlatHex` belongs to a unit triangle contained in `H.verts`. -/
theorem exists_unitTri_of_mem {H : FlatHex n} (hnd : H.Nondeg) {v : Vtx} (hv : v ∈ H.verts) :
    (∃ j₀ i₀ : ℤ, 0 ≤ j₀ ∧ j₀ ≤ i₀ ∧ i₀ < n ∧
      (j₀, i₀) ∈ H.verts ∧ (j₀, i₀ + 1) ∈ H.verts ∧ (j₀ + 1, i₀ + 1) ∈ H.verts ∧
      (v = (j₀, i₀) ∨ v = (j₀, i₀ + 1) ∨ v = (j₀ + 1, i₀ + 1))) ∨
    (∃ j₀ i₀ : ℤ, 0 ≤ j₀ ∧ j₀ < i₀ ∧ i₀ < n ∧
      (j₀, i₀) ∈ H.verts ∧ (j₀ + 1, i₀) ∈ H.verts ∧ (j₀ + 1, i₀ + 1) ∈ H.verts ∧
      (v = (j₀, i₀) ∨ v = (j₀ + 1, i₀) ∨ v = (j₀ + 1, i₀ + 1))) := by
  rcases v with ⟨j, i⟩
  rcases hv with ⟨hx0, hx1, hy0, hy1, hd0, hd1⟩
  rcases hnd with ⟨hxn, hyn, hdn⟩
  have hV1 := H.hV1; have hV2 := H.hV2; have hV3 := H.hV3
  have hV4 := H.hV4; have hV5 := H.hV5; have hV6 := H.hV6
  have hx0' := H.hx₀; have hd0' := H.hd₀; have hy1' := H.hy₁
  -- Try the 6 unit triangles incident to `(j, i)`.
  by_cases c1 : j < H.x₁ ∧ i < H.y₁ ∧ H.d₀ ≤ i - j ∧ i - j < H.d₁
  · left; exact ⟨j, i, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩
  by_cases c2 : j < H.x₁ ∧ H.y₀ < i ∧ H.d₀ < i - j ∧ i - j ≤ H.d₁
  · left; exact ⟨j, i - 1, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, Or.inr (Or.inl (by ext <;> omega))⟩
  by_cases c3 : H.x₀ < j ∧ H.y₀ < i ∧ H.d₀ ≤ i - j ∧ i - j < H.d₁
  · left; exact ⟨j - 1, i - 1, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, Or.inr (Or.inr (by ext <;> omega))⟩
  by_cases c4 : j < H.x₁ ∧ i < H.y₁ ∧ H.d₀ < i - j ∧ i - j ≤ H.d₁
  · right; exact ⟨j, i, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩
  by_cases c5 : H.x₀ < j ∧ i < H.y₁ ∧ H.d₀ ≤ i - j ∧ i - j < H.d₁
  · right; exact ⟨j - 1, i, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, Or.inr (Or.inl (by ext <;> omega))⟩
  · right
    have c6 : H.x₀ < j ∧ H.y₀ < i ∧ H.d₀ < i - j ∧ i - j ≤ H.d₁ := by omega
    exact ⟨j - 1, i - 1, by omega, by omega, by omega,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, Or.inr (Or.inr (by ext <;> omega))⟩

end FlatHex

/-- **Zero set of a nonpositive hive is a `FlatHex`**: for any rational hive `f ≤ 0` on `Tri n`
with nonempty zero set `Z = {v ∈ Tri n | f v = 0}`, there exists `H : FlatHex n` with
`H.verts = Z`. -/
theorem zeroSet_eq_flatHex {n : ℕ} {f : Vtx → ℚ} (hf : IsHive n f)
    (hle : ∀ v ∈ Tri n, f v ≤ 0) (hne : ∃ v ∈ Tri n, f v = 0) :
    ∃ H : FlatHex n, ∀ v : Vtx, v ∈ H.verts ↔ (v ∈ Tri n ∧ f v = 0) := by
  let Zf : Finset Vtx := (triFinset n).filter fun v => f v = 0
  have hZf_mem : ∀ v, v ∈ Zf ↔ (v ∈ Tri n ∧ f v = 0) := fun v => by
    simp [Zf, mem_triFinset]
  have hZf_ne : Zf.Nonempty := by
    rcases hne with ⟨v, hv, hfv⟩
    exact ⟨v, (hZf_mem v).mpr ⟨hv, hfv⟩⟩
  let x₀ := (Zf.image Prod.fst).min' (hZf_ne.image _)
  let x₁ := (Zf.image Prod.fst).max' (hZf_ne.image _)
  let y₀ := (Zf.image Prod.snd).min' (hZf_ne.image _)
  let y₁ := (Zf.image Prod.snd).max' (hZf_ne.image _)
  let d₀ := (Zf.image fun v : Vtx => v.2 - v.1).min' (hZf_ne.image _)
  let d₁ := (Zf.image fun v : Vtx => v.2 - v.1).max' (hZf_ne.image _)
  have hZ_bds : ∀ v ∈ Zf,
      x₀ ≤ v.1 ∧ v.1 ≤ x₁ ∧ y₀ ≤ v.2 ∧ v.2 ≤ y₁ ∧ d₀ ≤ v.2 - v.1 ∧ v.2 - v.1 ≤ d₁ := fun v hv =>
    ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv),
     Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv),
     Finset.min'_le _ _ (Finset.mem_image_of_mem _ hv),
     Finset.le_max' _ _ (Finset.mem_image_of_mem _ hv),
     Finset.min'_le _ _ (Finset.mem_image_of_mem (fun v : Vtx => v.2 - v.1) hv),
     Finset.le_max' _ _ (Finset.mem_image_of_mem (fun v : Vtx => v.2 - v.1) hv)⟩
  obtain ⟨px, hpx, hpx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hZf_ne.image Prod.fst))
  obtain ⟨qx, hqx, hqx_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hZf_ne.image Prod.fst))
  obtain ⟨py, hpy, hpy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hZf_ne.image Prod.snd))
  obtain ⟨qy, hqy, hqy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hZf_ne.image Prod.snd))
  obtain ⟨pd, hpd, hpd_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hZf_ne.image fun v : Vtx => v.2 - v.1))
  obtain ⟨qd, hqd, hqd_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hZf_ne.image fun v : Vtx => v.2 - v.1))
  have hpx_t := ((hZf_mem px).mp hpx).1; have hpx_z := ((hZf_mem px).mp hpx).2
  have hqx_t := ((hZf_mem qx).mp hqx).1; have hqx_z := ((hZf_mem qx).mp hqx).2
  have hpy_t := ((hZf_mem py).mp hpy).1; have hpy_z := ((hZf_mem py).mp hpy).2
  have hqy_t := ((hZf_mem qy).mp hqy).1; have hqy_z := ((hZf_mem qy).mp hqy).2
  have hpd_t := ((hZf_mem pd).mp hpd).1; have hpd_z := ((hZf_mem pd).mp hpd).2
  have hqd_t := ((hZf_mem qd).mp hqd).1; have hqd_z := ((hZf_mem qd).mp hqd).2
  have bpx := hZ_bds px hpx; have bqx := hZ_bds qx hqx
  have bpy := hZ_bds py hpy; have bqy := hZ_bds qy hqy
  have bpd := hZ_bds pd hpd; have bqd := hZ_bds qd hqd
  have hx₀_nn : 0 ≤ x₀ := by linarith [hpx_t.1, hpx_eq]
  have hd₀_nn : 0 ≤ d₀ := by linarith [hpd_t.2.1, hpd_eq]
  have hy₁_le : y₁ ≤ n := by linarith [hqy_t.2.2, hqy_eq]
  have hV1 : x₀ ≤ y₀ - d₀ := by linarith [bpy.1, bpy.2.2.2.2.1, hpy_eq]
  have hV2 : y₀ - d₀ ≤ x₁ := by linarith [bpd.2.1, bpd.2.2.1, hpd_eq]
  have hV3 : x₁ + d₀ ≤ y₁ := by linarith [bqx.2.2.2.1, bqx.2.2.2.2.1, hqx_eq]
  have hV4 : y₁ - d₁ ≤ x₁ := by linarith [bqy.2.1, bqy.2.2.2.2.2, hqy_eq]
  have hV5 : x₀ ≤ y₁ - d₁ := by linarith [bqd.1, bqd.2.2.2.1, hqd_eq]
  have hV6 : y₀ ≤ x₀ + d₁ := by linarith [bpx.2.2.1, bpx.2.2.2.2.2, hpx_eq]
  -- Helper: parallelogram closure on `Z` (Cases A, B, C)
  have hCaseA : ∀ u w : Vtx, u ∈ Tri n → w ∈ Tri n → f u = 0 → f w = 0 →
      u.1 ≤ w.1 → u.2 - u.1 ≤ w.2 - w.1 →
      f (u.1, w.2 - (w.1 - u.1)) = 0 ∧ f (w.1, u.2 + (w.1 - u.1)) = 0 := by
    intro u w ⟨hu1, hu2, hu3⟩ ⟨hw1, hw2, hw3⟩ hfu hfw h1 h2
    have hu : u ∈ Tri n := ⟨hu1, hu2, hu3⟩
    have hw : w ∈ Tri n := ⟨hw1, hw2, hw3⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, w.1 - u.1 = b := ⟨(w.1 - u.1).toNat, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (w.2 - u.2) - (w.1 - u.1) = a :=
      ⟨((w.2 - u.2) - (w.1 - u.1)).toNat, by omega⟩
    have hc1 : (u.1, u.2 + a) ∈ Tri n := ⟨hu1, by omega, by omega⟩
    have hc2 : (u.1 + b, u.2 + b) ∈ Tri n := ⟨by omega, by omega, by omega⟩
    have hpar := hive_parallelogram_u0_u1 hf (p := u) (a := a) (b := b) hu hc1 hc2
      (by convert hw using 1; ext <;> omega)
    have ew : (u.1 + (b : ℤ), u.2 + (a : ℤ) + (b : ℤ)) = w := by ext <;> omega
    rw [ew, hfu, hfw, add_zero] at hpar
    have hl1 := hle _ hc1; have hl2 := hle _ hc2
    have e1 : (u.1, w.2 - (w.1 - u.1)) = (u.1, u.2 + a) := by ext <;> omega
    have e2 : (w.1, u.2 + (w.1 - u.1)) = (u.1 + b, u.2 + b) := by ext <;> omega
    rw [e1, e2]; constructor <;> linarith
  have hCaseB : ∀ u w : Vtx, u ∈ Tri n → w ∈ Tri n → f u = 0 → f w = 0 →
      u.2 ≤ w.2 → w.2 - u.2 ≤ w.1 - u.1 →
      f (w.1 - (w.2 - u.2), u.2) = 0 ∧ f (u.1 + (w.2 - u.2), w.2) = 0 := by
    intro u w ⟨hu1, hu2, hu3⟩ ⟨hw1, hw2, hw3⟩ hfu hfw h1 h2
    have hu : u ∈ Tri n := ⟨hu1, hu2, hu3⟩
    have hw : w ∈ Tri n := ⟨hw1, hw2, hw3⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, w.2 - u.2 = b := ⟨(w.2 - u.2).toNat, by omega⟩
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (w.1 - u.1) - (w.2 - u.2) = a :=
      ⟨((w.1 - u.1) - (w.2 - u.2)).toNat, by omega⟩
    have hc1 : (u.1 + a, u.2) ∈ Tri n := ⟨by omega, by omega, hu3⟩
    have hc2 : (u.1 + b, u.2 + b) ∈ Tri n := ⟨by omega, by omega, by omega⟩
    have hpar := hive_parallelogram_u2_u1 hf (p := u) (a := a) (b := b) hu hc1 hc2
      (by convert hw using 1; ext <;> omega)
    have ew : (u.1 + (a : ℤ) + (b : ℤ), u.2 + (b : ℤ)) = w := by ext <;> omega
    rw [ew, hfu, hfw, add_zero] at hpar
    have hl1 := hle _ hc1; have hl2 := hle _ hc2
    have e1 : (w.1 - (w.2 - u.2), u.2) = (u.1 + a, u.2) := by ext <;> omega
    have e2 : (u.1 + (w.2 - u.2), w.2) = (u.1 + b, u.2 + b) := by ext <;> omega
    rw [e1, e2]; constructor <;> linarith
  have hCaseC : ∀ u w : Vtx, u ∈ Tri n → w ∈ Tri n → f u = 0 → f w = 0 →
      u.1 ≤ w.1 → w.2 ≤ u.2 →
      f (u.1, w.2) = 0 ∧ f (w.1, u.2) = 0 := by
    intro u w hu hw hfu hfw h1 h2
    obtain ⟨a, ha⟩ : ∃ a : ℕ, w.1 - u.1 = a := ⟨(w.1 - u.1).toNat, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b : ℕ, u.2 - w.2 = b := ⟨(u.2 - w.2).toNat, by omega⟩
    have hc1 : (u.1, w.2) ∈ Tri n := ⟨hu.1, by linarith [h1, hw.2.1], hw.2.2⟩
    have hc2 : (w.1, u.2) ∈ Tri n := ⟨hw.1, by linarith [hw.2.1, h2], hu.2.2⟩
    have hpar := hive_parallelogram_u2_u0 hf (p := (u.1, w.2)) (a := a) (b := b)
      hc1 (by convert hw using 1; ext <;> omega)
      (by convert hu using 1; ext <;> omega) (by convert hc2 using 1; ext <;> omega)
    have e1 : (u.1 + (a : ℤ), w.2) = w := by ext <;> omega
    have e2 : (u.1, w.2 + (b : ℤ)) = u := by ext <;> omega
    have e3 : (u.1 + (a : ℤ), w.2 + (b : ℤ)) = (w.1, u.2) := by ext <;> omega
    rw [e1, e2, e3, hfu, hfw, add_zero] at hpar
    have hl1 := hle _ hc1; have hl2 := hle _ hc2
    constructor <;> linarith
  -- Construct all 6 corners in `Z`:
  have hV2_t : (y₀ - d₀, y₀) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  have hV2_z : f (y₀ - d₀, y₀) = 0 := by
    have := (hCaseB py pd hpy_t hpd_t hpy_z hpd_z (by omega) (by omega)).1
    convert this using 2; ext <;> omega
  have hV5_t : (y₁ - d₁, y₁) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  have hV5_z : f (y₁ - d₁, y₁) = 0 := by
    have := (hCaseB qd qy hqd_t hqy_t hqd_z hqy_z (by omega) (by omega)).2
    convert this using 2; ext <;> omega
  have hV1_t : (x₀, y₀) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  have hV1_z : f (x₀, y₀) = 0 := by
    have := (hCaseC px (y₀ - d₀, y₀) hpx_t hV2_t hpx_z hV2_z (by omega) (by omega)).1
    convert this using 2; ext <;> omega
  have hV4_t : (x₁, y₁) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  have hV4_z : f (x₁, y₁) = 0 := by
    have := (hCaseC (y₁ - d₁, y₁) qx hV5_t hqx_t hV5_z hqx_z (by omega) (by omega)).2
    convert this using 2; ext <;> omega
  have hV6_t : (x₀, x₀ + d₁) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  have hV6_z : f (x₀, x₀ + d₁) = 0 := by
    have := (hCaseA px (y₁ - d₁, y₁) hpx_t hV5_t hpx_z hV5_z (by omega) (by omega)).1
    convert this using 2; ext <;> omega
  have hV3_t : (x₁, x₁ + d₀) ∈ Tri n := ⟨by omega, by omega, by omega⟩
  have hV3_z : f (x₁, x₁ + d₀) = 0 := by
    have := (hCaseA (y₀ - d₀, y₀) qx hV2_t hqx_t hV2_z hqx_z (by omega) (by omega)).2
    convert this using 2; ext <;> omega
  refine ⟨⟨x₀, x₁, y₀, y₁, d₀, d₁, hx₀_nn, hd₀_nn, hy₁_le, hV1, hV2, hV3, hV4, hV5, hV6⟩, ?_⟩
  intro ⟨j, i⟩
  constructor
  · rintro ⟨hj0, hj1, hi0, hi1, hdj0, hdj1⟩
    dsimp only at hj0 hj1 hi0 hi1 hdj0 hdj1
    have hv_tri : (j, i) ∈ Tri n := ⟨by omega, by omega, by omega⟩
    refine ⟨hv_tri, ?_⟩
    -- Bottom point in column `j`: `b_lo = max y₀ (j + d₀)`
    let b_lo := max y₀ (j + d₀)
    have hb_lo_z : f (j, b_lo) = 0 := by
      by_cases hle' : j ≤ y₀ - d₀
      · have eb : b_lo = y₀ := max_eq_left (by omega)
        rw [eb]
        exact zero_segment_u2 hf hle hx₀_nn hV1 (by omega) (by omega) hV1_z hV2_z j hj0 hle'
      · have eb : b_lo = j + d₀ := max_eq_right (by omega)
        rw [eb]
        exact zero_segment_u1 hf hle hd₀_nn (by omega) hV2 (by omega)
          (by have e : y₀ - d₀ + d₀ = y₀ := (by omega); rw [e]; exact hV2_z) hV3_z j (by omega) hj1
    -- Top point in column `j`: `b_hi = min y₁ (j + d₁)`
    let b_hi := min y₁ (j + d₁)
    have hb_hi_z : f (j, b_hi) = 0 := by
      by_cases hle' : j ≤ y₁ - d₁
      · have eb : b_hi = j + d₁ := min_eq_right (by omega)
        rw [eb]
        exact zero_segment_u1 hf hle (by omega) hx₀_nn hV5 (by omega)
          hV6_z (by have e : y₁ - d₁ + d₁ = y₁ := (by omega); rw [e]; exact hV5_z) j hj0 hle'
      · have eb : b_hi = y₁ := min_eq_left (by omega)
        rw [eb]
        exact zero_segment_u2 hf hle (by omega) (by omega) (by omega) hy₁_le
          hV5_z hV4_z j (by omega) hj1
    have hb_le : b_lo ≤ b_hi := by dsimp [b_lo, b_hi]; omega
    have hbi1 : b_lo ≤ i := by dsimp [b_lo]; omega
    have hbi2 : i ≤ b_hi := by dsimp [b_hi]; omega
    exact zero_segment_u0 hf hle (by omega) (by dsimp [b_lo]; omega) hb_le
      (by dsimp [b_hi]; omega) hb_lo_z hb_hi_z i hbi1 hbi2
  · rintro ⟨hv_tri, hfz⟩
    exact hZ_bds (j, i) ((hZf_mem (j, i)).mpr ⟨hv_tri, hfz⟩)

/-! ### Canonical flatspaces of unit triangles and uniqueness -/

/-- The affine function agreeing with `h` on the upward unit triangle `Δ(j₀, i₀)`. -/
def affineUp (h : Vtx → ℚ) (j₀ i₀ : ℤ) (v : Vtx) : ℚ :=
  h (j₀, i₀) + (h (j₀ + 1, i₀ + 1) - h (j₀, i₀ + 1)) * ((v.1 - j₀ : ℤ) : ℚ) +
    (h (j₀, i₀ + 1) - h (j₀, i₀)) * ((v.2 - i₀ : ℤ) : ℚ)

/-- The affine function agreeing with `h` on the downward unit triangle `∇(j₀, i₀)`. -/
def affineDown (h : Vtx → ℚ) (j₀ i₀ : ℤ) (v : Vtx) : ℚ :=
  h (j₀, i₀) + (h (j₀ + 1, i₀) - h (j₀, i₀)) * ((v.1 - j₀ : ℤ) : ℚ) +
    (h (j₀ + 1, i₀ + 1) - h (j₀ + 1, i₀)) * ((v.2 - i₀ : ℤ) : ℚ)

/-- Slack of `h - affineUp h j₀ i₀` equals slack of `h`. -/
theorem slack_sub_affineUp (h : Vtx → ℚ) (j₀ i₀ : ℤ) (p : Vtx) (k : ZMod 6) :
    slack (fun v => h v - affineUp h j₀ i₀ v) p k = slack h p k := by
  let a := h (j₀ + 1, i₀ + 1) - h (j₀, i₀ + 1)
  let b := h (j₀, i₀ + 1) - h (j₀, i₀)
  have hA : ∀ w : Vtx, affineUp h j₀ i₀ w =
      (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ) := by
    intro w; dsimp [affineUp, a, b]; push_cast; ring
  have hs : slack (fun v => h v - affineUp h j₀ i₀ v) p k =
      slack h p k - slack (affineUp h j₀ i₀) p k := by dsimp [slack]; ring
  have h0 : slack (affineUp h j₀ i₀) p k = 0 := by
    have : slack (affineUp h j₀ i₀) p k =
        slack (fun w : Vtx =>
          (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ)) p k := by
      simp [slack, hA]
    rw [this, slack_affine]
  rw [hs, h0, sub_zero]

/-- Slack of `h - affineDown h j₀ i₀` equals slack of `h`. -/
theorem slack_sub_affineDown (h : Vtx → ℚ) (j₀ i₀ : ℤ) (p : Vtx) (k : ZMod 6) :
    slack (fun v => h v - affineDown h j₀ i₀ v) p k = slack h p k := by
  let a := h (j₀ + 1, i₀) - h (j₀, i₀)
  let b := h (j₀ + 1, i₀ + 1) - h (j₀ + 1, i₀)
  have hA : ∀ w : Vtx, affineDown h j₀ i₀ w =
      (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ) := by
    intro w; dsimp [affineDown, a, b]; push_cast; ring
  have hs : slack (fun v => h v - affineDown h j₀ i₀ v) p k =
      slack h p k - slack (affineDown h j₀ i₀) p k := by dsimp [slack]; ring
  have h0 : slack (affineDown h j₀ i₀) p k = 0 := by
    have : slack (affineDown h j₀ i₀) p k =
        slack (fun w : Vtx =>
          (h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)) + a * (w.1 : ℚ) + b * (w.2 : ℚ)) p k := by
      simp [slack, hA]
    rw [this, slack_affine]
  rw [hs, h0, sub_zero]

/-- A flatspace of a hive `h` on `Tri n` is a non-degenerate `FlatHex` equal to the zero set of
`h - A` for some affine function `A` with `h ≤ A` on `Tri n`. -/
def IsFlatspace (n : ℕ) (h : Vtx → ℚ) (H : FlatHex n) : Prop :=
  H.Nondeg ∧ ∃ c a b : ℚ,
    (∀ v ∈ Tri n, h v ≤ c + a * (v.1 : ℚ) + b * (v.2 : ℚ)) ∧
    (∀ v : Vtx, v ∈ H.verts ↔ (v ∈ Tri n ∧ h v = c + a * (v.1 : ℚ) + b * (v.2 : ℚ)))

/-- Every upward unit triangle `Δ(j₀, i₀)` lies in a flatspace `H` of `h`. -/
theorem exists_flatspace_up {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {j₀ i₀ : ℤ} (hj0 : 0 ≤ j₀) (hji : j₀ ≤ i₀) (hin : i₀ < n) :
    ∃ H : FlatHex n, IsFlatspace n h H ∧
      (j₀, i₀) ∈ H.verts ∧ (j₀, i₀ + 1) ∈ H.verts ∧ (j₀ + 1, i₀ + 1) ∈ H.verts := by
  let a := h (j₀ + 1, i₀ + 1) - h (j₀, i₀ + 1)
  let b := h (j₀, i₀ + 1) - h (j₀, i₀)
  let c := h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)
  let A (w : Vtx) : ℚ := c + a * (w.1 : ℚ) + b * (w.2 : ℚ)
  have hA_eq : ∀ w, A w = affineUp h j₀ i₀ w := fun w => by
    dsimp [A, affineUp, c, a, b]; push_cast; ring
  have hle : ∀ v ∈ Tri n, h v - A v ≤ 0 := fun v hv => by
    rw [hA_eq]; have := hive_le_affine_up hh hj0 hji hin v hv; dsimp [affineUp] at this ⊢; linarith
  have hf : IsHive n (fun v => h v - A v) := fun p k hR => by
    have : slack (fun v => h v - A v) p k = slack (fun v => h v - affineUp h j₀ i₀ v) p k := by
      simp [slack, hA_eq]
    rw [this, slack_sub_affineUp]; exact hh p k hR
  have h1 : (j₀, i₀) ∈ Tri n ∧ h (j₀, i₀) - A (j₀, i₀) = 0 :=
    ⟨⟨hj0, hji, hin.le⟩, by rw [hA_eq]; dsimp [affineUp]; push_cast; ring⟩
  have h2 : (j₀, i₀ + 1) ∈ Tri n ∧ h (j₀, i₀ + 1) - A (j₀, i₀ + 1) = 0 :=
    ⟨⟨hj0, by omega, by omega⟩, by rw [hA_eq]; dsimp [affineUp]; push_cast; ring⟩
  have h3 : (j₀ + 1, i₀ + 1) ∈ Tri n ∧ h (j₀ + 1, i₀ + 1) - A (j₀ + 1, i₀ + 1) = 0 :=
    ⟨⟨by omega, by omega, by omega⟩, by rw [hA_eq]; dsimp [affineUp]; push_cast; ring⟩
  obtain ⟨H, hH⟩ := zeroSet_eq_flatHex hf hle ⟨(j₀, i₀), h1⟩
  have hm1 : (j₀, i₀) ∈ H.verts := (hH _).mpr h1
  have hm2 : (j₀, i₀ + 1) ∈ H.verts := (hH _).mpr h2
  have hm3 : (j₀ + 1, i₀ + 1) ∈ H.verts := (hH _).mpr h3
  have hnd : H.Nondeg :=
    ⟨by linarith [hm1.1, hm3.2.1], by linarith [hm1.2.2.1, hm2.2.2.2.1],
     by linarith [hm1.2.2.2.2.1, hm2.2.2.2.2.2]⟩
  refine ⟨H, ⟨hnd, c, a, b, fun v hv => by linarith [hle v hv], fun v => ?_⟩, hm1, hm2, hm3⟩
  rw [hH v]; constructor <;> rintro ⟨ht, he⟩ <;> exact ⟨ht, by linarith⟩

/-- Every downward unit triangle `∇(j₀, i₀)` lies in a flatspace `H` of `h`. -/
theorem exists_flatspace_down {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {j₀ i₀ : ℤ} (hj0 : 0 ≤ j₀) (hji : j₀ < i₀) (hin : i₀ < n) :
    ∃ H : FlatHex n, IsFlatspace n h H ∧
      (j₀, i₀) ∈ H.verts ∧ (j₀ + 1, i₀) ∈ H.verts ∧ (j₀ + 1, i₀ + 1) ∈ H.verts := by
  let a := h (j₀ + 1, i₀) - h (j₀, i₀)
  let b := h (j₀ + 1, i₀ + 1) - h (j₀ + 1, i₀)
  let c := h (j₀, i₀) - a * (j₀ : ℚ) - b * (i₀ : ℚ)
  let A (w : Vtx) : ℚ := c + a * (w.1 : ℚ) + b * (w.2 : ℚ)
  have hA_eq : ∀ w, A w = affineDown h j₀ i₀ w := fun w => by
    dsimp [A, affineDown, c, a, b]; push_cast; ring
  have hle : ∀ v ∈ Tri n, h v - A v ≤ 0 := fun v hv => by
    rw [hA_eq]; have := hive_le_affine_down hh hj0 hji hin v hv; dsimp [affineDown] at this ⊢; linarith
  have hf : IsHive n (fun v => h v - A v) := fun p k hR => by
    have : slack (fun v => h v - A v) p k = slack (fun v => h v - affineDown h j₀ i₀ v) p k := by
      simp [slack, hA_eq]
    rw [this, slack_sub_affineDown]; exact hh p k hR
  have h1 : (j₀, i₀) ∈ Tri n ∧ h (j₀, i₀) - A (j₀, i₀) = 0 :=
    ⟨⟨hj0, hji.le, hin.le⟩, by rw [hA_eq]; dsimp [affineDown]; push_cast; ring⟩
  have h2 : (j₀ + 1, i₀) ∈ Tri n ∧ h (j₀ + 1, i₀) - A (j₀ + 1, i₀) = 0 :=
    ⟨⟨by omega, by omega, hin.le⟩, by rw [hA_eq]; dsimp [affineDown]; push_cast; ring⟩
  have h3 : (j₀ + 1, i₀ + 1) ∈ Tri n ∧ h (j₀ + 1, i₀ + 1) - A (j₀ + 1, i₀ + 1) = 0 :=
    ⟨⟨by omega, by omega, by omega⟩, by rw [hA_eq]; dsimp [affineDown]; push_cast; ring⟩
  obtain ⟨H, hH⟩ := zeroSet_eq_flatHex hf hle ⟨(j₀, i₀), h1⟩
  have hm1 : (j₀, i₀) ∈ H.verts := (hH _).mpr h1
  have hm2 : (j₀ + 1, i₀) ∈ H.verts := (hH _).mpr h2
  have hm3 : (j₀ + 1, i₀ + 1) ∈ H.verts := (hH _).mpr h3
  have hnd : H.Nondeg :=
    ⟨by have h1 := hm1.1; have h2 := hm2.2.1; dsimp at h1 h2; omega,
     by have h1 := hm1.2.2.1; have h3 := hm3.2.2.2.1; dsimp at h1 h3; omega,
     by have h2 := hm2.2.2.2.2.1; have h1 := hm1.2.2.2.2.2; dsimp at h1 h2; omega⟩
  refine ⟨H, ⟨hnd, c, a, b, fun v hv => by linarith [hle v hv], fun v => ?_⟩, hm1, hm2, hm3⟩
  rw [hH v]; constructor <;> rintro ⟨ht, he⟩ <;> exact ⟨ht, by linarith⟩

/-- Two flatspaces with the same vertex set have equal fields. -/
theorem flatHex_ext_verts {n : ℕ} {H₁ H₂ : FlatHex n} (hnd₁ : H₁.Nondeg)
    (heq : H₁.verts = H₂.verts) : H₁ = H₂ := by
  have hV : ∀ H : FlatHex n,
      (H.x₀, H.y₀) ∈ H.verts ∧ (H.y₀ - H.d₀, H.y₀) ∈ H.verts ∧
      (H.x₁, H.x₁ + H.d₀) ∈ H.verts ∧ (H.x₁, H.y₁) ∈ H.verts ∧
      (H.y₁ - H.d₁, H.y₁) ∈ H.verts ∧ (H.x₀, H.x₀ + H.d₁) ∈ H.verts := fun H => by
    refine ⟨⟨le_rfl, ?_, le_rfl, ?_, ?_, ?_⟩,
            ⟨?_, ?_, le_rfl, ?_, ?_, ?_⟩,
            ⟨?_, le_rfl, ?_, ?_, ?_, ?_⟩,
            ⟨?_, le_rfl, ?_, le_rfl, ?_, ?_⟩,
            ⟨?_, ?_, ?_, le_rfl, ?_, ?_⟩,
            ⟨le_rfl, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6]
  have h1 := hV H₁; have h2 := hV H₂
  have hx0 : H₁.x₀ = H₂.x₀ := le_antisymm
    ((heq ▸ h2.1).1) ((heq.symm ▸ h1.1).1)
  have hx1 : H₁.x₁ = H₂.x₁ := le_antisymm
    ((heq.symm ▸ h1.2.2.2.1).2.1) ((heq ▸ h2.2.2.2.1).2.1)
  have hy0 : H₁.y₀ = H₂.y₀ := le_antisymm
    ((heq ▸ h2.1).2.2.1) ((heq.symm ▸ h1.1).2.2.1)
  have hy1 : H₁.y₁ = H₂.y₁ := le_antisymm
    ((heq.symm ▸ h1.2.2.2.1).2.2.2.1) ((heq ▸ h2.2.2.2.1).2.2.2.1)
  have hd0 : H₁.d₀ = H₂.d₀ := le_antisymm
    (by have := (heq ▸ h2.2.1).2.2.2.2.1; dsimp at this; linarith)
    (by have := (heq.symm ▸ h1.2.1).2.2.2.2.1; dsimp at this; linarith)
  have hd1 : H₁.d₁ = H₂.d₁ := le_antisymm
    (by have := (heq.symm ▸ h1.2.2.2.2.1).2.2.2.2.2; dsimp at this; linarith)
    (by have := (heq ▸ h2.2.2.2.2.1).2.2.2.2.2; dsimp at this; linarith)
  cases H₁; cases H₂; simp only at hx0 hx1 hy0 hy1 hd0 hd1
  subst hx0; subst hx1; subst hy0; subst hy1; subst hd0; subst hd1; rfl

/-- Two flatspaces containing the same upward unit triangle are equal. -/
theorem flatspace_eq_of_up {n : ℕ} {h : Vtx → ℚ} {H₁ H₂ : FlatHex n}
    (h1 : IsFlatspace n h H₁) (h2 : IsFlatspace n h H₂)
    {j₀ i₀ : ℤ}
    (a1 : (j₀, i₀) ∈ H₁.verts) (b1 : (j₀, i₀ + 1) ∈ H₁.verts) (c1 : (j₀ + 1, i₀ + 1) ∈ H₁.verts)
    (a2 : (j₀, i₀) ∈ H₂.verts) (b2 : (j₀, i₀ + 1) ∈ H₂.verts) (c2 : (j₀ + 1, i₀ + 1) ∈ H₂.verts) :
    H₁ = H₂ := by
  rcases h1 with ⟨hnd1, c₁, a₁, b₁, _, hiff1⟩
  rcases h2 with ⟨_, c₂, a₂, b₂, _, hiff2⟩
  have e1a := ((hiff1 _).mp a1).2; have e1b := ((hiff1 _).mp b1).2; have e1c := ((hiff1 _).mp c1).2
  have e2a := ((hiff2 _).mp a2).2; have e2b := ((hiff2 _).mp b2).2; have e2c := ((hiff2 _).mp c2).2
  dsimp at e1a e1b e1c e2a e2b e2c; push_cast at e1a e1b e1c e2a e2b e2c
  have ha : a₁ = a₂ := by linarith
  have hb : b₁ = b₂ := by linarith
  have hc : c₁ = c₂ := by subst ha; subst hb; linarith
  subst ha; subst hb; subst hc
  apply flatHex_ext_verts hnd1
  ext v; rw [hiff1, hiff2]

/-- Two flatspaces containing the same downward unit triangle are equal. -/
theorem flatspace_eq_of_down {n : ℕ} {h : Vtx → ℚ} {H₁ H₂ : FlatHex n}
    (h1 : IsFlatspace n h H₁) (h2 : IsFlatspace n h H₂)
    {j₀ i₀ : ℤ}
    (a1 : (j₀, i₀) ∈ H₁.verts) (b1 : (j₀ + 1, i₀) ∈ H₁.verts) (c1 : (j₀ + 1, i₀ + 1) ∈ H₁.verts)
    (a2 : (j₀, i₀) ∈ H₂.verts) (b2 : (j₀ + 1, i₀) ∈ H₂.verts) (c2 : (j₀ + 1, i₀ + 1) ∈ H₂.verts) :
    H₁ = H₂ := by
  rcases h1 with ⟨hnd1, c₁, a₁, b₁, _, hiff1⟩
  rcases h2 with ⟨_, c₂, a₂, b₂, _, hiff2⟩
  have e1a := ((hiff1 _).mp a1).2; have e1b := ((hiff1 _).mp b1).2; have e1c := ((hiff1 _).mp c1).2
  have e2a := ((hiff2 _).mp a2).2; have e2b := ((hiff2 _).mp b2).2; have e2c := ((hiff2 _).mp c2).2
  dsimp at e1a e1b e1c e2a e2b e2c; push_cast at e1a e1b e1c e2a e2b e2c
  have ha : a₁ = a₂ := by linarith
  have hb : b₁ = b₂ := by linarith
  have hc : c₁ = c₂ := by subst ha; subst hb; linarith
  subst ha; subst hb; subst hc
  apply flatHex_ext_verts hnd1
  ext v; rw [hiff1, hiff2]

/-- Explicit neighbor-vertex formulas for `u` at directions `0, 1, 2`. -/
private theorem add_u0 (j i : ℤ) : (j, i) + u 0 = (j, i + 1) := by ext <;> simp [u]
private theorem add_u0p (j i : ℤ) : (j, i) + u (0 + 1) = (j + 1, i + 1) := by
  change (j, i) + u 1 = _; ext <;> simp [u]
private theorem add_u0m (j i : ℤ) : (j, i) + u (0 - 1) = (j - 1, i) := by
  change (j, i) + u 5 = _; dsimp [u]; ext <;> omega
private theorem add_u1 (j i : ℤ) : (j, i) + u 1 = (j + 1, i + 1) := by ext <;> simp [u]
private theorem add_u1p (j i : ℤ) : (j, i) + u (1 + 1) = (j + 1, i) := by
  change (j, i) + u 2 = _; ext <;> simp [u]
private theorem add_u1m (j i : ℤ) : (j, i) + u (1 - 1) = (j, i + 1) := by
  change (j, i) + u 0 = _; ext <;> simp [u]
private theorem add_u2 (j i : ℤ) : (j, i) + u 2 = (j + 1, i) := by ext <;> simp [u]
private theorem add_u2p (j i : ℤ) : (j, i) + u (2 + 1) = (j, i - 1) := by
  change (j, i) + u 3 = _; dsimp [u]; ext <;> omega
private theorem add_u2m (j i : ℤ) : (j, i) + u (2 - 1) = (j + 1, i + 1) := by
  change (j, i) + u 1 = _; ext <;> simp [u]

/-- Every flat rhombus `Flat n h p k` has all 4 vertices inside a unique flatspace of `h`. -/
theorem exists_flatspace_of_flat {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {p : Vtx} {k : ZMod 6} (hf : Flat n h p k) :
    ∃ H : FlatHex n, IsFlatspace n h H ∧
      p ∈ H.verts ∧ p + u k ∈ H.verts ∧ p + u (k + 1) ∈ H.verts ∧ p + u (k - 1) ∈ H.verts := by
  have h012 : ∀ (q : Vtx) (m : ZMod 6), (m = 0 ∨ m = 1 ∨ m = 2) → Flat n h q m →
      ∃ H : FlatHex n, IsFlatspace n h H ∧
        q ∈ H.verts ∧ q + u m ∈ H.verts ∧ q + u (m + 1) ∈ H.verts ∧ q + u (m - 1) ∈ H.verts := by
    intro ⟨j, i⟩ m hm ⟨hR, hsl⟩
    rcases hm with rfl | rfl | rfl
    · have hrc := rhombIn_zero_iff.mp hR
      obtain ⟨H, hH, ha, hb, hc⟩ := exists_flatspace_up hh (j₀ := j) (i₀ := i)
        (by omega) (by omega) (by omega)
      rcases hH with ⟨hnd, c, a, b, hle, hiff⟩
      have hH' : IsFlatspace n h H := ⟨hnd, c, a, b, hle, hiff⟩
      have ea := ((hiff _).mp ha).2; have eb := ((hiff _).mp hb).2; have ec := ((hiff _).mp hc).2
      rw [slack_zero_apply] at hsl
      have ed : h (j - 1, i) = c + a * ((j - 1 : ℤ) : ℚ) + b * (i : ℚ) := by
        dsimp at ea eb ec; push_cast at ea eb ec ⊢; linarith
      have hd : (j - 1, i) ∈ H.verts := (hiff _).mpr ⟨⟨by omega, by omega, by omega⟩, ed⟩
      rw [add_u0, add_u0p, add_u0m]; exact ⟨H, hH', ha, hb, hc, hd⟩
    · have hrc := rhombIn_one_iff.mp hR
      obtain ⟨H, hH, ha, hb, hc⟩ := exists_flatspace_up hh (j₀ := j) (i₀ := i)
        (by omega) (by omega) (by omega)
      rcases hH with ⟨hnd, c, a, b, hle, hiff⟩
      have hH' : IsFlatspace n h H := ⟨hnd, c, a, b, hle, hiff⟩
      have ea := ((hiff _).mp ha).2; have eb := ((hiff _).mp hb).2; have ec := ((hiff _).mp hc).2
      rw [slack_one_apply] at hsl
      have ed : h (j + 1, i) = c + a * ((j + 1 : ℤ) : ℚ) + b * (i : ℚ) := by
        dsimp at ea eb ec; push_cast at ea eb ec ⊢; linarith
      have hd : (j + 1, i) ∈ H.verts := (hiff _).mpr ⟨⟨by omega, by omega, by omega⟩, ed⟩
      rw [add_u1, add_u1p, add_u1m]; exact ⟨H, hH', ha, hc, hd, hb⟩
    · have hrc := rhombIn_two_iff.mp hR
      obtain ⟨H, hH, ha, hb, hc⟩ := exists_flatspace_down hh (j₀ := j) (i₀ := i)
        (by omega) (by omega) (by omega)
      rcases hH with ⟨hnd, c, a, b, hle, hiff⟩
      have hH' : IsFlatspace n h H := ⟨hnd, c, a, b, hle, hiff⟩
      have ea := ((hiff _).mp ha).2; have eb := ((hiff _).mp hb).2; have ec := ((hiff _).mp hc).2
      rw [slack_two_apply] at hsl
      have ed : h (j, i - 1) = c + a * (j : ℚ) + b * ((i - 1 : ℤ) : ℚ) := by
        dsimp at ea eb ec; push_cast at ea eb ec ⊢; linarith
      have hd : (j, i - 1) ∈ H.verts := (hiff _).mpr ⟨⟨by omega, by omega, by omega⟩, ed⟩
      rw [add_u2, add_u2p, add_u2m]; exact ⟨H, hH', ha, hb, hd, hc⟩
  have hswap_verts : ∀ (q : Vtx) (m : ZMod 6),
      q + u m + u (m + 3) = q ∧ q + u m + u (m + 3 + 1) = q + u (m - 1) ∧
      q + u m + u (m + 3 - 1) = q + u (m + 1) := fun q m => by
    refine ⟨add_u_add_u_three q m, ?_, ?_⟩
    · rw [show m + 3 + 1 = m + 4 by ring, add_u_add_u_four, ← sub_one_eq]
    · rw [show m + 3 - 1 = m + 2 by ring, add_u_add_u_two]
  rcases zmod6_cases_local k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h012 p 0 (Or.inl rfl) hf
  · exact h012 p 1 (Or.inr (Or.inl rfl)) hf
  · exact h012 p 2 (Or.inr (Or.inr rfl)) hf
  · have ez : (3 : ZMod 6) + 3 = 0 := rfl
    have hf' : Flat n h (p + u 3) 0 := ez ▸ hf.swap
    obtain ⟨H, hH, h1, h2, h3, h4⟩ := h012 (p + u 3) 0 (Or.inl rfl) hf'
    have ⟨e1, e2, e3⟩ := hswap_verts p 3
    rw [ez] at e1 e2 e3
    exact ⟨H, hH, e1 ▸ h2, h1, e3 ▸ h4, e2 ▸ h3⟩
  · have ez : (4 : ZMod 6) + 3 = 1 := rfl
    have hf' : Flat n h (p + u 4) 1 := ez ▸ hf.swap
    obtain ⟨H, hH, h1, h2, h3, h4⟩ := h012 (p + u 4) 1 (Or.inr (Or.inl rfl)) hf'
    have ⟨e1, e2, e3⟩ := hswap_verts p 4
    rw [ez] at e1 e2 e3
    exact ⟨H, hH, e1 ▸ h2, h1, e3 ▸ h4, e2 ▸ h3⟩
  · have ez : (5 : ZMod 6) + 3 = 2 := rfl
    have hf' : Flat n h (p + u 5) 2 := ez ▸ hf.swap
    obtain ⟨H, hH, h1, h2, h3, h4⟩ := h012 (p + u 5) 2 (Or.inr (Or.inr rfl)) hf'
    have ⟨e1, e2, e3⟩ := hswap_verts p 5
    rw [ez] at e1 e2 e3
    exact ⟨H, hH, e1 ▸ h2, h1, e3 ▸ h4, e2 ▸ h3⟩

/-- If `v ∈ H₁.int` and `v ∈ H₂.verts` for flatspaces `H₁, H₂`, then `H₁ = H₂`. -/
theorem flatspace_eq_of_mem_int {n : ℕ} {h : Vtx → ℚ} {H₁ H₂ : FlatHex n}
    (h1 : IsFlatspace n h H₁) (h2 : IsFlatspace n h H₂)
    {v : Vtx} (hv1 : v ∈ H₁.int) (hv2 : v ∈ H₂.verts) : H₁ = H₂ := by
  have hall : ∀ w : Vtx, (-1 ≤ w.1 - v.1 ∧ w.1 - v.1 ≤ 1) →
      (-1 ≤ w.2 - v.2 ∧ w.2 - v.2 ≤ 1) →
      (-1 ≤ (w.2 - w.1) - (v.2 - v.1) ∧ (w.2 - w.1) - (v.2 - v.1) ≤ 1) →
      w ∈ H₁.verts := fun w ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩ => by
    rcases hv1 with ⟨a, b, c, d, e, f⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  rcases FlatHex.exists_unitTri_of_mem h2.1 hv2 with
    ⟨j₀, i₀, _, _, _, ha, hb, hc, hv_eq⟩ | ⟨j₀, i₀, _, _, _, ha, hb, hc, hv_eq⟩
  · have ha1 : (j₀, i₀) ∈ H₁.verts := hall _
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
    have hb1 : (j₀, i₀ + 1) ∈ H₁.verts := hall _
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
    have hc1 : (j₀ + 1, i₀ + 1) ∈ H₁.verts := hall _
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
    exact flatspace_eq_of_up h1 h2 ha1 hb1 hc1 ha hb hc
  · have ha1 : (j₀, i₀) ∈ H₁.verts := hall _
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
    have hb1 : (j₀ + 1, i₀) ∈ H₁.verts := hall _
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
    have hc1 : (j₀ + 1, i₀ + 1) ∈ H₁.verts := hall _
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
      (by rcases hv_eq with rfl | rfl | rfl <;> dsimp <;> omega)
    exact flatspace_eq_of_down h1 h2 ha1 hb1 hc1 ha hb hc

/-! ### Regular boundary forbids boundary flatspace sides of length ≥ 2 (Buch Property 4) -/

/-- Over a regular boundary, the side of a flatspace on the left edge of `Tri n` has length at
most one. -/
theorem la_le_one_of_x0_eq_zero {n : ℕ} {h : Vtx → ℚ} (hr : IsRegularBdry n h)
    {H : FlatHex n} (hH : IsFlatspace n h H) (hx0 : H.x₀ = 0) : H.la ≤ 1 := by
  by_contra hgt; push Not at hgt
  rcases hH with ⟨_, c, a, b, _, hiff⟩
  have h1 : (0, H.y₀) ∈ H.verts := by
    refine ⟨by omega, ?_, le_rfl, ?_, ?_, ?_⟩ <;> linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6]
  have h2 : (0, H.y₀ + 1) ∈ H.verts := by
    refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, show H.la = H.x₀ + H.d₁ - H.y₀ from rfl]
  have h3 : (0, H.y₀ + 2) ∈ H.verts := by
    refine ⟨by omega, ?_, by omega, ?_, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, show H.la = H.x₀ + H.d₁ - H.y₀ from rfl]
  have e1 := ((hiff _).mp h1).2
  have e2 := ((hiff _).mp h2).2
  have e3 := ((hiff _).mp h3).2
  have hreg := hr.1 (H.y₀ + 1) (by linarith [H.hd₀, H.hV1, hx0])
    (by linarith [H.hy₁, H.hV5, show H.la = H.x₀ + H.d₁ - H.y₀ from rfl])
  have es1 : H.y₀ + 1 + 1 = H.y₀ + 2 := by omega
  have es2 : H.y₀ + 1 - 1 = H.y₀ := by omega
  rw [es1, es2] at hreg
  dsimp at e1 e2 e3; push_cast at e1 e2 e3; linarith

/-- Over a regular boundary, the side of a flatspace on the bottom edge of `Tri n` has length at
most one. -/
theorem le_le_one_of_y1_eq_n {n : ℕ} {h : Vtx → ℚ} (hr : IsRegularBdry n h)
    {H : FlatHex n} (hH : IsFlatspace n h H) (hy1 : H.y₁ = n) : H.le ≤ 1 := by
  by_contra hgt; push Not at hgt
  rcases hH with ⟨_, c, a, b, _, hiff⟩
  let j0 := H.y₁ - H.d₁
  have h1 : (j0, (n : ℤ)) ∈ H.verts := by
    refine ⟨?_, ?_, ?_, by omega, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, hy1]
  have h2 : (j0 + 1, (n : ℤ)) ∈ H.verts := by
    refine ⟨?_, ?_, ?_, by omega, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, hy1,
        show H.le = H.x₁ - (H.y₁ - H.d₁) from rfl]
  have h3 : (j0 + 2, (n : ℤ)) ∈ H.verts := by
    refine ⟨?_, ?_, ?_, by omega, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, hy1,
        show H.le = H.x₁ - (H.y₁ - H.d₁) from rfl]
  have e1 := ((hiff _).mp h1).2
  have e2 := ((hiff _).mp h2).2
  have e3 := ((hiff _).mp h3).2
  have hreg := hr.2.1 (j0 + 1) (by linarith [H.hx₀, H.hV5])
    (by linarith [H.hV3, H.hd₀, hy1, show H.le = H.x₁ - (H.y₁ - H.d₁) from rfl])
  have es1 : j0 + 1 + 1 = j0 + 2 := by omega
  have es2 : j0 + 1 - 1 = j0 := by omega
  rw [es1, es2] at hreg
  dsimp at e1 e2 e3; push_cast at e1 e2 e3; linarith

/-- Over a regular boundary, the side of a flatspace on the diagonal edge of `Tri n` has length at
most one. -/
theorem lc_le_one_of_d0_eq_zero {n : ℕ} {h : Vtx → ℚ} (hr : IsRegularBdry n h)
    {H : FlatHex n} (hH : IsFlatspace n h H) (hd0 : H.d₀ = 0) : H.lc ≤ 1 := by
  by_contra hgt; push Not at hgt
  rcases hH with ⟨_, c, a, b, _, hiff⟩
  have h1 : (H.y₀, H.y₀) ∈ H.verts := by
    refine ⟨?_, ?_, le_rfl, ?_, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, hd0]
  have h2 : (H.y₀ + 1, H.y₀ + 1) ∈ H.verts := by
    refine ⟨?_, ?_, by omega, ?_, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, hd0,
        show H.lc = H.x₁ - (H.y₀ - H.d₀) from rfl]
  have h3 : (H.y₀ + 2, H.y₀ + 2) ∈ H.verts := by
    refine ⟨?_, ?_, by omega, ?_, ?_, ?_⟩ <;>
      linarith [H.hV1, H.hV2, H.hV3, H.hV4, H.hV5, H.hV6, hd0,
        show H.lc = H.x₁ - (H.y₀ - H.d₀) from rfl]
  have e1 := ((hiff _).mp h1).2
  have e2 := ((hiff _).mp h2).2
  have e3 := ((hiff _).mp h3).2
  have hreg := hr.2.2 (H.y₀ + 1) (by linarith [H.hx₀, H.hV1, hd0])
    (by linarith [H.hy₁, H.hV3, hd0, show H.lc = H.x₁ - (H.y₀ - H.d₀) from rfl])
  have es1 : H.y₀ + 1 + 1 = H.y₀ + 2 := by omega
  have es2 : H.y₀ + 1 - 1 = H.y₀ := by omega
  rw [es1, es2] at hreg
  dsimp at e1 e2 e3; push_cast at e1 e2 e3; linarith

/-! ### Local rhombus slack nonnegativity on hexagon subsets -/

/-- Helper: reduce `0 ≤ slack (indFn U) p k` for any `k : ZMod 6` to `k ∈ {0, 1, 2}`. -/
private theorem slack_indFn_nonneg_of_three {U : Set Vtx} {p : Vtx} {k : ZMod 6}
    (h012 : ∀ (q : Vtx) (m : ZMod 6), (m = 0 ∨ m = 1 ∨ m = 2) →
      (q = p ∧ m = k ∨ q = p + u k ∧ m = k + 3) → 0 ≤ slack (indFn U) q m) :
    0 ≤ slack (indFn U) p k := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h012 p 0 (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩)
  · exact h012 p 1 (Or.inr (Or.inl rfl)) (Or.inl ⟨rfl, rfl⟩)
  · exact h012 p 2 (Or.inr (Or.inr rfl)) (Or.inl ⟨rfl, rfl⟩)
  · rw [← slack_swap]; exact h012 (p + u 3) 0 (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩)
  · rw [← slack_swap]; exact h012 (p + u 4) 1 (Or.inr (Or.inl rfl)) (Or.inr ⟨rfl, rfl⟩)
  · rw [← slack_swap]; exact h012 (p + u 5) 2 (Or.inr (Or.inr rfl)) (Or.inr ⟨rfl, rfl⟩)

/-- Suppose that `U` meets the hexagon `H` in the slab `y₀ < v.2 < y₁`. Then the indicator of `U`
has nonnegative slack on every rhombus with its four vertices in `H`. The next two lemmas treat the
slabs in the coordinates `v.2 - v.1` and `v.1`, and `slack_hex_subset` treats the subsets of `H`
given by at least five of the six strict inequalities. -/
private theorem slack_slab_y {n : ℕ} {H : FlatHex n} {U : Set Vtx}
    (hU : ∀ v ∈ H.verts, v ∈ U ↔ H.y₀ < v.2 ∧ v.2 < H.y₁)
    {p : Vtx} {k : ZMod 6}
    (h0 : p ∈ H.verts) (h1 : p + u k ∈ H.verts)
    (h2 : p + u (k + 1) ∈ H.verts) (h3 : p + u (k - 1) ∈ H.verts) :
    0 ≤ slack (indFn U) p k := by
  refine slack_indFn_nonneg_of_three fun q m hm hq => ?_
  have hmem : q ∈ H.verts ∧ q + u m ∈ H.verts ∧
      q + u (m + 1) ∈ H.verts ∧ q + u (m - 1) ∈ H.verts := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h1, h2, h3⟩
    · have e1 : p + u k + u (k + 3) = p := add_u_add_u_three p k
      have e2 : p + u k + u (k + 3 + 1) = p + u (k - 1) := by
        rw [show k + 3 + 1 = k + 4 by ring, add_u_add_u_four, ← sub_one_eq]
      have e3 : p + u k + u (k + 3 - 1) = p + u (k + 1) := by
        rw [show k + 3 - 1 = k + 2 by ring, add_u_add_u_two]
      rw [e1, e2, e3]; exact ⟨h1, h0, h3, h2⟩
  rcases q with ⟨j, i⟩
  rcases hm with rfl | rfl | rfl
  · rw [slack_zero_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j, i + 1) ∈ H.verts := add_u0 j i ▸ hmem.2.1
    have m2 : (j + 1, i + 1) ∈ H.verts := add_u0p j i ▸ hmem.2.2.1
    have m3 : (j - 1, i) ∈ H.verts := add_u0m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]; linarith
  · rw [slack_one_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i + 1) ∈ H.verts := add_u1 j i ▸ hmem.2.1
    have m2 : (j + 1, i) ∈ H.verts := add_u1p j i ▸ hmem.2.2.1
    have m3 : (j, i + 1) ∈ H.verts := add_u1m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]; linarith
  · rw [slack_two_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i) ∈ H.verts := add_u2 j i ▸ hmem.2.1
    have m2 : (j, i - 1) ∈ H.verts := add_u2p j i ▸ hmem.2.2.1
    have m3 : (j + 1, i + 1) ∈ H.verts := add_u2m j i ▸ hmem.2.2.2
    have hi : H.y₀ < i ∧ i < H.y₁ := ⟨by linarith [m2.2.2.1], by linarith [m3.2.2.2.1]⟩
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3, hi, and_self, ite_true]
    split_ifs <;> norm_num

/-- The same statement for the slab `d₀ < v.2 - v.1 < d₁`. -/
private theorem slack_slab_d {n : ℕ} {H : FlatHex n} {U : Set Vtx}
    (hU : ∀ v ∈ H.verts, v ∈ U ↔ H.d₀ < v.2 - v.1 ∧ v.2 - v.1 < H.d₁)
    {p : Vtx} {k : ZMod 6}
    (h0 : p ∈ H.verts) (h1 : p + u k ∈ H.verts)
    (h2 : p + u (k + 1) ∈ H.verts) (h3 : p + u (k - 1) ∈ H.verts) :
    0 ≤ slack (indFn U) p k := by
  refine slack_indFn_nonneg_of_three fun q m hm hq => ?_
  have hmem : q ∈ H.verts ∧ q + u m ∈ H.verts ∧
      q + u (m + 1) ∈ H.verts ∧ q + u (m - 1) ∈ H.verts := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h1, h2, h3⟩
    · have e1 : p + u k + u (k + 3) = p := add_u_add_u_three p k
      have e2 : p + u k + u (k + 3 + 1) = p + u (k - 1) := by
        rw [show k + 3 + 1 = k + 4 by ring, add_u_add_u_four, ← sub_one_eq]
      have e3 : p + u k + u (k + 3 - 1) = p + u (k + 1) := by
        rw [show k + 3 - 1 = k + 2 by ring, add_u_add_u_two]
      rw [e1, e2, e3]; exact ⟨h1, h0, h3, h2⟩
  rcases q with ⟨j, i⟩
  rcases hm with rfl | rfl | rfl
  · rw [slack_zero_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j, i + 1) ∈ H.verts := add_u0 j i ▸ hmem.2.1
    have m2 : (j + 1, i + 1) ∈ H.verts := add_u0p j i ▸ hmem.2.2.1
    have m3 : (j - 1, i) ∈ H.verts := add_u0m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3, show i + 1 - (j + 1) = i - j by omega,
      show i - (j - 1) = i + 1 - j by omega]; linarith
  · rw [slack_one_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i + 1) ∈ H.verts := add_u1 j i ▸ hmem.2.1
    have m2 : (j + 1, i) ∈ H.verts := add_u1p j i ▸ hmem.2.2.1
    have m3 : (j, i + 1) ∈ H.verts := add_u1m j i ▸ hmem.2.2.2
    have hd : H.d₀ < i - j ∧ i - j < H.d₁ :=
      ⟨by linarith [m2.2.2.2.2.1], by linarith [m3.2.2.2.2.2]⟩
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3, show i + 1 - (j + 1) = i - j by omega,
      hd, and_self, ite_true]
    split_ifs <;> norm_num
  · rw [slack_two_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i) ∈ H.verts := add_u2 j i ▸ hmem.2.1
    have m2 : (j, i - 1) ∈ H.verts := add_u2p j i ▸ hmem.2.2.1
    have m3 : (j + 1, i + 1) ∈ H.verts := add_u2m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3, show i + 1 - (j + 1) = i - j by omega,
      show i - 1 - j = i - (j + 1) by omega]; linarith

/-- The same statement for the slab `x₀ < v.1 < x₁`. -/
private theorem slack_slab_x {n : ℕ} {H : FlatHex n} {U : Set Vtx}
    (hU : ∀ v ∈ H.verts, v ∈ U ↔ H.x₀ < v.1 ∧ v.1 < H.x₁)
    {p : Vtx} {k : ZMod 6}
    (h0 : p ∈ H.verts) (h1 : p + u k ∈ H.verts)
    (h2 : p + u (k + 1) ∈ H.verts) (h3 : p + u (k - 1) ∈ H.verts) :
    0 ≤ slack (indFn U) p k := by
  refine slack_indFn_nonneg_of_three fun q m hm hq => ?_
  have hmem : q ∈ H.verts ∧ q + u m ∈ H.verts ∧
      q + u (m + 1) ∈ H.verts ∧ q + u (m - 1) ∈ H.verts := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h1, h2, h3⟩
    · have e1 : p + u k + u (k + 3) = p := add_u_add_u_three p k
      have e2 : p + u k + u (k + 3 + 1) = p + u (k - 1) := by
        rw [show k + 3 + 1 = k + 4 by ring, add_u_add_u_four, ← sub_one_eq]
      have e3 : p + u k + u (k + 3 - 1) = p + u (k + 1) := by
        rw [show k + 3 - 1 = k + 2 by ring, add_u_add_u_two]
      rw [e1, e2, e3]; exact ⟨h1, h0, h3, h2⟩
  rcases q with ⟨j, i⟩
  rcases hm with rfl | rfl | rfl
  · rw [slack_zero_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j, i + 1) ∈ H.verts := add_u0 j i ▸ hmem.2.1
    have m2 : (j + 1, i + 1) ∈ H.verts := add_u0p j i ▸ hmem.2.2.1
    have m3 : (j - 1, i) ∈ H.verts := add_u0m j i ▸ hmem.2.2.2
    have hj : H.x₀ < j ∧ j < H.x₁ := ⟨by linarith [m3.1], by linarith [m2.2.1]⟩
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3, hj, and_self, ite_true]
    split_ifs <;> norm_num
  · rw [slack_one_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i + 1) ∈ H.verts := add_u1 j i ▸ hmem.2.1
    have m2 : (j + 1, i) ∈ H.verts := add_u1p j i ▸ hmem.2.2.1
    have m3 : (j, i + 1) ∈ H.verts := add_u1m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]; linarith
  · rw [slack_two_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i) ∈ H.verts := add_u2 j i ▸ hmem.2.1
    have m2 : (j, i - 1) ∈ H.verts := add_u2p j i ▸ hmem.2.2.1
    have m3 : (j + 1, i + 1) ∈ H.verts := add_u2m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]; linarith

private theorem ite_slack_nonneg {P0 P1 P2 P3 : Prop} [Decidable P0] [Decidable P1]
    [Decidable P2] [Decidable P3]
    (h23 : P2 → P3 → P0 ∧ P1)
    (h2 : P2 → ¬P3 → ¬P0 → ¬P1 → False)
    (h3 : ¬P2 → P3 → ¬P0 → ¬P1 → False) :
    (0 : ℚ) ≤ (if P0 then 1 else 0) + (if P1 then 1 else 0) -
              (if P2 then 1 else 0) - (if P3 then 1 else 0) := by
  by_cases h0 : P0 <;> by_cases h1 : P1 <;> by_cases h2' : P2 <;> by_cases h3' : P3 <;>
    simp only [h0, h1, h2', h3', ↓reduceIte] <;> try norm_num
  · exact False.elim (h1 (h23 h2' h3').2)
  · exact False.elim (h0 (h23 h2' h3').1)
  · exact False.elim (h0 (h23 h2' h3').1)
  · exact False.elim (h2 h2' h3' h0 h1)
  · exact False.elim (h3 h2' h3' h0 h1)

/-- Suppose that `U` meets `H` in the vertices with `y₀ < v.2 < y₁` that satisfy the further strict
inequalities selected by the four flags; for example `sx0 = true` imposes `x₀ < v.1`. Then the
indicator of `U` has nonnegative slack on every rhombus with its four vertices in `H`. The
hypotheses `ha`–`hf` say that a side between two imposed inequalities has positive length. -/
private theorem slack_hex_subset {n : ℕ} {H : FlatHex n} {U : Set Vtx}
    (sx0 sx1 sd0 sd1 : Bool)
    (hU : ∀ v ∈ H.verts, v ∈ U ↔
      (sx0 = true → H.x₀ < v.1) ∧ (sx1 = true → v.1 < H.x₁) ∧
      H.y₀ < v.2 ∧ v.2 < H.y₁ ∧
      (sd0 = true → H.d₀ < v.2 - v.1) ∧ (sd1 = true → v.2 - v.1 < H.d₁))
    (ha : sd1 = true → 0 < H.la)
    (hb : sx0 = true → sd0 = true → 0 < H.lb)
    (hc : sx1 = true → 0 < H.lc)
    (hd : sd0 = true → 0 < H.ld)
    (he : sx1 = true → sd1 = true → 0 < H.le)
    (hf : sx0 = true → 0 < H.lf)
    {p : Vtx} {k : ZMod 6}
    (h0 : p ∈ H.verts) (h1 : p + u k ∈ H.verts)
    (h2 : p + u (k + 1) ∈ H.verts) (h3 : p + u (k - 1) ∈ H.verts) :
    0 ≤ slack (indFn U) p k := by
  refine slack_indFn_nonneg_of_three fun q m hm hq => ?_
  have hmem : q ∈ H.verts ∧ q + u m ∈ H.verts ∧
      q + u (m + 1) ∈ H.verts ∧ q + u (m - 1) ∈ H.verts := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h0, h1, h2, h3⟩
    · have e1 : p + u k + u (k + 3) = p := add_u_add_u_three p k
      have e2 : p + u k + u (k + 3 + 1) = p + u (k - 1) := by
        rw [show k + 3 + 1 = k + 4 by ring, add_u_add_u_four, ← sub_one_eq]
      have e3 : p + u k + u (k + 3 - 1) = p + u (k + 1) := by
        rw [show k + 3 - 1 = k + 2 by ring, add_u_add_u_two]
      rw [e1, e2, e3]; exact ⟨h1, h0, h3, h2⟩
  rcases q with ⟨j, i⟩
  rcases hm with rfl | rfl | rfl
  · rw [slack_zero_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j, i + 1) ∈ H.verts := add_u0 j i ▸ hmem.2.1
    have m2 : (j + 1, i + 1) ∈ H.verts := add_u0p j i ▸ hmem.2.2.1
    have m3 : (j - 1, i) ∈ H.verts := add_u0m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]
    refine ite_slack_nonneg (fun c2 c3 => ⟨?_, ?_⟩) (fun c2 _ c0 c1 => ?_) (fun _ c3 c0 c1 => ?_)
    · exact ⟨fun _ => by linarith [m3.1], fun _ => by linarith [m2.2.1],
        c3.2.2.1, by linarith [c2.2.2.2.1], fun h => by linarith [c2.2.2.2.2.1 h],
        fun h => by linarith [c3.2.2.2.2.2 h]⟩
    · exact ⟨fun _ => by linarith [m3.1], fun _ => by linarith [m2.2.1],
        c2.2.2.1, c2.2.2.2.1, fun h => by linarith [c3.2.2.2.2.1 h],
        fun h => by linarith [c3.2.2.2.2.2 h]⟩
    · have hne0 : ¬ (H.y₀ < i) := fun hy => c0 ⟨fun _ => by linarith [m3.1],
        fun _ => by linarith [m2.2.1], hy, by linarith [c2.2.2.2.1],
        fun h => by linarith [c2.2.2.2.2.1 h], fun h => by linarith [c2.2.2.2.2.2 h]⟩
      have hne1 : ¬ (sd1 = true → i + 1 - j < H.d₁) := fun hd1 => c1 ⟨fun _ => by linarith [m3.1],
        fun _ => by linarith [m2.2.1], c2.2.2.1, c2.2.2.2.1,
        fun h => by linarith [c2.2.2.2.2.1 h], hd1⟩
      push Not at hne1
      have hla := ha hne1.1; dsimp [FlatHex.la] at hla
      linarith [m0.2.2.1, m1.2.2.2.2.2, m3.1, hne0, hne1.2]
    · have hne0 : ¬ (sd0 = true → H.d₀ < i - j) := fun hd0 => c0 ⟨fun _ => by linarith [m3.1],
        fun _ => by linarith [m2.2.1], c3.2.2.1, c3.2.2.2.1, hd0,
        fun h => by linarith [c3.2.2.2.2.2 h]⟩
      have hne1 : ¬ (i + 1 < H.y₁) := fun hy => c1 ⟨fun _ => by linarith [m3.1],
        fun _ => by linarith [m2.2.1], by linarith [c3.2.2.1], hy,
        fun h => by linarith [c3.2.2.2.2.1 h], fun h => by linarith [c3.2.2.2.2.2 h]⟩
      push Not at hne0
      have hld := hd hne0.1; dsimp [FlatHex.ld] at hld
      linarith [m0.2.2.2.2.1, m1.2.2.2.1, m2.2.1, hne0.2, hne1]
  · rw [slack_one_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i + 1) ∈ H.verts := add_u1 j i ▸ hmem.2.1
    have m2 : (j + 1, i) ∈ H.verts := add_u1p j i ▸ hmem.2.2.1
    have m3 : (j, i + 1) ∈ H.verts := add_u1m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]
    refine ite_slack_nonneg (fun c2 c3 => ⟨?_, ?_⟩) (fun c2 _ c0 c1 => ?_) (fun _ c3 c0 c1 => ?_)
    · exact ⟨c3.1, fun h => by linarith [c2.2.1 h], c2.2.2.1, c2.2.2.2.1,
        fun _ => by linarith [m2.2.2.2.2.1], fun _ => by linarith [m3.2.2.2.2.2]⟩
    · exact ⟨fun _ => by linarith [m0.1], c2.2.1, c3.2.2.1, c3.2.2.2.1,
        fun _ => by linarith [m2.2.2.2.2.1], fun _ => by linarith [m3.2.2.2.2.2]⟩
    · have hne0 : ¬ (sx0 = true → H.x₀ < j) := fun hx0 => c0 ⟨hx0,
        fun h => by linarith [c2.2.1 h], c2.2.2.1, c2.2.2.2.1,
        fun _ => by linarith [m2.2.2.2.2.1], fun _ => by linarith [m3.2.2.2.2.2]⟩
      have hne1 : ¬ (i + 1 < H.y₁) := fun hy1 => c1 ⟨fun _ => by linarith [m0.1],
        c2.2.1, by linarith [c2.2.2.1], hy1,
        fun _ => by linarith [m2.2.2.2.2.1], fun _ => by linarith [m3.2.2.2.2.2]⟩
      push Not at hne0
      have hlf := hf hne0.1; dsimp [FlatHex.lf] at hlf
      linarith [m0.1, m1.2.2.2.1, m3.2.2.2.2.2, hne0.2, hne1]
    · have hne0 : ¬ (H.y₀ < i) := fun hy0 => c0 ⟨c3.1, fun _ => by linarith [m1.2.1],
        hy0, by linarith [c3.2.2.2.1],
        fun _ => by linarith [m2.2.2.2.2.1], fun _ => by linarith [m3.2.2.2.2.2]⟩
      have hne1 : ¬ (sx1 = true → j + 1 < H.x₁) := fun hx1 => c1 ⟨fun _ => by linarith [m0.1],
        hx1, c3.2.2.1, c3.2.2.2.1,
        fun _ => by linarith [m2.2.2.2.2.1], fun _ => by linarith [m3.2.2.2.2.2]⟩
      push Not at hne1
      have hlc := hc hne1.1; dsimp [FlatHex.lc] at hlc
      linarith [m0.2.2.1, m1.2.1, m2.2.2.2.2.1, hne0, hne1.2]
  · rw [slack_two_apply]; dsimp [indFn]
    have m0 : (j, i) ∈ H.verts := hmem.1
    have m1 : (j + 1, i) ∈ H.verts := add_u2 j i ▸ hmem.2.1
    have m2 : (j, i - 1) ∈ H.verts := add_u2p j i ▸ hmem.2.2.1
    have m3 : (j + 1, i + 1) ∈ H.verts := add_u2m j i ▸ hmem.2.2.2
    simp only [hU _ m0, hU _ m1, hU _ m2, hU _ m3]
    refine ite_slack_nonneg (fun c2 c3 => ⟨?_, ?_⟩) (fun c2 _ c0 c1 => ?_) (fun _ c3 c0 c1 => ?_)
    · exact ⟨c2.1, fun h => by linarith [c3.2.1 h],
        by linarith [m2.2.2.1], by linarith [m3.2.2.2.1],
        fun h => by linarith [c3.2.2.2.2.1 h], fun h => by linarith [c3.2.2.2.2.2 h]⟩
    · exact ⟨fun _ => by linarith [m0.1], c3.2.1,
        by linarith [m2.2.2.1], by linarith [m3.2.2.2.1],
        fun h => by linarith [c2.2.2.2.2.1 h], fun h => by linarith [c2.2.2.2.2.2 h]⟩
    · have hne0 : ¬ (sd1 = true → i - j < H.d₁) := fun hd1 => c0 ⟨c2.1,
        fun _ => by linarith [m1.2.1], by linarith [m2.2.2.1], by linarith [m3.2.2.2.1],
        fun h => by linarith [c2.2.2.2.2.1 h], hd1⟩
      have hne1 : ¬ (sx1 = true → j + 1 < H.x₁) := fun hx1 => c1 ⟨fun _ => by linarith [m0.1],
        hx1, by linarith [m2.2.2.1], by linarith [m3.2.2.2.1],
        fun h => by linarith [c2.2.2.2.2.1 h], fun h => by linarith [c2.2.2.2.2.2 h]⟩
      push Not at hne0 hne1
      have hle := he hne1.1 hne0.1; dsimp [FlatHex.le] at hle
      linarith [m0.2.2.2.2.2, m1.2.1, m3.2.2.2.1, hne0.2, hne1.2]
    · have hne0 : ¬ (sx0 = true → H.x₀ < j) := fun hx0 => c0 ⟨hx0,
        fun h => by linarith [c3.2.1 h], by linarith [m2.2.2.1], by linarith [m3.2.2.2.1],
        fun h => by linarith [c3.2.2.2.2.1 h], fun h => by linarith [c3.2.2.2.2.2 h]⟩
      have hne1 : ¬ (sd0 = true → H.d₀ < i - (j + 1)) := fun hd0 => c1 ⟨fun _ => by linarith [m0.1],
        c3.2.1, by linarith [m2.2.2.1], by linarith [m3.2.2.2.1], hd0,
        fun h => by linarith [c3.2.2.2.2.2 h]⟩
      push Not at hne0 hne1
      have hlb := hb hne0.1 hne1.1; dsimp [FlatHex.lb] at hlb
      linarith [m0.1, m1.2.2.2.2.1, m2.2.2.1, hne0.2, hne1.2]

/-- **Buch Property 5 (`arXiv:math/9810180`, §2)**: the interior of a hexagonal flatspace
(all 6 side lengths ≥ 1) is an increasable subset. -/
theorem isIncreasable_int_of_hex {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {H : FlatHex n} (hH : IsFlatspace n h H)
    (ha : 0 < H.la) (hb : 0 < H.lb) (hc : 0 < H.lc)
    (hd : 0 < H.ld) (he : 0 < H.le) (hf : 0 < H.lf) :
    IsIncreasable n h H.int := by
  refine ⟨⟨(H.x₀ + 1, H.y₀ + 1), ?_⟩, H.int_subset_inner, ?_⟩
  · dsimp [FlatHex.int]
    dsimp [FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro p k hflat
    obtain ⟨F, hF, m0, m1, m2, m3⟩ := exists_flatspace_of_flat hh hflat
    by_cases hEq : F = H
    · subst hEq
      exact slack_hex_subset true true true true
        (fun v _ => by simp [FlatHex.int]) (fun _ => ha) (fun _ _ => hb)
        (fun _ => hc) (fun _ => hd) (fun _ _ => he) (fun _ => hf) m0 m1 m2 m3
    · have hnotin : ∀ v ∈ F.verts, v ∉ H.int := fun v hvF hvH =>
        hEq (flatspace_eq_of_mem_int hH hF hvH hvF).symm
      dsimp [slack, indFn]
      simp [hnotin _ m0, hnotin _ m1, hnotin _ m2, hnotin _ m3]

/-! ### Buch's Proposition 1: marked sides, moving-direction chain, and contradiction -/

/-- A marked side of length `m ≥ 2` oriented non-horizontally (for moving direction `u 2 = (1, 0)`):
either a vertical segment `{x} × [y, y + m]` or a diagonal segment `{(j, j + d) | x ≤ j ≤ x + m}`. -/
inductive MarkedSide (m : ℤ) where
  | vert (x y : ℤ)
  | diag (d x : ℤ)
  deriving DecidableEq

namespace MarkedSide

/-- The open interior vertices of a marked side (omitting its two endpoints). -/
def openVerts {m : ℤ} : MarkedSide m → Set Vtx
  | .vert x y => {v | v.1 = x ∧ y < v.2 ∧ v.2 < y + m}
  | .diag d x => {v | v.2 - v.1 = d ∧ x < v.1 ∧ v.1 < x + m}

/-- Twice the `φ`-midpoint `2·(2·j - i)` of a marked side, which strictly increases at every step
moving right (`+u 2`). -/
def phiMid2 {m : ℤ} : MarkedSide m → ℤ
  | .vert x y => 4 * x - 2 * y - m
  | .diag d x => 2 * x - 2 * d + m

/-- Validity inside `Tri n`: the endpoints lie in `Tri n`, and the side does not lie on `∂ Tri n`
(so `openVerts ⊆ Inner n` and both adjacent unit triangles lie inside `Tri n`). -/
def Valid (n : ℕ) {m : ℤ} : MarkedSide m → Prop
  | .vert x y => 0 < x ∧ x ≤ y ∧ y + m ≤ n
  | .diag d x => 0 < d ∧ 0 ≤ x ∧ x + m + d ≤ n

/-- A marked side of length at least two has an open vertex. -/
theorem openVerts_nonempty {m : ℤ} (hm : 2 ≤ m) (S : MarkedSide m) : S.openVerts.Nonempty := by
  cases S with
  | vert x y => exact ⟨(x, y + 1), rfl, by omega, by omega⟩
  | diag d x => exact ⟨(x + 1, x + 1 + d), by dsimp; omega, by omega, by omega⟩

/-- The open vertices of a valid marked side are interior vertices of `Tri n`. -/
theorem openVerts_subset_inner {n : ℕ} {m : ℤ} (_hm : 2 ≤ m) {S : MarkedSide m}
    (hS : S.Valid n) : S.openVerts ⊆ Inner n := by
  cases S with
  | vert x y =>
    rintro ⟨j, i⟩ ⟨rfl, h1, h2⟩
    rcases hS with ⟨hx, hxy, hyn⟩
    exact ⟨hx, by omega, by omega⟩
  | diag d x =>
    rintro ⟨j, i⟩ ⟨hd, h1, h2⟩
    rcases hS with ⟨hd0, hx0, hxn⟩
    dsimp at hd h1 h2
    exact ⟨by omega, by omega, by omega⟩

/-- The function `phiMid2` is bounded on valid marked sides, so the chains below are finite. -/
theorem phiMid2_bounds {n : ℕ} {m : ℤ} (hm : 2 ≤ m) {S : MarkedSide m} (hS : S.Valid n) :
    -2 * (n : ℤ) ≤ S.phiMid2 ∧ S.phiMid2 ≤ 2 * (n : ℤ) := by
  cases S with
  | vert x y =>
    rcases hS with ⟨hx, hxy, hyn⟩; dsimp [phiMid2]; omega
  | diag d x =>
    rcases hS with ⟨hd, hx, hxn⟩; dsimp [phiMid2]; omega

/-- The marked side `S` is a left side (`a` or `f`) of `H` of length `m`. -/
def IsLeftOf {n : ℕ} {m : ℤ} (S : MarkedSide m) (H : FlatHex n) : Prop :=
  match S with
  | .vert x y => H.x₀ = x ∧ H.y₀ = y ∧ H.la = m
  | .diag d x => H.d₁ = d ∧ H.x₀ = x ∧ H.lf = m

/-- The marked side `S` is a right side (`d` or `c`) of `H` of length `m`. -/
def IsRightOf {n : ℕ} {m : ℤ} (S : MarkedSide m) (H : FlatHex n) : Prop :=
  match S with
  | .vert x y => H.x₁ = x ∧ H.x₁ + H.d₀ = y ∧ H.ld = m
  | .diag d x => H.d₀ = d ∧ H.y₀ - H.d₀ = x ∧ H.lc = m

/-- In a non-degenerate `FlatHex`, the value of `phiMid2` at a left side is less than its value at a
right side. This makes the chain of flatspaces below strictly monotone. -/
theorem phiMid2_lt_of_left_right {n : ℕ} {m : ℤ} (_hm : 2 ≤ m) {H : FlatHex n} (hnd : H.Nondeg)
    {SL SR : MarkedSide m} (hL : SL.IsLeftOf H) (hR : SR.IsRightOf H) :
    SL.phiMid2 < SR.phiMid2 := by
  rcases hnd with ⟨hxn, hyn, hdn⟩
  have h1 := H.la_nonneg; have h2 := H.lb_nonneg; have h3 := H.lc_nonneg
  have h4 := H.ld_nonneg; have h5 := H.le_nonneg; have h6 := H.lf_nonneg
  have v1 := H.hV1; have v2 := H.hV2; have v3 := H.hV3
  have v4 := H.hV4; have v5 := H.hV5; have v6 := H.hV6
  dsimp [FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
  cases SL with
  | vert xl yl =>
    rcases hL with ⟨rfl, rfl, hla⟩
    cases SR with
    | vert xr yr =>
      rcases hR with ⟨rfl, rfl, hld⟩
      dsimp [FlatHex.la, FlatHex.ld, phiMid2] at *; omega
    | diag dr xr =>
      rcases hR with ⟨rfl, rfl, hlc⟩
      dsimp [FlatHex.la, FlatHex.lc, phiMid2] at *; omega
  | diag dl xl =>
    rcases hL with ⟨rfl, rfl, hlf⟩
    cases SR with
    | vert xr yr =>
      rcases hR with ⟨rfl, rfl, hld⟩
      dsimp [FlatHex.lf, FlatHex.ld, phiMid2] at *; omega
    | diag dr xr =>
      rcases hR with ⟨rfl, rfl, hlc⟩
      dsimp [FlatHex.lf, FlatHex.lc, phiMid2] at *; omega

/-- Any flatspace containing an open vertex of `S` equals either the flatspace on the left of `S`
or the flatspace on the right of `S`. -/
theorem eq_left_or_right_of_mem_openVerts {n : ℕ} {h : Vtx → ℚ} {m : ℤ} (_hm : 2 ≤ m)
    {S : MarkedSide m} (_hSv : S.Valid n)
    {HL HR F : FlatHex n} (hHL : IsFlatspace n h HL) (hHR : IsFlatspace n h HR)
    (hF : IsFlatspace n h F) (hS_R : S.IsRightOf HL) (hS_L : S.IsLeftOf HR)
    {v : Vtx} (hvS : v ∈ S.openVerts) (hvF : v ∈ F.verts) :
    F = HL ∨ F = HR := by
  have hL1 := HL.hV1; have hL2 := HL.hV2; have hL3 := HL.hV3
  have hL4 := HL.hV4; have hL5 := HL.hV5; have hL6 := HL.hV6
  have hR1 := HR.hV1; have hR2 := HR.hV2; have hR3 := HR.hV3
  have hR4 := HR.hV4; have hR5 := HR.hV5; have hR6 := HR.hV6
  rcases hHL.1 with ⟨hLx, hLy, hLd⟩
  rcases hHR.1 with ⟨hRx, hRy, hRd⟩
  rcases v with ⟨vx, vy⟩
  rcases FlatHex.exists_unitTri_of_mem hF.1 hvF with
    ⟨j₀, i₀, _, _, _, ha, hb, hc, hv_eq⟩ | ⟨j₀, i₀, _, _, _, ha, hb, hc, hv_eq⟩
  · cases S with
    | vert x y =>
      rcases hvS with ⟨hvx, hy1, hy2⟩; dsimp at hvx hy1 hy2
      rcases hS_R with ⟨hx1L, hyL, hldL⟩
      rcases hS_L with ⟨hx0R, hy0R, hlaR⟩
      dsimp [FlatHex.ld] at hldL; dsimp [FlatHex.la] at hlaR
      rcases hv_eq with hEq | hEq | hEq
      · injection hEq with ej ei
        right; apply flatspace_eq_of_up hF hHR ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        right; apply flatspace_eq_of_up hF hHR ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        left; apply flatspace_eq_of_up hF hHL ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    | diag d x =>
      rcases hvS with ⟨hd, hx1, hx2⟩; dsimp at hd hx1 hx2
      rcases hS_R with ⟨hd0L, hxL, hlcL⟩
      rcases hS_L with ⟨hd1R, hx0R, hlfR⟩
      dsimp [FlatHex.lc] at hlcL; dsimp [FlatHex.lf] at hlfR
      rcases hv_eq with hEq | hEq | hEq
      · injection hEq with ej ei
        left; apply flatspace_eq_of_up hF hHL ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        right; apply flatspace_eq_of_up hF hHR ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        left; apply flatspace_eq_of_up hF hHL ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · cases S with
    | vert x y =>
      rcases hvS with ⟨hvx, hy1, hy2⟩; dsimp at hvx hy1 hy2
      rcases hS_R with ⟨hx1L, hyL, hldL⟩
      rcases hS_L with ⟨hx0R, hy0R, hlaR⟩
      dsimp [FlatHex.ld] at hldL; dsimp [FlatHex.la] at hlaR
      rcases hv_eq with hEq | hEq | hEq
      · injection hEq with ej ei
        right; apply flatspace_eq_of_down hF hHR ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        left; apply flatspace_eq_of_down hF hHL ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        left; apply flatspace_eq_of_down hF hHL ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    | diag d x =>
      rcases hvS with ⟨hd, hx1, hx2⟩; dsimp at hd hx1 hx2
      rcases hS_R with ⟨hd0L, hxL, hlcL⟩
      rcases hS_L with ⟨hd1R, hx0R, hlfR⟩
      dsimp [FlatHex.lc] at hlcL; dsimp [FlatHex.lf] at hlfR
      rcases hv_eq with hEq | hEq | hEq
      · injection hEq with ej ei
        right; apply flatspace_eq_of_down hF hHR ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        left; apply flatspace_eq_of_down hF hHL ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      · injection hEq with ej ei
        right; apply flatspace_eq_of_down hF hHR ha hb hc <;>
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end MarkedSide

/-- The maximum side length of a `FlatHex`. -/
def FlatHex.maxSide {n : ℕ} (H : FlatHex n) : ℤ :=
  max H.la (max H.lb (max H.lc (max H.ld (max H.le H.lf))))

/-- Let `S` be a valid marked side of length `m ≥ 2` on the right of a flatspace, where no flatspace
has a side longer than `m`. Then the unit triangles to the right of `S` that have an edge on `S` lie
in a single flatspace `HR`, and `S` is a left side of `HR`. -/
private theorem exists_right_flatspace {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    {S : MarkedSide m} (hSv : S.Valid n)
    {HL : FlatHex n} (hHL : IsFlatspace n h HL) (hSR : S.IsRightOf HL) :
    ∃ HR : FlatHex n, IsFlatspace n h HR ∧ S.IsLeftOf HR := by
  -- Let `HR` be the flatspace of the first unit triangle to the right of `S`, with affine function
  -- `A_R`. It contains an edge of `S`, so `h - A_R` vanishes at two consecutive points of `S`.
  -- The height `h` is affine along `S`, because `S` lies in `HL`. Hence `h - A_R` is affine along
  -- `S` and vanishes on all of `S`.
  cases S with
  | vert x y =>
    rcases hSv with ⟨hx, hxy, hyn⟩
    rcases hSR with ⟨hx1L, hyL, hldL⟩
    obtain ⟨HR, hHR, ha, hb, hc⟩ := exists_flatspace_up hh (j₀ := x) (i₀ := y)
      (by omega) (by omega) (by omega)
    rcases hHL with ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    have hHL' : IsFlatspace n h HL := ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    rcases hHR with ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    have hHR' : IsFlatspace n h HR := ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    -- Show `bL = bR` and `h(x, i) = A_R(x, i)` for all `y ≤ i ≤ y + m`
    have hS_in_L : ∀ i : ℤ, y ≤ i → i ≤ y + m → (x, i) ∈ HL.verts := fun i hi1 hi2 => by
      dsimp [FlatHex.ld] at hldL
      refine ⟨by linarith [HL.hV1, HL.hV2, hx1L], by omega,
              by linarith [HL.hV1, HL.hV2, hyL, hx1L], by omega,
              by omega, by linarith [HL.hV3, HL.hV4, HL.hV5, HL.hV6, hyL, hx1L, hldL]⟩
    have eL0 := ((hiffL _).mp (hS_in_L y le_rfl (by omega))).2
    have eL1 := ((hiffL _).mp (hS_in_L (y + 1) (by omega) (by omega))).2
    have eR0 := ((hiffR _).mp ha).2
    have eR1 := ((hiffR _).mp hb).2
    dsimp at eL0 eL1 eR0 eR1; push_cast at eL0 eL1 eR0 eR1
    have hb_eq : bR = bL := by linarith
    have hS_in_R : ∀ i : ℤ, y ≤ i → i ≤ y + m → (x, i) ∈ HR.verts := fun i hi1 hi2 => by
      have eLi := ((hiffL _).mp (hS_in_L i hi1 hi2)).2
      refine (hiffR _).mpr ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      dsimp at eLi ⊢; subst hb_eq; linarith
    have hx0R : HR.x₀ = x := by
      have hle' : HR.x₀ ≤ x := ha.1
      by_contra hne
      have hlt : HR.x₀ < x := lt_of_le_of_ne hle' hne
      have hm1 : (x - 1, y) ∈ HR.verts :=
        ⟨by omega, by linarith [ha.2.1], ha.2.2.1, ha.2.2.2.1,
         by linarith [ha.2.2.2.2.1], by linarith [hb.2.2.2.2.2]⟩
      have hm2 : (x - 1, y + 1) ∈ HR.verts :=
        ⟨by omega, by linarith [ha.2.1], hb.2.2.1, hb.2.2.2.1,
         by linarith [hb.2.2.2.2.1],
         by linarith [(hS_in_R (y + 2) (by omega) (by omega)).2.2.2.2.2]⟩
      have hL1 : (x - 1, y) ∈ HL.verts :=
        ⟨by linarith [hndL.1, hx1L], by omega,
         by linarith [(hS_in_L y le_rfl (by omega)).2.2.1],
         by linarith [(hS_in_L y le_rfl (by omega)).2.2.2.1],
         by linarith [(hS_in_L y le_rfl (by omega)).2.2.2.2.1],
         by linarith [(hS_in_L (y + 1) (by omega) (by omega)).2.2.2.2.2]⟩
      have hL2 : (x - 1, y + 1) ∈ HL.verts :=
        ⟨by linarith [hndL.1, hx1L], by omega,
         by linarith [(hS_in_L (y + 1) (by omega) (by omega)).2.2.1],
         by linarith [(hS_in_L (y + 1) (by omega) (by omega)).2.2.2.1],
         by linarith [(hS_in_L (y + 1) (by omega) (by omega)).2.2.2.2.1],
         by linarith [(hS_in_L (y + 2) (by omega) (by omega)).2.2.2.2.2]⟩
      have hL3 := hS_in_L (y + 1) (by omega) (by omega)
      have hEq := flatspace_eq_of_up hHR' hHL' hm1 hm2 (by simpa [sub_add_cancel] using hb)
        hL1 hL2 (by simpa [sub_add_cancel] using hL3)
      have : (x + 1, y + 1) ∈ HL.verts := hEq ▸ hc
      linarith [this.2.1, hx1L]
    have hms := hmax HR hHR'
    have hla_le : HR.la ≤ m := le_trans (le_max_left _ _) hms
    have hy0_le : HR.y₀ ≤ y := ha.2.2.1
    have hd1_ge : y + m - x ≤ HR.d₁ := by
      have := (hS_in_R (y + m) (by omega) le_rfl).2.2.2.2.2; dsimp at this; omega
    dsimp [FlatHex.la] at hla_le
    refine ⟨HR, hHR', hx0R, by omega, by dsimp [FlatHex.la]; omega⟩
  | diag d x =>
    rcases hSv with ⟨hd0, hx0, hxn⟩
    rcases hSR with ⟨hd0L, hxL, hlcL⟩
    obtain ⟨HR, hHR, ha, hb, hc⟩ := exists_flatspace_down hh (j₀ := x) (i₀ := x + d)
      (by omega) (by omega) (by omega)
    rcases hHL with ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    have hHL' : IsFlatspace n h HL := ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    rcases hHR with ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    have hHR' : IsFlatspace n h HR := ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    have hS_in_L : ∀ j : ℤ, x ≤ j → j ≤ x + m → (j, j + d) ∈ HL.verts := fun j hj1 hj2 => by
      dsimp [FlatHex.lc] at hlcL
      refine ⟨by linarith [HL.hV1, hxL], by omega,
              by linarith [hxL, hd0L], by linarith [HL.hV3, hxL, hd0L, hlcL],
              by omega, by linarith [hndL.2.2, hd0L]⟩
    have eL0 := ((hiffL _).mp (hS_in_L x le_rfl (by omega))).2
    have eL1 := ((hiffL _).mp (hS_in_L (x + 1) (by omega) (by omega))).2
    have eR0 := ((hiffR _).mp ha).2
    have eR1 := ((hiffR _).mp hc).2
    have hcomm : x + 1 + d = x + d + 1 := by ring
    rw [hcomm] at eL1
    dsimp at eL0 eL1 eR0 eR1; push_cast at eL0 eL1 eR0 eR1
    have hab_eq : aR + bR = aL + bL := by linarith
    have hS_in_R : ∀ j : ℤ, x ≤ j → j ≤ x + m → (j, j + d) ∈ HR.verts := fun j hj1 hj2 => by
      have eLj := ((hiffL _).mp (hS_in_L j hj1 hj2)).2
      refine (hiffR _).mpr ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      dsimp at eLj ⊢; push_cast at eLj ⊢
      have hdiff : cR + aR * (j : ℚ) + bR * ((j : ℚ) + (d : ℚ)) -
          (cL + aL * (j : ℚ) + bL * ((j : ℚ) + (d : ℚ))) =
          (cR + aR * (x : ℚ) + bR * ((x : ℚ) + (d : ℚ)) -
            (cL + aL * (x : ℚ) + bL * ((x : ℚ) + (d : ℚ)))) +
          ((aR + bR) - (aL + bL)) * ((j : ℚ) - (x : ℚ)) := by ring
      rw [hab_eq, sub_self, zero_mul, add_zero] at hdiff; linarith
    have hd1R : HR.d₁ = d := by
      have hge' : d ≤ HR.d₁ := by have := ha.2.2.2.2.2; dsimp at this; omega
      by_contra hne
      have hgt : d < HR.d₁ := lt_of_le_of_ne hge' (Ne.symm hne)
      have hm1 : (x, x + d + 1) ∈ HR.verts :=
        ⟨ha.1, ha.2.1, by linarith [ha.2.2.1], by linarith [hc.2.2.2.1],
         by linarith [ha.2.2.2.2.1], by omega⟩
      have hL1 : (x, x + d + 1) ∈ HL.verts :=
        ⟨(hS_in_L x le_rfl (by omega)).1, (hS_in_L x le_rfl (by omega)).2.1,
         by linarith [(hS_in_L x le_rfl (by omega)).2.2.1],
         by linarith [(hS_in_L (x + 1) (by omega) (by omega)).2.2.2.1],
         by omega, by linarith [hndL.2.2, hd0L]⟩
      have hEq := flatspace_eq_of_up hHR' hHL'
        ha hm1 hc (hS_in_L x le_rfl (by omega)) hL1 (hcomm ▸ hS_in_L (x + 1) (by omega) (by omega))
      have : (x + 1, x + d) ∈ HL.verts := hEq ▸ hb
      have := this.2.2.2.2.1; dsimp at this; omega
    have hms := hmax HR hHR'
    have hlf_le : HR.lf ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
    have hx0_le : HR.x₀ ≤ x := ha.1
    have hy1_ge : x + m + d ≤ HR.y₁ := by
      have := (hS_in_R (x + m) (by omega) le_rfl).2.2.2.1; dsimp at this; omega
    dsimp [FlatHex.lf] at hlf_le
    refine ⟨HR, hHR', hd1R, by omega, by dsimp [FlatHex.lf]; omega⟩

/-- The reflected statement: if `S` is a left side of a flatspace, then the unit triangles to the
left of `S` lie in a single flatspace `HL`, and `S` is a right side of `HL`. -/
private theorem exists_left_flatspace {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    {S : MarkedSide m} (hSv : S.Valid n)
    {HR : FlatHex n} (hHR : IsFlatspace n h HR) (hSL : S.IsLeftOf HR) :
    ∃ HL : FlatHex n, IsFlatspace n h HL ∧ S.IsRightOf HL := by
  cases S with
  | vert x y =>
    rcases hSv with ⟨hx, hxy, hyn⟩
    rcases hSL with ⟨hx0R, hy0R, hlaR⟩
    obtain ⟨HL, hHL, ha, hb, hc⟩ := exists_flatspace_down hh (j₀ := x - 1) (i₀ := y)
      (by omega) (by omega) (by omega)
    have hbb : (x, y) ∈ HL.verts := by simpa [sub_add_cancel] using hb
    have hcc : (x, y + 1) ∈ HL.verts := by simpa [sub_add_cancel] using hc
    rcases hHR with ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    have hHR' : IsFlatspace n h HR := ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    rcases hHL with ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    have hHL' : IsFlatspace n h HL := ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    have hS_in_R : ∀ i : ℤ, y ≤ i → i ≤ y + m → (x, i) ∈ HR.verts := fun i hi1 hi2 => by
      dsimp [FlatHex.la] at hlaR
      refine ⟨by omega, by linarith [HR.hV1, HR.hV2, hx0R],
              by omega, by linarith [HR.hV5, hlaR, hx0R, hy0R],
              by linarith [HR.hV1, hx0R, hy0R], by omega⟩
    have eR0 := ((hiffR _).mp (hS_in_R y le_rfl (by omega))).2
    have eR1 := ((hiffR _).mp (hS_in_R (y + 1) (by omega) (by omega))).2
    have eL0 := ((hiffL _).mp hbb).2
    have eL1 := ((hiffL _).mp hcc).2
    dsimp at eR0 eR1 eL0 eL1; push_cast at eR0 eR1 eL0 eL1
    have hb_eq : bL = bR := by linarith
    have hS_in_L : ∀ i : ℤ, y ≤ i → i ≤ y + m → (x, i) ∈ HL.verts := fun i hi1 hi2 => by
      have eRi := ((hiffR _).mp (hS_in_R i hi1 hi2)).2
      refine (hiffL _).mpr ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      dsimp at eRi ⊢; subst hb_eq; linarith
    have hx1L : HL.x₁ = x := by
      have hge' : x ≤ HL.x₁ := hbb.2.1
      by_contra hne
      have hgt : x < HL.x₁ := lt_of_le_of_ne hge' (Ne.symm hne)
      have hm3 : (x + 1, y + 1) ∈ HL.verts :=
        ⟨by linarith [hbb.1], by omega, hcc.2.2.1, hcc.2.2.2.1,
         by linarith [hbb.2.2.2.2.1], by linarith [hcc.2.2.2.2.2]⟩
      have hR3 : (x + 1, y + 1) ∈ HR.verts :=
        ⟨by omega, by linarith [hndR.1, hx0R],
         by linarith [(hS_in_R (y + 1) (by omega) (by omega)).2.2.1],
         by linarith [(hS_in_R (y + 1) (by omega) (by omega)).2.2.2.1],
         by linarith [(hS_in_R y le_rfl (by omega)).2.2.2.2.1],
         by linarith [(hS_in_R (y + 1) (by omega) (by omega)).2.2.2.2.2]⟩
      have hEq := flatspace_eq_of_up hHL' hHR'
        hbb hcc hm3 (hS_in_R y le_rfl (by omega)) (hS_in_R (y + 1) (by omega) (by omega)) hR3
      have : (x - 1, y) ∈ HR.verts := hEq ▸ ha
      linarith [this.1, hx0R]
    have hms := hmax HL hHL'
    have hld_le : HL.ld ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
    have hy1_ge : y + m ≤ HL.y₁ := (hS_in_L (y + m) (by omega) le_rfl).2.2.2.1
    have hd0_le : HL.d₀ ≤ y - x := by have := hbb.2.2.2.2.1; dsimp at this; omega
    dsimp [FlatHex.ld] at hld_le
    refine ⟨HL, hHL', hx1L, by omega, by dsimp [FlatHex.ld]; omega⟩
  | diag d x =>
    rcases hSv with ⟨hd0, hx0, hxn⟩
    rcases hSL with ⟨hd1R, hx0R, hlfR⟩
    obtain ⟨HL, hHL, ha, hb, hc⟩ := exists_flatspace_up hh (j₀ := x) (i₀ := x + d)
      (by omega) (by omega) (by omega)
    rcases hHR with ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    have hHR' : IsFlatspace n h HR := ⟨hndR, cR, aR, bR, hleR, hiffR⟩
    rcases hHL with ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    have hHL' : IsFlatspace n h HL := ⟨hndL, cL, aL, bL, hleL, hiffL⟩
    have hS_in_R : ∀ j : ℤ, x ≤ j → j ≤ x + m → (j, j + d) ∈ HR.verts := fun j hj1 hj2 => by
      dsimp [FlatHex.lf] at hlfR
      refine ⟨by omega, by linarith [HR.hV2, HR.hV3, HR.hV4, HR.hV5, hlfR, hx0R, hd1R],
              by linarith [HR.hV6, hx0R, hd1R], by omega,
              by linarith [hndR.2.2, hd1R], by omega⟩
    have eR0 := ((hiffR _).mp (hS_in_R x le_rfl (by omega))).2
    have eR1 := ((hiffR _).mp (hS_in_R (x + 1) (by omega) (by omega))).2
    have eL0 := ((hiffL _).mp ha).2
    have eL1 := ((hiffL _).mp hc).2
    have hcomm : x + 1 + d = x + d + 1 := by ring
    rw [hcomm] at eR1
    dsimp at eR0 eR1 eL0 eL1; push_cast at eR0 eR1 eL0 eL1
    have hab_eq : aL + bL = aR + bR := by linarith
    have hS_in_L : ∀ j : ℤ, x ≤ j → j ≤ x + m → (j, j + d) ∈ HL.verts := fun j hj1 hj2 => by
      have eRj := ((hiffR _).mp (hS_in_R j hj1 hj2)).2
      refine (hiffL _).mpr ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      dsimp at eRj ⊢; push_cast at eRj ⊢
      have hdiff : cL + aL * (j : ℚ) + bL * ((j : ℚ) + (d : ℚ)) -
          (cR + aR * (j : ℚ) + bR * ((j : ℚ) + (d : ℚ))) =
          (cL + aL * (x : ℚ) + bL * ((x : ℚ) + (d : ℚ)) -
            (cR + aR * (x : ℚ) + bR * ((x : ℚ) + (d : ℚ)))) +
          ((aL + bL) - (aR + bR)) * ((j : ℚ) - (x : ℚ)) := by ring
      rw [hab_eq, sub_self, zero_mul, add_zero] at hdiff; linarith
    have hd0L : HL.d₀ = d := by
      have hle' : HL.d₀ ≤ d := by have := ha.2.2.2.2.1; dsimp at this; omega
      by_contra hne
      have hlt : HL.d₀ < d := lt_of_le_of_ne hle' hne
      have hm2 : (x + 1, x + d) ∈ HL.verts :=
        ⟨by linarith [ha.1], hc.2.1, ha.2.2.1, ha.2.2.2.1, by omega, by linarith [ha.2.2.2.2.2]⟩
      have hR2 : (x + 1, x + d) ∈ HR.verts :=
        ⟨by omega, (hS_in_R (x + 1) (by omega) (by omega)).2.1,
         (hS_in_R x le_rfl (by omega)).2.2.1, (hS_in_R x le_rfl (by omega)).2.2.2.1,
         by linarith [hndR.2.2, hd1R], by omega⟩
      have hEq := flatspace_eq_of_down hHL' hHR'
        ha hm2 hc (hS_in_R x le_rfl (by omega)) hR2 (hcomm ▸ hS_in_R (x + 1) (by omega) (by omega))
      have : (x, x + d + 1) ∈ HR.verts := hEq ▸ hb
      have := this.2.2.2.2.2; dsimp at this; omega
    have hms := hmax HL hHL'
    have hlc_le : HL.lc ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
    have hy0_le : HL.y₀ ≤ x + d := ha.2.2.1
    have hx1_ge : x + m ≤ HL.x₁ := (hS_in_L (x + m) (by omega) le_rfl).2.1
    dsimp [FlatHex.lc] at hlc_le
    refine ⟨HL, hHL', hd0L, by omega, by dsimp [FlatHex.lc]; omega⟩

/-- Classification of a non-hexagonal flatspace `H` with sides of length at most `m` that is entered
from the left across `SL`. Either it has a valid marked side `SR` on the right (a triangle or a
parallelogram), or the chain stops at `H` (a trapezoid or a pentagon, whose sharp corners are at the
endpoints of `SL`). -/
private theorem classify_right_step {n : ℕ} {h : Vtx → ℚ} (hr : IsRegularBdry n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    (hnohex : ∀ F : FlatHex n, IsFlatspace n h F →
      ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf))
    {H : FlatHex n} (hH : IsFlatspace n h H)
    {SL : MarkedSide m} (hSL : SL.IsLeftOf H) :
    (∃ SR : MarkedSide m, SR.Valid n ∧ SR.IsRightOf H ∧
      ∀ U : Set Vtx, (∀ v ∈ H.verts, v ∈ U ↔ (v ∈ H.int ∨ v ∈ SL.openVerts ∨ v ∈ SR.openVerts)) →
        ∀ p k, p ∈ H.verts → p + u k ∈ H.verts → p + u (k + 1) ∈ H.verts → p + u (k - 1) ∈ H.verts →
          0 ≤ slack (indFn U) p k) ∨
    (∀ U : Set Vtx, (∀ v ∈ H.verts, v ∈ U ↔ (v ∈ H.int ∨ v ∈ SL.openVerts)) →
      ∀ p k, p ∈ H.verts → p + u k ∈ H.verts → p + u (k + 1) ∈ H.verts → p + u (k - 1) ∈ H.verts →
        0 ≤ slack (indFn U) p k) := by
  have hms := hmax H hH
  have hla_le : H.la ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hlb_le : H.lb ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hlc_le : H.lc ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hld_le : H.ld ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hle_le : H.le ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hlf_le : H.lf ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hnn_a := H.la_nonneg; have hnn_b := H.lb_nonneg; have hnn_c := H.lc_nonneg
  have hnn_d := H.ld_nonneg; have hnn_e := H.le_nonneg; have hnn_f := H.lf_nonneg
  have hpy := H.perim_y; have hpx := H.perim_x; have hpd := H.perim_d
  have hnh := hnohex H hH
  rcases hH.1 with ⟨hxn, hyn, hdn⟩
  cases SL with
  | vert x y =>
    rcases hSL with ⟨hx0, hy0, hla⟩
    by_cases hcont : H.ld = m ∨ H.lc = m ∧ H.ld = 0
    · left
      rcases hcont with hld | ⟨hlc, hld0⟩
      · -- Parallelogram (`la = ld = m`): either `lc = lf = 0` (slab_y) or `lb = le = 0` (slab_d)
        let SR : MarkedSide m := .vert H.x₁ (H.x₁ + H.d₀)
        have hSRv : SR.Valid n := ⟨by linarith [H.hx₀], by linarith [H.hd₀],
          by dsimp [FlatHex.ld] at hld; linarith [H.hy₁]⟩
        have hSRr : SR.IsRightOf H := ⟨rfl, rfl, hld⟩
        refine ⟨SR, hSRv, hSRr, fun U hU p k h0 h1 h2 h3 => ?_⟩
        by_cases hlb0 : H.lb = 0
        · -- `lb = le = 0, lc = lf > 0`: `U ∩ H = {d₀ < i - j < d₁}`
          have hle0 : H.le = 0 := by omega
          apply slack_slab_d (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv
          rw [hU _ hv]
          rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SR, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
        · -- `lb = le > 0, lc = lf = 0`: `U ∩ H = {y₀ < i < y₁}`
          have hlc0 : H.lc = 0 := by omega
          have hlf0 : H.lf = 0 := by omega
          apply slack_slab_y (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv
          rw [hU _ hv]
          rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SR, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
      · -- Upward triangle `(m, 0, m, 0, m, 0)`: `U ∩ H = {y₀ < i < y₁}`
        let SR : MarkedSide m := .diag H.d₀ (H.y₀ - H.d₀)
        have hd0_pos : 0 < H.d₀ := by
          by_contra h0; have hd0 : H.d₀ = 0 := by linarith [H.hd₀]
          have := lc_le_one_of_d0_eq_zero hr hH hd0; omega
        have hSRv : SR.Valid n := ⟨hd0_pos, by linarith [H.hx₀, H.hV1],
          by dsimp [FlatHex.lc] at hlc; linarith [H.hV3, H.hy₁]⟩
        have hSRr : SR.IsRightOf H := ⟨rfl, rfl, hlc⟩
        refine ⟨SR, hSRv, hSRr, fun U hU p k h0 h1 h2 h3 => ?_⟩
        apply slack_slab_y (H := H) _ h0 h1 h2 h3
        intro ⟨j, i⟩ hv
        rw [hU _ hv]
        rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
        dsimp [FlatHex.int, MarkedSide.openVerts, SR, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
        omega
    · -- Stopping case (trapezoid or pentagon): `lc > 0, ld > 0, le > 0`, `sx0 = false`.
      right
      intro U hU p k h0 h1 h2 h3
      have hpos : 0 < H.la ∧ 0 < H.lc ∧ 0 < H.ld ∧ 0 < H.le := by omega
      apply slack_hex_subset false true true true _ (fun _ => hpos.1) (fun h => by cases h)
        (fun _ => hpos.2.1) (fun _ => hpos.2.2.1) (fun _ _ => hpos.2.2.2) (fun h => by cases h)
        h0 h1 h2 h3
      intro ⟨j, i⟩ hv
      rw [hU _ hv]
      rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp [FlatHex.int, MarkedSide.openVerts, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
      constructor
      · rintro (hI | hS)
        · exact ⟨(fun h => nomatch h), fun _ => hI.2.1, hI.2.2.1, hI.2.2.2.1, fun _ => hI.2.2.2.2.1, fun _ => hI.2.2.2.2.2⟩
        · exact ⟨(fun h => nomatch h), fun _ => by omega, by omega, by omega, fun _ => by omega, fun _ => by omega⟩
      · rintro ⟨_, b2, b3, b4, b5, b6⟩
        have hb2 := b2 rfl; have hb5 := b5 rfl; have hb6 := b6 rfl
        by_cases hj : H.x₀ < j
        · left; exact ⟨hj, hb2, b3, b4, hb5, hb6⟩
        · right; exact ⟨by omega, by omega, by omega⟩
  | diag d x =>
    rcases hSL with ⟨hd1, hx0, hlf⟩
    by_cases hcont : H.lc = m ∨ H.ld = m ∧ H.lc = 0
    · left
      rcases hcont with hlc | ⟨hld, hlc0⟩
      · -- Parallelogram (`lf = lc = m`): either `la = ld = 0` (slab_y) or `lb = le = 0` (slab_x)
        let SR : MarkedSide m := .diag H.d₀ (H.y₀ - H.d₀)
        have hd0_pos : 0 < H.d₀ := by
          by_contra h0; have hd0 : H.d₀ = 0 := by linarith [H.hd₀]
          have := lc_le_one_of_d0_eq_zero hr hH hd0; omega
        have hSRv : SR.Valid n := ⟨hd0_pos, by linarith [H.hx₀, H.hV1],
          by dsimp [FlatHex.lc] at hlc; linarith [H.hV3, H.hy₁]⟩
        have hSRr : SR.IsRightOf H := ⟨rfl, rfl, hlc⟩
        refine ⟨SR, hSRv, hSRr, fun U hU p k h0 h1 h2 h3 => ?_⟩
        by_cases hlb0 : H.lb = 0
        · -- `lb = le = 0, la = ld > 0`: `U ∩ H = {x₀ < j < x₁}`
          apply slack_slab_x (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv
          rw [hU _ hv]
          rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SR, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
        · -- `la = ld = 0, lb = le > 0`: `U ∩ H = {y₀ < i < y₁}`
          apply slack_slab_y (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv
          rw [hU _ hv]
          rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SR, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
      · -- Downward triangle `(0, m, 0, m, 0, m)`: `U ∩ H = {y₀ < i < y₁}`
        let SR : MarkedSide m := .vert H.x₁ (H.x₁ + H.d₀)
        have hSRv : SR.Valid n := ⟨by linarith [H.hx₀], by linarith [H.hd₀],
          by dsimp [FlatHex.ld] at hld; linarith [H.hy₁]⟩
        have hSRr : SR.IsRightOf H := ⟨rfl, rfl, hld⟩
        refine ⟨SR, hSRv, hSRr, fun U hU p k h0 h1 h2 h3 => ?_⟩
        apply slack_slab_y (H := H) _ h0 h1 h2 h3
        intro ⟨j, i⟩ hv
        rw [hU _ hv]
        rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
        dsimp [FlatHex.int, MarkedSide.openVerts, SR, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
        omega
    · -- Stopping case across `f`: `lb > 0, lc > 0, ld > 0, lf > 0`, `sd1 = false`.
      right
      intro U hU p k h0 h1 h2 h3
      have hpos : 0 < H.lb ∧ 0 < H.lc ∧ 0 < H.ld ∧ 0 < H.lf := by omega
      apply slack_hex_subset true true true false _ (fun h => by cases h) (fun _ _ => hpos.1)
        (fun _ => hpos.2.1) (fun _ => hpos.2.2.1) (fun _ h => by cases h) (fun _ => hpos.2.2.2)
        h0 h1 h2 h3
      intro ⟨j, i⟩ hv
      rw [hU _ hv]
      rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp [FlatHex.int, MarkedSide.openVerts, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
      constructor
      · rintro (hI | hS)
        · exact ⟨fun _ => hI.1, fun _ => hI.2.1, hI.2.2.1, hI.2.2.2.1, fun _ => hI.2.2.2.2.1, fun h => nomatch h⟩
        · exact ⟨fun _ => by omega, fun _ => by omega, by omega, by omega, fun _ => by omega, fun h => nomatch h⟩
      · rintro ⟨b1, b2, b3, b4, b5, _⟩
        have hb1 := b1 rfl; have hb2 := b2 rfl; have hb5 := b5 rfl
        by_cases hd : i - j < H.d₁
        · left; exact ⟨hb1, hb2, b3, b4, hb5, hd⟩
        · right; exact ⟨by omega, by omega, by omega⟩

/-- The reflected classification for a flatspace entered from the right across `SR`: either it has a
valid marked side `SL` on the left, or the chain stops. -/
private theorem classify_left_step {n : ℕ} {h : Vtx → ℚ} (hr : IsRegularBdry n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    (hnohex : ∀ F : FlatHex n, IsFlatspace n h F →
      ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf))
    {H : FlatHex n} (hH : IsFlatspace n h H)
    {SR : MarkedSide m} (hSR : SR.IsRightOf H) :
    (∃ SL : MarkedSide m, SL.Valid n ∧ SL.IsLeftOf H ∧
      ∀ U : Set Vtx, (∀ v ∈ H.verts, v ∈ U ↔ (v ∈ H.int ∨ v ∈ SL.openVerts ∨ v ∈ SR.openVerts)) →
        ∀ p k, p ∈ H.verts → p + u k ∈ H.verts → p + u (k + 1) ∈ H.verts → p + u (k - 1) ∈ H.verts →
          0 ≤ slack (indFn U) p k) ∨
    (∀ U : Set Vtx, (∀ v ∈ H.verts, v ∈ U ↔ (v ∈ H.int ∨ v ∈ SR.openVerts)) →
      ∀ p k, p ∈ H.verts → p + u k ∈ H.verts → p + u (k + 1) ∈ H.verts → p + u (k - 1) ∈ H.verts →
        0 ≤ slack (indFn U) p k) := by
  have hms := hmax H hH
  have hla_le : H.la ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hlb_le : H.lb ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hlc_le : H.lc ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hld_le : H.ld ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hle_le : H.le ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hlf_le : H.lf ≤ m := by dsimp [FlatHex.maxSide] at hms; omega
  have hnn_a := H.la_nonneg; have hnn_b := H.lb_nonneg; have hnn_c := H.lc_nonneg
  have hnn_d := H.ld_nonneg; have hnn_e := H.le_nonneg; have hnn_f := H.lf_nonneg
  have hpy := H.perim_y; have hpx := H.perim_x; have hpd := H.perim_d
  have hnh := hnohex H hH
  rcases hH.1 with ⟨hxn, hyn, hdn⟩
  cases SR with
  | vert x y =>
    rcases hSR with ⟨hx1, hyR, hld⟩
    by_cases hcont : H.la = m ∨ H.lf = m ∧ H.la = 0
    · left
      rcases hcont with hla | ⟨hlf, hla0⟩
      · -- Parallelogram (`la = ld = m`)
        let SL : MarkedSide m := .vert H.x₀ H.y₀
        have hx0_pos : 0 < H.x₀ := by
          by_contra h0; have hx0 : H.x₀ = 0 := by linarith [H.hx₀]
          have := la_le_one_of_x0_eq_zero hr hH hx0; omega
        have hSLv : SL.Valid n := ⟨hx0_pos, by linarith [H.hd₀, H.hV1],
          by dsimp [FlatHex.la] at hla; linarith [H.hV5, H.hy₁]⟩
        have hSLl : SL.IsLeftOf H := ⟨rfl, rfl, hla⟩
        refine ⟨SL, hSLv, hSLl, fun U hU p k h0 h1 h2 h3 => ?_⟩
        by_cases hlb0 : H.lb = 0
        · apply slack_slab_d (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SL, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
        · apply slack_slab_y (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SL, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
      · -- Downward triangle `(0, m, 0, m, 0, m)`
        let SL : MarkedSide m := .diag H.d₁ H.x₀
        have hSLv : SL.Valid n := ⟨by linarith [H.hd₀], H.hx₀,
          by dsimp [FlatHex.lf] at hlf; linarith [H.hy₁]⟩
        have hSLl : SL.IsLeftOf H := ⟨rfl, rfl, hlf⟩
        refine ⟨SL, hSLv, hSLl, fun U hU p k h0 h1 h2 h3 => ?_⟩
        apply slack_slab_y (H := H) _ h0 h1 h2 h3
        intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
        dsimp [FlatHex.int, MarkedSide.openVerts, SL, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
        omega
    · -- Stopping case on the right side `d`: `la > 0, lb > 0, ld > 0, lf > 0`, `sx1 = false`.
      right
      intro U hU p k h0 h1 h2 h3
      have hpos : 0 < H.la ∧ 0 < H.lb ∧ 0 < H.ld ∧ 0 < H.lf := by omega
      apply slack_hex_subset true false true true _ (fun _ => hpos.1) (fun _ _ => hpos.2.1)
        (fun h => by cases h) (fun _ => hpos.2.2.1) (fun h => by cases h) (fun _ => hpos.2.2.2)
        h0 h1 h2 h3
      intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp [FlatHex.int, MarkedSide.openVerts, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
      constructor
      · rintro (hI | hS)
        · exact ⟨fun _ => hI.1, (fun h => nomatch h), hI.2.2.1, hI.2.2.2.1, fun _ => hI.2.2.2.2.1, fun _ => hI.2.2.2.2.2⟩
        · exact ⟨fun _ => by omega, (fun h => nomatch h), by omega, by omega, fun _ => by omega, fun _ => by omega⟩
      · rintro ⟨b1, _, b3, b4, b5, b6⟩
        have hb1 := b1 rfl; have hb5 := b5 rfl; have hb6 := b6 rfl
        by_cases hj : j < H.x₁
        · left; exact ⟨hb1, hj, b3, b4, hb5, hb6⟩
        · right; exact ⟨by omega, by omega, by omega⟩
  | diag d x =>
    rcases hSR with ⟨hd0, hxR, hlc⟩
    by_cases hcont : H.lf = m ∨ H.la = m ∧ H.lf = 0
    · left
      rcases hcont with hlf | ⟨hla, hlf0⟩
      · -- Parallelogram (`lf = lc = m`)
        let SL : MarkedSide m := .diag H.d₁ H.x₀
        have hSLv : SL.Valid n := ⟨by linarith [H.hd₀], H.hx₀,
          by dsimp [FlatHex.lf] at hlf; linarith [H.hy₁]⟩
        have hSLl : SL.IsLeftOf H := ⟨rfl, rfl, hlf⟩
        refine ⟨SL, hSLv, hSLl, fun U hU p k h0 h1 h2 h3 => ?_⟩
        by_cases hlb0 : H.lb = 0
        · apply slack_slab_x (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SL, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
        · apply slack_slab_y (H := H) _ h0 h1 h2 h3
          intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
          dsimp [FlatHex.int, MarkedSide.openVerts, SL, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
          omega
      · -- Upward triangle `(m, 0, m, 0, m, 0)`
        let SL : MarkedSide m := .vert H.x₀ H.y₀
        have hx0_pos : 0 < H.x₀ := by
          by_contra h0; have hx0 : H.x₀ = 0 := by linarith [H.hx₀]
          have := la_le_one_of_x0_eq_zero hr hH hx0; omega
        have hSLv : SL.Valid n := ⟨hx0_pos, by linarith [H.hd₀, H.hV1],
          by dsimp [FlatHex.la] at hla; linarith [H.hV5, H.hy₁]⟩
        have hSLl : SL.IsLeftOf H := ⟨rfl, rfl, hla⟩
        refine ⟨SL, hSLv, hSLl, fun U hU p k h0 h1 h2 h3 => ?_⟩
        apply slack_slab_y (H := H) _ h0 h1 h2 h3
        intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
        dsimp [FlatHex.int, MarkedSide.openVerts, SL, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
        omega
    · -- Stopping case on the right side `c`: `la > 0, lc > 0, le > 0, lf > 0`, `sd0 = false`.
      right
      intro U hU p k h0 h1 h2 h3
      have hpos : 0 < H.la ∧ 0 < H.lc ∧ 0 < H.le ∧ 0 < H.lf := by omega
      apply slack_hex_subset true true false true _ (fun _ => hpos.1) (fun _ h => by cases h)
        (fun _ => hpos.2.1) (fun h => by cases h) (fun _ _ => hpos.2.2.1) (fun _ => hpos.2.2.2)
        h0 h1 h2 h3
      intro ⟨j, i⟩ hv; rw [hU _ hv]; rcases hv with ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp [FlatHex.int, MarkedSide.openVerts, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
      constructor
      · rintro (hI | hS)
        · exact ⟨fun _ => hI.1, fun _ => hI.2.1, hI.2.2.1, hI.2.2.2.1, (fun h => nomatch h), fun _ => hI.2.2.2.2.2⟩
        · exact ⟨fun _ => by omega, fun _ => by omega, by omega, by omega, (fun h => nomatch h), fun _ => by omega⟩
      · rintro ⟨b1, b2, b3, b4, _, b6⟩
        have hb1 := b1 rfl; have hb2 := b2 rfl; have hb6 := b6 rfl
        by_cases hd : H.d₀ < i - j
        · left; exact ⟨hb1, hb2, b3, b4, hd, hb6⟩
        · right; exact ⟨by omega, by omega, by omega⟩

/-- The chain of flatspaces to the right of a valid marked side `S₀`. The list `Fs` of flatspaces is
nonempty, consecutive flatspaces share the marked sides in the list `Ss`, and the last flatspace is
one at which the chain stops. -/
private theorem build_right_chain {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h) (hr : IsRegularBdry n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    (hnohex : ∀ F : FlatHex n, IsFlatspace n h F →
      ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf)) :
    ∀ (fuel : ℕ) (S₀ : MarkedSide m), S₀.Valid n →
      (2 * (n : ℤ) - S₀.phiMid2 ≤ fuel) →
      (∃ HL, IsFlatspace n h HL ∧ S₀.IsRightOf HL) →
      ∃ (Fs : List (FlatHex n)) (Ss : List (MarkedSide m)) (hlen : Fs.length = Ss.length + 1),
        (∀ F ∈ Fs, IsFlatspace n h F) ∧
        (∀ S ∈ Ss, S.Valid n) ∧
        (∀ S ∈ Ss, S₀.phiMid2 < S.phiMid2) ∧
        (∀ k : Fin Ss.length, (Ss.get k).IsRightOf (Fs.get ⟨k.1, by omega⟩) ∧
                              (Ss.get k).IsLeftOf (Fs.get ⟨k.1 + 1, by omega⟩)) ∧
        (S₀.IsLeftOf (Fs.get ⟨0, by omega⟩)) ∧
        (∀ (k : Fin Fs.length) (U : Set Vtx),
          (∀ v ∈ (Fs.get k).verts, v ∈ U ↔
            v ∈ (Fs.get k).int ∨
            v ∈ (if h0 : k.1 = 0 then S₀ else Ss.get ⟨k.1 - 1, by omega⟩).openVerts ∨
            (∃ hk : k.1 < Ss.length, v ∈ (Ss.get ⟨k.1, hk⟩).openVerts)) →
          ∀ p d, p ∈ (Fs.get k).verts → p + u d ∈ (Fs.get k).verts →
            p + u (d + 1) ∈ (Fs.get k).verts → p + u (d - 1) ∈ (Fs.get k).verts →
            0 ≤ slack (indFn U) p d) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S₀ hSv hbd ⟨HL, hHL, hSR⟩
    obtain ⟨HR, hHR, hSL⟩ := exists_right_flatspace hh hm hmax hSv hHL hSR
    rcases classify_right_step hr hm hmax hnohex hHR hSL with ⟨SR, hSRv, hSRr, _⟩ | hstop
    · exfalso
      have hlt := MarkedSide.phiMid2_lt_of_left_right hm hHR.1 hSL hSRr
      have hbd2 := (MarkedSide.phiMid2_bounds hm hSRv).2
      omega
    · refine ⟨[HR], [], rfl, by simpa using hHR, by simp, by simp, fun k => Fin.elim0 k,
        hSL, fun ⟨k, hk⟩ U hU p d h0 h1 h2 h3 => ?_⟩
      simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.get_eq_getElem, List.getElem_cons_zero] at hU h0 h1 h2 h3
      apply hstop U _ p d h0 h1 h2 h3
      intro v hv
      rw [hU v hv]
      simp only [↓reduceDIte, List.length_nil, Nat.not_lt_zero]
      exact ⟨fun h => by rcases h with a | b | ⟨f, _⟩; exacts [Or.inl a, Or.inr b, f.elim],
             fun h => by rcases h with a | b; exacts [Or.inl a, Or.inr (Or.inl b)]⟩
  | succ fuel ih =>
    intro S₀ hSv hbd ⟨HL, hHL, hSR⟩
    obtain ⟨HR, hHR, hSL⟩ := exists_right_flatspace hh hm hmax hSv hHL hSR
    rcases classify_right_step hr hm hmax hnohex hHR hSL with ⟨SR, hSRv, hSRr, hok⟩ | hstop
    · have hlt := MarkedSide.phiMid2_lt_of_left_right hm hHR.1 hSL hSRr
      obtain ⟨Fs, Ss, hlen, hFs, hSs, hphi, hadj, hfirst, hlocal⟩ :=
        ih SR hSRv (by omega) ⟨HR, hHR, hSRr⟩
      refine ⟨HR :: Fs, SR :: Ss, by simp [hlen], ?_, ?_, ?_, ?_, hSL, ?_⟩
      · intro F hF; rcases List.mem_cons.mp hF with rfl | hF'
        · exact hHR
        · exact hFs F hF'
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS'
        · exact hSRv
        · exact hSs S hS'
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS'
        · exact hlt
        · exact lt_trans hlt (hphi S hS')
      · intro ⟨idx, hidx⟩
        cases idx with
        | zero => exact ⟨hSRr, hfirst⟩
        | succ j => exact hadj ⟨j, by simp at hidx; omega⟩
      · intro ⟨idx, hidx⟩ U hU p d h0 h1 h2 h3
        cases idx with
        | zero =>
          apply hok U _ p d h0 h1 h2 h3
          intro v hv
          have h1' := hU v hv
          simp only [↓reduceDIte, List.get_eq_getElem, List.getElem_cons_zero] at h1'
          rw [h1']
          constructor
          · rintro (a | b | ⟨_, c⟩)
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr c)
          · rintro (a | b | c)
            · exact Or.inl a
            · exact Or.inr (Or.inl b)
            · exact Or.inr (Or.inr ⟨Nat.zero_lt_succ _, c⟩)
        | succ j =>
          have hj : j < Fs.length := by simp at hidx; omega
          apply hlocal ⟨j, hj⟩ U _ p d h0 h1 h2 h3
          intro v hv
          have h1' := hU v hv
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.length_cons,
            Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at h1' ⊢
          rw [h1']
          cases j with
          | zero =>
            simp only [↓reduceDIte, List.getElem_cons_zero]
            constructor
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.lt_of_succ_lt_succ hk, c⟩)
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.succ_lt_succ hk, c⟩)
          | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ, Nat.add_sub_cancel]
            constructor
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.lt_of_succ_lt_succ hk, c⟩)
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.succ_lt_succ hk, c⟩)
    · refine ⟨[HR], [], rfl, by simpa using hHR, by simp, by simp, fun k => Fin.elim0 k,
        hSL, fun ⟨k, hk⟩ U hU p d h0 h1 h2 h3 => ?_⟩
      simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.get_eq_getElem, List.getElem_cons_zero] at hU h0 h1 h2 h3
      apply hstop U _ p d h0 h1 h2 h3
      intro v hv
      rw [hU v hv]
      simp only [↓reduceDIte, List.length_nil, Nat.not_lt_zero]
      exact ⟨fun h => by rcases h with a | b | ⟨f, _⟩; exacts [Or.inl a, Or.inr b, f.elim],
             fun h => by rcases h with a | b; exacts [Or.inl a, Or.inr (Or.inl b)]⟩

/-- The reflected chain of flatspaces to the left of a valid marked side `S₀`. -/
private theorem build_left_chain {n : ℕ} {h : Vtx → ℚ} (hh : IsHive n h) (hr : IsRegularBdry n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    (hnohex : ∀ F : FlatHex n, IsFlatspace n h F →
      ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf)) :
    ∀ (fuel : ℕ) (S₀ : MarkedSide m), S₀.Valid n →
      (S₀.phiMid2 + 2 * (n : ℤ) ≤ fuel) →
      (∃ HR, IsFlatspace n h HR ∧ S₀.IsLeftOf HR) →
      ∃ (Fs : List (FlatHex n)) (Ss : List (MarkedSide m)) (hlen : Fs.length = Ss.length + 1),
        (∀ F ∈ Fs, IsFlatspace n h F) ∧
        (∀ S ∈ Ss, S.Valid n) ∧
        (∀ S ∈ Ss, S.phiMid2 < S₀.phiMid2) ∧
        (∀ k : Fin Ss.length, (Ss.get k).IsLeftOf (Fs.get ⟨k.1, by omega⟩) ∧
                              (Ss.get k).IsRightOf (Fs.get ⟨k.1 + 1, by omega⟩)) ∧
        (S₀.IsRightOf (Fs.get ⟨0, by omega⟩)) ∧
        (∀ (k : Fin Fs.length) (U : Set Vtx),
          (∀ v ∈ (Fs.get k).verts, v ∈ U ↔
            v ∈ (Fs.get k).int ∨
            v ∈ (if h0 : k.1 = 0 then S₀ else Ss.get ⟨k.1 - 1, by omega⟩).openVerts ∨
            (∃ hk : k.1 < Ss.length, v ∈ (Ss.get ⟨k.1, hk⟩).openVerts)) →
          ∀ p d, p ∈ (Fs.get k).verts → p + u d ∈ (Fs.get k).verts →
            p + u (d + 1) ∈ (Fs.get k).verts → p + u (d - 1) ∈ (Fs.get k).verts →
            0 ≤ slack (indFn U) p d) := by
  intro fuel
  induction fuel with
  | zero =>
    intro S₀ hSv hbd ⟨HR, hHR, hSL⟩
    obtain ⟨HL, hHL, hSR⟩ := exists_left_flatspace hh hm hmax hSv hHR hSL
    rcases classify_left_step hr hm hmax hnohex hHL hSR with ⟨SL, hSLv, hSLl, _⟩ | hstop
    · exfalso
      have hlt := MarkedSide.phiMid2_lt_of_left_right hm hHL.1 hSLl hSR
      have hbd2 := (MarkedSide.phiMid2_bounds hm hSLv).1
      omega
    · refine ⟨[HL], [], rfl, by simpa using hHL, by simp, by simp, fun k => Fin.elim0 k,
        hSR, fun ⟨k, hk⟩ U hU p d h0 h1 h2 h3 => ?_⟩
      simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.get_eq_getElem, List.getElem_cons_zero] at hU h0 h1 h2 h3
      apply hstop U _ p d h0 h1 h2 h3
      intro v hv
      rw [hU v hv]
      simp only [↓reduceDIte, List.length_nil, Nat.not_lt_zero]
      exact ⟨fun h => by rcases h with a | b | ⟨f, _⟩; exacts [Or.inl a, Or.inr b, f.elim],
             fun h => by rcases h with a | b; exacts [Or.inl a, Or.inr (Or.inl b)]⟩
  | succ fuel ih =>
    intro S₀ hSv hbd ⟨HR, hHR, hSL⟩
    obtain ⟨HL, hHL, hSR⟩ := exists_left_flatspace hh hm hmax hSv hHR hSL
    rcases classify_left_step hr hm hmax hnohex hHL hSR with ⟨SL, hSLv, hSLl, hok⟩ | hstop
    · have hlt := MarkedSide.phiMid2_lt_of_left_right hm hHL.1 hSLl hSR
      obtain ⟨Fs, Ss, hlen, hFs, hSs, hphi, hadj, hfirst, hlocal⟩ :=
        ih SL hSLv (by omega) ⟨HL, hHL, hSLl⟩
      refine ⟨HL :: Fs, SL :: Ss, by simp [hlen], ?_, ?_, ?_, ?_, hSR, ?_⟩
      · intro F hF; rcases List.mem_cons.mp hF with rfl | hF'
        · exact hHL
        · exact hFs F hF'
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS'
        · exact hSLv
        · exact hSs S hS'
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS'
        · exact hlt
        · exact lt_trans (hphi S hS') hlt
      · intro ⟨idx, hidx⟩
        cases idx with
        | zero => exact ⟨hSLl, hfirst⟩
        | succ j => exact hadj ⟨j, by simp at hidx; omega⟩
      · intro ⟨idx, hidx⟩ U hU p d h0 h1 h2 h3
        cases idx with
        | zero =>
          apply hok U _ p d h0 h1 h2 h3
          intro v hv
          have h1' := hU v hv
          simp only [↓reduceDIte, List.get_eq_getElem, List.getElem_cons_zero] at h1'
          rw [h1']
          constructor
          · rintro (a | b | ⟨_, c⟩)
            · exact Or.inl a
            · exact Or.inr (Or.inr b)
            · exact Or.inr (Or.inl c)
          · rintro (a | b | c)
            · exact Or.inl a
            · exact Or.inr (Or.inr ⟨Nat.zero_lt_succ _, b⟩)
            · exact Or.inr (Or.inl c)
        | succ j =>
          have hj : j < Fs.length := by simp at hidx; omega
          apply hlocal ⟨j, hj⟩ U _ p d h0 h1 h2 h3
          intro v hv
          have h1' := hU v hv
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.length_cons,
            Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at h1' ⊢
          rw [h1']
          cases j with
          | zero =>
            simp only [↓reduceDIte, List.getElem_cons_zero]
            constructor
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.lt_of_succ_lt_succ hk, c⟩)
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.succ_lt_succ hk, c⟩)
          | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceDIte, List.getElem_cons_succ, Nat.add_sub_cancel]
            constructor
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.lt_of_succ_lt_succ hk, c⟩)
            · rintro (a | b | ⟨hk, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl b)
              · exact Or.inr (Or.inr ⟨Nat.succ_lt_succ hk, c⟩)
    · refine ⟨[HL], [], rfl, by simpa using hHL, by simp, by simp, fun k => Fin.elim0 k,
        hSR, fun ⟨k, hk⟩ U hU p d h0 h1 h2 h3 => ?_⟩
      simp only [List.length_singleton] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.get_eq_getElem, List.getElem_cons_zero] at hU h0 h1 h2 h3
      apply hstop U _ p d h0 h1 h2 h3
      intro v hv
      rw [hU v hv]
      simp only [↓reduceDIte, List.length_nil, Nat.not_lt_zero]
      exact ⟨fun h => by rcases h with a | b | ⟨f, _⟩; exacts [Or.inl a, Or.inr b, f.elim],
             fun h => by rcases h with a | b; exacts [Or.inl a, Or.inr (Or.inl b)]⟩

/-- The interiors of the flatspaces in the left and right chains of a marked side `S₀` of maximal
length, together with the open vertices of the marked sides, form an increasable subset. -/
private theorem exists_increasable_of_markedSide {n : ℕ} {h : Vtx → ℚ}
    (hh : IsHive n h) (hr : IsRegularBdry n h)
    {m : ℤ} (hm : 2 ≤ m)
    (hmax : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m)
    (hnohex : ∀ F : FlatHex n, IsFlatspace n h F →
      ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf))
    {S₀ : MarkedSide m} (hSv : S₀.Valid n)
    (hhas : (∃ HL, IsFlatspace n h HL ∧ S₀.IsRightOf HL) ∨
            (∃ HR, IsFlatspace n h HR ∧ S₀.IsLeftOf HR)) :
    ∃ U : Set Vtx, IsIncreasable n h U := by
  -- There is a flatspace `HL` on the left of `S₀` and a flatspace `HR` on the right.
  have hboth : (∃ HL, IsFlatspace n h HL ∧ S₀.IsRightOf HL) ∧
               (∃ HR, IsFlatspace n h HR ∧ S₀.IsLeftOf HR) := by
    rcases hhas with ⟨HL, hHL, hSR⟩ | ⟨HR, hHR, hSL⟩
    · exact ⟨⟨HL, hHL, hSR⟩, exists_right_flatspace hh hm hmax hSv hHL hSR⟩
    · exact ⟨exists_left_flatspace hh hm hmax hSv hHR hSL, ⟨HR, hHR, hSL⟩⟩
  have hbds := MarkedSide.phiMid2_bounds hm hSv
  obtain ⟨FsR, SsR, hlenR, hFsR, hSsR, hphiR, hadjR, hfirstR, hlocalR⟩ :=
    build_right_chain hh hr hm hmax hnohex (4 * n + 1) S₀ hSv (by omega) hboth.1
  obtain ⟨FsL, SsL, hlenL, hFsL, hSsL, hphiL, hadjL, hfirstL, hlocalL⟩ :=
    build_left_chain hh hr hm hmax hnohex (4 * n + 1) S₀ hSv (by omega) hboth.2
  -- Join the reversed left chain, `S₀` and the right chain into a single indexed chain.
  let allF : List (FlatHex n) := FsL.reverse ++ FsR
  let allS : List (MarkedSide m) := SsL.reverse ++ (S₀ :: SsR)
  have hlen_all : allF.length = allS.length + 1 := by
    simp only [allF, allS, List.length_append, List.length_reverse, List.length_cons]
    omega
  have hallF_fs : ∀ F ∈ allF, IsFlatspace n h F := fun F hF => by
    rcases List.mem_append.mp hF with h1 | h2
    · exact hFsL F (List.mem_reverse.mp h1)
    · exact hFsR F h2
  have hallS_v : ∀ S ∈ allS, S.Valid n := fun S hS => by
    rcases List.mem_append.mp hS with h1 | h2
    · exact hSsL S (List.mem_reverse.mp h1)
    · rcases List.mem_cons.mp h2 with rfl | h3
      · exact hSv
      · exact hSsR S h3
  -- Adjacency along the stitched chain `allF`, `allS`:
  -- For every `i < allS.length`: `allS[i]` is a right side of `allF[i]` and a left side of `allF[i+1]`.
  have hadj_all : ∀ i (hi : i < allS.length),
      allS[i].IsRightOf (allF[i]'(by omega)) ∧
      allS[i].IsLeftOf (allF[i + 1]'(by omega)) := by
    intro i hi
    have hLS : SsL.reverse.length = SsL.length := List.length_reverse
    have hLF : FsL.reverse.length = FsL.length := List.length_reverse
    by_cases h1 : i < SsL.length
    · have hi1 : i < SsL.reverse.length := by omega
      have hi2 : i < FsL.reverse.length := by omega
      have hi3 : i + 1 < FsL.reverse.length := by omega
      simp only [allS, allF, List.getElem_append_left hi1, List.getElem_append_left hi2,
        List.getElem_append_left hi3, List.getElem_reverse]
      have hidx : SsL.length - 1 - i < SsL.length := by omega
      have hpair := hadjL ⟨SsL.length - 1 - i, hidx⟩
      simp only [List.get_eq_getElem] at hpair
      have e1 : FsL.length - 1 - i = SsL.length - 1 - i + 1 := by omega
      have e2 : FsL.length - 1 - (i + 1) = SsL.length - 1 - i := by omega
      exact ⟨by convert hpair.2 using 2, by convert hpair.1 using 2⟩
    · by_cases h2 : i = SsL.length
      · subst h2
        have h1' : ¬ SsL.length < SsL.reverse.length := by omega
        have h2' : SsL.length < FsL.reverse.length := by omega
        have h3' : ¬ SsL.length + 1 < FsL.reverse.length := by omega
        simp only [allS, allF, List.getElem_append_right (Nat.le_of_not_lt h1'),
          List.getElem_append_left h2', List.getElem_append_right (Nat.le_of_not_lt h3'),
          List.getElem_reverse, hLS, hLF, Nat.sub_self, List.getElem_cons_zero]
        have e1 : FsL.length - 1 - SsL.length = 0 := by omega
        have e2 : SsL.length + 1 - FsL.length = 0 := by omega
        simp only [List.get_eq_getElem] at hfirstL hfirstR
        exact ⟨by convert hfirstL using 2, by convert hfirstR using 2⟩
      · have hgt : SsL.length < i := by omega
        have h1' : SsL.reverse.length ≤ i := by omega
        have h2' : FsL.reverse.length ≤ i := by omega
        have h3' : FsL.reverse.length ≤ i + 1 := by omega
        simp only [allS, allF, List.getElem_append_right h1', List.getElem_append_right h2',
          List.getElem_append_right h3', hLS, hLF]
        have hk : i - SsL.length - 1 < SsR.length := by
          simp only [allS, List.length_append, List.length_reverse, List.length_cons] at hi; omega
        have e0 : i - SsL.length = (i - SsL.length - 1) + 1 := by omega
        have hpair := hadjR ⟨i - SsL.length - 1, hk⟩
        simp only [List.get_eq_getElem] at hpair
        have e1 : i - FsL.length = i - SsL.length - 1 := by omega
        have e2 : i + 1 - FsL.length = i - SsL.length - 1 + 1 := by omega
        have hcons : (S₀ :: SsR)[i - SsL.length]'(by simp only [List.length_cons]; omega) =
            SsR[i - SsL.length - 1]'hk := by
          have : (S₀ :: SsR)[(i - SsL.length - 1) + 1]'(by simp only [List.length_cons]; omega) =
              SsR[i - SsL.length - 1]'hk :=
            List.getElem_cons_succ ..
          simpa [← e0] using this
        rw [hcons]
        exact ⟨by convert hpair.1 using 2, by convert hpair.2 using 2⟩
  -- The function `phiMid2` is strictly increasing along `allS`.
  have hphi_mono : ∀ i j (hi : i < allS.length) (hj : j < allS.length),
      i < j → allS[i].phiMid2 < allS[j].phiMid2 := by
    have hstep : ∀ i (hi : i + 1 < allS.length), allS[i].phiMid2 < allS[i + 1].phiMid2 := fun i hi => by
      have hL := (hadj_all i (by omega)).2
      have hR := (hadj_all (i + 1) hi).1
      have hF := hallF_fs (allF[i + 1]'(by omega)) (List.getElem_mem _)
      exact MarkedSide.phiMid2_lt_of_left_right hm hF.1 hL hR
    intro i j hi hj hij
    obtain ⟨d, hd⟩ : ∃ d : ℕ, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    subst hd
    induction d with
    | zero => exact hstep i hj
    | succ d ih =>
      exact lt_trans (ih (by omega) (by omega)) (hstep (i + 1 + d) hj)
  -- Therefore all flatspaces in `allF` are pairwise distinct.
  have hallF_nodup : ∀ i j (hi : i < allF.length) (hj : j < allF.length),
      allF[i] = allF[j] → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    have hR := (hadj_all i (by omega)).1
    have hL := (hadj_all (j - 1) (by omega)).2
    have ej : j - 1 + 1 = j := by omega
    have hL' : (allS[j - 1]'(by omega)).IsLeftOf (allF[i]'hi) := by
      rw [heq]; convert hL using 2; omega
    have hFi := hallF_fs (allF[i]'hi) (List.getElem_mem _)
    have hbad := MarkedSide.phiMid2_lt_of_left_right hm hFi.1 hL' hR
    by_cases heq' : i = j - 1
    · subst heq'; omega
    · have hlt' := hphi_mono i (j - 1) (by omega) (by omega) (by omega); omega
  -- Define `U` as the union of all flatspace interiors and all marked-side open interiors.
  let U : Set Vtx :=
    {v | (∃ F ∈ allF, v ∈ F.int) ∨ (∃ S ∈ allS, v ∈ S.openVerts)}
  refine ⟨U, ?_, ?_, ?_⟩
  · rcases S₀.openVerts_nonempty hm with ⟨v₀, hv₀⟩
    refine ⟨v₀, Or.inr ⟨S₀, ?_, hv₀⟩⟩
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · rintro v (⟨F, _, hv⟩ | ⟨S, hS, hv⟩)
    · exact F.int_subset_inner hv
    · exact MarkedSide.openVerts_subset_inner hm (hallS_v S hS) hv
  · intro p k hflat
    obtain ⟨F, hF, m0, m1, m2, m3⟩ := exists_flatspace_of_flat hh hflat
    by_cases hmem : F ∈ allF
    · obtain ⟨idx, hidx, hF_eq⟩ := List.getElem_of_mem hmem
      -- Characterize `U ∩ F.verts` using pairwise distinctness of `allF`.
      have hchar : ∀ v ∈ F.verts, v ∈ U ↔
          v ∈ F.int ∨
          (∃ h1 : 0 < idx, v ∈ (allS[idx - 1]'(by omega)).openVerts) ∨
          (∃ h2 : idx < allS.length, v ∈ (allS[idx]'h2).openVerts) := by
        intro v hv
        constructor
        · rintro (⟨F', hF'm, hv'⟩ | ⟨S, hSm, hv'⟩)
          · have hEq := flatspace_eq_of_mem_int (hallF_fs F' hF'm) hF hv' hv
            subst hEq; exact Or.inl hv'
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hSm
            have hadj := hadj_all j hj
            have hFj0 := hallF_fs (allF[j]'(by omega)) (List.getElem_mem _)
            have hFj1 := hallF_fs (allF[j + 1]'(by omega)) (List.getElem_mem _)
            rcases MarkedSide.eq_left_or_right_of_mem_openVerts hm (hallS_v _ hSm)
                hFj0 hFj1 hF hadj.1 hadj.2 hv' hv with hEq0 | hEq1
            · have he : idx = j := hallF_nodup idx j hidx (by omega) (hF_eq.trans hEq0)
              subst he; exact Or.inr (Or.inr ⟨hj, hv'⟩)
            · have he : idx = j + 1 := hallF_nodup idx (j + 1) hidx (by omega) (hF_eq.trans hEq1)
              subst he; exact Or.inr (Or.inl ⟨Nat.zero_lt_succ _, by simpa using hv'⟩)
        · rintro (hI | ⟨h1, hS1⟩ | ⟨h2, hS2⟩)
          · exact Or.inl ⟨F, hmem, hI⟩
          · exact Or.inr ⟨allS[idx - 1]'(by omega), List.getElem_mem _, hS1⟩
          · exact Or.inr ⟨allS[idx]'h2, List.getElem_mem _, hS2⟩
      -- Dispatch to `hlocalL` (if `idx < FsL.length`) or `hlocalR` (if `FsL.length ≤ idx`).
      by_cases hside : idx < FsL.length
      · have hLF : FsL.reverse.length = FsL.length := List.length_reverse
        have hLS : SsL.reverse.length = SsL.length := List.length_reverse
        have hF_is : F = FsL[FsL.length - 1 - idx]'(by omega) := by
          rw [← hF_eq]; simp [allF, List.getElem_append_left (by omega : idx < FsL.reverse.length),
            List.getElem_reverse]
        have hloc := hlocalL ⟨FsL.length - 1 - idx, by omega⟩ U
        simp only [List.get_eq_getElem] at hloc
        rw [← hF_is] at hloc
        apply hloc _ p k m0 m1 m2 m3
        intro v hv; rw [hchar v hv]
        -- Match the left/right marked sides in `FsL` (reversed).
        by_cases htop : idx = FsL.length - 1
        · have ez : FsL.length - 1 - idx = 0 := by omega
          simp only [ez, ↓reduceDIte]
          have hidx_lt : idx < allS.length := by
            simp only [allS, List.length_append, List.length_reverse, List.length_cons]; omega
          have eR : allS[idx]'hidx_lt = S₀ := by
            simp only [allS, List.getElem_append_right (by omega : SsL.reverse.length ≤ idx),
              hLS, show idx - SsL.length = 0 by omega, List.getElem_cons_zero]
          by_cases h0 : idx = 0
          · have hlen0 : SsL.length = 0 := by omega
            have hnotpos : ¬ (0 < idx) := by omega
            have hnotlt0 : ¬ (0 < SsL.length) := by omega
            constructor
            · rintro (a | ⟨hp, _⟩ | ⟨_, b⟩)
              · exact Or.inl a
              · exact False.elim (hnotpos hp)
              · exact Or.inr (Or.inl (by rwa [← eR]))
            · rintro (a | b | ⟨hk, _⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inr ⟨hidx_lt, by rwa [eR]⟩)
              · exact False.elim (hnotlt0 hk)
          · have hp : 0 < idx := by omega
            have hltS : 0 < SsL.length := by omega
            have eL : allS[idx - 1]'(by omega) = SsL[0]'hltS := by
              simp only [allS, List.getElem_append_left (by omega : idx - 1 < SsL.reverse.length),
                List.getElem_reverse, show SsL.length - 1 - (idx - 1) = 0 by omega]
            constructor
            · rintro (a | ⟨_, b⟩ | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inr ⟨hltS, by rwa [← eL]⟩)
              · exact Or.inr (Or.inl (by rwa [← eR]))
            · rintro (a | b | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inr ⟨hidx_lt, by rwa [eR]⟩)
              · exact Or.inr (Or.inl ⟨hp, by rwa [eL]⟩)
        · have hnz : FsL.length - 1 - idx ≠ 0 := by omega
          simp only [hnz, ↓reduceDIte]
          have hidx_lt : idx < allS.length := by
            simp only [allS, List.length_append, hLS, List.length_cons]; omega
          have eR : allS[idx]'hidx_lt = SsL[FsL.length - 1 - idx - 1]'(by omega) := by
            simp only [allS, List.getElem_append_left (by omega : idx < SsL.reverse.length),
              List.getElem_reverse]
            congr 1; omega
          by_cases h0 : idx = 0
          · have hnotlt : ¬ (FsL.length - 1 - idx < SsL.length) := by omega
            have hnotpos : ¬ (0 < idx) := by omega
            constructor
            · rintro (a | ⟨hp, _⟩ | ⟨_, b⟩)
              · exact Or.inl a
              · exact False.elim (hnotpos hp)
              · exact Or.inr (Or.inl (by rwa [← eR]))
            · rintro (a | b | ⟨hk, _⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inr ⟨hidx_lt, by rwa [eR]⟩)
              · exact False.elim (hnotlt hk)
          · have hp : 0 < idx := by omega
            have hltS : FsL.length - 1 - idx < SsL.length := by omega
            have eL : allS[idx - 1]'(by omega) = SsL[FsL.length - 1 - idx]'hltS := by
              simp only [allS, List.getElem_append_left (by omega : idx - 1 < SsL.reverse.length),
                List.getElem_reverse]
              congr 1; omega
            constructor
            · rintro (a | ⟨_, b⟩ | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inr ⟨hltS, by rwa [← eL]⟩)
              · exact Or.inr (Or.inl (by rwa [← eR]))
            · rintro (a | b | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inr ⟨hidx_lt, by rwa [eR]⟩)
              · exact Or.inr (Or.inl ⟨hp, by rwa [eL]⟩)
      · -- Right half (`FsL.length ≤ idx`): dispatch to `hlocalR`.
        have hLF : FsL.reverse.length = FsL.length := List.length_reverse
        have hLS : SsL.reverse.length = SsL.length := List.length_reverse
        have hF_is : F = FsR[idx - FsL.length]'(by
          simp only [allF, List.length_append, hLF] at hidx; omega) := by
          rw [← hF_eq]; simp [allF, List.getElem_append_right (by omega : FsL.reverse.length ≤ idx), hLF]
        have hloc := hlocalR ⟨idx - FsL.length, by
          simp only [allF, List.length_append, hLF] at hidx; omega⟩ U
        simp only [List.get_eq_getElem] at hloc
        rw [← hF_is] at hloc
        apply hloc _ p k m0 m1 m2 m3
        intro v hv; rw [hchar v hv]
        have hpos : 0 < idx := by omega
        by_cases hbase : idx = FsL.length
        · have ez : idx - FsL.length = 0 := by omega
          simp only [ez, ↓reduceDIte]
          have eL : allS[idx - 1]'(by omega) = S₀ := by
            simp only [allS, List.getElem_append_right (by omega : SsL.reverse.length ≤ idx - 1),
              hLS, show idx - 1 - SsL.length = 0 by omega, List.getElem_cons_zero]
          by_cases hlast : 0 < SsR.length
          · have hidx_lt : idx < allS.length := by
              simp only [allS, List.length_append, hLS, List.length_cons]; omega
            have eR : allS[idx]'hidx_lt = SsR[0]'hlast := by
              simp only [allS, List.getElem_append_right (by omega : SsL.reverse.length ≤ idx),
                hLS, show idx - SsL.length = 1 by omega, List.getElem_cons_succ]
            constructor
            · rintro (a | ⟨_, b⟩ | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl (by rwa [← eL]))
              · exact Or.inr (Or.inr ⟨hlast, by rwa [← eR]⟩)
            · rintro (a | b | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl ⟨hpos, by rwa [eL]⟩)
              · exact Or.inr (Or.inr ⟨hidx_lt, by rwa [eR]⟩)
          · have hnotlt : ¬ idx < allS.length := by
              simp only [allS, List.length_append, hLS, List.length_cons]; omega
            constructor
            · rintro (a | ⟨_, b⟩ | ⟨hk, _⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl (by rwa [← eL]))
              · exact False.elim (hnotlt hk)
            · rintro (a | b | ⟨hk, _⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl ⟨hpos, by rwa [eL]⟩)
              · exact False.elim (hlast hk)
        · have hnz : idx - FsL.length ≠ 0 := by omega
          simp only [hnz, ↓reduceDIte]
          have eL : allS[idx - 1]'(by omega) = SsR[idx - FsL.length - 1]'(by
              simp only [allF, List.length_append, hLF] at hidx; omega) := by
            simp only [allS, List.getElem_append_right (by omega : SsL.reverse.length ≤ idx - 1), hLS]
            have hlt' : idx - FsL.length - 1 < SsR.length := by
              simp only [allF, List.length_append, hLF] at hidx; omega
            have e0 : idx - 1 - SsL.length = (idx - FsL.length - 1) + 1 := by omega
            have hcons : (S₀ :: SsR)[(idx - FsL.length - 1) + 1]'(by simp only [List.length_cons]; omega) =
                SsR[idx - FsL.length - 1]'hlt' := List.getElem_cons_succ ..
            simpa [← e0] using hcons
          by_cases hlast : idx - FsL.length < SsR.length
          · have hidx_lt : idx < allS.length := by
              simp only [allS, List.length_append, hLS, List.length_cons]; omega
            have eR : allS[idx]'hidx_lt = SsR[idx - FsL.length]'hlast := by
              simp only [allS, List.getElem_append_right (by omega : SsL.reverse.length ≤ idx), hLS]
              have e0 : idx - SsL.length = (idx - FsL.length) + 1 := by omega
              have hcons : (S₀ :: SsR)[(idx - FsL.length) + 1]'(by simp only [List.length_cons]; omega) =
                  SsR[idx - FsL.length]'hlast := List.getElem_cons_succ ..
              simpa [← e0] using hcons
            constructor
            · rintro (a | ⟨_, b⟩ | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl (by rwa [← eL]))
              · exact Or.inr (Or.inr ⟨hlast, by rwa [← eR]⟩)
            · rintro (a | b | ⟨_, c⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl ⟨hpos, by rwa [eL]⟩)
              · exact Or.inr (Or.inr ⟨hidx_lt, by rwa [eR]⟩)
          · have hnotlt : ¬ idx < allS.length := by
              simp only [allS, List.length_append, hLS, List.length_cons]; omega
            constructor
            · rintro (a | ⟨_, b⟩ | ⟨hk, _⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl (by rwa [← eL]))
              · exact False.elim (hnotlt hk)
            · rintro (a | b | ⟨hk, _⟩)
              · exact Or.inl a
              · exact Or.inr (Or.inl ⟨hpos, by rwa [eL]⟩)
              · exact False.elim (hlast hk)
    · -- `F ∉ allF`: no vertex of `F` lies in `U`, so `slack (indFn U) p k = 0`.
      have hnotin : ∀ v ∈ F.verts, v ∉ U := by
        rintro v hv (⟨F', hF'm, hv'⟩ | ⟨S, hSm, hv'⟩)
        · have hEq := flatspace_eq_of_mem_int (hallF_fs F' hF'm) hF hv' hv
          exact hmem (hEq ▸ hF'm)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hSm
          have hadj := hadj_all j hj
          have hFj0 := hallF_fs (allF[j]'(by omega)) (List.getElem_mem _)
          have hFj1 := hallF_fs (allF[j + 1]'(by omega)) (List.getElem_mem _)
          rcases MarkedSide.eq_left_or_right_of_mem_openVerts hm (hallS_v _ hSm)
              hFj0 hFj1 hF hadj.1 hadj.2 hv' hv with hEq0 | hEq1
          · exact hmem (hEq0 ▸ List.getElem_mem _)
          · exact hmem (hEq1 ▸ List.getElem_mem _)
      dsimp [slack, indFn]
      simp [hnotin _ m0, hnotin _ m1, hnotin _ m2, hnotin _ m3]

/-- Helper: every flatspace `H` of `h` has `H.maxSide ≤ n`, and if some flatspace has
`maxSide ≥ 2`, there is a flatspace achieving the maximum `m ≥ 2` over all flatspaces of `h`. -/
private theorem exists_max_flatspace {n : ℕ} {h : Vtx → ℚ}
    (hex : ∃ H : FlatHex n, IsFlatspace n h H ∧ 2 ≤ H.maxSide) :
    ∃ (m : ℤ) (H : FlatHex n), 2 ≤ m ∧ IsFlatspace n h H ∧ H.maxSide = m ∧
      ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ m := by
  have hbd : ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ n := fun F _ => by
    dsimp [FlatHex.maxSide, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf]
    have := F.hx₀; have := F.hd₀; have := F.hy₁
    have := F.hV1; have := F.hV2; have := F.hV3; have := F.hV4; have := F.hV5; have := F.hV6
    omega
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun k =>
    ∃ F : FlatHex n, IsFlatspace n h F ∧ F.maxSide = (k : ℤ)
  have hSne : S.Nonempty := by
    rcases hex with ⟨H, hH, h2⟩
    refine ⟨H.maxSide.toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, H, hH, ?_⟩⟩
    · have := hbd H hH; omega
    · omega
  let mN := S.max' hSne
  have hm_mem := Finset.max'_mem S hSne
  obtain ⟨H, hH, hH_eq⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm2 : 2 ≤ (mN : ℤ) := by
    rcases hex with ⟨H₀, hH₀, h2⟩
    have hmem₀ : H₀.maxSide.toNat ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hbd H₀ hH₀; omega), H₀, hH₀, by omega⟩
    have hle := Finset.le_max' S _ hmem₀
    omega
  refine ⟨(mN : ℤ), H, hm2, hH, hH_eq, fun F hF => ?_⟩
  have hnn : 0 ≤ F.maxSide := le_trans F.la_nonneg (le_max_left _ _)
  have hmemF : F.maxSide.toNat ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hbd F hF; omega), F, hF, by omega⟩
  have hle := Finset.le_max' S _ hmemF
  omega

/-- No flatspace of a hive with regular boundary and no increasable subsets can have a side of
length ≥ 2. -/
private theorem maxSide_le_one_of_no_increasable {n : ℕ} {h : Vtx → ℚ}
    (hh : IsHive n h) (hr : IsRegularBdry n h)
    (hno : ∀ U : Set Vtx, ¬ IsIncreasable n h U) :
    ∀ F : FlatHex n, IsFlatspace n h F → F.maxSide ≤ 1 := by
  -- First case: no flatspace of a hive `g` with regular boundary and no increasable subset has a
  -- non-horizontal maximal side (`la = m ∨ ld = m ∨ lc = m ∨ lf = m`).
  have hno_nonhoriz : ∀ (g : Vtx → ℚ), IsHive n g → IsRegularBdry n g →
      (∀ U : Set Vtx, ¬ IsIncreasable n g U) →
      ∀ (m : ℤ) (H : FlatHex n), 2 ≤ m → IsFlatspace n g H →
        (∀ F : FlatHex n, IsFlatspace n g F → F.maxSide ≤ m) →
        (H.la = m ∨ H.ld = m ∨ H.lc = m ∨ H.lf = m) → False := by
    intro g hg hgr hgno m H hm hH hmax hside
    have hnohex : ∀ F : FlatHex n, IsFlatspace n g F →
        ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf) :=
      fun F hF ⟨a, b, c, d, e, f⟩ => hgno F.int (isIncreasable_int_of_hex hg hF a b c d e f)
    rcases hside with hla | hld | hlc | hlf
    · let S : MarkedSide m := .vert H.x₀ H.y₀
      have hx0_pos : 0 < H.x₀ := by
        by_contra h0; have hx0 : H.x₀ = 0 := by linarith [H.hx₀]
        have := la_le_one_of_x0_eq_zero hgr hH hx0; omega
      have hSv : S.Valid n := ⟨hx0_pos, by linarith [H.hd₀, H.hV1],
        by dsimp [FlatHex.la] at hla; linarith [H.hV5, H.hy₁]⟩
      obtain ⟨U, hU⟩ := exists_increasable_of_markedSide hg hgr hm hmax hnohex hSv
        (Or.inr ⟨H, hH, rfl, rfl, hla⟩)
      exact hgno U hU
    · let S : MarkedSide m := .vert H.x₁ (H.x₁ + H.d₀)
      have hSv : S.Valid n := ⟨by linarith [H.hx₀, hH.1.1], by linarith [H.hd₀],
        by dsimp [FlatHex.ld] at hld; linarith [H.hy₁]⟩
      obtain ⟨U, hU⟩ := exists_increasable_of_markedSide hg hgr hm hmax hnohex hSv
        (Or.inl ⟨H, hH, rfl, rfl, hld⟩)
      exact hgno U hU
    · let S : MarkedSide m := .diag H.d₀ (H.y₀ - H.d₀)
      have hd0_pos : 0 < H.d₀ := by
        by_contra h0; have hd0 : H.d₀ = 0 := by linarith [H.hd₀]
        have := lc_le_one_of_d0_eq_zero hgr hH hd0; omega
      have hSv : S.Valid n := ⟨hd0_pos, by linarith [H.hx₀, H.hV1],
        by dsimp [FlatHex.lc] at hlc; linarith [H.hV3, H.hy₁]⟩
      obtain ⟨U, hU⟩ := exists_increasable_of_markedSide hg hgr hm hmax hnohex hSv
        (Or.inl ⟨H, hH, rfl, rfl, hlc⟩)
      exact hgno U hU
    · let S : MarkedSide m := .diag H.d₁ H.x₀
      have hSv : S.Valid n := ⟨by linarith [H.hd₀, hH.1.2.2], H.hx₀,
        by dsimp [FlatHex.lf] at hlf; linarith [H.hy₁]⟩
      obtain ⟨U, hU⟩ := exists_increasable_of_markedSide hg hgr hm hmax hnohex hSv
        (Or.inr ⟨H, hH, rfl, rfl, hlf⟩)
      exact hgno U hU
  -- Suppose that some flatspace has `maxSide ≥ 2`, and take `H` with `maxSide` maximal.
  by_contra hbad; push Not at hbad
  obtain ⟨F₀, hF₀, hgt⟩ := hbad
  obtain ⟨m, H, hm, hH, hHm, hmax⟩ := exists_max_flatspace ⟨F₀, hF₀, by omega⟩
  -- If one of `la, ld, lc, lf` equals `m`, the first case applies. Otherwise `lb = m` or `le = m`,
  -- and we rotate by `rotVtx n`.
  by_cases hnh : H.la = m ∨ H.ld = m ∨ H.lc = m ∨ H.lf = m
  · exact hno_nonhoriz h hh hr hno m H hm hH hmax hnh
  · -- The horizontal side `lb` or `le` has length `m`. Set `g := h ∘ rotVtx n`. A flatspace `H` of
    -- `h` gives a flatspace `H'` of `g` with `w ∈ H'.verts ↔ rotVtx n w ∈ H.verts`. Since
    -- `rotVtx n (j', i') = (i' - j', n - j')`, the inequalities for `H'` are
    -- `n - y₁ ≤ j' ≤ n - y₀`, `n - d₁ ≤ i' ≤ n - d₀` and `x₀ ≤ i' - j' ≤ x₁`.
    -- Its side lengths include `H'.la = H.le` and `H'.ld = H.lb`, so the maximal side of `H'` is
    -- vertical and the first case applies to `g`.
    let g := h ∘ rotVtx n
    have hg : IsHive n g := isHive_comp_rotVtx hh
    have hgr : IsRegularBdry n g := isRegularBdry_comp_rotVtx hr
    have hgno : ∀ U : Set Vtx, ¬ IsIncreasable n g U :=
      fun U hU => hno _ (isIncreasable_of_comp_rotVtx hU)
    have hrot_hex : ∀ K : FlatHex n, IsFlatspace n h K →
        ∃ K' : FlatHex n, IsFlatspace n g K' ∧
          K'.la = K.le ∧ K'.lb = K.lf ∧ K'.lc = K.la ∧
          K'.ld = K.lb ∧ K'.le = K.lc ∧ K'.lf = K.ld := by
      intro K hK
      rcases hK with ⟨⟨hxn, hyn, hdn⟩, c, a, b, hle, hiff⟩
      let K' : FlatHex n := {
        x₀ := (n : ℤ) - K.y₁, x₁ := (n : ℤ) - K.y₀,
        y₀ := (n : ℤ) - K.d₁, y₁ := (n : ℤ) - K.d₀,
        d₀ := K.x₀, d₁ := K.x₁,
        hx₀ := by linarith [K.hy₁], hd₀ := K.hx₀, hy₁ := by linarith [K.hd₀],
        hV1 := by linarith [K.hV4, K.hV5], hV2 := by linarith [K.hV6],
        hV3 := by linarith [K.hV1, K.hV2], hV4 := by linarith [K.hV2, K.hV3],
        hV5 := by linarith [K.hV3], hV6 := by linarith [K.hV4, K.hV5, K.hV6] }
      have hK'_fs : IsFlatspace n g K' := by
        refine ⟨⟨by dsimp [K']; omega, by dsimp [K']; omega, by dsimp [K']; omega⟩,
          c + b * (n : ℚ), -(a + b), a, ?_, ?_⟩
        · intro ⟨j', i'⟩ hv'
          have hr' := hle (rotVtx n (j', i')) (rotVtx_mem_tri hv')
          dsimp [g, Function.comp, rotVtx] at hr' ⊢; push_cast at hr' ⊢; linarith
        · intro ⟨j', i'⟩
          have hmem_iff : (j', i') ∈ K'.verts ↔ rotVtx n (j', i') ∈ K.verts := by
            dsimp [FlatHex.verts, K', rotVtx]; omega
          rw [hmem_iff, hiff]
          constructor
          · rintro ⟨ht, he⟩
            refine ⟨?_, ?_⟩
            · dsimp [rotVtx, Tri] at ht ⊢; omega
            · dsimp [g, Function.comp, rotVtx] at he ⊢; push_cast at he ⊢; linarith
          · rintro ⟨ht, he⟩
            refine ⟨rotVtx_mem_tri ht, ?_⟩
            dsimp [g, Function.comp, rotVtx] at he ⊢; push_cast at he ⊢; linarith
      refine ⟨K', hK'_fs, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp [K', FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf]; ring)
    -- Also every flatspace `F'` of `g` pulls back via `rotVtxInv` (= `rotVtx ∘ rotVtx`) to a flatspace of `h`,
    -- preserving `maxSide`.
    have hmax_g : ∀ F' : FlatHex n, IsFlatspace n g F' → F'.maxSide ≤ m := by
      intro F' hF'
      -- Rotate `F'` twice via `rotVtx` to get a flatspace of `g ∘ rotVtx ∘ rotVtx = h`.
      have hrot_back : ∀ (kfn : Vtx → ℚ) (K : FlatHex n), IsFlatspace n kfn K →
          ∃ K' : FlatHex n, IsFlatspace n (kfn ∘ rotVtx n) K' ∧ K'.maxSide = K.maxSide := by
        intro kfn K ⟨⟨hxn, hyn, hdn⟩, c, a, b, hle, hiff⟩
        let K' : FlatHex n := {
          x₀ := (n : ℤ) - K.y₁, x₁ := (n : ℤ) - K.y₀,
          y₀ := (n : ℤ) - K.d₁, y₁ := (n : ℤ) - K.d₀,
          d₀ := K.x₀, d₁ := K.x₁,
          hx₀ := by linarith [K.hy₁], hd₀ := K.hx₀, hy₁ := by linarith [K.hd₀],
          hV1 := by linarith [K.hV4, K.hV5], hV2 := by linarith [K.hV6],
          hV3 := by linarith [K.hV1, K.hV2], hV4 := by linarith [K.hV2, K.hV3],
          hV5 := by linarith [K.hV3], hV6 := by linarith [K.hV4, K.hV5, K.hV6] }
        refine ⟨K', ⟨⟨by dsimp [K']; omega, by dsimp [K']; omega, by dsimp [K']; omega⟩,
          c + b * (n : ℚ), -(a + b), a, ?_, ?_⟩, ?_⟩
        · intro ⟨j', i'⟩ hv'
          have hr' := hle (rotVtx n (j', i')) (rotVtx_mem_tri hv')
          dsimp [Function.comp, rotVtx] at hr' ⊢; push_cast at hr' ⊢; linarith
        · intro ⟨j', i'⟩
          have hmem_iff : (j', i') ∈ K'.verts ↔ rotVtx n (j', i') ∈ K.verts := by
            dsimp [FlatHex.verts, K', rotVtx]; omega
          rw [hmem_iff, hiff]
          constructor
          · rintro ⟨ht, he⟩
            exact ⟨by dsimp [rotVtx, Tri] at ht ⊢; omega,
                   by dsimp [Function.comp, rotVtx] at he ⊢; push_cast at he ⊢; linarith⟩
          · rintro ⟨ht, he⟩
            exact ⟨rotVtx_mem_tri ht,
                   by dsimp [Function.comp, rotVtx] at he ⊢; push_cast at he ⊢; linarith⟩
        · dsimp [K', FlatHex.maxSide, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf]
          omega
      obtain ⟨F1, hF1, he1⟩ := hrot_back g F' hF'
      obtain ⟨F2, hF2, he2⟩ := hrot_back (g ∘ rotVtx n) F1 hF1
      have hg3 : (g ∘ rotVtx n) ∘ rotVtx n = h := by
        ext v; dsimp [g, Function.comp]; rw [rotVtx_iter3]
      rw [hg3] at hF2
      have := hmax F2 hF2; omega
    obtain ⟨H', hH', e_a, _, _, e_d, _, _⟩ := hrot_hex H hH
    have hhor : H.lb = m ∨ H.le = m := by
      dsimp [FlatHex.maxSide] at hHm; omega
    have hvert' : H'.la = m ∨ H'.ld = m ∨ H'.lc = m ∨ H'.lf = m := by
      rcases hhor with hb | he
      · exact Or.inr (Or.inl (e_d.trans hb))
      · exact Or.inl (e_a.trans he)
    exact hno_nonhoriz g hg hgr hgno m H' hm hH' hmax_g hvert'

/-- **Buch's Proposition 1 (`arXiv:math/9810180`, §2, Proposition 1)**: if a rational hive `h` on
`Tri n` has a regular boundary and no increasable subset, then `SmallFlatspaces n h` holds (every
unit triangle belongs to at most one flat rhombus). -/
theorem smallFlatspaces_of_no_increasable {n : ℕ} {h : Vtx → ℚ}
    (hh : IsHive n h) (hr : IsRegularBdry n h)
    (hno : ∀ U : Set Vtx, ¬ IsIncreasable n h U) :
    SmallFlatspaces n h := by
  have hle1 := maxSide_le_one_of_no_increasable hh hr hno
  have hnohex : ∀ F : FlatHex n, IsFlatspace n h F →
      ¬ (0 < F.la ∧ 0 < F.lb ∧ 0 < F.lc ∧ 0 < F.ld ∧ 0 < F.le ∧ 0 < F.lf) :=
    fun F hF ⟨a, b, c, d, e, f⟩ => hno F.int (isIncreasable_int_of_hex hh hF a b c d e f)
  constructor
  · -- Upward unit triangle `Δ(j, i)` cannot belong to 2 flat rhombi.
    intro j i hj0 hji hin
    by_contra hgt; push Not at hgt
    obtain ⟨H, hH, ha, hb, hc⟩ := exists_flatspace_up hh hj0 hji hin
    have hms := hle1 H hH
    have hnh := hnohex H hH
    -- Helper: if `Flat n h p k` shares `Δ(j, i)`, its 4th vertex lies in `H.verts`.
    have hflat_in : ∀ {p k}, Flat n h p k →
        (j, i) ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx) →
        (j, i + 1) ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx) →
        (j + 1, i + 1) ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx) →
        p ∈ H.verts ∧ p + u k ∈ H.verts ∧ p + u (k + 1) ∈ H.verts ∧ p + u (k - 1) ∈ H.verts := by
      intro p k hf h1 h2 h3
      obtain ⟨F, hF, m0, m1, m2, m3⟩ := exists_flatspace_of_flat hh hf
      have hm : ∀ w ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx), w ∈ F.verts := by
        rintro w (rfl | rfl | rfl | rfl) <;> assumption
      have hEq := flatspace_eq_of_up hF hH (hm _ h1) (hm _ h2) (hm _ h3) ha hb hc
      subst hEq; exact ⟨m0, m1, m2, m3⟩
    have h0_mem : Flat n h (j, i) 0 → (j - 1, i) ∈ H.verts := fun hf => by
      have h4 := (hflat_in hf (Or.inl rfl) (Or.inr (Or.inl (add_u0 j i).symm))
        (Or.inr (Or.inr (Or.inl (add_u0p j i).symm)))).2.2.2
      exact add_u0m j i ▸ h4
    have h1_mem : Flat n h (j, i) 1 → (j + 1, i) ∈ H.verts := fun hf => by
      have h4 := (hflat_in hf (Or.inl rfl) (Or.inr (Or.inr (Or.inr (add_u1m j i).symm)))
        (Or.inr (Or.inl (add_u1 j i).symm))).2.2.1
      exact add_u1p j i ▸ h4
    have h2_mem : Flat n h (j, i + 1) 2 → (j + 1, i + 2) ∈ H.verts := fun hf => by
      have h4 := (hflat_in hf
        (Or.inr (Or.inr (Or.inl (by rw [add_u2p]; ext <;> omega))))
        (Or.inl rfl)
        (Or.inr (Or.inl (add_u2 j (i + 1)).symm))).2.2.2
      have e : (j, i + 1) + u (2 - 1) = (j + 1, i + 2) := by rw [add_u2m]; ext <;> omega
      exact e ▸ h4
    -- Check the 3 pairs of flat rhombi: each forces `maxSide ≥ 2` or all 6 sides ≥ 1.
    have hnn_a := H.la_nonneg; have hnn_b := H.lb_nonneg; have hnn_c := H.lc_nonneg
    have hnn_d := H.ld_nonneg; have hnn_e := H.le_nonneg; have hnn_f := H.lf_nonneg
    dsimp [FlatHex.maxSide, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
    rcases ha with ⟨a1, a2, a3, a4, a5, a6⟩
    rcases hb with ⟨b1, b2, b3, b4, b5, b6⟩
    rcases hc with ⟨c1, c2, c3, c4, c5, c6⟩
    by_cases f0 : Flat n h (j, i) 0 <;> by_cases f1 : Flat n h (j, i) 1 <;>
      by_cases f2 : Flat n h (j, i + 1) 2 <;>
      simp only [f0, f1, f2, ite_true, ite_false] at hgt <;> try omega
    · have v0 := h0_mem f0; have v1 := h1_mem f1
      rcases v0 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v1 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
    · have v0 := h0_mem f0; have v1 := h1_mem f1
      rcases v0 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v1 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
    · have v0 := h0_mem f0; have v2 := h2_mem f2
      rcases v0 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v2 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
    · have v1 := h1_mem f1; have v2 := h2_mem f2
      rcases v1 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v2 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
  · -- Downward unit triangle `∇(j, i)` cannot belong to 2 flat rhombi.
    intro j i hj0 hji hin
    by_contra hgt; push Not at hgt
    obtain ⟨H, hH, ha, hb, hc⟩ := exists_flatspace_down hh hj0 hji hin
    have hms := hle1 H hH
    have hnh := hnohex H hH
    have hflat_in : ∀ {p k}, Flat n h p k →
        (j, i) ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx) →
        (j + 1, i) ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx) →
        (j + 1, i + 1) ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx) →
        p ∈ H.verts ∧ p + u k ∈ H.verts ∧ p + u (k + 1) ∈ H.verts ∧ p + u (k - 1) ∈ H.verts := by
      intro p k hf h1 h2 h3
      obtain ⟨F, hF, m0, m1, m2, m3⟩ := exists_flatspace_of_flat hh hf
      have hm : ∀ w ∈ ({p, p + u k, p + u (k + 1), p + u (k - 1)} : Set Vtx), w ∈ F.verts := by
        rintro w (rfl | rfl | rfl | rfl) <;> assumption
      have hEq := flatspace_eq_of_down hF hH (hm _ h1) (hm _ h2) (hm _ h3) ha hb hc
      subst hEq; exact ⟨m0, m1, m2, m3⟩
    have h0_mem : Flat n h (j + 1, i) 0 → (j + 2, i + 1) ∈ H.verts := fun hf => by
      have h4 := (hflat_in hf
        (Or.inr (Or.inr (Or.inr (by rw [add_u0m]; ext <;> omega))))
        (Or.inl rfl)
        (Or.inr (Or.inl (add_u0 (j + 1) i).symm))).2.2.1
      have e : (j + 1, i) + u (0 + 1) = (j + 2, i + 1) := by rw [add_u0p]; ext <;> omega
      exact e ▸ h4
    have h1_mem : Flat n h (j, i) 1 → (j, i + 1) ∈ H.verts := fun hf => by
      have h4 := (hflat_in hf (Or.inl rfl) (Or.inr (Or.inr (Or.inl (add_u1p j i).symm)))
        (Or.inr (Or.inl (add_u1 j i).symm))).2.2.2
      exact add_u1m j i ▸ h4
    have h2_mem : Flat n h (j, i) 2 → (j, i - 1) ∈ H.verts := fun hf => by
      have h4 := (hflat_in hf (Or.inl rfl) (Or.inr (Or.inl (add_u2 j i).symm))
        (Or.inr (Or.inr (Or.inr (add_u2m j i).symm)))).2.2.1
      exact add_u2p j i ▸ h4
    have hnn_a := H.la_nonneg; have hnn_b := H.lb_nonneg; have hnn_c := H.lc_nonneg
    have hnn_d := H.ld_nonneg; have hnn_e := H.le_nonneg; have hnn_f := H.lf_nonneg
    dsimp [FlatHex.maxSide, FlatHex.la, FlatHex.lb, FlatHex.lc, FlatHex.ld, FlatHex.le, FlatHex.lf] at *
    rcases ha with ⟨a1, a2, a3, a4, a5, a6⟩
    rcases hb with ⟨b1, b2, b3, b4, b5, b6⟩
    rcases hc with ⟨c1, c2, c3, c4, c5, c6⟩
    by_cases f0 : Flat n h (j + 1, i) 0 <;> by_cases f1 : Flat n h (j, i) 1 <;>
      by_cases f2 : Flat n h (j, i) 2 <;>
      simp only [f0, f1, f2, ite_true, ite_false] at hgt <;> try omega
    · have v0 := h0_mem f0; have v1 := h1_mem f1
      rcases v0 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v1 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
    · have v0 := h0_mem f0; have v1 := h1_mem f1
      rcases v0 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v1 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
    · have v0 := h0_mem f0; have v2 := h2_mem f2
      rcases v0 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v2 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega
    · have v1 := h1_mem f1; have v2 := h2_mem f2
      rcases v1 with ⟨p1, p2, p3, p4, p5, p6⟩; rcases v2 with ⟨q1, q2, q3, q4, q5, q6⟩
      dsimp at *; omega

end Hive
