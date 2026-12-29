import StanleyConj.HiveCorner

/-!
# Saturation by varying the boundary

This is §4 of `notes/inprogress/hive_library/incidence.md` at 7cf1bf54.
For a rational hive with integral boundary, choose small determining
patterns at the regular boundaries of `m • g + quadHive n`. A pattern
occurs infinitely often. Its equations force affine dependence on `m`.
The slope is integral by the cut lemma applied to the slope itself.
-/

noncomputable section
open TriGrid Finset
open scoped Classical
namespace Hive
namespace Grid

variable {n : ℕ} {g : Vtx → ℚ}

/-- Slack is additive for differences of rational height functions. -/
theorem slack_sub (f h : Vtx → ℚ) (p : Vtx) (k : ZMod 6) :
    slack (f - h) p k = slack f p k - slack h p k := by
  simp only [slack,Pi.sub_apply]; ring

/-- An affine function nonnegative at an unbounded set of natural
parameters has nonnegative slope. -/
private theorem slope_nonneg {S : Set ℕ} (hS : S.Infinite) (a b : ℚ) (r : ℕ)
    (h : ∀ m ∈ S, 0 ≤ a + ((m : ℚ) - r) * b) : 0 ≤ b := by
  by_contra! hn
  obtain ⟨N,hN⟩ := exists_nat_gt (a / (-b) + r)
  obtain ⟨m,hm,hgt⟩ := hS.exists_gt N
  have hlt : a / (-b) < (m : ℚ) - r :=
    lt_sub_iff_add_lt.mpr (hN.trans (Nat.cast_lt.mpr hgt))
  have hbad := (div_lt_iff₀ (neg_pos.mpr hn)).mp hlt
  linarith [h m hm]

/-- Saturation for arbitrary integral exterior heights. The output
agrees even off the triangle, where applications prescribe zero. -/
theorem integral_hive (hg : IsHive n g)
    (hb : ∀ v, v ∉ TriGrid.Inner n → Whole (g v)) :
    ∃ H : Vtx → ℚ, IsHive n H ∧
      (∀ v, v ∉ TriGrid.Inner n → H v = g v) ∧ ∀ v, Whole (H v) := by
  have ex (m : ℕ) : ∃ f, IsHive n f ∧
      (∀ v, v ∉ TriGrid.Inner n → f v = (m : ℚ) * g v + quadHive n v) ∧
      SmallFlatspaces n f ∧ Determines n f := by
    have hh := isHive_smul hg (show (0 : ℚ) ≤ m by positivity)
    have hreg := isRegularBdry_add_smul_quadHive hh (show (0 : ℚ) < 1 by norm_num)
    simp only [one_mul] at hreg
    exact small_corner (g := (m : ℚ) • g + quadHive n)
      (isHiveOver_add hh (isHive_quadHive n)) hreg
  choose f hf hfB hfS hfD using ex
  let pattern (m : ℕ) (r : Tile n) := decide (atTile (f m) r = 0)
  obtain ⟨P,hP⟩ := Finite.exists_infinite_fiber pattern
  let S := pattern ⁻¹' {P}
  have hS : S.Infinite := Set.infinite_coe_iff.mp hP
  obtain ⟨r,hr⟩ := hS.nonempty
  obtain ⟨s,hs,hrs⟩ := hS.exists_gt r
  have hs' : (s : ℚ) - r ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hrs)).ne'
  have he (m : ℕ) (hm : m ∈ S) (p : Vtx) (t : Fin 3) (ht : Mark n (f r) p t) :
      slack (f m) (base p t) (dirZMod t) = 0 := by
    have heq : pattern m = pattern r := (show pattern m = P from hm).trans
      (show pattern r = P from hr).symm
    have e := congrFun heq ⟨(base p t, dirZMod t), ht.1⟩
    simp [pattern,atTile,ht.2] at e
    exact of_decide_eq_true e
  let H := ((s : ℚ) - r)⁻¹ • (f s - f r)
  have hB (v : Vtx) (hv : v ∉ TriGrid.Inner n) : H v = g v := by
    simp only [H,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hfB s v hv,hfB r v hv]
    rw [show (s : ℚ) * g v + quadHive n v - ((r : ℚ) * g v + quadHive n v) =
      ((s : ℚ) - r) * g v by ring, inv_mul_cancel_left₀ hs']
  have hflat (p : Vtx) (t : Fin 3) (ht : Mark n (f r) p t) :
      slack H (base p t) (dirZMod t) = 0 := by
    rw [slack_smul, slack_sub, he s hs p t ht, ht.2, sub_zero, mul_zero]
  have hi := whole_of_determines (hfS r) (hfD r)
    (g := H) (fun v hv => by rw [hB v hv]; exact hb v hv) hflat
  have ha (m : ℕ) (hm : m ∈ S) : f m = f r + ((m : ℚ) - r) • H := by
    apply sub_eq_zero.mp
    apply hfD r
    · intro v hv
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfB m v hv,
        hfB r v hv, hB v hv]
      ring
    · intro p t ht
      rw [slack_sub,slack_add,slack_smul,he m hm p t ht,ht.2,hflat p t ht]
      ring
  refine ⟨H,?_,hB,hi⟩
  intro p k hrh
  apply slope_nonneg hS (slack (f r) p k) _ r
  intro m hm
  have h := hf m p k hrh
  rwa [ha m hm, slack_add, slack_smul] at h

/-- Exterior heights of a partition boundary are integral. -/
theorem whole_of_boundary {μ ν lam : YoungDiagram}
    (hb : HasBoundary n (fun i => (lam.rowLen i : ℚ)) (fun i => (μ.rowLen i : ℚ))
      (fun i => (ν.rowLen i : ℚ)) g) (v : Vtx) (hv : v ∉ TriGrid.Inner n) : Whole (g v) := by
  by_cases h : v ∈ Tri n
  · obtain ⟨j,i⟩ := v
    simp [Tri] at h
    simp [TriGrid.Inner] at hv
    by_cases hj : j = 0
    · subst j
      rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega), hb.left _ (by omega)]
      exact ⟨∑ p ∈ range i.toNat, (ν.rowLen p : ℤ), by simp⟩
    by_cases he : j = i
    · subst j
      rw [← Int.toNat_of_nonneg h.1, hb.diag _ (by omega)]
      exact ⟨∑ p ∈ range i.toNat, (lam.rowLen p : ℤ), by simp⟩
    have hi : i = n := by omega
    rw [hi, ← Int.toNat_of_nonneg h.1, hb.bottom _ (by omega)]
    exact ⟨(∑ p ∈ range n, (ν.rowLen p : ℤ)) + ∑ p ∈ range j.toNat, (μ.rowLen p : ℤ),
      by simp⟩
  · rw [hb.off_tri v h]; exact whole_zero

end Grid

open Grid

/-- Knutson–Tao saturation in the hive model. Every rational hive with
partition boundary gives an integer hive with the same boundary, including
rank zero. No regularity or separate size condition is needed. -/
theorem nonempty_intHive_of_ratHive {n : ℕ} {μ ν lam : YoungDiagram}
    (h : Nonempty (RatHive n μ ν lam)) : Nonempty (IntHive n μ ν lam) := by
  obtain ⟨⟨g,hg,hb⟩⟩ := h
  obtain ⟨H,hH,hb',hi⟩ := integral_hive hg (whole_of_boundary hb)
  choose z hz using hi
  have he : (fun v => (z v : ℚ)) = H := funext fun v => (hz v).symm
  refine ⟨z,isHive_intCast_iff.mp (by rwa [he]),?_⟩
  constructor
  · intro i h
    apply (Int.cast_injective (α := ℚ))
    rw [← hz,hb' _ (by simp [TriGrid.Inner]),hb.left _ h]
    simp
  · intro i h
    apply (Int.cast_injective (α := ℚ))
    rw [← hz,hb' _ (by simp [TriGrid.Inner]),hb.diag _ h]
    simp
  · intro j h
    apply (Int.cast_injective (α := ℚ))
    rw [← hz,hb' _ (by simp [TriGrid.Inner]),hb.bottom _ h]
    simp
  · intro v h
    have hv : v ∉ TriGrid.Inner n := fun a => h ⟨a.1.le,a.2.1.le,a.2.2.le⟩
    apply (Int.cast_injective (α := ℚ))
    rw [← hz,hb' v hv,hb.off_tri v h,Int.cast_zero]

/-- Positivity at any positive integral stretch implies positivity at
the original triple, by rational dilation followed by hive saturation. -/
theorem lrCoeff_pos_of_stretch_pos {p : ℕ} (hp : 0 < p)
    {μ ν lam μ' ν' lam' : YoungDiagram}
    (hm : ∀ i, μ'.rowLen i = p * μ.rowLen i)
    (hv : ∀ i, ν'.rowLen i = p * ν.rowLen i)
    (hl : ∀ i, lam'.rowLen i = p * lam.rowLen i)
    (hpos : 0 < lrCoeff μ' ν' lam') : 0 < lrCoeff μ ν lam := by
  let n := max μ.length (max ν.length lam.length)
  have a : μ.length ≤ n := by unfold n; omega
  have b : ν.length ≤ n := by unfold n; omega
  have c : lam.length ≤ n := by unfold n; omega
  exact (lrCoeff_pos_iff_nonempty_intHive a b c).mpr (nonempty_intHive_of_ratHive
    (nonempty_ratHive_of_stretch_pos hp a b c hm hv hl hpos))

end Hive
