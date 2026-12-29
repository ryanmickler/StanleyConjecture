import StanleyConj.HiveCutPuzzle
import StanleyConj.HiveSaturation

/-!
# Rational hive feasibility from puzzle inequalities

We prove sufficiency by minimizing a quadratic boundary perturbation.
Compare Knutson, Tao and Woodward, *The honeycomb model of GL(n) tensor
products II. Puzzles determine facets of the Littlewood–Richardson cone*,
arXiv:math/0107011v2, Theorem 3, p. 12 (regular facet to puzzle).
Here we derive a violated puzzle inequality directly on the rational grid,
without assuming a facet classification or a generic boundary.
-/

noncomputable section
open Finset TriGrid
open scoped Classical
namespace Hive.Grid

variable {n : ℕ} {g : Vtx → ℚ}

/-- Boundary feasibility, including the prescribed extension off the grid. -/
def Admits (n : ℕ) (g : Vtx → ℚ) : Prop :=
  ∃ h, IsHive n h ∧ ∀ v, v ∉ TriGrid.Inner n → h v = g v

/-- An infeasible boundary stays infeasible after subtracting a
nonnegative multiple of the quadratic hive. -/
theorem shift_pos (hno : ¬ Admits n g) {t : ℚ}
    (ht : Admits n (g + t • quadHive n)) : 0 < t := by
  by_contra! h
  obtain ⟨f,hf,hb⟩ := ht
  refine hno ⟨f + (-t) • quadHive n, isHiveOver_add hf
    (isHive_smul (isHive_quadHive n) (neg_nonneg.mpr h)),?_⟩
  intro v hv
  simp [hb v hv]

/-- Add one coordinate for the quadratic perturbation. Every slack of
the quadratic hive is one, hence the additional column consists of ones. -/
def shiftRow (r : Tile n) : Option (Interior n) → ℚ
  | none => 1
  | some i => atTile (delta i) r

/-- The system with the extra coordinate describes the perturbed fiber. -/
theorem shift_iff (g : Vtx → ℚ) (x : Option (Interior n) → ℚ) :
    (∀ r : Tile n, -atTile g r ≤ ∑ i, shiftRow r i * x i) ↔
      IsHive n (g + x none • quadHive n + variation (fun i => x (some i))) := by
  rw [← feasible_iff]
  simp only [Feasible, Fintype.sum_option, shiftRow, one_mul, slack_sum]
  apply forall_congr'
  intro r
  simp only [atTile,slack_add,slack_smul,slack_quadHive r.property,mul_one]
  constructor <;> intro h <;> linarith

/-- Over an infeasible boundary, the least feasible quadratic shift is
attained and strictly positive. -/
theorem least_shift (hno : ¬ Admits n g) :
    ∃ t : ℚ, 0 < t ∧ Admits n (g + t • quadHive n) ∧
      ∀ s : ℚ, Admits n (g + s • quadHive n) → t ≤ s := by
  let c : Option (Interior n) → ℚ := fun i => if i = none then -1 else 0
  have obj (x : Option (Interior n) → ℚ) : ∑ i, c i * x i = -x none := by
    simp [c]
  have ha (x : Option (Interior n) → ℚ)
      (hx : ∀ r : Tile n, -atTile g r ≤ ∑ i, shiftRow r i * x i) :
      Admits n (g + x none • quadHive n) :=
    ⟨_,(shift_iff g x).mp hx,fun v hv => by simp [variation,hv]⟩
  have he : ∃ x : Option (Interior n) → ℚ, ∀ r : Tile n, -atTile g r ≤ ∑ i, shiftRow r i * x i := by
    obtain ⟨B,hB⟩ := (Set.finite_range (fun r : Tile n => -atTile g r)).bddAbove
    refine ⟨fun i => if i = none then B else 0,fun r => ?_⟩
    simp only [Fintype.sum_option,shiftRow,ite_true,one_mul,reduceCtorEq,ite_false,
      mul_zero,sum_const_zero,add_zero]
    exact hB (Set.mem_range_self r)
  obtain ⟨x,hx,hmax⟩ := lp_max_exists shiftRow (fun r : Tile n => -atTile g r) c he
    ⟨0,fun x hx => by rw [obj]; exact neg_nonpos.mpr (shift_pos hno (ha x hx)).le⟩
  refine ⟨x none,shift_pos hno (ha x hx),ha x hx,?_⟩
  rintro s ⟨h,hh,hb⟩
  let y : Option (Interior n) → ℚ := fun i => Option.elim i s
    (fun v => (h - (g + s • quadHive n)) v.val)
  have hv : variation (fun i => y (some i)) = h - (g + s • quadHive n) :=
    variation_restrict (g := h - (g + s • quadHive n)) (fun v h' => sub_eq_zero.mpr (hb v h'))
  have hy : IsHive n (g + y none • quadHive n + variation (fun i => y (some i))) := by
    rw [hv,show y none = s by rfl,add_comm,sub_add_cancel]
    exact hh
  have hle := hmax y ((shift_iff g y).mpr hy)
  rw [obj,obj,neg_le_neg_iff] at hle
  exact hle

/-- A strict variation at a least-shift hive would decrease the shift. -/
theorem no_strict {t : ℚ} {f : Vtx → ℚ} (hf : IsHive n f)
    (hb : ∀ v, v ∉ TriGrid.Inner n → f v = (g + t • quadHive n) v)
    (hmin : ∀ s : ℚ, Admits n (g + s • quadHive n) → t ≤ s)
    {u : Vtx → ℚ} (hu : ∀ v, v ∉ TriGrid.Inner n → u v = 0)
    (hs : ∀ p k, Flat n f p k → 1 ≤ slack u p k) : False := by
  let d := u - quadHive n
  obtain ⟨ε,hε,hstep⟩ := step f d n
  apply (sub_lt_self t hε).not_ge
  apply hmin
  refine ⟨f + ε • d,?_,?_⟩
  · intro p k hr
    rw [slack_add,slack_smul]
    rcases (hf p k hr).eq_or_lt with hz|hpos
    · rw [← hz,zero_add,slack_sub,slack_quadHive hr]
      exact mul_nonneg hε.le (sub_nonneg.mpr (hs p k ⟨hr,hz.symm⟩))
    · have he := hstep p k hr hpos
      rw [← abs_of_pos hε, ← abs_mul] at he
      linarith [(abs_le.mp he).1]
  · intro v hv
    simp [hb v hv, d, hu v hv]
    ring

/-- If each positive quadratic shift is regular, infeasibility implies
a violated puzzle. All its rhombi have the same strictly negative slack
at some extension of the original boundary. -/
theorem violating_puzzle (hno : ¬ Admits n g)
    (hr : ∀ t : ℚ, 0 < t → IsRegularBdry n (g + t • quadHive n)) :
    ∃ I J K : Finset ℕ, I ⊆ range n ∧ J ⊆ range n ∧ K ⊆ range n ∧
      ∃ (P : Puzzle n I J K) (h : Vtx → ℚ), (∀ v, v ∉ TriGrid.Inner n → h v = g v) ∧
        ∑ x ∈ P.rhombi, slack h x.1 (dirZMod x.2) < 0 := by
  obtain ⟨t,ht,⟨a,ha,hab⟩,hmin⟩ := least_shift hno
  obtain ⟨f,hf,hb,hsmall,_⟩ := small_corner ha (regular_congr (hr t ht) hab)
  have hb' := fun v hv => (hb v hv).trans (hab v hv)
  rcases variation_or_cut hsmall with ⟨u,hu,hs⟩ | hC
  · exact (no_strict hf hb' hmin hu hs).elim
  obtain ⟨C⟩ := hC
  obtain ⟨I,J,K,hI,hJ,hK,P,hP,hflat⟩ := C.exists_puzzle hsmall
  refine ⟨I,J,K,hI,hJ,hK,P,f - t • quadHive n,fun v hv => by simp [hb' v hv],?_⟩
  refine sum_neg (fun x hx => ?_) hP
  have hrh := hflat x hx
  rw [slack_sub,hrh.2,slack_smul,slack_quadHive hrh.1,mul_one,zero_sub]
  exact neg_neg_of_pos ht

end Hive.Grid
